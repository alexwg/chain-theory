"""ledger: compares the numbers that the scripts of this folder compute with those that the paper prints.

row(place, what, printed, value)        one number: its place (the label of its passage in the paper's source, without
                                        the p:, with an L for the main text, or the name of its table; where a topic
                                        has several paragraphs, passages.tsv names them), what it is,
                                        as it is printed (1.5e-44 for 1.5 x 10^-44), and as it is computed
same(place, what, printed, value)       the same for whole numbers and tuples, which must be equal
bound(place, what, printed, value)      a number that the paper gives as an upper bound
between(place, what, low, high, value)  the same with two bounds
close()                                 prints all, and ends with 1 if a number does not agree

A number agrees if the computed one rounds to it, and the script then looks for it in its passage, also as a fraction,
as a product of powers, or in words (a third). Where the text says
"some" or "about", the row allows more, in units of the last printed digit (within) or relative (some). A passage may
print another number of the same form, and then the computed value is compared with this one. A number that is not in
its passage is counted apart.
"""
import os
import re
import sys
import warnings
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))
from comparison.paper import macros
from comparison.typed import plain

PAPER = Path(os.environ.get('PAPER', ROOT.parent/'paper'))
SOURCES = ('supplement.tex', 'entangled-pairs.tex', 'anatomies.tex', 'model.tex')
FORM = re.compile(r'([-+]?)(\d*\.?\d+)(?:e([-+]?\d+))?(%?)')
TOPICS = dict(line.split('\t') for line in (Path(__file__).resolve().parent/'passages.tsv').read_text(
    encoding='utf8').strip().split('\n')[1:])  # the paragraphs that a topic has beside the one of its name
rows, _known, _passages = [], {}, {}
warnings.simplefilter('ignore')  # an integral near its precision warns; the row tests the result


def passages():
    """{label: text} of the paper's passages, each from one label to the next, and of its tables."""
    if not _passages:
        _known.update(macros(PAPER))
        for name in SOURCES:
            letter, label = 'L ' if name.startswith('letter') else '', name[:-4]
            for line in (PAPER/name).read_text(encoding='utf8').split('\n'):
                for found in re.findall(r'\\spara\{p:([^}]+)\}|\\label\{(sec:[^}]+)\}', line):
                    label = letter + (found[0] or found[1])
                _passages[label] = _passages.get(label, '') + plain(line, _known) + '\n'
        for path in (PAPER/'figures').glob('tab_*.tex'):
            _passages[path.stem] = plain(path.read_text(encoding='utf8'), _known)
        alone = dict(_passages)
        for topic, further in TOPICS.items():
            _passages[topic] = ''.join(alone.get(name, '') for name in [topic, *further.split()])
    return _passages


def parts(printed):
    """(value, half a unit of its last digit, decimals, power, percent) of a printed number."""
    m = FORM.fullmatch(re.sub(r'\([\d.]+\)|[ ,]', '', printed))
    if not m:
        raise ValueError(printed)
    digits, power = m.group(2), int(m.group(3) or 0) - (2 if m.group(4) else 0)
    decimals = len(digits.partition('.')[2])
    return float(m.group(1) + digits)*10.0**power, 0.5*10.0**(power - decimals), decimals, power, bool(m.group(4))


def also_printed(place, form, value, slack):
    """a number of the same form in the passage to which the value rounds."""
    _, half, decimals, power, percent = form
    text = passages().get(place, '')
    tens = power + 2 if percent else power
    for m in re.finditer(r'(?<![\w.])(\d+(?:\.\d+)?)(?!\d|\.\d)', text):
        if len(m.group(1).partition('.')[2]) != decimals or float(m.group(1)) == 0:
            continue
        if tens and not re.match(r'(?:\([^)]*\))?\)?\s*\\times10\^\{%d\}' % tens, text[m.end():]):
            continue
        if abs(float(m.group(1))*10.0**power - abs(value)) <= half*slack:
            return m.group(1)
    return None


def stands(place, printed):
    """whether the passage has this number, or its digits as the error of another."""
    text = re.sub(r'\\(?:pm|mp|approx|sim|simeq|geq|leq|ge|le|gtrsim|lesssim|to)(?=\d)', ' ', passages().get(place, ''))
    m = FORM.fullmatch(re.sub(r'\([\d.]+\)|[ ,]', '', printed))
    digits, power = m.group(2), m.group(3)
    if power and 0 < int(power) < 5 and float(digits + 'e' + power).is_integer():  # 2.9e2 may stand as 290
        whole = r'(?<![\w.])%d(?!\d|\.\d)' % float(digits + 'e' + power)
        if re.search(whole, re.sub(r'\\,', '', text)):
            return True
    if len(digits) > 12 and digits in text:  # the paper may print more of them
        return True
    if re.search(r'(?<![\w.])%s(?!\d|\.\d)' % re.escape(digits), text) and (
            not power or r'10^{%d}' % int(power) in text):
        return True
    return '(%s)' % digits.replace('.', '').lstrip('0') in text or power and digits == '1' and (
        r'10^{%d}' % int(power) in text)


FRACTION = re.compile(r'\\t?d?frac(?:\{([\d ]+)\}\{([\d ]+)\}|(\d)(\d))|(?<![\d.])(\d+)/(\d+)(?![\d.])')
POWERS = re.compile(r'(?<![\d}])(?:\d+\^\{?\d+\}?(?:\s*\\(?:cdot|times)\s*)?)+')
WORDS = {'half': 1/2, 'third': 1/3, 'thirds': 2/3, 'quarter': 1/4, 'quarters': 3/4, 'eighth': 1/8, 'tenth': 1/10}


def other_form(place, value):
    """whether the passage prints the exact value as a fraction, as a product of powers, or in words."""
    text, value = re.sub(r'\\,', '', passages().get(place, '')), abs(value)
    for m in FRACTION.finditer(text):
        above, below = (float(x) for x in m.groups() if x)
        if below and abs(above/below - value) <= 1e-6*value:
            return True
    for m in POWERS.finditer(text):
        product = 1.0
        for base, power in re.findall(r'(\d+)\^\{?(\d+)', m.group()):
            product *= float(base)**min(int(power), 40)
        if abs(product - value) <= 1e-9*value:
            return True
    return any(abs(WORDS[word] - value) <= 0.05*value
               for word in re.findall(r'\b(?:a|an|one|two|three|to|some)[ -](\w+)', text) if word in WORDS)


def row(place, what, printed, value, within=0.52, some=0, note='', unit=None):
    """one number; note: a remark. unit: the last digit that counts, for round numbers."""
    form, value = parts(printed), float(value)
    size = unit/2 if unit else form[1]
    off = abs(value - form[0])
    agrees = off <= 2*within*size*(1 + 1e-9) or bool(some) and off <= some*abs(form[0])
    now = None if agrees else also_printed(place, form, value, 2*within)
    here = stands(place, printed) or other_form(place, value)
    if agrees:
        verdict = 'agrees' if here else 'agrees, not found in the passage'
    elif now:
        verdict = 'agrees with ' + now
    else:
        verdict = 'DIFFERS' if here else 'not printed there'
    rows.append((place, what, printed, '%.7g' % value, verdict, note))
    return agrees


def same(place, what, printed, value, note=''):
    rows.append((place, what, str(printed), str(value), 'agrees' if printed == value else 'DIFFERS', note))
    return printed == value


def bound(place, what, printed, value, note=''):
    agrees = value < float(printed)
    rows.append((place, what, 'below ' + printed, '%.7g' % value, 'agrees' if agrees else 'DIFFERS', note))
    return agrees


def between(place, what, low, high, value, note=''):
    agrees = float(low) <= value <= float(high)
    rows.append((place, what, '%s to %s' % (low, high), '%.7g' % value, 'agrees' if agrees else 'DIFFERS', note))
    return agrees


def close():
    """prints every row and ends the script."""
    for r in rows:
        print(' | '.join(r[:5]) + (' | ' + r[5] if r[5] else ''))
    bad = [r for r in rows if r[4] == 'DIFFERS']
    count = [sum(r[4].startswith(k) for r in rows) for k in ('agrees with', 'agrees, not', 'not printed')]
    print('%d numbers: %d agree, %d with another number of the passage, %d not found there, %d not printed there, '
          '%d differ' % (len(rows), len(rows) - len(bad) - sum(count), *count, len(bad)))
    sys.exit(1 if bad else 0)
