"""typed: the numbers that are typed in the paper's text and tables (part of --check).

The paper prints a difference in units of sigma_exp, often with a percentage, beside the measured number that it
belongs to. For each difference, this file finds that measured number, by it the value that is meant, and computes the
difference from the run. The measured number is one of measured.py, or any number with an uncertainty beside our own
value. Where the text has only the symbol of a value, the comparison of that value serves. Each chi-squared is
compared with the totals of the run. A number whose measured value is not found is counted apart.
"""
import re
from collections import namedtuple
from math import log10

from .measured import AVERAGE, LATEST
from .texlabels import ROWS_IN_TEX

Number = namedtuple('Number', 'at value decimals up down power')
Pair = namedtuple('Pair', 'at key sure sigma percent slack percent_slack')
Finding = namedtuple('Finding', 'place printed run')
NUMBER = re.compile(r'(?<![\w.{^])([-+]?\d+(?:\.\d+)?)'
                    r'(?:\((\d+(?:\.\d+)?)\)|\^\{\+([\d.]+)\}_\{-([\d.]+)\}|\\pm([\d.]+))?'
                    r'(?:\)?\\times10\^\{([-+]?\d+)\})?')
SIGMA = re.compile(r'([-+]?\d+(?:\.\d+)?)\s*(?:\\times10\^\{(\d+)\})?\\sexp')
PERCENT = re.compile(r'([-+]?\d+(?:\.\d+)?)(?:\\times10\^\{([-+]?\d+)\})?\\%')
# words before a bound or a range, which is no difference
COUNTED = re.compile(r'(?:within|outside|beyond|leq|pass|under|over|\d\$? to \$?)\s*$')
CHI2 = re.compile(r'\\chi\^\{2\}\s*(?:=|(?:of|is|falls to|rises to|gives)\s)\s*(\d+(?:\.\d+)?)')


def symbols():
    """{symbol of a value in TeX: its key}, from the names of the tables' rows."""
    out = {'G': 'G', 'v': 'v', 'H_{0}': 'H_0', '\\Omega_{m}': 'Omega_m', 'S_{8}': 'S_8',
           '\\Delta\\alpha_{\\mathrm{had}}': 'dalpha_had', '\\theta_{\\mathrm{MC}}': 'theta_MC'}
    for name, key in ROWS_IN_TEX.items():
        m = re.match(r'\$([^$]+)\$(?: \([^)]*\))?$', name)
        if m and m.group(1) != 'A_{s}' and len(m.group(1)) > 3:
            out[m.group(1).replace('\\,', '')] = key
    return out


def plain(text, macros):
    """the text with its macros replaced by their numbers, and without typesetting commands."""
    for _ in range(3):
        text = re.sub(r'\\val([A-Za-z]+)(?:\{\})?', lambda m: macros.get(m.group(1), '?'), text)
    text = re.sub(r'\\(?:cite|uses|label|ref|pref|eqref)(?:\[[^\]]*\])?\{[^}]*\}(?:\{[^}]*\})?', '', text)
    text = re.sub(r'\\smash\{((?:[^{}]|\{[^{}]*\})*)\}', r'\1', text)
    text = re.sub(r'\\mathbf\{([^{}]*)\}', r'\1', text)
    text = re.sub(r'\^\{\\(?:dagger|circ|ddagger)\}|\\[,;!]|\\quad|\\leanmarkw\{\}', '', text)
    return re.sub(r'(?<=\d)\{,\}(?=\d)', '', text).replace('~', ' ').replace('$', '')


def numbers(text):
    """every number of a text with its uncertainty, if it has one."""
    out = []
    for m in NUMBER.finditer(text):
        value, error, up, down, both, power = m.groups()
        decimals = len(value.split('.')[1]) if '.' in value else 0
        if error:
            up = down = float(error)*(1 if '.' in error else 10.0**-decimals)
        elif both:
            up = down = both.rstrip('.')
        out.append(Number(m.start(), float(value), decimals, float(up) if up else None,
                          float(down) if down else None, int(power or 0)))
    return out


def shift(x, y):
    """the power of ten between two numbers of the same digits, or None."""
    if not x or not y or x*y < 0:
        return None
    k = log10(abs(x/y))
    return round(k) if abs(k - round(k)) < 0.2 else None


def same_digits(x, number, least=3):
    """whether x, up to a power of ten, is the printed number to all of its digits."""
    k = shift(number.value, x)
    figures = len(re.sub(r'\D', '', '%.*f' % (number.decimals, abs(number.value))).lstrip('0'))
    return (k is not None and figures >= least
            and abs(x*10.0**k - number.value) <= 0.51*10.0**-number.decimals)


def is_measured(entry, number):
    """whether a printed number with its uncertainty is this entry of measured.py."""
    k = shift(number.value, entry.value)
    if k is None or number.up is None:
        return False
    near = abs(entry.value*10.0**k - number.value) <= 0.51*10.0**-number.decimals
    # some entries are profiles, given by their ends at one, two, and three sigma
    sides = [abs(x[0] - entry.value) if isinstance(x, tuple) else x for x in (entry.up, entry.down)]
    return near and all(abs(a*10.0**k/b - 1) < 0.12 or abs(a*10.0**k - b) <= 0.51*10.0**-number.decimals
                        for a, b in zip(sides, (number.up, number.down)))


def pairs(text, values):
    """every measured number in a text, with the value of ours that belongs to it. A pair is sure where the number is
    one of measured.py, and not where only our own value stands in the same text."""
    found = numbers(text)
    ours = {key for key, x in values.items() if x and any(same_digits(x, n) for n in found)}
    out = []
    for n in found:
        if n.up is None or not n.value:
            continue
        keys = {key for key, x in values.items() if key in LATEST and x
                and any(is_measured(table[key], n) for table in (LATEST, AVERAGE) if key in table)}
        for key in keys | {key for key in ours if key in LATEST}:
            k = shift(n.value, values[key])
            if k is None:
                continue
            x = values[key]*10.0**k
            error = n.up if x > n.value else n.down
            half = 0.5*10.0**-n.decimals  # the measured number and its uncertainty are rounded themselves
            slack = half/error*(1 + abs(x - n.value)/error)
            if any((e.value*10.0**k, e.up*10.0**k) == (n.value, n.up) for e in (
                    table[key] for table in (LATEST, AVERAGE) if key in table) if not isinstance(e.up, tuple)):
                half = slack = 0.0  # printed with all of its digits
            way = -1 if text[:n.at].endswith('1/') else 1  # printed as 1/x, the difference is that of the inverse
            out.append(Pair(n.at, key, key in keys, way*(x - n.value)/error, way*100*(x/n.value - 1), slack,
                            100*half/abs(n.value)))
            entry = LATEST.get(key)
            if key in keys and entry and not isinstance(entry.up, tuple):
                y, side = values[key], entry.up if values[key] > entry.value else entry.down
                out.append(Pair(n.at, key, True, way*(y - entry.value)/side, way*100*(y/entry.value - 1), 0.0,
                                0.0))
    return out


def averages(texts, macros):
    """(the number of published averages in the texts, [those without the latest value]). The paper compares with
    LATEST. An average may stand where the same paragraph or row has the latest value of the quantity too, or in one
    of the passages of KEEPS."""
    count, alone = 0, []
    for name, text in texts.items():
        label = ''
        for i, line in enumerate(text.split('\n'), 1):
            label = (re.findall(r'\\spara\{([^}]+)\}|\\label\{((?:sec|tab|fig):[^}]+)\}', line) or [(label, '')])[-1]
            label = label[0] or label[1]
            found = [n for n in numbers(plain(re.sub(r'(?<!\\)%.*', '', line), macros)) if n.up]
            for key, entry in AVERAGE.items():
                for n in found:
                    if is_measured(entry, n) and not is_measured(LATEST[key], n) and same_digits(entry.value, n, 2):
                        count += 1
                        if label not in KEEPS and not any(is_measured(LATEST[key], m) for m in found):
                            alone.append(Finding('%s:%d' % (name, i), as_printed(n), key))
    return count, alone


def as_printed(n):
    """a number as it is printed, with the uncertainty on each side."""
    return '%.*f +%.2g -%.2g' % (n.decimals, n.value, n.up, n.down)


# the passages in which the paper takes a published average by itself: the evaluation of the running of alpha from
# which a step starts, and the formal proofs, which take CODATA 2022
KEEPS = ('p:held-values', 'tab:s-leanFL')


def by_run(text, values, others):
    """the comparisons of what the run gives in another way, where this number and one of measured.py stand in the
    same text."""
    out = []
    for n in numbers(text):
        for key in (key for key in LATEST if n.up and values.get(key) and is_measured(LATEST[key], n)):
            entry = LATEST[key]
            for y in numbers(text):
                for x in others:
                    if y is not n and same_digits(x, y, 4) and abs(x/entry.value - 1) < 0.1:
                        side = entry.up if x > entry.value else entry.down
                        if not isinstance(side, tuple):
                            out.append(Pair(n.at, key, False, (x - entry.value)/side,
                                            100*(x/entry.value - 1), 0.0, 0.0))
    return out


def by_print(text):
    """the difference of every two numbers of a text of which one has an uncertainty. It checks the arithmetic of a
    difference whose numbers are not those of the run, as under another assumption."""
    found = numbers(text)
    out = []
    for n in found:
        if n.up is None or not n.value or not n.up:
            continue
        for y in found:
            if y is n or not y.value or abs(y.value/n.value - 1) > 0.6 or y.power != n.power:
                continue
            error = n.up if y.value > n.value else n.down
            half, sigma = 0.5*(10.0**-n.decimals + 10.0**-y.decimals), (y.value - n.value)/error
            slack = half/error*(1 + abs(sigma))
            if slack < max(1, 0.6*abs(sigma)):  # else the printed digits are too few for a comparison
                out.append(Pair(n.at, y, False, sigma, 100*(y.value/n.value - 1), slack, 100*half/abs(n.value)))
    return out


def near_ours(number, x, own):
    """whether a printed number is our value x: it lies within two of our own uncertainties and its rounding."""
    k = shift(number.value, x)
    return k is not None and abs(number.value - x*10.0**k) <= 2*own*10.0**k + 0.51*10.0**-number.decimals


def rounds(printed, x, slack=0.0):
    """whether x rounds to the printed text. A text without a sign gives the size alone."""
    value = float(printed)
    if printed[0] not in '+-':
        x = abs(x)
    decimals = len(printed.split('.')[1]) if '.' in printed else 0
    return abs(x - value) <= 0.51*10.0**-decimals + slack


def units(name, text):
    """(line, unit) of a file, where a unit is a row of a table or a sentence."""
    for i, line in enumerate(text.split('\n'), 1):
        line = re.sub(r'(?<!\\)%.*', '', line)
        if '\\sexp' not in line and '\\chi^{2}' not in line:
            continue
        rows = re.split(r'\\\\',
                        line) if line.count(' & ') > 1 else re.split(r'(?<=[.!?])(?:\s+|\$\s)(?=[A-Z\\$])',
                line)
        for unit in rows:
            yield i, unit


def by_symbol(text, lines):
    """the comparisons of the values whose symbols stand in a text. A comparison is sure where the difference follows
    the symbol in brackets."""
    out = []
    for symbol, key in SYMBOLS.items():
        for m in re.finditer(r'(?<![\w{\\|])' + re.escape(symbol)
                             + r'(?![\w}|_^/])(\|?\s*\([-+][\d.]+\s*\\sexp)?', text):
            out += [Pair(m.start(), key, bool(m.group(1)), x.sigma, x.percent, 0.0, 0.0) for x in lines[key]]
    return out

SYMBOLS = symbols()


OURS, MEASURED = ('Ours', 'ours', 'Chain Theory', 'Derived'), ('Measured', 'Observed', 'Planck, ACT, SPT', 'DESI')


def cells(name, text, macros, values, own):
    """[(place, printed, whether it agrees, our value)] for our own values in the tables that have a column for ours
    and one for the measured, or several such pairs, where the row has one number in each and the measured one is in
    measured.py. A blank cell under a blank name repeats the cell above it. A cell of ours with a citation is the
    result of another group."""
    columns, above, out = [], None, []
    for i, line in enumerate(text.split('\n'), 1):
        if re.search(r'\\(?:begin|end)\{(?:tabular|longtable)\}(?!\[t\])', line):
            columns, above = [], None
        row = [c.strip() for c in re.split(r'(?<!\\)&', re.sub(r'\\\\.*', '', line))]
        ours = [k for k, c in enumerate(row) if c in OURS]
        measured = [k for k, c in enumerate(row) if c in MEASURED]
        if ours and measured:
            columns = list(zip(ours, measured))
            continue
        if columns and above and not row[0]:
            row = [c or above[k] if k < len(above) and any(k in pair for pair in columns) else c
                   for k, c in enumerate(row)]
        above = row
        for a, b in columns:
            if len(row) <= max(a, b) or '\\cite' in row[a]:
                continue
            mine, theirs = plain(row[a], macros), plain(row[b], macros)
            keys = {p.key for p in pairs(theirs, values) if p.sure}
            found = numbers(mine)
            if len(keys) == 1 and len(found) == 1 and found[0].value:
                x, n = values[keys.pop()], found[0]
                k = shift(n.value, x)
                fits = k is not None and abs(x*10.0**k - n.value) <= 0.51*10.0**-n.decimals
                out.append((name + ':%d' % i, mine.strip(), fits, x))
    return out


def check(texts, macros, values, own, others, lines, averaged, totals):
    """(how many are compared with the run, how many are the difference of the numbers beside them, [those that
    disagree], [those that are not compared]) of {name: text}. others: further numbers of the run, found in other
    ways. lines: {key: the lines of compare.py for it}. averaged: the same against the published averages, which serve
    only where a text speaks of them. totals: every chi-squared of the run."""
    agreed, printed, differing, unjudged = 0, 0, [], []
    for name, text in texts.items():
        for place, mine, fits, x in cells(name, text, macros, values, own):
            agreed += 1
            if not fits:
                differing.append(Finding(place, mine, '%.6g' % x))
        last_line, before = 0, []
        for line, unit in units(name, text):
            # in a table, a number with a citation beside it is not ours
            theirs = {(n.value, n.up) for c in unit.split(' & ') if ' & ' in unit and '\\cite' in c
                      for n in numbers(plain(c, macros))}
            unit, place = plain(unit, macros), '%s:%d' % (name, line)
            named = by_symbol(unit, lines) + (by_symbol(unit, averaged) if 'average' in unit else [])
            known, found = pairs(unit, values) + named + by_run(unit, values, others), numbers(unit)
            alone = by_print(unit)
            # "It lies 2 sigma_exp below": the numbers stand in the sentence before
            known, before = known + [p._replace(sure=False) for p in before if line == last_line], known
            last_line = line
            for m in SIGMA.finditer(unit):
                here, power = m.group(1), int(m.group(2) or 0)
                if COUNTED.search(unit[:m.start()]):
                    continue
                if any(rounds(here, p.sigma/10.0**power, p.slack) for p in known):
                    agreed += 1
                    continue
                # the last number with an uncertainty before it, which decides if it is one of measured.py
                last = max((n.at for n in found if n.up and n.at < m.start()), default=None)
                first = last is not None and '\\sexp' not in unit[last:m.start()]
                if re.match(r'(?:\s*\([^)]*\))?\s*(?:against|from) ', unit[m.end():]):
                    last, first = min((n.at for n in found if n.up and n.at > m.end()), default=None), True
                judged = [p for p in known if p.at == last and p.sure and first]
                near = [p for p in named if p.sure and m.start() - 30 < p.at < m.start()]
                judged = near[-1:] or judged
                fits = [p for p in alone if rounds(here, p.sigma/10.0**power, p.slack)]
                # here a number in the place of ours is found in another way or under another assumption
                other = [p for p in fits if not any(q.sure and q.at == p.at and values[q.key]
                                                    and near_ours(p.key, values[q.key], own[q.key])
                                                    for q in known)
                         or (p.key.value, p.key.up) in theirs or any(same_digits(x, p.key) for x in others)]
                if fits and (other or not judged):
                    printed += 1
                elif judged:
                    agreed += 1
                    differing.append(Finding(place, here + ' sigma_exp, ' + judged[0].key,
                                         '%+.3g' % judged[0].sigma))
                else:
                    unjudged.append(Finding(place, here + ' sigma_exp', unit[max(0, m.start() - 90):m.end()]))
            for m in PERCENT.finditer(unit):
                if not re.search(r'\\sexp[^.;]{0,30}$', unit[:m.start()]):
                    continue  # a percentage of something else
                power, digits = int(m.group(2) or 0), m.group(1)
                step = 10.0**(power - (len(digits.split('.')[1]) if '.' in digits else 0))
                here = float(digits)*10.0**power
                if any(abs((p.percent if digits[0] in '+-' else abs(p.percent)) - here) <= 0.51*step + p.percent_slack
                       for p in known):
                    agreed += 1
                elif any(abs((p.percent if digits[0] in '+-' else abs(p.percent)) - here)
                         <= 0.51*step + p.percent_slack for p in alone):
                    printed += 1
                else:
                    unjudged.append(Finding(place, digits + '%', unit[max(0, m.start() - 90):m.end()]))
            for m in CHI2.finditer(unit):
                if any(rounds(m.group(1), x) for x in totals):
                    agreed += 1
                else:
                    unjudged.append(Finding(place, 'chi^2 ' + m.group(1), unit[max(0, m.start() - 90):m.end()]))
    return agreed, printed, differing, unjudged
