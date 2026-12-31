#!/usr/bin/env python3
"""chain_theory.py: every value of Chain Theory beside its measurement.

python3 chain_theory.py                 the 30 constants, the 30 values that follow, and the 135 further values, the
                                        largest differences first in each list, then chi-squared, and the standard
                                        theories on the same rows
python3 chain_theory.py m_mu theta_MC   these values alone, each with its chain of steps from the postulate
python3 chain_theory.py --list          the names of all values
python3 chain_theory.py --csv FILE      the table as a file
python3 chain_theory.py --published     against the published averages in the place of the latest data
python3 chain_theory.py --check [DIR]   the numbers of the paper against the run (DIR: the folder of the paper's
                                        source; ../paper by default)
python3 chain_theory.py --check [DIR] --full
                                        the same, and then the numbers typed in the Supplement, computed section by
                                        section (some ten minutes)
python3 chain_theory.py --borrowed      every number taken from others' calculations, its uncertainty and source
python3 chain_theory.py --rests         which values rest on which borrowed number, computed anew (two minutes)
"""
import argparse
import csv
import re
import sys
import textwrap
from math import floor, isnan, log10

from theory import borrowed, counts
from theory.inputs import INPUTS, bits
from comparison import compare, rests, standard, steps
from comparison.measured import AS_OF
from comparison.values import CONSTANTS, FOLLOW, FURTHER, LISTS, ROWS, Ours
from references import REFERENCES


def places(error, figures=2):
    """the number of decimals that show this many figures of an error."""
    return max(0, figures - 1 - floor(log10(error))) if error > 0 else 0


def number(x, error):
    """x as text, to two figures of its error."""
    if isnan(x):
        return '-'
    if x == 0 or error <= 0 or error >= abs(x):
        return '%.3g' % x
    n = places(error)
    return '%.*f' % (n, x) if n < 12 and abs(x) >= 1e-4 else '%.3g' % x


def short(x, signed=False):
    """x as text, to two figures."""
    if isnan(x):
        return '-'
    if x == 0:
        return '0'
    plain = '%g' % float('%.2g' % x)
    return '+' + plain if signed and x > 0 else plain


def wrapped(text, first='  ', then='      '):
    """a long text as lines of at most 118 characters, with these indents."""
    return textwrap.wrap(text, 118, initial_indent=first, subsequent_indent=then, break_long_words=False,
                         break_on_hyphens=False)


def sigma(x):
    """a difference in sigma_exp as text."""
    text = ('%+.1f' if abs(x) < 9.95 else '%+.0f' if abs(x) < 1e4 else '%+.1e') % x
    return '0.0' if text in ('+0.0', '-0.0') else text


def table(lines):
    """the lines of one list as text."""
    head = ('value', 'ours', 'our own', 'measured', 'its unc.', 'percent', 'sigma_exp', '+', '', 'borrowed',
            'source')
    rows = [head]
    for x in lines:
        mark = 'o' if not x.tested else '-' if x.key in compare.LEFT_OUT else ''
        rows.append((x.label, number(x.ours, max(x.own, x.error/10)), short(x.own), number(x.measured, x.error),
                     short(x.error), short(x.percent, True), sigma(x.sigma),
                     {'yes': '+', 'part': '(+)', 'no': ''}[x.dagger], mark, rests.kind(x.key), x.source))
    width = [max(len(r[i]) for r in rows) for i in range(len(head) - 1)]
    left = (0, 7, 8, 9)
    return ['  ' + '  '.join([r[i].ljust(w) if i in left else r[i].rjust(w) for i, w in enumerate(width)]
                             + [r[-1]]) for r in rows]


def summary(name, lines, values, data):
    """chi-squared of some lines, and those that stand apart."""
    chi2, n, p = compare.total(lines, values, data)
    apart = [x for x in lines if not x.tested]
    text = ['%-24s %3d values, %3d within 2 sigma_exp; tested %3d, chi2 %6.1f, p %.2g'
            % (name, len(lines), compare.within(lines), n, chi2, p)]
    if apart:
        close = sum(abs(x.percent) <= 5 for x in apart)
        text[0] += '; apart %d, of which %d within 5%%' % (len(apart), close)
    return text


def apart(lines):
    """the values for which our calculation is the less precise side, with their differences."""
    some = sorted((x for x in lines if not x.tested), key=lambda x: -abs(x.percent))
    return '; '.join('%s %s%% (%s)' % (x.label, short(x.percent, True), sigma(x.sigma)) for x in some)


def everything(data):
    """the whole output."""
    counts.check_integers()
    ours = Ours()
    lines = compare.lines(ours.values, ours.uncertainty(), data)
    out = ['CHAIN THEORY: 195 values from %d inputs of %.2f bits. No measured number enters, but for those of the '
           'nuclei in helium, deuterium, and lithium.'
           % (len(INPUTS), bits()),
           'Measured values: %s as of %s.'
           % ('the published averages' if data == 'published' else 'the latest data', AS_OF), '',
           'percent       ours less the measured, over the measured',
           'sigma_exp     ours less the measured, over the uncertainty of the measurement alone',
           '+, (+)        this uncertainty rests on a calculation, or in part on one',
           'o             our calculation is the less precise side, and the value stands apart, by its percentage',
           '-             in no chi-squared: ' + ';\n              '.join(
               '%s, %s' % (k, why) for k, why in compare.LEFT_OUT.items()),
           'borrowed      the kinds of published calculations on which the value rests, those whose change by 1%',
           '              moves it by more than a tenth of its uncertainty, or by 0.1%; little: by less;',
           '              nothing: not at all (python3 chain_theory.py NAME lists them)']
    for name in (CONSTANTS, FOLLOW, FURTHER):
        some = compare.of_list(lines, name)
        out += ['', name.upper()] + table(some)
    out += ['', 'CHI-SQUARED, by the uncertainties of the measurements alone, with their published correlations']
    by_list = {name: [x for x in lines if x.group in groups] for name, groups in LISTS.items()}
    both = by_list[CONSTANTS] + by_list[FOLLOW]
    for name, some in ((CONSTANTS, by_list[CONSTANTS]), (FOLLOW, by_list[FOLLOW]), ('the 60', both)):
        out += summary(name, some, ours.values, data)
    for group in LISTS[FURTHER]:
        out += summary('  ' + group, [x for x in lines if x.group == group], ours.values, data)
    out += summary('everything else', by_list[FURTHER], ours.values, data) + summary('all', lines, ours.values,
            data)
    out += ['', 'APART, the values for which our calculation is the less precise side:',
            *wrapped('of the 60: ' + apart(both)), *wrapped('of the others: ' + apart(by_list[FURTHER]))]
    return ours, lines, out + ([''] + standards(lines, ours.values) if data == 'latest' else [])


def standards(lines, values):
    """the standard theories on the same rows."""
    fit = standard.fit()
    by_group = {g: compare.total([x for x in lines if x.group == g], values)[0]
                for g in {r.group for r in ROWS}}
    weak = standard.electroweak()
    same = sum(x for g, x in by_group.items() if g not in (
        'the 30 constants', 'the proton', 'the electroweak fit', 'the later universe'))
    later = by_group['the later universe']
    everything_else = sum(by_group[g] for g in LISTS[FURTHER]) - later + fit['later']
    return ['THE STANDARD THEORIES ON THE SAME ROWS, with their constants fitted (chi-squared)',
            '  the later universe: LambdaCDM, fitted to it and to the microwave background, %.1f; ours %.1f, with '
            'nothing fitted' % (fit['later'], later),
            '  the five values of the microwave background: %.1f by the same fit' % fit['sky'],
            '  the electroweak fit: %.1f by the published fit; ours %.1f'
            % (weak, by_group['the electroweak fit']),
            '  the other rows: taken as equal to ours, by estimate and not by a fit, %.1f' % same,
            '  everything else %.0f, where ours is %.0f; all %.0f, where ours is %.0f'
            % (everything_else, sum(by_group[g] for g in LISTS[FURTHER]),
               same + weak + fit['later'] + fit['sky'], compare.total(lines, values)[0])]


def one(key, data):
    """one value with its chain of steps."""
    ours = Ours()
    line = next(x for x in compare.lines(ours.values, ours.uncertainty(), data) if x.key == key)
    source = full_source(line.source).rstrip('.')
    out = table([line]) + ['', *wrapped('The measured value: %s. Source: %s.' % (line.how, source), '', '    '), '',
                           'The chain of steps:']
    out += [part for text in steps.describe(key, ours) for part in wrapped(text)]
    entries = rests.of(key)
    out += ['', 'Borrowed numbers that move it by more than a tenth of the uncertainty, or by 0.1%, if they change '
            'by 1%:' if entries else
            'No borrowed number moves it by a tenth of the uncertainty, or by 0.1%, if it changes by 1%.']
    for name in entries:
        e = borrowed.TABLE[name]
        out += wrapped('%-16s %-12s %-10s %s (%s)' % (name, value_of(name), e.kind, e.what, e.source))
    return out


def full_source(text):
    """a source with each key replaced by its full reference."""
    text = re.sub(r', (?=arXiv:|(?:%s)\b)' % '|'.join(REFERENCES), '; ', text)
    return re.sub(r'\b[a-z][a-z0-9_]+', lambda m: REFERENCES.get(m.group(), m.group()).rstrip('.'), text)


def value_of(name):
    """a borrowed value as text."""
    value = borrowed.TABLE[name].value
    return 'a function' if value is None else '%.6g' % value


def write_csv(path, lines):
    """the table as a file."""
    with open(path, 'w', newline='', encoding='utf8') as f:
        w = csv.writer(f)
        w.writerow(['key', 'value', 'group', 'ours', 'our own uncertainty', 'measured', 'its uncertainty',
                    'percent', 'sigma_exp', 'side', 'uncertainty rests on a calculation', 'source',
                    'what was done'])
        for x in lines:
            numbers = ['' if isnan(z) else '%.10g' % z for z in (x.ours, x.own, x.measured, x.error, x.percent,
                    x.sigma)]
            w.writerow([x.key, x.label, x.group] + numbers + ['experiment' if x.tested else 'ours', x.dagger,
                    x.source, x.how])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('names', nargs='*')
    for option in ('--list', '--published', '--borrowed', '--rests'):
        parser.add_argument(option, action='store_true')
    parser.add_argument('--csv', metavar='FILE')
    parser.add_argument('--check', nargs='?', const='', metavar='DIR')
    parser.add_argument('--full', action='store_true')
    a = parser.parse_args()
    data, known = 'published' if a.published else 'latest', [row.key for row in ROWS]
    unknown = [name for name in a.names if name not in known]
    if unknown:
        sys.exit('no value has the name %s; python3 chain_theory.py --list gives all names' % ', '.join(unknown))
    if a.list:
        out = ['%-18s %s (%s)' % row for row in ROWS]
    elif a.borrowed:
        out = ['name, value, uncertainty, and kind; what it is (source); the values that use it']
        for k, e in borrowed.TABLE.items():
            error = '%.3g' % e.error if isinstance(e.error, float) else e.error
            out += ['', '%-18s %-12s %-28s %s' % (k, value_of(k), error, e.kind),
                    *wrapped('%s (%s)' % (e.what, e.source), '    '),
                    *wrapped('used by: ' + rests.users(k), '    ')]
    elif a.rests:
        found, untouched = rests.compute(Ours())
        out = [part for name, users in found.items()
               for part in wrapped('%-18s %s' % (name, users), '', ' '*19)]
        out += ['', *wrapped('moved by no borrowed number at all: ' + untouched, '')]
        same = found == rests.RESTS and untouched == rests.UNTOUCHED
        out += ['', 'as listed in comparison/rests.py' if same else 'NOT as listed in comparison/rests.py']
    elif a.check is not None:
        from comparison import paper
        out, bad = paper.check(a.check)
        print('\n'.join(out), flush=True)
        if a.full:
            from checks import run
            print('\nTHE NUMBERS TYPED IN THE SUPPLEMENT, computed section by section (each number in checks/out/)')
            bad += run.main([], sections=True, paper=a.check or None)
        sys.exit(1 if bad else 0)
    elif a.names:
        out = [text for name in a.names for text in one(name, data) + ['']]
    else:
        _, lines, out = everything(data)
        if a.csv:
            write_csv(a.csv, lines)
    print('\n'.join(out))


if __name__ == '__main__':
    main()
