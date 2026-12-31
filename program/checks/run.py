#!/usr/bin/env python3
"""run.py [--sections] [--paper FOLDER] [NAME ...]: runs the checks of this folder, or those that are named, and says
which pass. --sections: the scripts of sections/ alone.

A check passes if it ends with the exit code 0. The output of each goes to checks/out/NAME.txt. The folder sections/
has a script for each part of the Supplement, which computes the numbers typed there. It prints one line for each
number, "place | what | printed | computed | verdict", and ends with 1 if a number does not agree. These scripts run
last. FOLDER: the folder of the paper's source (../paper by default).
"""
import argparse
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOT_CHECKS = ('run', 'take_paper')
TAKES_FOLDER = ('bits', 'what_rests')


def main(names, sections=False, paper=None):
    """runs the checks; returns 1 if one does not pass."""
    paper = str(Path(paper or HERE.parent.parent/'paper').resolve())
    scripts = ([] if sections else sorted(HERE.glob('*.py'))) + sorted((HERE/'sections').glob('s[0-9]*.py'))
    known = {p.stem: p for p in scripts if p.stem not in NOT_CHECKS}
    unknown = [name for name in names if name not in known]
    if unknown:
        sys.exit('no check named %s; there are %s' % (', '.join(unknown), ', '.join(known)))
    (HERE/'out').mkdir(exist_ok=True)
    failed = 0
    for name in names or known:
        begin = time.time()
        with open(HERE/'out'/(name + '.txt'), 'w', encoding='utf8') as f:
            folder = [paper] if name in TAKES_FOLDER else []
            code = subprocess.run([sys.executable, '-B', '-W', 'ignore', str(known[name]), *folder], stdout=f,
                                  stderr=subprocess.STDOUT, env=dict(os.environ, PAPER=paper)).returncode
        failed += code != 0
        last = (HERE/'out'/(name + '.txt')).read_text(encoding='utf8').strip().split('\n')[-1]
        print('%-6s %-28s %4.0f s  %s' % ('ok' if code == 0 else 'FAILS', name, time.time() - begin,
                                          last if 'sections' in known[name].parts else ''), flush=True)
    return 1 if failed else 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('names', nargs='*')
    parser.add_argument('--sections', action='store_true')
    parser.add_argument('--paper', metavar='FOLDER')
    a = parser.parse_args()
    sys.exit(main(a.names, a.sections, a.paper))
