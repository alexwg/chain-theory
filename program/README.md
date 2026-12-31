# Chain Theory: the program

This program computes 195 values of physics from the counts that the paper derives from the seven inputs of Chain
Theory's postulate, 11.64 bits in all, and compares each with its measurement. No measured number enters the computation, but for those of the nuclei in
primordial helium, deuterium, and lithium.

## How to run it

    python3 -m pip install numpy scipy
    python3 chain_theory.py

The program needs Python 3, numpy, and scipy (Python 3.13, numpy 2.5, and scipy 1.18 gave the numbers of the paper).
It takes about half a minute on one core, uses no network, and can be started from any folder. Three scripts in
`checks/sections/` also need mpmath.

| Command | What it gives |
|---|---|
| `python3 chain_theory.py` | the 30 constants, the 30 values that follow from them, and 135 further values, each beside its measurement, the largest differences first; chi-squared; the standard theories on the same rows |
| `python3 chain_theory.py m_tau H_0` | these values alone, each with its chain of steps from the postulate, the equations of the paper, and what it borrows |
| `python3 chain_theory.py --list` | the names of all values |
| `python3 chain_theory.py --csv FILE` | the table as a file |
| `python3 chain_theory.py --published` | the same table, with the published averages in the place of the latest data |
| `python3 chain_theory.py --borrowed` | every number that is taken from the calculations of others, its uncertainty, its source, and the values that use it |
| `python3 chain_theory.py --rests` | the same list of uses, computed anew by a change of each borrowed number (two minutes) |
| `python3 chain_theory.py --check [DIR]` | the numbers and tables of the paper, compared with the run (one minute); `DIR` holds the paper's source, `../paper` by default |
| `python3 chain_theory.py --check [DIR] --full` | the same, and then the numbers that are typed in the Supplement (ten to fifteen minutes) |
| `python3 test_no_measured_number.py` | the test that no measured number enters the theory (one to two minutes) |

The programs in `checks/` each answer one question of the paper:

| Command | What it answers |
|---|---|
| `python3 checks/run.py` | runs all the checks below and says which pass (fifteen minutes); `--sections` runs those of the Supplement's sections alone |
| `python3 checks/bits.py` | the inputs in bits, for Chain Theory and for the standard theories, and their ratio |
| `python3 checks/what_rests.py` | which constant takes the value of another, which share a count, and what moves when one is taken from its measurement, compared with the paper's table and figure (five minutes) |
| `python3 checks/choices.py` | chi-squared with other choices of the data and with other assumptions |
| `python3 checks/orders.py` | the effect of each known order of the running and of each matching |
| `python3 checks/quarks.py` | the masses of the quarks, run with another strong coupling |
| `python3 checks/newton.py` | G beside each of its seventeen measurements and their means |
| `python3 checks/lifetimes.py` | the lifetimes of the b hadrons, from the coefficients of their four sources |
| `python3 checks/sections/s24_decays.py` | the typed numbers of one part of the Supplement, each with its passage, as printed and as computed; there is one script for each part |

## What goes in

- **Inputs.** The seven clauses of the postulate, with their prices in bits, are in `theory/inputs.py`. The mass of the
  electron is the unit and no input. The temperature of the microwave background is no input either. It says only when
  we look.
- **Borrowed.** What others have calculated and this program does not calculate again is in `theory/borrowed.py`: loops
  of the Standard Model, lattice QCD, networks of nuclear reactions, the rates of reactions in the hot plasma, and a few
  models. Each entry has its uncertainty and its source. Many of these results are published at measured masses or
  couplings. The program carries them from there to its own masses and couplings, so the measured ones drop out. The
  test moves each of these by 10% and finds the values unmoved. Some small terms are published without a slope, and
  they are used as published, at measured masses within 1% of ours (item 5 at the head of `theory/borrowed.py`). Other
  small terms rest on data or on a model, such as the next orders of the hadrons' share in the muon's moment. We
  estimate each of them at less than a tenth of the uncertainty of its value.
- **Measured.** The measured values are only in `comparison/measured.py`, with their sources, as of 28 December 2026.
  Nothing in `theory/` reads this file. A few measured numbers stand on both sides of a comparison, such as the unit of
  energy and the phase space of the neutron, and the file lists them by name.

Helium, deuterium, and lithium rest on measurements that cannot be taken out. Their networks of reactions use the
measured difference of the masses of the neutron and the proton, the binding of the deuteron, and nuclear rates. These
three values test the expansion of the universe and not the theory of nuclei.

## How to read the table

`ours` is the computed value and `our own` the uncertainty of the computation. `percent` and `sigma_exp` give our value
less the measured one, in percent and in units of the measurement's uncertainty alone. An `o` marks a value whose
computation is less precise than its measurement. Such a value is in no chi-squared and is listed apart, by its
percentage. A `+` marks a measured uncertainty that rests on a calculation, in whole or in part.

The 30 constants and the 30 values that follow from them agree with the data (chi-squared 52.7 for 53, p = 0.49). The
further values do not (chi-squared 244 for 89). Half of this is from the later universe, and the largest part is from
the direct measurements of the Hubble constant. The standard theories, with their constants fitted, have 189 for the
same rows. Of these 189, 123 are from rows that are taken as equal to ours, by estimate and not by a fit.

## How the comparison works

`comparison/values.py` lists the 195 values, and `comparison/compare.py` divides each difference by the uncertainty of
the measurement. `comparison/steps.py` holds the chain of steps of each value, and `comparison/standard.py` fits
LambdaCDM to the same rows.

`--check` reads the paper's source in `../paper`. It compares three kinds of numbers with the run: those that the text
takes from the file `numbers.tex`, those of the tables, and those that are typed in the text. It prints
each number that disagrees, and it names each number of this file that the program does not give. With `--full`, the
scripts of `checks/sections/` also compute the typed numbers of the Supplement again.

Comments and docstrings point to the paper by the labels of its source, such as `eq:alpha` or `tab:readings`. The file
`labels.tsv` gives the printed number of each label, and the printed output uses these numbers.

## The files

    chain_theory.py               the command
    test_no_measured_number.py    the test
    references.py                 the works that the numbers are taken from
    theory/       the computation: inputs, counts, gravity, running, masses, mixing, neutrinos, decays, solution,
                  asymmetry, cosmology, hadrons, uncertainties; borrowed, what others have calculated; register, the
                  constants with their sources
    comparison/   the measured values and the comparison: measured, values, compare, standard, steps, rests; and for
                  --check paper, typed, at_measured, horizon, texlabels
    checks/       the programs of the second table; sections/ has one script for each part of the Supplement; the
                  output goes to checks/out/
    labels.tsv    the printed number of each label of the paper

Two files show the theory in short. The integers in `theory/counts.py` give the couplings and the masses, and
`theory/solution.py` solves for the couplings, the masses, and the weak scale together.

## What is not in it

- The proofs, the figures, and the Lean library of the paper.
- The numbers of the paper that `--check` lists as not given by this program, and the numbers of the Supplement that
  `checks/sections/README` names.
- One small step in the direct CP violation of the kaon, epsilon'. The amplitudes from the lattice are taken at the
  Wilson coefficients of the Standard Model and are not carried to ours. The step is far below their uncertainty.

One number is estimated and not computed, the few percent of a perturbation that are never known. They lower A_s by
0.4(2)%.
