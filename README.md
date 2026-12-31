# The Standard Model, Gravity, and Cosmology from Entangled Pairs

A. D. Wissner-Gross · alexwg@post.harvard.edu · [www.alexwg.org](https://www.alexwg.org) · [ORCID 0000-0002-4818-7674](https://orcid.org/0000-0002-4818-7674)

**[Paper with Supplemental Material (PDF)](paper/entangled-pairs.pdf)** · [doi:10.5281/zenodo.25836254](https://doi.org/10.5281/zenodo.25836254) · [Source](paper/) · [Program](program/) · [Table of all comparisons (CSV)](comparisons.csv) · [Lean 4 library](lean/)

## Abstract

In the spirit of Wheeler’s “it from bit,” we present Chain Theory, an emerging quantum information theory of the Standard Model, gravity, and cosmology. We start from a single postulate, with no fitted constant or continuous parameter, that everything is made of entangled pairs, distinguished and weighted only by entanglement swaps. We derive 30 constants: the 18 free dimensionless parameters of the Standard Model, the 6 measured neutrino parameters, the gravitational constant G, and the 5 cosmological ΛCDM parameters. We obtain 27 within 2σ<sub>exp</sub> and the other 3 within 0.07%. Some 160 more values follow, from hadron masses to cosmic distances, two-thirds within 2σ<sub>exp</sub>. The most precisely verified, all within 0.6σ<sub>exp</sub>, are the fine-structure constant to ten digits, α(0) = (79+48√2+42√3+3√6)/31104, the proton mass to eleven, m<sub>p</sub>/m<sub>e</sub> = (2871/67)<sup>2</sup>(1−α<sup>3</sup>)[1−α<sup>3</sup>−α<sup>2</sup>(1−α)/3], and the muon mass to eight, m<sub>μ</sub>/m<sub>e</sub> = (963/67)<sup>2</sup>e<sup>3α<sub>eff</sub>(m<sub>μ</sub>)/8π</sup>. Our theory yields quantum mechanics, 3+1 spacetime, general relativity, and quantum field theory; the Standard Model, with its Lagrangian and Feynman rules, gauge group (SU(3)×SU(2)×U(1))/Z<sub>6</sub>, three anomaly-free generations, particles as hidden networks of pairs, and normally ordered Majorana neutrinos; and cosmology with a finite beginning, inflation, w = −1, and a 9.8×10<sup>12</sup> GeV dark-matter relic. We propose answers to 25 open problems, including the hierarchy, strong CP (no axion), the old cosmological constant, and the matter excess. We predict δ = 264°, Σm<sub>ν</sub> = 59.3 meV, and Δm<sup>2</sup><sub>21</sub> = 7.54×10<sup>−5</sup> eV<sup>2</sup>. We estimate our theory to be about 20 times more parsimonious than the Standard Model, general relativity, and ΛCDM combined, because we compute constants they leave free.

![Our values against the measurements: on the left the 30 constants, on the right 30 values that follow from them; for each, the difference in the experiment's uncertainty, and in percent](paper/figures/comparison.svg)

*Fig. 2 of the paper: our values against the latest data, the most precise first in each group. Left, the 30 constants. Right, 30 values that follow from them. (a) The difference from the measurement in σ<sub>exp</sub>, the uncertainty of the measurement and not ours, linear to 3σ<sub>exp</sub> and logarithmic beyond. (b) The relative difference (dot), and the relative uncertainties of the measurement (gray) and, where we state one, of our value (black).*

## What is input, what is borrowed, what is measured

- **Input.** One postulate. Table V of the paper takes it clause by clause, and [`program/theory/inputs.py`](program/theory/inputs.py) holds the same list. The electron's mass is the unit, today's temperature of the microwave background gives the date, and one sign, that of the quarks' *CP* violation, says what we call matter.
- **Borrowed.** Mathematics that others have already worked out, such as the higher loops of the Standard Model and lattice QCD. We take these results over for convenience only. What they presuppose, quantum field theory and the Standard Model, the paper derives, so they add nothing to the input. They stand in one file, [`program/theory/borrowed.py`](program/theory/borrowed.py), each with its uncertainty and source, and the output says which values rest on them.
- **Measured.** The measurements stand in one file, [`program/comparison/measured.py`](program/comparison/measured.py), each with its source. Only the comparison reads it. A test looks for measured numbers on the theory's side. The one exception is primordial helium, deuterium, and lithium, whose published networks of nuclear reactions are built on measured properties of the nuclei.

## How to check it

In a copy of this repository, https://github.com/alexwg/chain-theory:

```
./build.sh program   # every value beside its measurement, then the test for measured numbers
./build.sh paper     # the paper, from its source
./build.sh lean      # the Lean library
```

| Part | It needs | It takes, on one core |
|---|---|---|
| `program` | Python 3 with numpy and scipy | 70 s |
| `paper` | TeX Live with REVTeX 4.2 and TikZ | 80 s |
| `lean` | Lean 4.35.0, pinned in `lean/lean-toolchain`, and no other library | about 17 min |

How well the values agree with the measurements stands in [`program/README.md`](program/README.md). One value alone, with the steps that it rests on:

```
cd program
python3 chain_theory.py m_mu
```

The Lean library checks many of the finite and exact steps of the paper, not the physics. The paper marks these results with a superscript L, and [`lean/README.md`](lean/README.md) lists each with its theorem.

Corrections and objections are welcome, by an issue on this repository or by e-mail.

## Citation

```bibtex
@misc{WissnerGross2026pairs,
  author    = {Wissner-Gross, A. D.},
  title     = {The Standard Model, Gravity, and Cosmology from Entangled Pairs},
  year      = {2026},
  version   = {1.0.0},
  url       = {https://github.com/alexwg/chain-theory},
  doi       = {10.5281/zenodo.25836254},
  note      = {Preprint}
}
```
