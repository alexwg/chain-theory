# The Standard Model, Gravity, and Cosmology from Entangled Pairs

| Path | What it is |
|---|---|
| `entangled-pairs.pdf` | the paper with its Supplemental Material (805 pages) |
| `entangled-pairs.tex` | the paper; it reads the other files. The bibliography is inline |
| `supplement.tex`, `model.tex`, `anatomies.tex` | the Supplemental Material |
| `numbers.tex` | the numbers that the text prints, one macro for each |
| `figures/` | figures and tables |

Also at [doi:10.5281/zenodo.25836254](https://doi.org/10.5281/zenodo.25836254). REVTeX 4.2 source. `../build.sh paper` runs `pdflatex entangled-pairs.tex` three times.

`python3 chain_theory.py --check` in [`program/`](../program/) holds the numbers of the text and the tables against a run of the program.

© 2026 A. D. Wissner-Gross. All rights reserved for the files in this folder ([`LICENSE`](LICENSE)). The license at the top of this repository covers the program and the Lean library.
