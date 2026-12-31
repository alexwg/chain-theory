#!/usr/bin/env python3
r"""Write the rows of the Supplement's table "What each result of Part R needs" from what Lean finds in the theorems' statements.

  lake env lean ChainTheory/Needs.lean > needs.txt      after the build
  python3 needs_table.py needs.txt > rows.tex

Lean gives the names of the hypotheses. This script only puts words and places of the paper beside them, and it stops at a name
that it does not know, so no hypothesis can be left out of the table. Standard library only.
"""
import re, sys

RESULTS = [  # the theorems of a row, in the order of the table, and the row's text
 (["measured"], r"a measured value is the running of its value at the bit scale, \lean{measured}"),
 (["color"], r"$\alpha_{s}=2\alpha$ at the bit scale, \lean{color}"),
 (["born"], r"Born's weights at unequal amplitudes, \lean{born}"),
 (["generations"], r"three generations, and no pairs of relics, \lean{generations}"),
 (["newton", "entropy"], r"$G=a/4\ln2$, Eq.~(\ref{eq:G}), \lean{newton}; $S=A/4G$, \lean{entropy}"),
 (["dark", "coupling_link"], r"which links are dark, \lean{dark}; the link of $\alpha(0)$, \lean{coupling_link}"),
 (["quark_counts"], r"the open colors and the configurations of the quarks, \lean{quark_counts}"),
 (["type_kept"], r"an end keeps its orientation along a line that no measurement meets, \lean{type_kept}"),
 (["shared_count"], r"the count that the networks share, $67$, \lean{shared_count}"),
 (["neutrino_matrix"], r"the neutrinos' matrix, Eq.~(\ref{eq:csd3}), \lean{neutrino_matrix}"),
 (["plasma"], r"the plasma's energy at the start, \lean{plasma}"),
 (["flat"], r"space flat to a part in $2^{16}$, \lean{flat}"),
 (["fine_structure"], r"the value of $\alpha(0)$, Eq.~(\ref{eq:alpha}), \lean{fine_structure}"),
 (["muon"], r"$m_{\mu}/m_{e}$, Eq.~(\ref{eq:muon}), \lean{muon}"),
 (["newton_by_light"], r"the size of $G$, Eq.~(\ref{eq:lightG}), \lean{newton_by_light}"),
 (["weak_angle"], r"$g_{2}$, $g'$, and $\sin^{2}\theta_{W}$ at the bit scale, Eq.~(\ref{eq:weak}), \lean{weak_angle}"),
 (["open_order", "qubit_order"], r"two open orders add up to one network turned by a sixth, \lean{open_order}, and at a qubit to nothing, \lean{qubit_order}"),
 (["harmonic", "plateau"], r"the plateau, Eq.~(\ref{eq:plateau}), \lean{plateau}"),
 (["zero_of_the_plateau"], r"$j_{\mathrm{end}}=4\pi\cdot12^{8}$, Eq.~(\ref{eq:mend}), \lean{zero_of_the_plateau}"),
 (["end_of_inflation"], r"$N_{e}e^{-\Delta S_{X}}=12$, Eq.~(\ref{eq:end}), \lean{end_of_inflation}"),
 (["relics"], r"$24\,e^{-\Delta S_{X}}$ relics, \lean{relics}"),
 (["matter_excess"], r"twelve units of $B-L$ of one sign, \lean{matter_excess}"),
 (["cosmological_constant"], r"$G\Lambda$, Eq.~(\ref{eq:Nt}), \lean{cosmological_constant}"),
]
NONE = ["tilt"]   # a result with no hypothesis: Part Q's
INPUTS = {"light": "light", "place": "size", "order": "rings", "whole": "whole", "once": "end"}   # the paper's label of each
STEPS = {
 "fields": r"between records, a body is a local field",
 "pairCuts": r"the pair in a cloud cuts it off (Lemma~\ref{lem:s-cloud-body})",
 "bodyWays": r"a body's ways are its $S_{1}$ squared (Theorem~\ref{thm:s-numbers})",
 "massIdentity": r"the mass identity, with the cloud as a factor (Lemma~\ref{lem:s-cloud-factor})",
 "strand": r"Proposition~\ref{prop:strand}",
 "weakPair": r"the weak pair shares the unit of charge alike",
 "sameCharge": r"the dressing leaves the unit of charge as it is",
 "closedQubit": r"the closed qubit's energy and its two bits",
 "magnet": r"at its own place a qubit responds as a magnet",
 "opens": r"it opens at the price of its bits",
 "filtered": r"a state is one end of a filtered pair",
 "mirrors": r"Proposition~\ref{prop:mirrors}",
 "relicHasNoType": r"a relic has no orientation",
 "unitOfArea": r"the unit of area",
 "areaLaw": r"the area law",
 "measurementBound": r"Proposition~\ref{prop:readcap}",
 "lightWays": r"the ways of light are the count (Lemma~\ref{a:lem:s-crossing})",
 "oneState": r"a corner whose every copy is taken is one state",
 "corners": r"the measurements that reach the color corner (Lemma~\ref{lem:s-corners})",
 "ends": r"Proposition~\ref{prop:type}",
 "sharedCount": r"Lemma~\ref{lem:s-shared}",
 "thirdOfATurn": r"a turn at a qutrit is a third",
 "halfATurn": r"a turn at a qubit is a half",
 "ringCloses": r"the outcome that joins the ring up",
 "ring": r"the ring's nine states and its handedness (Lemma~\ref{lem:s-ring-site})",
 "quantum": r"one wave to an $e$-fold",
 "oneSource": r"the end is the only source of the slope of the energy",
 "endsAtZero": r"what condenses once ends at the plateau's zero (Lemmas~\ref{lem:s-told-end} and~\ref{lem:s-where-ended})",
 "eachPlacement": r"by the end, each placement has had one closing (Lemma~\ref{lem:s-left})",
 "fullRelic": r"the relic's own sphere (Lemma~\ref{lem:s-plateau-zero})",
 "relicPrice": r"the relic's price",
 "closing": r"what a closing leaves",
 "bitsServe": r"a closing spends a bit, and the bits serve the placements alike",
 "oneEach": r"one unit to a closing",
 "oneSign": r"one sign for all closings",
 "beganEarly": r"the early start",
 "stretched": r"how expansion thins a curvature",
 "allHeat": r"all of the energy becomes heat (Lemma~\ref{lem:s-heat-time})",
 "lastPhoton": r"light passes once in an $e$-fold, at $\alpha(0)$ (Lemma~\ref{lem:s-told-once})",
 "fromTwoDocks": r"the path starts at the electron's count (Lemma~\ref{lem:s-closed-count})",
 "dockToDock": r"the passages of light from dock to dock (Lemma~\ref{lem:s-light-home})",
 "bothFree": r"what shuts a measurement out (Lemma~\ref{lem:s-reads-end})",
}
CITED = {"unruh": "Unruh", "jacobson": "Raychaudhuri and Jacobson", "friedmann": "Friedmann", "hubbleSphere": "the horizon's sphere",
         "deSitter": "de~Sitter"}

def main(path):
    needs = {}
    for line in open(path, encoding="utf-8"):
        m = re.match(r"(?:.*info: )?(\w+):((?: (?:Input|Step|Cited)\.\w+)*)\s*$", line.strip())
        if m: needs[m[1]] = m[2].split()
    listed = [r for names, _ in RESULTS for r in names] + NONE
    if sorted(listed) != sorted(needs): sys.exit(f"the results differ: {sorted(set(listed) ^ set(needs))}")
    for names, text in RESULTS:
        used = list(dict.fromkeys(h for r in names for h in needs[r]))
        def words(kind, table):
            keys = [h.split(".")[1] for h in used if h.startswith(kind + ".")]
            unknown = [k for k in keys if k not in table]
            if unknown: sys.exit(f"no words for {kind}.{unknown[0]}")
            return [table[k] for k in table if k in keys]
        inputs = ", ".join(r"\ref{st:%s}" % l for l in words("Input", INPUTS)) or "---"
        print(" & ".join([text, inputs, "; ".join(words("Step", STEPS)) or "---", "; ".join(words("Cited", CITED)) or "---"]) + r" \\")

if __name__ == "__main__":
    if len(sys.argv) != 2: sys.exit(__doc__)
    main(sys.argv[1])
