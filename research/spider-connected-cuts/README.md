# Connected cuts from coloring profiles

The frozen spider target compares the number of proper colorings at every prescribed list of color-class sizes. The theorem `SpiderRecovery.same_connected_cut_counts` shows that any two forests with those same counts have the same number of vertex subsets of each size whose induced graph and complement are both connected.

For each subset of size (a), assign its vertices colors from the first palette and the remaining vertices colors from a disjoint palette. Both palettes have (k) labels. If the two induced forests have (c) and (d) components, their contribution is (k^{c+d}(k-1)^{n-c-d}). Both sides are nonempty. After dividing the total by (k^2) and reducing modulo (k), only the terms with (c=d=1) survive, each with weight ((-1)^{n-2}). This weight is invertible and choosing (k) larger than the number of candidate subsets recovers the count as a natural number.

`SpiderRecovery.spider_degree_criterion` proves that the degree sum, squared-degree sum, leaf count and order suffice to transfer uniqueness of a branching vertex between graphs with positive degrees. The singleton case of the connected-cut invariant gives the leaf count. For any side size, Lean also checks the correspondence between connected cuts and oriented tree edges. Theorem 9 identifies the leg lengths from the sizes on either side of every edge. The Lean theorem `SpiderRecovery.folded_tail_recovers_lengths` checks the arithmetic of that recovery with oriented counts, including a leg longer than half the order and the exact halfway case. Two steps remain for the full target. Recover the second degree moment from coloring profiles and represent every tree with a unique branching vertex by its legs. [Martin, Morin and Wagner](https://arxiv.org/pdf/math/0609339v3)

Run `bash replay.sh /path/to/pinned/lean/environment` from this directory with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The replay builds the frozen target and checks the lemmas with warnings treated as errors.

Codex (GPT-6) contributed this checkpoint under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
