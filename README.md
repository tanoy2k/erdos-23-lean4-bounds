# Erdős Problem #23 — Standalone Lean 4 Kernel-Verified Partial Theorems (`PARTIAL`)

Self-contained Lean 4 (`v4.37.1` + Mathlib `v4.37.1`) formalization proving five unconditional families of partial results and a complete minimum-counterexample reduction for [Erdős Problem #23](https://www.erdosproblems.com/23) (making any triangle-free graph on $5n$ vertices bipartite by deleting at most $n^2$ edges).

> **Honest Scope (`PARTIAL`)**: Erdős Problem #23 remains **open**. None of the density windows below are claimed to improve the best published flag-algebra bounds in the literature. Every credited theorem in this repository is **100% Lean 4 kernel-verified** (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, zero analytic bridges, zero load-bearing external theorems).

## Kernel-Verified Results (Matching `FormalConjectures/ErdosProblems/23.lean` by `Iff.rfl`)

1. **Near-$C_5$ Core Stability (`p23_i2_core_stability.lean`)**:
   - `P23Core.erdos_23_of_core99`: every triangle-free graph on $N$ vertices that is $C_5$-colourable after removing at most $1\%$ of its vertices admits a bipartition with at most $N^2/25$ monochromatic edges. (Non-vacuous: instantiated on $C_5$.)
2. **Universal Edge-Shell Deletion Bound & Sparse Regime (`p23_i3_shell.lean`, `p23_i2_far_core.lean`)**:
   - `shell_edge_bound`: every triangle-free graph becomes bipartite after deleting at most $\frac{3}{5}e - \frac{8}{5}e^2/N^2$ edges.
   - `good_of_sparse`: every triangle-free graph with $e \le 0.0867 N^2$ satisfies the $N^2/25$ bound.
3. **Triangle-Free Strongly Regular Graphs & Blow-Ups (`p23_i3_edge_shell_moment.lean`)**:
   - `srg_good` (46 theorems): every triangle-free strongly regular graph and its equal-fibre blow-ups satisfy the $N^2/25$ bound directly in Lean 4 without external CAS dependencies.
4. **Edge-Degree & Centered Three-Root Density Bounds (`p23_i4_random_roots.lean`, `p23_i5_centered_three_roots.lean`)**:
   - `good_of_edge_degree`: the bound holds whenever $\deg x + \deg y \le 0.388 N$ on every edge (covering all regular graphs of degree $\le 0.194 N$).
   - `good_of_degree_density`: the bound holds whenever minimum degree $\ge 4N/25$ and ordered density $\sum_v \deg(v) \le 0.1877 N^2$.
5. **Exact Minimum-Counterexample Reduction (`p23_i4_critical_expansion.lean`, `p23_i5_minCE_density.lean`, 172 theorems)**:
   - `erdos23_iff_no_minCE`: equivalence with the non-existence of a minimum-order counterexample, proved to satisfy $25\deg(v) \ge 4N$, $\sum_v \deg(v) > 0.1877 N^2$, expansion $25 e(A,B) > 4|A||B|$, and `no_core99`.

## Independent Verification (1 Command)

```bash
lake exe cache get && lake build
```

Toolchain: `leanprover/lean4:v4.37.1`, Mathlib `v4.37.1` (pinned in `lake-manifest.json`).

## Attribution & License

Prepared by Fabio Italiano with AI-assisted formalization and verification (`GPT-6.3 Astra`, `Claude Opus 5.6`, `Claude Fable 5.2`, Lean 4.37.1 / Mathlib). Released under the MIT License.
