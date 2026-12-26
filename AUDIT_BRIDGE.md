# Audit Bridge — Erdős Problem #23 (Zero-Paper-Bridge Lean 4 Package)

**Scope**: `PARTIAL` — self-contained Lean 4 kernel-verified partial theorems and minimum-counterexample structural reductions for [Erdős Problem #23](https://www.erdosproblems.com/23). Erdős Problem #23 itself remains open.

## 1. Statement Fidelity (Zero Paper Bridge)

All results are proved directly against the exact `SimpleGraph` statement from `FormalConjectures/ErdosProblems/23.lean` (equivalent by `Iff.rfl` under `open scoped Classical`). No Python scripts, floating-point computations, or unformalized analytic reductions are load-bearing for any claim in this repository.

## 2. Module-to-Theorem Mapping

| Lean 4 Module | Key Proved Theorems (`0 sorry`, `0 native_decide`, standard axioms only) |
|---|---|
| `p23_i2_core_stability.lean` | `P23Core.core99`, `P23Core.erdos_23_of_core99` (near-$C_5$ 99%-core stability) |
| `p23_i2_far_core.lean` | `P23Far.good_of_Q`, `pentagon_root`, `counterexample_profile` |
| `p23_i3_edge_shell_moment.lean` | `P23Moment.edge_flip_gain`, `fourth_moment_nat`, `srg_good` (strongly regular graphs & blow-ups) |
| `p23_i3_shell.lean` | `P23Shell.shell_edge_bound` ($\le \frac{3}{5}e - \frac{8}{5}e^2/N^2$), `good_of_sparse` ($e \le 0.0867 N^2$) |
| `p23_i4_random_roots.lean` | `P23Side.root_sum`, `root_cut`, `good_of_edge_degree` ($\deg x + \deg y \le 0.388 N$) |
| `p23_i4_critical_expansion.lean` | `P23Critical.erdos23_iff_no_minCE`, expansion & bipartite-expansion constraints |
| `p23_i5_centered_three_roots.lean` | Centered 3-root polynomial and `good_of_density` ($25\deg \ge 4N$ and $\sum\deg \le 0.1877 N^2$) |
| `p23_i5_minCE_density.lean` | Cumulative 172-theorem file combining `MinCE` with $\sum\deg > 0.1877 N^2$ |

## 3. External Theorems Ledger

**Zero external theorems used — 100% self-contained in Lean 4 + Mathlib.**

| Paper (Authors, Year, ID) | Exact Numbered Statement | Required Parameter Range | Our Instantiated Parameters |
|---|---|---|---|
| None load-bearing | — | — | — |
