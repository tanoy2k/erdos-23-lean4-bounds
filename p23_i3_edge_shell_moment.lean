import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Erdős 23: edge-shell cuts, fourth moments, and triangle-free strongly regular graphs

Partial results; NOT the full conjecture.  The `P23MomentCore` section excerpts `P23Core` from
`p23_i2_core_stability.lean`.  Main theorems (namespace `P23Moment`): `flip_gain`,
`edge_flip_gain`, `shell_sum`, `fourth_moment_criterion`, `fourth_moment_nat`,
`regular_shell_average`, `regular_variance`, `regular_low_degree`, `srg_krein`, `srg_good`,
`good_of_uniform_hom`, `erdos_23_of_srg_blowup`, `erdos_23_of_fourth_moment`.
-/

open Finset

namespace P23MomentCore

open scoped Classical in
/-- Ordered number of monochromatic adjacent pairs. -/
noncomputable def mono {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool) : ℝ :=
  ∑ u, ∑ v, if G.Adj u v ∧ c u = c v then 1 else 0

open scoped Classical in
theorem cut_transfer {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      2 * ((G.edgeFinset \ H.edgeFinset).card : ℝ) = mono G c := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ c u ≠ c v
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => h.2 rfl⟩ }
  let F : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ c u = c v
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  refine ⟨H, fun u v h => h.1, ?_, ?_⟩
  · have := (SimpleGraph.Coloring.mk (G := H) c (fun {u v} h => h.2)).colorable
    simpa [SimpleGraph.IsBipartite] using this
  · have e : ∀ s : Finset (Sym2 V), (∀ x, x ∈ s ↔ x ∈ G.edgeSet ∧ x ∉ H.edgeSet) →
        s = F.edgeFinset := by
      intro s hs
      ext x
      rw [hs]
      induction x using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, H, F]
        tauto
    refine Eq.trans (congrArg (fun s : Finset (Sym2 V) => 2 * (s.card : ℝ)) (e _ ?_)) ?_
    · intro x
      exact mem_sdiff.trans (and_congr (@Set.mem_toFinset _ G.edgeSet (_) x)
        (not_congr (@Set.mem_toFinset _ H.edgeSet (_) x)))
    have h := F.sum_degrees_eq_twice_card_edges
    have h' : (∑ u, (F.degree u : ℝ)) = 2 * (F.edgeFinset.card : ℝ) := by exact_mod_cast h
    rw [← h', mono]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp [F]

theorem no_triangle {V : Type*} {G : SimpleGraph V} (h : G.CliqueFree 3) {u a b : V}
    (h1 : G.Adj u a) (h2 : G.Adj u b) (h3 : G.Adj a b) : False := by
  classical
  exact h {u, a, b} (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)

end P23MomentCore

namespace P23Moment
open P23MomentCore

/-- `G` has a 2-colouring with at most `|V|²/25` monochromatic edges (`mono` counts ordered pairs).
`Good.deletion` turns this into the FormalConjectures edge-deletion form. -/
def Good {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, mono G c ≤ 2 * (Fintype.card V : ℝ)^2 / 25

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem good_of_mono {c : V → Bool} (h : mono G c ≤ 2 * (Fintype.card V : ℝ)^2 / 25) : Good G :=
  ⟨c, h⟩

variable {G} in
open scoped Classical in
theorem Good.deletion (hg : Good G) : ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
    25 * (G.edgeFinset \ H.edgeFinset).card ≤ (Fintype.card V)^2 := by
  obtain ⟨c, h⟩ := hg
  obtain ⟨H, h1, h2, h3⟩ := cut_transfer G c
  refine ⟨H, h1, h2, ?_⟩
  rw [← h3] at h
  have h4 : (25:ℝ) * ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    linarith
  exact_mod_cast h4

open scoped Classical in
/-- Real adjacency matrix. -/
noncomputable def A (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- Degree. -/
noncomputable def dg (u : V) : ℝ := ∑ v, A G u v

/-- Codegree. -/
noncomputable def cd (u v : V) : ℝ := ∑ w, A G u w * A G w v

/-- Cut size of a (fractional) vertex set `s`. -/
noncomputable def cutv (s : V → ℝ) : ℝ := ∑ u, ∑ v, A G u v * (s u * (1 - s v))

variable {G}

open scoped Classical in
theorem A_symm (u v : V) : A G u v = A G v u := by
  by_cases h : G.Adj u v
  · simp [A, h, h.symm]
  · rw [A, A, ite_eq_right h, ite_eq_right fun h' => h h'.symm]
theorem A_pos {u v : V} (h : G.Adj u v) : A G u v = 1 := by simp [A, h]
theorem A_zero {u v : V} (h : ¬ G.Adj u v) : A G u v = 0 := by simp [A, h]
theorem A_self (u : V) : A G u u = 0 := A_zero (G.loopless.irrefl u)
theorem A_nonneg (u v : V) : 0 ≤ A G u v := by unfold A; split_ifs <;> norm_num
theorem A_sq (u v : V) : A G u v * A G u v = A G u v := by unfold A; split_ifs <;> norm_num

theorem cd_symm (u v : V) : cd G u v = cd G v u := by
  unfold cd; refine Finset.sum_congr rfl fun w _ => ?_
  rw [A_symm u w, A_symm w v, mul_comm]

theorem cd_self (u : V) : cd G u u = dg G u := by
  unfold cd dg; refine Finset.sum_congr rfl fun w _ => ?_
  rw [A_symm w u, A_sq]

theorem cd_adj (hG : G.CliqueFree 3) {u v : V} (h : G.Adj u v) : cd G u v = 0 := by
  unfold cd; refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h1 : G.Adj u w
  · rw [A_zero (fun h2 : G.Adj w v => no_triangle hG h1 h h2), mul_zero]
  · rw [A_zero h1, zero_mul]

theorem A_mul_cd (hG : G.CliqueFree 3) (u v : V) : A G u v * cd G u v = 0 := by
  by_cases h : G.Adj u v
  · rw [cd_adj hG h, mul_zero]
  · rw [A_zero h, zero_mul]

theorem dg_nonneg (u : V) : 0 ≤ dg G u := Finset.sum_nonneg fun _ _ => A_nonneg _ _

theorem cutv_eq (s : V → ℝ) : cutv G s = ∑ u, s u * (dg G u - ∑ v, A G u v * s v) := by
  unfold cutv dg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

open scoped Classical in
theorem mono_eq {s : V → ℝ} (hs : ∀ u, s u = 0 ∨ s u = 1) :
    mono G (fun u => decide (s u = 1)) = ∑ u, dg G u - 2 * cutv G s := by
  have h1 : mono G (fun u => decide (s u = 1)) =
      ∑ u, ∑ v, (A G u v - A G u v * (s u * (1 - s v)) - A G v u * (s v * (1 - s u))) := by
    unfold mono
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [A_symm v u]
    by_cases ha : G.Adj u v
    · rw [A_pos ha]
      rcases hs u with h | h <;> rcases hs v with h' | h' <;> simp [ha, h, h']
    · rw [A_zero ha]; simp [ha]
  rw [h1]
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun u v => A G v u * (s v * (1 - s u)))]
  unfold cutv dg; ring

/-- **Flip gain**, general quadratic form. -/
theorem flip_gain (s f : V → ℝ) :
    cutv G (fun u => s u - f u) - cutv G s =
      ∑ v, f v * (2 * ∑ w, A G v w * s w - dg G v) - ∑ u, ∑ v, A G u v * (f u * f v) := by
  have sw : ∑ u, s u * ∑ v, A G u v * f v = ∑ u, f u * ∑ v, A G u v * s v := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [A_symm v u]; ring
  have q : ∑ u, ∑ v, A G u v * (f u * f v) = ∑ u, f u * ∑ v, A G u v * f v := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [cutv_eq, cutv_eq, q, ← sub_eq_zero]
  have e : ∀ u, ∑ v, A G u v * (s v - f v) = ∑ v, A G u v * s v - ∑ v, A G u v * f v := by
    intro u; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  simp_rw [e]
  have : ∑ u, (s u - f u) * (dg G u - (∑ v, A G u v * s v - ∑ v, A G u v * f v)) =
      ∑ u, s u * (dg G u - ∑ v, A G u v * s v) + ∑ u, s u * ∑ v, A G u v * f v +
        ∑ u, f u * (∑ v, A G u v * s v - dg G u) - ∑ u, f u * ∑ v, A G u v * f v := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [this, sw]
  have : ∑ v, f v * (2 * ∑ w, A G v w * s w - dg G v) =
      ∑ u, f u * ∑ v, A G u v * s v + ∑ u, f u * (∑ v, A G u v * s v - dg G u) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
  rw [this]; ring

open scoped Classical in
/-- **Edge-shell flip gain.**  For an edge `xy`, `U = N(x) ∪ N(y)` and `F ⊆ U`, the exact gain of
`U \ F` over `U`; the last sum runs over ordered pairs, so it equals `2 e(F)`. -/
theorem edge_flip_gain (hG : G.CliqueFree 3) {x y : V} (hxy : G.Adj x y) (F : Finset V)
    (hF : ∀ v ∈ F, G.Adj x v ∨ G.Adj y v) :
    cutv G (fun u => if (G.Adj x u ∨ G.Adj y u) ∧ u ∉ F then 1 else 0) -
      cutv G (fun u => if G.Adj x u ∨ G.Adj y u then 1 else 0) =
      ∑ v ∈ F.filter (G.Adj x), (2 * cd G v y - dg G v) +
      ∑ v ∈ F.filter (G.Adj y), (2 * cd G v x - dg G v) - ∑ u ∈ F, ∑ v ∈ F, A G u v := by
  have ind : ∀ u, (if G.Adj x u ∨ G.Adj y u then (1:ℝ) else 0) = A G x u + A G y u := by
    intro u
    by_cases h1 : G.Adj x u <;> by_cases h2 : G.Adj y u
    · exact (no_triangle hG hxy h1 h2).elim
    all_goals simp [A, h1, h2]
  have h := flip_gain (G := G) (fun u => if G.Adj x u ∨ G.Adj y u then 1 else 0)
    (fun u => if u ∈ F then 1 else 0)
  have e1 : (fun u => (if G.Adj x u ∨ G.Adj y u then (1:ℝ) else 0) - (if u ∈ F then 1 else 0)) =
      fun u => if (G.Adj x u ∨ G.Adj y u) ∧ u ∉ F then 1 else 0 := by
    funext u
    by_cases h1 : u ∈ F
    · simp [h1, hF u h1]
    · simp [h1]
  rw [e1] at h
  rw [h]
  congr 1
  · rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    simp_rw [ind]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    refine Finset.sum_congr rfl fun v hv => ?_
    have e2 : ∑ w, A G v w * (A G x w + A G y w) = cd G v x + cd G v y := by
      unfold cd; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [A_symm x w, A_symm y w]; ring
    rw [e2]
    by_cases h1 : G.Adj x v <;> by_cases h2 : G.Adj y v
    · exact (no_triangle hG hxy h1 h2).elim
    · rw [cd_adj hG h1.symm]; simp [h1, h2]
    · rw [cd_adj hG h2.symm]; simp [h1, h2]
    · exact absurd (hF v hv) (by tauto)
  · simp [Finset.sum_ite_mem]

/-! ### Edge shells with twin selections removed -/

/-- Every `v ∈ S x` is a twin of `x` (same neighbourhood). `S x = {x}` is always allowed. -/
def TwinSel (G : SimpleGraph V) (S : V → Finset V) : Prop :=
  ∀ x, ∀ v ∈ S x, ∀ w, G.Adj v w ↔ G.Adj x w

open scoped Classical in
noncomputable def pt (S : V → Finset V) (x u : V) : ℝ := if u ∈ S x then 1 else 0

/-- Indicator of the shell `(N(x) ∪ N(y)) \ (S x ∪ S y)`. -/
noncomputable def sh (G : SimpleGraph V) (S : V → Finset V) (x y u : V) : ℝ :=
  A G x u + A G y u - pt S x u - pt S y u

variable {S : V → Finset V}

theorem twin_A (hS : TwinSel G S) {x v : V} (hv : v ∈ S x) (w : V) : A G v w = A G x w := by
  by_cases h : G.Adj x w
  · simp [A, h, (hS x v hv w).2 h]
  · rw [A, A, ite_eq_right h, ite_eq_right fun h' => h ((hS x v hv w).1 h')]

theorem sum_pt (x : V) (F : V → ℝ) : ∑ u, pt S x u * F u = ∑ u ∈ S x, F u := by
  classical
  simp [pt, Finset.sum_ite_mem]

theorem sum_pt_const {x : V} {F : V → ℝ} {a : ℝ} (h : ∀ u ∈ S x, F u = a) :
    ∑ u, pt S x u * F u = (S x).card * a := by
  rw [sum_pt, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

theorem sh_bool (hG : G.CliqueFree 3) (hS : TwinSel G S) {x y : V} (hxy : G.Adj x y) (u : V) :
    sh G S x y u = 0 ∨ sh G S x y u = 1 := by
  classical
  have a1 : u ∈ S x → G.Adj y u := fun h => ((hS x u h y).2 hxy).symm
  have a2 : u ∈ S y → G.Adj x u := fun h => ((hS y u h x).2 hxy.symm).symm
  have a3 : G.Adj x u → G.Adj y u → False := fun h h' => no_triangle hG hxy h h'
  unfold sh A pt
  by_cases h1 : G.Adj x u <;> by_cases h2 : G.Adj y u <;> by_cases h3 : u ∈ S x <;>
    by_cases h4 : u ∈ S y <;> simp [h1, h2, h3, h4] <;> tauto

theorem shell_row (hS : TwinSel G S) (x y u : V) :
    ∑ v, A G u v * sh G S x y v =
      cd G u x + cd G u y - (S x).card * A G x u - (S y).card * A G y u := by
  have h : ∀ z, ∑ v, pt S z v * A G v u = (S z).card * A G z u := fun z =>
    sum_pt_const fun v hv => twin_A hS hv u
  rw [← h x, ← h y]
  unfold cd sh
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [A_symm x v, A_symm y v, A_symm u v]; ring

/-- Exact size of a twin-deleted edge shell. -/
theorem shell_cut_value (hG : G.CliqueFree 3) (hS : TwinSel G S) {x y : V} (hxy : G.Adj x y) :
    cutv G (sh G S x y) =
      ∑ v, A G x v * dg G v + ∑ v, A G y v * dg G v
      - ∑ v, A G x v * cd G v y - ∑ v, A G y v * cd G v x
      + (S x).card * dg G x + (S y).card * dg G y - 2 * ((S x).card * (S y).card) := by
  rw [cutv_eq]
  simp_rw [shell_row hS]
  set R : V → ℝ := fun u =>
    dg G u - (cd G u x + cd G u y - (S x).card * A G x u - (S y).card * A G y u) with hR
  have split : ∑ u, sh G S x y u * R u = ∑ u, A G x u * R u + ∑ u, A G y u * R u
      - ∑ u, pt S x u * R u - ∑ u, pt S y u * R u := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by unfold sh; ring
  have hc : cd G x y = 0 := cd_adj hG hxy
  have hc' : cd G y x = 0 := cd_adj hG hxy.symm
  have twin_dg : ∀ z, ∀ u ∈ S z, dg G u = dg G z := fun z u hu =>
    Finset.sum_congr rfl fun w _ => twin_A hS hu w
  have twin_cd : ∀ z w, ∀ u ∈ S z, cd G u w = cd G z w := fun z w u hu =>
    Finset.sum_congr rfl fun v _ => by rw [twin_A hS hu v]
  have twin_R : ∀ z, ∀ u ∈ S z, R u = R z := fun z u hu => by
    simp only [hR]
    rw [twin_dg z u hu, twin_cd z x u hu, twin_cd z y u hu, A_symm x u, A_symm y u,
      twin_A hS hu x, twin_A hS hu y, A_symm z x, A_symm z y]
  have Rx : R x = (S y).card := by
    simp only [hR]; rw [cd_self, hc, A_self, A_pos hxy.symm]; ring
  have Ry : R y = (S x).card := by
    simp only [hR]; rw [cd_self, hc', A_self, A_pos hxy]; ring
  have p1 : ∑ u, pt S x u * R u = (S x).card * (S y).card := by
    rw [sum_pt_const (twin_R x), Rx]
  have p2 : ∑ u, pt S y u * R u = (S y).card * (S x).card := by
    rw [sum_pt_const (twin_R y), Ry]
  have q1 : ∑ u, A G x u * R u = ∑ v, A G x v * dg G v - ∑ v, A G x v * cd G v y
      + (S x).card * dg G x + (S y).card * cd G x y := by
    unfold dg cd
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 := A_mul_cd hG x u
    have h2 := A_sq (G := G) x u
    rw [cd_symm] at h1
    simp only [hR]
    rw [A_symm u y]
    change A G x u * (dg G u - (cd G u x + cd G u y - (S x).card * A G x u
      - (S y).card * A G y u)) = A G x u * dg G u - A G x u * cd G u y
      + (S x).card * A G x u + (S y).card * (A G x u * A G y u)
    linear_combination (-1:ℝ) * h1 + ((S x).card : ℝ) * h2
  have q2 : ∑ u, A G y u * R u = ∑ v, A G y v * dg G v - ∑ v, A G y v * cd G v x
      + (S y).card * dg G y + (S x).card * cd G y x := by
    unfold dg cd
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 := A_mul_cd hG y u
    have h2 := A_sq (G := G) y u
    rw [cd_symm] at h1
    simp only [hR]
    rw [A_symm u x]
    change A G y u * (dg G u - (cd G u x + cd G u y - (S x).card * A G x u
      - (S y).card * A G y u)) = A G y u * dg G u - A G y u * cd G u x
      + (S y).card * A G y u + (S x).card * (A G y u * A G x u)
    linear_combination (-1:ℝ) * h1 + ((S y).card : ℝ) * h2
  rw [split, p1, p2, q1, q2, hc, hc']; ring

/-- `T = Σ_{(u,v) adjacent} d(u)d(v)`. -/
noncomputable def T (G : SimpleGraph V) : ℝ := ∑ x, ∑ y, A G x y * (dg G x * dg G y)
/-- `W = Σ_{u,v} c(u,v)²`, over all ordered pairs, diagonal included. -/
noncomputable def W (G : SimpleGraph V) : ℝ := ∑ x, ∑ y, cd G x y ^ 2

/-- **Edge-shell averaging identity** (sum over ordered adjacent pairs, no denominators). -/
theorem shell_sum (hG : G.CliqueFree 3) (hS : TwinSel G S) :
    ∑ x, ∑ y, A G x y * cutv G (sh G S x y) =
      2 * T G - 2 * W G + 2 * ∑ x, (S x).card * dg G x ^ 2
        - 2 * ∑ x, ∑ y, A G x y * ((S x).card * (S y).card) := by
  have h1 : ∀ x y, A G x y * cutv G (sh G S x y) = A G x y * (
      ∑ v, A G x v * dg G v + ∑ v, A G y v * dg G v
      - ∑ v, A G x v * cd G v y - ∑ v, A G y v * cd G v x
      + (S x).card * dg G x + (S y).card * dg G y - 2 * ((S x).card * (S y).card)) := by
    intro x y
    by_cases h : G.Adj x y
    · rw [shell_cut_value hG hS h]
    · rw [A_zero h, zero_mul, zero_mul]
  have sym : ∀ F : V → V → ℝ, ∑ x, ∑ y, A G x y * F y x = ∑ x, ∑ y, A G x y * F x y := by
    intro F; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [A_symm]
  have t1 : ∑ x, ∑ y, A G x y * ∑ v, A G x v * dg G v = T G := by
    unfold T
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by change dg G x * _ = _; ring
  have t2 : ∑ x, ∑ y, A G x y * ∑ v, A G x v * cd G v y = W G := by
    unfold W
    simp_rw [Finset.mul_sum]
    have : ∀ v y, cd G v y ^ 2 = ∑ x, A G x y * (A G x v * cd G v y) := by
      intro v y
      have : cd G v y ^ 2 = (∑ x, A G v x * A G x y) * cd G v y := by rw [sq]; rfl
      rw [this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [A_symm v x]; ring
    simp_rw [this]
    calc ∑ x, ∑ y, ∑ v, A G x y * (A G x v * cd G v y)
        = ∑ x, ∑ v, ∑ y, A G x y * (A G x v * cd G v y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ v, ∑ x, ∑ y, A G x y * (A G x v * cd G v y) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun v _ => Finset.sum_comm
  have t3 : ∑ x, ∑ y, A G x y * ((S x).card * dg G x) = ∑ x, (S x).card * dg G x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]; change dg G x * _ = _; ring
  have t1' := (sym fun x _ => ∑ v, A G x v * dg G v).trans t1
  have t2' := (sym fun x y => ∑ v, A G x v * cd G v y).trans t2
  have t3' := (sym fun x _ => (S x).card * dg G x).trans t3
  simp_rw [h1]
  have e : ∀ x y, A G x y * (
      ∑ v, A G x v * dg G v + ∑ v, A G y v * dg G v
      - ∑ v, A G x v * cd G v y - ∑ v, A G y v * cd G v x
      + (S x).card * dg G x + (S y).card * dg G y - 2 * ((S x).card * (S y).card)) =
      A G x y * ∑ v, A G x v * dg G v + A G x y * ∑ v, A G y v * dg G v
      - A G x y * ∑ v, A G x v * cd G v y - A G x y * ∑ v, A G y v * cd G v x
      + A G x y * ((S x).card * dg G x) + A G x y * ((S y).card * dg G y)
      - 2 * (A G x y * ((S x).card * (S y).card)) := fun x y => by ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [t1, t1', t2, t2', t3, t3']; ring

/-- Averaging step: a lower bound for the shell sum yields one good cut. -/
theorem good_of_shell_sum (hG : G.CliqueFree 3) (hS : TwinSel G S)
    (h : (∑ x, dg G x) * ((∑ x, dg G x) / 2 - (Fintype.card V : ℝ)^2 / 25) ≤
      ∑ x, ∑ y, A G x y * cutv G (sh G S x y)) : Good G := by
  classical
  by_cases hE : ∃ x y, G.Adj x y
  swap
  · refine good_of_mono G (c := fun _ => true) ?_
    have : mono G (fun _ => true) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
        rw [ite_eq_right]; exact fun h => hE ⟨x, y, h.1⟩
    rw [this]; positivity
  obtain ⟨x0, y0, h0⟩ := hE
  set C := (∑ x, dg G x) / 2 - (Fintype.card V : ℝ)^2 / 25 with hC
  have ex : ∃ x y, G.Adj x y ∧ C ≤ cutv G (sh G S x y) := by
    by_contra hcon
    push Not at hcon
    have lt : ∑ x, ∑ y, A G x y * cutv G (sh G S x y) < ∑ x, ∑ y, A G x y * C := by
      have le : ∀ x y, A G x y * cutv G (sh G S x y) ≤ A G x y * C := fun x y => by
        by_cases ha : G.Adj x y
        · rw [A_pos ha]; linarith [hcon x y ha]
        · rw [A_zero ha]; simp
      refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => le x y)
        ⟨x0, mem_univ _, Finset.sum_lt_sum (fun y _ => le x0 y) ⟨y0, mem_univ _, ?_⟩⟩
      rw [A_pos h0]; linarith [hcon x0 y0 h0]
    have : ∑ x, ∑ y, A G x y * C = (∑ x, dg G x) * C := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]; rfl
    linarith
  obtain ⟨x, y, hxy, hc⟩ := ex
  refine good_of_mono G (c := fun u => decide (sh G S x y u = 1)) ?_
  rw [mono_eq (sh_bool hG hS hxy)]
  linarith

/-- **General fourth-moment criterion** with twin deletion. -/
theorem fourth_moment_criterion (hG : G.CliqueFree 3) (hS : TwinSel G S)
    (h : (∑ x, dg G x) * ((∑ x, dg G x) / 2 - (Fintype.card V : ℝ)^2 / 25) ≤
      2 * T G - 2 * W G + 2 * ∑ x, (S x).card * dg G x ^ 2
        - 2 * ∑ x, ∑ y, A G x y * ((S x).card * (S y).card)) : Good G :=
  good_of_shell_sum hG hS (by rw [shell_sum hG hS]; exact h)


end
end P23Moment

namespace P23Moment
open P23MomentCore
section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {S : V → Finset V}
theorem dg_eq_degree [DecidableRel G.Adj] (x : V) : dg G x = (G.degree x : ℝ) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rw [← Finset.sum_boole]
  unfold dg A
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj x v <;> simp [h]

open scoped Classical in
theorem cd_eq_card (u v : V) :
    cd G u v = ((univ.filter fun w => G.Adj u w ∧ G.Adj w v).card : ℝ) := by
  rw [← Finset.sum_boole]
  unfold cd A
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj w v <;> simp [h1, h2]

theorem twinSel_singleton : TwinSel G (fun x => {x}) := by
  intro x v hv w; rw [Finset.mem_singleton.1 hv]

open scoped Classical in
/-- **Fourth-moment criterion with cleared natural denominators** (endpoint-deleted shells).
With `D = Σ deg = 2m`: `25D² + 100W + 100D ≤ 100T + 100Σdeg² + 2N²D` suffices. -/
theorem fourth_moment_nat (hG : G.CliqueFree 3)
    (h : 25 * (∑ x, G.degree x)^2 +
        100 * ∑ u, ∑ v, (univ.filter fun w => G.Adj u w ∧ G.Adj w v).card ^ 2 +
        100 * ∑ x, G.degree x ≤
      100 * ∑ x, ∑ y, (if G.Adj x y then G.degree x * G.degree y else 0) +
        100 * ∑ x, G.degree x ^ 2 + 2 * (Fintype.card V)^2 * ∑ x, G.degree x) : Good G := by
  refine fourth_moment_criterion hG twinSel_singleton ?_
  have hD : ∑ x, dg G x = ((∑ x, G.degree x : ℕ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun x _ => dg_eq_degree x
  have hW : W G = ((∑ u, ∑ v, (univ.filter fun w => G.Adj u w ∧ G.Adj w v).card ^ 2 : ℕ) : ℝ) := by
    push_cast; unfold W
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [cd_eq_card]
  have hT : T G = ((∑ x, ∑ y, (if G.Adj x y then G.degree x * G.degree y else 0) : ℕ) : ℝ) := by
    push_cast; unfold T
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [dg_eq_degree, dg_eq_degree]
    by_cases h1 : G.Adj x y <;> simp [A, h1]
  have hQ : ∑ x, ((({x} : Finset V).card : ℝ)) * dg G x ^ 2 =
      ((∑ x, G.degree x ^ 2 : ℕ) : ℝ) := by
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [dg_eq_degree]; simp
  have hP : ∑ x, ∑ y, A G x y * ((({x} : Finset V).card : ℝ) * (({y} : Finset V).card : ℝ)) =
      ∑ x, dg G x := by simp [dg]
  have h' := (Nat.cast_le (α := ℝ)).2 h
  rw [hT, hW, hQ, hP, hD]
  push_cast at h' ⊢
  nlinarith

/-! ### Regular graphs -/

open scoped Classical in
/-- Codegree variance about `μ`, over ordered nonadjacent pairs outside the twin selection. -/
noncomputable def var (G : SimpleGraph V) (S : V → Finset V) (μ : ℝ) : ℝ :=
  ∑ u, ∑ v, if ¬ G.Adj u v ∧ v ∉ S u then (cd G u v - μ)^2 else 0

theorem regular_W (hG : G.CliqueFree 3) (hS : TwinSel G S) {k t μ : ℝ}
    (hk : ∀ x, dg G x = k) (ht : ∀ x, ((S x).card : ℝ) = t)
    (hμ : μ * (Fintype.card V - k - t) = k * (k - t)) :
    W G = Fintype.card V * (t * k^2 + k * (k-t) * μ) + var G S μ := by
  classical
  have row : ∀ u, ∑ v, cd G u v ^ 2 = t * k^2 + k*(k-t)*μ +
      ∑ v, if ¬ G.Adj u v ∧ v ∉ S u then (cd G u v - μ)^2 else 0 := by
    intro u
    have e : ∀ v, (if ¬ G.Adj u v ∧ v ∉ S u then (cd G u v - μ)^2 else 0) =
        cd G u v ^ 2 - pt S u v * (cd G u v ^ 2) - 2*μ*cd G u v + 2*μ*(pt S u v * cd G u v)
          + μ^2 * 1 - μ^2 * A G u v - μ^2 * (pt S u v * 1) := by
      intro v
      by_cases h1 : G.Adj u v
      · have h2 : v ∉ S u := fun h => G.loopless.irrefl v ((hS u v h v).2 h1)
        rw [cd_adj hG h1, A_pos h1]; simp [h1, h2, pt]
      · rw [A_zero h1]
        by_cases h2 : v ∈ S u
        · simp [h1, h2, pt]
        · simp [h1, h2, pt]; ring
    have c1 : ∀ v ∈ S u, cd G u v = k := by
      intro v hv
      rw [cd_symm, ← hk u, ← cd_self]
      exact Finset.sum_congr rfl fun w _ => by rw [twin_A hS hv w]
    have s1 : ∑ v, pt S u v * (cd G u v ^ 2) = t * k^2 := by
      rw [sum_pt_const (a := k^2) (fun v hv => by rw [c1 v hv]), ht]
    have s2 : ∑ v, pt S u v * cd G u v = t * k := by rw [sum_pt_const c1, ht]
    have s3 : ∑ v, pt S u v * 1 = t := by rw [sum_pt_const (a := 1) (fun _ _ => rfl), ht, mul_one]
    have s4 : ∑ v, cd G u v = k^2 := by
      unfold cd; rw [Finset.sum_comm]
      have : ∀ w, ∑ v, A G u w * A G w v = A G u w * k := fun w => by
        rw [← Finset.mul_sum]; exact congrArg _ (hk w)
      simp_rw [this]
      rw [← Finset.sum_mul]
      have := hk u; unfold dg at this; rw [this]; ring
    have s5 : ∑ v, A G u v = k := hk u
    simp_rw [e]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [s1, s2, s3, s4, s5]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linear_combination (-μ) * hμ
  unfold W var
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Exact regular shell average**: `Σ_{(x,y) adj} cut = Nk·2(k-t)(k-μ+t) - 2V`. -/
theorem regular_shell_average (hG : G.CliqueFree 3) (hS : TwinSel G S) {k t μ : ℝ}
    (hk : ∀ x, dg G x = k) (ht : ∀ x, ((S x).card : ℝ) = t)
    (hμ : μ * (Fintype.card V - k - t) = k * (k - t)) :
    ∑ x, ∑ y, A G x y * cutv G (sh G S x y) =
      Fintype.card V * k * (2 * (k-t) * (k-μ+t)) - 2 * var G S μ := by
  have hA : ∀ x, ∑ y, A G x y = k := hk
  rw [shell_sum hG hS, regular_W hG hS hk ht hμ]
  unfold T
  simp_rw [hk, ht, ← Finset.sum_mul, hA]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Quantitative variance criterion** for regular triangle-free graphs. -/
theorem regular_variance (hG : G.CliqueFree 3) (hS : TwinSel G S) {k t μ : ℝ}
    (hk : ∀ x, dg G x = k) (ht : ∀ x, ((S x).card : ℝ) = t)
    (hμ : μ * (Fintype.card V - k - t) = k * (k - t))
    (hV : 2 * var G S μ ≤ Fintype.card V * k *
      (2*(k-t)*(k-μ+t) - (Fintype.card V * k / 2 - (Fintype.card V : ℝ)^2/25))) : Good G := by
  refine good_of_shell_sum hG hS ?_
  rw [regular_shell_average hG hS hk ht hμ]
  simp_rw [hk]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- **Low-degree regime `k ≤ N/5`** with an explicit positive variance allowance. -/
theorem regular_low_degree (hG : G.CliqueFree 3) (hS : TwinSel G S) {k t μ : ℝ}
    (hk : ∀ x, dg G x = k) (ht : ∀ x, ((S x).card : ℝ) = t)
    (hμ : μ * (Fintype.card V - k - t) = k * (k - t))
    (hN : 0 < (Fintype.card V : ℝ)) (h5 : 5 * k ≤ Fintype.card V) (htμ : t ≤ μ)
    (hV : var G S μ ≤ Fintype.card V * k * (t * (μ-t) +
      (Fintype.card V - 5*k) * (40*k^2 - 17*k*Fintype.card V + 2*(Fintype.card V : ℝ)^2) /
        (100 * (Fintype.card V - k)))) : Good G := by
  classical
  refine regular_variance hG hS hk ht hμ ?_
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by exact_mod_cast hN)
  set N : ℝ := (Fintype.card V : ℝ)
  have k0 : 0 ≤ k := hk x ▸ dg_nonneg x
  have t0 : 0 ≤ t := ht x ▸ Nat.cast_nonneg _
  have hNk : 0 < N - k := by linarith
  by_cases hk0 : k = 0
  · rw [hk0] at hV ⊢; linarith
  have kpos : 0 < k := lt_of_le_of_ne k0 (Ne.symm hk0)
  -- twins of `x` lie in the neighbourhood of any neighbour of `x`
  have tk : t ≤ k := by
    obtain ⟨y, hy⟩ : ∃ y, G.Adj x y := by
      by_contra hcon
      push Not at hcon
      have := hk x
      rw [dg, Finset.sum_eq_zero fun y _ => A_zero (hcon y)] at this
      exact hk0 this.symm
    have h1 : ∑ u, pt S x u * 1 ≤ ∑ u, A G y u := by
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : u ∈ S x
      · rw [A_pos ((hS x u hu y).2 hy).symm]; simp [pt, hu]
      · simp [pt, hu, A_nonneg]
    rw [sum_pt_const (a := 1) (fun _ _ => rfl), ht, mul_one] at h1
    exact h1.trans (le_of_eq (hk y))
  have mk : μ ≤ k := by
    have : 0 < N - k - t := by linarith
    refine le_of_mul_le_mul_right ?_ this
    rw [hμ]; nlinarith
  have key : k * (N-2*k) ≤ (N-k)*(k-μ) := by nlinarith [mul_nonneg t0 (sub_nonneg.2 mk)]
  have id : 2*(k*(k*(N-2*k))/(N-k)) - (N*k/2 - N^2/25) =
      2*((N-5*k)*(40*k^2-17*k*N+2*N^2)/(100*(N-k))) := by
    field_simp; ring
  have h1 : k*(k*(N-2*k))/(N-k) ≤ k*(k-μ) := by
    rw [div_le_iff₀ hNk]; nlinarith [mul_le_mul_of_nonneg_left key k0]
  have h2 : 2*(t*(μ-t) + (N-5*k)*(40*k^2-17*k*N+2*N^2)/(100*(N-k))) ≤
      2*(k-t)*(k-μ+t) - (N*k/2 - N^2/25) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ N*k by positivity)
  nlinarith

/-- Zero-variance (uniform codegree) low-degree regular graphs. -/
theorem regular_uniform_low_degree (hG : G.CliqueFree 3) (hS : TwinSel G S) {k t μ : ℝ}
    (hk : ∀ x, dg G x = k) (ht : ∀ x, ((S x).card : ℝ) = t)
    (hμ : μ * (Fintype.card V - k - t) = k * (k - t))
    (hN : 0 < (Fintype.card V : ℝ)) (h5 : 5 * k ≤ Fintype.card V) (htμ : t ≤ μ)
    (hc : ∀ u v, ¬ G.Adj u v → v ∉ S u → cd G u v = μ) : Good G := by
  classical
  refine regular_low_degree hG hS hk ht hμ hN h5 htμ ?_
  have : var G S μ = 0 := Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
    by_cases h : ¬ G.Adj u v ∧ v ∉ S u
    · rw [ite_eq_left h, hc u v h.1 h.2]; ring
    · rw [ite_eq_right h]
  rw [this]
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by exact_mod_cast hN)
  have k0 : 0 ≤ k := hk x ▸ dg_nonneg x
  have t0 : 0 ≤ t := ht x ▸ Nat.cast_nonneg _
  have a1 := mul_nonneg t0 (sub_nonneg.2 htμ)
  have a2 : 0 ≤ 40*k^2 - 17*k*Fintype.card V + 2*(Fintype.card V : ℝ)^2 := by
    nlinarith [sq_nonneg (17*(Fintype.card V : ℝ) - 80*k)]
  have a3 : 0 ≤ (Fintype.card V : ℝ) - 5*k := by linarith
  have a4 : 0 ≤ (Fintype.card V : ℝ) - k := by linarith
  positivity

/-! ### Strongly regular triangle-free graphs -/

end
end P23Moment

namespace P23Moment
open P23MomentCore
section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
theorem swap3 (F : V → V → V → ℝ) :
    ∑ z, ∑ x, ∑ y, F z x y = ∑ x, ∑ y, ∑ z, F z x y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- Elementary positivity of the cube of a scaled projection (one Krein condition). -/
theorem cube_nonneg {e : V → V → ℝ} {l : ℝ} (hl : 0 < l) (hs : ∀ x y, e x y = e y x)
    (h : ∀ x y, ∑ z, e x z * e z y = l * e x y) : 0 ≤ ∑ x, ∑ y, e x y ^ 3 := by
  have psd : ∀ g : V → ℝ, 0 ≤ ∑ x, ∑ y, e x y * (g x * g y) := by
    intro g
    have : l * ∑ x, ∑ y, e x y * (g x * g y) = ∑ z, (∑ x, e x z * g x)^2 := by
      have e1 : ∀ z, (∑ x, e x z * g x)^2 = ∑ x, ∑ y, (e x z * e z y) * (g x * g y) := by
        intro z; rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [hs z y]; ring
      simp_rw [e1]
      rw [swap3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_mul, h]; ring
    have h2 : 0 ≤ l * ∑ x, ∑ y, e x y * (g x * g y) := by
      rw [this]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right h2 hl
  have step : ∀ g : V → ℝ, 0 ≤ ∑ x, ∑ y, e x y * (e x y * (g x * g y)) := by
    intro g
    have : l * ∑ x, ∑ y, e x y * (e x y * (g x * g y)) =
        ∑ z, ∑ x, ∑ y, e x y * ((e x z * g x) * (e y z * g y)) := by
      rw [swap3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have := h x y
      calc l * (e x y * (e x y * (g x * g y))) = (l * e x y) * (e x y * (g x * g y)) := by ring
        _ = _ := by
          rw [← this, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by rw [hs z y]; ring
    have h2 : 0 ≤ l * ∑ x, ∑ y, e x y * (e x y * (g x * g y)) := by
      rw [this]; exact Finset.sum_nonneg fun z _ => psd fun x => e x z * g x
    exact nonneg_of_mul_nonneg_right h2 hl
  have : l * ∑ x, ∑ y, e x y ^ 3 = ∑ z, ∑ x, ∑ y, e x y * (e x y * (e x z * e y z)) := by
    rw [swap3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc l * e x y ^ 3 = (l * e x y) * (e x y * e x y) := by ring
      _ = _ := by
        rw [← h x y, Finset.sum_mul]
        exact Finset.sum_congr rfl fun z _ => by rw [hs z y]; ring
  have h2 : 0 ≤ l * ∑ x, ∑ y, e x y ^ 3 := by
    rw [this]; exact Finset.sum_nonneg fun z _ => step fun x => e x z
  exact nonneg_of_mul_nonneg_right h2 hl

/-- Krein bound in the triangle-free uniform-codegree case, no integrality or classification. -/
theorem srg_krein {k μ : ℝ} (hG : G.CliqueFree 3) (hk : ∀ x, dg G x = k)
    (hc : ∀ u v, u ≠ v → ¬ G.Adj u v → cd G u v = μ) (hN : 0 < (Fintype.card V : ℝ))
    (hp : μ * (Fintype.card V - k - 1) = k * (k-1)) (hμ : 1 ≤ μ) (hμk : μ < k) :
    0 ≤ k - 2*μ ∧ (k-μ)*(μ-1)^2 ≤ (k-2*μ)^2 + μ*(k-2*μ)*(μ-1) := by
  classical
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  -- the positive root
  obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r^2 + μ*r = k - μ := by
    have hsq := Real.sq_sqrt (show 0 ≤ μ^2 + 4*(k-μ) by nlinarith)
    refine ⟨(Real.sqrt (μ^2 + 4*(k-μ)) - μ)/2, ?_, by nlinarith⟩
    have : μ < Real.sqrt (μ^2 + 4*(k-μ)) := Real.lt_sqrt_of_sq_lt (by linarith)
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (k-r)/N := ⟨_, rfl⟩
  have hqN : q * N = k - r := by rw [hq]; field_simp
  have hD : 0 < k + r + μ := by linarith
  have hqD : q * (k+r+μ) = μ := by
    have : (q * (k+r+μ)) * N = μ * N := by
      calc _ = (q*N)*(k+r+μ) := by ring
        _ = μ * N := by rw [hqN]; linear_combination (-1:ℝ)*hr - hp
    exact mul_right_cancel₀ hN.ne' this
  let δ : V → V → ℝ := fun x y => if x = y then 1 else 0
  let e : V → V → ℝ := fun x y => r * δ x y - A G x y + q
  have δs : ∀ x y, δ x y = δ y x := fun x y => by simp only [δ, eq_comm]
  have hes : ∀ x y, e x y = e y x := fun x y => by simp only [e]; rw [δs, A_symm]
  have hcd : ∀ x y, cd G x y = k * δ x y + μ * (1 - δ x y - A G x y) := by
    intro x y
    by_cases h1 : x = y
    · subst h1; rw [cd_self, hk, A_self]; simp [δ]
    · by_cases h2 : G.Adj x y
      · rw [cd_adj hG h2, A_pos h2]; simp [δ, h1]
      · rw [hc x y h1 h2, A_zero h2]; simp [δ, h1]
  have hA : ∀ x, ∑ y, A G x y = k := hk
  have hA' : ∀ y, ∑ x, A G x y = k := fun y => by
    rw [← hA y]; exact Finset.sum_congr rfl fun x _ => A_symm x y
  have hsq : ∀ x y, ∑ z, e x z * e z y = (2*r+μ) * e x y := by
    intro x y
    have e1 : ∀ z, e x z * e z y = δ x z * (r^2 * δ z y - r * A G z y + r*q)
        - r * (δ y z * A G x z) + A G x z * A G z y - q * A G x z + q*r* (δ y z * 1)
        - q * A G z y + q^2 * 1 := by
      intro z; simp only [e]; rw [δs z y]; ring
    have d1 : ∀ (a : V) (F : V → ℝ), ∑ z, δ a z * F z = F a := fun a F => by simp [δ]
    simp_rw [e1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [d1, d1 y (fun z => A G x z), d1 y (fun _ => 1), hA, hA']
    have := hcd x y
    unfold cd at this
    rw [this]
    simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change _ + q^2 * N = _
    linear_combination (-(δ x y)) * hr + q * hqN + (-1:ℝ) * hqD
  have cube := cube_nonneg (e := e) (l := 2*r+μ) (by linarith) hes hsq
  have val : ∑ x, ∑ y, e x y ^ 3 =
      N * (((r+q)^3 - q^3) + k * ((q-1)^3 - q^3) + N * q^3) := by
    have e1 : ∀ x y, e x y ^ 3 = ((r+q)^3 - q^3) * δ x y + ((q-1)^3 - q^3) * A G x y + q^3 := by
      intro x y
      by_cases h1 : x = y
      · subst h1; simp only [e, A_self]; simp [δ]
      · by_cases h2 : G.Adj x y
        · simp only [e, A_pos h2]; simp [δ, h1]; ring
        · simp only [e, A_zero h2]; simp [δ, h1]
    have d1 : ∀ a, ∑ z, δ a z = 1 := fun a => by simp [δ]
    simp_rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum, d1, hA]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change _ + N * (N * q^3) = _
    have : ((univ : Finset V).card : ℝ) = N := by rw [Finset.card_univ]
    ring
  rw [val] at cube
  have c1 := nonneg_of_mul_nonneg_right cube hN
  have c2 : 0 ≤ r^3 - k + 3*q*(r^2+k) - 2*(k-r)*q^2 := by
    have : ((r+q)^3 - q^3) + k * ((q-1)^3 - q^3) + N * q^3 =
        r^3 - k + 3*q*(r^2+k) - 2*(k-r)*q^2 := by linear_combination q^2 * hqN
    linarith
  have hkr : k = r^2 + μ*r + μ := by linarith
  have c3 : 0 ≤ (r^2+r-μ) * (r*(r+1)*((r+1)*μ+r^2)*(μ+r-1)) := by
    have h1 : (r^3 - k + 3*q*(r^2+k) - 2*(k-r)*q^2) * (k+r+μ)^2 =
        (r^2+r-μ) * (r*(r+1)*((r+1)*μ+r^2)*(μ+r-1)) := by
      have h2 : (r^3 - k + 3*q*(r^2+k) - 2*(k-r)*q^2) * (k+r+μ)^2 =
          (r^3-k)*(k+r+μ)^2 + 3*(q*(k+r+μ))*(k+r+μ)*(r^2+k) - 2*(k-r)*(q*(k+r+μ))^2 := by ring
      rw [h2, hqD, hkr]; ring
    rw [← h1]; exact mul_nonneg c2 (sq_nonneg _)
  have c4 : 0 ≤ r^2+r-μ := by
    refine nonneg_of_mul_nonneg_left c3 ?_
    have : 0 < μ + r - 1 := by linarith
    have : 0 < μ := by linarith
    positivity
  have c5 : (μ-1)*r ≤ k - 2*μ := by nlinarith
  have c6 : 0 ≤ (μ-1)*r := mul_nonneg (by linarith) r0.le
  refine ⟨by linarith, ?_⟩
  have c7 : ((μ-1)*r)^2 ≤ (k-2*μ)^2 := by nlinarith
  have c8 : μ*(μ-1)*((μ-1)*r) ≤ μ*(μ-1)*(k-2*μ) :=
    mul_le_mul_of_nonneg_left c5 (mul_nonneg (by linarith) (by linarith))
  have : (k-μ)*(μ-1)^2 = ((μ-1)*r)^2 + μ*(μ-1)*((μ-1)*r) := by rw [← hr]; ring
  rw [this]; linarith

/-- Finite parameter analysis above degree `N/5`. -/
theorem srg_params {N k m : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (hp : k * (k-1) = (N-k-1) * m) (hN : N < 5*k)
    (hk1 : (0:ℝ) ≤ k - 2*m)
    (hk2 : ((k:ℝ)-m)*(m-1)^2 ≤ (k-2*m)^2 + m*(k-2*m)*(m-1)) :
    (N:ℝ)*k/2 - (N:ℝ)^2/25 ≤ 2*((k:ℝ)-1)*(k-m+1) := by
  have a1 : 2*m ≤ k := by
    have : (2*m:ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le a1
  have hNr : (N:ℝ) = 2*m+x+1 + (2*m+x)*(2*m+x-1)/m := by
    have m0 : (m:ℝ) ≠ 0 := by positivity
    have hge : 2*m+x+1 ≤ N := by
      by_contra h
      have : N-(2*m+x)-1 = 0 := by omega
      rw [this, zero_mul] at hp
      rcases Nat.mul_eq_zero.1 hp with h | h <;> omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    have e1 : 2*m+x+1+j-(2*m+x)-1 = j := by omega
    obtain ⟨w, hw⟩ : ∃ w, 2*m+x = w+1 := ⟨2*m+x-1, by omega⟩
    have e2 : 2*m+x-1 = w := by omega
    rw [e1, e2] at hp
    have hp' : ((2:ℝ)*m+x)*w = j*m := by exact_mod_cast hp
    have hw' : (w:ℝ) = 2*m+x-1 := by
      have : (2:ℝ)*m+x = w+1 := by exact_mod_cast hw
      linarith
    rw [← hw', hp']; push_cast; field_simp
  have a2 : 2*m + x ≤ 4*m := by
    by_contra h
    push Not at h
    obtain ⟨w, hw⟩ : ∃ w, w = 2*m+x := ⟨_, rfl⟩
    rw [← hw] at hp hN h
    have h1 : (N-w-1) + 2 ≤ 4*w := by omega
    have h2 := Nat.mul_le_mul_right m h1
    have h3 : 4*m ≤ w-1 := by omega
    have h4 := Nat.mul_le_mul_left w h3
    rw [hp] at h4
    nlinarith
  have a3 : x ≤ 2*m := by omega
  have a4 : m ≤ 7 := by
    by_contra h
    have h8 : 8 ≤ m := by omega
    have h8' : (8:ℝ) ≤ m := by exact_mod_cast h8
    have h3' : (x:ℝ) ≤ 2*m := by exact_mod_cast a3
    have x0 : (0:ℝ) ≤ x := Nat.cast_nonneg x
    push_cast at hk2
    have h9 : (m:ℝ)*(m-1)^2 ≤ x^2 + (m-1)*x := by nlinarith
    have h10 : (x:ℝ)^2 + (m-1)*x ≤ (2*m)^2 + (m-1)*(2*m) := by nlinarith
    have h11 : (m:ℝ)*((m-1)^2 - 6*m + 2) ≤ 0 := by nlinarith
    nlinarith
  have hx : x ≤ 14 := by omega
  have hN5 : (N:ℝ) < 5*(2*m+x) := by exact_mod_cast hN
  rw [hNr] at hN5 ⊢
  clear hNr hp hN hk1 a1
  interval_cases m <;> interval_cases x <;> first
    | (exfalso; omega)
    | (norm_num; done)
    | (exfalso; norm_num at hk2; done)
    | (exfalso; norm_num at hN5; done)

end

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem good_of_proper (c : V → Bool) (h : ∀ u v, G.Adj u v → c u ≠ c v) : Good G := by
  refine good_of_mono G (c := c) ?_
  have : mono G c = 0 := Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by
    rw [ite_eq_right]; exact fun h' => h x y h'.1 h'.2
  rw [this]; positivity

/-- **Every triangle-free strongly regular graph satisfies the bound.**  No classification,
integrality condition or spectral theorem is assumed. -/
theorem srg_good [DecidableEq V] [DecidableRel G.Adj] {N k m : ℕ}
    (h : G.IsSRGWith N k 0 m) : Good G := by
  have hG : G.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    have h0 := h.of_adj a b hab
    rw [Fintype.card_eq_zero_iff] at h0
    exact h0.false ⟨c, (SimpleGraph.mem_commonNeighbors G).2 ⟨hac, hbc⟩⟩
  have hk : ∀ x, dg G x = (k:ℝ) := fun x => by rw [dg_eq_degree, h.regular.degree_eq x]
  have hc : ∀ u v, u ≠ v → ¬ G.Adj u v → cd G u v = (m:ℝ) := by
    intro u v huv ha
    rw [cd_eq_card, ← h.of_not_adj huv ha]
    congr 1
    symm
    refine Fintype.card_of_subtype _ fun w => ?_
    rw [SimpleGraph.mem_commonNeighbors, G.adj_comm v w]
    simp
  have hcard : Fintype.card V = N := h.card
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · haveI := Fintype.card_eq_zero_iff.1 (hcard.trans hN0)
    exact good_of_proper (fun _ => true) fun u => isEmptyElim u
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  -- matchings
  by_cases hk2 : k ≤ 1
  · let e := Fintype.equivFin V
    have uniq : ∀ u v w, G.Adj u v → G.Adj u w → v = w := by
      intro u v w h1 h2
      have : (G.neighborFinset u).card ≤ 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, h.regular.degree_eq u]; exact hk2
      exact Finset.card_le_one.1 this v (by simpa using h1) w (by simpa using h2)
    classical
    refine good_of_proper (fun u => decide (∃ v, G.Adj u v ∧ e u < e v)) fun u v ha => ?_
    have h1 : (∃ w, G.Adj u w ∧ e u < e w) ↔ e u < e v :=
      ⟨fun ⟨w, hw, hl⟩ => uniq u v w ha hw ▸ hl, fun hl => ⟨v, ha, hl⟩⟩
    have h2 : (∃ w, G.Adj v w ∧ e v < e w) ↔ e v < e u :=
      ⟨fun ⟨w, hw, hl⟩ => uniq v u w ha.symm hw ▸ hl, fun hl => ⟨u, ha.symm, hl⟩⟩
    have h3 : e u ≠ e v := fun h => ha.ne (e.injective h)
    simp only [h1, h2, ne_eq, decide_eq_decide]
    intro h4
    rcases lt_or_gt_of_ne h3 with h5 | h5
    · exact absurd (h4.1 h5) (not_lt.2 h5.le)
    · exact absurd (h4.2 h5) (not_lt.2 h5.le)
  push Not at hk2
  have hp := SimpleGraph.IsSRGWith.param_eq G h hNpos
  rw [Nat.sub_zero] at hp
  have hpos : 0 < k * (k-1) := Nat.mul_pos (by omega) (by omega)
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, mul_zero] at hp; omega
    · exact h0
  have hNk : k + 1 ≤ N := by
    by_contra hcon
    have : N - k - 1 = 0 := by omega
    rw [this, zero_mul] at hp; omega
  -- `m ≤ k`
  have hmk : m ≤ k := by
    have h1 : 1 < (G.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, h.regular.degree_eq x]; exact hk2
    obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 h1
    have hy' : G.Adj x y := by simpa using hy
    have hz' : G.Adj x z := by simpa using hz
    have h2 := hc y z hyz fun ha => no_triangle hG hy' hz' ha
    have h3 : cd G y z ≤ dg G y := Finset.sum_le_sum fun w _ => by
      have h4 := A_nonneg (G := G) y w
      by_cases h5 : G.Adj w z
      · rw [A_pos h5, mul_one]
      · rw [A_zero h5, mul_zero]; exact h4
    rw [h2, hk] at h3
    exact_mod_cast h3
  rcases hmk.eq_or_lt with hmk | hmk
  · -- complete bipartite case
    refine good_of_proper (fun u => decide (G.Adj x u)) fun u v ha => ?_
    intro heq
    have heq' : G.Adj x u ↔ G.Adj x v := decide_eq_decide.1 heq
    by_cases h1 : G.Adj x u
    · exact no_triangle hG h1 (heq'.1 h1) ha
    · have hux : u ≠ x := fun h2 => h1 (heq'.2 (h2 ▸ ha))
      have h2 := hc u x hux fun h3 => h1 h3.symm
      have h3 : ∑ w, (A G u w - A G u w * A G w x) = 0 := by
        rw [Finset.sum_sub_distrib]
        change dg G u - cd G u x = 0
        rw [h2, hk, hmk]; ring
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => by
        have h5 := A_nonneg (G := G) u w
        by_cases h6 : G.Adj w x
        · rw [A_pos h6]; simp
        · rw [A_zero h6]; simpa using h5).1 h3 v (mem_univ v)
      have h7 : ¬ G.Adj v x := fun h8 => h1 (heq'.2 h8.symm)
      rw [A_pos ha, A_zero h7] at h4
      norm_num at h4
  -- generic case
  have hV : (Fintype.card V : ℝ) = N := by rw [hcard]
  have hNr : (0:ℝ) < Fintype.card V := by rw [hV]; exact_mod_cast hNpos
  have hpr : (m:ℝ) * (Fintype.card V - k - 1) = k * (k - 1) := by
    rw [hV]
    have h1 : ((k * (k-1) : ℕ) : ℝ) = (((N-k-1) * m : ℕ) : ℝ) := by rw [hp]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)] at h1
    push_cast at h1
    linarith
  have hS : TwinSel G (fun x => {x}) := twinSel_singleton
  have ht : ∀ x : V, ((({x} : Finset V).card : ℕ) : ℝ) = 1 := fun x => by simp
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc' : ∀ u v, ¬ G.Adj u v → v ∉ ({u} : Finset V) → cd G u v = (m:ℝ) := fun u v h1 h2 =>
    hc u v (fun h3 => h2 (by rw [h3]; exact Finset.mem_singleton_self v)) h1
  by_cases h5 : 5 * k ≤ N
  · exact regular_uniform_low_degree hG hS hk ht hpr hNr (by rw [hV]; exact_mod_cast h5) hm' hc'
  · push Not at h5
    obtain ⟨k1, k2⟩ := srg_krein hG hk hc hNr hpr hm' (by exact_mod_cast hmk)
    have hpar := srg_params hm hmk hp h5 k1 k2
    refine regular_variance hG hS hk ht hpr ?_
    have hvar : var G (fun x => {x}) (m:ℝ) = 0 :=
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
        split_ifs with h1
        · rw [hc' u v h1.1 h1.2]; ring
        · rfl
    rw [hvar, hV, mul_zero]
    exact mul_nonneg (by positivity) (by linarith)

/-- The bound passes to any graph mapping homomorphically onto a good graph with equal fibres
(in particular to all spanning subgraphs of uniform blow-ups). -/
theorem good_of_uniform_hom {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (hH : Good H) (φ : V → W) (hφ : ∀ u v, G.Adj u v → H.Adj (φ u) (φ v)) (t : ℕ)
    (ht : ∀ w, (univ.filter fun v => φ v = w).card = t) : Good G := by
  classical
  obtain ⟨c, hc⟩ := hH
  have fib : ∀ F : W → ℝ, ∑ v, F (φ v) = t * ∑ w, F w := by
    intro F
    rw [← Finset.sum_fiberwise (s := univ) (g := φ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F w)
      (fun v hv => by rw [(Finset.mem_filter.1 hv).2]), Finset.sum_const, ht, nsmul_eq_mul]
  have hcard : (Fintype.card V : ℝ) = t * Fintype.card W := by
    have := fib fun _ => 1
    simpa using this
  refine good_of_mono G (c := fun v => c (φ v)) ?_
  have h1 : mono G (fun v => c (φ v)) ≤ t * (t * mono H c) := by
    unfold mono
    calc _ ≤ ∑ u, ∑ v, (if H.Adj (φ u) (φ v) ∧ c (φ u) = c (φ v) then (1:ℝ) else 0) := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          by_cases h : G.Adj u v ∧ c (φ u) = c (φ v)
          · rw [ite_eq_left h, ite_eq_left ⟨hφ u v h.1, h.2⟩]
          · rw [ite_eq_right h]; split_ifs <;> norm_num
      _ = _ := by
          simp_rw [fun u => fib fun w => if H.Adj (φ u) w ∧ c (φ u) = c w then (1:ℝ) else 0]
          rw [← Finset.mul_sum,
            fib fun a => ∑ w, if H.Adj a w ∧ c a = c w then (1:ℝ) else 0]
  rw [hcard]
  have h2 := mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ t*t by positivity)
  calc _ ≤ _ := h1
    _ = t*t*mono H c := by ring
    _ ≤ _ := h2
    _ = _ := by ring

end

open scoped Classical in
/-- Conclusion of `Erdos23.erdos_23` for every graph on `5n` vertices with an equal-fibre
homomorphism to a triangle-free strongly regular graph (`φ = id` gives the graph itself). -/
theorem erdos_23_of_srg_blowup (n : ℕ) (V : Type) [Fintype V] (hV : Fintype.card V = 5 * n)
    (G : SimpleGraph V) {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {N k m : ℕ} (hH : H.IsSRGWith N k 0 m)
    (φ : G →g H) (t : ℕ) (ht : ∀ w, (univ.filter fun v => φ v = w).card = t) :
    ∃ (H : SimpleGraph V),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2 := by
  obtain ⟨K, h1, h2, h3⟩ := (good_of_uniform_hom (srg_good hH) φ
    (fun u v h => φ.map_rel h) t (fun w => by rw [← ht w])).deletion
  refine ⟨K, h1, h2, ?_⟩
  rw [hV] at h3
  nlinarith

open scoped Classical in
/-- Conclusion of `Erdos23.erdos_23` for triangle-free `G` meeting the fourth-moment inequality. -/
theorem erdos_23_of_fourth_moment (n : ℕ) (V : Type) [Fintype V] (hV : Fintype.card V = 5 * n)
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (h : 25 * (∑ x, G.degree x)^2 +
        100 * ∑ u, ∑ v, (univ.filter fun w => G.Adj u w ∧ G.Adj w v).card ^ 2 +
        100 * ∑ x, G.degree x ≤
      100 * ∑ x, ∑ y, (if G.Adj x y then G.degree x * G.degree y else 0) +
        100 * ∑ x, G.degree x ^ 2 + 2 * (Fintype.card V)^2 * ∑ x, G.degree x) :
    ∃ (H : SimpleGraph V),
      H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2 := by
  obtain ⟨K, h1, h2, h3⟩ := (fourth_moment_nat hG h).deletion
  refine ⟨K, h1, h2, ?_⟩
  rw [hV] at h3
  nlinarith

end P23Moment
