import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Erdős 23: minimum-counterexample expansion (partial result; NOT the full conjecture)

Self-contained modulo Mathlib.  Layers: `P23Core`, `P23Far`, `P23Shell` (verbatim from
`p23_i3_shell.lean`), `P23Moment` (excerpt of `p23_i3_edge_shell_moment.lean`), and the new
`P23Critical`.  New main theorems: `glue`, `MinCE.expansion`, `MinCE.correlated`,
`MinCE.bipartite_expansion`, `MinCE.min_degree`, `MinCE.vertex_correlated`,
`MinCE.common_neighbour`, `MinCE.moment`, `erdos23_iff_all_orders`, `erdos23_iff_no_minCE`.
-/

/-!
# Erdős 23: the 99%-`C₅`-core theorem (partial result; NOT the full conjecture)

If a triangle-free graph on `N` vertices becomes `C₅`-colourable after removing at most `N/100`
vertices, then deleting at most `N²/25` edges makes it bipartite.  Self-contained modulo Mathlib.
Main theorems: `P23Core.core99`, `P23Core.erdos_23_of_core99`.
-/

open Finset

namespace P23Core

/-! ### 1. Rational inequalities (masses normalised so that the whole vertex set has mass 1) -/

/-- Two masses with product above `7/200` have sum above `187/500`. -/
theorem pair_sum_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 7/200 < a*b) :
    187/500 < a + b := by
  nlinarith [sq_nonneg (a-b)]

theorem sum_rot (t : Fin 5) (F : Fin 5 → ℝ) :
    ∑ q, F q = F t + F (t+1) + F (t+2) + F (t+3) + F (t+4) := by
  fin_cases t <;> simp [Fin.sum_univ_five] <;> ring

/-- Part-size bounds in the nontrivial case. -/
theorem part_bounds {A : Fin 5 → ℝ} (h0 : ∀ i, 0 ≤ A i) (hS : ∑ i, A i ≤ 1)
    (hp : ∀ i, 7/200 < A i * A (i+1)) (i : Fin 5) : 2/15 < A i ∧ A i < 63/250 := by
  have up : ∀ j, A j < 63/250 := by
    intro j
    have h1 := pair_sum_lower (h0 _) (h0 _) (hp (j+1))
    have h2 := pair_sum_lower (h0 _) (h0 _) (hp (j+3))
    rw [sum_rot j] at hS
    rw [show j+1+1 = j+2 by omega] at h1
    rw [show j+3+1 = j+4 by omega] at h2
    linarith
  refine ⟨?_, up i⟩
  have := up (i+1)
  nlinarith [hp i, h0 i, h0 (i+1)]

theorem inv_tangent {s c : ℝ} (hs : 0 < s) (hc : 0 < c) : 2/c - s/c^2 ≤ s⁻¹ := by
  rw [← sub_nonneg]
  have : s⁻¹ - (2/c - s/c^2) = (s-c)^2/(s*c^2) := by field_simp; ring
  rw [this]; positivity

/-- Reciprocal adjacent-sum averaging together with the probability bounds. -/
theorem reciprocal_average {A : Fin 5 → ℝ} (h0 : ∀ i, 0 ≤ A i) (hS : ∑ i, A i ≤ 1)
    (hp : ∀ i, 7/200 < A i * A (i+1)) :
    ∃ r : Fin 5 → ℝ, (∀ i, 3/20 ≤ r i ∧ r i ≤ 11/50) ∧ ∑ i, r i = 1 ∧
      ∑ i, r i * (A i * A (i+1)) ≤ (∑ i, A i)^2/25 := by
  set S := ∑ i, A i with hSd
  let s : Fin 5 → ℝ := fun i => A i + A (i+1)
  have hb := part_bounds h0 hS hp
  have slo : ∀ i, 187/500 < s i := fun i => pair_sum_lower (h0 _) (h0 _) (hp i)
  have spos : ∀ i, 0 < s i := fun i => by linarith [slo i]
  have shi : ∀ i, s i < 493/1000 := by
    intro i
    have h1 := pair_sum_lower (h0 _) (h0 _) (hp (i+2))
    have h2 := (hb (i+4)).1
    have h3 := sum_rot i A
    rw [show i+2+1 = i+3 by omega] at h1
    simp only [s]; linarith
  have ssum : ∑ i, s i = 2*S := by
    simp only [s, hSd, Fin.sum_univ_five]; simp; ring
  have Spos : 0 < S := by
    have := sum_rot 0 A
    linarith [(hb 0).1, (hb (0+1)).1, (hb (0+2)).1, (hb (0+3)).1, (hb (0+4)).1]
  let R := ∑ i, (s i)⁻¹
  have Rrot : ∀ i, R = (s i)⁻¹ + (s (i+1))⁻¹ + (s (i+2))⁻¹ + (s (i+3))⁻¹ + (s (i+4))⁻¹ :=
    fun i => sum_rot i _
  have Rlow : 25/(2*S) ≤ R := by
    have h : ∑ i, (2/(2*S/5) - s i/(2*S/5)^2) ≤ R :=
      Finset.sum_le_sum fun i _ => inv_tangent (spos i) (by positivity)
    have e : ∑ i, (2/(2*S/5) - s i/(2*S/5)^2) = 25/(2*S) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, ssum]
      simp; field_simp; norm_num
    linarith
  have Rpos : 0 < R := lt_of_lt_of_le (by positivity) Rlow
  have Rhi : R ≤ 5 * (500/187) := by
    have : ∀ i, (s i)⁻¹ ≤ 500/187 := fun i => by
      rw [inv_le_comm₀ (spos i) (by norm_num)]; linarith [slo i]
    rw [Rrot 0]; linarith [this 0, this (0+1), this (0+2), this (0+3), this (0+4)]
  refine ⟨fun i => (s i)⁻¹ / R, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_div_iff₀ Rpos]
    have : (1000/493:ℝ) ≤ (s i)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (spos i)]; linarith [shi i]
    linarith
  · rw [div_le_iff₀ Rpos]
    have tl : ∀ j, 5 - 25/4 * s j ≤ (s j)⁻¹ := fun j => by
      have := inv_tangent (spos j) (show (0:ℝ) < 2/5 by norm_num)
      norm_num at this; linarith
    have h1 := sum_rot i s
    have key : 39/50 * (s i)⁻¹ ≤ 11/50*(15/2 + 25/4*s i) := by
      rw [← div_eq_mul_inv, div_le_iff₀ (spos i)]
      nlinarith [slo i]
    have := Rrot i
    linarith [tl (i+1), tl (i+2), tl (i+3), tl (i+4)]
  · rw [← Finset.sum_div]; exact div_self Rpos.ne'
  · have h1 : ∀ i, (s i)⁻¹ * (A i * A (i+1)) ≤ s i/4 := fun i => by
      rw [inv_mul_le_iff₀ (spos i)]
      simp only [s]; nlinarith [sq_nonneg (A i - A (i+1))]
    have h2 : ∑ i, (s i)⁻¹ * (A i * A (i+1)) ≤ S/2 := by
      calc _ ≤ ∑ i, s i/4 := Finset.sum_le_sum fun i _ => h1 i
        _ = S/2 := by rw [← Finset.sum_div, ssum]; ring
    have h3 : ∑ i, (s i)⁻¹ / R * (A i * A (i+1)) = (∑ i, (s i)⁻¹ * (A i * A (i+1)))/R := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, div_le_iff₀ Rpos]
    have : S^2/25 * (25/(2*S)) = S/2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left Rlow (show 0 ≤ S^2/25 by positivity)]

/-- Outsider inequality, homogeneous form: `h(z+y+2d) ≤ h²+4M`. -/
theorem outsider_quadratic {h l d y z M : ℝ} (hh : 0 < h) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyl : y ≤ l) (hzl : z ≤ l) (hyh : y ≤ h) (hzh : z ≤ h) (hd : 0 ≤ d) (hdl : d ≤ 2*l)
    (hM : l*d + z*y ≤ M) : h*(z+y+2*d) ≤ h^2 + 4*M := by
  have hl : 0 ≤ l := hy.trans hyl
  by_cases hc : h ≤ 2*l
  · have h1 : h*d ≤ 2*l*d := mul_le_mul_of_nonneg_right hc hd
    have h2 : h*(z+y) ≤ h^2 + 4*(z*y) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hyh) (sub_nonneg.2 hzh), mul_nonneg hy hz]
    nlinarith
  · push Not at hc
    have h1 : d*(h-2*l) ≤ 2*l*(h-2*l) := mul_le_mul_of_nonneg_right hdl (by linarith)
    have h2 : h*(z+y) - 4*(z*y) + 4*l*(h-2*l) ≤ h^2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hyl) (sub_nonneg.2 hzl), sq_nonneg (h-4*l),
        sq_nonneg (z-y), sq_nonneg (z+y-h/2), sq_nonneg (4*l-h), sq_nonneg (z+y-2*l),
        sq_nonneg (8*l-3*h), sq_nonneg (z+y-l), mul_nonneg hy hz]
    nlinarith

/-- Final budget. -/
theorem final_budget {e b M : ℝ} (he : 0 ≤ e) (heb : e ≤ b) (hb : b ≤ 1/100) (hM : 0 ≤ M) :
    (1-e)^2/25 - 3*M/20 + 15*(b-e)*M + e*(143/2500 + 15*M + b) ≤ 1/25 := by
  nlinarith [mul_nonneg he (sub_nonneg.2 hb), mul_nonneg hM (sub_nonneg.2 hb),
    mul_nonneg he (sub_nonneg.2 (heb.trans hb))]

/-! ### 2. The five alternating colourings of `C₅` -/

/-- Cut `i` colours the path `i+1, i+2, …, i+5 = i` alternately; only pair `(i,i+1)` is lost. -/
def col (i p : Fin 5) : Bool := (p - i - 1).val % 2 = 0

theorem col_consecutive : ∀ i p : Fin 5, col i p = col i (p+1) ↔ i = p := by decide

/-- Separation multiplicity by cyclic distance. -/
def mult (d : Fin 5) : ℕ := ![0,4,2,2,4] d

theorem col_multiplicity : ∀ t q : Fin 5,
    (univ.filter fun i => (!col i t) = col i q).card = mult (q - t) := by decide

/-! ### 3. Transfer from a 2-colouring to the FormalConjectures deletion predicate -/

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


theorem sum_prod_ite {V : Type*} [Fintype V] (P Q : V → Prop) [DecidablePred P]
    [DecidablePred Q] :
    ∑ u, ∑ v, (if P u ∧ Q v then (1:ℝ) else 0)
      = ((univ.filter P).card : ℝ) * ((univ.filter Q).card : ℝ) := by
  rw [← Finset.sum_boole, ← Finset.sum_boole, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : P u <;> by_cases h2 : Q v <;> simp [h1, h2]

theorem no_triangle {V : Type*} {G : SimpleGraph V} (h : G.CliqueFree 3) {u a b : V}
    (h1 : G.Adj u a) (h2 : G.Adj u b) (h3 : G.Adj a b) : False := by
  classical
  exact h {u, a, b} (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)

section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (B : Finset V) (f : V → Fin 5)

open scoped Classical in
/-- Size of core part `q`. -/
noncomputable def part (q : Fin 5) : ℝ := ((univ.filter fun v => v ∉ B ∧ f v = q).card : ℝ)

open scoped Classical in
/-- Number of neighbours of `u` in core part `q`. -/
noncomputable def cdeg (u : V) (q : Fin 5) : ℝ :=
  ((univ.filter fun v => v ∉ B ∧ f v = q ∧ G.Adj u v).card : ℝ)

open scoped Classical in
/-- Number of missing pairs between core parts `q` and `q+1`. -/
noncomputable def miss (q : Fin 5) : ℝ :=
  ∑ a, ∑ b, if (a ∉ B ∧ f a = q) ∧ (b ∉ B ∧ f b = q+1) ∧ ¬ G.Adj a b then 1 else 0

/-- `u` sees more than half of both core parts adjacent to part `p`. -/
def Heavy (u : V) (p : Fin 5) : Prop :=
  part B f (p+1) < 2 * cdeg G B f u (p+1) ∧ part B f (p+4) < 2 * cdeg G B f u (p+4)

theorem miss_nonneg (q : Fin 5) : 0 ≤ miss G B f q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem cdeg_nonneg (u : V) (q : Fin 5) : 0 ≤ cdeg G B f u q := Nat.cast_nonneg _

variable {G B f}

/-- Neighbourhoods of `u` in consecutive parts span missing rectangles. -/
theorem missing_rectangles (hG : G.CliqueFree 3) (u : V) :
    ∑ q, cdeg G B f u q * cdeg G B f u (q+1) ≤ ∑ q, miss G B f q := by
  classical
  refine Finset.sum_le_sum fun q _ => ?_
  have := sum_prod_ite (fun v => v ∉ B ∧ f v = q ∧ G.Adj u v)
    (fun v => v ∉ B ∧ f v = q+1 ∧ G.Adj u v)
  unfold cdeg miss
  refine le_trans (le_of_eq ?_) (le_trans (le_of_eq this.symm) ?_)
  · congr!
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases h : (a ∉ B ∧ f a = q ∧ G.Adj u a) ∧ (b ∉ B ∧ f b = q+1 ∧ G.Adj u b)
  · have h3 : ¬ G.Adj a b := fun h3 => no_triangle hG h.1.2.2 h.2.2.2 h3
    rw [ite_eq_left h, ite_eq_left ⟨⟨h.1.1, h.1.2.1⟩, ⟨h.2.1, h.2.2.1⟩, h3⟩]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

/-- Two vertices each seeing a majority of the same core part have a common neighbour. -/
theorem majority_not_adj (hG : G.CliqueFree 3) {u w : V} {q : Fin 5}
    (hu : part B f q < 2 * cdeg G B f u q) (hw : part B f q < 2 * cdeg G B f w q) :
    ¬ G.Adj u w := by
  classical
  intro ha
  let U := univ.filter fun v => v ∉ B ∧ f v = q ∧ G.Adj u v
  let W := univ.filter fun v => v ∉ B ∧ f v = q ∧ G.Adj w v
  have hdis : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [U, W, mem_filter, mem_univ, true_and] at h1 h2
    exact no_triangle hG ha h1.2.2 h2.2.2
  have hsub : U ∪ W ⊆ univ.filter fun v => v ∉ B ∧ f v = q := by
    intro a
    simp only [U, W, mem_union, mem_filter, mem_univ, true_and]
    tauto
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at h
  have h' : cdeg G B f u q + cdeg G B f w q ≤ part B f q := by
    unfold cdeg part
    have : ((U.card + W.card : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h
    push_cast at this
    convert this
  linarith

theorem fin5_cases : ∀ p q : Fin 5, q = p ∨ q = p+1 ∨ p = q+1 ∨ q+4 = p+1 ∨ p+4 = q+1 := by
  decide

/-- Heavy absorption: adjacent heavy vertices lie in consecutive parts. -/
theorem heavy_consecutive (hG : G.CliqueFree 3) {u w : V} {p q : Fin 5}
    (hu : Heavy G B f u p) (hw : Heavy G B f w q) (ha : G.Adj u w) : q = p+1 ∨ p = q+1 := by
  rcases fin5_cases p q with h | h | h | h | h
  · subst h; exact absurd ha (majority_not_adj hG hu.1 hw.1)
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd ha (majority_not_adj hG hu.1 (h ▸ hw.2))
  · exact absurd ha (majority_not_adj hG (h ▸ hu.2) hw.1)

open scoped Classical in
theorem sum_by_part (u : V) (F : Fin 5 → ℝ) :
    ∑ v, (if v ∉ B ∧ G.Adj u v then F (f v) else 0) = ∑ q, F q * cdeg G B f u q := by
  unfold cdeg
  simp_rw [← Finset.sum_boole, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (f v)]
  · by_cases h : v ∉ B ∧ G.Adj u v
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, rfl, h.2⟩, mul_one]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.1, h'.2.2⟩), mul_zero]
  · intro q _ hq
    rw [ite_eq_right (fun h => hq h.2.1.symm), mul_zero]
  · simp

/-- Cheap-cut case: averaging the two constant colourings of the outsiders. -/
theorem cheap_case
    (hf : ∀ u v, u ∉ B → v ∉ B → G.Adj u v → f v = f u + 1 ∨ f u = f v + 1) (i : Fin 5) :
    ∃ c : V → Bool, mono G c ≤ 2 * (part B f i * part B f (i+1)) +
      (B.card : ℝ) * (Fintype.card V : ℝ) := by
  classical
  let c : Bool → V → Bool := fun s u => if u ∈ B then s else col i (f u)
  have key : mono G (c true) + mono G (c false) ≤
      4 * (part B f i * part B f (i+1)) + 2 * ((B.card : ℝ) * (Fintype.card V : ℝ)) := by
    have hpt : ∀ u v, (if G.Adj u v ∧ c true u = c true v then (1:ℝ) else 0) +
        (if G.Adj u v ∧ c false u = c false v then 1 else 0) ≤
        (2 * (if (u ∉ B ∧ f u = i) ∧ (v ∉ B ∧ f v = i+1) then (1:ℝ) else 0) +
          (if u ∈ B ∧ True then 1 else 0)) +
        (2 * (if (v ∉ B ∧ f v = i) ∧ (u ∉ B ∧ f u = i+1) then (1:ℝ) else 0) +
          (if v ∈ B ∧ True then 1 else 0)) := by
      intro u v
      by_cases ha : G.Adj u v
      swap
      · simp only [ha, false_and, ite_false, add_zero]; positivity
      by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
      · simp [c, hu, hv, ha]
      · simp only [c, hu, hv, ha]; cases col i (f v) <;> simp
      · simp only [c, hu, hv, ha]; cases col i (f u) <;> simp
      · simp only [c, hu, hv, ha, ite_false, true_and, not_false_eq_true, false_and, add_zero]
        by_cases hc : col i (f u) = col i (f v)
        · rcases hf u v hu hv ha with h | h
          · rw [h] at hc
            have := (col_consecutive _ _).1 hc
            rw [ite_eq_left (h ▸ hc), ite_eq_left ⟨this.symm, by rw [h, this]⟩]
            split_ifs <;> norm_num
          · rw [h] at hc
            have := (col_consecutive _ _).1 hc.symm
            rw [ite_eq_left (h ▸ hc), ite_eq_left (c := f v = i ∧ f u = i+1) ⟨this.symm, by rw [h, this]⟩]
            split_ifs <;> norm_num
        · rw [ite_eq_right hc, add_zero]; positivity
    unfold mono
    simp_rw [← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpt u v) ?_
    simp_rw [Finset.sum_add_distrib (f := fun v => _ + _)]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun u v => 2 * (if (v ∉ B ∧ f v = i) ∧ (u ∉ B ∧ f u = i+1)
      then (1:ℝ) else 0) + (if v ∈ B ∧ True then 1 else 0))]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_prod_ite (fun u => u ∉ B ∧ f u = i) (fun v => v ∉ B ∧ f v = i+1),
      sum_prod_ite (fun u => u ∈ B) (fun _ => True)]
    have h1 : part B f i = ((univ.filter fun v => v ∉ B ∧ f v = i).card : ℝ) := by
      unfold part; congr!
    have h2 : part B f (i+1) = ((univ.filter fun v => v ∉ B ∧ f v = i+1).card : ℝ) := by
      unfold part; congr!
    rw [h1, h2]
    simp only [Finset.filter_true, Finset.card_univ, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    linarith
  by_cases h : mono G (c true) ≤ mono G (c false)
  · exact ⟨c true, by linarith⟩
  · exact ⟨c false, by linarith⟩

/-- Absorbed vertices: neighbours in non-consecutive core parts are few. -/
theorem absorbed_bad {x : Fin 5 → ℝ} {M N : ℝ} (hN : 0 < N) (h0 : ∀ q, 0 ≤ x q)
    (hM : ∑ q, x q * x (q+1) ≤ M) (p : Fin 5) (h1 : N/15 ≤ x (p+1)) (h4 : N/15 ≤ x (p+4)) :
    x p + x (p+2) + x (p+3) ≤ 15 * (M/N) := by
  rw [sum_rot p] at hM
  simp only [show p+1+1 = p+2 by omega, show p+2+1 = p+3 by omega, show p+3+1 = p+4 by omega,
    show p+4+1 = p by omega] at hM
  have a1 := mul_le_mul_of_nonneg_left h1 (h0 p)
  have a2 := mul_le_mul_of_nonneg_left h1 (h0 (p+2))
  have a3 := mul_le_mul_of_nonneg_left h4 (h0 (p+3))
  have a4 := mul_nonneg (h0 (p+2)) (h0 (p+3))
  have a5 := mul_nonneg (h0 (p+4)) (h0 p)
  rw [← mul_div_assoc, le_div_iff₀ hN]
  nlinarith

/-- Unabsorbed vertices: total weighted cost. -/
theorem unabsorbed_cost {x : Fin 5 → ℝ} {M N : ℝ} (hN : 0 < N) (h0 : ∀ q, 0 ≤ x q)
    (hM : ∑ q, x q * x (q+1) ≤ M) (t : Fin 5) (ht : ∀ q, x q ≤ x t)
    (h2 : x (t+2) ≤ 13/100*N) (h3 : x (t+3) ≤ 13/100*N) :
    ∑ q, 11/50 * (mult (q - t) : ℝ) * x q ≤ 143/2500 * N + 15 * (M/N) := by
  rw [sum_rot t] at hM ⊢
  simp only [show t+1+1 = t+2 by omega, show t+2+1 = t+3 by omega, show t+3+1 = t+4 by omega,
    show t+4+1 = t by omega] at hM
  simp only [show t-t = 0 by omega, show t+1-t = 1 by omega, show t+2-t = 2 by omega,
    show t+3-t = 3 by omega, show t+4-t = 4 by omega]
  have m0 : mult 0 = 0 := rfl
  have m1 : mult 1 = 4 := rfl
  have m2 : mult 2 = 2 := rfl
  have m3 : mult 3 = 2 := rfl
  have m4 : mult 4 = 4 := rfl
  rw [m0, m1, m2, m3, m4]
  have hM0 : 0 ≤ M := by
    refine le_trans ?_ hM
    have := h0 t; have := h0 (t+1); have := h0 (t+2); have := h0 (t+3); have := h0 (t+4)
    positivity
  have key := outsider_quadratic (h := 13/100*N) (l := x t) (d := x (t+1) + x (t+4))
    (y := x (t+2)) (z := x (t+3)) (M := M) (by positivity) (h0 _) (h0 _) (ht _) (ht _) h2 h3
    (add_nonneg (h0 _) (h0 _)) (by linarith [ht (t+1), ht (t+4)])
    (by nlinarith [mul_nonneg (h0 (t+1)) (h0 (t+2)), mul_nonneg (h0 (t+3)) (h0 (t+4))])
  have hdiv : M = (M/N)*N := by field_simp
  have hq : 0 ≤ M/N := by positivity
  have : x (t+3) + x (t+2) + 2*(x (t+1) + x (t+4)) ≤ 13/100*N + 400/13*(M/N) := by
    refine le_of_mul_le_mul_left (a := 13/100*N) ?_ (by positivity)
    refine key.trans (le_of_eq ?_)
    have : 13/100*N*(400/13*(M/N)) = 4*((M/N)*N) := by ring
    rw [mul_add, this, ← hdiv]; ring
  push_cast
  linarith

end
section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : Finset V} {f : V → Fin 5}

/-- Extended labels `g`, unabsorbed set `E`, and majority part `t`. -/
theorem labels (G : SimpleGraph V) (B : Finset V) (f : V → Fin 5) :
    ∃ (g : V → Fin 5) (E : V → Prop) (t : V → Fin 5),
      (∀ u, E u → u ∈ B) ∧ (∀ u, u ∉ B → g u = f u) ∧
      (∀ u, u ∈ B → ¬ E u → Heavy G B f u (g u)) ∧ (∀ u, E u → ∀ p, ¬ Heavy G B f u p) ∧
      (∀ u q, cdeg G B f u q ≤ cdeg G B f u (t u)) := by
  classical
  have ht : ∀ u, ∃ t, ∀ q, cdeg G B f u q ≤ cdeg G B f u t := fun u => by
    obtain ⟨t, _, h⟩ := Finset.exists_max_image univ (cdeg G B f u) ⟨0, mem_univ _⟩
    exact ⟨t, fun q => h q (mem_univ _)⟩
  choose t ht using ht
  refine ⟨fun u => if h : u ∈ B ∧ ∃ p, Heavy G B f u p then h.2.choose else f u,
    fun u => u ∈ B ∧ ¬ ∃ p, Heavy G B f u p, t, fun u h => h.1, ?_, ?_, ?_, ht⟩
  · intro u hu; simp [hu]
  · intro u hu hE
    have h : u ∈ B ∧ ∃ p, Heavy G B f u p := ⟨hu, by by_contra h; exact hE ⟨hu, h⟩⟩
    simp only [dite_eq_left h]
    exact h.2.choose_spec
  · intro u h p hp; exact h.2 ⟨p, hp⟩

/-- Main case: every consecutive product exceeds `7N²/200`. -/
theorem main_case (hG : G.CliqueFree 3)
    (hf : ∀ u v, u ∉ B → v ∉ B → G.Adj u v → f v = f u + 1 ∨ f u = f v + 1)
    (hN : 0 < (Fintype.card V : ℝ)) (hB : 100 * (B.card : ℝ) ≤ Fintype.card V)
    (hp : ∀ i, 7/200 * (Fintype.card V : ℝ)^2 < part B f i * part B f (i+1)) :
    ∃ c : V → Bool, mono G c ≤ 2 * ((Fintype.card V : ℝ)^2 / 25) := by
  classical
  obtain ⟨g, E, t, hEB, hgf, hgh, hEh, ht⟩ := labels G B f
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  let A : Fin 5 → ℝ := fun q => ((univ.filter fun v => ¬ E v ∧ g v = q).card : ℝ)
  let e : ℝ := ((univ.filter E).card : ℝ)
  let M : ℝ := ∑ q, miss G B f q
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun q _ => miss_nonneg G B f q
  have he0 : 0 ≤ e := Nat.cast_nonneg _
  have heb : e ≤ B.card := Nat.cast_le.2 (Finset.card_le_card fun v hv => hEB v (by simpa using hv))
  have p0 : ∀ q, 0 ≤ part B f q := fun q => Nat.cast_nonneg _
  have A0 : ∀ q, 0 ≤ A q := fun q => Nat.cast_nonneg _
  have pA : ∀ q, part B f q ≤ A q := by
    intro q
    refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact ⟨fun h => hv.1 (hEB v h), (hgf v hv.1).trans hv.2⟩
  have Asum : ∑ q, A q = N - e := by
    have h1 : ∑ q, A q = ((univ.filter fun v => ¬ E v).card : ℝ) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := univ) (fun _ _ => mem_univ _)]
      push_cast
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.filter_filter]
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) E
    have h3 : e + ((univ.filter fun v => ¬ E v).card : ℝ) = N := by
      simp only [e, hNd, ← Finset.card_univ]; exact_mod_cast h2
    rw [h1]; linarith
  -- core part bounds
  have psum : ∑ q, part B f q ≤ N := by
    calc _ ≤ ∑ q, A q := Finset.sum_le_sum fun q _ => pA q
      _ ≤ N := by linarith
  have pb : ∀ q, 2/15 < part B f q / N ∧ part B f q / N < 63/250 := by
    refine part_bounds (fun q => div_nonneg (p0 q) hN.le) ?_ ?_
    · rw [← Finset.sum_div, div_le_one hN]; exact psum
    · intro q
      rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]
      have := hp q; nlinarith
  have pb1 : ∀ q, 2/15 * N < part B f q := fun q => (lt_div_iff₀ hN).1 (pb q).1
  have pb2 : ∀ q, part B f q < 63/250 * N := fun q => (div_lt_iff₀ hN).1 (pb q).2
  -- probabilities
  obtain ⟨r, hr, hr1, hrA⟩ := reciprocal_average (A := fun q => A q / N)
    (fun q => div_nonneg (A0 q) hN.le)
    (by rw [← Finset.sum_div, div_le_one hN, Asum]; linarith)
    (by
      intro q
      change 7/200 < A q / N * (A (q+1) / N)
      rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]
      have := hp q
      have := mul_le_mul (pA q) (pA (q+1)) (p0 _) (A0 _)
      nlinarith)
  have r0 : ∀ i, 0 ≤ r i := fun i => by linarith [(hr i).1]
  let c : Fin 5 → V → Bool := fun i u => if E u then !col i (t u) else col i (g u)
  let ρ : V → V → ℝ := fun u v => ∑ i, r i * (if c i u = c i v then 1 else 0)
  have ρ0 : ∀ u v, 0 ≤ ρ u v := fun u v => Finset.sum_nonneg fun i _ =>
    mul_nonneg (r0 i) (by split_ifs <;> norm_num)
  have ρ1 : ∀ u v, ρ u v ≤ 1 := fun u v => by
    rw [← hr1]
    refine Finset.sum_le_sum fun i _ => ?_
    have := r0 i
    split_ifs <;> linarith
  have ρs : ∀ u v, ρ u v = ρ v u := fun u v => by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eq_comm]
  -- the four charges
  let Φ1 : V → V → ℝ := fun u v => ∑ i, r i *
    ((if (¬ E u ∧ g u = i) ∧ (¬ E v ∧ g v = i+1) then 1 else 0) -
     (if (u ∉ B ∧ f u = i) ∧ (v ∉ B ∧ f v = i+1) ∧ ¬ G.Adj u v then 1 else 0))
  let Φ2 : V → V → ℝ := fun u v => if u ∈ B ∧ ¬ E u then
    (if v ∉ B ∧ G.Adj u v then (if f v ≠ g u + 1 ∧ f v ≠ g u + 4 then 1 else 0) else 0) else 0
  let Φ3 : V → V → ℝ := fun u v => if E u then (if v ∉ B ∧ G.Adj u v then ρ u v else 0) else 0
  let Φ4 : V → V → ℝ := fun u v => if E u ∧ v ∈ B then 1 else 0
  let Φ : V → V → ℝ := fun u v => Φ1 u v + Φ2 u v + Φ3 u v + Φ4 u v
  have t1 : ∀ u v i, 0 ≤ r i *
    ((if (¬ E u ∧ g u = i) ∧ (¬ E v ∧ g v = i+1) then (1:ℝ) else 0) -
     (if (u ∉ B ∧ f u = i) ∧ (v ∉ B ∧ f v = i+1) ∧ ¬ G.Adj u v then 1 else 0)) := by
    intro u v i
    refine mul_nonneg (r0 i) ?_
    by_cases h : (u ∉ B ∧ f u = i) ∧ (v ∉ B ∧ f v = i+1) ∧ ¬ G.Adj u v
    · have h' : (¬ E u ∧ g u = i) ∧ (¬ E v ∧ g v = i+1) :=
        ⟨⟨fun x => h.1.1 (hEB _ x), (hgf _ h.1.1).trans h.1.2⟩,
          ⟨fun x => h.2.1.1 (hEB _ x), (hgf _ h.2.1.1).trans h.2.1.2⟩⟩
      rw [ite_eq_left h, ite_eq_left h']; norm_num
    · rw [ite_eq_right h, sub_zero]; split_ifs <;> norm_num
  have n1 : ∀ u v, 0 ≤ Φ1 u v := fun u v => Finset.sum_nonneg fun i _ => t1 u v i
  have n2 : ∀ u v, 0 ≤ Φ2 u v := fun u v => by simp only [Φ2]; split_ifs <;> norm_num
  have n3 : ∀ u v, 0 ≤ Φ3 u v := fun u v => by
    simp only [Φ3]; split_ifs <;> first | exact ρ0 u v | exact le_rfl
  have n4 : ∀ u v, 0 ≤ Φ4 u v := fun u v => by simp only [Φ4]; split_ifs <;> norm_num
  have nΦ : ∀ u v, 0 ≤ Φ u v := fun u v => by
    simp only [Φ]; linarith [n1 u v, n2 u v, n3 u v, n4 u v]
  -- one-sided charging facts
  have cE : ∀ u v, G.Adj u v → E u → ρ u v ≤ Φ u v := by
    intro u v ha hu
    by_cases hv : v ∈ B
    · have : Φ4 u v = 1 := ite_eq_left ⟨hu, hv⟩
      simp only [Φ]; linarith [n1 u v, n2 u v, n3 u v, ρ1 u v]
    · have : Φ3 u v = ρ u v := by simp only [Φ3]; rw [ite_eq_left hu, ite_eq_left ⟨hv, ha⟩]
      simp only [Φ]; linarith [n1 u v, n2 u v, n4 u v]
  have cg : ∀ u v, G.Adj u v → ¬ E u → ¬ E v → g v = g u + 1 → ρ u v ≤ Φ u v := by
    intro u v ha hu hv hg
    have h1 : ρ u v = r (g u) := by
      simp only [ρ]
      rw [Finset.sum_eq_single (g u)]
      · have : c (g u) u = c (g u) v := by
          simp only [c, hu, hv, ite_false]; rw [hg]; exact (col_consecutive _ _).2 rfl
        rw [ite_eq_left this, mul_one]
      · intro i _ hi
        have : ¬ c i u = c i v := by
          simp only [c, hu, hv, ite_false]; rw [hg]; exact fun h => hi ((col_consecutive _ _).1 h)
        rw [ite_eq_right this, mul_zero]
      · simp
    have h2 : r (g u) ≤ Φ1 u v := by
      refine le_trans (le_of_eq ?_)
        (Finset.single_le_sum (fun i _ => t1 u v i) (mem_univ (g u)))
      rw [ite_eq_left ⟨⟨hu, rfl⟩, hv, hg⟩, ite_eq_right (fun h => h.2.2 ha)]; ring
    simp only [Φ]; linarith [n2 u v, n3 u v, n4 u v]
  have cb : ∀ u v, G.Adj u v → ¬ E u → u ∈ B → v ∉ B → g v ≠ g u + 1 → g u ≠ g v + 1 →
      ρ u v ≤ Φ u v := by
    intro u v ha hu hub hv h1 h2
    have : Φ2 u v = 1 := by
      simp only [Φ2]
      rw [ite_eq_left ⟨hub, hu⟩, ite_eq_left ⟨hv, ha⟩, ite_eq_left]
      rw [hgf v hv] at h1 h2
      exact ⟨h1, fun h => h2 (by omega)⟩
    simp only [Φ]; linarith [n1 u v, n3 u v, n4 u v, ρ1 u v]
  have hpt : ∀ u v, G.Adj u v → ρ u v ≤ Φ u v + Φ v u := by
    intro u v ha
    have k1 := nΦ u v
    have k2 := nΦ v u
    by_cases hu : E u
    · linarith [cE u v ha hu]
    by_cases hv : E v
    · linarith [cE v u ha.symm hv, ρs u v]
    by_cases h1 : g v = g u + 1
    · linarith [cg u v ha hu hv h1]
    by_cases h2 : g u = g v + 1
    · linarith [cg v u ha.symm hv hu h2, ρs u v]
    by_cases hub : u ∈ B <;> by_cases hvb : v ∈ B
    · rcases heavy_consecutive hG (hgh u hub hu) (hgh v hvb hv) ha with h | h
      · exact absurd h h1
      · exact absurd h h2
    · linarith [cb u v ha hu hub hvb h1 h2]
    · linarith [cb v u ha.symm hv hvb hub h2 h1, ρs u v]
    · have := hf u v hub hvb ha
      rw [← hgf u hub, ← hgf v hvb] at this
      exact absurd this (by tauto)
  -- weighted sum of the five cut costs
  have W : ∑ i, r i * mono G (c i) ≤ 2 * ∑ u, ∑ v, Φ u v := by
    have e1 : ∑ i, r i * mono G (c i) = ∑ u, ∑ v, if G.Adj u v then ρ u v else 0 := by
      unfold mono
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases ha : G.Adj u v
      · rw [ite_eq_left ha]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ha, true_and]
      · simp [ha]
    have e2 : ∑ u, ∑ v, (Φ u v + Φ v u) = 2 * ∑ u, ∑ v, Φ u v := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun u v => Φ v u)]; ring
    rw [e1, ← e2]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    by_cases ha : G.Adj u v
    · rw [ite_eq_left ha]; exact hpt u v ha
    · rw [ite_eq_right ha]; exact add_nonneg (nΦ _ _) (nΦ _ _)
  -- Lean4luate the charges
  have S1 : ∑ u, ∑ v, Φ1 u v ≤ (N-e)^2/25 - 3/20*M := by
    have h1 : ∑ u, ∑ v, Φ1 u v = ∑ i, r i * (A i * A (i+1) - miss G B f i) := by
      simp only [Φ1]
      have : ∀ u, ∑ v, ∑ i, r i *
          ((if (¬ E u ∧ g u = i) ∧ (¬ E v ∧ g v = i+1) then (1:ℝ) else 0) -
          (if (u ∉ B ∧ f u = i) ∧ (v ∉ B ∧ f v = i+1) ∧ ¬ G.Adj u v then 1 else 0)) =
          ∑ i, ∑ v, r i *
          ((if (¬ E u ∧ g u = i) ∧ (¬ E v ∧ g v = i+1) then (1:ℝ) else 0) -
          (if (u ∉ B ∧ f u = i) ∧ (v ∉ B ∧ f v = i+1) ∧ ¬ G.Adj u v then 1 else 0)) :=
        fun u => Finset.sum_comm
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [sum_prod_ite (fun u => ¬ E u ∧ g u = i) (fun v => ¬ E v ∧ g v = i+1)]
      unfold miss
      congr!
    have h2 : ∑ i, r i * (A i * A (i+1)) ≤ (N-e)^2/25 := by
      have h3 : ∑ i, r i * (A i * A (i+1)) = N^2 * ∑ i, r i * (A i/N * (A (i+1)/N)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
      have h4 : (∑ i, A i / N)^2/25 = ((N-e)^2/25)/N^2 := by
        rw [← Finset.sum_div, Asum]; field_simp
      rw [h4] at hrA
      rw [h3]
      calc _ ≤ N^2 * (((N-e)^2/25)/N^2) := mul_le_mul_of_nonneg_left hrA (by positivity)
        _ = _ := by field_simp
    have h5 : 3/20*M ≤ ∑ i, r i * miss G B f i := by
      simp only [M, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hr i).1 (miss_nonneg G B f i)
    rw [h1]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; linarith
  have rect : ∀ u, ∑ q, cdeg G B f u q * cdeg G B f u (q+1) ≤ M := missing_rectangles hG
  have q0 : 0 ≤ 15*(M/N) := by positivity
  have S2 : ∑ u, ∑ v, Φ2 u v ≤ (B.card - e) * (15*(M/N)) := by
    have h1 : ∀ u, ∑ v, Φ2 u v ≤ if u ∈ B ∧ ¬ E u then 15*(M/N) else 0 := by
      intro u
      by_cases h : u ∈ B ∧ ¬ E u
      · simp only [Φ2, ite_eq_left h]
        rw [sum_by_part u (fun q => if q ≠ g u + 1 ∧ q ≠ g u + 4 then (1:ℝ) else 0),
          sum_rot (g u)]
        have hh := hgh u h.1 h.2
        have b := absorbed_bad hN (cdeg_nonneg G B f u) (rect u) (g u)
          (by linarith [hh.1, pb1 (g u + 1)]) (by linarith [hh.2, pb1 (g u + 4)])
        have z0 : g u ≠ g u + 1 ∧ g u ≠ g u + 4 := by omega
        have z1 : ¬ (g u + 1 ≠ g u + 1 ∧ g u + 1 ≠ g u + 4) := by omega
        have z2 : g u + 2 ≠ g u + 1 ∧ g u + 2 ≠ g u + 4 := by omega
        have z3 : g u + 3 ≠ g u + 1 ∧ g u + 3 ≠ g u + 4 := by omega
        have z4 : ¬ (g u + 4 ≠ g u + 1 ∧ g u + 4 ≠ g u + 4) := by omega
        rw [ite_eq_left z0, ite_eq_right z1, ite_eq_left z2, ite_eq_left z3, ite_eq_right z4]
        linarith
      · simp [Φ2, ite_eq_right h]
    refine (Finset.sum_le_sum fun u _ => h1 u).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have h2 := Finset.card_filter_add_card_filter_not (s := B) E
    have h3 : B.filter E = univ.filter E := by
      ext v; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨hEB v h, h⟩⟩
    have h4 : B.filter (fun v => ¬ E v) = univ.filter (fun v => v ∈ B ∧ ¬ E v) := by
      ext v; simp
    rw [h3, h4] at h2
    have h5 : e + ((univ.filter (fun v => v ∈ B ∧ ¬ E v)).card : ℝ) = B.card := by
      simp only [e]; exact_mod_cast h2
    linarith
  have S3 : ∑ u, ∑ v, Φ3 u v ≤ e * (143/2500*N + 15*(M/N)) := by
    have h1 : ∀ u, ∑ v, Φ3 u v ≤ if E u then 143/2500*N + 15*(M/N) else 0 := by
      intro u
      by_cases h : E u
      · simp only [Φ3, ite_eq_left h]
        have h2 : ∀ v, v ∉ B → ρ u v ≤ 11/50 * (mult (f v - t u) : ℝ) := by
          intro v hv
          have hvE : ¬ E v := fun x => hv (hEB v x)
          simp only [ρ, c, h, hvE, ite_true, ite_false, hgf v hv]
          rw [← col_multiplicity (t u) (f v), ← Finset.sum_boole, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hr i).2 (by split_ifs <;> norm_num)
        refine (Finset.sum_le_sum (g := fun v => if v ∉ B ∧ G.Adj u v then
          11/50 * (mult (f v - t u) : ℝ) else 0) fun v _ => ?_).trans ?_
        · by_cases hv : v ∉ B ∧ G.Adj u v
          · rw [ite_eq_left hv, ite_eq_left hv]; exact h2 v hv.1
          · rw [ite_eq_right hv, ite_eq_right hv]
        · rw [sum_by_part u (fun q => 11/50 * (mult (q - t u) : ℝ))]
          have a1 := hEh u h (t u + 1)
          have a2 := hEh u h (t u + 4)
          have i1 : t u + 1 + 1 = t u + 2 := by omega
          have i2 : t u + 1 + 4 = t u := by omega
          have i3 : t u + 4 + 1 = t u := by omega
          have i4 : t u + 4 + 4 = t u + 3 := by omega
          simp only [Heavy, i1, i2, i3, i4, not_and_or, not_lt] at a1 a2
          have pt := pb2 (t u)
          refine unabsorbed_cost hN (cdeg_nonneg G B f u) (rect u) (t u) (ht u) ?_ ?_
          · have := pb2 (t u + 2)
            have := ht u (t u + 2)
            rcases a1 with a | a <;> linarith
          · have := pb2 (t u + 3)
            have := ht u (t u + 3)
            rcases a2 with a | a <;> linarith
      · simp [Φ3, ite_eq_right h]
    refine (Finset.sum_le_sum fun u _ => h1 u).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have S4 : ∑ u, ∑ v, Φ4 u v = e * B.card := by
    simp only [Φ4]
    rw [sum_prod_ite E (fun v => v ∈ B)]
    simp [e]
  have St : ∑ u, ∑ v, Φ u v ≤ N^2/25 := by
    have h1 : ∑ u, ∑ v, Φ u v = ∑ u, ∑ v, Φ1 u v + ∑ u, ∑ v, Φ2 u v + ∑ u, ∑ v, Φ3 u v +
        ∑ u, ∑ v, Φ4 u v := by
      simp only [Φ, Finset.sum_add_distrib]
    have fb := final_budget (e := e/N) (b := B.card/N) (M := M/N^2) (by positivity)
      (by gcongr) (by rw [div_le_iff₀ hN]; linarith) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left fb (show 0 ≤ N^2 by positivity)
    have h3 : N^2 * ((1-e/N)^2/25 - 3*(M/N^2)/20 + 15*(B.card/N-e/N)*(M/N^2) +
        e/N*(143/2500 + 15*(M/N^2) + B.card/N)) =
        (N-e)^2/25 - 3/20*M + (B.card - e)*(15*(M/N)) + e*(143/2500*N + 15*(M/N)) +
          e * B.card := by
      field_simp
      ring
    rw [h1]; linarith
  -- pick a cut no worse than the average
  by_contra hcon
  push Not at hcon
  have h1 : ∑ i, r i * (2*(N^2/25)) < ∑ i, r i * mono G (c i) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, mem_univ _⟩ fun i _ =>
      mul_lt_mul_of_pos_left (hcon (c i)) (by linarith [(hr i).1])
  rw [← Finset.sum_mul, hr1] at h1
  linarith

end

open scoped Classical in
/-- **99%-`C₅`-core theorem.** If a triangle-free graph becomes `C₅`-colourable after removing at
most `1%` of its vertices, it can be made bipartite by deleting at most `|V|²/25` edges. -/
theorem core99 {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (B : Finset V) (hB : 100 * B.card ≤ Fintype.card V) (f : V → Fin 5)
    (hf : ∀ u v, u ∉ B → v ∉ B → G.Adj u v → f v = f u + 1 ∨ f u = f v + 1) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ (Fintype.card V)^2 := by
  have hB' : 100 * (B.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hB
  have hc : ∃ c : V → Bool, mono G c ≤ 2 * ((Fintype.card V : ℝ)^2 / 25) := by
    by_cases h : ∃ i, part B f i * part B f (i+1) ≤ 7/200 * (Fintype.card V : ℝ)^2
    · obtain ⟨i, hi⟩ := h
      obtain ⟨c, hc⟩ := cheap_case hf i
      refine ⟨c, ?_⟩
      have := mul_le_mul_of_nonneg_right hB' (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
      nlinarith
    · push Not at h
      rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
      · haveI := Fintype.card_eq_zero_iff.1 h0
        exact ⟨fun _ => true, by simp [mono]⟩
      · exact main_case hG hf (by exact_mod_cast h0) hB' h
  obtain ⟨c, hc⟩ := hc
  obtain ⟨H, h1, h2, h3⟩ := cut_transfer G c
  refine ⟨H, h1, h2, ?_⟩
  have : (25:ℝ) * ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    linarith
  exact_mod_cast this

open scoped Classical in
/-- The conclusion of `Erdos23.erdos_23` verbatim, under the extra `99%`-core hypothesis:
the induced graph off `B` has a homomorphism to `C₅`, with `|B| ≤ |V|/100`. -/
theorem erdos_23_of_core99 :
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        (∃ B : Finset V, 100 * B.card ≤ Fintype.card V ∧
          Nonempty (G.induce {v | v ∉ B} →g SimpleGraph.cycleGraph 5)) →
        ∃ (H : SimpleGraph V),
          H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2 := by
  intro n V _ hV G hG ⟨B, hB, ⟨φ⟩⟩
  have cyc : ∀ a b : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b → b = a + 1 ∨ a = b + 1 := by
    decide
  obtain ⟨H, h1, h2, h3⟩ := core99 G hG B hB
    (fun v => if h : v ∉ B then φ ⟨v, h⟩ else 0) (by
      intro u v hu hv ha
      simp only [hu, hv, not_false_eq_true, dite_eq_left]
      exact cyc _ _ (φ.map_rel (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) ha))
  refine ⟨H, h1, h2, ?_⟩
  rw [hV] at h3
  nlinarith

end P23Core

/-! ## Far-core layer (thread B): consequences for a hypothetical counterexample -/

namespace P23Far
open P23Core

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The conclusion of Erdős 23 in scale-free form. -/
def Good (G : SimpleGraph V) : Prop := by
  classical exact ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ (Fintype.card V)^2

open scoped Classical in
theorem good_of_mono (c : V → Bool) (h : 25 * mono G c ≤ 2 * (Fintype.card V : ℝ)^2) :
    Good G := by
  obtain ⟨H, h1, h2, h3⟩ := cut_transfer G c
  refine ⟨H, h1, h2, ?_⟩
  have : (25:ℝ) * ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    linarith
  exact_mod_cast this

open scoped Classical in
/-- Number of neighbours of `v` on the root pentagon. -/
noncomputable def cnt (G : SimpleGraph V) (p : Fin 5 → V) (v : V) : ℕ :=
  (univ.filter fun i => G.Adj v (p i)).card

theorem fin5_pairs : ∀ i j : Fin 5, i ≠ j → j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 := by decide

theorem fin5_indep : ∀ s : Finset (Fin 5), (∀ i ∈ s, i+1 ∉ s) → s.card ≤ 2 := by decide

theorem cnt_le_two (hG : G.CliqueFree 3) {p : Fin 5 → V} (hp : ∀ i, G.Adj (p i) (p (i+1)))
    (v : V) : cnt G p v ≤ 2 := by
  classical
  unfold cnt
  refine fin5_indep _ fun i hi hj => ?_
  simp only [mem_filter, mem_univ, true_and] at hi hj
  exact no_triangle hG hi hj (hp i)

theorem two_nbrs (hG : G.CliqueFree 3) {p : Fin 5 → V} (hp : ∀ i, G.Adj (p i) (p (i+1)))
    {v : V} (hv : 1 < cnt G p v) : ∃ a, G.Adj v (p (a+1)) ∧ G.Adj v (p (a+4)) := by
  classical
  unfold cnt at hv
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hv
  simp only [mem_filter, mem_univ, true_and] at hi hj
  rcases fin5_pairs i j hij with h | h | h | h
  · subst h; exact (no_triangle hG hi hj (hp i)).elim
  · subst h; exact (no_triangle hG hj hi (hp j)).elim
  · subst h; exact ⟨i+1, by rwa [show i+1+1 = i+2 by omega], by rwa [show i+1+4 = i by omega]⟩
  · subst h; exact ⟨j+1, by rwa [show j+1+1 = j+2 by omega], by rwa [show j+1+4 = j by omega]⟩

open scoped Classical in
/-- Vertices with at most one neighbour on the root pentagon. -/
noncomputable def exc (G : SimpleGraph V) (p : Fin 5 → V) : Finset V :=
  univ.filter fun v => cnt G p v ≤ 1

/-- A pentagon with at most `N/100` exceptional vertices settles the graph. -/
theorem pentagon_root (hG : G.CliqueFree 3) (p : Fin 5 → V) (hp : ∀ i, G.Adj (p i) (p (i+1)))
    (hE : 100 * (exc G p).card ≤ Fintype.card V) : Good G := by
  classical
  have key : ∀ v, ∃ a, v ∉ exc G p → G.Adj v (p (a+1)) ∧ G.Adj v (p (a+4)) := by
    intro v
    by_cases h : v ∈ exc G p
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨a, ha⟩ := two_nbrs hG hp (v := v) (by simpa [exc] using h)
      exact ⟨a, fun _ => ha⟩
  choose f hf using key
  obtain ⟨H, h1, h2, h3⟩ := core99 G hG (exc G p) hE f (by
    intro u v hu hv ha
    obtain ⟨a1, a2⟩ := hf u hu
    obtain ⟨b1, b2⟩ := hf v hv
    rcases fin5_cases (f u) (f v) with h | h | h | h | h
    · rw [h] at b1; exact (no_triangle hG ha a1 b1).elim
    · exact Or.inl h
    · exact Or.inr h
    · rw [h] at b2; exact (no_triangle hG ha a1 b2).elim
    · rw [h] at a2; exact (no_triangle hG ha a2 b1).elim)
  exact ⟨H, h1, h2, by convert h3⟩

open scoped Classical in
/-- Pentagon degree sums: `Σ deg(p_i) + |exc| ≤ 2N`. -/
theorem pentagon_degree (hG : G.CliqueFree 3) (p : Fin 5 → V)
    (hp : ∀ i, G.Adj (p i) (p (i+1))) :
    ∑ i, G.degree (p i) + (exc G p).card ≤ 2 * Fintype.card V := by
  have h1 : ∑ i, G.degree (p i) = ∑ v, cnt G p v := by
    simp_rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      cnt, Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [G.adj_comm]
  rw [h1, exc, Finset.card_filter, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ => by
        have := cnt_le_two hG hp v
        split_ifs <;> omega
    _ = _ := by simp [mul_comm]

open scoped Classical in
/-- In a counterexample every pentagon has degree sum below `1.99 N`. -/
theorem pentagon_degree_root (hG : G.CliqueFree 3) (p : Fin 5 → V)
    (hp : ∀ i, G.Adj (p i) (p (i+1)))
    (hd : 199 * Fintype.card V ≤ 100 * ∑ i, G.degree (p i)) : Good G :=
  pentagon_root hG p hp (by have := pentagon_degree hG p hp; omega)

/-! ### Rational randomised signs -/

open scoped Classical in
/-- Ordered expected monochromatic count of independent signs with means `s`, times two. -/
noncomputable def Q (G : SimpleGraph V) (s : V → ℝ) : ℝ :=
  ∑ u, ∑ v, if G.Adj u v then 1 + s u * s v else 0

open scoped Classical in
theorem Q_update (s : V → ℝ) (w : V) (x : ℝ) :
    Q G (Function.update s w x) = Q G (Function.update s w 0) +
      x * (2 * ∑ v, if G.Adj w v then s v else 0) := by
  have h : ∀ u v, (if G.Adj u v then 1 + Function.update s w x u * Function.update s w x v else 0)
      = (if G.Adj u v then 1 + Function.update s w 0 u * Function.update s w 0 v else 0)
        + ((if u = w then x * (if G.Adj w v then s v else 0) else 0)
        + (if v = w then x * (if G.Adj w u then s u else 0) else 0)) := by
    intro u v
    by_cases ha : G.Adj u v
    · have hne := ha.ne
      by_cases hu : u = w
      · subst hu
        simp [ha, hne.symm]
      · by_cases hv : v = w
        · subst hv
          simp [ha, ha.symm, hu]; ring
        · simp [ha, hu, hv]
    · by_cases hu : u = w
      · subst hu
        by_cases hv : v = u <;> simp [ha, hv]
      · by_cases hv : v = w
        · subst hv
          have ha' : ¬ G.Adj v u := fun h => ha h.symm
          simp [ha, ha', hu]
        · simp [ha, hu, hv]
  unfold Q
  simp_rw [h, Finset.sum_add_distrib]
  congr 1
  have e1 : ∑ u, ∑ v, (if u = w then x * (if G.Adj w v then s v else 0) else 0)
      = x * ∑ v, if G.Adj w v then s v else 0 := by
    rw [Finset.sum_comm]; simp [Finset.mul_sum]
  have e2 : ∑ u, ∑ v, (if v = w then x * (if G.Adj w u then s u else 0) else 0)
      = x * ∑ v, if G.Adj w v then s v else 0 := by
    simp [Finset.mul_sum]
  rw [e1, e2]; ring

/-- One coordinate can be rounded to `±1` without increasing `Q`. -/
theorem round_one (s : V → ℝ) (w : V) (h : |s w| ≤ 1) [DecidableEq V] :
    ∃ x : ℝ, (x = 1 ∨ x = -1) ∧ Q G (Function.update s w x) ≤ Q G s := by
  classical
  set L := 2 * ∑ v, if G.Adj w v then s v else 0 with hL
  have h0 : Q G s = Q G (Function.update s w 0) + s w * L := by
    conv_lhs => rw [← Function.update_eq_self w s]
    convert Q_update (G := G) s w (s w)
  have hx : ∀ x, Q G (Function.update s w x) = Q G (Function.update s w 0) + x * L := by
    intro x; convert Q_update (G := G) s w x
  obtain ⟨a, b⟩ := abs_le.1 h
  rcases le_total 0 L with hl | hl
  · exact ⟨-1, Or.inr rfl, by rw [hx, h0]; nlinarith⟩
  · exact ⟨1, Or.inl rfl, by rw [hx, h0]; nlinarith⟩

/-- **Rounding lemma.** Any sign means `s ∈ [-1,1]^V` are matched by a deterministic cut:
`2·mono(c) ≤ Σ_{ordered adjacent}(1+s_u s_v)`. -/
theorem rounding (s : V → ℝ) (hs : ∀ v, |s v| ≤ 1) :
    ∃ c : V → Bool, 2 * mono G c ≤ Q G s := by
  classical
  have key : ∀ S : Finset V, ∃ s' : V → ℝ, (∀ v ∈ S, s' v = 1 ∨ s' v = -1) ∧
      (∀ v, |s' v| ≤ 1) ∧ Q G s' ≤ Q G s := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨s, by simp, hs, le_rfl⟩
    | insert w S _ ih =>
      obtain ⟨s', h1, h2, h3⟩ := ih
      obtain ⟨x, hx, hq⟩ := round_one (G := G) s' w (h2 w)
      refine ⟨Function.update s' w x, ?_, ?_, hq.trans h3⟩
      · intro v hv
        by_cases hvw : v = w
        · subst hvw; simpa using hx
        · simpa [hvw] using h1 v (Finset.mem_of_mem_insert_of_ne hv hvw)
      · intro v
        by_cases hvw : v = w
        · subst hvw; rcases hx with h | h <;> simp [h]
        · simpa [hvw] using h2 v
  obtain ⟨s', h1, _, h3⟩ := key univ
  refine ⟨fun v => decide (s' v = 1), le_trans (le_of_eq ?_) h3⟩
  unfold mono Q
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases ha : G.Adj u v
  · rcases h1 u (mem_univ _) with h | h <;> rcases h1 v (mem_univ _) with h' | h' <;>
      simp [ha, h, h'] <;> norm_num
  · simp [ha]

/-- In a counterexample every fractional sign vector has `Q > 4N²/25`. -/
theorem good_of_Q (s : V → ℝ) (hs : ∀ v, |s v| ≤ 1)
    (h : 25 * Q G s ≤ 4 * (Fintype.card V : ℝ)^2) : Good G := by
  obtain ⟨c, hc⟩ := rounding (G := G) s hs
  exact good_of_mono c (by linarith)

/-! ### Density window -/

open scoped Classical in
noncomputable def A (G : SimpleGraph V) (u v : V) : ℝ := if G.Adj u v then 1 else 0

theorem A_symm (u v : V) : A G u v = A G v u := by
  unfold A
  by_cases h : G.Adj u v
  · have h' := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj v u := fun x => h x.symm
    simp [h, h']

theorem A_sq (u v : V) : A G u v * A G u v = A G u v := by unfold A; split_ifs <;> norm_num

theorem A_tri (hG : G.CliqueFree 3) (u a b : V) : A G u a * A G u b * A G a b = 0 := by
  unfold A
  by_cases h1 : G.Adj u a <;> by_cases h2 : G.Adj u b <;> by_cases h3 : G.Adj a b <;>
    simp [h1, h2, h3]
  exact no_triangle hG h1 h2 h3

theorem Q_eq (s : V → ℝ) : Q G s = ∑ a, ∑ b, A G a b * (1 + s a * s b) := by
  simp [Q, A]

/-- Ordered edge count `2e`. -/
noncomputable def D (G : SimpleGraph V) : ℝ := ∑ a, ∑ b, A G a b

open scoped Classical in
theorem D_eq : D G = 2 * (G.edgeFinset.card : ℝ) := by
  have h : (∑ u, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← h, D]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp [A]

/-- Degree-square sum, as walks `a - v - b`. -/
noncomputable def P (G : SimpleGraph V) : ℝ := ∑ v, (∑ a, A G v a)^2

theorem D_sq_le : D G ^2 ≤ (Fintype.card V : ℝ) * P G := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => ∑ a, A G v a)
  simpa [D, P] using this

/-- Homomorphisms of `C₄`, as squared codegrees. -/
noncomputable def T (G : SimpleGraph V) : ℝ := ∑ u, ∑ b, (∑ v, A G u v * A G v b)^2

theorem P_eq : P G = ∑ u, ∑ b, ∑ v, A G u v * A G v b := by
  unfold P
  have : ∀ v, (∑ a, A G v a)^2 = ∑ u, ∑ b, A G u v * A G v b := fun v => by
    rw [sq, Finset.sum_mul_sum]; simp_rw [A_symm v]
  simp_rw [this]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

theorem P_sq_le : P G ^2 ≤ (Fintype.card V : ℝ)^2 * T G := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (V × V)))
    (f := fun x => ∑ v, A G x.1 v * A G v x.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  rw [P_eq, T]
  simpa [sq, Fintype.card_prod] using h1

/-- Sum of all single-neighbourhood cuts. -/
theorem nbhd_sum (hG : G.CliqueFree 3) :
    ∑ v, Q G (fun w => 2 * A G v w - 1) = 2 * (Fintype.card V * D G) - 4 * P G := by
  have h : ∀ v a b, A G a b * (1 + (2 * A G v a - 1) * (2 * A G v b - 1)) =
      2 * A G a b - 2 * (A G v a * A G a b) - 2 * (A G v b * A G b a) := fun v a b => by
    rw [A_symm b a]; linear_combination 4 * A_tri hG v a b
  simp_rw [Q_eq, h, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e1 : ∑ v, ∑ a, ∑ b, A G v a * A G a b = P G := by
    rw [P_eq]; exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have e2 : ∑ v, ∑ a, ∑ b, A G v b * A G b a = P G := by rw [P_eq]
  have e3 : ∑ _v : V, ∑ a, ∑ b, A G a b = Fintype.card V * D G := by simp [D]
  simp_rw [← Finset.mul_sum] at e1 e2 ⊢
  rw [e1, e2, e3]; ring

/-- Sum over ordered adjacent pairs `(u,v)` of the cut `N(u) ↦ +, N(v) ↦ -, rest ↦ fair`. -/
theorem edge_sum (hG : G.CliqueFree 3) :
    ∑ u, ∑ v, A G u v * Q G (fun w => A G u w - A G v w) = D G ^2 - 2 * T G := by
  have h : ∀ u v a b, A G u v * (A G a b * (1 + (A G u a - A G v a) * (A G u b - A G v b))) =
      A G u v * A G a b - (A G u v * A G v b) * (A G u a * A G a b)
        - (A G u v * A G v a) * (A G u b * A G b a) := fun u v a b => by
    rw [A_symm b a]
    linear_combination A G u v * A_tri hG u a b + A G u v * A_tri hG v a b
  have h' : ∀ u v, A G u v * Q G (fun w => A G u w - A G v w) =
      ∑ a, ∑ b, A G u v * A G a b - ∑ a, ∑ b, (A G u v * A G v b) * (A G u a * A G a b)
        - ∑ a, ∑ b, (A G u v * A G v a) * (A G u b * A G b a) := fun u v => by
    rw [Q_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => h u v a b
  have e2 : ∑ u, ∑ v, ∑ a, ∑ b, (A G u v * A G v a) * (A G u b * A G b a) = T G := by
    unfold T
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, Finset.sum_mul_sum]
  have e1 : ∑ u, ∑ v, ∑ a, ∑ b, (A G u v * A G v b) * (A G u a * A G a b) = T G := by
    rw [← e2]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
  have e0 : ∑ u, ∑ v, ∑ a, ∑ b, A G u v * A G a b = D G ^2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [sq]; rfl
  simp_rw [h', Finset.sum_sub_distrib]
  rw [e0, e1, e2]; ring

theorem A_nonneg (u v : V) : 0 ≤ A G u v := by unfold A; split_ifs <;> norm_num
theorem A_le (u v : V) : A G u v ≤ 1 := by unfold A; split_ifs <;> norm_num

/-- All single-neighbourhood cuts failing gives `N³/25 < N e - Σ d²`. -/
theorem nbhd_fail (hG : G.CliqueFree 3) (hb : ¬ Good G) (hN : 0 < (Fintype.card V : ℝ)) :
    4 * (Fintype.card V : ℝ)^3 < 25 * (2 * (Fintype.card V * D G) - 4 * P G) := by
  have h : ∀ v, 4 * (Fintype.card V : ℝ)^2 < 25 * Q G (fun w => 2 * A G v w - 1) := fun v => by
    by_contra hc
    exact hb (good_of_Q _ (fun w => abs_le.2 ⟨by linarith [A_nonneg (G := G) v w],
      by linarith [A_le (G := G) v w]⟩) (not_lt.1 hc))
  have hne : (univ : Finset V).Nonempty := Finset.card_pos.1 (by simpa using hN)
  have := Finset.sum_lt_sum_of_nonempty hne fun v _ => h v
  rw [← Finset.mul_sum, ← Finset.mul_sum, nbhd_sum hG, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at this
  calc _ = 4 * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)^2) := by ring
    _ < _ := this

/-- All edge-rooted cuts failing gives `4N²·2e < 25((2e)² - 2 hom(C₄))`, weakly. -/
theorem edge_fail (hG : G.CliqueFree 3) (hb : ¬ Good G) :
    4 * (Fintype.card V : ℝ)^2 * D G ≤ 25 * (D G ^2 - 2 * T G) := by
  rw [← edge_sum hG, D, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have h : 4 * (Fintype.card V : ℝ)^2 ≤ 25 * Q G (fun w => A G u w - A G v w) := by
    by_contra hc
    refine hb (good_of_Q _ (fun w => abs_le.2 ⟨?_, ?_⟩) (not_le.1 hc).le)
    · linarith [A_nonneg (G := G) u w, A_le (G := G) v w]
    · linarith [A_nonneg (G := G) v w, A_le (G := G) u w]
  nlinarith [mul_le_mul_of_nonneg_left h (A_nonneg (G := G) u v)]

theorem D_nonneg : 0 ≤ D G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => A_nonneg _ _

open scoped Classical in
/-- **Profile of a counterexample.** -/
theorem counterexample_profile (hG : G.CliqueFree 3) (hb : ¬ Good G) :
    53 * (Fintype.card V)^2 < 625 * G.edgeFinset.card ∧
    5 * G.edgeFinset.card < (Fintype.card V)^2 ∧
    ∀ p : Fin 5 → V, (∀ i, G.Adj (p i) (p (i+1))) →
      Fintype.card V < 100 * (exc G p).card ∧
      100 * ∑ i, G.degree (p i) < 199 * Fintype.card V := by
  have hN : 0 < (Fintype.card V : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
    · have := Fintype.card_eq_zero_iff.1 h0
      exact absurd (good_of_mono (G := G) (fun _ => true) (by simp [mono])) hb
    · exact_mod_cast h0
  have hD := D_eq (G := G)
  have hD0 := D_nonneg (G := G)
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  refine ⟨?_, ?_, fun p hp => ⟨?_, ?_⟩⟩
  · by_contra hc
    have hc' : 625 * (G.edgeFinset.card : ℝ) ≤ 53 * N^2 := by rw [hNd]; exact_mod_cast not_lt.1 hc
    have hx : 625 * D G ≤ 106 * N^2 := by linarith
    have h0 : 4 * N^2 < 25 * D G := by
      by_contra h
      have hq : Q G (fun _ => 0) = D G := by simp [Q_eq, D]
      exact hb (good_of_Q (fun _ => 0) (by simp) (by rw [hq]; exact not_lt.1 h))
    have h1 := edge_fail hG hb
    have h2 := P_sq_le (G := G)
    have h3 := D_sq_le (G := G)
    have h4 : D G ^4 ≤ N^4 * T G := by
      have a : (D G^2)^2 ≤ (N * P G)^2 := pow_le_pow_left₀ (by positivity) h3 2
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ N^2 by positivity)]
    -- normalise x = D/N²
    have hN2 : 0 < N^2 := by positivity
    obtain ⟨x, hxd⟩ : ∃ x, D G = x * N^2 := ⟨D G / N^2, by field_simp⟩
    rw [hxd] at hx h0 h1 h4
    have x1 : 625 * x ≤ 106 := by nlinarith
    have x0 : 4 < 25 * x := by nlinarith
    have h5 : x^4 * N^4 ≤ T G := by
      refine le_of_mul_le_mul_left (a := N^4) ?_ (by positivity)
      calc _ = (x * N^2)^4 := by ring
        _ ≤ _ := h4
    have h6 : 0 ≤ (25 * (x^2 - 2*x^4) - 4*x) * N^4 := by nlinarith
    have h7 : 0 ≤ 25 * (x^2 - 2*x^4) - 4*x := nonneg_of_mul_nonneg_left h6 (by positivity)
    have h8 : 0 ≤ x * (25*x - 50*x^3 - 4) := by nlinarith
    have h9 : 0 ≤ 25*x - 50*x^3 - 4 := nonneg_of_mul_nonneg_right h8 (by linarith)
    have x2 : x^2 ≤ 1/25 := by nlinarith
    have x3 : 0 ≤ (106/625 - x) * (25 - 50*((106/625)^2 + 106/625*x + x^2)) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  · by_contra hc
    have hc' : N^2 ≤ 5 * (G.edgeFinset.card : ℝ) := by rw [hNd]; exact_mod_cast not_lt.1 hc
    have h1 := nbhd_fail hG hb hN
    have h3 := D_sq_le (G := G)
    obtain ⟨x, hxd⟩ : ∃ x, D G = x * N^2 := ⟨D G / N^2, by field_simp⟩
    have hx : 2 * N^2 ≤ 5 * D G := by linarith
    rw [hxd] at hx h1 h3
    have x1 : 2 ≤ 5 * x := by nlinarith [show 0 < N^2 by positivity]
    have h4 : x^2 * N^3 ≤ P G := by
      refine le_of_mul_le_mul_left (a := N) ?_ hN
      calc _ = (x * N^2)^2 := by ring
        _ ≤ _ := h3
    have h6 : 0 < (25 * (2*x - 4*x^2) - 4) * N^3 := by nlinarith
    have h7 : 0 < 25 * (2*x - 4*x^2) - 4 := pos_of_mul_pos_left h6 (by positivity)
    nlinarith
  · by_contra h; exact hb (pentagon_root hG p hp (not_lt.1 h))
  · by_contra h; exact hb (pentagon_degree_root hG p hp (not_lt.1 h))

end
end P23Far

/-! ## Adaptive-shell layer (iteration 3) -/

namespace P23Shell
open P23Core P23Far

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- `Σ_{ordered adjacent (x,v)} deg x · deg v`, as walks `a - x - v - b`. -/
noncomputable def W3 (G : SimpleGraph V) : ℝ :=
  ∑ x, ∑ v, A G x v * ((∑ a, A G x a) * (∑ b, A G v b))

theorem W3_eq : ∑ x, ∑ y, ∑ a, ∑ b, A G x y * (A G x a * A G a b) = W3 G := by
  unfold W3
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : A G x a * ((∑ a, A G x a) * ∑ b, A G a b)
      = (∑ y, A G x y) * ∑ b, A G x a * A G a b := by rw [← Finset.mul_sum]; ring
  rw [h, Finset.sum_mul_sum]

/-- Sum over ordered edges `xy` of the shell cut `N(x) ∪ N(y)` against the rest. -/
theorem shell_sum (hG : G.CliqueFree 3) :
    ∑ x, ∑ y, A G x y * Q G (fun w => 2 * (A G x w + A G y w) - 1)
      = 2 * D G ^2 + 8 * T G - 8 * W3 G := by
  have h : ∀ x y a b, A G x y *
      (A G a b * (1 + (2 * (A G x a + A G y a) - 1) * (2 * (A G x b + A G y b) - 1))) =
      2 * (A G x y * A G a b)
        + 4 * ((A G x y * A G y b) * (A G x a * A G a b))
        + 4 * ((A G x y * A G y a) * (A G x b * A G b a))
        - 2 * (A G x y * (A G x a * A G a b)) - 2 * (A G x y * (A G x b * A G b a))
        - 2 * (A G y x * (A G y a * A G a b)) - 2 * (A G y x * (A G y b * A G b a)) :=
    fun x y a b => by
      rw [A_symm b a, A_symm y x]
      linear_combination 4 * A G x y * A_tri hG x a b + 4 * A G x y * A_tri hG y a b
  have hT : ∑ x, ∑ y, ∑ a, ∑ b, (A G x y * A G y a) * (A G x b * A G b a) = T G := by
    unfold T
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sq, Finset.sum_mul_sum]
  have hT' : ∑ x, ∑ y, ∑ a, ∑ b, (A G x y * A G y b) * (A G x a * A G a b) = T G := by
    rw [← hT]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
  have hW' : ∑ x, ∑ y, ∑ a, ∑ b, A G x y * (A G x b * A G b a) = W3 G := by
    rw [← W3_eq]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
  have hU : ∑ x, ∑ y, ∑ a, ∑ b, A G y x * (A G y a * A G a b) = W3 G := by
    rw [Finset.sum_comm, ← W3_eq]
  have hU' : ∑ x, ∑ y, ∑ a, ∑ b, A G y x * (A G y b * A G b a) = W3 G := by
    rw [Finset.sum_comm, ← hW']
  have h0 : ∑ x, ∑ y, ∑ a, ∑ b, A G x y * A G a b = D G ^2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [sq]; rfl
  have e : ∀ x y, A G x y * Q G (fun w => 2 * (A G x w + A G y w) - 1) = ∑ a, ∑ b, A G x y *
      (A G a b * (1 + (2 * (A G x a + A G y a) - 1) * (2 * (A G x b + A G y b) - 1))) := by
    intro x y; rw [Q_eq]; simp_rw [Finset.mul_sum]
  simp_rw [e, h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [← Finset.mul_sum] at h0 hT hT' hW' hU hU'
  have hW := W3_eq (G := G)
  simp_rw [← Finset.mul_sum] at hW
  rw [h0, hT, hT', hW, hW', hU, hU']; ring

theorem amgm {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ c) :
    3 * c^2 - c^3 * (x⁻¹ + y⁻¹) ≤ x * y := by
  have hs := Real.sqrt_nonneg (x*y)
  have hq := Real.sq_sqrt (mul_pos hx hy).le
  set s := Real.sqrt (x*y)
  have h1 : 2 * s ≤ x + y := by nlinarith [sq_nonneg (x-y), sq_nonneg (x+y-2*s)]
  have h2 : 0 ≤ s * ((s-c)^2 * (s+2*c)) := by positivity
  have h3 : 3 * c^2 * (x*y) - c^3 * (x+y) ≤ (x*y) * (x*y) := by
    rw [← hq]; nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ c^3 by positivity)]
  have h4 : 0 < x*y := mul_pos hx hy
  have h5 : x⁻¹ + y⁻¹ = (x+y)/(x*y) := by field_simp; ring
  rw [h5]
  refine le_of_mul_le_mul_right ?_ h4
  calc _ = 3 * c^2 * (x*y) - c^3 * (x+y) := by field_simp
    _ ≤ _ := h3

/-- Three-edge walks: `(2e)³ ≤ N² Σ_{adj} deg·deg`. -/
theorem W3_lower (hN : 0 < (Fintype.card V : ℝ)) :
    D G ^3 ≤ (Fintype.card V : ℝ)^2 * W3 G := by
  classical
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  let d : V → ℝ := fun x => ∑ a, A G x a
  have d0 : ∀ x, 0 ≤ d x := fun x => Finset.sum_nonneg fun a _ => A_nonneg _ _
  have dA : ∀ x v, A G x v ≤ d x := fun x v =>
    Finset.single_le_sum (f := fun a => A G x a) (fun a _ => A_nonneg _ _) (mem_univ v)
  set c := D G / N with hc
  have c0 : 0 ≤ c := div_nonneg D_nonneg hN.le
  have pt : ∀ x v, A G x v * (3 * c^2 - c^3 * ((d x)⁻¹ + (d v)⁻¹)) ≤ A G x v * (d x * d v) := by
    intro x v
    by_cases ha : G.Adj x v
    · have a1 : A G x v = 1 := by simp [A, ha]
      have a2 : A G v x = 1 := by rw [A_symm]; exact a1
      have h1 : 0 < d x := by linarith [dA x v]
      have h2 : 0 < d v := by linarith [dA v x]
      rw [a1, one_mul, one_mul]; exact amgm h1 h2 c0
    · have a1 : A G x v = 0 := by simp [A, ha]
      rw [a1]; simp
  have hs : ∑ x, ∑ v, A G x v * (d x)⁻¹ ≤ N := by
    have : ∀ x, ∑ v, A G x v * (d x)⁻¹ ≤ 1 := fun x => by
      rw [← Finset.sum_mul]; exact mul_inv_le_one
    refine (Finset.sum_le_sum fun x _ => this x).trans ?_
    simp [hNd]
  have hs' : ∑ x, ∑ v, A G x v * (d v)⁻¹ ≤ N := by
    rw [Finset.sum_comm]
    simp_rw [A_symm (G := G) _ _] at hs ⊢
    refine le_trans (le_of_eq ?_) hs
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by rw [A_symm]
  have h1 : 3 * c^2 * D G - c^3 * (∑ x, ∑ v, A G x v * (d x)⁻¹ + ∑ x, ∑ v, A G x v * (d v)⁻¹)
      ≤ W3 G := by
    refine le_trans (le_of_eq ?_)
      (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ => pt x v)
    rw [D, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : 3 * c^2 * D G - c^3 * (N + N) ≤ W3 G := by
    have := mul_le_mul_of_nonneg_left (add_le_add hs hs') (show 0 ≤ c^3 by positivity)
    linarith
  have h3 : D G = c * N := by rw [hc]; field_simp
  rw [h3] at h2 ⊢
  calc (c*N)^3 = N^2 * (3 * c^2 * (c*N) - c^3 * (N+N)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

open scoped Classical in
/-- **Universal shell/edge cut bound** (no `C₄` count left):
every triangle-free graph becomes bipartite after deleting at most `(3/5)e - (8/5)e²/N²` edges. -/
theorem shell_edge_bound (hG : G.CliqueFree 3) (hN : 0 < Fintype.card V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      5 * (Fintype.card V : ℝ)^2 * ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤
        3 * (Fintype.card V : ℝ)^2 * (G.edgeFinset.card : ℝ) - 8 * (G.edgeFinset.card : ℝ)^2 := by
  have hN' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hN
  have hD := D_eq (G := G)
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  set m : ℝ := (G.edgeFinset.card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  suffices h : ∃ c : V → Bool, 5 * N^2 * mono G c ≤ 2 * (3 * N^2 * m - 8 * m^2) by
    obtain ⟨c, hc⟩ := h
    obtain ⟨H, h1, h2, h3⟩ := cut_transfer G c
    exact ⟨H, h1, h2, by rw [← h3] at hc; linarith⟩
  obtain ⟨c0, hc0⟩ := Finite.exists_min (fun c : V → Bool => mono G c)
  refine ⟨c0, ?_⟩
  set μ := mono G c0 with hμ
  have hQ : ∀ s : V → ℝ, (∀ v, |s v| ≤ 1) → 2 * μ ≤ Q G s := fun s hs => by
    obtain ⟨c, hc⟩ := rounding (G := G) s hs
    linarith [hc0 c]
  have b1 : ∀ u v w, |A G u w - A G v w| ≤ 1 := fun u v w => abs_le.2
    ⟨by linarith [A_nonneg (G := G) u w, A_le (G := G) v w],
      by linarith [A_nonneg (G := G) v w, A_le (G := G) u w]⟩
  have b2 : ∀ x y w, G.Adj x y → |2 * (A G x w + A G y w) - 1| ≤ 1 := by
    intro x y w ha
    have : A G x w + A G y w ≤ 1 := by
      by_cases h1 : G.Adj x w
      · have h2 : ¬ G.Adj y w := fun h2 => no_triangle hG ha h1 h2
        simp [A, h1, h2]
      · have : A G x w = 0 := by simp [A, h1]
        rw [this]; linarith [A_le (G := G) y w]
    exact abs_le.2 ⟨by linarith [A_nonneg (G := G) x w, A_nonneg (G := G) y w], by linarith⟩
  have key : ∀ x y, A G x y * (10 * μ) ≤
      A G x y * Q G (fun w => 2 * (A G x w + A G y w) - 1) +
        4 * (A G x y * Q G (fun w => A G x w - A G y w)) := by
    intro x y
    by_cases ha : G.Adj x y
    · have a1 : A G x y = 1 := by simp [A, ha]
      rw [a1]
      linarith [hQ _ (fun w => b2 x y w ha), hQ _ (fun w => b1 x y w)]
    · have a1 : A G x y = 0 := by simp [A, ha]
      rw [a1]; simp
  have hs : D G * (10 * μ) ≤ 6 * D G ^2 - 8 * W3 G := by
    have := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset V)) =>
      Finset.sum_le_sum fun y (_ : y ∈ (univ : Finset V)) => key x y
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at this
    rw [shell_sum hG, edge_sum hG] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hW := W3_lower (G := G) hN'
  rw [hD] at hs hW
  rcases hm0.eq_or_lt with h0 | h0
  · have h1 := hQ (fun _ => 0) (by simp)
    have hq : Q G (fun _ => 0) = D G := by simp [Q_eq, D]
    rw [hq, hD, ← h0] at h1
    rw [← h0]
    nlinarith [show 0 ≤ N^2 by positivity]
  · refine le_of_mul_le_mul_left (a := 4 * m) ?_ (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ N^2 by positivity)
    nlinarith

open scoped Classical in
/-- Improved low-density endpoint: `e ≤ 0.0867 N²` settles the graph. -/
theorem good_of_sparse (hG : G.CliqueFree 3)
    (he : 10000 * G.edgeFinset.card ≤ 867 * (Fintype.card V)^2) : Good G := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    exact good_of_mono (G := G) (fun _ => true) (by simp [mono])
  · obtain ⟨H, h1, h2, h3⟩ := shell_edge_bound hG h0
    refine ⟨H, h1, h2, ?_⟩
    have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast h0
    have he' : 10000 * (G.edgeFinset.card : ℝ) ≤ 867 * (Fintype.card V : ℝ)^2 := by exact_mod_cast he
    have hm0 : (0:ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
    set M : ℝ := (Fintype.card V : ℝ)^2 with hM
    set m : ℝ := (G.edgeFinset.card : ℝ)
    have hM0 : 0 < M := by positivity
    have h4 : 0 ≤ (867 * M - 10000 * m) * (3 * M - 8 * m) := mul_nonneg (by linarith) (by linarith)
    have h5 : 25 * ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ M := by
      refine le_of_mul_le_mul_left (a := 5 * M) ?_ (by positivity)
      nlinarith
    have h6 : (25 * (G.edgeFinset \ H.edgeFinset).card : ℕ) ≤ (Fintype.card V)^2 := by
      rw [hM] at h5
      exact_mod_cast h5
    convert h6

/-- `Good` passes to subgraphs. -/
theorem good_mono {G' : SimpleGraph V} (hle : G ≤ G') (h : Good G') : Good G := by
  classical
  obtain ⟨H, h1, h2, h3⟩ := h
  refine ⟨H ⊓ G, inf_le_right, SimpleGraph.Colorable.mono_left inf_le_left h2,
    le_trans (Nat.mul_le_mul_left 25 (Finset.card_le_card ?_)) h3⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.inf_adj] at he ⊢
    exact ⟨hle he.1, fun h => he.2 ⟨h, he.1⟩⟩

/-- It suffices to settle maximal triangle-free graphs. -/
theorem good_of_maximal
    (h : ∀ G' : SimpleGraph V, Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G' → Good G')
    (hG : G.CliqueFree 3) : Good G := by
  classical
  obtain ⟨G', h1, h2⟩ := Finite.exists_le_maximal (p := fun K : SimpleGraph V => K.CliqueFree 3) hG
  exact good_mono h1 (h G' h2)

end
end P23Shell

namespace P23Moment
open P23Core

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

end
end P23Moment


/-! ## Minimum-counterexample layer (iteration 4) -/

namespace P23Critical
open P23Core P23Moment
open scoped Classical

universe u

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Induced subgraph on a predicate. -/
abbrev sub (G : SimpleGraph V) (p : V → Prop) : SimpleGraph {v // p v} := G.comap Subtype.val

/-- Sign of a colour. -/
noncomputable def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]
theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

theorem mono_sg (c : V → Bool) :
    mono G c = ∑ u, ∑ v, A G u v * (1 + sg (c u) * sg (c v)) / 2 := by
  unfold mono
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : G.Adj u v
  · rw [A_pos h]; cases c u <;> cases c v <;> simp [h, sg]
  · rw [A_zero h]; simp [h]

theorem A_sub (p : V → Prop) (a b : {v // p v}) : A (sub G p) a b = A G a.1 b.1 := by
  unfold A; simp

/-- Number of edges between `p` and its complement. -/
noncomputable def cross (G : SimpleGraph V) (p : V → Prop) : ℝ :=
  ∑ a : {v // p v}, ∑ b : {v // ¬ p v}, A G a.1 b.1

/-- Signed cross correlation of two side colourings. -/
noncomputable def corr (G : SimpleGraph V) (p : V → Prop) (c1 : {v // p v} → Bool)
    (c2 : {v // ¬ p v} → Bool) : ℝ :=
  ∑ a : {v // p v}, ∑ b : {v // ¬ p v}, A G a.1 b.1 * (sg (c1 a) * sg (c2 b))

theorem sum_split (p : V → Prop) (f : V → ℝ) :
    ∑ v, f v = ∑ a : {v // p v}, f a.1 + ∑ b : {v // ¬ p v}, f b.1 :=
  (Fintype.sum_subtype_add_sum_subtype p f).symm

theorem cross_card (p : V → Prop) : cross G p =
    ((univ.filter fun q : V × V => G.Adj q.1 q.2 ∧ p q.1 ∧ ¬ p q.2).card : ℝ) := by
  have h : ((univ.filter fun q : V × V => G.Adj q.1 q.2 ∧ p q.1 ∧ ¬ p q.2).card : ℝ) =
      ∑ u, ∑ v, if G.Adj u v ∧ p u ∧ ¬ p v then (1:ℝ) else 0 := by
    rw [← Finset.sum_boole, Fintype.sum_prod_type]
  rw [h, sum_split p]
  have h2 : ∑ b : {v // ¬ p v}, ∑ v, (if G.Adj b.1 v ∧ p b.1 ∧ ¬ p v then (1:ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun v _ => by simp [b.2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_split p]
  have h3 : ∑ b : {v // p v}, (if G.Adj a.1 b.1 ∧ p a.1 ∧ ¬ p b.1 then (1:ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [b.2]
  rw [h3, zero_add]
  exact Finset.sum_congr rfl fun b _ => by simp [A, a.2, b.2]

/-- **Cut gluing** (ordered counts, exact): the better orientation of two side colourings. -/
theorem glue (p : V → Prop) (c1 : {v // p v} → Bool) (c2 : {v // ¬ p v} → Bool) :
    ∃ c : V → Bool, mono G c =
      mono (sub G p) c1 + mono (sub G fun v => ¬ p v) c2 + cross G p - |corr G p c1 c2| := by
  have key : ∀ t : Bool, ∃ c : V → Bool, mono G c =
      mono (sub G p) c1 + mono (sub G fun v => ¬ p v) c2 + cross G p + sg t * corr G p c1 c2 := by
    intro t
    let c : V → Bool := fun v => if h : p v then (if t then c1 ⟨v, h⟩ else !c1 ⟨v, h⟩)
      else c2 ⟨v, h⟩
    have ca : ∀ a : {v // p v}, sg (c a.1) = sg t * sg (c1 a) := by
      intro a; cases t <;> cases h : c1 a <;> simp [c, a.2, sg, h]
    have cb : ∀ b : {v // ¬ p v}, sg (c b.1) = sg (c2 b) := by
      intro b; simp [c, b.2]
    refine ⟨c, ?_⟩
    rw [mono_sg, mono_sg, mono_sg, sum_split p]
    have r : ∀ u, ∑ v, A G u v * (1 + sg (c u) * sg (c v)) / 2 =
        ∑ a : {v // p v}, A G u a.1 * (1 + sg (c u) * sg (c a.1)) / 2 +
        ∑ b : {v // ¬ p v}, A G u b.1 * (1 + sg (c u) * sg (c b.1)) / 2 := fun u => sum_split p _
    rw [Finset.sum_congr rfl fun a _ => r a.1,
      Finset.sum_congr (s₁ := (univ : Finset {v // ¬ p v})) rfl fun b _ => r b.1,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have b1 : ∑ a : {v // p v}, ∑ a' : {v // p v},
        A G a.1 a'.1 * (1 + sg (c a.1) * sg (c a'.1)) / 2 =
        ∑ a, ∑ a', A (sub G p) a a' * (1 + sg (c1 a) * sg (c1 a')) / 2 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [ca, ca, A_sub]
      linear_combination (A G a.1 a'.1 * sg (c1 a) * sg (c1 a') / 2) * sg_sq t
    have b4 : ∑ a : {v // ¬ p v}, ∑ a' : {v // ¬ p v},
        A G a.1 a'.1 * (1 + sg (c a.1) * sg (c a'.1)) / 2 =
        ∑ a, ∑ a', A (sub G fun v => ¬ p v) a a' * (1 + sg (c2 a) * sg (c2 a')) / 2 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
      rw [cb, cb, A_sub]
    have b2 : ∑ a : {v // p v}, ∑ b : {v // ¬ p v},
        A G a.1 b.1 * (1 + sg (c a.1) * sg (c b.1)) / 2 =
        cross G p / 2 + sg t * corr G p c1 c2 / 2 := by
      unfold cross corr
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ca, cb]; ring
    have b3 : ∑ b : {v // ¬ p v}, ∑ a : {v // p v},
        A G b.1 a.1 * (1 + sg (c b.1) * sg (c a.1)) / 2 =
        cross G p / 2 + sg t * corr G p c1 c2 / 2 := by
      rw [← b2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [A_symm b.1 a.1]; ring
    rw [b1, b2, b3, b4]; ring
  rcases le_total 0 (corr G p c1 c2) with h | h
  · obtain ⟨c, hc⟩ := key false
    exact ⟨c, by rw [hc, abs_of_nonneg h]; simp [sg]; ring⟩
  · obtain ⟨c, hc⟩ := key true
    exact ⟨c, by rw [hc, abs_of_nonpos h]; simp [sg]⟩

theorem card_split (p : V → Prop) : (Fintype.card V : ℝ) =
    Fintype.card {v // p v} + Fintype.card {v // ¬ p v} := by
  have := sum_split p fun _ => (1:ℝ)
  simpa using this

/-- Expansion for two good sides. -/
theorem good_of_sides (p : V → Prop) (h1 : Good (sub G p)) (h2 : Good (sub G fun v => ¬ p v))
    (h : 25 * cross G p ≤ 4 * (Fintype.card {v // p v} : ℝ) * Fintype.card {v // ¬ p v}) :
    Good G := by
  obtain ⟨c1, h1⟩ := h1
  obtain ⟨c2, h2⟩ := h2
  obtain ⟨c, hc⟩ := glue (G := G) p c1 c2
  refine ⟨c, ?_⟩
  rw [hc, card_split p]
  have := abs_nonneg (corr G p c1 c2)
  nlinarith

/-- Expansion with a properly coloured side, keeping the orientation correlation. -/
theorem good_of_bipartite_side (p : V → Prop) (c1 : {v // p v} → Bool)
    (h1 : ∀ a b : {v // p v}, G.Adj a.1 b.1 → c1 a ≠ c1 b) (c2 : {v // ¬ p v} → Bool)
    (h2 : mono (sub G fun v => ¬ p v) c2 ≤ 2 * (Fintype.card {v // ¬ p v} : ℝ)^2 / 25)
    (h : 25 * (cross G p - |corr G p c1 c2|) ≤
      4 * (Fintype.card {v // p v} : ℝ) * Fintype.card {v // ¬ p v} +
        2 * (Fintype.card {v // p v} : ℝ)^2) : Good G := by
  obtain ⟨c, hc⟩ := glue (G := G) p c1 c2
  have h0 : mono (sub G p) c1 = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    rw [ite_eq_right]; exact fun h' => h1 a b h'.1 h'.2
  refine ⟨c, ?_⟩
  rw [hc, card_split p, h0]
  nlinarith

theorem sub_free (hG : G.CliqueFree 3) (p : V → Prop) : (sub G p).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  exact no_triangle hG (u := a.1) (a := b.1) (b := c.1) hab hac hbc

/-! ### Bridge between the two forms of the target -/

/-- A bipartite subgraph gives a colouring charging only deleted edges. -/
theorem mono_of_bipartite {H : SimpleGraph V} (hb : H.IsBipartite) :
    ∃ c : V → Bool, mono G c ≤ 2 * ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by
  obtain ⟨C⟩ := hb
  let c : V → Bool := fun v => decide (C v = 0)
  have hc : ∀ u v, H.Adj u v → c u ≠ c v := by
    intro u v h h'
    have h1 : C u ≠ C v := C.valid h
    have h2 : (C u = 0 ↔ C v = 0) := decide_eq_decide.1 h'
    omega
  let F : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ c u = c v
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  refine ⟨c, ?_⟩
  have e1 : mono G c = 2 * (F.edgeFinset.card : ℝ) := by
    have h := F.sum_degrees_eq_twice_card_edges
    have h' : (∑ u, (F.degree u : ℝ)) = 2 * (F.edgeFinset.card : ℝ) := by exact_mod_cast h
    rw [← h', mono]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp [F]
  have e2 : F.edgeFinset ⊆ G.edgeFinset \ H.edgeFinset := by
    intro x hx
    induction x using Sym2.ind with
    | _ u v =>
      simp only [mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx ⊢
      exact ⟨hx.1, fun h => hc u v h hx.2⟩
  have e3 : (F.edgeFinset.card : ℝ) ≤ ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by
    exact_mod_cast Finset.card_le_card e2
  rw [e1]; linarith

theorem good_iff_far : Good G ↔ P23Far.Good G := by
  constructor
  · intro h
    obtain ⟨H, h1, h2, h3⟩ := h.deletion
    exact ⟨H, h1, h2, by convert h3⟩
  · rintro ⟨H, h1, h2, h3⟩
    obtain ⟨c, hc⟩ := mono_of_bipartite (G := G) h2
    refine ⟨c, hc.trans ?_⟩
    have h4 : 25 * ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
      have : 25 * (G.edgeFinset \ H.edgeFinset).card ≤ (Fintype.card V)^2 := by convert h3
      exact_mod_cast this
    linarith

/-! ### Minimum counterexamples -/

/-- A counterexample of least order (over all orders, no divisibility by 5) that is also
edge-maximal among triangle-free graphs on its vertex set. -/
structure MinCE {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop where
  free : G.CliqueFree 3
  bad : ¬ Good G
  small : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
    Fintype.card W < Fintype.card V → H.CliqueFree 3 → Good H
  maxl : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G

theorem exists_minCE_of (h : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W),
    Fintype.card W < Fintype.card V → H.CliqueFree 3 → Good H)
    (hG : G.CliqueFree 3) (hb : ¬ Good G) : ∃ G' : SimpleGraph V, G ≤ G' ∧ MinCE G' := by
  obtain ⟨G', h1, h2⟩ := Finite.exists_le_maximal (p := fun K : SimpleGraph V => K.CliqueFree 3) hG
  exact ⟨G', h1, h2.prop, fun hg => hb (good_iff_far.2 (P23Shell.good_mono h1 (good_iff_far.1 hg))),
    h, h2⟩

end

/-- **Reduction to minimum counterexamples**, for arbitrary finite order. -/
theorem settle (h : ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), ¬ MinCE G) :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → Good G := by
  have key : ∀ n : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Fintype.card V = n →
      G.CliqueFree 3 → Good G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ G hn hG
      by_contra hb
      obtain ⟨G', -, hG'⟩ := exists_minCE_of (G := G)
        (fun W _ H hW hH => ih _ (hn ▸ hW) W H rfl hH) hG hb
      exact h V G' hG'
  exact fun V _ G hG => key _ V G rfl hG

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem MinCE.sub_good (h : MinCE G) (p : V → Prop) [Fintype {v // p v}] {v : V} (hv : ¬ p v) : Good (sub G p) :=
  h.small _ _ (Fintype.card_subtype_lt hv) (sub_free h.free p)

/-- `25 e(A,B) > 4|A||B|` for every nontrivial partition. -/
theorem MinCE.expansion (h : MinCE G) (p : V → Prop) {x y : V} (hx : p x) (hy : ¬ p y) :
    4 * (Fintype.card {v // p v} : ℝ) * Fintype.card {v // ¬ p v} < 25 * cross G p := by
  by_contra hc
  exact h.bad (good_of_sides p (h.sub_good p hy)
    (h.sub_good (fun v => ¬ p v) (v := x) (not_not.2 hx)) (not_lt.1 hc))

/-- `25(e(A,B) - |corr|) > 4|A||B| + 2|A|²`, `A` properly coloured, `B` coloured within bound. -/
theorem MinCE.correlated (h : MinCE G) (p : V → Prop) (c1 : {v // p v} → Bool)
    (h1 : ∀ a b : {v // p v}, G.Adj a.1 b.1 → c1 a ≠ c1 b) (c2 : {v // ¬ p v} → Bool)
    (h2 : mono (sub G fun v => ¬ p v) c2 ≤ 2 * (Fintype.card {v // ¬ p v} : ℝ)^2 / 25) :
    4 * (Fintype.card {v // p v} : ℝ) * Fintype.card {v // ¬ p v} +
      2 * (Fintype.card {v // p v} : ℝ)^2 < 25 * (cross G p - |corr G p c1 c2|) := by
  by_contra hc
  exact h.bad (good_of_bipartite_side p c1 h1 c2 h2 (not_lt.1 hc))

/-- `25 e(A,B) > 4|A||B| + 2|A|²` for nonempty `A` inducing a bipartite graph. -/
theorem MinCE.bipartite_expansion (h : MinCE G) (p : V → Prop) {x : V} (hx : p x)
    (c1 : {v // p v} → Bool) (h1 : ∀ a b : {v // p v}, G.Adj a.1 b.1 → c1 a ≠ c1 b) :
    4 * (Fintype.card {v // p v} : ℝ) * Fintype.card {v // ¬ p v} +
      2 * (Fintype.card {v // p v} : ℝ)^2 < 25 * cross G p := by
  obtain ⟨c2, h2⟩ := h.sub_good (fun v => ¬ p v) (v := x) (not_not.2 hx)
  have := h.correlated p c1 h1 c2 h2
  have := abs_nonneg (corr G p c1 c2)
  linarith

/-- Vertex form with correlation: in every within-bound colouring of `G - v`,
`25(deg v - |signed degree|) > 4N - 2`, i.e. both colours occur often at `v`. -/
theorem MinCE.vertex_correlated (h : MinCE G) (v : V) (c2 : {u // ¬ u = v} → Bool)
    (h2 : mono (sub G fun u => ¬ u = v) c2 ≤ 2 * (Fintype.card {u // ¬ u = v} : ℝ)^2 / 25) :
    4 * (Fintype.card V : ℝ) - 2 <
      25 * (dg G v - |∑ b : {u // ¬ u = v}, A G v b.1 * sg (c2 b)|) := by
  have h3 := h.correlated (fun u => u = v) (fun _ => true)
    (fun a b hab => absurd (a.2.trans b.2.symm ▸ hab) (G.loopless.irrefl _)) c2 h2
  have hc := card_split (V := V) (fun u => u = v)
  have h1 : ∀ i : Fintype {u // u = v}, (@Fintype.card {u // u = v} i : ℝ) = 1 := fun i => by
    have h0 := (Fintype.card_eq_one_iff (α := {u // u = v})).2 ⟨⟨v, rfl⟩, fun a => Subtype.ext a.2⟩
    rw [h0]; exact Nat.cast_one
  have hcr : cross G (fun u => u = v) = dg G v := by
    have e := sum_split (fun u => u = v) (fun w => A G v w)
    unfold cross dg
    rw [e]; simp [A_self]
  have hco : corr G (fun u => u = v) (fun _ => true) c2 =
      ∑ b : {u // ¬ u = v}, A G v b.1 * sg (c2 b) := by
    unfold corr; simp [sg]
  rw [h1] at h3 hc
  rw [hcr, hco] at h3
  linarith

/-- **Minimum degree**: `25 δ > 4N - 2`. -/
theorem MinCE.min_degree (h : MinCE G) (v : V) : 4 * Fintype.card V < 25 * G.degree v + 2 := by
  obtain ⟨c2, h2⟩ := h.sub_good (fun u => ¬ u = v) (v := v) (not_not.2 rfl)
  have h3 := h.vertex_correlated v c2 (by convert h2)
  have h4 := abs_nonneg (∑ b : {u // ¬ u = v}, A G v b.1 * sg (c2 b))
  have h5 : dg G v = (G.degree v : ℝ) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      ← Finset.sum_boole]
    rfl
  rw [h5] at h3
  have : (4 * Fintype.card V : ℝ) < 25 * G.degree v + 2 := by linarith
  exact_mod_cast this

/-- Distinct nonadjacent vertices have a common neighbour. -/
theorem MinCE.common_neighbour (h : MinCE G) {u v : V} (huv : u ≠ v) (ha : ¬ G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj v w := by
  by_contra hc
  push Not at hc
  let K : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      symm := ⟨fun a b h => by rcases h with h | h | h; exacts [Or.inl h.symm, by tauto, by tauto]⟩
      loopless := ⟨fun a h => by
        rcases h with h | h | h
        · exact G.loopless.irrefl a h
        · exact huv (h.1.symm.trans h.2)
        · exact huv (h.2.symm.trans h.1)⟩ }
  have aux : ∀ c, K.Adj u c → K.Adj v c → False := by
    intro c h1 h2
    rcases h1 with h1 | ⟨-, h3⟩ | ⟨h3, -⟩
    · rcases h2 with h2 | ⟨h3, -⟩ | ⟨-, h3⟩
      · exact hc c h1 h2
      · exact huv h3.symm
      · exact G.loopless.irrefl u (by rw [h3] at h1; exact h1)
    · exact K.loopless.irrefl v (by rw [h3] at h2; exact h2)
    · exact huv h3
  have hK : K.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    have kab := hab
    have kac := hac
    have kbc := hbc
    rcases hab with hab' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hac with hac' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hbc with hbc' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact no_triangle h.free hab' hac' hbc'
        · exact aux a (kab.symm) (kac.symm)
        · exact aux a (kac.symm) (kab.symm)
      · exact aux b kab (kbc.symm)
      · exact aux b (kbc.symm) kab
    · exact aux c kac kbc
    · exact aux c kbc kac
  have hle : K ≤ G := h.maxl.2 hK fun a b h => Or.inl h
  exact ha (hle (Or.inr (Or.inl ⟨rfl, rfl⟩)))

end
end P23Critical


/-! ### Closed-form consequences and the link to `Erdos23.erdos_23` -/

namespace P23Critical
open P23Core P23Moment
open scoped Classical

universe u

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Indicator of a predicate. -/
noncomputable def ind (p : V → Prop) (u : V) : ℝ := if p u then 1 else 0

theorem card_ind (p : V → Prop) [Fintype {v // p v}] :
    (Fintype.card {v // p v} : ℝ) = ∑ v, ind p v := by
  unfold ind; rw [Finset.sum_boole, Fintype.card_subtype]

theorem card_compl (p : V → Prop) [Fintype {v // p v}] [Fintype {v // ¬ p v}] :
    (Fintype.card {v // ¬ p v} : ℝ) = Fintype.card V - Fintype.card {v // p v} := by
  rw [card_ind, card_ind, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ)) fun v _ => by by_cases h : p v <;> simp [ind, h]]
  simp

theorem cross_eq_cutv (p : V → Prop) : cross G p = cutv G (ind p) := by
  unfold cutv
  rw [sum_split p]
  have h2 : ∑ b : {v // ¬ p v}, ∑ v, A G b.1 v * (ind p b.1 * (1 - ind p v)) = 0 :=
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun v _ => by simp [ind, b.2]
  rw [h2, add_zero]
  unfold cross
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_split p]
  have h3 : ∑ b : {v // p v}, A G a.1 b.1 * (ind p a.1 * (1 - ind p b.1)) = 0 :=
    Finset.sum_eq_zero fun b _ => by simp [ind, b.2]
  rw [h3, zero_add]
  exact Finset.sum_congr rfl fun b _ => by simp [ind, a.2, b.2]

/-- Every cut of a counterexample is small. -/
theorem cross_lt (hb : ¬ Good G) (p : V → Prop) :
    50 * cross G p < 25 * ∑ u, dg G u - 2 * (Fintype.card V : ℝ)^2 := by
  by_contra hc
  refine hb ⟨fun u => decide (ind p u = 1), ?_⟩
  rw [mono_eq (fun u => by unfold ind; split_ifs <;> simp), ← cross_eq_cutv]
  linarith

/-- A nonempty induced bipartite subgraph on `a` vertices forces `25·2e > 2N² + 8aN - 4a²`. -/
theorem MinCE.bipartite_window (h : MinCE G) (p : V → Prop) {x : V} (hx : p x)
    (c1 : {v // p v} → Bool) (h1 : ∀ a b : {v // p v}, G.Adj a.1 b.1 → c1 a ≠ c1 b) :
    2 * (Fintype.card V : ℝ)^2 + 8 * (Fintype.card {v // p v} : ℝ) * Fintype.card V
      - 4 * (Fintype.card {v // p v} : ℝ)^2 < 25 * ∑ u, dg G u := by
  have h2 := h.bipartite_expansion p hx c1 h1
  have h3 := cross_lt h.bad p
  rw [card_compl p] at h2
  nlinarith

/-- Adjacent-neighbourhood union: exact expansion bound on the edge-shell cut. -/
theorem MinCE.shell_lower (h : MinCE G) {x y : V} (hxy : G.Adj x y) :
    4 * (dg G x + dg G y) * Fintype.card V - 2 * (dg G x + dg G y)^2 <
      25 * cutv G (sh G (fun _ => ∅) x y) := by
  let p : V → Prop := fun u => G.Adj x u ∨ G.Adj y u
  have ip : ind p = sh G (fun _ => ∅) x y := by
    funext u
    by_cases h1 : G.Adj x u <;> by_cases h2 : G.Adj y u
    · exact (no_triangle h.free hxy h1 h2).elim
    all_goals simp [ind, p, sh, pt, A, h1, h2]
  have h2 := h.bipartite_expansion p (x := y) (Or.inl hxy) (fun a => decide (G.Adj x a.1)) (by
    intro a b hab heq
    have h3 : G.Adj x a.1 ↔ G.Adj x b.1 := decide_eq_decide.1 heq
    by_cases h4 : G.Adj x a.1
    · exact no_triangle h.free h4 (h3.1 h4) hab
    · exact no_triangle h.free (a.2.resolve_left h4) (b.2.resolve_left fun h5 => h4 (h3.2 h5)) hab)
  have h5 : ∀ i : Fintype {v // p v}, (@Fintype.card {v // p v} i : ℝ) = dg G x + dg G y := by
    intro i
    rw [card_ind, ip]; simp [sh, pt, Finset.sum_add_distrib, dg]
  have h6 : ∀ i : Fintype {v // ¬ p v}, (@Fintype.card {v // ¬ p v} i : ℝ) =
      Fintype.card V - (dg G x + dg G y) := by
    intro i
    have := @card_compl V _ p (Subtype.fintype p) i
    rwa [h5] at this
  rw [h6, cross_eq_cutv, ip, h5] at h2
  nlinarith

theorem MinCE.card_pos (h : MinCE G) : 0 < Fintype.card V := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · haveI := Fintype.card_eq_zero_iff.1 h0
    exact absurd ⟨fun _ => true, by simp [mono]⟩ h.bad
  · exact h0

theorem MinCE.exists_adj (h : MinCE G) : ∃ x y, G.Adj x y := by
  by_contra hc
  push Not at hc
  exact h.bad ⟨fun _ => true, by
    rw [show mono G (fun _ => true) = 0 from Finset.sum_eq_zero fun x _ =>
      Finset.sum_eq_zero fun y _ => by simp [hc x y]]
    positivity⟩

/-- Weighted strict summation over ordered adjacent pairs. -/
theorem MinCE.sum_adj_lt (h : MinCE G) {F K : V → V → ℝ}
    (hF : ∀ x y, G.Adj x y → F x y < K x y) :
    ∑ x, ∑ y, A G x y * F x y < ∑ x, ∑ y, A G x y * K x y := by
  obtain ⟨x0, y0, h0⟩ := h.exists_adj
  have le : ∀ x y, A G x y * F x y ≤ A G x y * K x y := fun x y => by
    by_cases ha : G.Adj x y
    · rw [A_pos ha]; linarith [hF x y ha]
    · rw [A_zero ha]; simp
  refine Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => le x y)
    ⟨x0, mem_univ _, Finset.sum_lt_sum (fun y _ => le x0 y) ⟨y0, mem_univ _, ?_⟩⟩
  rw [A_pos h0]; linarith [hF x0 y0 h0]

theorem sum_A_left (f : V → ℝ) : ∑ x, ∑ y, A G x y * f x = ∑ x, dg G x * f x :=
  Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]; rfl

theorem sum_A_right (f : V → ℝ) : ∑ x, ∑ y, A G x y * f y = ∑ x, dg G x * f x := by
  rw [Finset.sum_comm, ← sum_A_left]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [A_symm]

theorem shell_sum_empty (hG : G.CliqueFree 3) :
    ∑ x, ∑ y, A G x y * cutv G (sh G (fun _ => ∅) x y) = 2 * T G - 2 * W G := by
  rw [shell_sum hG (S := fun _ => ∅) (fun x v hv => by simp at hv)]
  simp

/-- **Fourth-moment inequality of a minimum counterexample**:
`25 W + 4 N Σd² < 27 T + 2 Σd³`. -/
theorem MinCE.moment (h : MinCE G) :
    25 * W G + 4 * (Fintype.card V : ℝ) * ∑ x, dg G x ^ 2 < 27 * T G + 2 * ∑ x, dg G x ^ 3 := by
  have h1 := h.sum_adj_lt (F := fun x y =>
    4 * (dg G x + dg G y) * Fintype.card V - 2 * (dg G x + dg G y)^2)
    (K := fun x y => 25 * cutv G (sh G (fun _ => ∅) x y)) fun x y hxy => h.shell_lower hxy
  have e1 : ∑ x, ∑ y, A G x y * (25 * cutv G (sh G (fun _ => ∅) x y)) =
      25 * (2 * T G - 2 * W G) := by
    rw [← shell_sum_empty h.free, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have e2 : ∑ x, ∑ y, A G x y * (4 * (dg G x + dg G y) * Fintype.card V
      - 2 * (dg G x + dg G y)^2) =
      8 * (Fintype.card V : ℝ) * ∑ x, dg G x ^ 2 - 4 * ∑ x, dg G x ^ 3 - 4 * T G := by
    have e3 : ∀ x y, A G x y * (4 * (dg G x + dg G y) * Fintype.card V
        - 2 * (dg G x + dg G y)^2) =
        A G x y * (4 * dg G x * Fintype.card V - 2 * dg G x ^ 2) +
        A G x y * (4 * dg G y * Fintype.card V - 2 * dg G y ^ 2) -
        4 * (A G x y * (dg G x * dg G y)) := fun x y => by ring
    simp_rw [e3, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_A_left (fun x => 4 * dg G x * Fintype.card V - 2 * dg G x ^ 2),
      sum_A_right (fun x => 4 * dg G x * Fintype.card V - 2 * dg G x ^ 2)]
    simp_rw [← Finset.mul_sum]
    change _ - 4 * T G = _
    have e4 : ∑ x, dg G x * (4 * dg G x * Fintype.card V - 2 * dg G x ^ 2) =
        4 * (Fintype.card V : ℝ) * ∑ x, dg G x ^ 2 - 2 * ∑ x, dg G x ^ 3 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e4]; ring
  rw [e1, e2] at h1
  linarith

/-- Complementary upper inequality from the failure of all edge-shell cuts. -/
theorem MinCE.moment_upper (h : MinCE G) :
    100 * (T G - W G) < (∑ x, dg G x) * (25 * ∑ x, dg G x - 2 * (Fintype.card V : ℝ)^2) := by
  have h1 := h.sum_adj_lt (F := fun x y => 50 * cutv G (sh G (fun _ => ∅) x y))
    (K := fun _ _ => 25 * ∑ u, dg G u - 2 * (Fintype.card V : ℝ)^2) fun x y hxy => by
      have h2 := cross_lt h.bad (fun u => G.Adj x u ∨ G.Adj y u)
      have ip : ind (fun u => G.Adj x u ∨ G.Adj y u) = sh G (fun _ => ∅) x y := by
        funext u
        by_cases h1 : G.Adj x u <;> by_cases h2 : G.Adj y u
        · exact (no_triangle h.free hxy h1 h2).elim
        all_goals simp [ind, sh, pt, A, h1, h2]
      rwa [cross_eq_cutv, ip] at h2
  have e1 : ∑ x, ∑ y, A G x y * (50 * cutv G (sh G (fun _ => ∅) x y)) =
      50 * (2 * T G - 2 * W G) := by
    rw [← shell_sum_empty h.free, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e1, sum_A_left (fun _ => 25 * ∑ u, dg G u - 2 * (Fintype.card V : ℝ)^2),
    ← Finset.sum_mul] at h1
  linarith

/-- Earlier endpoints, transported: density window. -/
theorem MinCE.density (h : MinCE G) : 867 * (Fintype.card V)^2 < 10000 * G.edgeFinset.card ∧
    5 * G.edgeFinset.card < (Fintype.card V)^2 := by
  have hb : ¬ P23Far.Good G := fun hg => h.bad (good_iff_far.2 hg)
  refine ⟨?_, ?_⟩
  · by_contra hc
    exact hb (P23Shell.good_of_sparse h.free (by convert not_lt.1 hc))
  · convert (P23Far.counterexample_profile h.free hb).2.1

/-- Earlier endpoint, transported: no `C₅`-coloured core on 99% of the vertices. -/
theorem MinCE.no_core99 (h : MinCE G) (B : Finset V) (hB : 100 * B.card ≤ Fintype.card V)
    (f : V → Fin 5) :
    ∃ u v, u ∉ B ∧ v ∉ B ∧ G.Adj u v ∧ f v ≠ f u + 1 ∧ f u ≠ f v + 1 := by
  by_contra hc
  push Not at hc
  refine h.bad (good_iff_far.2 ?_)
  exact core99 G h.free B hB f fun u v hu hv ha => by
    by_cases h1 : f v = f u + 1
    · exact Or.inl h1
    · exact Or.inr (hc u v hu hv ha h1)

/-- Good for the uniform 5-fold blow-up implies good for the graph. -/
theorem good_of_blowup (c : V × Fin 5 → Bool)
    (h : mono (G.comap (Prod.fst : V × Fin 5 → V)) c ≤ 2 * (Fintype.card V : ℝ)^2) : Good G := by
  let S : V → ℝ := fun v => ∑ i, sg (c (v, i))
  have hsg : ∀ b, |sg b| = 1 := fun b => by cases b <;> simp [sg]
  have hS : ∀ v, |S v / 5| ≤ 1 := by
    intro v
    rw [abs_div, abs_of_pos (show (0:ℝ) < 5 by norm_num), div_le_one (by norm_num)]
    calc |S v| ≤ ∑ i : Fin 5, |sg (c (v, i))| := Finset.abs_sum_le_sum_abs _ _
      _ = 5 := by simp [hsg]
  have e : P23Far.Q G (fun v => S v / 5) =
      2 / 25 * mono (G.comap (Prod.fst : V × Fin 5 → V)) c := by
    rw [mono_sg, Fintype.sum_prod_type, Finset.mul_sum]
    unfold P23Far.Q
    refine Finset.sum_congr rfl fun u _ => ?_
    have e1 : ∀ i, ∑ y : V × Fin 5, A (G.comap (Prod.fst : V × Fin 5 → V)) (u, i) y *
        (1 + sg (c (u, i)) * sg (c y)) / 2 =
        ∑ v, ∑ j, A G u v * (1 + sg (c (u, i)) * sg (c (v, j))) / 2 := by
      intro i
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
      congr 2
    simp_rw [e1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e2 : ∑ i, ∑ j, A G u v * (1 + sg (c (u, i)) * sg (c (v, j))) / 2 =
        A G u v * (25 + S u * S v) / 2 := by
      have e3 : S u * S v = ∑ i, ∑ j, sg (c (u, i)) * sg (c (v, j)) := Finset.sum_mul_sum _ _ _ _
      simp_rw [e3, mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      simp; ring_nf; exact Or.inl (by simp [Finset.mul_sum])
    rw [e2]
    by_cases ha : G.Adj u v
    · rw [A_pos ha]; simp [ha]; ring
    · rw [A_zero ha]; simp [ha]
  exact good_iff_far.2 (P23Far.good_of_Q _ hS (by rw [e]; linarith))

end

/-- The statement of `Erdos23.erdos_23` (FormalConjectures), verbatim. -/
def Erdos23 : Prop :=
  ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
      ∃ (H : SimpleGraph V),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2

/-- `erdos_23` is equivalent to the bound `25·deletions ≤ N²` for every finite order. -/
theorem erdos23_iff_all_orders : Erdos23 ↔
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 → Good G := by
  constructor
  · intro h V _ G hG
    have hK : (G.comap (Prod.fst : V × Fin 5 → V)).CliqueFree 3 := by
      intro s hs
      obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
      exact no_triangle hG (u := a.1) (a := b.1) (b := c.1) hab hac hbc
    obtain ⟨H, -, h2, h3⟩ := h (Fintype.card V) (V × Fin 5) (by simp [mul_comm]) _ hK
    obtain ⟨c, hc⟩ := mono_of_bipartite (G := G.comap (Prod.fst : V × Fin 5 → V)) h2
    refine good_of_blowup c (hc.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h5 := (Nat.cast_le (α := ℝ)).2 h3
    rw [Nat.cast_pow] at h5
    convert h5
  · intro h n V _ hV G hG
    obtain ⟨H, h1, h2, h3⟩ := (h V G hG).deletion
    refine ⟨H, h1, h2, ?_⟩
    rw [hV] at h3
    nlinarith

/-- **`erdos_23` holds iff there is no minimum counterexample** (any finite order). -/
theorem erdos23_iff_no_minCE : Erdos23 ↔
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ MinCE G := by
  rw [erdos23_iff_all_orders]
  exact ⟨fun h V _ G hG => hG.bad (h V G hG.free), settle⟩

end P23Critical

/-! ## `P23Side`, `P23Centered` (from `p23_i5_centered_three_roots.lean`) and the bridge -/

namespace P23Side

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


theorem sum_prod_ite {V : Type*} [Fintype V] (P Q : V → Prop) [DecidablePred P]
    [DecidablePred Q] :
    ∑ u, ∑ v, (if P u ∧ Q v then (1:ℝ) else 0)
      = ((univ.filter P).card : ℝ) * ((univ.filter Q).card : ℝ) := by
  rw [← Finset.sum_boole, ← Finset.sum_boole, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : P u <;> by_cases h2 : Q v <;> simp [h1, h2]

theorem no_triangle {V : Type*} {G : SimpleGraph V} (h : G.CliqueFree 3) {u a b : V}
    (h1 : G.Adj u a) (h2 : G.Adj u b) (h3 : G.Adj a b) : False := by
  classical
  exact h {u, a, b} (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The conclusion of Erdős 23 in scale-free form. -/
def Good (G : SimpleGraph V) : Prop := by
  classical exact ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      25 * (G.edgeFinset \ H.edgeFinset).card ≤ (Fintype.card V)^2

open scoped Classical in
theorem good_of_mono (c : V → Bool) (h : 25 * mono G c ≤ 2 * (Fintype.card V : ℝ)^2) :
    Good G := by
  obtain ⟨H, h1, h2, h3⟩ := cut_transfer G c
  refine ⟨H, h1, h2, ?_⟩
  have : (25:ℝ) * ((G.edgeFinset \ H.edgeFinset).card : ℝ) ≤ (Fintype.card V : ℝ)^2 := by
    linarith
  exact_mod_cast this

/-! ### Rational randomised signs -/

open scoped Classical in
/-- Ordered expected monochromatic count of independent signs with means `s`, times two. -/
noncomputable def Q (G : SimpleGraph V) (s : V → ℝ) : ℝ :=
  ∑ u, ∑ v, if G.Adj u v then 1 + s u * s v else 0

open scoped Classical in
theorem Q_update (s : V → ℝ) (w : V) (x : ℝ) :
    Q G (Function.update s w x) = Q G (Function.update s w 0) +
      x * (2 * ∑ v, if G.Adj w v then s v else 0) := by
  have h : ∀ u v, (if G.Adj u v then 1 + Function.update s w x u * Function.update s w x v else 0)
      = (if G.Adj u v then 1 + Function.update s w 0 u * Function.update s w 0 v else 0)
        + ((if u = w then x * (if G.Adj w v then s v else 0) else 0)
        + (if v = w then x * (if G.Adj w u then s u else 0) else 0)) := by
    intro u v
    by_cases ha : G.Adj u v
    · have hne := ha.ne
      by_cases hu : u = w
      · subst hu
        simp [ha, hne.symm]
      · by_cases hv : v = w
        · subst hv
          simp [ha, ha.symm, hu]; ring
        · simp [ha, hu, hv]
    · by_cases hu : u = w
      · subst hu
        by_cases hv : v = u <;> simp [ha, hv]
      · by_cases hv : v = w
        · subst hv
          have ha' : ¬ G.Adj v u := fun h => ha h.symm
          simp [ha, ha', hu]
        · simp [ha, hu, hv]
  unfold Q
  simp_rw [h, Finset.sum_add_distrib]
  congr 1
  have e1 : ∑ u, ∑ v, (if u = w then x * (if G.Adj w v then s v else 0) else 0)
      = x * ∑ v, if G.Adj w v then s v else 0 := by
    rw [Finset.sum_comm]; simp [Finset.mul_sum]
  have e2 : ∑ u, ∑ v, (if v = w then x * (if G.Adj w u then s u else 0) else 0)
      = x * ∑ v, if G.Adj w v then s v else 0 := by
    simp [Finset.mul_sum]
  rw [e1, e2]; ring

/-- One coordinate can be rounded to `±1` without increasing `Q`. -/
theorem round_one (s : V → ℝ) (w : V) (h : |s w| ≤ 1) [DecidableEq V] :
    ∃ x : ℝ, (x = 1 ∨ x = -1) ∧ Q G (Function.update s w x) ≤ Q G s := by
  classical
  set L := 2 * ∑ v, if G.Adj w v then s v else 0 with hL
  have h0 : Q G s = Q G (Function.update s w 0) + s w * L := by
    conv_lhs => rw [← Function.update_eq_self w s]
    convert Q_update (G := G) s w (s w)
  have hx : ∀ x, Q G (Function.update s w x) = Q G (Function.update s w 0) + x * L := by
    intro x; convert Q_update (G := G) s w x
  obtain ⟨a, b⟩ := abs_le.1 h
  rcases le_total 0 L with hl | hl
  · exact ⟨-1, Or.inr rfl, by rw [hx, h0]; nlinarith⟩
  · exact ⟨1, Or.inl rfl, by rw [hx, h0]; nlinarith⟩

/-- **Rounding lemma.** Any sign means `s ∈ [-1,1]^V` are matched by a deterministic cut:
`2·mono(c) ≤ Σ_{ordered adjacent}(1+s_u s_v)`. -/
theorem rounding (s : V → ℝ) (hs : ∀ v, |s v| ≤ 1) :
    ∃ c : V → Bool, 2 * mono G c ≤ Q G s := by
  classical
  have key : ∀ S : Finset V, ∃ s' : V → ℝ, (∀ v ∈ S, s' v = 1 ∨ s' v = -1) ∧
      (∀ v, |s' v| ≤ 1) ∧ Q G s' ≤ Q G s := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨s, by simp, hs, le_rfl⟩
    | insert w S _ ih =>
      obtain ⟨s', h1, h2, h3⟩ := ih
      obtain ⟨x, hx, hq⟩ := round_one (G := G) s' w (h2 w)
      refine ⟨Function.update s' w x, ?_, ?_, hq.trans h3⟩
      · intro v hv
        by_cases hvw : v = w
        · subst hvw; simpa using hx
        · simpa [hvw] using h1 v (Finset.mem_of_mem_insert_of_ne hv hvw)
      · intro v
        by_cases hvw : v = w
        · subst hvw; rcases hx with h | h <;> simp [h]
        · simpa [hvw] using h2 v
  obtain ⟨s', h1, _, h3⟩ := key univ
  refine ⟨fun v => decide (s' v = 1), le_trans (le_of_eq ?_) h3⟩
  unfold mono Q
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases ha : G.Adj u v
  · rcases h1 u (mem_univ _) with h | h <;> rcases h1 v (mem_univ _) with h' | h' <;>
      simp [ha, h, h'] <;> norm_num
  · simp [ha]

/-- In a counterexample every fractional sign vector has `Q > 4N²/25`. -/
theorem good_of_Q (s : V → ℝ) (hs : ∀ v, |s v| ≤ 1)
    (h : 25 * Q G s ≤ 4 * (Fintype.card V : ℝ)^2) : Good G := by
  obtain ⟨c, hc⟩ := rounding (G := G) s hs
  exact good_of_mono c (by linarith)

/-! ### Density window -/

open scoped Classical in
noncomputable def A (G : SimpleGraph V) (u v : V) : ℝ := if G.Adj u v then 1 else 0

theorem A_symm (u v : V) : A G u v = A G v u := by
  unfold A
  by_cases h : G.Adj u v
  · have h' := h.symm
    simp [h, h']
  · have h' : ¬ G.Adj v u := fun x => h x.symm
    simp [h, h']

theorem A_sq (u v : V) : A G u v * A G u v = A G u v := by unfold A; split_ifs <;> norm_num

theorem A_tri (hG : G.CliqueFree 3) (u a b : V) : A G u a * A G u b * A G a b = 0 := by
  unfold A
  by_cases h1 : G.Adj u a <;> by_cases h2 : G.Adj u b <;> by_cases h3 : G.Adj a b <;>
    simp [h1, h2, h3]
  exact no_triangle hG h1 h2 h3

theorem Q_eq (s : V → ℝ) : Q G s = ∑ a, ∑ b, A G a b * (1 + s a * s b) := by
  simp [Q, A]

/-- Ordered edge count `2e`. -/
noncomputable def D (G : SimpleGraph V) : ℝ := ∑ a, ∑ b, A G a b

open scoped Classical in
theorem D_eq : D G = 2 * (G.edgeFinset.card : ℝ) := by
  have h : (∑ u, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← h, D]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp [A]

/-- Degree-square sum, as walks `a - v - b`. -/
noncomputable def P (G : SimpleGraph V) : ℝ := ∑ v, (∑ a, A G v a)^2

theorem D_sq_le : D G ^2 ≤ (Fintype.card V : ℝ) * P G := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => ∑ a, A G v a)
  simpa [D, P] using this

theorem A_nonneg (u v : V) : 0 ≤ A G u v := by unfold A; split_ifs <;> norm_num
theorem A_le (u v : V) : A G u v ≤ 1 := by unfold A; split_ifs <;> norm_num


/-! ### Random unions of `k` neighbourhoods -/

noncomputable def deg (G : SimpleGraph V) (a : V) : ℝ := ∑ u, A G u a

/-- Signs of the cut `N(r 0) ∪ … ∪ N(r (k-1))` against the rest. -/
noncomputable def rs (G : SimpleGraph V) {k : ℕ} (r : Fin k → V) (w : V) : ℝ :=
  1 - 2 * ∏ i, (1 - A G (r i) w)

theorem rs_abs {k : ℕ} (r : Fin k → V) (w : V) : |rs G r w| ≤ 1 := by
  have h0 : 0 ≤ ∏ i, (1 - A G (r i) w) :=
    Finset.prod_nonneg fun i _ => by linarith [A_le (G := G) (r i) w]
  have h1 : ∏ i, (1 - A G (r i) w) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => by linarith [A_le (G := G) (r i) w])
      (fun i _ => by linarith [A_nonneg (G := G) (r i) w])
  unfold rs
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Exact mean of `Q` over all `k`-tuples of roots; only degrees enter. -/
theorem root_sum (hG : G.CliqueFree 3) (k : ℕ) :
    ∑ r : Fin k → V, Q G (rs G r) = ∑ a, ∑ b, A G a b *
      (2 * (Fintype.card V : ℝ)^k - 2 * ((Fintype.card V : ℝ) - deg G a)^k
        - 2 * ((Fintype.card V : ℝ) - deg G b)^k
        + 4 * ((Fintype.card V : ℝ) - deg G a - deg G b)^k) := by
  classical
  have h1 : ∀ a, ∑ u, (1 - A G u a) = (Fintype.card V : ℝ) - deg G a := fun a => by
    simp [Finset.sum_sub_distrib, deg]
  have h2 : ∀ a b, ∑ u, (1 - A G u a - A G u b) = (Fintype.card V : ℝ) - deg G a - deg G b :=
    fun a b => by simp [Finset.sum_sub_distrib, deg]
  simp_rw [Q_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum]
  by_cases hab : G.Adj a b
  swap
  · simp [A, hab]
  congr 1
  have pt : ∀ r : Fin k → V, 1 + rs G r a * rs G r b =
      2 - 2 * ∏ i, (1 - A G (r i) a) - 2 * ∏ i, (1 - A G (r i) b)
        + 4 * ∏ i, (1 - A G (r i) a - A G (r i) b) := by
    intro r
    have : ∏ i, (1 - A G (r i) a - A G (r i) b) =
        (∏ i, (1 - A G (r i) a)) * ∏ i, (1 - A G (r i) b) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h := A_tri hG (r i) a b
      have h' : A G a b = 1 := by simp [A, hab]
      rw [h', mul_one] at h
      linear_combination -h
    rw [this]; unfold rs; ring
  simp_rw [pt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Fintype.sum_pow (fun u => 1 - A G u a), ← Fintype.sum_pow (fun u => 1 - A G u b),
    ← Fintype.sum_pow (fun u => 1 - A G u a - A G u b), h1, h1, h2]
  simp [mul_comm]

/-- Some cut is no worse than the mean over `k` random roots. -/
theorem root_cut (hG : G.CliqueFree 3) (k : ℕ) :
    ∃ c : V → Bool, 2 * (Fintype.card V : ℝ)^k * mono G c ≤ ∑ a, ∑ b, A G a b *
      (2 * (Fintype.card V : ℝ)^k - 2 * ((Fintype.card V : ℝ) - deg G a)^k
        - 2 * ((Fintype.card V : ℝ) - deg G b)^k
        + 4 * ((Fintype.card V : ℝ) - deg G a - deg G b)^k) := by
  classical
  obtain ⟨c, hc⟩ := Finite.exists_min (fun c : V → Bool => mono G c)
  refine ⟨c, ?_⟩
  rw [← root_sum hG k]
  calc _ = ∑ _r : Fin k → V, 2 * mono G c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun r _ => by
      obtain ⟨c', h'⟩ := rounding (G := G) (rs G r) (rs_abs r)
      linarith [hc c']

/-- One-variable core: `s - 3s² + 9s³/2 - 7s⁴/4 ≤ 4/25` for `0 ≤ s ≤ 97/250`. -/
theorem quartic {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 97/250) :
    s * (2 - 4 * (1 - s/2)^3 + 4 * (1 - s)^3) ≤ 8/25 := by
  have hq : 0 ≤ 4/10 - 153/100*s + 314/100*s^2 := by nlinarith [sq_nonneg (s - 1/4)]
  have h2 : s^3 ≤ 97/250 * s^2 := by nlinarith [sq_nonneg s]
  have h3 : 0 ≤ (97/250 - s) * (4/10 - 153/100*s + 314/100*s^2) :=
    mul_nonneg (by linarith) hq
  have hb : 4/10 - 153/100*s + 314/100*s^2 ≤ 1 - 3*(97/250+s) + 9/2*((97/250)^2 + 97/250*s + s^2)
      - 7/4*((97/250)^3 + (97/250)^2*s + 97/250*s^2 + s^3) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 97/250 - s by linarith)
  have h5 : (97/250 - s) * (1 - 3*(97/250+s) + 9/2*((97/250)^2 + 97/250*s + s^2)
      - 7/4*((97/250)^3 + (97/250)^2*s + 97/250*s^2 + s^3)) =
      (97/250 - 3*(97/250)^2 + 9/2*(97/250)^3 - 7/4*(97/250)^4)
        - s * (2 - 4 * (1 - s/2)^3 + 4 * (1 - s)^3) / 2 := by ring
  rw [h5] at h4
  norm_num at h4 h3 ⊢
  linarith

theorem edge_ineq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y ≤ 97/250) :
    2 - 2*(1-x)^3 - 2*(1-y)^3 + 4*(1-x-y)^3 ≤ 2/25 * (x⁻¹ + y⁻¹) := by
  have hs : 0 < x + y := by linarith
  have h1 := quartic hs.le h
  have h2 : 2 * (1 - (x+y)/2)^3 ≤ (1-x)^3 + (1-y)^3 := by
    have : (1-x)^3 + (1-y)^3 - 2 * (1 - (x+y)/2)^3 = 3/4*(x-y)^2*(2 - (x+y)) := by ring
    nlinarith [mul_nonneg (sq_nonneg (x-y)) (show 0 ≤ 2 - (x+y) by linarith)]
  have h3 : 4/(x+y) ≤ x⁻¹ + y⁻¹ := by
    have : x⁻¹ + y⁻¹ - 4/(x+y) = (x-y)^2/(x*y*(x+y)) := by field_simp; ring
    have h' : 0 ≤ (x-y)^2/(x*y*(x+y)) := by positivity
    linarith
  have h4 : 2 - 4 * (1 - (x+y)/2)^3 + 4 * (1 - (x+y))^3 ≤ (8/25)/(x+y) := by
    rw [le_div_iff₀ hs]; linarith
  have h5 : (8/25)/(x+y) = 2/25 * (4/(x+y)) := by ring
  have h6 : (1 - (x+y))^3 = (1-x-y)^3 := by ring
  rw [h6] at h4
  linarith

open scoped Classical in
theorem deg_eq (a : V) : deg G a = G.degree a := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp [deg, A, G.adj_comm a]

open scoped Classical in
/-- **Edge degree-sum theorem.** If `deg x + deg y ≤ 0.388 N` on every edge, the graph is settled. -/
theorem good_of_edge_degree (hG : G.CliqueFree 3)
    (h : ∀ x y, G.Adj x y → 250 * (G.degree x + G.degree y) ≤ 97 * Fintype.card V) : Good G := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    exact good_of_mono (G := G) (fun _ => true) (by simp [mono])
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast h0
  obtain ⟨c, hc⟩ := root_cut hG 3
  refine good_of_mono c ?_
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  have d0 : ∀ x, 0 ≤ deg G x := fun x => Finset.sum_nonneg fun a _ => A_nonneg _ _
  have pt : ∀ a b, A G a b * (2 * N^3 - 2 * (N - deg G a)^3 - 2 * (N - deg G b)^3
      + 4 * (N - deg G a - deg G b)^3) ≤
      2/25 * N^4 * (A G a b * (deg G a)⁻¹ + A G a b * (deg G b)⁻¹) := by
    intro a b
    by_cases hab : G.Adj a b
    · have a1 : A G a b = 1 := by simp [A, hab]
      have ha : 0 < deg G a := by
        rw [deg_eq]; exact_mod_cast (G.degree_pos_iff_exists_adj a).2 ⟨b, hab⟩
      have hb : 0 < deg G b := by
        rw [deg_eq]; exact_mod_cast (G.degree_pos_iff_exists_adj b).2 ⟨a, hab.symm⟩
      have hs : 250 * (deg G a + deg G b) ≤ 97 * N := by
        rw [deg_eq, deg_eq, hNd]; exact_mod_cast h a b hab
      have key := edge_ineq (x := deg G a / N) (y := deg G b / N) (by positivity) (by positivity)
        (by rw [← add_div, div_le_iff₀ hN]; linarith)
      have := mul_le_mul_of_nonneg_left key (show 0 ≤ N^3 by positivity)
      rw [a1]
      calc _ = N^3 * (2 - 2*(1-deg G a / N)^3 - 2*(1-deg G b / N)^3
            + 4*(1-deg G a / N-deg G b / N)^3) := by field_simp
        _ ≤ _ := this
        _ = _ := by field_simp
    · have a1 : A G a b = 0 := by simp [A, hab]
      rw [a1]; simp
  have hs : ∑ a, ∑ b, A G a b * (deg G a)⁻¹ ≤ N := by
    have : ∀ a, ∑ b, A G a b * (deg G a)⁻¹ ≤ 1 := fun a => by
      rw [← Finset.sum_mul]
      have : ∑ b, A G a b = deg G a := Finset.sum_congr rfl fun b _ => A_symm _ _
      rw [this]; exact mul_inv_le_one
    refine (Finset.sum_le_sum fun a _ => this a).trans ?_
    simp [hNd]
  have hs' : ∑ a, ∑ b, A G a b * (deg G b)⁻¹ ≤ N := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hs
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [A_symm]
  have total : 2 * N^3 * mono G c ≤ 2/25 * N^4 * (N + N) := by
    refine hc.trans ((Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => pt a b).trans ?_)
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add hs hs') (by positivity)
  refine le_of_mul_le_mul_left (a := 2 * N^3) ?_ (by positivity)
  nlinarith

end
end P23Side


/-! ## Centered three-root certificate (iteration 5) -/

namespace P23Centered
open P23Side

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem A_pos {u v : V} (h : G.Adj u v) : A G u v = 1 := by simp [A, h]
theorem A_zero {u v : V} (h : ¬ G.Adj u v) : A G u v = 0 := by simp [A, h]

theorem deg_row (a : V) : ∑ b, A G a b = deg G a := Finset.sum_congr rfl fun _ _ => A_symm _ _

theorem D_deg : D G = ∑ a, deg G a := Finset.sum_congr rfl fun a _ => deg_row a

/-- **Weighted Mantel inequality**: for nonnegative weights on a triangle-free graph,
`Σ_{ordered adjacent} x_u x_v ≤ (Σ x)²/2`. -/
theorem weighted_mantel (hG : G.CliqueFree 3) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) :
    2 * ∑ u, ∑ v, A G u v * (x u * x v) ≤ (∑ v, x v)^2 := by
  set W := ∑ v, x v with hW
  let t : V → ℝ := fun v => ∑ u, A G v u * x u
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun v _ => hx v
  have edge : ∀ u v, G.Adj u v → t u + t v ≤ W := by
    intro u v h
    simp only [t, hW]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have := hx w
    by_cases h1 : G.Adj u w
    · rw [A_pos h1, A_zero fun h2 => no_triangle hG h h1 h2]; linarith
    · rw [A_zero h1]
      nlinarith [A_le (G := G) v w]
  have hS : ∑ u, ∑ v, A G u v * (x u * x v) = ∑ u, x u * t u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  have hR : ∑ u, ∑ v, A G u v * (x u * x v) * t u = ∑ u, x u * t u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, sq, ← mul_assoc]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  have hR' : ∑ u, ∑ v, A G u v * (x u * x v) * t v = ∑ u, x u * t u ^ 2 := by
    rw [← hR, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [A_symm v u]; ring
  have h1 : 2 * ∑ u, x u * t u ^ 2 ≤ W * ∑ u, x u * t u := by
    calc 2 * ∑ u, x u * t u ^ 2
        = ∑ u, ∑ v, A G u v * (x u * x v) * (t u + t v) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; rw [hR, hR']; ring
      _ ≤ ∑ u, ∑ v, A G u v * (x u * x v) * W := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          by_cases h : G.Adj u v
          · exact mul_le_mul_of_nonneg_left (edge u v h)
              (mul_nonneg (A_nonneg _ _) (mul_nonneg (hx u) (hx v)))
          · rw [A_zero h]; simp
      _ = _ := by simp_rw [← Finset.sum_mul]; rw [hS]; ring
  have h2 : 0 ≤ ∑ u, x u * (t u - W/2)^2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hx u) (sq_nonneg _)
  have h3 : ∑ u, x u * (t u - W/2)^2 =
      ∑ u, x u * t u ^ 2 - W * ∑ u, x u * t u + W^2/4 * W := by
    conv_rhs => rw [hW]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by rw [← hW]; ring
  rw [hS]
  rcases hW0.eq_or_lt with h0 | h0
  · have hz : ∀ v, x v = 0 := fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hx v).1 h0.symm v (mem_univ v)
    simp [hz, ← h0]
  · refine le_of_mul_le_mul_left (a := W) ?_ h0
    nlinarith

/-- Exact centered expansion of the three-root edge weight. -/
theorem expand (x y : ℝ) :
    1 - (1-(4/25+x))^3 - (1-(4/25+y))^3 + 2*(1-(4/25+x)-(4/25+y))^3 =
      443456/1000000 - 6576/10000*(x+y) + 156/100*(x^2+y^2) - x^3 - y^3 + 816/100*(x*y)
        - 6*(x*y)*(x+y) := by ring

/-- Tangent certificate for the unmixed terms, valid on `[0, 6/25]`. -/
theorem tangent {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 6/25) :
    (4/25+x) * (221728/1000000 - 6576/10000*x + 156/100*x^2 - x^3) ≤
      221728/1000000 * (4/25+x) - 122991/1000000*x + 21125/100000000 := by
  have h2 : 0 ≤ (338/1000 - 14/10*x) * (x-25/1000)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ x^4 := by positivity
  nlinarith

/-- The certificate polynomial in `δ = 2e/N²`. -/
noncomputable def F (δ : ℝ) : ℝ := 443456/1000000*δ - 245982/1000000*(δ-4/25) + 4225/10000000
  + 408/100*(δ-4/25)^2

/-- **Three-root cut bound** for triangle-free graphs with all degrees in `[4N/25, 2N/5]`. -/
theorem three_root_bound (hG : G.CliqueFree 3) (hN : 0 < (Fintype.card V : ℝ))
    (h1 : ∀ v, 4 * (Fintype.card V : ℝ) ≤ 25 * deg G v)
    (h2 : ∀ v, 5 * deg G v ≤ 2 * (Fintype.card V : ℝ)) :
    ∃ c : V → Bool, mono G c ≤ (Fintype.card V : ℝ)^2 * F (D G / (Fintype.card V : ℝ)^2) := by
  obtain ⟨c, hc⟩ := root_cut hG 3
  refine ⟨c, ?_⟩
  set N : ℝ := (Fintype.card V : ℝ) with hNd
  let x : V → ℝ := fun v => deg G v / N - 4/25
  have hx : ∀ v, deg G v = N * (4/25 + x v) := fun v => by simp only [x]; field_simp; ring
  have x0 : ∀ v, 0 ≤ x v := fun v => by
    have := h1 v; rw [hx v] at this
    by_contra h; push Not at h; nlinarith
  have x1 : ∀ v, x v ≤ 6/25 := fun v => by
    have := h2 v; rw [hx v] at this
    by_contra h; push Not at h; nlinarith
  let p : ℝ → ℝ := fun z => 221728/1000000 - 6576/10000*z + 156/100*z^2 - z^3
  have pt : ∀ a b, A G a b * (2 * N^3 - 2 * (N - deg G a)^3 - 2 * (N - deg G b)^3
      + 4 * (N - deg G a - deg G b)^3) ≤
      2 * N^3 * (A G a b * p (x a) + A G a b * p (x b) + 816/100 * (A G a b * (x a * x b))) := by
    intro a b
    have e := expand (x a) (x b)
    have e2 : 2 * N^3 - 2 * (N - deg G a)^3 - 2 * (N - deg G b)^3
        + 4 * (N - deg G a - deg G b)^3 = 2 * N^3 * (1 - (1-(4/25+x a))^3 - (1-(4/25+x b))^3
          + 2*(1-(4/25+x a)-(4/25+x b))^3) := by rw [hx a, hx b]; ring
    rw [e2, e]
    have e3 : 0 ≤ 6*(x a*x b)*(x a+x b) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (x0 a) (x0 b))) (add_nonneg (x0 a) (x0 b))
    have e4 : 0 ≤ A G a b * (2 * N^3) := mul_nonneg (A_nonneg _ _) (by positivity)
    have := mul_nonneg e4 e3
    simp only [p]
    linarith
  have s1 : ∑ a, ∑ b, A G a b * p (x a) = ∑ a, deg G a * p (x a) :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, deg_row]
  have s2 : ∑ a, ∑ b, A G a b * p (x b) = ∑ a, deg G a * p (x a) := by
    rw [Finset.sum_comm, ← s1]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [A_symm]
  have h3 : 2 * N^3 * mono G c ≤ 2 * N^3 * (2 * ∑ a, deg G a * p (x a) +
      816/100 * ∑ a, ∑ b, A G a b * (x a * x b)) := by
    refine hc.trans ((Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => pt a b).trans ?_)
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [s1, s2]
    simp_rw [← Finset.mul_sum]
    exact le_of_eq (by ring)
  have h4 := le_of_mul_le_mul_left h3 (by positivity)
  have h5 := weighted_mantel hG x x0
  have h6 : ∑ a, deg G a * p (x a) ≤
      ∑ a, (221728/1000000 * deg G a - 122991/1000000 * N * x a + 21125/100000000 * N) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have := mul_le_mul_of_nonneg_left (tangent (x0 a) (x1 a)) hN.le
    rw [hx a]; simp only [p]; linarith
  have hX : N * ∑ a, x a = D G - 4/25 * N^2 := by
    rw [D_deg, Finset.mul_sum]
    have : ∀ a, N * x a = deg G a - 4/25 * N := fun a => by rw [hx a]; ring
    simp_rw [this, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hNd]; ring
  have h7 : ∑ a, (221728/1000000 * deg G a - 122991/1000000 * N * x a + 21125/100000000 * N) =
      221728/1000000 * D G - 122991/1000000 * (D G - 4/25 * N^2) + 21125/100000000 * N^2 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← D_deg, mul_assoc, hX]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hNd]; ring
  have h8 : ∑ a, x a = N * (D G / N^2 - 4/25) := by
    have : N * ∑ a, x a = N * (N * (D G / N^2 - 4/25)) := by rw [hX]; field_simp
    exact mul_left_cancel₀ hN.ne' this
  rw [h7] at h6
  rw [h8] at h5
  have h9 : D G = N^2 * (D G / N^2) := by field_simp
  set δ := D G / N^2
  rw [h9] at h6
  unfold F
  nlinarith

/-- Failure of all neighbourhood cuts bounds each degree by the density. -/
theorem nbhd_degree (hG : G.CliqueFree 3) (hb : ¬ Good G)
    (h1 : ∀ v, 4 * (Fintype.card V : ℝ) ≤ 25 * deg G v) (v : V) :
    16 * (Fintype.card V : ℝ) * deg G v < 50 * D G - 4 * (Fintype.card V : ℝ)^2 := by
  by_contra hc
  push Not at hc
  refine hb (good_of_Q (fun w => 1 - 2 * A G v w) (fun w => ?_) ?_)
  · exact abs_le.2 ⟨by linarith [A_le (G := G) v w], by linarith [A_nonneg (G := G) v w]⟩
  · have e : Q G (fun w => 1 - 2 * A G v w) = 2 * D G - 4 * ∑ a, A G v a * deg G a := by
      rw [Q_eq]
      have pt : ∀ a b, A G a b * (1 + (1 - 2 * A G v a) * (1 - 2 * A G v b)) =
          2 * A G a b - 2 * (A G v a * A G a b) - 2 * (A G v b * A G a b) := fun a b => by
        linear_combination 4 * A_tri hG v a b
      simp_rw [pt, Finset.sum_sub_distrib]
      have q1 : ∑ a, ∑ b, 2 * (A G v a * A G a b) = 2 * ∑ a, A G v a * deg G a := by
        simp_rw [← Finset.mul_sum, deg_row]
      have q2 : ∑ a, ∑ b, 2 * (A G v b * A G a b) = 2 * ∑ a, A G v a * deg G a := by
        rw [Finset.sum_comm, ← q1]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [A_symm b a]
      rw [q1, q2]
      simp_rw [← Finset.mul_sum]
      unfold D; ring
    have l : 4/25 * (Fintype.card V : ℝ) * deg G v ≤ ∑ a, A G v a * deg G a := by
      rw [← deg_row v, Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => by nlinarith [A_nonneg (G := G) v a, h1 a]
    rw [e]; linarith

theorem good_of_empty (h0 : Fintype.card V = 0) : Good G := by
  have := Fintype.card_eq_zero_iff.1 h0
  exact good_of_mono (G := G) (fun _ => true) (by simp [mono])

/-- Real form of the main theorem, threshold `D ≤ 0.1877 N²`. -/
theorem good_of_density (hG : G.CliqueFree 3)
    (h1 : ∀ v, 4 * (Fintype.card V : ℝ) ≤ 25 * deg G v)
    (h2 : 10000 * D G ≤ 1877 * (Fintype.card V : ℝ)^2) : Good G := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · exact good_of_empty h0
  by_contra hb
  have hN : 0 < (Fintype.card V : ℝ) := by exact_mod_cast h0
  have h3 : ∀ v, 5 * deg G v ≤ 2 * (Fintype.card V : ℝ) := by
    intro v
    have := nbhd_degree hG hb h1 v
    by_contra hc; push Not at hc
    nlinarith
  obtain ⟨c, hc⟩ := three_root_bound hG hN h1 h3
  refine hb (good_of_mono c ?_)
  have hD : 4 * (Fintype.card V : ℝ)^2 ≤ 25 * D G := by
    rw [D_deg, Finset.mul_sum]
    calc _ = ∑ _v : V, 4 * (Fintype.card V : ℝ) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => h1 v
  have hN2 : 0 < (Fintype.card V : ℝ)^2 := by positivity
  have d1 : 4/25 ≤ D G / (Fintype.card V : ℝ)^2 := by rw [le_div_iff₀ hN2]; linarith
  have d2 : D G / (Fintype.card V : ℝ)^2 ≤ 1877/10000 := by rw [div_le_iff₀ hN2]; linarith
  have f : F (D G / (Fintype.card V : ℝ)^2) ≤ 2/25 := by
    unfold F; nlinarith [mul_nonneg (sub_nonneg.2 d1) (sub_nonneg.2 d2)]
  nlinarith [mul_le_mul_of_nonneg_left f hN2.le]

open scoped Classical in
/-- **Centered three-root theorem.** Triangle-free, `δ(G) ≥ 4N/25`, `Σ deg ≤ 0.1877 N²` ⇒ settled. -/
theorem good_of_degree_density (hG : G.CliqueFree 3)
    (h1 : ∀ v, 4 * Fintype.card V ≤ 25 * G.degree v)
    (h2 : 10000 * ∑ v, G.degree v ≤ 1877 * (Fintype.card V)^2) : Good G := by
  refine good_of_density hG (fun v => ?_) ?_
  · rw [deg_eq]; exact_mod_cast h1 v
  · rw [D_deg]; simp_rw [deg_eq]; exact_mod_cast h2

open scoped Classical in
/-- The `3/16` form. -/
theorem good_of_degree_density_three_sixteenths (hG : G.CliqueFree 3)
    (h1 : ∀ v, 4 * Fintype.card V ≤ 25 * G.degree v)
    (h2 : 16 * ∑ v, G.degree v ≤ 3 * (Fintype.card V)^2) : Good G :=
  good_of_degree_density hG h1 (by omega)

/-! ### Vertex-critical graphs -/

open scoped Classical in
theorem mono_of_bipartite {H : SimpleGraph V} (hb : H.IsBipartite) :
    ∃ c : V → Bool, mono G c ≤ 2 * ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by
  obtain ⟨C⟩ := hb
  let c : V → Bool := fun v => decide (C v = 0)
  have hc : ∀ u v, H.Adj u v → c u ≠ c v := by
    intro u v h h'
    have h1 : C u ≠ C v := C.valid h
    have h2 : (C u = 0 ↔ C v = 0) := decide_eq_decide.1 h'
    omega
  let F : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ c u = c v
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  refine ⟨c, ?_⟩
  have e1 : mono G c = 2 * (F.edgeFinset.card : ℝ) := by
    have h := F.sum_degrees_eq_twice_card_edges
    have h' : (∑ u, (F.degree u : ℝ)) = 2 * (F.edgeFinset.card : ℝ) := by exact_mod_cast h
    rw [← h', mono]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp [F]
  have e2 : F.edgeFinset ⊆ G.edgeFinset \ H.edgeFinset := by
    intro x hx
    induction x using Sym2.ind with
    | _ u v =>
      simp only [mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hx ⊢
      exact ⟨hx.1, fun h => hc u v h hx.2⟩
  have e3 : (F.edgeFinset.card : ℝ) ≤ ((G.edgeFinset \ H.edgeFinset).card : ℝ) := by
    exact_mod_cast Finset.card_le_card e2
  rw [e1]; linarith

/-- `G - v`. -/
abbrev del (G : SimpleGraph V) (v : V) : SimpleGraph {u // u ≠ v} := G.comap Subtype.val

open scoped Classical in
/-- **One-vertex extension with rounding.** If `G - v` is good and `G` is not, then `25 deg v ≥ 4N`
(each colour occurs at least `2N/25` times among the neighbours of `v`). -/
theorem critical_degree (hb : ¬ Good G) (v : V) (hv : Good (del G v)) :
    4 * Fintype.card V ≤ 25 * G.degree v := by
  obtain ⟨H, -, h2, h3⟩ := hv
  obtain ⟨c', hc'⟩ := mono_of_bipartite (G := del G v) h2
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ((del G v).edgeFinset \ H.edgeFinset).card := ⟨_, rfl⟩
  have h3' : 25 * m ≤ (Fintype.card {u // u ≠ v})^2 := by rw [hm]; convert h3
  replace hc' : mono (del G v) c' ≤ 2 * (m : ℝ) := by rw [hm]; convert hc'
  have hcard : Fintype.card V = Fintype.card {u // u ≠ v} + 1 := by
    have := Fintype.card_pos_iff.2 ⟨v⟩
    have h := Fintype.card_subtype_compl (fun u => u = v)
    simp only [Fintype.card_subtype_eq] at h
    have h' : Fintype.card {u // u ≠ v} = Fintype.card V - 1 := by convert h
    omega
  let n : Bool → ℕ := fun b => (univ.filter fun w : {u // u ≠ v} => G.Adj v w.1 ∧ c' w = b).card
  have key : ∀ b, 2 * Fintype.card V ≤ 25 * n b := by
    intro b
    let c : V → Bool := fun u => if h : u ≠ v then c' ⟨u, h⟩ else b
    have cv : c v = b := by simp [c]
    have cw : ∀ w : {u // u ≠ v}, c w.1 = c' w := fun w => by simp [c, w.2]
    have hn : (n b : ℝ) = ∑ w : {u // u ≠ v}, if G.Adj v w.1 ∧ c v = c w.1 then (1:ℝ) else 0 := by
      simp only [n]
      rw [← Finset.sum_boole]
      exact Finset.sum_congr rfl fun w _ => by rw [cv, cw]; simp only [eq_comm]
    have hn' : (n b : ℝ) = ∑ w : {u // u ≠ v}, if G.Adj w.1 v ∧ c w.1 = c v then (1:ℝ) else 0 := by
      rw [hn]; exact Finset.sum_congr rfl fun w _ => by rw [G.adj_comm]; simp only [eq_comm]
    have hmono : mono G c = mono (del G v) c' + 2 * n b := by
      unfold mono
      rw [Fintype.sum_eq_add_sum_subtype_ne _ v, Fintype.sum_eq_add_sum_subtype_ne _ v, ← hn]
      have : ∀ w : {u // u ≠ v}, ∑ y, (if G.Adj w.1 y ∧ c w.1 = c y then (1:ℝ) else 0) =
          (if G.Adj w.1 v ∧ c w.1 = c v then (1:ℝ) else 0) +
          ∑ y : {u // u ≠ v}, (if G.Adj w.1 y.1 ∧ c w.1 = c y.1 then (1:ℝ) else 0) :=
        fun w => Fintype.sum_eq_add_sum_subtype_ne _ v
      simp_rw [this, Finset.sum_add_distrib]
      rw [← hn']
      simp only [cw, SimpleGraph.irrefl, false_and, if_false, SimpleGraph.comap_adj]
      ring
    by_contra hlt
    push Not at hlt
    refine hb (good_of_mono c ?_)
    have h5 : 25 * (m + n b) ≤ (Fintype.card V)^2 := by
      rw [hcard] at hlt ⊢; nlinarith
    have h6 : (25:ℝ) * (m + n b) ≤ (Fintype.card V : ℝ)^2 := by exact_mod_cast h5
    rw [hmono]; linarith
  have hsum : n true + n false = G.degree v := by
    have e : (G.degree v : ℝ) = ∑ w : {u // u ≠ v}, if G.Adj v w.1 then (1:ℝ) else 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
        ← Finset.sum_boole, Fintype.sum_eq_add_sum_subtype_ne _ v]
      simp
    have e' : ((n true + n false : ℕ) : ℝ) = G.degree v := by
      rw [e, Nat.cast_add]
      simp only [n]
      rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : G.Adj v w.1 <;> cases c' w <;> simp [h]
    exact_mod_cast e'
  have := key true
  have := key false
  omega

open scoped Classical in
/-- **Density of vertex-critical graphs**: `Σ deg > 0.1877 N²`. -/
theorem critical_density (hG : G.CliqueFree 3) (hb : ¬ Good G) (hv : ∀ v, Good (del G v)) :
    1877 * (Fintype.card V)^2 < 10000 * ∑ v, G.degree v := by
  by_contra hc
  exact hb (good_of_degree_density hG (fun v => critical_degree hb v (hv v)) (not_lt.1 hc))

end
end P23Centered


/-! ## Bridge: minimum counterexamples satisfy the vertex-critical hypotheses -/

namespace P23Critical
open scoped Classical

universe u

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

theorem good_iff_side : P23Moment.Good G ↔ P23Side.Good G := by
  rw [good_iff_far]; exact Iff.rfl

theorem MinCE.del_good (h : MinCE G) (v : V) : P23Side.Good (P23Centered.del G v) :=
  good_iff_side.1 (h.sub_good (fun u => u ≠ v) (v := v) (fun hv => hv rfl))

/-- Exact minimum degree `25 deg v ≥ 4N` (no `-2` loss). -/
theorem MinCE.min_degree_strong (h : MinCE G) (v : V) : 4 * Fintype.card V ≤ 25 * G.degree v := by
  convert P23Centered.critical_degree (fun hg => h.bad (good_iff_side.2 hg)) v (h.del_good v)

/-- `Σ deg > 0.1877 N²` in a minimum counterexample. -/
theorem MinCE.density_strong_sharp (h : MinCE G) :
    1877 * (Fintype.card V)^2 < 10000 * ∑ v, G.degree v := by
  convert P23Centered.critical_density h.free (fun hg => h.bad (good_iff_side.2 hg)) h.del_good

/-- `16 Σ deg > 3 N²` in a minimum counterexample. -/
theorem MinCE.density_strong (h : MinCE G) : 3 * (Fintype.card V)^2 < 16 * ∑ v, G.degree v := by
  have h1 := h.density_strong_sharp
  have h2 := h.card_pos
  have h3 : 0 < (Fintype.card V)^2 := by positivity
  omega

end

/-- `erdos_23` follows once graphs with `25 δ ≥ 4N`, `Σ deg > 0.1877 N²` that are minimum
counterexamples are excluded. -/
theorem erdos23_of_dense (h : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), MinCE G →
    (∀ v, 4 * Fintype.card V ≤ 25 * G.degree v) →
    1877 * (Fintype.card V)^2 < 10000 * ∑ v, G.degree v → False) : Erdos23 :=
  erdos23_iff_no_minCE.2 fun V _ G hG => h V G hG hG.min_degree_strong hG.density_strong_sharp

end P23Critical
