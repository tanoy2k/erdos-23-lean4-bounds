import Mathlib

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
