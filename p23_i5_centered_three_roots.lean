import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
# Erdős 23: centered three-root certificate (partial result; NOT the full conjecture)

Self-contained modulo Mathlib.  `P23Side` is verbatim from `p23_i4_random_roots.lean`; `P23Centered`
is new.  Main theorems: `weighted_mantel`, `three_root_bound`, `good_of_degree_density`
(triangle-free, `25 δ ≥ 4N`, `Σ deg ≤ 0.1877 N²` ⇒ settled), `critical_degree`, `critical_density`.
The minimum-degree hypothesis is used; nothing is claimed for general graphs of this density.
-/

/-! # Erdős 23, iteration 4: random-root bipartite-side cuts (partial result) -/

open Finset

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
