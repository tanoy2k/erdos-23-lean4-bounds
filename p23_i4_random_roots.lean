import Mathlib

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
