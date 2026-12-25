-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.OneGridFam
public import IsingCompleteness.Calculus.OneGridCount

/-!
# Parallel collars

The conditional expectations on the complements of two collars that are far from each other commute up to an exponentially small error. The collars here are neighborhoods of parallel lines, inside finitely many balls `Z`. For a state near cells the square sum over the collars of
the occupied parts is bounded, for any number of collars.
-/

@[expose] public section

namespace IsingCompleteness.OG
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-! ### The commutator -/

section comm
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ}

/-- On the lattice: `E_A E_{A'}` and `E_{A'} E_A` are both close to `E_{A ∩ A'}` if the complements are far from each other. -/
theorem comm_lattice (hIn : LatticeInputs T) : ∃ (C d₀ : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ k ≥ k₀, ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A A' : Set (ι × Plane)), d₀ ≤ s → Covered p Aᶜ →
    (∀ x ∉ A, ∀ y ∉ A', x.1 = y.1 → s ≤ dist x.2 y.2) → ‖(S.EB k A).comp (S.EB k A') - (S.EB k A').comp (S.EB k A)‖ ≤ C * p * Real.exp (-(T.m / 2 * s)) := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := Clus.ce_sites T hIn (T.m / 2) (Clus.m_half T).1 (Clus.m_half T).2
  refine ⟨2 * C, d₀, k₀, by positivity, hd₀, fun k hk ι _ p s A A' hs hA hd => ?_⟩
  obtain ⟨hR, h1⟩ := h k hk
  have hU : Clus.Patched (S.R k) p (onRow (S.R k) Aᶜ) := by
    have := Clus.Covered.patched hR hA (fun _ => 0)
    rwa [Clus.shiftSites_zero] at this
  have hap : Clus.Apart (S.R k) s (onRow (S.R k) Aᶜ) (onRow (S.R k) A'ᶜ) := Clus.apart_of_dist hR fun x hx y hy hxy => hd _ hx.2 _ hy.2 hxy
  obtain ⟨h2, h3⟩ := h1 ι p s _ _ (onRow (S.R k) (A ∩ A')) hs hU hap
  have hdis : ∀ x, x ∈ A ∨ x ∈ A' := fun x => by
    by_contra hc
    push Not at hc
    have := hd x hc.1 x hc.2 rfl
    rw [dist_self] at this
    linarith
  have e1 : onRow (S.R k) Aᶜ ∪ onRow (S.R k) (A ∩ A') = onRow (S.R k) A' := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1, (hdis _).resolve_left hz.2⟩
      · exact ⟨hz.1, hz.2.2⟩
    · intro hz
      by_cases hc : (z.1, ((z.2.1 : ℝ) / S.R k, (z.2.2.1 : ℝ) / S.R k)) ∈ A
      · exact Or.inr ⟨hz.1, hc, hz.2⟩
      · exact Or.inl ⟨hz.1, hc⟩
  have e2 : onRow (S.R k) A'ᶜ ∪ onRow (S.R k) (A ∩ A') = onRow (S.R k) A := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1, (hdis _).resolve_right hz.2⟩
      · exact ⟨hz.1, hz.2.1⟩
    · intro hz
      by_cases hc : (z.1, ((z.2.1 : ℝ) / S.R k, (z.2.2.1 : ℝ) / S.R k)) ∈ A'
      · exact Or.inr ⟨hz.1, hz.2, hc⟩
      · exact Or.inl ⟨hz.1, hc⟩
  rw [e1, e2, ← Clus.EB_eq, ← Clus.EB_eq] at h2 h3
  have e3 : (S.EB k A).comp (S.EB k A') - (S.EB k A').comp (S.EB k A) =
      ((S.EB k A).comp (S.EB k A') - Clus.SE S k (onRow (S.R k) (A ∩ A'))) - ((S.EB k A').comp (S.EB k A) - Clus.SE S k (onRow (S.R k) (A ∩ A'))) := by abel
  rw [e3]
  refine (norm_sub_le _ _).trans ((add_le_add h2 h3).trans (le_of_eq (by ring)))

/-- **The commutator in the ultraproduct.** -/
theorem comm_KK (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] (p : ℕ) (s : ℝ) (A A' : Set (ι × Plane)), d₀ ≤ s → Covered p Aᶜ →
    (∀ x ∉ A, ∀ y ∉ A', x.1 = y.1 → s ≤ dist x.2 y.2) → ‖(S.KE ω A).comp (S.KE ω A') - (S.KE ω A').comp (S.KE ω A)‖ ≤ C * p * Real.exp (-(T.m / 2 * s)) := by
  obtain ⟨C, d₀, k₀, hC, hd₀, h⟩ := comm_lattice T hIn
  refine ⟨C, d₀, hC, hd₀, fun ι _ p s A A' hs hA hd => ?_⟩
  unfold ScalingSequence.KE
  have b1 := (Emb.opBdd_EB (S := S) A).comp (Emb.opBdd_EB A')
  have b2 := (Emb.opBdd_EB (S := S) A').comp (Emb.opBdd_EB A)
  rw [Ultra.map_comp _ _ (Emb.opBdd_EB A) (Emb.opBdd_EB A'), Ultra.map_comp _ _ (Emb.opBdd_EB A') (Emb.opBdd_EB A), ← Ultra.map_sub _ _ b1 b2]
  refine Ultra.norm_map_le _ (b1.sub b2) _ (hω ?_)
  filter_upwards [eventually_ge_atTop k₀] with k hk
  exact h k hk ι p s A A' hs hA hd

/-- The union of the balls of radius `R` about the points `z i`. -/
def zone {ι : Type} (z : ι → Plane) (R : ℝ) : Set Plane := {x | ∃ i, dist x (z i) ≤ R}

theorem covered_zone {ι : Type} [Fintype ι] (z : ι → Plane) (R : ℝ) {A : Set (ι × Plane)} (hA : ∀ x ∈ A, x.2 ∈ zone z R) : Covered (Fintype.card (ι × ι) * (2 * ⌈R⌉₊ + 1) ^ 2) A := by
  have h1 : Covered (Fintype.card (ι × ι)) (Set.range fun i : ι × ι => (i.1, z i.2)) := Clus.covered_of_fintype (fun i : ι × ι => (i.1, z i.2)) (by
    rintro _ ⟨i, rfl⟩; exact ⟨i, rfl, by simp⟩)
  obtain ⟨w, hw⟩ := Clus.Covered.nbhd' h1 (r := R) (m := ⌈R⌉₊) (Nat.le_ceil R)
  refine ⟨w, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hA x hx
  exact hw x ⟨z j, ⟨(x.1, j), rfl⟩, hj⟩

/-- **The commutator at every large scale.** -/
theorem comm_at (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (n₁ : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (A A' : Set (ι × Plane)), Fintype.card ι ≤ n₁ → (∀ x ∉ A, x.2 ∈ zone z (Real.exp (4 * L ^ (1 / 100 : ℝ)))) →
      (∀ x ∉ A, ∀ y ∉ A', x.1 = y.1 → L ^ (1 / 5 : ℝ) ≤ dist x.2 y.2) → ‖(S.KE ω A).comp (S.KE ω A') - (S.KE ω A').comp (S.KE ω A)‖ ≤ Real.exp (-(L ^ (1 / 12 : ℝ))) := by
  obtain ⟨C₁, d₁, hC₁, hd₁, h₁⟩ := comm_KK (ω := ω) T hIn hω
  have hTm := T.m_pos
  set A₁ := Real.log (C₁ * (25 * (n₁ * n₁ : ℕ)) + 1) with hA₁
  filter_upwards [eventually_ge_atTop 1, ev_const d₁ one_pos (show (0 : ℝ) < 1 / 5 by norm_num),
    ev_const A₁ (show 0 < T.m / 8 by linarith) (show (0 : ℝ) < 1 / 5 by norm_num), ev_pow 8 (show 0 < T.m / 8 by linarith) (show (1 / 100 : ℝ) < 1 / 5 by norm_num),
    ev_pow 1 (show 0 < T.m / 8 by linarith) (show (1 / 12 : ℝ) < 1 / 5 by norm_num)] with L hL e1 e3 e4 e5 ι _ z A A' hι hz hd
  have hL0 : 0 < L := by linarith
  set R := Real.exp (4 * L ^ (1 / 100 : ℝ)) with hR
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hR2 : R ^ 2 = Real.exp (8 * L ^ (1 / 100 : ℝ)) := by rw [hR, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [one_mul] at e1
  have p1 : 0 ≤ T.m * L ^ (1 / 5 : ℝ) := by positivity
  have h3 := h₁ ι _ (L ^ (1 / 5 : ℝ)) A A' e1 (covered_zone z R fun x hx => hz x hx) hd
  refine h3.trans ?_
  have hc : Fintype.card (ι × ι) ≤ n₁ * n₁ := by rw [Fintype.card_prod]; exact Nat.mul_le_mul hι hι
  have h5 := cover_bound (n₁ * n₁) _ hc hR1
  have h6 : C₁ * (25 * (n₁ * n₁ : ℕ)) + 1 = Real.exp A₁ := (Real.exp_log (by positivity)).symm
  calc C₁ * ((Fintype.card (ι × ι) * (2 * ⌈R⌉₊ + 1) ^ 2 : ℕ) : ℝ) * Real.exp (-(T.m / 2 * L ^ (1 / 5 : ℝ)))
      ≤ C₁ * (25 * (n₁ * n₁ : ℕ) * R ^ 2) * Real.exp (-(T.m / 2 * L ^ (1 / 5 : ℝ))) := by gcongr
    _ ≤ (C₁ * (25 * (n₁ * n₁ : ℕ)) + 1) * R ^ 2 * Real.exp (-(T.m / 2 * L ^ (1 / 5 : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        nlinarith [sq_nonneg R]
    _ = Real.exp (A₁ + 8 * L ^ (1 / 100 : ℝ) + -(T.m / 2 * L ^ (1 / 5 : ℝ))) := by rw [h6, hR2, Real.exp_add, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

end comm

/-! ### The collars of parallel lines -/

section strip

/-- The points outside of the collars of width `ϱ` of the lines `pr x ∈ a + ℓ ℤ`; outside of `Z` all points are allowed. -/
def strip (pr : Plane → ℝ) (ℓ ϱ a : ℝ) (Z : Set Plane) : Set Plane := {x | x ∈ Z → ∃ k : ℤ, |pr x - (a + ℓ * (k + 1 / 2))| ≤ ℓ / 2 - ϱ}

theorem not_strip {pr : Plane → ℝ} {ℓ ϱ a : ℝ} (hℓ : 0 < ℓ) {Z : Set Plane} {x : Plane} (h : x ∉ strip pr ℓ ϱ a Z) : x ∈ Z ∧ ∃ k : ℤ, |pr x - (a + ℓ * k)| ≤ ϱ := by
  unfold strip at h
  rw [Set.mem_ofPred_eq] at h
  push Not at h
  exact ⟨h.1, near_line hℓ h.2⟩

variable {pr : Plane → ℝ} (hpr : ∀ x y, |pr x - pr y| ≤ dist x y) {ℓ ϱ : ℝ} (hℓ : 0 < ℓ) {Z : Set Plane} {M : ℕ}
include hpr hℓ

/-- The collars with different numbers are far from each other. -/
theorem strip_apart {j j' : ℕ} (hj : j < M) (hj' : j' < M) (hne : j ≠ j') {x y : Plane} (hx : x ∉ strip pr ℓ ϱ (ℓ * j / M) Z) (hy : y ∉ strip pr ℓ ϱ (ℓ * j' / M) Z) :
    ℓ / M - 2 * ϱ ≤ dist x y := by
  obtain ⟨-, k, hk⟩ := not_strip hℓ hx
  obtain ⟨-, k', hk'⟩ := not_strip hℓ hy
  have h1 := lines_apart hℓ hj hj' hne k k'
  have h2 := hpr x y
  rw [abs_le] at hk hk' h2
  have h3 : |(ℓ * j / M + ℓ * k) - (ℓ * j' / M + ℓ * k')| ≤ dist x y + 2 * ϱ := by
    rw [abs_le]; constructor <;> linarith [hk.1, hk.2, hk'.1, hk'.2, h2.1, h2.2]
  linarith

/-- A small ball meets the collars of at most one number of a list without repetitions. -/
theorem strip_thin {l : List ℕ} (hl : l.Nodup) (hM : ∀ k ∈ l, k < M) {q : ℕ} (hq : l.length = q) {r : ℝ} (hr : 2 * (r + ϱ) < ℓ / M) (z : Plane) :
    {j : Fin q | ∃ x, x ∉ strip pr ℓ ϱ (ℓ * (l.getD j 0 : ℕ) / M) Z ∧ dist x z ≤ r}.ncard ≤ 2 := by
  refine le_trans ?_ one_le_two
  rw [Set.ncard_le_one (Set.toFinite _)]
  rintro j ⟨x, hx, hxz⟩ j' ⟨y, hy, hyz⟩
  by_contra hne
  have hj : (j : ℕ) < l.length := hq ▸ j.2
  have hj' : (j' : ℕ) < l.length := hq ▸ j'.2
  rw [List.getD_eq_getElem _ _ hj] at hx
  rw [List.getD_eq_getElem _ _ hj'] at hy
  have h1 : l[(j : ℕ)] ≠ l[(j' : ℕ)] := fun h => hne (Fin.ext ((List.Nodup.getElem_inj_iff hl).1 h))
  have h2 := strip_apart hpr hℓ (hM _ (List.getElem_mem hj)) (hM _ (List.getElem_mem hj')) h1 hx hy
  have h3 := dist_triangle_right x y z
  linarith

end strip

/-! ### The occupied parts of the collars -/

section occupied
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-- `1 - E_{G k}`. -/
noncomputable def cof (S : ScalingSequence) (ω : Ultrafilter ℕ) (ι : Type) [Fintype ι] (G : ℕ → Set Plane) (k : ℕ) : S.KK ω ι →L[ℂ] S.KK ω ι := ContinuousLinearMap.id ℂ _ - S.KE ω (ov ι (G k))

theorem cof_ap (G : ℕ → Set Plane) (k : ℕ) (f : S.KK ω ι) : cof S ω ι G k f = f - S.KE ω (ov ι (G k)) f := rfl

theorem act_cof (G : ℕ → Set Plane) (l : List ℕ) (f : S.KK ω ι) : act (cof S ω ι G) l f = wK S ω ι (fun i => G (l.getD i 0)) l.length f := by
  induction l generalizing f with
  | nil => rfl
  | cons k l ih =>
    have h1 : act (cof S ω ι G) (k :: l) f = act (cof S ω ι G) l (cof S ω ι G k f) := rfl
    rw [h1, ih, List.length_cons, wK_succ']
    rfl

theorem cof_almost {G : ℕ → Set Plane} {s : Finset ℕ} {ε : ℝ} (h : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → ‖(S.KE ω (ov ι (G j))).comp (S.KE ω (ov ι (G k))) - (S.KE ω (ov ι (G k))).comp (S.KE ω (ov ι (G j)))‖ ≤ ε) :
    AlmostProj (cof S ω ι G) s ε := by
  refine ⟨fun k _ x y => ?_, fun k _ x => ?_, fun j hj k hk hjk x => ?_⟩
  · rw [cof_ap, cof_ap, inner_sub_left, inner_sub_right, KE_inner]
  · rw [cof_ap G k (cof S ω ι G k x), cof_ap, map_sub, KE_idem, sub_self, sub_zero]
  · have e : cof S ω ι G j (cof S ω ι G k x) - cof S ω ι G k (cof S ω ι G j x) =
        ((S.KE ω (ov ι (G j))).comp (S.KE ω (ov ι (G k))) - (S.KE ω (ov ι (G k))).comp (S.KE ω (ov ι (G j)))) x := by
      simp only [cof_ap, map_sub, sub_apply, ContinuousLinearMap.comp_apply]
      abel
    rw [e]
    exact ContinuousLinearMap.le_of_opNorm_le _ (h j hj k hk hjk) x

end occupied

end IsingCompleteness.OG
