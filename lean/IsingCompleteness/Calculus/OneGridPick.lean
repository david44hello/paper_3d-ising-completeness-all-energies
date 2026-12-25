-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.OneGridMain

/-!
# The choice of the cutting, and the state on its cells

`collar_choice`: one of many collars has a small part of the state. `cut_choice`: the cutoff of the energy. `good_fam` and `good_dist`: the part of a family that is good for the chosen cutting is a state on its cells, and it is close to the family.
-/

@[expose] public section

namespace IsingCompleteness.OG
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

/-- The cells of a grid have radius at most `ℓ`, and different cells have distance at least `2 ϱ` (this is `gridCut_fits`). -/
theorem grid_fits (ℓ ϱ : ℝ) (a : Plane) (hϱ : 0 ≤ ϱ) (hℓ : 0 < ℓ) : (gridCut ℓ ϱ a).Fits ℓ (2 * ϱ) := by
  have hD : ∀ (c : ℤ × ℤ) (x : Plane), x ∈ (gridCut ℓ ϱ a).D c → |x.1 - (a.1 + ℓ * ((c.1 : ℝ) + 1 / 2))| ≤ ℓ / 2 - ϱ ∧ |x.2 - (a.2 + ℓ * ((c.2 : ℝ) + 1 / 2))| ≤ ℓ / 2 - ϱ := fun c x hx => by
    change dist x (a.1 + ℓ * ((c.1 : ℝ) + 1 / 2), a.2 + ℓ * ((c.2 : ℝ) + 1 / 2)) ≤ ℓ / 2 - ϱ at hx
    rwa [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hx
  have key : ∀ (b u v : ℝ) (k k' : ℤ), k ≠ k' → |u - (b + ℓ * ((k : ℝ) + 1 / 2))| ≤ ℓ / 2 - ϱ → |v - (b + ℓ * ((k' : ℝ) + 1 / 2))| ≤ ℓ / 2 - ϱ → 2 * ϱ ≤ |u - v| := fun b u v k k' hk hu hv => by
    rw [abs_le] at hu hv
    rcases lt_or_gt_of_ne hk with h | h
    · have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
      have h2 := mul_le_mul_of_nonneg_left h1 hℓ.le
      rw [abs_sub_comm]
      exact le_trans (by linarith [hu.1, hu.2, hv.1, hv.2]) (le_abs_self _)
    · have h1 : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
      have h2 := mul_le_mul_of_nonneg_left h1 hℓ.le
      exact le_trans (by linarith [hu.1, hu.2, hv.1, hv.2]) (le_abs_self _)
  refine ⟨fun c x hx => ?_, fun c c' hc x hx y hy => ?_⟩
  · change dist x (a.1 + ℓ * (((c : ℤ × ℤ).1 : ℝ) + 1 / 2), a.2 + ℓ * (((c : ℤ × ℤ).2 : ℝ) + 1 / 2)) ≤ ℓ
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    have h := hD c x hx
    exact ⟨h.1.trans (by linarith), h.2.trans (by linarith)⟩
  · have h1 := hD c x hx
    have h2 := hD c' y hy
    by_cases h : (c : ℤ × ℤ).1 = (c' : ℤ × ℤ).1
    · have h' : (c : ℤ × ℤ).2 ≠ (c' : ℤ × ℤ).2 := fun h' => hc (Prod.ext h h')
      exact (key _ _ _ _ _ h' h1.2 h2.2).trans (snd_lip x y)
    · exact (key _ _ _ _ _ h h1.1 h2.1).trans (fst_lip x y)

/-- **One collar out of many**: `F k w` is the norm of the part in the collar `k` of the component `w`, `nv w` the norm of the component. -/
theorem collar_choice {W : Type} (F : ℕ → W → ℝ) (nv g : W → ℝ) {M : ℕ} (hM : 1 ≤ M) {q Q ε E₁ q₀ C₁ L : ℝ} (hq : 0 ≤ q) (hQ0 : 0 ≤ Q) (hε : 0 ≤ ε) (hεE : ε ≤ E₁) (hE₁ : E₁ ≤ 1)
    (hnv : SqLe nv q₀) (hg : SqLe g (q₀ * E₁)) (hQ : 2 * (Q * E₁) ≤ 1) (h : ∀ w, ∑ k ∈ Finset.range M, F k w ^ 2 ≤ 2 * q * nv w ^ 2 + Q * (g w ^ 2 + ε * nv w ^ 2))
    (hL1 : 1 ≤ L) (hLM : L ^ (1 / 4 : ℝ) ≤ M) (hC₁ : 0 ≤ C₁) (hC₁2 : C₁ ^ 2 = 2 * q + 1) : ∃ k < M, SqLe (F k) (C₁ * q₀ * L ^ (-(1 / 10) : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hq₀ : 0 ≤ q₀ := hnv.1
  have hE₁0 : 0 ≤ E₁ := hε.trans hεE
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set lam := L ^ (-(1 / 10) : ℝ) with hlam
  have hlam0 : 0 < lam := by positivity
  have hsum : ∀ t : Finset W, ∑ w ∈ t, ∑ k ∈ Finset.range M, F k w ^ 2 ≤ (2 * q + 1) * q₀ ^ 2 := fun t => by
    refine (Finset.sum_le_sum fun w _ => h w).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 := hnv.2 t
    have h3 := hg.2 t
    have h4 : ∑ w ∈ t, g w ^ 2 + ε * ∑ w ∈ t, nv w ^ 2 ≤ 2 * E₁ * q₀ ^ 2 := by
      have h5 : ε * ∑ w ∈ t, nv w ^ 2 ≤ E₁ * q₀ ^ 2 := mul_le_mul hεE h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hE₁0
      have h6 : (q₀ * E₁) ^ 2 ≤ E₁ * q₀ ^ 2 := by
        have : (q₀ * E₁) ^ 2 = E₁ * (E₁ * q₀ ^ 2) := by ring
        rw [this]; exact mul_le_of_le_one_left (by positivity) hE₁
      linarith
    have h7 : Q * (2 * E₁ * q₀ ^ 2) ≤ q₀ ^ 2 := by
      have : Q * (2 * E₁ * q₀ ^ 2) = 2 * (Q * E₁) * q₀ ^ 2 := by ring
      rw [this]; exact mul_le_of_le_one_left (sq_nonneg _) hQ
    have h8 := mul_le_mul_of_nonneg_left h4 hQ0
    have h9 : 2 * q * ∑ w ∈ t, nv w ^ 2 ≤ 2 * q * q₀ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  obtain ⟨k, hk, hk'⟩ := pigeon F hM hsum
  refine ⟨k, hk, by positivity, fun t => (hk' t).trans ?_⟩
  have e1 : lam ^ 2 = L ^ (-(1 / 5) : ℝ) := by rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have e2 : 1 ≤ lam ^ 2 * M := by
    have e3 : lam ^ 2 * L ^ (1 / 4 : ℝ) = L ^ (1 / 20 : ℝ) := by rw [e1, ← Real.rpow_add hL0]; norm_num
    calc (1 : ℝ) ≤ L ^ (1 / 20 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      _ = lam ^ 2 * L ^ (1 / 4 : ℝ) := e3.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hLM (sq_nonneg _)
  rw [div_le_iff₀ hM0, mul_pow, mul_pow, hC₁2]
  have e4 : 0 ≤ (2 * q + 1) * q₀ ^ 2 := by positivity
  calc (2 * q + 1) * q₀ ^ 2 ≤ (2 * q + 1) * q₀ ^ 2 * (lam ^ 2 * M) := le_mul_of_one_le_right e4 e2
    _ = _ := by ring

/-- **The cutoff of the energy**: it is one up to `Y'` and zero above `(1 + 1 / (8 log L)) Y'`. -/
theorem cut_choice (P : CalcParam) {A₀ : ℝ} (hA₀ : 1 ≤ A₀) (hcut : ∀ d w, P.m ≤ d → d ≤ 26 / 25 * P.Y → 0 < w → w ≤ P.Y / 100 → ∃ ψ, IsCut P.m P.Y (A₀ * (1 + 1 / w)) d (d + w) ψ)
    {L Y' : ℝ} (hlog : 13 ≤ Real.log L) (hΛ : A₀ * (1 + 8 * Real.log L / P.m) ≤ L ^ (1 / 100 : ℝ)) (hlow : P.m ≤ Y') (hY : Y' ≤ 81 / 80 * P.Y) :
    (1 + 1 / (8 * Real.log L)) * Y' ≤ 21 / 20 * P.Y ∧ ∃ Λ ψ, Λ ≤ L ^ (1 / 100 : ℝ) ∧ IsCut P.m P.Y Λ Y' ((1 + 1 / (8 * Real.log L)) * Y') ψ := by
  have hm := P.m_pos
  have hYp := P_Y_pos P
  have hlog0 : 0 < Real.log L := by linarith
  have hY0 : 0 < Y' := by linarith
  set wd := Y' / (8 * Real.log L) with hwd
  have hwd0 : 0 < wd := by positivity
  have hwd1 : wd ≤ P.Y / 100 := by
    rw [hwd, div_le_iff₀ (by positivity)]
    have h1 : P.Y / 100 * (8 * 13) ≤ P.Y / 100 * (8 * Real.log L) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have he : (1 + 1 / (8 * Real.log L)) * Y' = Y' + wd := by rw [hwd]; ring
  obtain ⟨ψ, hψ⟩ := hcut Y' wd hlow (by linarith) hwd0 hwd1
  rw [he]
  refine ⟨by linarith, _, ψ, ?_, hψ⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) hΛ
  have : 1 / wd = 8 * Real.log L / Y' := by rw [hwd, one_div_div]
  rw [this]
  gcongr

section state
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam} {I : Idx}
variable {ε s R : ℝ} {Ψ : Set (ℝ → ℝ)} {Λ d e : ℝ} {ψ : ℝ → ℝ}

/-- The part of a component that is good for the sets `X` and `X'` of the plane. -/
noncomputable def goodC (ψ : ℝ → ℝ) {ι : Type} [Fintype ι] (X X' : Set Plane) (x : T.HH ι) : T.HH ι := cutH T ψ ι (Em.back ι (S.KE ω (ov ι X) (S.KE ω (ov ι X') (Em.emb ι x))))

/-- **The good part of a family is a state** on the regions near both good sets. -/
theorem good_fam (hQ : QlAt S ω P.n₀ ε s R Ψ) (hψ : IsCut P.m P.Y Λ d e ψ) (hΨ : ψ ∈ Ψ) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (he0 : 0 ≤ e) (he1 : e ≤ 21 / 20 * P.Y)
    {v : T.Fam I} {B : Reg I} {q₀ E c L : ℝ} (hv : SqLe (fun w => ‖v w‖) q₀) (hB : SqLe (fun w => out (B w) (Em.emb _ (v w))) (q₀ * E)) (hE : 0 ≤ E) (hKE : 8 * (E + ε) ≤ Real.exp (-(c * L ^ (1 / 20 : ℝ))))
    (hball : ∀ w, InBalls (R - 2 * s) (B w)) (X X' : I.W → Set Plane) : ∃ u : T.Fam I, (∀ w, u w = goodC Em ψ (X w) (X' w) (v w)) ∧
      ∀ B' : Reg I, (∀ w, Fintype.card (I.ι w) ≤ P.n₀ → nbhd s (ov _ (X w) ∩ nbhd s (ov _ (X' w) ∩ nbhd s (B w))) ⊆ B' w) → IsState Em c L e (2 * q₀) B' u := by
  have hmp := P.m_pos
  have hq₀ : 0 ≤ q₀ := hv.1
  have hε := hQ.ε_nonneg
  have hyn : SqLe (fun w => ‖goodC Em ψ (X w) (X' w) (v w)‖) q₀ := hv.mono (fun w => ⟨norm_nonneg _, good_norm_le Em hψ (v w) _ _⟩) le_rfl
  obtain ⟨u, hu⟩ := exists_fam _ hyn
  have hout : SqLe (fun w => 4 * out (B w) (Em.emb _ (v w)) + 7 * (ε * ‖v w‖)) (2 * q₀ * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := by
    refine ((hB.smul (show (0 : ℝ) ≤ 4 by norm_num)).add ((hv.smul hε).smul (show (0 : ℝ) ≤ 7 by norm_num))).mono (fun w => ⟨?_, le_rfl⟩) ?_
    · have := out_nonneg (B w) (Em.emb _ (v w))
      positivity
    · have h1 : 4 * E + 7 * ε ≤ 2 * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by linarith [Real.exp_pos (-(c * L ^ (1 / 20 : ℝ)))]
      calc 4 * (q₀ * E) + 7 * (ε * q₀) = q₀ * (4 * E + 7 * ε) := by ring
        _ ≤ q₀ * (2 * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) := mul_le_mul_of_nonneg_left h1 hq₀
        _ = _ := by ring
  refine ⟨u, hu, fun B' hB' => isState_mk Em (fun w => by rw [hu]; exact cutH_occupied hψ hmp _) (fun w => by rw [hu]; exact cutH_energies hψ hmp he0 _)
    (hyn.mono (fun w => ⟨norm_nonneg _, by rw [hu]⟩) (by linarith)) (hout.mono (fun w => ⟨out_nonneg _ _, ?_⟩) le_rfl)⟩
  rw [hu]
  by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
  · have h1 := out_good Em hQ hw hψ hΨ hIn hω hmp (hball w) (X w) (X' w) (Em.emb _ (v w))
    rw [(Em.emb _).norm_map] at h1
    exact (out_mono (hB' w hw) _).trans h1
  · have h0 : goodC Em ψ (X w) (X' w) (v w) = 0 := cutH_many hmp hm hψ (n₀_many P he1 hw) he0 _
    rw [h0, map_zero, out_zero]
    have := out_nonneg (B w) (Em.emb _ (v w))
    positivity

/-- The norm of the part in the collar; zero if there are too many factors. -/
noncomputable def cpart (P : CalcParam) (v : T.Fam I) (X : I.W → Set Plane) (w : I.W) : ℝ := if Fintype.card (I.ι w) ≤ P.n₀ then ‖Em.emb _ (v w) - S.KE ω (ov _ (X w)) (Em.emb _ (v w))‖ else 0

/-- **The good part of a family is close to the family** if both collars are almost empty. -/
theorem good_dist (hψ : IsCut P.m P.Y Λ d e ψ) (hm : P.m = T.m) (hd : P.m ≤ d) (he0 : 0 ≤ e) (he1 : e ≤ 21 / 20 * P.Y) {v u x : T.Fam I} {a b δ : ℝ} (hv1 : ∀ w, T.Occupied (v w)) (hx : ∀ w, EnergiesIn (T.stepH (I.ι w)) (Set.Iic d) (x w))
    (hvx : SqLe (fun w => ‖v w - x w‖) δ) {X X' : I.W → Set Plane} (hu : ∀ w, u w = goodC Em ψ (X w) (X' w) (v w)) (h₁ : SqLe (cpart Em P v X) a) (h₂ : SqLe (cpart Em P v X') b) : ‖v - u‖ ≤ 2 * δ + (a + b) := by
  have hmp := P.m_pos
  refine norm_le_of_sqLe (((hvx.smul zero_le_two).add (h₁.add h₂)).mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl)
  rw [lp.coeFn_sub, Pi.sub_apply, hu]
  unfold cpart
  by_cases hw : Fintype.card (I.ι w) ≤ P.n₀
  · rw [ite_eq_left hw, ite_eq_left hw]
    exact sub_good Em hmp hm hψ hd le_rfl (v w) (x w) (hv1 w) (hx w) _ _
  · rw [ite_eq_right hw, ite_eq_right hw, add_zero, add_zero]
    have h0 : goodC Em ψ (X w) (X' w) (v w) = 0 := cutH_many hmp hm hψ (n₀_many P he1 hw) he0 _
    have h1 := cutH_sub_le hmp hm hψ hd le_rfl (v w) (x w) (hv1 w) (hx w)
    rw [cutH_many hmp hm hψ (n₀_many P he1 hw) he0, zero_sub, norm_neg] at h1
    rw [h0, sub_zero]
    exact h1

end state

end IsingCompleteness.OG
