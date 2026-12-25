-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinGeom

/-!
# The factors of the image of a tower stay apart

On the image of a tower the weight of the clusters at the resolution of the threshold that join two factors is small (`mix_tower`): every cut leaves the weight as it is, the weight grows with the resolution, and it is zero for one factor.
The induction follows `Virial.threshold`; `x = nextScale L X` is the next number of the tower, the cut has the scale `x³`, and the weight before the cut is taken at the resolution `x²`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

namespace Kin

theorem delta_le_one (P : CalcParam) : P.δ ≤ 1 := by
  have h8 := P.δ_small
  have h9 : 1 ≤ 1000 * (1 + P.Y / P.m) ^ 4 := by
    have h10 : 0 ≤ P.Y / P.m := div_nonneg (P.m_pos.le.trans P.Y_large) P.m_pos.le
    have := one_le_pow₀ (n := 4) (by linarith : 1 ≤ 1 + P.Y / P.m)
    linarith
  nlinarith [P.δ_pos]

open Classical in
/-- The resolution before the next cut: the threshold, if there is no cut any more. -/
noncomputable def resS (M x : ℝ) : ℝ := if x ≤ M then M else x ^ 2

theorem resS_le {M x : ℝ} (h : x ≤ M) : resS M x = M := by unfold resS; rw [ite_eq_left h]

theorem resS_gt {M x : ℝ} (h : M < x) : resS M x = x ^ 2 := by unfold resS; rw [ite_eq_right (not_le.2 h)]

theorem max_le_resS {M x : ℝ} (hM : 1 ≤ M) : max M x ≤ resS M x := by
  rcases le_or_gt x M with h | h
  · rw [resS_le h, max_eq_left h]
  · rw [resS_gt h, max_eq_right h.le]
    exact le_self_pow₀ (hM.trans h.le) two_ne_zero

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- **The norm of a tower.** -/
theorem tw_norm {C₃ D r L₀ L : ℝ} (hK : Virial.CutConst 𝒞 Z C₃ D r L₀) (hL₀ : 1 ≤ L₀) (hF : ∀ x ≥ L₀, Virial.ScaleFacts C₃ D P.δ r x) (hL : L₀ ≤ L) (k n : ℕ) :
    ∀ (X : ℝ) (I : Idx) (B : Reg I), nextScale L X ≤ 2 ^ n * (2 ^ k * L) → Virial.Ball X B → ‖(Virial.tw 𝒞 Z C₃ L (2 ^ k * L) n X B).map‖ ≤ 2 ∧
      (2 ^ k * L < nextScale L X → ‖(Virial.tw 𝒞 Z C₃ L (2 ^ k * L) n X B).map‖ ≤ Virial.Gf (nextScale L X)) ∧ (nextScale L X ≤ 2 ^ k * L → ‖(Virial.tw 𝒞 Z C₃ L (2 ^ k * L) n X B).map‖ ≤ 1) := by
  have hL1 : 1 ≤ L := hL₀.trans hL
  have hid : ∀ (n : ℕ) (X : ℝ) (I : Idx) (B : Reg I), nextScale L X ≤ 2 ^ k * L → ‖(Virial.tw 𝒞 Z C₃ L (2 ^ k * L) n X B).map‖ ≤ 1 := fun n X I B h => by
    rw [Virial.tw_nil 𝒞 h]; exact ContinuousLinearMap.norm_id_le
  have hdone : ∀ (n : ℕ) (X : ℝ) (I : Idx) (B : Reg I), nextScale L X ≤ 2 ^ k * L → ‖(Virial.tw 𝒞 Z C₃ L (2 ^ k * L) n X B).map‖ ≤ 2 ∧
      (2 ^ k * L < nextScale L X → ‖(Virial.tw 𝒞 Z C₃ L (2 ^ k * L) n X B).map‖ ≤ Virial.Gf (nextScale L X)) ∧ (nextScale L X ≤ 2 ^ k * L → ‖(Virial.tw 𝒞 Z C₃ L (2 ^ k * L) n X B).map‖ ≤ 1) := fun n X I B h =>
    ⟨(hid n X I B h).trans one_le_two, fun h' => absurd h (not_le.2 h'), fun _ => hid n X I B h⟩
  induction n with
  | zero => exact fun X I B hn _ => hdone 0 X I B (by simpa using hn)
  | succ n ih =>
    intro X I B hn hB
    rcases le_or_gt (nextScale L X) (2 ^ k * L) with hk | hk
    · exact hdone (n + 1) X I B hk
    have hFx := hF _ (hL.trans (Virial.le_nextScale hL1 X))
    have hF' := hF _ (hL.trans (Virial.le_nextScale hL1 (C₃ * nextScale L X ^ 3)))
    obtain ⟨n1, n2, n3⟩ := Virial.next_facts hL1 hFx hk
    obtain ⟨-, i2, i3⟩ := ih (C₃ * nextScale L X ^ 3) I.split (splitReg C₃ (nextScale L X ^ 3) I) (by rw [pow_succ] at hn; linarith) (Virial.ball_splitReg _ _ I)
    have hs := Virial.step_norm 𝒞 hK hL₀ hF hL hB
    have hη : 0 ≤ 1 / (3 * Real.log (nextScale L X)) := by have := hFx.log; positivity
    have key : ‖(Virial.tw 𝒞 Z C₃ L (2 ^ k * L) (n + 1) X B).map‖ ≤ Virial.Gf (nextScale L X) := by
      rw [Virial.tw_cons 𝒞 hk]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rcases le_or_gt (nextScale L (C₃ * nextScale L X ^ 3)) (2 ^ k * L) with h1 | h1
      · calc _ ≤ 1 * (1 + 1 / (3 * Real.log (nextScale L X))) := mul_le_mul (i3 h1) hs (norm_nonneg _) zero_le_one
          _ ≤ _ := by rw [one_mul]; exact Virial.Gf_one_le hFx.log
      · calc _ ≤ Virial.Gf (nextScale L (C₃ * nextScale L X ^ 3)) * (1 + 1 / (3 * Real.log (nextScale L X))) := mul_le_mul (i2 h1) hs (norm_nonneg _) (by linarith [Virial.Gf_ge_one hF'.log])
          _ ≤ _ := by rw [mul_comm]; exact Virial.Gf_step hFx.log hF'.log (by linarith [hF'.one]) (n3 h1)
    exact ⟨key.trans (Virial.Gf_le_two hFx.log), fun _ => key, fun h => absurd h (not_le.2 hk)⟩

/-- The value of the weight at the resolution `r`, computed at the scale `L`. -/
noncomputable def mixQ (Z : Cut) (L r : ℝ) {I : Idx} (B : Reg I) (v : T.Fam I) : ℝ := qf (𝒞.op L B (dl I (mixL Z P.m P.Y r I))) v

/-- The value of the weight on the image of a tower with the threshold `M`. -/
noncomputable def mixT (Z : Cut) (M : ℝ) {I : Idx} (R : Tower T I) (v : T.Fam I) : ℝ := mixQ 𝒞 Z M M R.reg (R.map v)

/-- The constants of the forms of the weights. -/
structure MixConst (𝒞 : Calculus Em P) (Z : Cut) (c C₃ : ℝ) (K : ℕ → ℝ) (Dn Dm Ds Cc L₀ : ℝ) : Prop where
  fn : ∀ (I : Idx) (L r : ℝ), 0 < L → L ≤ r → LF P.m P.Y K c L 1 (mixL Z P.m P.Y r I)
  Dn_nn : 0 ≤ Dn
  Dm_nn : 0 ≤ Dm
  Ds_nn : 0 ≤ Ds
  Cc_nn : 0 ≤ Cc
  norm : ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (A : ℝ) (f : LabF I), LF P.m P.Y K c L A f → IsCell L B → ‖𝒞.op L B (dl I f)‖ ≤ Dn * A
  mono : ∀ L ≥ L₀, ∀ (I : Idx) (B : Reg I) (x : T.Fam I) (A A' : ℝ) (f g : LabF I), LF P.m P.Y K c L A f → LF P.m P.Y K c L A' g → (∀ w n (o : Fin n → I.ι w) l, Adm P.m P.Y l → Function.Surjective o → f w n o l ≤ g w n o l) → IsCell L B →
    IsState Em 1 L (P.Y / 2) 4 B x → qf (𝒞.op L B (dl I f)) x ≤ qf (𝒞.op L B (dl I g)) x + Dm * (A + A') * L ^ (-(P.δ / 2))
  scale : ∀ L ≥ L₀, ∀ (L' : ℝ) (I : Idx) (B : Reg I) (x : T.Fam I) (A : ℝ) (f : LabF I), L ≤ L' → L' ≤ Real.exp (L ^ (1 / 40 : ℝ)) → LF P.m P.Y K c L' A f → IsCell L B → IsState Em 1 L (P.Y / 2) 4 B x →
    |qf (𝒞.op L' B (dl I f)) x - qf (𝒞.op L B (dl I f)) x| ≤ Ds * A / L
  val : ∀ L₁ ≥ L₀, ∀ (L A : ℝ) (I : Idx) (f : LabF I.split) (f' : LabF I) (B : Reg I) (v : T.Fam I) (Y' q : ℝ), L₁ ≤ L → L ≤ Real.exp (L₁ ^ (1 / 40 : ℝ)) → LF P.m P.Y K c L₁ A f →
    (∀ w x n (o : Fin n → I.ι w) (t : Fin n → I.split.ι x) l, Z.splitSym L I w x n o t l ≠ 0 → f x n t l = f' w n o l) → IsCell L₁ B → IsCell L₁ (splitReg C₃ L I) → Y' ≤ P.Y → IsState Em 1 L₁ Y' q B v → ‖𝒞.op L B (Z.splitSym L I) v‖ ≤ 3 * q →
      |qf (𝒞.op L₁ (splitReg C₃ L I) (dl I.split f)) (𝒞.op L B (Z.splitSym L I) v) - qf (𝒞.op L₁ B (dl I f')) v| ≤ Cc * A * L₁ ^ (-(1 / 2) : ℝ) * q ^ 2

/-- **One cut in the induction.** `x` and `x'` are the numbers of this cut and of the next one, `R` is the rest of the tower. -/
theorem mix_step (h : CutFits Z P c C) {C₃ : ℝ} (hC₃1 : 1 ≤ C₃) {K : ℕ → ℝ} {Dn Dm Ds Cc L₀ D₁ r D : ℝ} (hc' : MixConst 𝒞 Z c C₃ K Dn Dm Ds Cc L₀) (hD₁ : 0 ≤ D₁) (hD : 0 ≤ D) (hDg : D * (1 - (2 : ℝ) ^ (-(P.δ / 4))) = 2 * Dm + Ds + 16 * Cc + 15 * Dn * D₁)
    {M x x' X : ℝ} (hM1 : 1 ≤ M) (hMs : L₀ ≤ M) (hxC : C < x * c) (hFx : Virial.ScaleFacts C₃ D₁ P.δ r x) (hF' : Virial.ScaleFacts C₃ D₁ P.δ r x') (n1 : M ≤ x / 2) (n2 : x' ≤ x / 2) (n3 : M < x' → x' ^ 2 ≤ x)
    (hXx : X ≤ Real.exp (x ^ (1 / 100 : ℝ))) (hXx' : C₃ * x ^ 3 ≤ Real.exp (x' ^ (1 / 100 : ℝ))) {I : Idx} {B : Reg I} (hB : Virial.Ball X B) (R : Tower T I.split) (hRball : Virial.Ball (Real.exp (M ^ (1 / 100 : ℝ))) R.reg) (hRn : ‖R.map‖ ≤ 2)
    (hnorm1 : ‖𝒞.op (x ^ 3) B (Z.splitSym (x ^ 3) I)‖ ≤ 1 + 1 / (3 * Real.log x)) {v : T.Fam I} {u : T.Fam I.split} (hv1 : IsState Em 1 (x ^ 3) (P.Y / 2 / Virial.Gf x) (4 / Virial.Gf x) B v)
    (hu : (x' ≤ M → IsState Em 1 M (P.Y / 2) 4 (splitReg C₃ (x ^ 3) I) u) ∧ (M < x' → IsState Em 1 (x' ^ 3) (P.Y / 2 / Virial.Gf x') (4 / Virial.Gf x') (splitReg C₃ (x ^ 3) I) u))
    (huA : ‖𝒞.op (x ^ 3) B (Z.splitSym (x ^ 3) I) v - u‖ ≤ D₁ / 4 / x ^ 3)
    (s1 : mixT 𝒞 Z M R u ≤ mixQ 𝒞 Z (resS M x') (resS M x') (splitReg C₃ (x ^ 3) I) u + D * (3 * M ^ (-(P.δ / 4)) - (max M x') ^ (-(P.δ / 4)))) :
    mixT 𝒞 Z M R (𝒞.op (x ^ 3) B (Z.splitSym (x ^ 3) I) v) ≤ mixQ 𝒞 Z (x ^ 2) (x ^ 2) B v + D * (3 * M ^ (-(P.δ / 4)) - x ^ (-(P.δ / 4))) := by
  have hF := h.farH
  have hc := h.c_pos
  have hδ := P.δ_pos
  have hδ1 := delta_le_one P
  have hC0 : 0 < C := by linarith [h.C_ge]
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  obtain ⟨hK, hDn, hDm, hDs, hCc, hnorm, hmono, hscale, hval⟩ := hc'
  have hM0 : 0 < M := by linarith
  have hball' := Virial.ball_splitReg C₃ (x ^ 3) I
  -- the scales
  have hx1 : 1 ≤ x := hFx.one
  have hx0 : 0 < x := by linarith
  have hx'1 : 1 ≤ x' := hF'.one
  obtain ⟨r', hr'⟩ : ∃ r', r' = resS M x' := ⟨_, rfl⟩
  obtain ⟨top', htop'⟩ : ∃ top', top' = max M x' := ⟨_, rfl⟩
  rw [← hr', ← htop'] at s1
  have t1 : top' ≤ r' := by rw [htop', hr']; exact max_le_resS hM1
  have t2 : M ≤ top' := by rw [htop']; exact le_max_left _ _
  have t0 : 0 < top' := by linarith
  have ht1 : 1 ≤ top' := hM1.trans t2
  have hr'0 : 0 < r' := by linarith
  have hr'1 : 1 ≤ r' := ht1.trans t1
  have hr'M : M ≤ r' := t2.trans t1
  have htx : top' ≤ x / 2 := by rw [htop']; exact max_le n1 n2
  have hr'x : r' ≤ x := by
    rw [hr']
    rcases le_or_gt x' M with h1 | h1
    · rw [resS_le h1]; linarith
    · rw [resS_gt h1]; exact n3 h1
  have hx2 : x ≤ x ^ 2 := le_self_pow₀ hx1 two_ne_zero
  have hx23 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have hr₁0 : 0 < x ^ 2 := by positivity
  have hρ0 : 0 < x ^ 3 := by positivity
  have hrle : r' ≤ x ^ 2 := hr'x.trans hx2
  have hrr : C * r' < c * x ^ 2 := by
    calc C * r' ≤ C * x := by gcongr
      _ < (x * c) * x := mul_lt_mul_of_pos_right hxC hx0
      _ = _ := by ring
  have hrρ : C * x ^ 2 < c * x ^ 3 := by
    calc C * x ^ 2 < (x * c) * x ^ 2 := mul_lt_mul_of_pos_right hxC hr₁0
      _ = _ := by ring
  have hx'top : x' ≤ top' := by rw [htop']; exact le_max_right _ _
  have hexp1 : C₃ * x ^ 3 ≤ Real.exp (r' ^ (1 / 100 : ℝ)) := hXx'.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow (by linarith) (hx'top.trans t1) (by norm_num)))
  have hexp2 : x ^ 3 ≤ Real.exp (r' ^ (1 / 40 : ℝ)) :=
    (le_mul_of_one_le_left hρ0.le hC₃1).trans (hexp1.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hr'1 (by norm_num))))
  have hexp3 : x ^ 3 ≤ Real.exp ((x ^ 2) ^ (1 / 40 : ℝ)) := hexp2.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow hr'0.le hrle (by norm_num)))
  -- the cells
  have two : ∀ y : ℝ, 0 ≤ y → Real.exp (y ^ (1 / 100 : ℝ)) ≤ Real.exp (2 * y ^ (1 / 100 : ℝ)) := fun y hy => Real.exp_le_exp.2 (by linarith [Real.rpow_nonneg hy (1 / 100 : ℝ)])
  have k1 : IsCell r' (splitReg C₃ (x ^ 3) I) := hball'.isCell (hexp1.trans (two _ hr'0.le))
  have k2 : IsCell (x ^ 2) (splitReg C₃ (x ^ 3) I) := Virial.cell_mono k1 hr'0.le hrle
  have k3 : IsCell (x ^ 2) B := hB.isCell ((hXx.trans (Real.exp_le_exp.2 (Real.rpow_le_rpow hx0.le hx2 (by norm_num)))).trans (two _ hr₁0.le))
  have k4 : IsCell M R.reg := hRball.isCell (two _ hM0.le)
  -- the states
  have hG := Virial.Gf_ge_one hFx.log
  have hG' := Virial.Gf_ge_one hF'.log
  have hu2 : IsState Em 1 r' (P.Y / 2) 4 (splitReg C₃ (x ^ 3) I) u := by
    rw [hr']
    rcases le_or_gt x' M with h1 | h1
    · rw [resS_le h1]; exact hu.1 h1
    · rw [resS_gt h1]
      refine Virial.state_weaken (hu.2 h1) ?_ (div_le_self (by linarith) hG') (div_le_self (by norm_num) hG')
      have := pow_le_pow_right₀ hx'1 (show 2 ≤ 3 by norm_num)
      gcongr
  have hv2 : IsState Em 1 (x ^ 2) (P.Y / 2) 4 B v := Virial.state_weaken hv1 (by gcongr) (div_le_self (by linarith) hG) (div_le_self (by norm_num) hG)
  have hun : ‖u‖ ≤ 4 := hu2.norm
  have hvn : ‖v‖ ≤ 4 := hv2.norm
  have hη : 1 / (3 * Real.log x) ≤ 1 := by have := hFx.log; rw [div_le_one (by positivity)]; linarith
  set A := 𝒞.op (x ^ 3) B (Z.splitSym (x ^ 3) I) with hA
  have hAn : ‖A v‖ ≤ 8 := (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hnorm1.trans (by linarith : _ ≤ (2 : ℝ))) hvn (norm_nonneg _) zero_le_two).trans (by norm_num))
  -- the functions
  have f1 : LF P.m P.Y K c r' 1 (mixL Z P.m P.Y r' I.split) := hK _ _ _ hr'0 le_rfl
  have f2 : LF P.m P.Y K c r' 1 (mixL Z P.m P.Y (x ^ 2) I.split) := hK _ _ _ hr'0 hrle
  have f3 : LF P.m P.Y K c (x ^ 2) 1 (mixL Z P.m P.Y (x ^ 2) I.split) := hK _ _ _ hr₁0 le_rfl
  have hr₁M : M ≤ x ^ 2 := hr'M.trans hrle
  -- (b) the resolution
  have s2 := hmono r' (by linarith) I.split (splitReg C₃ (x ^ 3) I) u 1 1 _ _ f1 f2 (fun w n o l _ _ => mixG_mono hF hr'0 hr₁0 hrr o l) k1 hu2
  -- (c) the scale
  have s3 := (abs_le.1 (hscale r' (by linarith) (x ^ 2) I.split (splitReg C₃ (x ^ 3) I) u 1 _ hrle (hx23.trans hexp2) f3 k1 hu2)).1
  -- (d) the vector after the cut
  have n1' := hnorm (x ^ 2) (by linarith) I.split (splitReg C₃ (x ^ 3) I) 1 _ f3 k2
  have s4 := (abs_le.1 (qf_diff (𝒞.op (x ^ 2) (splitReg C₃ (x ^ 3) I) (dl I.split (mixL Z P.m P.Y (x ^ 2) I.split))) (A v) u)).1
  have s4' : ‖𝒞.op (x ^ 2) (splitReg C₃ (x ^ 3) I) (dl I.split (mixL Z P.m P.Y (x ^ 2) I.split))‖ * (‖A v‖ + ‖u‖) * ‖A v - u‖ ≤ 3 * Dn * D₁ * (1 / x ^ 3) := by
    calc _ ≤ (Dn * 1) * (8 + 4) * (D₁ / 4 / x ^ 3) := by gcongr
      _ = _ := by ring
  -- (e) the cut
  have s5 := (abs_le.1 (hval (x ^ 2) (by linarith) (x ^ 3) 1 I _ (mixL Z P.m P.Y (x ^ 2) I) B v (P.Y / 2) 4 hx23 hexp3 f3 (fun w y n o t l h0 => mixG_split hF hρ0 hr₁0 hrρ h0) k3 k2 (by linarith) hv2 (hAn.trans (by norm_num)))).2
  -- (f) the vector after the tower
  have n2' := hnorm M (by linarith) R.J R.reg 1 _ (hK R.J M M hM0 le_rfl) k4
  have hRv : ∀ z : T.Fam I.split, ‖R.map z‖ ≤ 2 * ‖z‖ := fun z => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hRn (norm_nonneg _))
  have s6 := (abs_le.1 (qf_diff (𝒞.op M R.reg (dl R.J (mixL Z P.m P.Y M R.J))) (R.map (A v)) (R.map u))).2
  have s6' : ‖𝒞.op M R.reg (dl R.J (mixL Z P.m P.Y M R.J))‖ * (‖R.map (A v)‖ + ‖R.map u‖) * ‖R.map (A v) - R.map u‖ ≤ 12 * Dn * D₁ * (1 / x ^ 3) := by
    have e1 : ‖R.map (A v)‖ ≤ 16 := (hRv _).trans (by linarith)
    have e2 : ‖R.map u‖ ≤ 8 := (hRv _).trans (by linarith)
    have e3 : ‖R.map (A v) - R.map u‖ ≤ 2 * (D₁ / 4 / x ^ 3) := by
      rw [← map_sub]
      exact (hRv _).trans (by gcongr)
    calc _ ≤ (Dn * 1) * (16 + 8) * (2 * (D₁ / 4 / x ^ 3)) := by gcongr
      _ = _ := by ring
  -- the small terms
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = top' ^ (-(P.δ / 4)) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact Real.rpow_nonneg t0.le _
  have ztop : 1 / top' ≤ τ := by
    rw [hτ, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have z1 : r' ^ (-(P.δ / 2)) ≤ τ := by
    rw [hτ]
    exact (Real.rpow_le_rpow_of_nonpos t0 t1 (by linarith)).trans (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
  have z2 : 1 / r' ≤ τ := (one_div_le_one_div_of_le t0 t1).trans ztop
  have htopx : top' ≤ x := by linarith
  have z3 : 1 / x ^ 3 ≤ τ := (one_div_le_one_div_of_le t0 (htopx.trans (hx2.trans hx23))).trans ztop
  have z4 : (x ^ 2) ^ (-(1 / 2) : ℝ) ≤ τ := by
    have e1 : (x ^ 2) ^ (-(1 / 2) : ℝ) = 1 / x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, show ((2 : ℕ) : ℝ) * (-(1 / 2)) = -1 by norm_num, Real.rpow_neg_one, one_div]
    rw [e1]
    exact (one_div_le_one_div_of_le t0 htopx).trans ztop
  have z5 : x ^ (-(P.δ / 4)) ≤ (2 : ℝ) ^ (-(P.δ / 4)) * τ := by
    rw [hτ, ← Real.mul_rpow zero_le_two t0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have w1 : Dm * (1 + 1) * r' ^ (-(P.δ / 2)) ≤ 2 * Dm * τ := by
    calc _ ≤ Dm * (1 + 1) * τ := by gcongr
      _ = _ := by ring
  have w2 : Ds * 1 / r' ≤ Ds * τ := by
    calc Ds * 1 / r' = Ds * (1 / r') := by ring
      _ ≤ _ := by gcongr
  have w3 : Cc * 1 * (x ^ 2) ^ (-(1 / 2) : ℝ) * 4 ^ 2 ≤ 16 * Cc * τ := by
    calc _ ≤ Cc * 1 * τ * 4 ^ 2 := by gcongr
      _ = _ := by ring
  have w4 : 3 * Dn * D₁ * (1 / x ^ 3) + 12 * Dn * D₁ * (1 / x ^ 3) ≤ 15 * Dn * D₁ * τ := by
    calc _ = 15 * Dn * D₁ * (1 / x ^ 3) := by ring
      _ ≤ _ := by gcongr
  have w5 : (2 * Dm + Ds + 16 * Cc + 15 * Dn * D₁) * τ ≤ D * (τ - x ^ (-(P.δ / 4))) := by
    calc _ = D * (τ - (2 : ℝ) ^ (-(P.δ / 4)) * τ) := by rw [← hDg]; ring
      _ ≤ _ := by gcongr
  have w6 : (2 * Dm + Ds + 16 * Cc + 15 * Dn * D₁) * τ = 2 * Dm * τ + Ds * τ + 16 * Cc * τ + 15 * Dn * D₁ * τ := by ring
  -- the sum
  rw [← hτ] at s1
  have w7 : D * (3 * M ^ (-(P.δ / 4)) - x ^ (-(P.δ / 4))) = D * (3 * M ^ (-(P.δ / 4)) - τ) + D * (τ - x ^ (-(P.δ / 4))) := by ring
  rw [w7]
  unfold mixT mixQ at s1 ⊢
  linarith

/-- **The weight of the clusters that join factors** changes little over a tower. -/
theorem mix_tower (h : CutFits Z P c C) {C₃ : ℝ} (hC₃ : C + 3 ≤ C₃) : ∃ D L₀ : ℝ, 0 ≤ D ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (k n : ℕ) (X : ℝ) (I : Idx) (B : Reg I), nextScale L X ≤ 2 ^ n * (2 ^ k * L) → Virial.Ball X B →
    ∀ v : T.Fam I, Virial.TS Em P L (2 ^ k * L) X B v →
      mixT 𝒞 Z (2 ^ k * L) (Virial.tw 𝒞 Z C₃ L (2 ^ k * L) n X B) v ≤
        mixQ 𝒞 Z (resS (2 ^ k * L) (nextScale L X)) (resS (2 ^ k * L) (nextScale L X)) B v + D * (3 * (2 ^ k * L) ^ (-(P.δ / 4)) - (max (2 ^ k * L) (nextScale L X)) ^ (-(P.δ / 4))) := by
  have hF := h.farH
  have hc := h.c_pos
  have hs : P.ε₀ ≤ c := by linarith [P.ε₀_small, h.sep, P.ε₀_pos]
  have hδ := P.δ_pos
  have hC0 : 0 < C := by linarith [h.C_ge]
  have hC₃1 : 1 ≤ C₃ := by linarith [h.C_ge]
  obtain ⟨K, hK⟩ := exists_mix_LF hF
  obtain ⟨r, hr, D₁, L₁, hD₁, hL₁, hcut⟩ := Virial.exists_cutConst 𝒞 h C₃ hC₃
  obtain ⟨L₂, hL₂, hfac⟩ := Virial.ev_all (Virial.ev_facts C₃ D₁ P.δ_pos hr)
  obtain ⟨Dn, L₃, hDn, hL₃, hnorm⟩ := exists_norm 𝒞 K hs
  obtain ⟨Dm, L₄, hDm, hL₄, hmono⟩ := exists_mono 𝒞 K hs 1 one_pos
  obtain ⟨Ds, L₅, hDs, hL₅, hscale⟩ := exists_scale 𝒞 K hs 1 one_pos
  obtain ⟨Cc, L₆, hCc, hL₆, hval⟩ := cut_value 𝒞 hF h.sep C₃ hC₃ K hs 1 one_pos
  -- the constant of the errors
  have hg : (2 : ℝ) ^ (-(P.δ / 4)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hg' : 0 < 1 - (2 : ℝ) ^ (-(P.δ / 4)) := by linarith
  obtain ⟨D, hDdef⟩ : ∃ D, D = (2 * Dm + Ds + 16 * Cc + 15 * Dn * D₁) / (1 - (2 : ℝ) ^ (-(P.δ / 4))) := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDdef]; exact div_nonneg (by positivity) hg'.le
  have hDg : D * (1 - (2 : ℝ) ^ (-(P.δ / 4))) = 2 * Dm + Ds + 16 * Cc + 15 * Dn * D₁ := by rw [hDdef]; exact div_mul_cancel₀ _ hg'.ne'
  have hCc0 : 0 < C / c := by positivity
  obtain ⟨L₀, hL₀⟩ : ∃ L₀, L₀ = L₁ + L₂ + L₃ + L₄ + L₅ + L₆ + (C / c + 1) := ⟨_, rfl⟩
  have hcut0 : Virial.CutConst 𝒞 Z C₃ D₁ r L₀ := hcut.mono (by linarith)
  have hfac0 : ∀ x ≥ L₀, Virial.ScaleFacts C₃ D₁ P.δ r x := fun x hx => hfac x (by linarith)
  have hmc : MixConst 𝒞 Z c C₃ K Dn Dm Ds Cc L₀ :=
    ⟨hK, hDn, hDm, hDs, hCc, fun L hL => hnorm L (by linarith), fun L hL => hmono L (by linarith), fun L hL => hscale L (by linarith), fun L hL => hval L (by linarith)⟩
  have hL₀1 : 1 ≤ L₀ := by linarith
  refine ⟨D, L₀, hD, hL₀1, fun L hL k n => ?_⟩
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hLM : L ≤ 2 ^ k * L := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
  have hM1 : 1 ≤ 2 ^ k * L := hL1.trans hLM
  have hMp : 0 ≤ (2 ^ k * L) ^ (-(P.δ / 4)) := Real.rpow_nonneg (by linarith) _
  -- no cut any more
  have base : ∀ (n : ℕ) (X : ℝ) (I : Idx) (B : Reg I), nextScale L X ≤ 2 ^ k * L → ∀ v : T.Fam I, mixT 𝒞 Z (2 ^ k * L) (Virial.tw 𝒞 Z C₃ L (2 ^ k * L) n X B) v ≤
      mixQ 𝒞 Z (resS (2 ^ k * L) (nextScale L X)) (resS (2 ^ k * L) (nextScale L X)) B v + D * (3 * (2 ^ k * L) ^ (-(P.δ / 4)) - (max (2 ^ k * L) (nextScale L X)) ^ (-(P.δ / 4))) := fun n X I B hn v => by
    rw [Virial.tw_nil 𝒞 hn, resS_le hn, max_eq_left hn]
    exact le_add_of_nonneg_right (mul_nonneg hD (by linarith))
  induction n with
  | zero => exact fun X I B hn _ v _ => base 0 X I B (by simpa using hn) v
  | succ n ih =>
    intro X I B hn hB v hv
    rcases le_or_gt (nextScale L X) (2 ^ k * L) with hk | hk
    · exact base (n + 1) X I B hk v
    have hxL := Virial.le_nextScale hL1 X
    have hFx := hfac0 _ (hL.trans hxL)
    have hF' := hfac0 _ (hL.trans (Virial.le_nextScale hL1 (C₃ * nextScale L X ^ 3)))
    obtain ⟨n1, n2, n3⟩ := Virial.next_facts hL1 hFx hk
    obtain ⟨u, hu, huA⟩ := Virial.step_state 𝒞 hcut0 hL₀1 hfac0 hL hB hk hv
    have hn' : nextScale L (C₃ * nextScale L X ^ 3) ≤ 2 ^ n * (2 ^ k * L) := by rw [pow_succ] at hn; linarith
    have hball' := Virial.ball_splitReg C₃ (nextScale L X ^ 3) I
    have hXx : ∀ X : ℝ, X ≤ Real.exp (nextScale L X ^ (1 / 100 : ℝ)) := fun X => by
      obtain ⟨j, hj, hj', -⟩ := Virial.nextScale_spec hL1 X
      rwa [← hj] at hj'
    have hxC : C < nextScale L X * c := by rw [← div_lt_iff₀ hc]; linarith
    rw [Virial.tw_cons 𝒞 hk, resS_gt hk, max_eq_right hk.le]
    exact mix_step 𝒞 h hC₃1 hmc hD₁ hD hDg hM1 (hL.trans hLM) hxC hFx hF' n1 n2 n3 (hXx X) (hXx _) hB _ (Virial.tower_facts (Em := Em) 𝒞 hD₁ hcut0 hL₀1 hfac0 hL k n _ _ _ hn' hball').ball
      (tw_norm 𝒞 hcut0 hL₀1 hfac0 hL k n _ _ _ hn' hball').1 (Virial.step_norm 𝒞 hcut0 hL₀1 hfac0 hL hB) (hv.2 hk) hu huA (ih _ _ _ hn' hball' u hu)

end

end Kin

end IsingCompleteness.Fin6
