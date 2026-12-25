-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialState
public import IsingCompleteness.Calculus.SpecialFourier

/-!
# One name

On a smooth vector in small balls the quantization of `F(l) ∫ h(a) e^{i phase(l, σ a)} da` is the mean `∫ h(a) U(t_a) da` of translations, if the quantization of `F` alone is the identity.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- Translations in every factor. -/
noncomputable def UN (T : ScalingLimit S) {ι : Type} [Fintype ι] (t : ι → Vec3) : T.HH ι →L[ℂ] T.HH ι := HT.map fun i => T.U (t i)

section trans
variable {ν ι : Type} [Fintype ν] [Fintype ι]

lemma UN_norm (t : ι → Vec3) (y : T.HH ι) : ‖UN T t y‖ = ‖y‖ := HT.norm_map_of_isometry _ (fun i => T.U_norm (t i)) y

lemma UN_add (t t' : ι → Vec3) (y : T.HH ι) : UN T (t + t') y = UN T t (UN T t' y) := by
  have h : UN T (t + t') = (UN T t).comp (UN T t') := by
    unfold UN
    rw [HT.map_comp]
    congr 1; funext i; ext v
    exact T.U_add (t i) (t' i) v
  exact congrArg (fun A => A y) h

lemma UN_continuous {X : Type} [TopologicalSpace X] {t : X → ι → Vec3} (ht : Continuous t) (y : T.HH ι) : Continuous fun a => UN T (t a) y :=
  HT.continuous_map_apply (fun i (a : X) => T.U (t a i)) 1 (fun i a => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [T.U_norm, one_mul])
    (fun i v => (T.U_cont v).comp ((continuous_apply i).comp ht)) y

lemma rix_UN (e : ν ≃ ι) (t : ι → Vec3) (y : T.HH ι) : rix T e (UN T t y) = UN T (fun j => t (e j)) (rix T e y) := rix_map e _ y

lemma rix_expoN (e : ν ≃ ι) (z : ι → Plane) (L : ℝ) (c : ν → Mv) (y : T.HH ι) : T.expoN (fun j => z (e j)) L c (rix T e y) = rix T e (T.expoN z L (fun i => c (e.symm i)) y) := by
  unfold ScalingLimit.expoN
  rw [rix_map]
  congr 2; funext j
  change T.expo (z (e j)) L (c j) = T.expo (z (e j)) L (c (e.symm (e j)))
  rw [e.symm_apply_apply]

end trans

/-- **The exponentials in all factors** are close to translations. -/
lemma expoN_diff (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C : ℝ, 0 < C ∧ ∀ (ν ι : Type) [Fintype ν] [Fintype ι] (e : ν ≃ ι) (z : ι → Plane) (r q ε : ℝ) (y : T.HH ι), Smooth Em z r q ε y → 1 ≤ r → ∀ L ≥ 1, ∀ (c : ν → Mv) (b t : ℝ),
    0 ≤ b → 0 ≤ t → (∀ j, ‖(c j).2‖ ≤ b) → (∀ j, ‖(c j).1‖ ≤ t) →
      ‖T.expoN (fun j => z (e j)) L c (rix T e y) - UN T (fun j => (c j).1) (rix T e y)‖ ≤ Fintype.card ι * (C * (q * (b * (r + t) / L) + ε)) := by
  obtain ⟨C, hC, h⟩ := expo_diff Em hIn hω
  refine ⟨C, hC, fun ν ι _ _ e z r q ε y hy hr L hL c b t hb ht h1 h2 => ?_⟩
  have hq := hy.q_nonneg
  have e1 : UN T (fun j => (c j).1) (rix T e y) = rix T e (UN T (fun i => (c (e.symm i)).1) y) := by
    rw [rix_UN]; congr 2; funext j; rw [e.symm_apply_apply]
  rw [rix_expoN, e1, ← map_sub, LinearIsometryEquiv.norm_map]
  have hcon : ∀ X : T.H →L[ℂ] T.H, (∀ v, ‖X v‖ = ‖v‖) → ‖X‖ ≤ 1 := fun X hX => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [hX, one_mul]
  refine (tele (fun i => hcon _ (T.expo_norm _ _ _)) (fun i => hcon _ (T.U_norm _)) y).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  refine (h ι z r q ε y hy hr L hL i (c (e.symm i))).trans ?_
  have a1 := h1 (e.symm i)
  have a2 := h2 (e.symm i)
  have hL0 : 0 < L := by linarith
  gcongr

/-- **The ordered products in all factors** are close to translations. -/
lemma small_diffN (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (z : ι → Plane) (r q ε ϱ : ℝ) (y : T.HH ι), Smooth Em z r q ε y → 1 ≤ r → 1 ≤ ϱ → ∀ L ≥ 1, (∀ i, ‖z i‖ ≤ ϱ * L) → ∀ (a : ι → Mv),
    ‖T.smallMotion L a y - UN T (fun i => shp (z i) L (a i)) y‖ ≤ Fintype.card ι * (C * (q * ((1 + ‖a‖) ^ 4 * (r + ϱ ^ 2) / L) + ε)) := by
  obtain ⟨C, hC, h⟩ := small_diff Em hIn hω
  refine ⟨C, hC, fun ι _ z r q ε ϱ y hy hr hϱ L hL hz a => ?_⟩
  have hq := hy.q_nonneg
  have hcon : ∀ X : T.H →L[ℂ] T.H, (∀ v, ‖X v‖ = ‖v‖) → ‖X‖ ≤ 1 := fun X hX => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [hX, one_mul]
  refine (tele (A := fun i => small1 T L (a i)) (B := fun i => T.U (shp (z i) L (a i))) (fun i => hcon _ (small1_norm L (a i))) (fun i => hcon _ (T.U_norm _)) y).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
  refine (h ι z r q ε ϱ y hy hr hϱ L hL i (hz i) (a i)).trans ?_
  have hL0 : 0 < L := by linarith
  have := norm_le_pi_norm a i
  gcongr

lemma shp_norm {z : Plane} {ϱ L : ℝ} (hL : 0 < L) (hz : ‖z‖ ≤ ϱ * L) (hϱ : 1 ≤ ϱ) (a : Mv) : ‖shp z L a‖ ≤ 3 * ϱ * ‖a‖ := by
  have ha := norm_nonneg a
  have b1 : |a.2.1| ≤ ‖a‖ := (norm_fst_le a.2).trans (norm_snd_le a)
  have b2 : |a.2.2| ≤ ‖a‖ := (norm_snd_le a.2).trans (norm_snd_le a)
  have z1 : |z.1| ≤ ϱ * L := (norm_fst_le _).trans hz
  have z2 : |z.2| ≤ ϱ * L := (norm_snd_le _).trans hz
  have c1 : |a.1.1| ≤ ‖a‖ := (norm_fst_le a.1).trans (norm_fst_le a)
  have c2 : |a.1.2.1| ≤ ‖a‖ := ((norm_fst_le a.1.2).trans (norm_snd_le a.1)).trans (norm_fst_le a)
  have c3 : |a.1.2.2| ≤ ‖a‖ := ((norm_snd_le a.1.2).trans (norm_snd_le a.1)).trans (norm_fst_le a)
  have h1 : ‖a‖ ≤ 3 * ϱ * ‖a‖ := le_mul_of_one_le_left ha (by linarith)
  refine vec3_norm_le (c1.trans h1) (c2.trans h1) ?_
  have h2 : |(z.1 * a.2.1 + z.2 * a.2.2) / L| ≤ 2 * ϱ * ‖a‖ := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL]
    calc |z.1 * a.2.1 + z.2 * a.2.2| ≤ |z.1| * |a.2.1| + |z.2| * |a.2.2| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (ϱ * L) * ‖a‖ + (ϱ * L) * ‖a‖ := by gcongr
      _ = _ := by ring
  calc |a.1.2.2 + (z.1 * a.2.1 + z.2 * a.2.2) / L| ≤ |a.1.2.2| + |(z.1 * a.2.1 + z.2 * a.2.2) / L| := abs_add_le _ _
    _ ≤ ‖a‖ + 2 * ϱ * ‖a‖ := add_le_add c3 h2
    _ ≤ _ := by nlinarith

/-- The parameters of the clusters that belong to the parameters `a` of the factors. -/
noncomputable def sig {ν ι : Type} (e : ν ≃ ι) (z : ι → Plane) (L : ℝ) (a : ι → Mv) (j : ν) : Mv := (shp (z (e j)) L (a (e j)), (a (e j)).2)

lemma shp_continuous (z : Plane) (L : ℝ) : Continuous (shp z L) := by unfold shp; fun_prop

lemma sig_continuous {ν ι : Type} (e : ν ≃ ι) (z : ι → Plane) (L : ℝ) : Continuous (sig e z L) :=
  continuous_pi fun j => ((shp_continuous _ L).comp (continuous_apply (e j))).prodMk (continuous_snd.comp (continuous_apply (e j)))

variable {ν ι : Type} [Fintype ν] [Fintype ι]

/-- The inner means are integrable. -/
lemma inner_integrable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsAddHaarMeasure] (z : ν → Plane) (L : ℝ) {F : (ν → Pt) → ℂ} {h : X → ℂ} {σ : X → ν → Mv}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (hh : Integrable h) (hhc : Continuous h) (hσ : Continuous σ) (x : T.HH ν) : Integrable fun a => h a • ∫ a', hatF F a' • T.expoN z L (a' + σ a) x := by
  have := FiniteDimensional.proper ℝ X
  have hint : Integrable (Function.uncurry fun (a' : ν → Mv) (a : X) => (h a * hatF F (a' - σ a)) • T.expoN z L a' x) (volume.prod volume) :=
    (shift_integrable hF hs hh hhc hσ).smul_bdd ‖x‖ (((expoN_continuous z L x).comp continuous_fst).aestronglyMeasurable) (Eventually.of_forall fun p => (expoN_norm z L p.1 x).le)
  refine hint.integral_prod_right.congr (Eventually.of_forall fun a => ?_)
  change ∫ a', (h a * hatF F (a' - σ a)) • T.expoN z L a' x = h a • ∫ a', hatF F a' • T.expoN z L (a' + σ a) x
  rw [← integral_add_right_eq_self (fun a' => (h a * hatF F (a' - σ a)) • T.expoN z L a' x) (σ a), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun a' => ?_)
  beta_reduce
  rw [add_sub_cancel_right, mul_smul]

lemma hatF_symG_norm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X] [(volume : Measure X).IsAddHaarMeasure] {F : (ν → Pt) → ℂ} {h : X → ℂ} {σ : X → ν → Mv}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (hh : Integrable h) (hhc : Continuous h) (hσ : Continuous σ) : ∫ a', ‖hatF (symG F h σ) a'‖ ≤ (∫ a, ‖h a‖) * ∫ a', ‖hatF F a'‖ := by
  have := FiniteDimensional.proper ℝ X
  have hint := (shift_integrable hF hs hh hhc hσ).norm
  have h1 : ∀ a', ‖hatF (symG F h σ) a'‖ ≤ ∫ a, ‖h a * hatF F (a' - σ a)‖ := fun a' => by rw [hatF_symG hF hs hh hhc hσ]; exact norm_integral_le_integral_norm _
  refine (integral_mono (hatF_symG_integrable hF hs hh hhc hσ).norm hint.integral_prod_left h1).trans (le_of_eq ?_)
  rw [integral_integral_swap (f := fun a' a => ‖h a * hatF F (a' - σ a)‖) hint, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  simp only [norm_mul]
  rw [integral_const_mul, integral_sub_right_eq_self (fun a' => ‖hatF F a'‖) (σ a)]

set_option maxHeartbeats 1000000 in
-- several integrals of explicit bounds
/-- **One name.** `n` bounds the number of the factors. -/
theorem name_diff (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C : ℝ, 0 < C ∧ ∀ (ν ι : Type) [Fintype ν] [Fintype ι] (F : (ν → Pt) → ℂ) (h : (ι → Mv) → ℂ), ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F → Integrable h → Continuous h →
    Integrable (fun a => (1 + ‖a‖) ^ 2 * ‖h a‖) → ∀ (e : ν ≃ ι) (z : ι → Plane) (r q ε ϱ η : ℝ) (y : T.HH ι), Smooth Em z r q ε y → 1 ≤ r → 1 ≤ ϱ → ∀ L ≥ 1, (∀ i, ‖z i‖ ≤ ϱ * L) →
      ‖T.quant (fun j => z (e j)) L F (rix T e y) - rix T e y‖ ≤ η →
        ‖T.quant (fun j => z (e j)) L (symG F h (sig e z L)) (rix T e y) - rix T e (∫ a, h a • UN T (fun i => shp (z i) L (a i)) y)‖ ≤
          Fintype.card ι * C * (4 * (∫ a', (1 + ‖a'‖) ^ 2 * ‖hatF F a'‖) * (∫ a, (1 + ‖a‖) ^ 2 * ‖h a‖) * (q * ((r + ϱ ^ 2) / L)) + 2 * (∫ a', ‖hatF F a'‖) * (∫ a, ‖h a‖) * ε) + (∫ a, ‖h a‖) * η := by
  obtain ⟨C, hC, hd⟩ := expoN_diff Em hIn hω
  refine ⟨C, hC, fun ν ι _ _ F h hF hs hh hhc hh2 e z r q ε ϱ η y hy hr hϱ L hL hz hη => ?_⟩
  have hq := hy.q_nonneg
  have hε := hy.eps_nonneg
  have hL0 : 0 < L := by linarith
  set p := rix T e y with hp
  set zz : ν → Plane := fun j => z (e j) with hzz
  set g := hatF F with hg
  have hgi : Integrable g := hatF_integrable hF hs
  have hg2 : Integrable fun a' : ν → Mv => (1 + ‖a'‖) ^ 2 * ‖g a'‖ := hatF_moment hF hs 2
  set G₀ := ∫ a', ‖g a'‖ with hG₀
  set G₂ := ∫ a' : ν → Mv, (1 + ‖a'‖) ^ 2 * ‖g a'‖ with hG₂
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set E := (r + ϱ ^ 2) / L with hE
  have hE0 : 0 ≤ E := by positivity
  have hσ := sig_continuous e z L
  let A : (ι → Mv) → T.HH ν →L[ℂ] T.HH ν := fun a => UN T fun j => shp (z (e j)) L (a (e j))
  set Y := T.quant zz L F p with hY
  have hYe : Y = ∫ a', g a' • T.expoN zz L a' p := quant_apply zz L hgi p
  -- one motion
  have key : ∀ (a : ι → Mv) (a' : ν → Mv), ‖T.expoN zz L (a' + sig e z L a) p - A a (T.expoN zz L a' p)‖ ≤ n * (C * (4 * q * ((1 + ‖a'‖) ^ 2 * (1 + ‖a‖) ^ 2 * E) + 2 * ε)) := by
    intro a a'
    set s := ‖a'‖ with hs'
    set t := ‖a‖ with ht'
    have hs0 : 0 ≤ s := norm_nonneg _
    have ht0 : 0 ≤ t := norm_nonneg _
    have n1 : ∀ j, ‖(a' j).1‖ ≤ s := fun j => (norm_fst_le _).trans (norm_le_pi_norm a' j)
    have n2 : ∀ j, ‖(a' j).2‖ ≤ s := fun j => (norm_snd_le _).trans (norm_le_pi_norm a' j)
    have n3 : ∀ j, ‖(sig e z L a j).1‖ ≤ 3 * ϱ * t := fun j => (shp_norm hL0 (hz (e j)) hϱ _).trans (by have := norm_le_pi_norm a (e j); gcongr)
    have n4 : ∀ j, ‖(sig e z L a j).2‖ ≤ t := fun j => (norm_snd_le (a (e j))).trans (norm_le_pi_norm a (e j))
    have d1 := hd ν ι e z r q ε y hy hr L hL (a' + sig e z L a) (s + t) (s + 3 * ϱ * t) (by positivity) (by positivity) (fun j => (norm_add_le _ _).trans (add_le_add (n2 j) (n4 j))) fun j => (norm_add_le _ _).trans (add_le_add (n1 j) (n3 j))
    have d2 := hd ν ι e z r q ε y hy hr L hL a' s s hs0 hs0 n2 n1
    have e1 : UN T (fun j => ((a' + sig e z L a) j).1) p = A a (UN T (fun j => (a' j).1) p) := by
      change _ = UN T _ (UN T _ p)
      rw [← UN_add]; congr 2; funext j
      change (a' j).1 + shp (z (e j)) L (a (e j)) = _
      rw [add_comm]; rfl
    have hϱ2 : ϱ ≤ ϱ ^ 2 := by nlinarith
    have b1 : (s + t) * (r + (s + 3 * ϱ * t)) / L ≤ 3 * ((1 + s) ^ 2 * (1 + t) ^ 2 * E) := by
      rw [hE, mul_div_assoc', mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hL0.le
      have c1 : r + (s + 3 * ϱ * t) ≤ 3 * (r + ϱ ^ 2) * (1 + s + t) := by nlinarith [mul_nonneg (by linarith : 0 ≤ r) hs0, mul_nonneg (by linarith : 0 ≤ r) ht0, mul_nonneg (sq_nonneg ϱ) hs0, mul_nonneg (sq_nonneg ϱ) ht0]
      have c2 : (s + t) * (1 + s + t) ≤ (1 + s) ^ 2 * (1 + t) ^ 2 := by
        have c3 : 1 + s + t ≤ (1 + s) * (1 + t) := by nlinarith [mul_nonneg hs0 ht0]
        calc (s + t) * (1 + s + t) ≤ (1 + s + t) * (1 + s + t) := by gcongr; linarith
          _ ≤ ((1 + s) * (1 + t)) * ((1 + s) * (1 + t)) := by gcongr
          _ = _ := by ring
      calc (s + t) * (r + (s + 3 * ϱ * t)) ≤ (s + t) * (3 * (r + ϱ ^ 2) * (1 + s + t)) := by gcongr
        _ = 3 * ((s + t) * (1 + s + t) * (r + ϱ ^ 2)) := by ring
        _ ≤ 3 * ((1 + s) ^ 2 * (1 + t) ^ 2 * (r + ϱ ^ 2)) := by gcongr
    have b2 : s * (r + s) / L ≤ (1 + s) ^ 2 * (1 + t) ^ 2 * E := by
      rw [hE, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hL0.le
      have c1 : s * (r + s) ≤ (1 + s) ^ 2 * (r + ϱ ^ 2) := by nlinarith [mul_nonneg (by linarith : 0 ≤ r) hs0, sq_nonneg s, mul_nonneg (sq_nonneg ϱ) hs0, mul_nonneg (sq_nonneg ϱ) (sq_nonneg s), mul_nonneg (by linarith : 0 ≤ r) (sq_nonneg s)]
      have c2 : (1 : ℝ) ≤ (1 + t) ^ 2 := one_le_pow₀ (by linarith)
      calc s * (r + s) ≤ (1 + s) ^ 2 * (r + ϱ ^ 2) * 1 := by rw [mul_one]; exact c1
        _ ≤ (1 + s) ^ 2 * (r + ϱ ^ 2) * (1 + t) ^ 2 := by gcongr
        _ = _ := by ring
    calc _ = ‖(T.expoN zz L (a' + sig e z L a) p - UN T (fun j => ((a' + sig e z L a) j).1) p) - A a (T.expoN zz L a' p - UN T (fun j => (a' j).1) p)‖ := by rw [map_sub, e1]; congr 1; abel
      _ ≤ n * (C * (q * ((s + t) * (r + (s + 3 * ϱ * t)) / L) + ε)) + n * (C * (q * (s * (r + s) / L) + ε)) := (norm_sub_le _ _).trans (add_le_add d1 (by rw [UN_norm]; exact d2))
      _ ≤ n * (C * (q * (3 * ((1 + s) ^ 2 * (1 + t) ^ 2 * E)) + ε)) + n * (C * (q * ((1 + s) ^ 2 * (1 + t) ^ 2 * E) + ε)) := by gcongr
      _ = _ := by ring
  -- the inner means
  have hX : ∀ a : ι → Mv, ‖(∫ a', g a' • T.expoN zz L (a' + sig e z L a) p) - A a p‖ ≤ n * C * (4 * G₂ * (q * E) * (1 + ‖a‖) ^ 2 + 2 * G₀ * ε) + η := by
    intro a
    have i1 : Integrable fun a' => g a' • T.expoN zz L (a' + sig e z L a) p :=
      hgi.smul_bdd ‖p‖ ((expoN_continuous zz L p).comp (continuous_id.add continuous_const)).aestronglyMeasurable (Eventually.of_forall fun a' => (expoN_norm zz L _ p).le)
    have i2 : Integrable fun a' => g a' • T.expoN zz L a' p := expoN_integrable zz L hgi p
    have i3 : Integrable fun a' => A a (g a' • T.expoN zz L a' p) := (A a).integrable_comp i2
    have e2 : A a Y = ∫ a', A a (g a' • T.expoN zz L a' p) := by rw [hYe, ContinuousLinearMap.integral_comp_comm _ i2]
    have b1 : ‖(∫ a', g a' • T.expoN zz L (a' + sig e z L a) p) - A a Y‖ ≤ n * C * (4 * G₂ * (q * E) * (1 + ‖a‖) ^ 2 + 2 * G₀ * ε) := by
      rw [e2, ← integral_sub i1 i3]
      have i4 : Integrable fun a' : ν → Mv => n * C * (4 * (q * E) * (1 + ‖a‖) ^ 2) * ((1 + ‖a'‖) ^ 2 * ‖g a'‖) + n * C * (2 * ε) * ‖g a'‖ := (hg2.const_mul _).add (hgi.norm.const_mul _)
      refine (norm_integral_le_of_norm_le i4 (Eventually.of_forall fun a' => ?_)).trans (le_of_eq ?_)
      · rw [map_smul, ← smul_sub, norm_smul]
        calc ‖g a'‖ * _ ≤ ‖g a'‖ * (n * (C * (4 * q * ((1 + ‖a'‖) ^ 2 * (1 + ‖a‖) ^ 2 * E) + 2 * ε))) := mul_le_mul_of_nonneg_left (key a a') (norm_nonneg _)
          _ = _ := by ring
      · rw [integral_add (hg2.const_mul _) (hgi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    calc _ = ‖((∫ a', g a' • T.expoN zz L (a' + sig e z L a) p) - A a Y) + A a (Y - p)‖ := by rw [map_sub]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add b1 (by rw [UN_norm]; exact hη))
  -- the outer mean
  have hAc : Continuous fun a => A a p := UN_continuous (continuous_pi fun j => (shp_continuous _ L).comp (continuous_apply (e j))) p
  have j1 := inner_integrable (T := T) zz L hF hs hh hhc hσ p
  have j2 : Integrable fun a => h a • A a p := hh.smul_bdd ‖p‖ hAc.aestronglyMeasurable (Eventually.of_forall fun a => (UN_norm _ p).le)
  have hBc : Continuous fun a : ι → Mv => UN T (fun i => shp (z i) L (a i)) y := UN_continuous (continuous_pi fun i => (shp_continuous _ L).comp (continuous_apply i)) y
  have j3 : Integrable fun a : ι → Mv => h a • UN T (fun i => shp (z i) L (a i)) y := hh.smul_bdd ‖y‖ hBc.aestronglyMeasurable (Eventually.of_forall fun a => (UN_norm _ y).le)
  have e3 : rix T e (∫ a, h a • UN T (fun i => shp (z i) L (a i)) y) = ∫ a, h a • A a p := by
    have := ContinuousLinearMap.integral_comp_comm ((rix T e).toLinearIsometry.toContinuousLinearMap) j3
    refine this.symm.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
    change rix T e (h a • UN T (fun i => shp (z i) L (a i)) y) = h a • A a p
    rw [map_smul, rix_UN]
  rw [quant_symG zz L hF hs hh hhc hσ p, e3, ← integral_sub j1 j2]
  have j4 : Integrable fun a : ι → Mv => n * C * (4 * G₂ * (q * E)) * ((1 + ‖a‖) ^ 2 * ‖h a‖) + (n * C * (2 * G₀ * ε) + η) * ‖h a‖ := (hh2.const_mul _).add (hh.norm.const_mul _)
  refine (norm_integral_le_of_norm_le j4 (Eventually.of_forall fun a => ?_)).trans (le_of_eq ?_)
  · rw [← smul_sub, norm_smul]
    calc ‖h a‖ * _ ≤ ‖h a‖ * (n * C * (4 * G₂ * (q * E) * (1 + ‖a‖) ^ 2 + 2 * G₀ * ε) + η) := mul_le_mul_of_nonneg_left (hX a) (norm_nonneg _)
      _ = _ := by ring
  · rw [integral_add (hh2.const_mul _) (hh.norm.const_mul _), integral_const_mul, integral_const_mul]; ring

end

end IsingCompleteness.Spc
