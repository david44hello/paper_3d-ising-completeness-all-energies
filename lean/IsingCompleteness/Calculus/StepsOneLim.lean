-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.StepsOneRead

/-!
# Quantized functions at large scales

For a fixed function `F` and a fixed vector the operator of `F(E, p, (K - z H) / L)` tends for `L → ∞` to an integral of translations, `Zf F`. For a product of a cutoff `g` and of the transform `Gf h m` of a density `h` of translations, `Zf (g · Gf h m) = ∫ h(a) U(a) Zf g da`.
There is no error here: these identities are the reason why the operators of functions of the total energies and momenta are given by the translations up to negligible errors, and not only up to `L^{-1/2}`.
-/

@[expose] public section

namespace IsingCompleteness
namespace StepsOne
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter LimB Steps

/-! ### Diagonal matrices of functions -/

section diag
variable {W : Type} {n : ℕ}

open Classical in
/-- The diagonal matrix of the functions `f w`. -/
noncomputable def dg (f : W → (Fin n → Pt) → ℂ) (w w' : W) : (Fin n → Pt) → ℂ := if w = w' then f w else 0

theorem dg_self (f : W → (Fin n → Pt) → ℂ) (w : W) : dg f w w = f w := ite_eq_left rfl

theorem dg_ne (f : W → (Fin n → Pt) → ℂ) {w w' : W} (h : w ≠ w') : dg f w w' = 0 := ite_eq_right h

theorem deriv_zero (N : ℕ) (l : Fin n → Pt) : ‖iteratedFDeriv ℝ N (0 : (Fin n → Pt) → ℂ) l‖ = 0 := by
  change ‖iteratedFDeriv ℝ N (fun _ => (0 : ℂ)) l‖ = 0
  simp

theorem dg_isBlk {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} (z : W → Fin n → Plane) {f : W → (Fin n → Pt) → ℂ} (hL : 0 < L) (hA : 0 ≤ A) (hK : ∀ N, 0 ≤ K N) (hs : ∀ w, ContDiff ℝ (⊤ : ℕ∞) (f w))
    (hsupp : ∀ w l, f w l ≠ 0 → Room P.m P.Y (1 / 6) l ∧ ∀ i, ‖(l i).2.2‖ ≤ K 0) (hd : ∀ N w l, ‖iteratedFDeriv ℝ N (f w) l‖ ≤ K N * A * L ^ (P.δ * N)) : IsBlk P K L A z z (dg f) := by
  classical
  have hB : ∀ N : ℕ, 0 ≤ K N * A * L ^ (P.δ * N) := fun N => by have := hK N; positivity
  refine ⟨hL, hA, fun w w' h => ?_, fun w w' => ?_, fun w w' l h => ?_, fun N w l s => ?_, fun N w' l s => ?_⟩
  · by_contra hc; exact h (dg_ne f fun e => hc (by rw [e]))
  · by_cases h : w = w'
    · subst h; rw [dg_self]; exact hs w
    · rw [dg_ne f h]; exact contDiff_const
  · by_cases e : w = w'
    · subst e; rw [dg_self] at h; exact hsupp w l h
    · rw [dg_ne f e] at h; exact absurd rfl h
  · by_cases hw : w ∈ s
    · rw [Finset.sum_eq_single_of_mem w hw fun w' _ h => by rw [dg_ne f h.symm, deriv_zero], dg_self]; exact hd N w l
    · refine (le_of_eq (Finset.sum_eq_zero fun w' h => ?_)).trans (hB N)
      have e : w ≠ w' := fun e => hw (by rw [e]; exact h)
      rw [dg_ne f e, deriv_zero]
  · by_cases hw : w' ∈ s
    · rw [Finset.sum_eq_single_of_mem w' hw fun w _ h => by rw [dg_ne f h, deriv_zero], dg_self]; exact hd N w' l
    · refine (le_of_eq (Finset.sum_eq_zero fun w h => ?_)).trans (hB N)
      have e : w ≠ w' := fun e => hw (by rw [← e]; exact h)
      rw [dg_ne f e, deriv_zero]

/-- The operator of a diagonal matrix acts in every member. -/
theorem blk_diag {S : ScalingSequence} {T : ScalingLimit S} {P : CalcParam} {K : ℕ → ℝ} {L A : ℝ} {z : W → Fin n → Plane} {F : W → W → (Fin n → Pt) → ℂ} (hL : 1 ≤ L) (hF : IsBlk P K L A z z F) (h0 : ∀ w w', w ≠ w' → F w w' = 0)
    (v : T.Fam (Idx.pts W n)) (w : W) : (blkOp T z L F v) w = T.quant (z w) L (F w w) (v w) := by
  obtain ⟨C, hC⟩ := blk_apply (T := T) (P := P) K n
  rw [((hC L hL W W n z z F A le_rfl hF).2 v w).2.1]
  refine tsum_eq_single w fun w' h => ?_
  rw [h0 w' w h]
  have h1 := quant_zero T (z w') L
  exact congrArg (fun B : T.HH (Fin n) →L[ℂ] T.HH (Fin n) => B (v w')) h1

/-- Finitely many smooth functions of compact support have common bounds. -/
theorem dom {J : Type} [Finite J] (f : J → (Fin n → Pt) → ℂ) (hs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (hc : ∀ j, HasCompactSupport (f j)) : ∃ K : ℕ → ℝ, (∀ N, 0 ≤ K N) ∧ ∀ N j l, ‖iteratedFDeriv ℝ N (f j) l‖ ≤ K N := by
  have h : ∀ (N : ℕ) (j : J), ∃ G : ℝ, 0 ≤ G ∧ ∀ l, ‖iteratedFDeriv ℝ N (f j) l‖ ≤ G := fun N j => by
    obtain ⟨G, hG⟩ := ((hc j).iteratedFDeriv (𝕜 := ℝ) N).exists_bound_of_continuous ((hs j).continuous_iteratedFDeriv (by exact_mod_cast le_top))
    exact ⟨G, (norm_nonneg _).trans (hG 0), hG⟩
  choose G hG0 hG using h
  cases nonempty_fintype J
  exact ⟨fun N => ∑ j, G N j, fun N => Finset.sum_nonneg fun j _ => hG0 N j, fun N j l => (hG N j l).trans (Finset.single_le_sum (f := fun j => G N j) (fun j _ => hG0 N j) (Finset.mem_univ j))⟩

end diag

/-! ### Transforms of densities of translations -/

section trans
variable {n k : ℕ}

instance haarVecs (k : ℕ) : (volume : Measure (Fin k → Vec3)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ : Fin k => (volume : Measure Vec3)

/-- The parameters of the motions of the clusters if the cluster `j` is translated by `a (m j)`. -/
noncomputable def extL (m : Fin n → Fin k) : (Fin k → Vec3) →L[ℝ] (Fin n → Vec3 × (ℝ × ℝ)) :=
  ContinuousLinearMap.pi fun j => (ContinuousLinearMap.inl ℝ Vec3 (ℝ × ℝ)).comp (ContinuousLinearMap.proj (m j))

theorem extL_apply (m : Fin n → Fin k) (a : Fin k → Vec3) (j : Fin n) : extL m a j = (a (m j), 0) := rfl

/-- The function of energies and momenta that belongs to the density `h` of translations. -/
noncomputable def Gf (h : 𝓢(Fin k → Vec3, ℂ)) (m : Fin n → Fin k) (l : Fin n → Pt) : ℂ := ∫ a, h a * Complex.exp (Complex.I * (phase l (extL m a) : ℂ))

theorem nrm_char (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem nrm_char' (x : ℝ) : ‖Complex.exp (-(Complex.I * (x : ℂ)))‖ = 1 := by
  have := nrm_char (-x)
  rwa [Complex.ofReal_neg, mul_neg] at this

theorem Gf_contDiff (h : 𝓢(Fin k → Vec3, ℂ)) (m : Fin n → Fin k) : ContDiff ℝ (⊤ : ℕ∞) (Gf h m) := by
  let Lc : (Fin k → Vec3) →L[ℝ] (Fin n → Pt) →L[ℝ] ℝ := -((Blk.phaseL (Fin n)).flip.comp (extL m))
  have hLc : ∀ a l, Lc a l = Blk.phaseL (Fin n) l (-(extL m a)) := fun a l => by rw [map_neg]; rfl
  have e : Gf h m = VectorFourier.fourierIntegral Real.fourierChar volume Lc.toLinearMap₁₂ h := funext fun l => by
    unfold Gf VectorFourier.fourierIntegral
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    have h1 := Blk.char_phase l (-(extL m a))
    rw [Blk.phase_neg_right, Complex.ofReal_neg, mul_neg, neg_neg] at h1
    change h a * _ = Real.fourierChar (-(Lc a l)) • h a
    rw [hLc, Circle.smul_def, h1, smul_eq_mul, mul_comm]
  rw [e]
  exact VectorFourier.contDiff_fourierIntegral Lc fun j _ => h.integrable_pow_mul volume j

/-- The transform depends on the energies and momenta only. -/
theorem Gf_congr (h : 𝓢(Fin k → Vec3, ℂ)) (m : Fin n → Fin k) {l l' : Fin n → Pt} (h1 : ∀ i, (l i).1 = (l' i).1) (h2 : ∀ i, (l i).2.1 = (l' i).2.1) : Gf h m l = Gf h m l' := by
  have : ∀ a, phase l (extL m a) = phase l' (extL m a) := fun a => by
    unfold phase
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [extL_apply, h1, h2]; simp
  unfold Gf; simp only [this]

theorem phase_cont (a : Fin n → Vec3 × (ℝ × ℝ)) : Continuous fun l : Fin n → Pt => phase l a := Blk.continuous_phase.comp (continuous_id.prodMk continuous_const)

end trans

/-! ### The limit of large scales -/

section lim
variable {S : ScalingSequence} (T : ScalingLimit S) {n k : ℕ}

theorem mvH_cont {ι : Type} [Fintype ι] (x : T.HH ι) : Continuous fun b : ι → Vec3 => mvH T b x := by
  refine HT.continuous_map_apply (fun i (b : ι → Vec3) => T.U (b i)) 1 (fun i b => ?_) (fun i ψ => ?_) x
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [T.U_norm, one_mul]
  · exact (T.U_cont ψ).comp (continuous_apply i)

theorem mvH_add {ι : Type} [Fintype ι] (b b' : ι → Vec3) (x : T.HH ι) : mvH T (b + b') x = mvH T b (mvH T b' x) := by
  have h : mvH T (b + b') = (mvH T b).comp (mvH T b') := by
    rw [mvH, mvH, mvH, HT.map_comp]
    exact congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun ψ => T.U_add _ _ ψ)
  exact congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A x) h

theorem hatF_sub {F F' : (Fin n → Pt) → ℂ} (hF : Integrable F) (hF' : Integrable F') (a : Fin n → Vec3 × (ℝ × ℝ)) : hatF (fun l => F l - F' l) a = hatF F a - hatF F' a := by
  have h : ∀ G : (Fin n → Pt) → ℂ, Integrable G → Integrable fun l => G l * Complex.exp (-(Complex.I * (phase l a : ℂ))) := fun G hG => by
    have hc : Continuous fun l : Fin n → Pt => Complex.exp (-(Complex.I * (phase l a : ℂ))) := by have := phase_cont a; fun_prop
    refine hG.norm.mono' (hG.1.mul hc.aestronglyMeasurable) (Eventually.of_forall fun l => ?_)
    rw [norm_mul, nrm_char', mul_one]
  unfold hatF
  rw [← mul_sub, ← integral_sub (h F hF) (h F' hF')]
  simp only [sub_mul]

theorem smooth_int {F : (Fin n → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) : Integrable F := hF.continuous.integrable_of_hasCompactSupport hs

theorem quant_sub {F F' : (Fin n → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (hF' : ContDiff ℝ (⊤ : ℕ∞) F') (hs' : HasCompactSupport F') (z : Fin n → Plane) (L : ℝ) (x : T.HH (Fin n)) :
    T.quant z L (fun l => F l - F' l) x = T.quant z L F x - T.quant z L F' x := by
  rw [quant_apply T (hF.sub hF') (hs.sub hs'), quant_apply T hF hs, quant_apply T hF' hs', ← integral_sub (expoN_integrable T hF hs z L x) (expoN_integrable T hF' hs' z L x)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [← sub_smul]
  rw [← hatF_sub (smooth_int hF hs) (smooth_int hF' hs')]

/-- The variables with twice the value of `k`. -/
noncomputable def dbl (l : Fin n → Pt) : Fin n → Pt := fun i => ((l i).1, (l i).2.1, (2 : ℝ) • (l i).2.2)

theorem quant_dbl (z : Fin n → Plane) {L : ℝ} (hL : 0 < L) {F : (Fin n → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) : T.quant z L F = T.quant z (2 * L) fun l => F (dbl l) := by
  rw [quant_change (T := T) z z (2 * L) L (by positivity) hL F hF hs]
  congr 1
  funext l
  congr 1
  funext i
  refine Prod.ext rfl (Prod.ext rfl ?_)
  have h1 : (2 * L / L : ℝ) = 2 := by field_simp
  have h2 : (!₂[(z i).1 - (z i).1, (z i).2 - (z i).2] : Graf.V2) = 0 := by ext j; fin_cases j <;> simp
  simp only [dbl]
  rw [h1, h2, smul_zero, add_zero]

/-- The integral of the translations against the density of `F`. -/
noncomputable def Zf (F : (Fin n → Pt) → ℂ) (x : T.HH (Fin n)) : T.HH (Fin n) := ∫ c, hatF F c • mvH T (fun i => (c i).1) x

/-- **For large scales only the translations remain.** -/
theorem quant_lim {F : (Fin n → Pt) → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hs : HasCompactSupport F) (z : Fin n → Plane) {L : ℝ} (hL : 0 < L) (x : T.HH (Fin n)) :
    Tendsto (fun j : ℕ => T.quant z (2 ^ j * L) F x) atTop (nhds (Zf T F x)) := by
  have e : (fun j : ℕ => T.quant z (2 ^ j * L) F x) = fun j => ∫ c, hatF F c • T.expoN z (2 ^ j * L) c x := funext fun j => quant_apply T hF hs z _ x
  rw [e]
  have hi := hatF_integrable hF hs
  refine tendsto_integral_of_dominated_convergence (fun c => ‖hatF F c‖ * ‖x‖) (fun j => (expoN_integrable T hF hs z _ x).1) (hi.norm.mul_const _) (fun j => Eventually.of_forall fun c => ?_) (Eventually.of_forall fun c => ?_)
  · rw [norm_smul, expoN_norm]
  · refine Tendsto.const_smul ?_ _
    have h1 : ∀ j : ℕ, T.expoN z (2 ^ j * L) c x = T.expoN z 1 (fun i => ((c i).1, (1 / (2 ^ j * L)) • (c i).2)) x := fun j => by
      have : T.expoN z (2 ^ j * L) c = T.expoN z 1 fun i => ((c i).1, (1 / (2 ^ j * L)) • (c i).2) :=
        congrArg HT.map (funext fun i => T.expo_scale (z i) 1 (2 ^ j * L) one_pos (by positivity) (c i))
      rw [this]
    have h2 : mvH T (fun i => (c i).1) x = T.expoN z 1 (fun i => ((c i).1, (0 : ℝ) • (c i).2)) x := by
      have : mvH T (fun i => (c i).1) = T.expoN z 1 fun i => ((c i).1, (0 : ℝ) • (c i).2) := congrArg HT.map (funext fun i => by
        change T.U (c i).1 = T.expo (z i) 1 ((c i).1, (0 : ℝ) • (c i).2)
        rw [zero_smul]; exact (T.expo_trans (z i) 1 (c i).1).symm)
      rw [this]
    simp only [h1]
    rw [h2]
    have h3 : Tendsto (fun j : ℕ => 1 / ((2 : ℝ) ^ j * L)) atTop (nhds 0) := by
      have h4 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).mul_const (1 / L)
      rw [zero_mul] at h4
      refine h4.congr fun j => ?_
      rw [div_pow, one_pow]; field_simp
    have h5 : Continuous fun s : ℝ => T.expoN z 1 (fun i => ((c i).1, s • (c i).2)) x := (expoN_continuous T z 1 x).comp (by fun_prop)
    exact (h5.tendsto 0).comp h3

/-- **Fubini**: the transform of a density of translations in the symbol is an integral of translations. -/
theorem Zf_tot (h : 𝓢(Fin k → Vec3, ℂ)) (m : Fin n → Fin k) {g : (Fin n → Pt) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hs : HasCompactSupport g) (x : T.HH (Fin n)) :
    Zf T (fun l => g l * Gf h m l) x = ∫ a, h a • mvH T (a ∘ m) (Zf T g x) := by
  have hgi := smooth_int hg hs
  have hhi : Integrable (fun a => h a) (volume : Measure (Fin k → Vec3)) := h.integrable
  set H := hatF g with hH
  have hHi : Integrable H := hatF_integrable hg hs
  have hHc : Continuous H := Blk.hatF_continuous hgi
  -- the density
  have e1 : ∀ c, hatF (fun l => g l * Gf h m l) c = ∫ a, h a * H (c - extL m a) := fun c => by
    have hint : Integrable (Function.uncurry fun (l : Fin n → Pt) (a : Fin k → Vec3) => h a * (g l * Complex.exp (-(Complex.I * (phase l (c - extL m a) : ℂ))))) (volume.prod volume) := by
      have hc : Continuous fun p : (Fin n → Pt) × (Fin k → Vec3) => phase p.1 (c - extL m p.2) := Blk.continuous_phase.comp (continuous_fst.prodMk (continuous_const.sub ((extL m).continuous.comp continuous_snd)))
      have hg' := hg.continuous
      have hh' := h.continuous
      refine (hgi.norm.mul_prod hhi.norm).mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) (Eventually.of_forall fun p => le_of_eq ?_)
      simp only [Function.uncurry]
      rw [norm_mul, norm_mul, nrm_char', mul_one, mul_comm]
    have e2 : ∀ l, g l * Gf h m l * Complex.exp (-(Complex.I * (phase l c : ℂ))) = ∫ a, h a * (g l * Complex.exp (-(Complex.I * (phase l (c - extL m a) : ℂ)))) := fun l => by
      unfold Gf
      rw [← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      have e3 : Complex.exp (-(Complex.I * (phase l (c - extL m a) : ℂ))) = Complex.exp (Complex.I * (phase l (extL m a) : ℂ)) * Complex.exp (-(Complex.I * (phase l c : ℂ))) := by
        rw [← Complex.exp_add, Blk.phase_sub_right]; congr 1; push_cast; ring
      simp only [e3]; ring
    unfold hatF
    simp only [e2]
    rw [integral_integral_swap hint, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [hH, hatF, integral_const_mul]
    ring
  -- the integral of the motions
  have hV : Continuous fun c : Fin n → Vec3 × (ℝ × ℝ) => mvH T (fun i => (c i).1) x := (mvH_cont T x).comp (by fun_prop)
  have hsh : ∀ a : Fin k → Vec3, Integrable fun c => H (c - extL m a) := fun a => hHi.comp_sub_right _
  have hint : Integrable (Function.uncurry fun (c : Fin n → Vec3 × (ℝ × ℝ)) (a : Fin k → Vec3) => (h a * H (c - extL m a)) • mvH T (fun i => (c i).1) x) (volume.prod volume) := by
    have hh' := h.continuous
    have hc : Continuous fun p : (Fin n → Vec3 × (ℝ × ℝ)) × (Fin k → Vec3) => H (p.1 - extL m p.2) := hHc.comp (continuous_fst.sub ((extL m).continuous.comp continuous_snd))
    have hm : AEStronglyMeasurable (Function.uncurry fun (c : Fin n → Vec3 × (ℝ × ℝ)) (a : Fin k → Vec3) => (h a * H (c - extL m a)) • mvH T (fun i => (c i).1) x) (volume.prod volume) :=
      Continuous.aestronglyMeasurable (((hh'.comp continuous_snd).mul hc).smul (hV.comp continuous_fst))
    have hno : ∀ (c : Fin n → Vec3 × (ℝ × ℝ)) (a : Fin k → Vec3), ‖(h a * H (c - extL m a)) • mvH T (fun i => (c i).1) x‖ = ‖h a‖ * ‖H (c - extL m a)‖ * ‖x‖ := fun c a => by rw [norm_smul, norm_mul, mvH_norm]
    refine (integrable_prod_iff' hm).2 ⟨Eventually.of_forall fun a => ?_, ?_⟩
    · have hm' : Continuous fun c : Fin n → Vec3 × (ℝ × ℝ) => (h a * H (c - extL m a)) • mvH T (fun i => (c i).1) x := (continuous_const.mul (hHc.comp (continuous_id.sub continuous_const))).smul hV
      exact (((hsh a).norm.const_mul ‖h a‖).mul_const ‖x‖).mono' hm'.aestronglyMeasurable (Eventually.of_forall fun c => (hno c a).le)
    · refine ((hhi.norm.mul_const (∫ c, ‖H c‖)).mul_const ‖x‖).congr (Eventually.of_forall fun a => ?_)
      simp only [Function.uncurry, hno]
      rw [integral_mul_const, integral_const_mul, integral_sub_right_eq_self (fun c => ‖H c‖) (extL m a)]
  have e4 : Zf T (fun l => g l * Gf h m l) x = ∫ c, ∫ a, (h a * H (c - extL m a)) • mvH T (fun i => (c i).1) x := by
    unfold Zf
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    simp only [e1]
    rw [integral_smul_const]
  rw [e4, integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [mul_smul]
  rw [integral_smul]
  congr 1
  have e5 : ∀ c : Fin n → Vec3 × (ℝ × ℝ), H (c - extL m a) • mvH T (fun i => (c i).1) x = (fun c' : Fin n → Vec3 × (ℝ × ℝ) => H c' • mvH T (a ∘ m) (mvH T (fun i => (c' i).1) x)) (c - extL m a) := fun c => by
    simp only
    rw [← mvH_add]
    congr 3
    funext i
    simp [extL_apply]
  simp only [e5]
  rw [integral_sub_right_eq_self (fun c' : Fin n → Vec3 × (ℝ × ℝ) => H c' • mvH T (a ∘ m) (mvH T (fun i => (c' i).1) x)) (extL m a)]
  unfold Zf
  rw [← ContinuousLinearMap.integral_comp_comm]
  · simp only [map_smul]; rfl
  · exact (hHi.norm.mul_const ‖x‖).mono' (hHc.smul hV).aestronglyMeasurable (Eventually.of_forall fun c => by rw [norm_smul, mvH_norm])

end lim

end StepsOne
end IsingCompleteness
