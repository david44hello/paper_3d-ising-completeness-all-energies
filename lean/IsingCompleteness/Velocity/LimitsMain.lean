-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.LimitsBound
public import IsingCompleteness.Velocity.LimitsLate

/-!
# The limits of the asymptotic velocities: the proofs

`velocity_limit_of_noise` is `velocity_limit` with one more hypothesis, `NoiseFits`: the function `R` with the noise strength `(n + 1) σ` merges points at distance at most `c ε / 2`. It is a part of `CutFits`. `velocity_bound_proof` needs no such hypothesis.
-/

@[expose] public section

namespace IsingCompleteness.Vel
open scoped BigOperators InnerProductSpace
open Set Filter MeasureTheory

/-! ### The noise -/

/-- The strength of the noise in units of `σ` at which the convex function is strict in all directions that `σ`-relevant partitions see. -/
noncomputable def noiseM (P : CalcParam) : ℝ := (nmax P : ℝ) + 1

theorem noiseM_pos (P : CalcParam) : 0 < noiseM P := by unfold noiseM; positivity

/-- **The condition on the strength of the noise.** `CutFits` contains the geometry of the partitions that have a positive weight for the noise `Z.σ`. The class `𝒮` uses the larger set of all `Graf.Relevant` partitions, and the propagation estimate needs a
convex function that is strict in their directions, that is, `R` with the noise `(n + 1) Z.σ`. This function has to merge points at the distance `c ε / 2`. -/
def NoiseFits (Z : Cut) (P : CalcParam) (c : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ (n n' : ℕ) (π : Fin n → Fin n') (E : Fin n → ℝ) (k : Fin n → Graf.V2) (E' : Fin n' → ℝ) (k' : Fin n' → Graf.V2), Function.Surjective π →
  (∀ i, P.m / 2 ≤ E i) → ∑ i, E i ≤ 2 * P.Y → Graf.Merged π E k E' k' → (∀ i j, π i = π j → ‖Graf.pos E k i - Graf.pos E k j‖ ≤ c / 2 * ε) → Graf.R Z.θ ε (noiseM P * Z.σ) E k = Graf.R Z.θ ε (noiseM P * Z.σ) E' k'

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ}

/-- The parameters of `ρ` for the class `𝒮` at the resolutions `εs`; the resolution one is added. -/
noncomputable def gpOf (Z : Cut) (P : CalcParam) (εs : Finset ℝ) (hεs : ∀ ε ∈ εs, 0 < ε) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : GP where
  θ := Z.θ
  σ := noiseM P * Z.σ
  εs := insert 1 εs
  a := a
  σ_pos := mul_pos (noiseM_pos P) Z.σ_pos
  pos := fun ε hε => by
    rcases Finset.mem_insert.1 hε with rfl | hε
    · exact one_pos
    · exact hεs ε hε
  ne := Finset.insert_nonempty _ _
  a_pos := ha
  a_le := ha1

theorem gpOf_merges (h : CutFits Z P c C) (hN : NoiseFits Z P c) (εs : Finset ℝ) (hεs : ∀ ε ∈ εs, 0 < ε ∧ ε ≤ 1 ∧ 8 * P.ε₂ ≤ c * ε) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (gpOf Z P εs (fun ε hε => (hεs ε hε).1) a ha ha1).Merges P (2 * P.ε₀) := by
  intro ε hε n n' π E k E' k' hπ hE hEs hm hd
  have h1 : 0 < ε ∧ 8 * P.ε₂ ≤ c * ε := by
    rcases Finset.mem_insert.1 hε with rfl | hε
    · exact ⟨one_pos, by linarith [h.sep]⟩
    · exact ⟨(hεs ε hε).1, (hεs ε hε).2.2⟩
  refine hN ε h1.1 n n' π E k E' k' hπ hE hEs hm fun i j hij => (hd i j hij).trans ?_
  have := P.ε₀_small
  have := P.ε₀_pos
  linarith

theorem etaSq_nonneg {n : ℕ} (ε σ : ℝ) (E : Fin n → ℝ) (k η : Fin n → Graf.V2) : 0 ≤ Graf.etaSq ε σ E k η := by
  unfold Graf.etaSq
  exact Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact Finset.sum_nonneg fun C _ => by positivity
    · exact le_rfl

/-- `|η|²` in the direction of the motion, for the positions `a x`. -/
noncomputable def etaL (Z : Cut) (εs : Finset ℝ) (a : ℝ) {n : ℕ} (l : Fin n → Pt) : ℝ := ∑ ε ∈ εs, Graf.etaSq ε Z.σ (en l) (kk a l) (dd a l)

theorem etaL_nonneg (Z : Cut) (εs : Finset ℝ) (a : ℝ) {n : ℕ} (l : Fin n → Pt) : 0 ≤ etaL Z εs a l := Finset.sum_nonneg fun _ _ => etaSq_nonneg _ _ _ _ _

/-- The second derivative of `ρ` is strict in the directions of the relevant partitions. -/
theorem etaL_le (Z : Cut) (P : CalcParam) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (εs : Finset ℝ) (hεs : ∀ ε ∈ εs, 0 < ε) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ), ∀ l ∈ RS P n, c₀ * etaL Z εs a l ≤ (gpOf Z P εs hεs a ha ha1).Q n l := by
  have hY : 0 < P.Y := P.m_pos.trans_le P.Y_large
  obtain ⟨c₀, hc₀, h1⟩ := Graf.R_strict Z.θ (nmax P) (2 * P.Y) Z.σ (noiseM P * Z.σ) (by linarith) Z.σ_pos (le_of_eq (by unfold noiseM; rfl))
  refine ⟨c₀, hc₀, fun εs hεs a ha ha1 n l hl => ?_⟩
  have hos := rs_sub_os hl
  let G := gpOf Z P εs hεs a ha ha1
  have h2 : ∀ ε ∈ insert 1 εs, c₀ * Graf.etaSq ε Z.σ (en l) (kk a l) (dd a l) ≤ iteratedDeriv 2 (fun s : ℝ => Graf.R Z.θ ε (noiseM P * Z.σ) (en l) (kk a l + s • dd a l)) 0 := fun ε hε =>
    h1 (Fin n) ε (en l) (kk a l) (dd a l) (by rw [Fintype.card_fin]; exact rs_card' hl) (G.pos ε hε) hos (admissible hl).2
  calc c₀ * etaL Z εs a l = ∑ ε ∈ εs, c₀ * Graf.etaSq ε Z.σ (en l) (kk a l) (dd a l) := by rw [etaL, Finset.mul_sum]
    _ ≤ ∑ ε ∈ insert 1 εs, c₀ * Graf.etaSq ε Z.σ (en l) (kk a l) (dd a l) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun ε _ _ => mul_nonneg hc₀.le (etaSq_nonneg _ _ _ _ _)
    _ ≤ _ := Finset.sum_le_sum h2

/-! ### The derivatives of a symbol of the class -/

/-- `Γ = F + der F` has the derivative `∂² F` along the motion, for functions that are smooth along the line. -/
theorem plus_der_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {f : (Fin n → Pt) → E} {l : Fin n → Pt} (hs : ContDiff ℝ (⊤ : ℕ∞) fun r : ℝ => f (adv r l)) :
    der (fun l => f l + der f l) l = iteratedDeriv 2 (fun r : ℝ => f (adv r l)) 0 := by
  have h1 : ∀ r, der f (adv r l) = (1 - r) • deriv (fun r : ℝ => f (adv r l)) r := fun r => der_adv (hs.contDiffAt.differentiableAt (by simp))
  set φ : ℝ → E := fun r : ℝ => f (adv r l) with hφ
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.1 hs).2
  have h2 : HasDerivAt φ (deriv φ 0) 0 := (hs.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have h3 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) 0 := (hd.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have h4 : HasDerivAt (fun r : ℝ => 1 - r) (-1) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
  have h5 := h2.fun_add (h4.fun_smul h3)
  have h6 : (fun r : ℝ => f (adv r l) + der f (adv r l)) = fun r => φ r + (1 - r) • deriv φ r := funext fun r => by rw [h1]
  have h7 : iteratedDeriv 2 φ 0 = deriv (deriv φ) 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [der, h6, h5.deriv, h7]
  module

theorem adv_line (a : ℝ) {n : ℕ} {l : Fin n → Pt} (hl : l ∈ OS n) (s : ℝ) : sclD a n (adv s l) = fun c => ((sclD a n l c).1, (sclD a n l c).2.1, (sclD a n l c).2.2 + (s / (sclD a n l c).1) • dd a l c) := by
  funext c
  have h : (l c).1 ≠ 0 := (hl c).ne'
  change ((l c).1, (l c).2.1, a • ((1 - s) • (l c).2.2 + (s * (l c).1⁻¹) • (l c).2.1)) = ((l c).1, (l c).2.1, a • (l c).2.2 + (s / (l c).1) • (a • ((l c).2.1 - (l c).1 • (l c).2.2)))
  congr 2
  have e1 : (s / (l c).1) • (a • ((l c).2.1 - (l c).1 • (l c).2.2)) = (a * (s * (l c).1⁻¹)) • (l c).2.1 - (a * s) • (l c).2.2 := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 2
    · field_simp
    · field_simp
  rw [e1]
  module

/-- The first and the second derivative along the motion of a symbol of the class `𝒮`, for the positions `a x`. -/
theorem inS_der {εs : Finset ℝ} {K : ℕ → ℝ} {I J : Idx} {F : Sym I J} (hF : InS Z P εs K F) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (w z n o u) {l : Fin n → Pt} (hl : l ∈ RS P n) :
    ‖derS (scS a F) w z n o u l‖ ^ 2 ≤ |K 1| ^ 2 * etaL Z εs a l ∧ ‖derS (fun w z n o u l => scS a F w z n o u l + derS (scS a F) w z n o u l) w z n o u l‖ ≤ |K 2| * etaL Z εs a l := by
  have hsb := sb_of_sym (hF.sym 1 le_rfl).1 hF.compact
  have hos := rs_sub_os hl
  have hline : (fun s : ℝ => scS a F w z n o u (adv s l)) = fun s : ℝ => F w z n o u fun c => ((sclD a n l c).1, (sclD a n l c).2.1, (sclD a n l c).2.2 + (s / (sclD a n l c).1) • dd a l c) := funext fun s => by
    simp only [scS]
    rw [adv_line a hos]
  have hS := etaL_nonneg Z εs a l
  have hd : ∀ j ≥ 1, ‖iteratedDeriv j (fun s : ℝ => scS a F w z n o u (adv s l)) 0‖ ≤ |K j| * Real.sqrt (etaL Z εs a l) ^ j := fun j hj => by
    rw [hline]
    refine (hF.dir j hj w z n o u (sclD a n l) (dd a l) (sclD_mem.2 hl)).trans ?_
    have e1 : (∑ ε ∈ εs, Graf.etaSq ε Z.σ (fun c => (sclD a n l c).1) (fun c => (sclD a n l c).1 • (sclD a n l c).2.2) (dd a l)) = etaL Z εs a l := rfl
    rw [e1]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ => scS a F w z n o u (adv s l) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (scS a F w z n o u) (RS P n) := (scS_sb ha ha1 hsb).smooth w z n o u
    have h2 : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ => adv s l := line_smooth (f := fun l => l) contDiffOn_id hos
    rw [← contDiffOn_univ]
    exact h1.comp h2.contDiffOn fun s _ => adv_mem_iff.2 hl
  constructor
  · have h1 := hd 1 le_rfl
    rw [iteratedDeriv_one, pow_one] at h1
    have h2 : derS (scS a F) w z n o u l = deriv (fun s : ℝ => scS a F w z n o u (adv s l)) 0 := rfl
    rw [h2]
    calc _ ≤ (|K 1| * Real.sqrt (etaL Z εs a l)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hS]
  · have h1 := hd 2 (by norm_num)
    rw [Real.sq_sqrt hS] at h1
    have h2 : derS (fun w z n o u l => scS a F w z n o u l + derS (scS a F) w z n o u l) w z n o u l = iteratedDeriv 2 (fun s : ℝ => scS a F w z n o u (adv s l)) 0 := plus_der_line hsm
    rw [h2]
    exact h1

end

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒞 : Calculus Em P)

/-- **Convergence on controlled vectors for the symbols of the class `𝒮`**, for the positions `a x`, `a < 1`. -/
theorem conv_inS (h : CutFits Z P c C) (hN : NoiseFits Z P c) (εs : Finset ℝ) (hεs : ∀ ε ∈ εs, 0 < ε ∧ ε ≤ 1 ∧ 8 * P.ε₂ ≤ c * ε) (K : ℕ → ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (F : Sym (Idx.single ι) (Idx.single κ)) (hF : InS Z P εs K F) (hseed : SeedOK Em P κ) (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (c' : ℝ) (hc' : 0 < c') (u : T.Fam (Idx.single ι)) (q t₁ : ℝ) (hu : Ctrl Em P c' (P.Y / 4) q t₁ u) :
    ∃ v, Tendsto (fun t => mov 𝒞 (scS a F) u t) atTop (nhds v) := by
  have hε₀ := P.ε₀_pos
  have hε₂ : P.ε₀ < P.ε₂ := by linarith [P.ε₀_small]
  have hYpos : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hsb := sb_of_sym (hF.sym 1 le_rfl).1 (E := |K 0|) fun w z n o u l h0 c => (hF.compact w z n o u l h0 c).trans (le_abs_self _)
  have hsa := scS_sb ha ha1.le hsb
  have hinv : 1 < 1 / a := by rw [lt_div_iff₀ ha]; linarith
  have hvs : VS P (scS a F) := by
    refine ⟨_, _, _, _, ?_, ?_, ?_, hsa⟩
    · rw [lt_div_iff₀ ha]; nlinarith
    · exact div_lt_div_of_pos_right hε₂ ha
    · rw [lt_div_iff₀ ha]; nlinarith
  have hvd := hvs.der
  let Γ : Sym (Idx.single ι) (Idx.single κ) := fun w z n o u l => scS a F w z n o u l + derS (scS a F) w z n o u l
  have hΓ : VS P Γ := hvs.add hvd
  -- the increasing function
  let G := gpOf Z P εs (fun ε hε => (hεs ε hε).1) a ha ha1.le
  have hG : G.Merges P (2 * P.ε₀) := gpOf_merges h hN εs hεs a ha ha1.le
  have hr : P.ε₀ < 2 * P.ε₀ := by linarith
  obtain ⟨f, hf, hfQ⟩ := obs_of G hr hG (|K 0| / a)
  have hcut := cutOK_of G hr hG
  obtain ⟨c₀, hc₀, heta⟩ := etaL_le Z P
  have hbd : ∀ n, ∀ l ∈ RS P n, (∀ c, ‖(l c).2.2‖ ≤ |K 0| / a) → etaL Z εs a l ≤ c₀⁻¹ * der (f n) l := fun n l hl hK => by
    have h1 := (heta εs (fun ε hε => (hεs ε hε).1) a ha ha1.le n l hl).trans (hfQ n l hl hK)
    rw [← div_eq_inv_mul, le_div_iff₀ hc₀]
    linarith
  have hsupp : ∀ (n) (o : Fin n → ι) (u : Fin n → κ), ∀ l ∈ RS P n, scS a F () () n o u l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ |K 0| / a := fun n o u l hl => hsa.supp () () n o u l hl
  have hsuppd : ∀ (n) (o : Fin n → ι) (u : Fin n → κ), ∀ l ∈ RS P n, derS (scS a F) () () n o u l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ |K 0| / a := fun n o u l hl h0 => der_supp (hsupp n o u) hl h0
  have hsuppΓ : ∀ (n) (o : Fin n → ι) (u : Fin n → κ), ∀ l ∈ RS P n, Γ () () n o u l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ |K 0| / a := fun n o u l hl h0 => by
    by_cases h1 : scS a F () () n o u l = 0
    · refine hsuppd n o u l hl fun h2 => h0 ?_
      simp only [Γ, h1, h2, add_zero]
    · exact hsupp n o u l hl h1
  have b1 : ∀ n o u, ∀ l ∈ RS P n, ‖derS (scS a F) () () n o u l‖ ^ 2 ≤ |K 1| ^ 2 * c₀⁻¹ * der (f n) l := fun n o u l hl => by
    by_cases h0 : derS (scS a F) () () n o u l = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero]
      have := hf.mono n l hl
      positivity
    · refine (inS_der hF ha ha1.le () () n o u hl).1.trans ?_
      calc _ ≤ |K 1| ^ 2 * (c₀⁻¹ * der (f n) l) := mul_le_mul_of_nonneg_left (hbd n l hl (hsuppd n o u l hl h0)) (by positivity)
        _ = _ := by ring
  have b2 : ∀ n o u, ∀ l ∈ RS P n, ‖derS Γ () () n o u l‖ ≤ |K 2| * c₀⁻¹ * der (f n) l := fun n o u l hl => by
    by_cases h0 : derS Γ () () n o u l = 0
    · rw [h0, norm_zero]
      have := hf.mono n l hl
      positivity
    · refine (inS_der hF ha ha1.le () () n o u hl).2.trans ?_
      calc _ ≤ |K 2| * (c₀⁻¹ * der (f n) l) := mul_le_mul_of_nonneg_left (hbd n l hl (der_supp (hsuppΓ n o u) hl h0)) (abs_nonneg _)
        _ = _ := by ring
  obtain ⟨v, hv⟩ := conv_ctrl 𝒞 ι κ hΓ hf hcut (by positivity) b2 hseed c' hc' u q t₁ hu
  have hz := van_ctrl 𝒞 ι κ hvd hf hcut (by positivity) b1 c' hc' u (P.Y / 4) q t₁ (by linarith) hu
  refine ⟨v, ?_⟩
  have hz' : Tendsto (fun t => mov 𝒞 (derS (scS a F)) u t) atTop (nhds 0) := tendsto_zero_iff_norm_tendsto_zero.2 hz
  have h1 := hv.sub hz'
  rw [sub_zero] at h1
  refine h1.congr' ?_
  obtain ⟨K₁, E₁, r₁, s₁, k1, k2, k3, k4, k5⟩ := hvs.common hvd
  obtain ⟨t₀, ht₀, h2⟩ := opt_add' 𝒞 (I := Idx.single ι) (J := Idx.single κ) K₁
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have h3 : opt 𝒞 t Γ = opt 𝒞 t (scS a F) + opt 𝒞 t (derS (scS a F)) := h2 t ht _ E₁ r₁ s₁ 1 1 _ _ (inBall_wide (by linarith) _) k1.le k3.le k4 k5
  simp only [mov, h3, _root_.add_apply, map_add, add_sub_cancel_right]

/-- A function that is close to convergent functions converges. -/
theorem lim_of_close {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] {f : ℝ → X} (h : ∀ ε > 0, ∃ g : ℝ → X, (∃ v, Tendsto g atTop (nhds v)) ∧ ∀ᶠ t in atTop, ‖f t - g t‖ ≤ ε) : ∃ v, Tendsto f atTop (nhds v) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨g, ⟨v, hv⟩, hg⟩ := h (ε / 5) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.and (Metric.tendsto_nhds.1 hv (ε / 5) (by positivity)))
  refine ⟨N, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hN t ht
  obtain ⟨b1, b2⟩ := hN N le_rfl
  rw [dist_eq_norm] at a2 b2 ⊢
  have e : f t - f N = (f t - g t) + (g t - v) - (f N - g N) - (g N - v) := by abel
  rw [e]
  have n1 := norm_sub_le ((f t - g t) + (g t - v) - (f N - g N)) (g N - v)
  have n2 := norm_sub_le ((f t - g t) + (g t - v)) (f N - g N)
  have n3 := norm_add_le (f t - g t) (g t - v)
  linarith

/-- Vectors that are controlled are dense among the occupied vectors with energies at most `Y / 8`. -/
theorem exists_ctrl (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (ι : Type) [Fintype ι] [DecidableEq ι] (u : T.Fam (Idx.single ι)) (hu : T.Occupied (val1 u)) (hE : EnergiesIn (T.stepH ι) (Iic (P.Y / 8)) (val1 u)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (u' : T.Fam (Idx.single ι)) (c' q t₁ : ℝ), 0 < c' ∧ ‖u - u'‖ ≤ ε ∧ ‖u'‖ ≤ ‖u‖ ∧ Ctrl Em P c' (P.Y / 4) q t₁ u' := by
  obtain ⟨u', c', t₀, hc', h1, h2, h3⟩ := late_states_proof Em hIn hω P ι u hu (P.Y / 8) hE ε hε
  have hδ := P.δ_pos
  obtain ⟨t₁, ht₁, h4⟩ := ev_all ((ev_exp_neg (-(3 / 2)) 1 one_pos (by linarith : 0 < P.δ / 5)).and (eventually_ge_atTop t₀))
  refine ⟨u', c', ‖u‖ + 1, t₁, hc', h1, h2, fun t ht => ?_⟩
  obtain ⟨n1, n2⟩ := h4 t ht
  have ht0 : 1 ≤ t := ht₁.trans ht
  obtain ⟨v, hv, hv'⟩ := h3 t n2 t (by linarith) (by linarith)
  have hYY : 2 * (P.Y / 8) = P.Y / 4 := by ring
  rw [hYY] at hv
  refine ⟨v, hv.mono_reg fun w x hx => ?_, hv'.trans ?_⟩
  · have : dist x.2 0 ≤ 2 * t ^ (1 + P.δ) := hx
    have hz : 0 ≤ t ^ (1 + P.δ) := Real.rpow_nonneg (by linarith) _
    change dist x.2 0 ≤ 3 * t ^ (1 + P.δ)
    linarith
  · rw [one_mul, one_mul] at n1
    have hr : 0 ≤ t ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    exact n1.trans (le_mul_of_one_le_left hr (by linarith [norm_nonneg u]))

/-- **Theorem 5.18 for labelled symbols**, if the noise fits. -/
theorem velocity_limit_of_noise (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (h : CutFits Z P c C) (hN : NoiseFits Z P c) (εs : Finset ℝ) (hεs : ∀ ε ∈ εs, 0 < ε ∧ ε ≤ 1 ∧ 8 * P.ε₂ ≤ c * ε) (K : ℕ → ℝ) (ι κ : Type) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (F : Sym (Idx.single ι) (Idx.single κ)) (hF : InS Z P εs K F) (u : T.Fam (Idx.single ι)) (hu : T.Occupied (val1 u)) (hE : EnergiesIn (T.stepH ι) (Iic (P.Y / 8)) (val1 u)) :
    ∃ v : T.Fam (Idx.single κ), Tendsto (fun t : ℝ => mov 𝒞 F u t) atTop (nhds v) := by
  have hseed := seedOK Em hIn hω P hm κ
  let K' : ℕ → ℝ := fun N => |K N|
  let E := |K 0|
  have hsb : SB P K' E P.ε₀ P.ε₂ 1 F := sb_of_sym (hF.sym 1 le_rfl).1 fun w z n o u l h0 c => (hF.compact w z n o u l h0 c).trans (le_abs_self _)
  let D := labels P ι + labels P κ
  have hD : 0 < D := by dsimp only [D]; linarith [labels_one P ι, labels_one P κ]
  obtain ⟨C0, t1, hC0, ht1, g1⟩ := opt_norm' 𝒞 (I := Idx.single ι) (J := Idx.single κ) K'
  obtain ⟨C1, t2, hC1, ht2, g2⟩ := opt_sup 𝒞 ι κ fun N => K' N + K' N
  obtain ⟨t3, ht3, g3⟩ := opt_add' 𝒞 (I := Idx.single ι) (J := Idx.single κ) K'
  obtain ⟨t4, ht4, g4⟩ := opt_smul' 𝒞 (I := Idx.single ι) (J := Idx.single κ) K'
  refine lim_of_close fun ε hε => ?_
  -- the scale of the positions
  set B := K' 1 * (2 * E) with hB
  have hB0 : 0 ≤ B := mul_nonneg (abs_nonneg _) (by positivity)
  let e := min (1 / 2) (ε / (4 * (D * B * (‖u‖ + 1) + 1)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he2 : D * (B * e) * ‖u‖ ≤ ε / 4 := by
    have h1 : e ≤ ε / (4 * (D * B * (‖u‖ + 1) + 1)) := min_le_right _ _
    have h2 : 0 ≤ D * B := mul_nonneg hD.le hB0
    rw [le_div_iff₀ (by positivity)] at h1
    have h3 : 0 ≤ D * B * e := mul_nonneg h2 he.le
    nlinarith [norm_nonneg u]
  let a := 1 - e
  have ha : 0 < a := by dsimp only [a]; linarith
  have ha1 : a < 1 := by dsimp only [a]; linarith
  have haa : 1 / 2 ≤ a := by dsimp only [a]; linarith
  -- a controlled vector
  obtain ⟨u', c', q, t₁, hc', hu1, hu2, hu'⟩ := exists_ctrl (P := P) hIn hω ι u hu hE (ε / (4 * (C0 + 1))) (by positivity)
  refine ⟨fun t => mov 𝒞 (scS a F) u' t, conv_inS 𝒞 h hN εs hεs K ι κ F hF hseed a ha ha1 c' hc' u' q t₁ hu', ?_⟩
  have hlim : Tendsto (fun t : ℝ => C1 * 1 * t ^ (-(P.δ / 4)) * ‖u‖) atTop (nhds 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith [P.δ_pos] : 0 < P.δ / 4)).const_mul (C1 * 1)).mul_const ‖u‖
    rwa [mul_zero, zero_mul] at this
  have hsa' := scS_sb ha ha1.le hsb
  have hε₀ := P.ε₀_pos
  have hε₂ : 0 < P.ε₂ := by linarith [P.ε₀_small]
  have hdiv : ∀ x : ℝ, 0 < x → x ≤ x / a := fun x hx => by rw [le_div_iff₀ ha]; nlinarith
  have hsa : SB P K' (E / a) P.ε₀ P.ε₂ 1 (scS a F) := hsa'.mono (fun _ => le_rfl) le_rfl (hdiv _ hε₀) (hdiv _ hε₂) le_rfl
  have hsF : SB P K' (E / a) P.ε₀ P.ε₂ 1 F := hsb.mono (fun _ => le_rfl) (by
    rcases (abs_nonneg (K 0)).eq_or_lt with h0 | h0
    · dsimp only [E]; rw [← h0, zero_div]
    · exact hdiv _ h0) le_rfl le_rfl le_rfl
  let Λ : Sym (Idx.single ι) (Idx.single κ) := fun w z n o u l => F w z n o u l + (-1 : ℂ) * scS a F w z n o u l
  have hsm := hsa.smul (-1)
  rw [norm_neg, norm_one, one_mul] at hsm
  have hΛ : SB P (fun N => K' N + K' N) (E / a) P.ε₀ P.ε₂ 1 Λ := hsF.add hsm
  filter_upwards [eventually_ge_atTop (max (max t1 t2) (max t3 t4)), hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))] with t ht hlt
  simp only [max_le_iff] at ht
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := ht
  have ht0 : 0 ≤ t := by linarith
  have hball : InBall P t (wide P t (Idx.single ι)) := inBall_wide ht0 _
  have e1 : opt 𝒞 t Λ = opt 𝒞 t F - opt 𝒞 t (scS a F) := by
    have m1 : opt 𝒞 t Λ = opt 𝒞 t F + opt 𝒞 t (fun w z n o u l => (-1 : ℂ) * scS a F w z n o u l) := g3 t k3 _ (E / a) _ _ 1 1 _ _ hball le_rfl le_rfl hsF hsm
    have m2 : opt 𝒞 t (fun w z n o u l => (-1 : ℂ) * scS a F w z n o u l) = (-1 : ℂ) • opt 𝒞 t (scS a F) := g4 t k4 _ (E / a) _ _ 1 (-1) _ hball le_rfl le_rfl hsa
    rw [m1, m2]
    refine ContinuousLinearMap.ext fun y => ?_
    rw [_root_.add_apply, _root_.smul_apply, neg_one_smul ℂ, _root_.sub_apply, sub_eq_add_neg]
  have e2 : mov 𝒞 F u t - mov 𝒞 (scS a F) u' t = T.evolF _ (-t) (opt 𝒞 t Λ (T.evolF _ t u) + opt 𝒞 t (scS a F) (T.evolF _ t (u - u'))) := by
    rw [e1]
    simp only [mov, map_sub, map_add, _root_.sub_apply]
    abel
  rw [e2, evolF_norm]
  have b1 : ‖opt 𝒞 t Λ‖ ≤ D * (B * e) + C1 * 1 * t ^ (-(P.δ / 4)) := g2 t k2 (E / a) 1 (B * e) Λ hΛ (mul_nonneg hB0 he.le) fun n o u l hl => by
    have h1 := scS_near haa ha1.le (abs_nonneg _) hsb () () n o u hl
    have h2 : Λ () () n o u l = F () () n o u l - scS a F () () n o u l := by simp only [Λ]; ring
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    dsimp only [a]
    rw [hB]
    ring
  have b2 : ‖opt 𝒞 t (scS a F)‖ ≤ C0 * 1 := g1 t k1 t le_rfl _ (E / a) _ _ 1 _ hball le_rfl le_rfl hsa
  have b3 := (opt 𝒞 t Λ).le_of_opNorm_le b1 (T.evolF _ t u)
  have b4 := (opt 𝒞 t (scS a F)).le_of_opNorm_le b2 (T.evolF _ t (u - u'))
  rw [evolF_norm] at b3 b4
  have b5 : C0 * 1 * ‖u - u'‖ ≤ ε / 4 := by
    rw [mul_one]
    calc C0 * ‖u - u'‖ ≤ C0 * (ε / (4 * (C0 + 1))) := mul_le_mul_of_nonneg_left hu1 hC0
      _ ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  refine (norm_add_le _ _).trans ?_
  have b6 : (D * (B * e) + C1 * 1 * t ^ (-(P.δ / 4))) * ‖u‖ = D * (B * e) * ‖u‖ + C1 * 1 * t ^ (-(P.δ / 4)) * ‖u‖ := by ring
  rw [b6] at b3
  linarith

end

end IsingCompleteness.Vel
