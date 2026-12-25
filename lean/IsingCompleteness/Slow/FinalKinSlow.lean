-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalKinLF

/-!
# The spread of a slow vector is small in the mean

`SlowAt` speaks about calculi whose parameter `ε₂` is small compared with the resolution. `smallP` makes this parameter small, and `Compatible` compares the two calculi at the resolution itself, where both apply.
`slow_mean`: for a late vector `u'` near a slow vector `u` the mean of the spread at the resolution `κ t` is at most a multiple of the distance of `u` and `u'`, up to every `ζ > 0`.
-/

@[expose] public section

namespace IsingCompleteness.Fin6
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

namespace Kin

/-! ### Larger scales -/

section
variable {n : ℕ} {m Y : ℝ}

theorem norm_scaleX_le' {b : ℝ} (hb : 1 ≤ b) : ‖Virial.scaleX n b‖ ≤ b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun u => ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))).2 fun c => ?_
  rw [Virial.scaleX_apply]
  have h := norm_le_pi_norm u c
  have h1 : ‖u‖ ≤ b * ‖u‖ := le_mul_of_one_le_left (norm_nonneg _) hb
  refine max_le (((norm_pt_le (u c)).1.trans h).trans h1) (max_le (((norm_pt_le (u c)).2.1.trans h).trans h1) ?_)
  change ‖b • (u c).2.2‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left ((norm_pt_le _).2.2.trans h) (by linarith)

/-- The derivatives in units of the larger scale `b L`. -/
theorem db_upscale {f : (Fin n → Pt) → ℝ} {M : ℕ → ℝ} {L b : ℝ} {l : Fin n → Pt} (hb : 1 ≤ b) (h : DB M (fun u => f (movePts L l u)) 0) : DB (fun N => M N * b ^ N) (fun u => f (movePts (b * L) l u)) 0 := by
  have e : (fun u => f (movePts (b * L) l u)) = fun u => (fun u => f (movePts L l u)) (Virial.scaleX n b u) := by
    funext u
    congr 1
    funext c
    simp only [movePts, Virial.scaleX_apply, smul_smul, mul_comm L b]
  rw [e]
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => f (movePts L l u)) (Virial.scaleX n b 0) := by rw [map_zero]; exact h.1
  refine ⟨h1.comp 0 (Virial.scaleX n b).contDiff.contDiffAt, fun N => ?_⟩
  rw [iteratedFDeriv_comp_clm (Virial.scaleX n b) h1 N, map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (h.2 N) (pow_le_pow_left₀ (norm_nonneg _) (norm_scaleX_le' hb) N) (pow_nonneg (norm_nonneg _) _) (h.nonneg N)

theorem rf_upscale {K : ℕ → ℝ} {s L A b : ℝ} {f : ∀ n, (Fin n → Pt) → ℝ} (hb : 1 ≤ b) (h : Virial.RF m Y K s L A f) : Virial.RF m Y (fun N => K N * b ^ N) (s / b) (b * L) A f := by
  have hb0 : 0 < b := by linarith
  refine ⟨fun N => mul_nonneg (h.nn N) (pow_nonneg hb0.le _), h.amp, h.perm, fun n l hl => (db_upscale hb (h.db n l hl)).mono fun N => le_of_eq (by ring), fun n n' π l l' hπ hM hl hd => h.merge n n' π l l' hπ hM hl fun i j hij => (hd i j hij).trans (le_of_eq ?_)⟩
  field_simp

/-- The spread is smaller at a larger resolution. -/
theorem spread_mono {Z : Cut} {c C r r' : ℝ} (h : FarH Z m Y c C) (hr : 0 < r) (hr' : 0 < r') (hrr : C * r < c * r') {l : Fin n → Pt} (hl : Adm m Y l) : Z.spread r' l ≤ Z.spread r l := by
  have h1 : 0 ≤ Z.one r' l := wt_nonneg _ _ _ _
  unfold Cut.spread
  by_cases h0 : Z.one r l = 0
  · rw [h0]; linarith
  · rw [Virial.one_eq_one h hr' hl fun i j => (Virial.dist_of_one h hr hl h0 i j).trans hrr.le]
    linarith [Virial.one_le_one (Z := Z) hr l]

end

/-! ### Small parameters -/

/-- The parameters with a smaller `ε₂`. -/
noncomputable def smallP (P : CalcParam) (b : ℝ) (hb : 0 < b) : CalcParam :=
  { m := P.m
    Y := P.Y
    δ := P.δ
    ε₀ := min P.ε₂ b / 4
    ε₂ := min P.ε₂ b
    m_pos := P.m_pos
    Y_large := P.Y_large
    δ_pos := P.δ_pos
    δ_small := P.δ_small
    ε₀_pos := by have := P.ε₀_pos; have := P.ε₀_small; have : 0 < min P.ε₂ b := lt_min (by linarith) hb; positivity
    ε₀_small := by linarith }

theorem CutFits.smallP {Z : Cut} {P : CalcParam} {c C : ℝ} (h : CutFits Z P c C) {b : ℝ} (hb : 0 < b) : CutFits Z (smallP P b hb) c C :=
  ⟨h.c_pos, h.c_le, h.C_ge, h.far, (min_le_left _ _).trans h.sep, h.noise⟩

/-! ### Means -/

theorem mean_split {f : ℝ → ℝ} (hf : Continuous f) {t ε₁ a b : ℝ} (ht : 0 < t) (h0 : 0 ≤ ε₁) (h1 : ε₁ ≤ 1) (hb : 0 ≤ b) (ha' : ∀ s ∈ Set.Icc 0 (ε₁ * t), f s ≤ a) (hb' : ∀ s ∈ Set.Icc (ε₁ * t) t, f s ≤ b) :
    mean t f ≤ ε₁ * a + b := by
  have h2 : 0 ≤ ε₁ * t := by positivity
  have h3 : ε₁ * t ≤ t := mul_le_of_le_one_left ht.le h1
  have e1 := intervalIntegral.integral_mono_on h2 (hf.intervalIntegrable (μ := volume) 0 (ε₁ * t)) (continuous_const.intervalIntegrable 0 (ε₁ * t)) ha'
  have e2 := intervalIntegral.integral_mono_on h3 (hf.intervalIntegrable (μ := volume) (ε₁ * t) t) (continuous_const.intervalIntegrable (ε₁ * t) t) hb'
  rw [intervalIntegral.integral_const, smul_eq_mul] at e1 e2
  unfold mean
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (ε₁ * t)) (hf.intervalIntegrable (ε₁ * t) t), inv_mul_le_iff₀ ht]
  have h4 : 0 ≤ ε₁ * t * b := by positivity
  nlinarith

section
variable {Z : Cut} {P : CalcParam} {c C : ℝ} {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

/-- The spread at the resolution `κ t` at the time `s`, if `s` is not much smaller than `t`. -/
theorem slow_point (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (h𝒦 : Compatible Em 𝒦) (hm : P.m = T.m) (h : CutFits Z P c C) {c₀ y : ℝ} (hc₀ : 0 < c₀) (hy : 8 * y ≤ P.Y) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ Dη Dn Ln : ℝ, 0 ≤ Dη ∧ 0 ≤ Dn ∧ (∀ t : ℝ, Ln ≤ κ * t → IsCell (κ * t) (ballReg (4 * t ^ (1 + P.δ))) → ∀ (u' : T.Fam Idx.one) (s : ℝ), ‖u'‖ ≤ 1 → Virial.yF (𝒦 P hm) Z (ballReg (4 * t ^ (1 + P.δ))) (κ * t) u' s ≤ Dn) ∧
      ∀ u : T.H, SlowAt 𝒦 c₀ y u → ∀ u' : T.Fam Idx.one, Late Em P u' → ∀ η : ℝ, ‖T.toFam u - u'‖ ≤ η → ∀ ζ > 0, ∀ ε₁ > 0, ε₁ ≤ 1 →
        ∀ᶠ s in atTop, ∀ t, s ≤ t → ε₁ * t ≤ s → Virial.yF (𝒦 P hm) Z (ballReg (4 * t ^ (1 + P.δ))) (κ * t) u' s ≤ Dη * η + ζ := by
  have hF := h.farH
  have hc := h.c_pos
  have hC : 1 ≤ C := h.C_ge
  have hδ := P.δ_pos
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  -- the resolution `e s`
  obtain ⟨e, he⟩ : ∃ e, e = c * κ / (2 * C) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have heκ : C * e < c * κ := by
    rw [he, show C * (c * κ / (2 * C)) = c * κ / 2 by field_simp]
    linarith [mul_pos hc hκ]
  have heκ' : e ≤ κ := by
    have h1 : e ≤ C * e := le_mul_of_one_le_left he0.le hC
    have h2 : c * κ ≤ κ := mul_le_of_le_one_left hκ.le h.c_le
    linarith
  have he1 : e ≤ 1 := heκ'.trans hκ1
  have hei : 1 ≤ e⁻¹ := (one_le_inv₀ he0).2 he1
  -- the small parameters
  have hb : 0 < min (c₀ * c * e) (c * e) := lt_min (by positivity) (by positivity)
  let P' : CalcParam := smallP P (min (c₀ * c * e) (c * e)) hb
  have hm' : P'.m = T.m := hm
  have hfit' : CutFits Z P' c C := CutFits.smallP h hb
  have hε₂' : P'.ε₂ ≤ c₀ * c * e := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂'' : P'.ε₂ ≤ c * e := (min_le_right _ _).trans (min_le_right _ _)
  have hs' : P'.ε₀ ≤ c * e := by linarith [P'.ε₀_small, P'.ε₀_pos]
  have hs : P.ε₀ ≤ c := by linarith [P.ε₀_small, h.sep, P.ε₀_pos]
  have hsc' : P'.ε₀ ≤ c := hs'.trans (mul_le_of_le_one_right hc.le he1)
  -- the functions
  obtain ⟨K, -, hK⟩ := Virial.exists_weights_RF hF
  have hKn : ∀ N, 0 ≤ K N := (hK 1 1 one_pos le_rfl).1.nn
  let K₁ : ℕ → ℝ := fun N => K N * e⁻¹ ^ N
  have hKK : ∀ N, K N ≤ K₁ N := fun N => le_mul_of_one_le_right (hKn N) (one_le_pow₀ hei)
  have hup : ∀ s : ℝ, 0 < s → Virial.RF P.m P.Y K₁ (c * e) s 1 (fun _ l => Z.spread (e * s) l) := fun s hs0 => by
    have h1 := rf_upscale hei (hK (e * s) (e * s) (by positivity) le_rfl).1
    rw [div_inv_eq_mul, inv_mul_cancel_left₀ he0.ne'] at h1
    exact h1
  -- the constants that do not depend on the vectors
  let 𝒞 := 𝒦 P hm
  let 𝒞' := 𝒦 P' hm'
  obtain ⟨Dn, Ln, hDn, hLn, hnorm⟩ := Virial.exists_op_norm 𝒞 K hs
  obtain ⟨Dn', Ln', hDn', hLn', hnorm'⟩ := Virial.exists_op_norm 𝒞' K₁ (s := c * e) hs'
  refine ⟨2 * Dn', Dn, Ln, by positivity, hDn, fun t hLt hB u' s hu' => ?_, fun u hu u' hu' η hη ζ hζ ε₁ hε₁ hε₁1 => ?_⟩
  · have h1 := Virial.qf_le 𝒞 (κ * t) (ballReg (4 * t ^ (1 + P.δ))) (fun _ l => Z.spread (κ * t) l) (T.evolF Idx.one s u')
    have h2 := hnorm (κ * t) hLt Idx.one _ 1 _ (hK (κ * t) (κ * t) (by linarith) le_rfl).1 hB
    have h3 : ‖T.evolF Idx.one s u'‖ ≤ 1 := by rw [evolF_norm]; exact hu'
    refine ((le_abs_self _).trans h1).trans ?_
    calc _ ≤ (Dn * 1) * 1 ^ 2 := by gcongr
      _ = Dn := by ring
  obtain ⟨hu1, c', hc', t₁, hlate⟩ := hu'
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  -- the constants that depend on the rate of the late vector
  obtain ⟨Ds, L₁, hDs, hL₁, hscale⟩ := Virial.exists_qf_scale 𝒞 K hs c' hc'
  obtain ⟨Dm, L₂, hDm, hL₂, hmono⟩ := exists_mono 𝒞 K hs c' hc'
  obtain ⟨Cr, L₃, hreg⟩ := 𝒞.region K c' hc' 1
  obtain ⟨Cc, L₄, hcomp⟩ := h𝒦 P P' hm hm' K₁ c' hc' 1
  obtain ⟨Cs, L₅, hscale'⟩ := calc_scale 𝒞' K₁ c' hc' 1
  obtain ⟨L₆, ht1⟩ := Tame.diag P 𝒞.r₀ 𝒞.r₀_pos.le
  obtain ⟨L₇, ht2⟩ := Tame.diag P P.ε₀ P.ε₀_pos.le
  obtain ⟨L₈, ht3⟩ := Tame.diag P' P'.ε₀ P'.ε₀_pos.le
  obtain ⟨L₉, ht4⟩ := Tame.diag P' 𝒞'.r₀ 𝒞'.r₀_pos.le
  -- the errors
  let slow : ℝ → ℝ := fun s => ‖𝒞'.op s (ballReg (4 * s ^ (1 + P'.δ))) (Sym.diag fun _ _ _ l => (Z.spread (e * s) l : ℂ)) (T.toFam (T.U (0, 0, -s) u))‖
  have hslow : Tendsto slow atTop (nhds 0) := hu.2.2 e he0 Z P' hm' c C hfit' hy hε₂'
  let E : ℝ → ℝ := fun s => 3 * Dn * Real.exp (-(s ^ (P.δ / 5))) + Ds * (e * s)⁻¹ + 2 * Dm * (e * s) ^ (-(P.δ / 2)) + 2 * (4 * (|Cr| + |Cc| + |Cs|) * (e * s)⁻¹ + Dn' * Real.exp (-(s ^ (P.δ / 5))) + slow s)
  have hes : Tendsto (fun s : ℝ => e * s) atTop atTop := tendsto_id.const_mul_atTop he0
  have hE : Tendsto E atTop (nhds 0) := by
    have a1 : Tendsto (fun s : ℝ => Real.exp (-(s ^ (P.δ / 5)))) atTop (nhds 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop (by positivity))
    have a2 : Tendsto (fun s : ℝ => (e * s)⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero.comp hes
    have a3 : Tendsto (fun s : ℝ => (e * s) ^ (-(P.δ / 2))) atTop (nhds 0) := (tendsto_rpow_neg_atTop (by positivity)).comp hes
    have := (((a1.const_mul (3 * Dn)).add (a2.const_mul Ds)).add (a3.const_mul (2 * Dm))).add ((((a2.const_mul (4 * (|Cr| + |Cc| + |Cs|))).add (a1.const_mul Dn')).add hslow).const_mul 2)
    have h0 : 3 * Dn * 0 + Ds * 0 + 2 * Dm * 0 + 2 * (4 * (|Cr| + |Cc| + |Cs|) * 0 + Dn' * 0 + 0) = (0 : ℝ) := by ring
    rw [h0] at this
    exact this
  -- the conditions on the time
  have hpe : 0 < e ^ (1 / 100 : ℝ) := by positivity
  have hpe' : 0 < e ^ (1 / 40 : ℝ) := by positivity
  let Λ : ℝ := Ln + L₁ + L₂ + |L₃| + |L₄| + |L₅| + |L₆| + |L₇| + |L₈| + |L₉|
  filter_upwards [hE.eventually (ge_mem_nhds hζ), eventually_ge_atTop t₁, eventually_ge_atTop 1, eventually_ge_atTop Ln', hes.eventually_ge_atTop Λ,
    Virial.ev_exp (1 + P.δ) (4 * (1 / ε₁) ^ (1 + P.δ)) hpe (show (0 : ℝ) < 1 / 100 by norm_num), Virial.ev_exp 1 (1 / ε₁) hpe' (show (0 : ℝ) < 1 / 40 by norm_num)] with s b1 b2 b3 b4 b5 b6 b7 t hst hts
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have ht2s : t ≤ 1 / ε₁ * s := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hε₁]; linarith
  have hεi : 1 ≤ 1 / ε₁ := (one_le_div hε₁).2 hε₁1
  -- the scales
  obtain ⟨L, hL⟩ : ∃ L, L = e * s := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have hLs : L ≤ s := by rw [hL]; exact mul_le_of_le_one_left hs0.le he1
  have hLR : L ≤ κ * t := by rw [hL]; exact mul_le_mul heκ' hst hs0.le hκ.le
  have b5' : Ln + L₁ + L₂ + |L₃| + |L₄| + |L₅| + |L₆| + |L₇| + |L₈| + |L₉| ≤ L := by rw [hL]; exact b5
  have p3 := abs_nonneg L₃
  have p4 := abs_nonneg L₄
  have p5 := abs_nonneg L₅
  have p6 := abs_nonneg L₆
  have p7 := abs_nonneg L₇
  have p8 := abs_nonneg L₈
  have p9 := abs_nonneg L₉
  have g0 : Ln ≤ L := by linarith
  have g1 : L₁ ≤ L := by linarith
  have g2 : L₂ ≤ L := by linarith
  have g3 : L₃ ≤ L := by linarith [le_abs_self L₃]
  have g4 : L₄ ≤ L := by linarith [le_abs_self L₄]
  have g5 : L₅ ≤ L := by linarith [le_abs_self L₅]
  have g6 : L₆ ≤ L := by linarith [le_abs_self L₆]
  have g7 : L₇ ≤ L := by linarith [le_abs_self L₇]
  have g8 : L₈ ≤ L := by linarith [le_abs_self L₈]
  have g9 : L₉ ≤ L := by linarith [le_abs_self L₉]
  have hL1 : 1 ≤ L := hLn.trans g0
  have hR0 : 0 < κ * t := by positivity
  have hexp1 : e ^ (1 / 100 : ℝ) * s ^ (1 / 100 : ℝ) = L ^ (1 / 100 : ℝ) := by rw [hL, Real.mul_rpow he0.le hs0.le]
  have hexp2 : e ^ (1 / 40 : ℝ) * s ^ (1 / 40 : ℝ) = L ^ (1 / 40 : ℝ) := by rw [hL, Real.mul_rpow he0.le hs0.le]
  rw [hexp1] at b6
  rw [hexp2, Real.rpow_one] at b7
  have hrad : ∀ x, 0 ≤ x → x ≤ 1 / ε₁ * s → 4 * x ^ (1 + P.δ) ≤ Real.exp (2 * L ^ (1 / 100 : ℝ)) := fun x hx0 hx => by
    calc 4 * x ^ (1 + P.δ) ≤ 4 * (1 / ε₁ * s) ^ (1 + P.δ) := by gcongr
      _ = 4 * (1 / ε₁) ^ (1 + P.δ) * s ^ (1 + P.δ) := by rw [Real.mul_rpow (by positivity) hs0.le]; ring
      _ ≤ Real.exp (L ^ (1 / 100 : ℝ)) := b6
      _ ≤ _ := Real.exp_le_exp.2 (by linarith [Real.rpow_nonneg hL0.le (1 / 100 : ℝ)])
  have hss : s ≤ 1 / ε₁ * s := le_mul_of_one_le_left hs0.le hεi
  have hBt : IsCell L (ballReg (4 * t ^ (1 + P.δ))) := (ballReg_ball _).isCell (hrad t ht0.le ht2s)
  have hBs : IsCell L (ballReg (4 * s ^ (1 + P.δ))) := (ballReg_ball _).isCell (hrad s hs0.le hss)
  have hRe : κ * t ≤ Real.exp (L ^ (1 / 40 : ℝ)) := ((mul_le_of_le_one_left ht0.le hκ1).trans ht2s).trans b7
  have hse : s ≤ Real.exp (L ^ (1 / 40 : ℝ)) := hss.trans b7
  -- the state
  obtain ⟨u'', hst'', hnear⟩ := hlate s b2 s hs0.le (by linarith)
  set w := T.evolF Idx.one s u' with hw
  set ϵ := Real.exp (-(s ^ (P.δ / 5))) with hϵ
  have hpow : ∀ x, s ≤ x → 2 * s ^ (1 + P.δ) ≤ 4 * x ^ (1 + P.δ) := fun x hx => by
    have h1 : s ^ (1 + P.δ) ≤ x ^ (1 + P.δ) := Real.rpow_le_rpow hs0.le hx (by linarith)
    have h2 : 0 ≤ s ^ (1 + P.δ) := by positivity
    linarith
  have hstate : ∀ x, s ≤ x → IsState Em c' L (P.Y / 2) 4 (ballReg (4 * x ^ (1 + P.δ))) u'' := fun x hx =>
    Virial.state_weaken (Virial.state_mono hst'' fun _ z hz => le_trans (show dist z.2 0 ≤ 2 * s ^ (1 + P.δ) from hz) (hpow x hx)) (by gcongr) (by linarith) (by norm_num)
  have hun : ‖u''‖ ≤ 2 := hst''.norm
  have hwn : ‖w‖ ≤ 1 := by rw [hw, evolF_norm]; exact hu1
  have hϵ0 : 0 < ϵ := Real.exp_pos _
  -- the symbol at the resolution `L`
  have rL : Virial.RF P.m P.Y K c L 1 (fun _ l => Z.spread L l) := (hK L L hL0 le_rfl).1
  have rR : Virial.RF P.m P.Y K c L 1 (fun _ l => Z.spread (κ * t) l) := (hK L (κ * t) hL0 hLR).1
  have rRR : Virial.RF P.m P.Y K c (κ * t) 1 (fun _ l => Z.spread (κ * t) l) := (hK (κ * t) (κ * t) hR0 le_rfl).1
  let Ψ : Sym Idx.one Idx.one := Virial.dg Idx.one fun _ l => Z.spread L l
  have y1 : IsSym P K L 1 Ψ := Virial.rf_isSym rL hs hL1 Idx.one
  have y1' : IsSym P K₁ L 1 Ψ := y1.mono hKK
  have y2 : IsSym P' K₁ L 1 Ψ := (Virial.rf_isSym (P := P') (K := K) rL hsc' hL1 Idx.one).mono hKK
  have rs : Virial.RF P'.m P'.Y K₁ (c * e) s 1 (fun _ l => Z.spread L l) := by rw [hL]; exact hup s hs0
  have y3 : IsSym P' K₁ s 1 Ψ := Virial.rf_isSym (P := P') rs hs' b3 Idx.one
  -- (1) the state in place of the vector
  have k1 := (abs_le.1 (Virial.qf_sub_le 𝒞 (κ * t) (ballReg (4 * t ^ (1 + P.δ))) (fun _ l => Z.spread (κ * t) l) w u'')).2
  have k1' : ‖𝒞.op (κ * t) (ballReg (4 * t ^ (1 + P.δ))) (Virial.dg Idx.one fun _ l => Z.spread (κ * t) l)‖ * (‖w‖ + ‖u''‖) * ‖w - u''‖ ≤ 3 * Dn * ϵ := by
    have h2 := hnorm (κ * t) (g0.trans hLR) Idx.one (ballReg (4 * t ^ (1 + P.δ))) 1 _ rRR (Virial.cell_mono hBt hL0.le hLR)
    calc _ ≤ (Dn * 1) * (1 + 2) * ϵ := by gcongr
      _ = _ := by ring
  -- (2) the scale
  have k2 := (abs_le.1 (hscale L g1 (κ * t) Idx.one (ballReg (4 * t ^ (1 + P.δ))) u'' 1 _ hLR hRe rRR hBt (hstate t hst))).2
  -- (3) the resolution
  have k3 := hmono L g2 Idx.one (ballReg (4 * t ^ (1 + P.δ))) u'' 1 1 _ _ (LF.of_RF rR Idx.one) (LF.of_RF rL Idx.one) (fun _ n _ l hl _ => spread_mono hF hL0 hR0 (by
    calc C * L = (C * e) * s := by rw [hL]; ring
      _ < (c * κ) * s := mul_lt_mul_of_pos_right heκ hs0
      _ ≤ (c * κ) * t := by gcongr
      _ = _ := by ring) hl) hBt (hstate t hst)
  have k3' : Virial.qf 𝒞 L (ballReg (4 * t ^ (1 + P.δ))) (fun _ l => Z.spread (κ * t) l) u'' ≤ qf (𝒞.op L (ballReg (4 * t ^ (1 + P.δ))) Ψ) u'' + Dm * (1 + 1) * L ^ (-(P.δ / 2)) := k3
  -- (4) the norm
  have k4 : qf (𝒞.op L (ballReg (4 * t ^ (1 + P.δ))) Ψ) u'' ≤ 2 * ‖𝒞.op L (ballReg (4 * t ^ (1 + P.δ))) Ψ u''‖ :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hun (norm_nonneg _)))
  -- (5) the regions
  have hpw : L ^ (-((1 : ℕ) : ℝ)) = L⁻¹ := by rw [Nat.cast_one, Real.rpow_neg_one]
  have hLi : 0 ≤ L⁻¹ := by positivity
  have hle : ∀ D : ℝ, D * 1 * 4 * L⁻¹ ≤ 4 * |D| * L⁻¹ := fun D => by
    have := mul_le_mul_of_nonneg_right (le_abs_self D) hLi
    linarith
  have k5 := hreg L g3 Idx.one Idx.one Ψ 1 (ballReg (4 * t ^ (1 + P.δ))) (ballReg (4 * s ^ (1 + P.δ))) u'' (P.Y / 2) 4 y1 hBt hBs (ht1 L g6 Idx.one _ _ hBt) (ht1 L g6 Idx.one _ _ hBs) (by linarith) (hstate t hst) (hstate s le_rfl)
  -- (6) the parameters
  have k6 := hcomp L g4 Idx.one Idx.one Ψ 1 (ballReg (4 * s ^ (1 + P.δ))) u'' (P.Y / 2) 4 y1' y2 hBs (ht2 L g7 Idx.one _ _ hBs) (ht3 L g8 Idx.one _ _ hBs) (by linarith) (show P.Y / 2 ≤ P.Y by linarith) (hstate s le_rfl)
  -- (7) the scale of the time
  have k7 := hscale' L g5 s Idx.one Idx.one Ψ 1 (ballReg (4 * s ^ (1 + P.δ))) u'' (P.Y / 2) 4 hLs hse y2 y3 hBs (fun M hM _ => ht4 M (g9.trans hM) Idx.one _ _ (Virial.cell_mono hBs hL0.le hM)) (show P.Y / 2 ≤ P.Y by linarith) (hstate s le_rfl)
  rw [hpw] at k5 k6 k7
  -- (8) the slow vector
  have k8 : ‖𝒞'.op s (ballReg (4 * s ^ (1 + P.δ))) Ψ u'' - 𝒞'.op s (ballReg (4 * s ^ (1 + P.δ))) Ψ (T.evolF Idx.one s (T.toFam u))‖ ≤ Dn' * (ϵ + η) := by
    rw [← map_sub]
    have h2 := hnorm' s b4 Idx.one (ballReg (4 * s ^ (1 + P.δ))) 1 _ rs (Virial.cell_mono hBs hL0.le hLs)
    have h3 : ‖u'' - T.evolF Idx.one s (T.toFam u)‖ ≤ ϵ + η := by
      have h4 : u'' - T.evolF Idx.one s (T.toFam u) = -(w - u'') - T.evolF Idx.one s (T.toFam u - u') := by rw [map_sub, hw]; abel
      rw [h4]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, evolF_norm]
      exact add_le_add hnear hη
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ (Dn' * 1) * (ϵ + η) := mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have k9 : ‖𝒞'.op s (ballReg (4 * s ^ (1 + P.δ))) Ψ (T.evolF Idx.one s (T.toFam u))‖ = slow s := by
    rw [evolF_toFam]
    simp only [slow, Ψ, Virial.dg, hL]
    rfl
  -- the sum
  have k10 : ‖𝒞.op L (ballReg (4 * t ^ (1 + P.δ))) Ψ u''‖ ≤ 4 * (|Cr| + |Cc| + |Cs|) * L⁻¹ + Dn' * (ϵ + η) + slow s := by
    set v₁ := 𝒞.op L (ballReg (4 * t ^ (1 + P.δ))) Ψ u''
    set v₂ := 𝒞.op L (ballReg (4 * s ^ (1 + P.δ))) Ψ u''
    set v₃ := 𝒞'.op L (ballReg (4 * s ^ (1 + P.δ))) Ψ u''
    set v₄ := 𝒞'.op s (ballReg (4 * s ^ (1 + P.δ))) Ψ u''
    set v₅ := 𝒞'.op s (ballReg (4 * s ^ (1 + P.δ))) Ψ (T.evolF Idx.one s (T.toFam u))
    have q1 : v₁ = (v₁ - v₂) + (v₂ - v₃) + -(v₄ - v₃) + (v₄ - v₅) + v₅ := by abel
    have q2 : ‖v₁‖ ≤ ‖v₁ - v₂‖ + ‖v₂ - v₃‖ + ‖v₄ - v₃‖ + ‖v₄ - v₅‖ + ‖v₅‖ := by
      conv_lhs => rw [q1]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_neg _).le)) le_rfl)) le_rfl)
    rw [k9] at q2
    have q3 := k5.trans (hle Cr)
    have q4 := k6.trans (hle Cc)
    have q5 := k7.trans (hle Cs)
    linarith
  have b1' : 3 * Dn * ϵ + Ds * L⁻¹ + 2 * Dm * L ^ (-(P.δ / 2)) + 2 * (4 * (|Cr| + |Cc| + |Cs|) * L⁻¹ + Dn' * ϵ + slow s) ≤ ζ := by rw [hL]; exact b1
  have k2' : Ds * 1 / L = Ds * L⁻¹ := by rw [mul_one, div_eq_mul_inv]
  rw [k2'] at k2
  change Virial.qf 𝒞 (κ * t) (ballReg (4 * t ^ (1 + P.δ))) (fun _ l => Z.spread (κ * t) l) w ≤ 2 * Dn' * η + ζ
  linarith

/-- **The spread of a slow vector is small in the mean.** -/
theorem slow_mean (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) (h𝒦 : Compatible Em 𝒦) (hm : P.m = T.m) (h : CutFits Z P c C) {c₀ y : ℝ} (hc₀ : 0 < c₀) (hy : 8 * y ≤ P.Y) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ Dη : ℝ, 0 ≤ Dη ∧ ∀ u : T.H, SlowAt 𝒦 c₀ y u → ∀ u' : T.Fam Idx.one, Late Em P u' → ∀ η : ℝ, ‖T.toFam u - u'‖ ≤ η → ∀ ζ > 0,
      ∀ᶠ t in atTop, mean t (Virial.yF (𝒦 P hm) Z (ballReg (4 * t ^ (1 + P.δ))) (κ * t) u') ≤ Dη * η + ζ := by
  obtain ⟨Dη, Dn, Ln, hDη, hDn, h1, h2⟩ := slow_point 𝒦 h𝒦 hm h hc₀ hy hκ hκ1
  refine ⟨Dη, hDη, fun u hu u' hu' η hη ζ hζ => ?_⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  obtain ⟨ε₁, hε₁, hε₁1, hε₁2⟩ : ∃ ε₁ > 0, ε₁ ≤ 1 ∧ ε₁ * Dn ≤ ζ / 2 := by
    refine ⟨min 1 (ζ / (2 * (Dn + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc _ ≤ ζ / (2 * (Dn + 1)) * Dn := by gcongr; exact min_le_right _ _
      _ = ζ / 2 * (Dn / (Dn + 1)) := by field_simp
      _ ≤ ζ / 2 := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨s₀, h3⟩ := eventually_atTop.1 (h2 u hu u' hu' η hη (ζ / 2) (by positivity) ε₁ hε₁ hε₁1)
  have hpκ : 0 < κ ^ (1 / 100 : ℝ) := by positivity
  filter_upwards [eventually_ge_atTop (s₀ / ε₁), eventually_ge_atTop (Ln / κ), eventually_gt_atTop 0, Virial.ev_exp (1 + P.δ) 4 hpκ (show (0 : ℝ) < 1 / 100 by norm_num)] with t a1 a2 a3 a4
  rw [div_le_iff₀ hε₁] at a1
  rw [div_le_iff₀ hκ] at a2
  have hcell : IsCell (κ * t) (ballReg (4 * t ^ (1 + P.δ))) := (ballReg_ball _).isCell (a4.trans (Real.exp_le_exp.2 (by
    rw [← Real.mul_rpow hκ.le a3.le]
    linarith [Real.rpow_nonneg (mul_pos hκ a3).le (1 / 100 : ℝ)])))
  have h4 := mean_split (f := Virial.yF (𝒦 P hm) Z (ballReg (4 * t ^ (1 + P.δ))) (κ * t) u') (Virial.yF_continuous _ _ _) a3 hε₁.le hε₁1 (b := Dη * η + ζ / 2) (by positivity)
    (fun s _ => h1 t (by linarith) hcell u' s hu'.1) fun s hs => h3 s (by linarith [hs.1]) t hs.2 hs.1
  linarith

end

end Kin

end IsingCompleteness.Fin6
