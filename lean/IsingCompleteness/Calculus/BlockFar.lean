-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.BlockOrb

/-!
# Boosts by angles that are larger than the inverse of the scale

A boost by the angle `c / ρ` keeps vectors in balls of radius `ρ` localized, and the part outside grows by an additive negligible amount only (`boost_step`): the vector is cut to its region and to its energies before the boost, and both change it by the part outside only. So `L^{3/5}` such steps can be done one after
the other, and a boost by the angle `L^{-1/2 + 2/1000}` keeps vectors localized in balls of twice the radius .
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter LimB

namespace Blk

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-! ### The reading in the same copies -/

theorem isReading_id {ι : Type} [Fintype ι] (k : ℕ) (B : Set (ι × Plane)) : S.IsReading k (id : ι → ι) B (S.EB k B) := by
  refine ⟨ContinuousLinearMap.ext fun f => Clus.EB_idem S k B f, fun g hg _ f hf => ?_⟩
  rw [(EB_eq_self_iff S k B f).2 ⟨g, hg, hf⟩]
  exact hf

theorem Kread_id {ι : Type} [Fintype ι] (B : Set (ι × Plane)) : S.Kread ω (id : ι → ι) B = S.KE ω B := by
  unfold ScalingSequence.Kread ScalingSequence.KE
  congr 1
  funext k
  exact Clus.readN_eq (isReading_id k B)

/-! ### The cutoff of the energies -/

variable (T) in
/-- A function of the energy that inverts `e^{-H}` on occupied vectors with energies at most `Y`. -/
theorem exists_cut (Y : ℝ) (hY : T.m ≤ Y) : ∃ (Λ : ℝ) (ψ : ℝ → ℝ), 1 ≤ Λ ∧ ψ ∈ Gevrey Λ (T.m / 4) (2 * Y) ∧ Continuous ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioi 0 ∧ Continuous (ofEnergy ψ) ∧ (∀ t, ‖ofEnergy ψ t‖ ≤ Real.exp (2 * Y)) ∧ (∀ t, ‖t * ofEnergy ψ t‖ ≤ 1) ∧
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (y : T.HH ι), T.Occupied y → EnergiesIn (T.stepH ι) (Set.Iic Y) y → T.stepH ι (funOf ψ (T.stepH ι) y) = y := by
  have hm := T.m_pos
  obtain ⟨A, φ, hA, hφ, hφ01, hφ1⟩ := exists_gevrey_cutoff (T.m / 4) (T.m / 2) Y (2 * Y) (by linarith) (by linarith) (by linarith)
  set ψ : ℝ → ℝ := fun E => φ E * Real.exp E with hψdef
  set Λ := (1 + A) * Real.exp |2 * Y| with hΛ
  have hψ : ψ ∈ Gevrey Λ (T.m / 4) (2 * Y) := gevrey_exp (by linarith) hφ
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (abs_nonneg _))
  have hf := Clus.continuous_ofEnergy (by linarith : 0 < T.m / 4) hψ
  have hψc : Continuous ψ := hψ.1.continuous
  have hψs : HasCompactSupport ψ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hψ.2.1
  have hψ0 : tsupport ψ ⊆ Set.Ioi 0 := hψ.2.1.trans fun E hE => lt_of_lt_of_le (by linarith) hE.1
  refine ⟨Λ, ψ, hΛ1, hψ, hψc, hψs, hψ0, hf, fun t => ?_, fun t => ?_, fun ι _ _ y hy hyE => ?_⟩
  · unfold ofEnergy
    split_ifs with ht
    · rw [norm_zero]; positivity
    · set E := -Real.log t
      by_cases hE : ψ E = 0
      · rw [hE, norm_zero]; positivity
      · have h1 : E ∈ Set.Icc (T.m / 4) (2 * Y) := hψ.2.1 (subset_tsupport _ hE)
        rw [Real.norm_of_nonneg (mul_nonneg (hφ01 E).1 (Real.exp_nonneg _))]
        exact (mul_le_of_le_one_left (Real.exp_nonneg _) (hφ01 E).2).trans (Real.exp_le_exp.2 h1.2)
  · unfold ofEnergy
    split_ifs with ht
    · rw [mul_zero, norm_zero]; exact zero_le_one
    · have ht' : 0 < t := not_le.1 ht
      have h1 : t * ψ (-Real.log t) = φ (-Real.log t) := by
        rw [hψdef]; simp only
        rw [Real.exp_neg, Real.exp_log ht']; field_simp
      rw [h1, Real.norm_of_nonneg (hφ01 _).1]
      exact (hφ01 _).2
  · set A₀ := T.stepH ι with hA₀
    have hsa := stepH_selfAdjoint T (ι := ι)
    set B := funOf ψ A₀ with hB
    set h : ℝ → ℝ := fun t => 1 - t * ofEnergy ψ t with hh
    have hhc : Continuous h := continuous_const.sub (continuous_id.mul hf)
    have hh0 : ∀ E, T.m / 2 ≤ E → E ≤ Y → h (Real.exp (-E)) = 0 := fun E h1 h2 => by
      have h3 : ofEnergy ψ (Real.exp (-E)) = Real.exp E := by
        rw [ofEnergy, ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg, hψdef]
        simp only
        rw [hφ1 E ⟨h1, h2⟩, one_mul]
      simp only [hh]
      rw [h3, ← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_self]
    set t₀ := Real.exp (-(T.m / 2)) with ht₀
    set h₁ : ℝ → ℝ := fun t => h (min t t₀) with hh₁
    have hh₁c : Continuous h₁ := hhc.comp (continuous_id.min continuous_const)
    have e1 : cfc h₁ A₀ y = 0 := hyE h₁ hh₁c fun E hE => by
      simp only [hh₁]
      by_cases h4 : T.m / 2 ≤ E
      · rw [min_eq_left (Real.exp_le_exp.2 (neg_le_neg h4))]; exact hh0 E h4 hE
      · rw [min_eq_right (Real.exp_le_exp.2 (by linarith))]; exact hh0 _ le_rfl (by linarith)
    have e2 : cfc (fun t => h t - h₁ t) A₀ y = 0 := cfc_low T hy _ (hhc.sub hh₁c) fun t ht => by
      simp only [hh₁]
      rw [min_eq_left (ht.trans (Real.exp_le_exp.2 (by linarith))), sub_self]
    have e3 : cfc h A₀ y = 0 := by
      rw [cfc_sub h h₁ A₀ hhc.continuousOn hh₁c.continuousOn, sub_apply, e1, sub_zero] at e2
      exact e2
    have e4 : cfc h A₀ = 1 - A₀ * B := by
      rw [hh, cfc_sub (fun _ => 1) (fun t => t * ofEnergy ψ t) A₀ continuous_const.continuousOn (continuous_id.mul hf).continuousOn, cfc_const_one ℝ A₀ hsa,
        cfc_mul (fun t => t) (ofEnergy ψ) A₀ continuous_id.continuousOn hf.continuousOn, cfc_id' ℝ A₀ hsa]
      rfl
    rw [e4] at e3
    have e5 : y - A₀ (B y) = 0 := e3
    exact (sub_eq_zero.1 e5).symm

/-- `e^{-H}` times the inverse has the norm at most one. -/
theorem cut_norm {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {ψ : ℝ → ℝ} (hc : Continuous (ofEnergy ψ)) (h1 : ∀ t, ‖t * ofEnergy ψ t‖ ≤ 1) (A : X →L[ℂ] X) (f : X) : ‖A (funOf ψ A f)‖ ≤ ‖f‖ := by
  by_cases hA : IsSelfAdjoint A
  · have e : A * funOf ψ A = cfc (fun t => t * ofEnergy ψ t) A := by
      rw [cfc_mul (fun t => t) (ofEnergy ψ) A continuous_id.continuousOn hc.continuousOn, cfc_id' ℝ A hA]; rfl
    have h2 : ‖A * funOf ψ A‖ ≤ 1 := by rw [e]; exact norm_cfc_le zero_le_one fun t _ => h1 t
    have h3 := ContinuousLinearMap.le_of_opNorm_le _ h2 f
    rw [one_mul] at h3
    exact h3
  · have e : funOf ψ A = 0 := cfc_apply_of_not_predicate A hA
    rw [e, zero_apply, map_zero, norm_zero]
    exact norm_nonneg _

variable (Em : T.Embedding ω)

/-! ### One step -/

/-- **One boost by a small angle** changes the part outside of the region by a negligible amount. -/
theorem boost_step (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (hY : T.m ≤ Y) : ∃ c > 0, ∀ (N n₁ : ℕ), ∃ C L₀ : ℝ, 0 ≤ C ∧ 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι) (j : Fin 2) (z : ι → Plane) (ρ ε t : ℝ) (y : T.HH ι),
    Fintype.card ι ≤ n₁ → L ^ (1 / 2 : ℝ) ≤ ρ → ρ ≤ L ^ (2 : ℝ) → |t| * ρ ≤ c → T.Occupied y → EnergiesIn (T.stepH ι) (Set.Iic Y) y → OnReg Em (balls z fun _ => ρ) ε y →
      OnReg Em (balls z fun _ => ρ + 2 * L ^ (1 / 4 : ℝ)) (ε + C * L ^ (-(N : ℝ)) * ‖y‖) ((elF T z (i, if j = 0 then 3 else 4)).op t y) := by
  have hm := T.m_pos
  obtain ⟨Λ, ψ, hΛ, hψ, hψc, hψs, hψ0, hof, hK, hK1, hinv⟩ := exists_cut T Y hY
  obtain ⟨C₁, c₁, d₁, hC₁, hc₁, hql⟩ := KE_ql_fun hIn hω (T.m / 4) (2 * Y) (by linarith) (by linarith)
  obtain ⟨c, c', C₂, d₂, hc, hc', hC₂, hadd⟩ := lim_additive Em hIn hω (T.m / 2) (by linarith) (by linarith)
  refine ⟨c / 2, by positivity, fun N n₁ => ?_⟩
  set K := Real.exp (2 * Y) with hKdef
  have hK0 : 0 < K := Real.exp_pos _
  set Q := 25 * 9 * (n₁ : ℝ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- the two exponentials
  obtain ⟨D₁, hD₁, hb₁⟩ := pow_exp_bdd (4 + N) (1 / 8) (c₁ / Real.sqrt Λ) (by norm_num) (by positivity)
  obtain ⟨D₂, hD₂, hb₂⟩ := pow_exp_bdd (4 * c' + N) (1 / 4) (c' * (T.m / 2 * 3 / 4)) (by norm_num) (by positivity)
  have ev : ∀ᶠ L : ℝ in atTop, max (max d₁ d₂) 1 ≤ L ^ (1 / 4 : ℝ) := (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ev
  set E1 := C₁ * Q * Λ ^ 3 * D₁ with hE1
  set E2 := (2 * C₂ * Q) ^ c' * D₂ * K with hE2
  have hE10 : 0 ≤ E1 := by positivity
  have hE20 : 0 ≤ E2 := by positivity
  refine ⟨E1 + E2, max L₁ 1, by positivity, le_max_right _ _, fun L hL ι _ _ i j z ρ ε t y hn hρ hρ2 ht hy hE hreg => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hne : Nonempty ι := ⟨i⟩
  set d := L ^ (1 / 4 : ℝ) with hd
  have hd0 := hL₁ L ((le_max_left _ _).trans hL)
  have hdd₁ : d₁ ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd0
  have hdd₂ : d₂ ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hd0
  have hd1 : 1 ≤ d := (le_max_right _ _).trans hd0
  have hdρ : d ≤ ρ := (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)).trans hρ
  have hρ1 : 1 ≤ ρ := hd1.trans hdρ
  set A₁ := balls z fun _ => ρ with hA₁
  set A₂ := balls z fun _ => ρ + d with hA₂
  have hsub : nbhd d A₁ ⊆ A₂ := nbhd_balls z ρ d
  obtain ⟨p, hp, hpc⟩ := covered_balls z (ρ + d) (by linarith)
  have hA12 : A₁ ⊆ A₂ := balls_mono z (by linarith)
  have hp1 : Covered p A₁ := by
    obtain ⟨b, hb⟩ := hp
    exact ⟨b, fun x hx => hb x (hA12 hx)⟩
  have hpQ : (p : ℝ) ≤ Q * L ^ (4 : ℝ) := by
    have h1 : 1 + (ρ + d) ≤ 3 * L ^ (2 : ℝ) := by linarith
    have h2 : (Fintype.card ι : ℝ) ≤ n₁ := by exact_mod_cast hn
    have h3 : (L ^ (2 : ℝ)) ^ 2 = L ^ (4 : ℝ) := by rw [← Real.rpow_mul_natCast hL0.le]; norm_num
    calc (p : ℝ) ≤ 25 * (3 * L ^ (2 : ℝ)) ^ 2 * n₁ := hpc.trans (by gcongr)
      _ = Q * (L ^ (2 : ℝ)) ^ 2 := by rw [hQ]; ring
      _ = _ := by rw [h3]
  -- the cut vector
  set KH := S.Kheat ω fun _ : ι => 1 with hKH
  set f₀ := Em.emb ι y with hf₀
  set f₁ := S.KE ω A₁ f₀ with hf₁
  set g := funOf ψ KH f₁ with hg
  obtain ⟨Qc, -, hQc, -⟩ := lim_compact Em hIn hω 1 one_pos A₂ (bounded_balls z _)
  set u := Qc g with hu
  set f₂ := S.KE ω A₂ g with hf₂
  have hu1 : Em.emb ι u = KH f₂ := hQc g
  have hf₁n : ‖f₁‖ ≤ ‖y‖ := (norm_KE_apply_le S A₁ f₀).trans (le_of_eq ((Em.emb ι).norm_map y))
  have hgn : ‖g‖ ≤ K * ‖y‖ := (ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le hK0.le fun t _ => hK t) f₁).trans (mul_le_mul_of_nonneg_left hf₁n hK0.le)
  have hf₂n : ‖f₂‖ ≤ K * ‖y‖ := (norm_KE_apply_le S A₂ g).trans hgn
  have hy1 : f₀ = KH (funOf ψ KH f₀) := by
    have h1 := hinv ι y hy hE
    have h2 : Em.emb ι (T.stepH ι (funOf ψ (T.stepH ι) y)) = KH (Em.emb ι (funOf ψ (T.stepH ι) y)) := Em.emb_heat ι (fun _ => 1) _ fun _ => zero_le_one
    rw [h1, Em.emb_fun ι ψ y hψc hψs hψ0] at h2
    exact h2
  set e₁ := E1 * L ^ (-(N : ℝ)) * ‖y‖ with he₁
  have hcut : ‖y - u‖ ≤ ε + e₁ := by
    rw [← (Em.emb ι).norm_map, map_sub, hu1]
    have h1 : Em.emb ι y - KH f₂ = KH (funOf ψ KH (f₀ - f₁)) + KH (g - f₂) := by
      change f₀ - KH f₂ = _
      conv_lhs => rw [hy1]
      simp only [map_sub, hg]; abel
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ((cut_norm hof hK1 KH _).trans hreg) ((norm_Kheat_apply_le S _ _).trans ?_))
    have h2 := hql ι p d Λ ψ A₁ f₀ hdd₁ hΛ hψ hp1
    refine (norm_sub_KE_mono S hsub g).trans (h2.trans ?_)
    rw [hf₀, (Em.emb ι).norm_map]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h3 : c₁ * Real.sqrt (d / Λ) = c₁ / Real.sqrt Λ * L ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_div (by linarith), hd, Real.sqrt_eq_rpow (L ^ (1 / 4 : ℝ)), ← Real.rpow_mul hL0.le]; norm_num; ring
    rw [h3]
    have h4 := hb₁ L hL1
    have h5 : L ^ (4 : ℝ) * Real.exp (-(c₁ / Real.sqrt Λ * L ^ (1 / 8 : ℝ))) ≤ D₁ * L ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
      rw [Real.rpow_add hL0] at h4
      linarith
    calc C₁ * p * Λ ^ 3 * Real.exp (-(c₁ / Real.sqrt Λ * L ^ (1 / 8 : ℝ))) ≤ C₁ * (Q * L ^ (4 : ℝ)) * Λ ^ 3 * Real.exp (-(c₁ / Real.sqrt Λ * L ^ (1 / 8 : ℝ))) := by gcongr
      _ = C₁ * Q * Λ ^ 3 * (L ^ (4 : ℝ) * Real.exp (-(c₁ / Real.sqrt Λ * L ^ (1 / 8 : ℝ)))) := by ring
      _ ≤ C₁ * Q * Λ ^ 3 * (D₁ * L ^ (-(N : ℝ))) := by gcongr
      _ = _ := by rw [hE1]; ring
  -- the boost of the cut vector
  set V := (elF T z (i, if j = 0 then 3 else 4)).op t with hV
  have hVn : ∀ x, ‖V x‖ = ‖x‖ := fun x => (elF T z (i, if j = 0 then 3 else 4)).norm t x
  have hVb : V = T.boostH j z (Pi.single i t) := elF_boost z i j t
  set A₃ := balls z fun _ => ρ + 2 * d with hA₃
  have hsub3 : nbhd (3 * d / 3) A₂ ⊆ A₃ := (nbhd_balls z (ρ + d) (3 * d / 3)).trans (balls_mono z (by linarith))
  set X := C₂ * p * Real.exp (-(T.m / 2 * (3 * d) / 4)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hun : ‖Em.emb ι (V u)‖ ≤ K * ‖y‖ := by
    rw [(Em.emb ι).norm_map, hVn, ← (Em.emb ι).norm_map, hu1]
    exact (norm_Kheat_apply_le S _ _).trans hf₂n
  have htail : ‖Em.emb ι (V u) - S.KE ω A₃ (Em.emb ι (V u))‖ ≤ (2 * X) ^ c' * (K * ‖y‖) := by
    by_cases hs : X ≤ 1 / 2
    · have h1 := hadd ι ι id z (Pi.single i t) (ρ + d) (3 * d) 1 p j A₂ f₂ u u one_pos le_rfl (by linarith) (by linarith) (fun l => ?_) hp (fun x _ y _ h h' => absurd h' h) (fun x hx => hx) hs
        (KE_apply' S subset_rfl g) hu1 (by rw [Kread_id, KE_apply' S subset_rfl g]; exact hu1)
      · rw [Kread_id] at h1
        have h2 : (fun l => z (id l)) = z := rfl
        have h3 : (fun l => (Pi.single i t : ι → ℝ) (id l)) = Pi.single i t := rfl
        rw [h2, h3, ← hVb] at h1
        refine (norm_sub_KE_mono S hsub3 _).trans (h1.trans ?_)
        refine mul_le_mul (Real.rpow_le_rpow hX0 (by linarith) hc'.le) hf₂n (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
      · rw [mul_one]
        by_cases hl : l = i
        · subst hl
          rw [Pi.single_eq_same, le_div_iff₀ (by linarith)]
          have : |t| * (ρ + d) ≤ |t| * (2 * ρ) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)
          linarith
        · rw [Pi.single_eq_of_ne hl, abs_zero]; positivity
    · refine (norm_sub_KE_le S _ _).trans (hun.trans (le_mul_of_one_le_left (by positivity) ?_))
      exact Real.one_le_rpow (by linarith) hc'.le
  have hX2 : (2 * X) ^ c' * (K * ‖y‖) ≤ E2 * L ^ (-(N : ℝ)) * ‖y‖ := by
    have h1 : 2 * X ≤ 2 * C₂ * Q * (L ^ (4 : ℝ) * Real.exp (-(T.m / 2 * 3 / 4 * d))) := by
      have h2 : T.m / 2 * (3 * d) / 4 = T.m / 2 * 3 / 4 * d := by ring
      rw [hX, h2]
      calc 2 * (C₂ * p * Real.exp (-(T.m / 2 * 3 / 4 * d))) ≤ 2 * (C₂ * (Q * L ^ (4 : ℝ)) * Real.exp (-(T.m / 2 * 3 / 4 * d))) := by gcongr
        _ = _ := by ring
    have h3 : (2 * X) ^ c' ≤ (2 * C₂ * Q) ^ c' * (L ^ (4 * c') * Real.exp (-(c' * (T.m / 2 * 3 / 4) * d))) := by
      refine (Real.rpow_le_rpow (by linarith) h1 hc'.le).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.rpow_mul hL0.le, ← Real.exp_mul]
      congr 4; ring
    have h4 := hb₂ L hL1
    have h5 : L ^ (4 * c') * Real.exp (-(c' * (T.m / 2 * 3 / 4) * d)) ≤ D₂ * L ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)]
      rw [Real.rpow_add hL0] at h4
      linarith
    calc (2 * X) ^ c' * (K * ‖y‖) ≤ (2 * C₂ * Q) ^ c' * (D₂ * L ^ (-(N : ℝ))) * (K * ‖y‖) :=
          mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left h5 (by positivity))) (by positivity)
      _ = _ := by rw [hE2]; ring
  -- together
  unfold OnReg
  have hsplit : Em.emb ι (V y) - S.KE ω A₃ (Em.emb ι (V y)) = (Em.emb ι (V (y - u)) - S.KE ω A₃ (Em.emb ι (V (y - u)))) + (Em.emb ι (V u) - S.KE ω A₃ (Em.emb ι (V u))) := by
    simp only [map_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_KE_le S _ _).trans ((le_of_eq (by rw [(Em.emb ι).norm_map, hVn])).trans hcut)) (htail.trans hX2)).trans (le_of_eq ?_))
  rw [he₁]; ring

end

end Blk

end IsingCompleteness
