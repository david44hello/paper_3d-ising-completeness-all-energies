-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import IsingCompleteness.Calculus.QuantNegl

/-!
# Products of symbols with disjoint supports on averages, and the general expansion
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem LocRep.norm_avg_le {𝔾 : LocGroup E V} {h : ℝ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (Γ : LocRep 𝔾 h X) (υ : E → ℝ) (s : ℝ) (v : X) :
    ‖Γ.avg υ s v‖ ≤ (∫ ζ, |υ ζ|) * ‖v‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  change ‖υ ζ • Γ.R (s • ζ) v‖ = _
  rw [norm_smul, Γ.norm_R, Real.norm_eq_abs]

/-- **Taylor's formula for all parameters.** `w` is the value of `R(Φ(h a))` on the average for small `h a`, and any vector that is not larger for the other `a`. The numbers `s`, `h` and `θ` are the size of the
average, the inverse scale, and the inverse of the size of the parameters. -/
theorem LocGroup.expand_global (𝔾 : LocGroup E V) {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {Φ : B → E} (hΦ : Germ Φ 0) {r : ℝ} (hr : 0 < r) {υ : E → ℝ}
    (hυ : ContDiff ℝ ∞ υ) (hsupp : ∀ ζ, 1 ≤ ‖ζ‖ → υ ζ = 0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s h θ : ℝ, 0 < s → 0 < h → 0 < θ → 4 * s ≤ 𝔾.ρ → h / θ ≤ c → (h / θ) ^ 2 ≤ c * s →
      ∀ (h' : ℝ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Γ : LocRep 𝔾 h' X) (v : X), ∃ u : Mon B (n + 1) → X, (∀ k, ‖u k‖ ≤ C * ‖v‖) ∧
        ∀ (a : B) (w : X), ‖w‖ ≤ ‖Γ.avg υ s v‖ → (h • a ∈ ball (0 : B) r → w = Γ.R (Φ (h • a)) (Γ.avg υ s v)) →
          ‖w - ∑ k, (mon k (θ • a) : ℝ) • u k‖ ≤ C * θ ^ (n + 1) * (1 + ‖a‖) ^ (n + 1) * ‖v‖ := by
  obtain ⟨⟨r', hr', hs'⟩, h0, hd⟩ := hΦ
  obtain ⟨C₁, hC₁, c₁, hc₁, key⟩ := 𝔾.expand hr' hs' h0 hd.fderiv hυ hsupp n
  obtain ⟨D, hD, hDc, -⟩ := exists_crd_bound B
  set I : ℝ := ∫ ζ, |υ ζ| with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  set M : ℝ := (Fintype.card (Mon B (n + 1)) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  refine ⟨C₁ + (I + M * (D ^ (n + 1) * C₁)), by positivity, min c₁ r, lt_min hc₁ hr, fun s h θ hs hh hθ hs4 h1 h2 h' X _ _ _ Γ v => ?_⟩
  obtain ⟨u, hu, hexp⟩ := key s (h / θ) hs hs4 (by positivity) (h1.trans (min_le_left _ _)) (h2.trans (by gcongr; exact min_le_left _ _)) h' X Γ v
  refine ⟨u, fun k => (hu k).trans (by gcongr; exact le_add_of_nonneg_right (by positivity)), fun a w hw1 hw2 => ?_⟩
  have hθa : ‖θ • a‖ = θ * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg hθ.le]
  have hfin : ∀ t : ℝ, 0 ≤ t → t ≤ C₁ + (I + M * (D ^ (n + 1) * C₁)) → t * (θ * ‖a‖) ^ (n + 1) * ‖v‖ ≤ (C₁ + (I + M * (D ^ (n + 1) * C₁))) * θ ^ (n + 1) * (1 + ‖a‖) ^ (n + 1) * ‖v‖ :=
    fun t ht0 ht => by
      rw [mul_pow, ← mul_assoc]
      gcongr
      linarith
  by_cases hlt : ‖θ • a‖ < 1
  · have e1 : (h / θ) • θ • a = h • a := by rw [smul_smul, div_mul_cancel₀ _ hθ.ne']
    have h3 := hexp (θ • a) (mem_ball_zero_iff.2 hlt)
    rw [e1] at h3
    have h4 : h • a ∈ ball (0 : B) r := by
      rw [mem_ball_zero_iff, ← e1, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc h / θ * ‖θ • a‖ < h / θ * 1 := by gcongr
        _ ≤ r := by rw [mul_one]; exact h1.trans (min_le_right _ _)
    rw [hw2 h4]
    refine h3.trans ?_
    rw [hθa]
    exact hfin C₁ hC₁ (le_add_of_nonneg_right (by positivity))
  · have h5 : 1 ≤ θ * ‖a‖ := by rw [← hθa]; exact not_lt.1 hlt
    have h6 : ‖w‖ ≤ I * (θ * ‖a‖) ^ (n + 1) * ‖v‖ := by
      refine (hw1.trans (Γ.norm_avg_le υ s v)).trans ?_
      gcongr
      exact le_mul_of_one_le_right hI0 (one_le_pow₀ h5)
    have h7 : ‖∑ k, (mon k (θ • a) : ℝ) • u k‖ ≤ M * (D ^ (n + 1) * C₁) * (θ * ‖a‖) ^ (n + 1) * ‖v‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq (b := ∑ _k : Mon B (n + 1), D ^ (n + 1) * (θ * ‖a‖) ^ (n + 1) * (C₁ * ‖v‖)) ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        have h8 := abs_mon_le hD hDc k (θ • a)
        rw [hθa] at h8
        gcongr
        · refine h8.trans ?_
          gcongr
          exact k.1.2.le
        · exact hu k
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    refine (norm_sub_le _ _).trans ((add_le_add h6 h7).trans ?_)
    refine le_trans (le_of_eq ?_) (hfin (I + M * (D ^ (n + 1) * C₁)) (by positivity) (le_add_of_nonneg_left hC₁))
    ring

end

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The symbol vanishes in a neighborhood of the point `l`. -/
def Dat.VanAt {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] (σ : Dat V M) (l : V) : Prop := ∀ᶠ l' in 𝓝 l, σ.sym l' = 0

theorem Dat.VanAt.symL {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M] {σ : Dat V M} {l : V} (h : σ.VanAt l) : ∀ᶠ l' in 𝓝 (innerSL ℝ l : V →L[ℝ] ℝ), σ.symL l' = 0 := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let e := InnerProductSpace.toDual ℝ V
  have h1 : Tendsto e.symm (𝓝 (innerSL ℝ l : V →L[ℝ] ℝ)) (𝓝 l) := by
    have := e.symm.continuous.tendsto (e l)
    rwa [e.symm_apply_apply] at this
  filter_upwards [h1.eventually h] with l' hl'
  have h2 : (innerSL ℝ (e.symm l') : V →L[ℝ] ℝ) = l' := e.apply_symm_apply l'
  rw [Dat.sym, h2] at hl'
  exact hl'

/-- The integral of a monomial times motions against data on several copies of the space vanishes, if the symbol of the data vanishes near the diagonal. -/
theorem Dat.app_mon_eq_zero {B X : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (τ : Dat B (Bd X)) (S : B →L[ℝ] V) {g : B → ℝ} (hg : Dat.Poly g) (h : ∀ l : V, (τ.mulFn g hg).symL ((innerSL ℝ l : V →L[ℝ] ℝ).comp S) = 0) {ψ : V → X} (hψ : Continuous ψ)
    {C : ℝ} (hC : ∀ a, ‖ψ a‖ ≤ C) : (τ.app fun a => (g a : ℝ) • ψ (S a)) = 0 := by
  have h1 := ((τ.mulFn g hg).push S).app_eq_zero h hψ hC
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change τ.f p ((g (τ.j p) : ℝ) • ψ (S (τ.j p))) = (((g (τ.j p) : ℝ) : ℂ) • τ.f p) (ψ (S (τ.j p)))
  rw [_root_.smul_apply, ← map_smul, Complex.coe_smul]

/-- **Products of symbols with disjoint supports are negligible on averages.** At every point one of the `n` symbols vanishes in a neighborhood. -/
theorem LocGroup.opn_avg (𝔾 : LocGroup E V) {υ : E → ℝ} (hυ : ContDiff ℝ ∞ υ) (hsupp : ∀ ζ, 1 ≤ ‖ζ‖ → υ ζ = 0) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s h θ : ℝ, 0 < s → 0 < h → 0 < θ → 4 * s ≤ 𝔾.ρ → h / θ ≤ c → (h / θ) ^ 2 ≤ c * s →
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Γ : LocRep 𝔾 h X) (v : X) (σ : Fin m → Dat V (Bd X)), (∀ i, (σ i).Comm Γ) → (∀ l, ∃ i, (σ i).VanAt l) →
        ‖Dat.opn Γ σ (Γ.avg υ s v)‖ ≤ C * θ ^ (n + 1) * (∏ i, (σ i).momN (n + 1)) * ‖v‖ := by
  have hprop : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨r, hr, hG⟩ := 𝔾.Gpr_eq_dev m
  obtain ⟨C, hC, c, hc, key⟩ := 𝔾.expand_global (𝔾.germ_dev m) hr hυ hsupp n
  refine ⟨C, hC, c, hc, fun s h θ hs hh hθ h1 h2 h3 X _ _ _ Γ v σ hσ hdis => ?_⟩
  obtain ⟨u, hu, hexp⟩ := key s h θ hs hh hθ h1 h2 h3 h X Γ v
  have hX : max 1 ‖(1 : Bd X)‖ ≤ 1 := max_le le_rfl ContinuousLinearMap.norm_id_le
  set w := Γ.avg υ s v with hw
  let S := sumL V m
  let W : (Fin m → V) → X := fun a => Γ.Gpr a w
  let Q : Mon (Fin m → V) (n + 1) → (Fin m → V) → X := fun k a => (mon k (θ • a) : ℝ) • Γ.G (S a) (u k)
  have hW : Continuous W := Γ.cont_Gpr w
  have hWb : ∀ a, ‖W a‖ ≤ ‖w‖ * (1 + ‖a‖) ^ 0 := fun a => by simp [W, Γ.norm_Gpr]
  let g : Mon (Fin m → V) (n + 1) → (Fin m → V) → ℝ := fun k a => mon k (θ • a)
  have hg : ∀ k, Dat.Poly (g k) := fun k => by
    have := Dat.Poly.prod fun j => θ • (crd (k.2 j) : (Fin m → V) →L[ℝ] ℝ)
    simpa [g, mon] using this
  have hQ0 : ∀ k, (Dat.tup σ).app (Q k) = 0 := fun k => by
    refine Dat.app_mon_eq_zero (Dat.tup σ) S (hg k) (fun l => ?_) (Γ.cont_G (u k)) fun a => (Γ.norm_G a _).le
    obtain ⟨i, hi⟩ := hdis l
    have h4 : ∀ᶠ l' in 𝓝 ((innerSL ℝ l : V →L[ℝ] ℝ).comp S), (Dat.tup σ).symL l' = 0 := by
      refine Dat.symL_tup σ _ i ?_
      have : ((innerSL ℝ l : V →L[ℝ] ℝ).comp S).comp (ContinuousLinearMap.single ℝ (fun _ => V) i) = innerSL ℝ l := by
        ext x
        simp [S, sumL_apply]
      rw [this]
      exact hi.symL
    have h5 : ∀ᶠ l' in 𝓝 ((innerSL ℝ l : V →L[ℝ] ℝ).comp S), ((Dat.tup σ).mulFn (fun _ => 1) Dat.Poly.one).symL l' = 0 := by
      filter_upwards [h4] with l' hl'
      rw [← hl', Dat.symL_mulFn, Dat.symL]
      simp
    have h6 := (Dat.tup σ).symL_mul_prod _ Dat.Poly.one h5 fun j => θ • (crd (k.2 j) : (Fin m → V) →L[ℝ] ℝ)
    rw [← h6.self_of_nhds]
    exact Dat.symL_congr _ _ _ (fun x => by simp [g, mon]) _
  have hQi : ∀ k, Integrable (fun p => (Dat.tup σ).f p (Q k ((Dat.tup σ).j p))) (Dat.tup σ).μ := fun k => by
    obtain ⟨hgc, C', m', hC', hgb⟩ := hg k
    refine (Dat.tup σ).int_app (ψ := Q k) (hgc.smul ((Γ.cont_G (u k)).comp S.continuous)) (C := C' * ‖u k‖) (n := m') fun a => ?_
    change ‖(g k a : ℝ) • Γ.G (S a) (u k)‖ ≤ _
    rw [norm_smul, Γ.norm_G, Real.norm_eq_abs]
    calc |g k a| * ‖u k‖ ≤ (C' * (1 + ‖a‖) ^ m') * ‖u k‖ := by gcongr; exact hgb a
      _ = _ := by ring
  have hdiff : Dat.opn Γ σ w = (Dat.tup σ).app fun a => W a - ∑ k, Q k a := by
    rw [Dat.opn_eq Γ σ hσ, Dat.app, Dat.app]
    simp only [map_sub, map_sum]
    rw [integral_sub ((Dat.tup σ).int_app hW hWb) (integrable_finsetSum _ fun k _ => hQi k), integral_finsetSum _ fun k _ => hQi k]
    have : ∑ k, ∫ p, (Dat.tup σ).f p (Q k ((Dat.tup σ).j p)) ∂(Dat.tup σ).μ = 0 := Finset.sum_eq_zero fun k _ => hQ0 k
    rw [this, sub_zero]
  rw [hdiff]
  have hpt : ∀ a, ‖W a - ∑ k, Q k a‖ ≤ (C * θ ^ (n + 1) * ‖v‖) * (1 + ‖a‖) ^ (n + 1) := fun a => by
    have e1 : Γ.G (S a) (Γ.G (-(S a)) (W a)) = W a := by
      have := Γ.G_neg (-(S a))
      rw [neg_neg] at this
      exact DFunLike.congr_fun this (W a)
    have e2 : W a - ∑ k, Q k a = Γ.G (S a) (Γ.G (-(S a)) (W a) - ∑ k, (mon k (θ • a) : ℝ) • u k) := by
      rw [map_sub, e1, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      change (mon k (θ • a) : ℝ) • Γ.G (S a) (u k) = _
      rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
    rw [e2, Γ.norm_G]
    refine (hexp a _ (by rw [Γ.norm_G, Γ.norm_Gpr]) fun ha => ?_).trans (le_of_eq (by ring))
    change Γ.G (-(S a)) (Γ.Gpr a w) = _
    rw [hG h X Γ a ha]
    exact DFunLike.congr_fun (Γ.G_neg (S a)) _
  refine ((Dat.tup σ).norm_app_le hpt).trans ?_
  have hp := Dat.momN_tup_le σ (n + 1)
  have hp0 : 0 ≤ ∏ i, (σ i).momN (n + 1) := Finset.prod_nonneg fun i _ => (σ i).momN_nonneg _
  calc C * θ ^ (n + 1) * ‖v‖ * (Dat.tup σ).momN (n + 1) ≤ C * θ ^ (n + 1) * ‖v‖ * (1 * ∏ i, (σ i).momN (n + 1)) := by
        gcongr
        exact hp.trans (by gcongr)
    _ = _ := by ring

end

end IsingCompleteness.Quant
