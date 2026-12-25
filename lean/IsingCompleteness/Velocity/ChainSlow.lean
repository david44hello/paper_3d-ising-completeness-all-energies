-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainMany
public import IsingCompleteness.Velocity.ChainNull

/-!
# A vector orthogonal to the outgoing states is slow

1. A cutoff for large velocities in the class `InS`, as `velocity_bound` needs it.
2. The function `η_ε χ` gives nothing by `null_many`, `χ` is asymptotically one, so `η_ε` gives nothing. This is done with finer parameters of the calculus; `Compatible` leads back to the given ones.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### The cutoff for large velocities -/

section cutoff
variable {Z : Cut} {P : CalcParam} {c C : ℝ}

/-- **A cutoff for large velocities.** -/
lemma exists_velocity_cutoff (hf : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (h0 : P.ε₀ ≤ c * ε) (ℓ₁ : ℝ) : ∃ (χ : ∀ n, (Fin n → Pt) → ℂ) (K : ℕ → ℝ) (B : ℝ), InS Z P {ε} K (dg χ) ∧ (∀ n l, (∀ i, ‖(l i).2.2‖ ≤ ℓ₁) → χ n l = 1) ∧
    (∀ n l, Room P.m P.Y (1 / 6) l → χ n l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ B) ∧ ∀ n (π : Equiv.Perm (Fin n)) l, χ n (l ∘ π) = χ n l := by
  classical
  have hC1 := hf.C_ge
  have hCε : 0 ≤ C * ε := mul_nonneg (zero_le_one.trans hC1) hε.le
  let L : ℝ := |ℓ₁| + C * ε + 1
  have hL : 0 < L := by have := abs_nonneg ℓ₁; positivity
  let χ₀ : ContDiffBump (0 : Graf.V2) := ⟨L, L + 1, hL, by linarith⟩
  let h : Unit → Unit → Graf.V2 → ℝ := fun _ _ => χ₀
  have hb : Bumps (L + 1) (P.ε₂ + 2 * (C * ε)) h :=
    ⟨fun _ _ => χ₀.contDiff, fun _ _ x => by rw [abs_of_nonneg χ₀.nonneg]; exact χ₀.le_one, fun _ _ x hx => by
      by_contra h1
      refine hx (χ₀.zero_of_le_dist ?_)
      rw [dist_zero_right]; exact (not_le.1 h1).le, fun _ _ _ _ _ _ _ _ hne => absurd rfl hne⟩
  obtain ⟨K, hK⟩ := glue_inS hf hε hε1 hb (by linarith) h0 le_rfl
  let u : ∀ n, Fin n → Unit := fun _ _ => ()
  let χ : ∀ n, (Fin n → Pt) → ℂ := fun n l => if Room P.m P.Y (1 / 6) l then ((glueR Z ε h (u n) (u n) l : ℝ) : ℂ) else if ∀ i, ‖(l i).2.2‖ ≤ ℓ₁ then 1 else 0
  have hperm : ∀ n (π : Equiv.Perm (Fin n)) l, χ n (l ∘ π) = χ n l := fun n π l => by
    have h1 : glueR Z ε h (u n) (u n) (l ∘ π) = glueR Z ε h (u n) (u n) l := glueR_merge hε π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _) (u n) (u n)
    have h2 : (∀ i, ‖((l ∘ π) i).2.2‖ ≤ ℓ₁) ↔ ∀ i, ‖(l i).2.2‖ ≤ ℓ₁ := ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
    simp only [χ, h1, room_perm, h2]
  have hroom : ∀ w z n (o t : Fin n → Unit) l, Room P.m P.Y (1 / 6) l → dg χ w z n o t l = Z.glue P.m P.Y ε h w z n o t l := fun w z n o t l hl => by
    refine (dg_apply χ w z o t l).trans (Eq.trans ?_ (glue_apply P.m P.Y ε h w z o t l).symm)
    have e1 : o = u n := funext fun _ => rfl
    have e2 : t = u n := funext fun _ => rfl
    rw [e1, e2]
    by_cases hs : Function.Surjective (u n)
    · rw [ite_eq_left hs, ite_eq_left ⟨hl, hs, hs⟩]; exact ite_eq_left hl
    · rw [ite_eq_right hs, ite_eq_right fun h' => hs h'.2.1]
  have hS : IsSym P K 1 1 (Z.glue P.m P.Y ε h) := by have := (hK.sym 1 le_rfl).1; rwa [scaled_one] at this
  have hbd : ∀ n l, Room P.m P.Y (1 / 6) l → χ n l ≠ 0 → ∀ i, ‖(l i).2.2‖ ≤ L + 1 + C * ε := fun n l hl h1 i => by
    have h2 : glueR Z ε h (u n) (u n) l ≠ 0 := fun h' => h1 (by simp only [χ, h', Complex.ofReal_zero, hl, if_true])
    obtain ⟨y, hy⟩ := glueR_ne hf hε hl h2
    have h3 := norm_sub_norm_le (l i).2.2 (y i)
    linarith [(hy i).1, hb.bdd () () (y i) (hy i).2]
  let K' : ℕ → ℝ := fun N => |K N| + (L + 1 + C * ε)
  have hS' : IsSym P K' 1 1 (dg χ) := (isSym_congr_room hS (dg_perm hperm) (dg_occupied χ) hroom).mono fun N => le_add_of_nonneg_right (by positivity)
  refine ⟨χ, K', L + 1 + C * ε, ⟨fun t ht => ⟨isSym_scaled hS' ht, flat_scaled hS' (one_pos.trans_le ht)⟩, fun w z n o t l h1 i => ?_, fun j hj w z n o t l η hl => ?_⟩, fun n l h1 => ?_, hbd, hperm⟩
  · have h2 := (dg_ne h1).2
    refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg (K 0)))
    by_cases hl : Room P.m P.Y (1 / 6) l
    · exact hbd n l hl h2 i
    · simp only [χ, hl, if_false] at h2
      split_ifs at h2 with h3
      · have := h3 i; have := le_abs_self ℓ₁
        simp only [L]; linarith
      · exact absurd rfl h2
  · have h1 : (fun τ : ℝ => dg χ w z n o t fun c => ((l c).1, (l c).2.1, (l c).2.2 + (τ / (l c).1) • η c)) = fun τ : ℝ => Z.glue P.m P.Y ε h w z n o t fun c => ((l c).1, (l c).2.1, (l c).2.2 + (τ / (l c).1) • η c) := by
      funext τ; exact hroom w z n o t _ hl
    rw [h1]
    refine (hK.dir j hj w z n o t l η hl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  · by_cases hl : Room P.m P.Y (1 / 6) l
    · have h2 : glueR Z ε h (u n) (u n) l = 1 := glueR_eq_one hf hε hl (fun _ _ _ => ⟨rfl, rfl⟩) fun i y hy => by
        refine χ₀.one_of_mem_closedBall ?_
        rw [mem_closedBall_zero_iff]
        have h3 := norm_sub_norm_le y (l i).2.2
        rw [norm_sub_rev] at h3
        have := h1 i; have := le_abs_self ℓ₁
        change ‖y‖ ≤ L
        simp only [L]; linarith
      simp only [χ, hl, if_true, h2, Complex.ofReal_one]
    · simp only [χ, hl, if_false]
      exact ite_eq_left h1

/-- The weights at the resolution `ε t` are the ones at the resolution `ε` for the velocities. -/
lemma wt_shrink (Z : Cut) (ε : ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ} (l : Fin n → Pt) (a : Graf.Part (Fin n)) : Z.wt (ε * t) l a = Z.wt ε (shrink t l) a := by
  have h := Graf.weight_scale Z.θ ε Z.σ t ht (fun c => (l c).1) (fun c => (l c).1 • t⁻¹ • (l c).2.2) a
  have e : (fun c => t • (l c).1 • t⁻¹ • (l c).2.2) = fun c => (l c).1 • (l c).2.2 := funext fun c => by
    rw [smul_comm t, smul_smul t, mul_inv_cancel₀ ht.ne', one_smul]
  rw [e] at h
  unfold Cut.wt
  rw [mul_comm ε t]
  exact h

lemma spread_shrink (Z : Cut) (ε : ℝ) {t : ℝ} (ht : 0 < t) {n : ℕ} (l : Fin n → Pt) : Z.spread (ε * t) l = Z.spread ε (shrink t l) := by
  unfold Cut.spread Cut.one
  rw [wt_shrink Z ε ht]

/-- The symbol `η_ε` of the velocities at the time `t` is `η_{ε t}`. -/
lemma scaled_spread (Z : Cut) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) : ((dg fun _ l => ((numW Z ε (fun k => 2 ≤ k) l : ℝ) : ℂ)).scaled t : Sym Idx.one Idx.one) = Sym.diag fun _ _ _ l => (Z.spread (ε * t) l : ℂ) := by
  have h1 : ((dg fun _ l => ((numW Z ε (fun k => 2 ≤ k) l : ℝ) : ℂ)).scaled t : Sym Idx.one Idx.one) = Sym.diag (I := Idx.one) fun _ _ _ l => ((numW Z ε (fun k => 2 ≤ k) (shrink t l) : ℝ) : ℂ) := rfl
  rw [h1]
  congr 1
  funext _ n _ l
  rw [spread_shrink Z ε ht, spread_eq_numW hε]

end cutoff

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- (e) **`u` is slow.** -/
theorem slow_of_orth (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : BosonFock T.particles} {W : F.space →ₗᵢ[ℂ] T.H} (hW : ScalingLimit.IsScattering F atTop W)
    {u : T.H} {y y₂ : ℝ} (hu0 : ⟪T.vac, u⟫_ℂ = 0) (hu : ∀ f, ⟪W f, u⟫_ℂ = 0) (hy : T.m ≤ y) (hyy : y < y₂ + T.m) (hE : T.spec u {k | y < k.2.2} = 0) (hind : ∀ v, T.spec v {k | y₂ < k.2.2} = 0 → ∃ f, W f = v) : IsSlow 𝒦 1 u := by
  classical
  have hm0 := T.m_pos
  have hy0 : 0 < y := hm0.trans_le hy
  have hyb : y ≤ (y / T.m) ^ 2 * y := le_mul_of_one_le_left hy0.le (one_le_pow₀ ((one_le_div hm0).2 hy))
  refine ⟨hu0, (y / T.m) ^ 2 * y, measure_mono_null (fun k hk => hyb.trans_lt (show _ < k.2.2 from hk)) hE, fun ε hε Z P h c C hZ hY hε₂ => ?_⟩
  rw [one_mul] at hε₂
  have hc := hZ.c_pos
  have hC1 := hZ.C_ge
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hp0 := P.ε₀_pos
  have hp2 := P.ε₀_small
  have hsep := hZ.sep
  -- the resolutions and the finer parameters
  set q : ℝ := c / (400 * C) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 400 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hZ.c_le]
  have hs : 0 < min 1 ε := lt_min one_pos hε
  set ε' : ℝ := min 1 ε * q with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 := mul_le_one₀ (min_le_left _ _) hq0.le (by linarith)
  set n₀ := ⌊4 * P.Y / P.m⌋₊ with hn₀
  set εm : ℝ := ε' * q ^ (3 * (n₀ + 1)) with hεm
  have hεm0 : 0 < εm := by positivity
  have hεm1 : εm ≤ 1 := mul_le_one₀ hε'1 (by positivity) (pow_le_one₀ hq0.le (by linarith))
  let η : ℝ := min (4 * P.ε₀) (c * εm / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ 4 * P.ε₀ := min_le_left _ _
  have hη2 : 8 * η ≤ c * εm := by have := min_le_right (4 * P.ε₀) (c * εm / 8); simp only [η]; linarith
  let P' : CalcParam := P.fine η hη
  have hZ' : CutFits Z P' c C := { hZ with sep := by change η ≤ c / 8; linarith }
  have hm' : P'.m = T.m := h
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hP0' : P'.ε₀ = η / 4 := rfl
  have hP2' : P'.ε₂ = η := rfl
  have hcm : c * εm ≤ εm := mul_le_of_le_one_left hεm0.le hZ.c_le
  -- the sequence
  set w : ℝ → T.Fam (Idx.single Unit) := ev T (up T u) with hw
  have hocc : T.Occupied (up T u) := occupied_up hu0
  have hEn : EnergiesIn (T.stepH Unit) (Set.Iic y) (up T u) := energiesIn_up hE
  have hAS : AS Em P.δ P.Y w := as_evol Em hIn hω h hocc (by linarith) (by linarith) hEn
  obtain ⟨M, hM, hwb⟩ := hAS.bdd
  have hdisc : DiscNull (𝒦 P' hm') Z c C w := fun ε₁ h1 h2 h3 j hj d s hh hs1 hs2 hs3 hs4 hs5 =>
    disc_null 𝒦 h𝒦 hIn hω hW hu0 hu hy hyy hE hind (P := P') hm' hZ' hY h1 h2 h3 hj d hh hs1 hs2 hs3 hs4 hs5
  -- the function `η_ε` as a symbol for both parameters
  obtain ⟨K, hK⟩ := numW_isSym hZ hε (by linarith) fun k => 2 ≤ k
  set Sp : Sym (Idx.single Unit) (Idx.single Unit) := dg fun _ l => ((numW Z ε (fun k => 2 ≤ k) l : ℝ) : ℂ) with hSp
  have hK' : IsSym P' K 1 1 Sp := isSym_param hK rfl rfl rfl (by rw [hP0']; linarith) (by rw [hP2']; linarith)
  -- the cutoff
  obtain ⟨ℓ₁, hℓ⟩ := velocity_bound (𝒦 P' hm') hIn hω hm' hZ' {εm} fun e he => by
    rw [Finset.mem_singleton.1 he]; exact ⟨hεm0, hεm1, hη2⟩
  obtain ⟨χ, Kχ, B, hχS, hχ1, hχB, hχp⟩ := exists_velocity_cutoff hZ' hεm0 hεm1 (by rw [hP0']; linarith) ℓ₁
  have hself : T.comp1 (sgl T (up T u)) = up T u := comp1_single _
  have hvb : Tendsto (fun t => ‖opV (𝒦 P' hm') (dg χ) t (w t) - w t‖) atTop (nhds 0) :=
    hℓ Kχ Unit χ (sgl T (up T u)) hχS (fun n l h1 => hχ1 n l h1) (by rw [hself]; exact hocc) (by rw [hself]; exact energies_mono hEn (Set.Iic_subset_Iic.2 (by change y ≤ P.Y / 8; linarith)))
  have hχI : IsSym P' Kχ 1 1 (dg χ) := by have := (hχS.sym 1 le_rfl).1; rwa [scaled_one] at this
  have hχR : VBdd P' (Kχ 0) (dg χ) := fun w z n o t l _ h0 => hχS.compact w z n o t l h0
  -- the product
  let g : ∀ n, (Fin n → Pt) → ℂ := fun n l => ((numW Z ε (fun k => 2 ≤ k) l : ℝ) : ℂ) * χ n l
  have hcomp : Sp.comp (dg χ) = dg g := dg_comp _ _
  have hgS := isSym_comp hχI hK'
  rw [hcomp] at hgS
  let f : ∀ n, (Fin n → Pt) → ℂ := fun n l => if Room P.m P.Y (1 / 6) l then g n l else 0
  have hgp : ∀ n (π : Equiv.Perm (Fin n)) l, g n (l ∘ π) = g n l := fun n π l => by
    simp only [g, hχp, numW_merge hε (fun k => 2 ≤ k) π.surjective (mergedL_perm π l) (noCut_of_injective π.injective _)]
  have hfp : ∀ n (π : Equiv.Perm (Fin n)) l, f n (l ∘ π) = f n l := fun n π l => by simp only [f, hgp, room_perm]
  have hfg : ∀ w z n (o t : Fin n → Unit) l, Room P'.m P'.Y (1 / 6) l → dg f w z n o t l = dg g w z n o t l := fun w z n o t l hl => by
    have hl' : Room P.m P.Y (1 / 6) l := hl
    refine (dg_apply f w z o t l).trans (Eq.trans ?_ (dg_apply g w z o t l).symm)
    simp only [f, hl', if_true]
  have hfS := isSym_congr_room hgS (dg_perm hfp) (dg_occupied f) hfg
  have hfn : Null (𝒦 P' hm') (dg f) w := by
    refine null_many hZ' hdisc hAS le_rfl (B := B) (n₀ + 1) ε' f _ hε'0 hε'1 hη2 hfS (fun n l h0 => ?_) fun n l h0 a ha => ?_
    · by_cases hl : Room P.m P.Y (1 / 6) l
      · simp only [f, hl, if_true] at h0
        exact ⟨hl, hχB n l hl (right_ne_zero_of_mul h0)⟩
      · exact absurd (ite_eq_right hl) h0
    · by_cases hl : Room P.m P.Y (1 / 6) l
      · simp only [f, hl, if_true] at h0
        obtain ⟨b, hb, hb'⟩ := numW_ne (p := fun k => 2 ≤ k) (by exact_mod_cast left_ne_zero_of_mul h0)
        have h1 : C * ε' < c * ε := by
          have h2 : C * ε' = c / 400 * min 1 ε := by rw [hε', hq]; field_simp
          rw [h2]
          have h3 : min 1 ε ≤ ε := min_le_right _ _
          nlinarith [mul_pos hc hε]
        have h2 := card_le_of_refine (refine_of_scales hZ' hl hε'0 hε h1 ha hb')
        have h3 : ⌊4 * P'.Y / P'.m⌋₊ = n₀ := rfl
        rw [h3]
        constructor <;> omega
      · exact absurd (ite_eq_right hl) h0
  have hgn : Null (𝒦 P' hm') (dg g) w := hfn.congr_room hfS (dg_perm hgp) (dg_occupied g) (fun w z n o t l hl => (hfg w z n o t l hl).symm) hM hwb
  -- `η_ε` for the finer parameters
  have hSn : Null (𝒦 P' hm') Sp w := by
    obtain ⟨M₁, hM₁, h1⟩ := opV_bdd (𝒦 P' hm') hK'
    have h2 := as_comp (𝒦 P' hm') hχI hK' hgS hcomp hχR (y := P.Y) le_rfl hAS
    have h3 : Tendsto (fun t => M₁ * ‖opV (𝒦 P' hm') (dg χ) t (w t) - w t‖ + ‖opV (𝒦 P' hm') Sp t (opV (𝒦 P' hm') (dg χ) t (w t)) - opV (𝒦 P' hm') (dg g) t (w t)‖ + ‖opV (𝒦 P' hm') (dg g) t (w t)‖) atTop (nhds (M₁ * 0 + 0 + 0)) :=
      ((hvb.const_mul M₁).add h2).add hgn
    rw [mul_zero, add_zero, add_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h3
    filter_upwards [h1] with t a1
    set v := opV (𝒦 P' hm') (dg χ) t (w t)
    have h4 : opV (𝒦 P' hm') Sp t (w t) = (opV (𝒦 P' hm') Sp t v - opV (𝒦 P' hm') (dg g) t (w t)) + opV (𝒦 P' hm') (dg g) t (w t) - opV (𝒦 P' hm') Sp t (v - w t) := by rw [map_sub]; abel
    have h5 := ((opV (𝒦 P' hm') Sp t).le_opNorm (v - w t)).trans (mul_le_mul_of_nonneg_right a1 (norm_nonneg _))
    rw [h4]
    linarith [norm_sub_le ((opV (𝒦 P' hm') Sp t v - opV (𝒦 P' hm') (dg g) t (w t)) + opV (𝒦 P' hm') (dg g) t (w t)) (opV (𝒦 P' hm') Sp t (v - w t)), norm_add_le (opV (𝒦 P' hm') Sp t v - opV (𝒦 P' hm') (dg g) t (w t)) (opV (𝒦 P' hm') (dg g) t (w t))]
  -- back to the given parameters
  have hback : Tendsto (fun t => ‖opV (𝒦 P h) Sp t (w t)‖) atTop (nhds 0) := by
    have h1 := as_compat h𝒦 h hm' (P := P) (P' := P') rfl hK hK' (y := P.Y) le_rfl le_rfl hAS
    have h2 : Tendsto (fun t => ‖opV (𝒦 P h) Sp t (w t) - opV (𝒦 P' hm') Sp t (w t)‖ + ‖opV (𝒦 P' hm') Sp t (w t)‖) atTop (nhds (0 + 0)) := h1.add hSn
    rw [add_zero] at h2
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) h2
    have h3 := norm_add_le (opV (𝒦 P h) Sp t (w t) - opV (𝒦 P' hm') Sp t (w t)) (opV (𝒦 P' hm') Sp t (w t))
    rwa [sub_add_cancel] at h3
  refine hback.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have e1 : w t = T.toFam (T.U (0, 0, -t) u) := evolF_toFam t u
  have e2 := congrArg (fun Ψ : Sym Idx.one Idx.one => ‖(𝒦 P h).op t (ballReg (4 * t ^ (1 + P.δ))) Ψ (T.toFam (T.U (0, 0, -t) u))‖) (scaled_spread Z hε ht)
  exact (congrArg (fun v : T.Fam (Idx.single Unit) => ‖opV (𝒦 P h) Sp t v‖) e1).trans e2

end IsingCompleteness.VelMain
