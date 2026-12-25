-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionPiece

/-!
# A state on the cells is a synthesis of occupied vectors

The first half of `parts_sum` of `Calculus/Frame.lean`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- Sums with the weights of the names. -/
theorem norm_wgt_sum {𝒯 : Cutting} {ι : Type} [Fintype ι] {𝒩 : Finset (ι × 𝒯.Z)} {n₀ : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (g : Nm 𝒯 ι 𝒩 n₀ → X) {C : ℝ} (hg : ∀ s, ‖g s‖ ≤ C) :
    ‖∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • g s‖ ≤ (∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s) * C := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wgt_nonneg s)]
  exact mul_le_mul_of_nonneg_left (hg s) (wgt_nonneg s)

open scoped Classical in
set_option maxHeartbeats 1600000 in
-- the whole decomposition
theorem decomp (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₀ : ℕ) (hn : Y < (n₀ + 1) * T.m) {C₀ d₀ : ℝ} (hC₀ : 0 < C₀) (H : ReadAll T ω C₀ d₀) : ∃ K c r₀ : ℝ, 0 < K ∧ 0 < c ∧ 0 < r₀ ∧
    ∀ (𝒯 : Cutting) (ι : Type) [Fintype ι] (𝒩 : Finset (ι × 𝒯.Z)) (P d r : ℝ) (D' : 𝒯.Z → Set Plane) (v : T.HH ι) (ε : ℝ), PartsOK T ω C₀ d₀ 𝒯 ι 𝒩 n₀ P d → r₀ ≤ r → 3 * r ≤ d → K * P * Real.exp (-(c * r)) ≤ 1 →
      (∀ c x, (∃ y ∈ D' c, dist x y ≤ r) → x ∈ 𝒯.D c) → Nonempty ι → T.Occupied v → EnergiesIn (T.stepH ι) (Set.Iic Y) v → OnReg Em {x | ∃ c, (x.1, c) ∈ 𝒩 ∧ x.2 ∈ D' c} ε v →
        ∃ y : ∀ s : Nm 𝒯 ι 𝒩 n₀, T.HH (Fin s.1), (∀ s, T.Occupied (y s)) ∧ (∀ s, ‖y s‖ ≤ 2 ^ (n₀ + 1) * ‖v‖) ∧
          (∀ s, ‖Em.emb _ (y s) - S.KE ω (ownCells s.2.cell) (Em.emb _ (y s))‖ ≤ K * P * Real.exp (-(c * Real.sqrt r)) * ‖v‖) ∧
          ‖Em.emb ι v - ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s))‖ ≤ ε + K * P * Real.exp (-(c * Real.sqrt r)) * (1 + ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s) * ‖v‖ := by
  have hlat := hIn.lattice
  have hm := T.m_pos
  -- the cutoff
  set Y₁ := max Y (T.m / 2) with hY₁
  have hY₁n : Y₁ < (n₀ + 1) * T.m := max_lt hn (by nlinarith [Nat.cast_nonneg (α := ℝ) n₀])
  set b := (Y₁ + (n₀ + 1) * T.m) / 2 with hb
  have hYb : Y₁ < b := by rw [hb]; linarith
  have hbn : b < (n₀ + 1) * T.m := by rw [hb]; linarith
  have hY₁m : T.m / 2 ≤ Y₁ := le_max_right _ _
  have hab : T.m / 4 < b := by linarith
  obtain ⟨Λ, F, hΛ, hF, h01, hF1⟩ := exists_gevrey_cutoff (T.m / 4) (T.m / 2) Y₁ b (by linarith) hY₁m hYb
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨C₁, c₁, r₁, hC₁, hc₁, hr₁, H1⟩ := piece Em hIn hω (T.m / 4) b (by positivity) hab hC₀ H
  obtain ⟨C₂, c₂, r₂, hC₂, hc₂, H2⟩ := Kread_fun (T := T) (ω := ω) hlat hω (T.m / 4) b (by positivity) hab
  set C := max C₁ C₂ with hC
  set c := min c₁ c₂ with hc
  have hC0 : 0 < C := lt_max_of_lt_left hC₁
  have hc0 : 0 < c := lt_min hc₁ hc₂
  have hΛs : 1 ≤ Real.sqrt Λ := by rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hΛ
  refine ⟨C * Λ ^ 3 * (4 * 2 ^ (n₀ + 1)), c / Real.sqrt Λ, max r₁ (max r₂ 1), by positivity, by positivity, lt_max_of_lt_left hr₁,
    fun 𝒯 ι _ 𝒩 P d r D' v ε hOK hr hrd hsm hD' hι ho hE hreg => ?_⟩
  have hrr₁ : r₁ ≤ r := (le_max_left _ _).trans hr
  have hrr₂ : r₂ ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr1 : 1 ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 ≤ r := by linarith
  have hP0 : 0 ≤ P := zero_le_one.trans hOK.covA.1
  set θ := C * P * Λ ^ 3 * Real.exp (-(c * Real.sqrt (r / Λ))) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hKθ : C * Λ ^ 3 * (4 * 2 ^ (n₀ + 1)) * P * Real.exp (-(c / Real.sqrt Λ * Real.sqrt r)) = 4 * 2 ^ (n₀ + 1) * θ := by
    have e : c / Real.sqrt Λ * Real.sqrt r = c * Real.sqrt (r / Λ) := by rw [Real.sqrt_div hr0]; ring
    rw [e, hθ]; ring
  have hone : (1 : ℝ) ≤ Λ ^ 3 * (4 * 2 ^ (n₀ + 1)) := by
    have h1 : (1 : ℝ) ≤ Λ ^ 3 := one_le_pow₀ hΛ
    have h2 : (1 : ℝ) ≤ 2 ^ (n₀ + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hsm' : C * P * Real.exp (-(c * r)) ≤ 1 := by
    refine le_trans ?_ hsm
    have h1 : Real.exp (-(c * r)) ≤ Real.exp (-(c / Real.sqrt Λ * r)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (div_le_self hc0.le hΛs) hr0))
    calc C * P * Real.exp (-(c * r)) ≤ C * P * Real.exp (-(c / Real.sqrt Λ * r)) := by gcongr
      _ ≤ (C * P * Real.exp (-(c / Real.sqrt Λ * r))) * (Λ ^ 3 * (4 * 2 ^ (n₀ + 1))) := le_mul_of_one_le_right (by positivity) hone
      _ = _ := by ring
  have hθ₁ : C₁ * P * Λ ^ 3 * Real.exp (-(c₁ * Real.sqrt (r / Λ))) ≤ θ := by
    rw [hθ]; gcongr
    · exact le_max_left _ _
    · exact min_le_left _ _
  have hsm₁ : C₁ * P * Real.exp (-(c₁ * r)) ≤ 1 := by
    refine le_trans ?_ hsm'
    gcongr
    · exact le_max_left _ _
    · exact min_le_left _ _
  -- the cells, each in its own copy
  set β : 𝒩 → ι := fun x => x.1.1 with hβ
  set B : Set (𝒩 × Plane) := ownCells (fun x : 𝒩 => D' x.1.2) with hB
  set A : Set (ι × Plane) := {x | ∃ c, (x.1, c) ∈ 𝒩 ∧ x.2 ∈ D' c} with hA
  have hBc : nbhd r B ⊆ ownCells (fun x : 𝒩 => 𝒯.D x.1.2) := by
    rintro x ⟨y, hy, hxy⟩
    exact hD' _ _ ⟨y, hy, hxy⟩
  have hBB : B ⊆ nbhd r B := subset_nbhd hr0 B
  have hcovB' : Cov P (nbhd r B) := hOK.covA.mono le_rfl hBc
  have hcovB : Cov P B := hcovB'.mono le_rfl hBB
  have hsepB' : SeparatedBy β d (nbhd r B) := fun x hx y hy h h' => hOK.sepA x (hBc hx) y (hBc hy) h h'
  have hsepB : SeparatedBy β d B := fun x hx y hy h h' => hsepB' x (hBB hx) y (hBB hy) h h'
  have hrd2 : rd T C₀ P d ≤ 1 / 2 := hOK.small.trans (by norm_num)
  have hKB : KRead T ω C₀ β P d B := H _ _ β P d B hOK.d_ge hcovB hsepB hrd2
  have hKB' : KRead T ω C₀ β P d (nbhd r B) := H _ _ β P d _ hOK.d_ge hcovB' hsepB' hrd2
  have himg : Clus.imgReg β B = A := by
    ext x
    constructor
    · rintro ⟨i, hi, hx⟩
      refine ⟨i.1.2, ?_, hx⟩
      rw [← hi]
      exact i.2
    · rintro ⟨c, hc, hx⟩
      exact ⟨⟨(x.1, c), hc⟩, rfl, hx⟩
  -- the state on the cells
  set g := S.KE ω A (Em.emb ι v) with hg
  have hgn : ‖g‖ ≤ ‖v‖ := (norm_KE_le _ _).trans_eq ((Em.emb ι).norm_map v)
  obtain ⟨f₀, hf₀, hf₀g, hf₀n⟩ := hKB.surj g (by rw [himg, hg, KE_idem])
  have hf₀v : ‖f₀‖ ≤ 2 * ‖v‖ := hf₀n.trans (by linarith)
  have hf₀u : S.KE ω Set.univ f₀ = f₀ := by rw [← hf₀]; exact (KE_KE_of_subset (Set.subset_univ B) f₀).2
  let Fι := funOf F (S.Kheat ω fun _ : ι => 1)
  let Fκ := funOf F (S.Kheat ω fun _ : 𝒩 => 1)
  have hFc : Continuous (ofEnergy F) := continuous_ofEnergy hF
  have hFv : Fι (Em.emb ι v) = Em.emb ι v := by
    have h1 := energies_gap Em hlat hω (γ := T.m / 2) (by positivity) (by linarith) (occupied_vac ho) hE
    have h2 : fc (ofEnergy F) (T.stepH ι) v = v := fc_eq_self stepH_pos h1 hFc fun E hE' => by
      unfold ofEnergy
      rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, neg_neg]
      exact hF1 E ⟨hE'.1, hE'.2.trans (le_max_left _ _)⟩
    have h3 := emb_fc Em hlat hω hFc v
    rw [h2] at h3
    exact h3.symm
  have hF1n : ∀ f, ‖Fι f‖ ≤ ‖f‖ := fun f => by
    refine (norm_fc_le (Kheat_one_pos hlat hω) Kheat_one_norm zero_le_one (fun x _ => ?_) f).trans_eq (one_mul _)
    unfold ofEnergy
    split_ifs
    · simp
    · rw [abs_of_nonneg (h01 _).1]
      exact (h01 _).2
  have s1 : ‖Em.emb ι v - Fι g‖ ≤ ε := by
    conv_lhs => rw [← hFv]
    rw [← map_sub]
    exact (hF1n _).trans hreg
  have s2 : ‖Fι g - S.Kread ω β (nbhd r B) (Fκ f₀)‖ ≤ θ * (2 * ‖v‖) := by
    have h1 := H2 C₀ 𝒩 ι β P (3 * r) Λ P d P d F B (by linarith) hΛ hF hcovB (fun x hx y hy h h' => hrd.trans (hsepB x hx y hy h h')) ?_ hKB (by rw [show 3 * r / 3 = r by ring]; exact hKB') f₀
    · rw [show 3 * r / 3 = r by ring, hf₀, hf₀g] at h1
      refine h1.trans (mul_le_mul ?_ hf₀v (norm_nonneg _) hθ0)
      rw [hθ]; gcongr
      · exact le_max_right _ _
      · exact min_le_right _ _
      · linarith
    · refine le_trans ?_ hsm'
      gcongr
      · exact le_max_right _ _
      · exact min_le_right _ _
      · linarith
  -- the parts
  have hzero : ∀ A' : Finset 𝒩, n₀ < A'.card → Fκ (hoe A' f₀) = 0 := by
    intro A' hA'
    let e : Fin A'.card → 𝒩 := fun i => (A'.equivFin.symm i).1
    have he : Function.Injective e := Subtype.val_injective.comp A'.equivFin.symm.injective
    have hrange : Set.range e = (A' : Set 𝒩) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (A'.equivFin.symm i).2
      · intro hx
        exact ⟨A'.equivFin ⟨x, hx⟩, by simp [e]⟩
    obtain ⟨y, hyo, hyE, -, -, -, hy0⟩ := H1 (Fin A'.card) 𝒩 e P Λ r F B (hoe A' f₀) he hrr₁ hΛ hF h01 hcovB hsm₁ (hoe_KE A' B f₀ hf₀) (by rw [hrange]; exact hoe_copy A' f₀) (fun i => hoe_mean (A'.equivFin.symm i).2 f₀)
    refine hy0 ?_
    by_contra hne
    have h1 := occupied_card hyo (EnergiesIn.mono hyE fun E hE' => hE'.2) hne
    rw [Fintype.card_fin] at h1
    have h2 : (n₀ : ℝ) + 1 ≤ A'.card := by exact_mod_cast hA'
    nlinarith [mul_le_mul_of_nonneg_right h2 hm.le]
  have hsum : Fκ f₀ = ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Fκ (hoe (nset s) f₀) := by
    rw [← sum_sets (fun A' : Finset 𝒩 => Fκ (hoe A' f₀)) hzero, ← map_sum, sum_hoe f₀ hf₀u]
  have hmem : ∀ (s : Nm 𝒯 ι 𝒩 n₀) (i : Fin s.1), Names.sub s.2 i ∈ nset s := fun s i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  choose y hyo hyE hyn hy1 hy2 hy0 using fun s : Nm 𝒯 ι 𝒩 n₀ => H1 (Fin s.1) 𝒩 (Names.sub s.2) P Λ r F B (hoe (nset s) f₀) (Names.sub_inj s.2) hrr₁ hΛ hF h01 hcovB hsm₁ (hoe_KE _ B f₀ hf₀)
    (by rw [← coe_nset]; exact hoe_copy _ f₀) (fun i => hoe_mean (hmem s i) f₀)
  have hhn : ∀ s : Nm 𝒯 ι 𝒩 n₀, ‖hoe (nset s) f₀‖ ≤ 2 ^ (n₀ + 1) * ‖v‖ := fun s => by
    refine (norm_hoe_le _ f₀).trans ?_
    rw [card_nset]
    have h1 : (2 : ℝ) ^ (s.1 : ℕ) ≤ 2 ^ n₀ := pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 s.1.2)
    calc (2 : ℝ) ^ (s.1 : ℕ) * ‖f₀‖ ≤ 2 ^ n₀ * (2 * ‖v‖) := by gcongr
      _ = _ := by ring
  have hR : ∀ s : Nm 𝒯 ι 𝒩 n₀, nbhd r (liftReg (Names.sub s.2) B) ⊆ ownCells s.2.cell := by
    rintro s x ⟨y', hy', hxy⟩
    exact hD' _ _ ⟨y', hy', hxy⟩
  have hhθ : ∀ s : Nm 𝒯 ι 𝒩 n₀, C₁ * P * Λ ^ 3 * Real.exp (-(c₁ * Real.sqrt (r / Λ))) * ‖hoe (nset s) f₀‖ ≤ θ * (2 ^ (n₀ + 1) * ‖v‖) := fun s => mul_le_mul hθ₁ (hhn s) (norm_nonneg _) hθ0
  have s3 : ∀ s : Nm 𝒯 ι 𝒩 n₀, ‖S.Kread ω β (nbhd r B) (Fκ (hoe (nset s) f₀)) - Kn S ω s (Em.emb _ (y s))‖ ≤ 4 * (θ * (2 ^ (n₀ + 1) * ‖v‖)) := by
    intro s
    have hcs : Cov P (nbhd r (liftReg (Names.sub s.2) B)) := (hOK.cov s).mono le_rfl (hR s)
    obtain ⟨D₁, -, hKe, -, -, -⟩ := inj_kread (T := T) (ω := ω) hC₀ H (Names.sub_inj s.2) hcs 1 one_pos
    have hKs : KRead T ω C₀ (β ∘ Names.sub s.2) P d (nbhd r (liftReg (Names.sub s.2) B)) := H _ _ _ P d _ hOK.d_ge hcs (fun x hx y hy h h' => hOK.sep s x (hR s hx) y (hR s hy) h h') hrd2
    have hcomp := hKe.comp hω hKB' hKs (fun x hx => by obtain ⟨y', hy', hxy⟩ := hx; exact ⟨y', hy', hxy⟩) (Em.emb _ (y s))
    have h1 : ‖S.Kread ω β (nbhd r B) (Fκ (hoe (nset s) f₀)) - S.Kread ω β (nbhd r B) (S.Kread ω (Names.sub s.2) (nbhd r (liftReg (Names.sub s.2) B)) (Em.emb _ (y s)))‖ ≤ 2 * (θ * (2 ^ (n₀ + 1) * ‖v‖)) := by
      rw [← map_sub]
      exact (hKB'.norm _).trans (mul_le_mul_of_nonneg_left ((hy1 s).trans (hhθ s)) (by norm_num))
    have h2 : ‖S.Kread ω (β ∘ Names.sub s.2) (nbhd r (liftReg (Names.sub s.2) B)) (Em.emb _ (y s)) - Kn S ω s (Em.emb _ (y s))‖ ≤ 2 * (θ * (2 ^ (n₀ + 1) * ‖v‖)) := by
      rw [norm_sub_rev]
      exact (hKs.agree_tail hω (hOK.kread s) (hR s) _).trans (mul_le_mul_of_nonneg_left ((hy2 s).trans (hhθ s)) (by norm_num))
    rw [hcomp] at h1
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have s4 : ‖S.Kread ω β (nbhd r B) (Fκ f₀) - ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s))‖ ≤ (∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s) * (4 * (θ * (2 ^ (n₀ + 1) * ‖v‖))) := by
    rw [hsum, map_sum, ← Finset.sum_sub_distrib]
    refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl fun s _ => ?_))) (norm_wgt_sum _ s3)
    rw [map_smul, smul_sub]
  have hM0 : 0 ≤ ∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s := Finset.sum_nonneg fun s _ => wgt_nonneg s
  have h2n : (1 : ℝ) ≤ 2 ^ (n₀ + 1) := one_le_pow₀ (by norm_num)
  have hθv : 0 ≤ θ * ‖v‖ := by positivity
  refine ⟨y, hyo, fun s => (hyn s).trans (hhn s), fun s => ?_, ?_⟩
  · rw [hKθ]
    refine (KE_tail_mono (hR s) _).trans ((hy2 s).trans ((hhθ s).trans ?_))
    have : 0 ≤ (2 : ℝ) ^ (n₀ + 1) * (θ * ‖v‖) := by positivity
    nlinarith
  · rw [hKθ]
    have e1 : Em.emb ι v - ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s)) = (Em.emb ι v - Fι g) + (Fι g - S.Kread ω β (nbhd r B) (Fκ f₀)) +
        (S.Kread ω β (nbhd r B) (Fκ f₀) - ∑ s : Nm 𝒯 ι 𝒩 n₀, (wgt s : ℂ) • Kn S ω s (Em.emb _ (y s))) := by abel
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add s1 s2)) s4).trans ?_)
    have h3 : θ * (2 * ‖v‖) ≤ 4 * 2 ^ (n₀ + 1) * (θ * ‖v‖) := by nlinarith
    calc ε + θ * (2 * ‖v‖) + (∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s) * (4 * (θ * (2 ^ (n₀ + 1) * ‖v‖))) ≤ ε + 4 * 2 ^ (n₀ + 1) * (θ * ‖v‖) + (∑ s : Nm 𝒯 ι 𝒩 n₀, wgt s) * (4 * (θ * (2 ^ (n₀ + 1) * ‖v‖))) := by linarith
      _ = _ := by ring

end

end IsingCompleteness.Mot
