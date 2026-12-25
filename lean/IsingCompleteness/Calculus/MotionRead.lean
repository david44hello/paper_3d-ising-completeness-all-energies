-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionRow
public import IsingCompleteness.Calculus.MotionFam

/-!
# Product maps on the ultraproduct
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

theorem Cov.img {ι κ : Type} {P : ℝ} {B : Set (ι × Plane)} (h : Cov P B) (β : ι → κ) : Cov P (Clus.imgReg β B) := by
  obtain ⟨h1, p, hp, hc⟩ := h
  exact ⟨h1, p, hp, Clus.Covered.img hc β⟩

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-! ### Copies -/

section
variable {ι : Type} [Fintype ι]

theorem KE_copy (K : Set ι) (B : Set (ι × Plane)) (f : S.KK ω ι) :
    S.KE ω (copyReg K) (S.KE ω B f) = S.KE ω (B ∩ copyReg K) f ∧ S.KE ω B (S.KE ω (copyReg K) f) = S.KE ω (B ∩ copyReg K) f := by
  have h1 : (S.KE ω (copyReg K)).comp (S.KE ω B) = S.KE ω (B ∩ copyReg K) :=
    (Ultra.map_comp _ _ (opBdd_EB _) (opBdd_EB _)).trans (congrArg (Ultra.map ω) (funext fun k => ContinuousLinearMap.ext fun f => (EB_copy S k K B f).1))
  have h2 : (S.KE ω B).comp (S.KE ω (copyReg K)) = S.KE ω (B ∩ copyReg K) :=
    (Ultra.map_comp _ _ (opBdd_EB _) (opBdd_EB _)).trans (congrArg (Ultra.map ω) (funext fun k => ContinuousLinearMap.ext fun f => (EB_copy S k K B f).2))
  exact ⟨congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω ι => L f) h1, congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω ι => L f) h2⟩

/-- The projection to the functions of the copies `K` does not see the time in the other copies. -/
theorem KE_copy_heat (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (K : Set ι) (t : ι → ℝ) (ht : ∀ i ∈ K, t i = 0) (f : S.KK ω ι) :
    S.KE ω (copyReg K) (S.Kheat ω t f) = S.KE ω (copyReg K) f := by
  obtain ⟨k₀, hk₀⟩ := row_facts T hIn
  have h : (S.KE ω (copyReg K)).comp (S.Kheat ω t) = S.KE ω (copyReg K) := by
    refine (Ultra.map_comp _ _ (opBdd_EB _) (opBdd_heatN _)).trans (map_congr_ev ((opBdd_EB _).comp (opBdd_heatN _)) (opBdd_EB _) ?_)
    filter_upwards [ev_ge hω k₀] with k hk
    refine ContinuousLinearMap.ext fun f => ext_inner_left ℂ fun g => ?_
    have h1 := (EB_isSelfAdjoint S k (copyReg K)).isSymmetric
    have h2 := ((hk₀ k hk ι).heat_pos fun i => ⌈t i * S.R k⌉₊).isSelfAdjoint.isSymmetric
    have h3 := heatN_copy S k K (fun i => ⌈t i * S.R k⌉₊) (fun i hi => by rw [ht i hi, zero_mul, Nat.ceil_zero]) g
    calc ⟪g, S.EB k (copyReg K) (S.heatN k (fun i => ⌈t i * S.R k⌉₊) f)⟫_ℂ = ⟪S.EB k (copyReg K) g, S.heatN k (fun i => ⌈t i * S.R k⌉₊) f⟫_ℂ := (h1 g _).symm
      _ = ⟪S.heatN k (fun i => ⌈t i * S.R k⌉₊) (S.EB k (copyReg K) g), f⟫_ℂ := (h2 _ f).symm
      _ = ⟪S.EB k (copyReg K) g, f⟫_ℂ := by rw [h3]
      _ = _ := h1 g f
  exact congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω ι => L f) h

/-- A vector of the ultraproduct is occupied if its mean over every copy vanishes. -/
def KOcc (f : S.KK ω ι) : Prop := ∀ a : ι, S.KE ω (copyReg {a}ᶜ) f = 0

theorem KOcc.KE {f : S.KK ω ι} (h : KOcc f) (B : Set (ι × Plane)) : KOcc (S.KE ω B f) := fun a => by
  rw [(KE_copy _ B f).1, ← (KE_copy _ B f).2, h a, map_zero]

theorem KOcc.sub {f g : S.KK ω ι} (h : KOcc f) (h' : KOcc g) : KOcc (f - g) := fun a => by rw [map_sub, h a, h' a, sub_zero]

variable (Em : T.Embedding ω)

/-- Vectors that are orthogonal to the vacuum in every factor have mean zero over every copy. -/
theorem kocc_emb (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {v : T.HH ι} (hv : T.Occupied v) : KOcc (Em.emb ι v) := by
  classical
  intro a
  have hm := T.m_pos
  -- the evolution in the copy `a` for the time `n`
  have hb : ∀ n : ℕ, ‖S.KE ω (copyReg {a}ᶜ) (Em.emb ι v)‖ ≤ Real.exp (-T.m) ^ n * ‖v‖ := by
    intro n
    let t : ι → ℝ := fun i => if i = a then (n : ℝ) else 0
    have ht : ∀ i, 0 ≤ t i := fun i => by simp only [t]; split_ifs <;> positivity
    rw [← KE_copy_heat hIn hω {a}ᶜ t (fun i hi => if_neg hi), ← Em.emb_heat ι t v ht]
    refine (norm_KE_le _ _).trans ?_
    rw [LinearIsometry.norm_map]
    have e : T.heatH t v = HT.map (fun i : ι => (T.heat (t i)).comp (occ1 T)) v := by
      have e1 : (T.heatH t).comp T.occ = HT.map (fun i : ι => (T.heat (t i)).comp (occ1 T)) := HT.map_comp _ _
      rw [← e1, ContinuousLinearMap.comp_apply, show T.occ v = v from hv]
    rw [e]
    refine ContinuousLinearMap.le_of_opNorm_le _ ((HT.norm_map_le _).trans ?_) v
    have h1 : ∀ i, ‖(T.heat (t i)).comp (occ1 T)‖ ≤ if i = a then Real.exp (-T.m) ^ n else 1 := by
      intro i
      refine ContinuousLinearMap.opNorm_le_bound _ (by split_ifs <;> positivity) fun ψ => ?_
      rw [ContinuousLinearMap.comp_apply]
      by_cases hi : i = a
      · rw [if_pos hi]
        have hti : t i = (n : ℝ) := if_pos hi
        rw [hti]
        have h2 : ∀ (n : ℕ) (φ : T.H), ⟪T.vac, φ⟫_ℂ = 0 → ‖T.heat n φ‖ ≤ Real.exp (-T.m) ^ n * ‖φ‖ := by
          intro n
          induction n with
          | zero =>
            intro φ _
            rw [Nat.cast_zero, pow_zero, one_mul]
            exact (ContinuousLinearMap.le_of_opNorm_le _ (norm_heat_le 0 le_rfl) φ).trans_eq (one_mul _)
          | succ n ih =>
            intro φ hφ
            have h3 : T.heat ((n + 1 : ℕ) : ℝ) φ = T.heat n (T.heat 1 φ) := by
              have := heatC_add (T := T) (ζ := ((n : ℝ) : ℂ)) (ζ' := ((1 : ℝ) : ℂ)) (by simp) (by simp)
              rw [heatC_real _ (Nat.cast_nonneg n), heatC_real 1 zero_le_one, ← Complex.ofReal_add, heatC_real _ (by positivity)] at this
              rw [Nat.cast_succ, ← this]
              rfl
            have h4 : ⟪T.vac, T.heat 1 φ⟫_ℂ = 0 := by
              have h := (heat_isPositive (T := T) 1 zero_le_one).isSelfAdjoint.isSymmetric T.vac φ
              change ⟪T.heat 1 T.vac, φ⟫_ℂ = ⟪T.vac, T.heat 1 φ⟫_ℂ at h
              rw [← h, Basics.heat_vac 1 zero_le_one, hφ]
            rw [h3, pow_succ, mul_assoc]
            exact (ih _ h4).trans (mul_le_mul_of_nonneg_left (norm_heat_occ hm.le φ hφ) (by positivity))
        exact (h2 n _ (inner_vac_occ1 ψ)).trans (mul_le_mul_of_nonneg_left (norm_occ1_le ψ) (by positivity))
      · rw [if_neg hi, one_mul]
        have hti : t i = 0 := if_neg hi
        rw [hti]
        exact ((ContinuousLinearMap.le_of_opNorm_le _ (norm_heat_le 0 le_rfl) _).trans_eq (one_mul _)).trans (norm_occ1_le ψ)
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.prod_ite_eq' Finset.univ a]
    simp
  have hlim : Tendsto (fun n : ℕ => Real.exp (-T.m) ^ n * ‖v‖) atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-T.m)).le (Real.exp_lt_one_iff.2 (by linarith))).mul_const ‖v‖
    rwa [zero_mul] at this
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hb)

end

/-! ### The product maps -/

/-- The error of a product map at the distance `D` for a region with `P` balls. -/
noncomputable def rd (T : ScalingLimit S) (C P D : ℝ) : ℝ := C * P * Real.exp (-(T.m / 6 * D))

/-- What a product map satisfies. -/
structure KRead (T : ScalingLimit S) (ω : Ultrafilter ℕ) (C : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ] (β : ι → κ) (P D : ℝ) (B : Set (ι × Plane)) : Prop where
  norm : ∀ f : S.KK ω ι, ‖S.Kread ω β B f‖ ≤ 2 * ‖f‖
  fix : ∀ f : S.KK ω ι, S.Kread ω β B (S.KE ω B f) = S.Kread ω β B f
  inner : ∀ f g : S.KK ω ι, ‖⟪S.Kread ω β B f, S.Kread ω β B g⟫_ℂ - ⟪S.KE ω B f, S.KE ω B g⟫_ℂ‖ ≤ rd T C P D * ‖f‖ * ‖g‖
  img : ∀ X : Set (κ × Plane), Clus.imgReg β B ⊆ X → ∀ f : S.KK ω ι, S.KE ω X (S.Kread ω β B f) = S.Kread ω β B f
  heat : ∀ (t : κ → ℝ) (f : S.KK ω ι), ‖S.Kheat ω t (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.Kheat ω (t ∘ β) (S.KE ω B f))‖ ≤ rd T C P D * ‖f‖
  cexp : ∀ (X : Set (κ × Plane)) (f : S.KK ω ι), ‖S.KE ω X (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.KE ω (liftReg β X) (S.KE ω B f))‖ ≤ rd T C P D * ‖f‖
  surj : ∀ u : S.KK ω κ, S.KE ω (Clus.imgReg β B) u = u → ∃ G : S.KK ω ι, S.KE ω B G = G ∧ S.Kread ω β B G = u ∧ ‖G‖ ≤ 2 * ‖u‖
  read : ∃ k₀, ∀ k ≥ k₀, S.IsReading k β B (S.readN k β B) ∧ ‖S.readN k β B‖ ≤ 2

theorem kread_of (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (P D : ℝ) (B : Set (ι × Plane)),
    d₀ ≤ D → Cov P B → SeparatedBy β D B → rd T C P D ≤ 1 / 2 → KRead T ω C β P D B := by
  have hm := T.m_pos
  obtain ⟨C₁, d₁, k₁, hC₁, hd₁, H⟩ := Clus.prop_products' T hIn (T.m / 2) (by linarith) (by linarith)
  obtain ⟨C₂, d₂, k₂, hC₂, hd₂, H2⟩ := Clus.mix_sites T hIn (T.m / 2) (by linarith) (by linarith)
  refine ⟨C₁ + 2 * C₂, max d₁ d₂, by positivity, hd₁.trans (le_max_left _ _), fun ι κ _ _ β P D B hD hB hsep hsmall => ?_⟩
  obtain ⟨hP, p, hp, hcov⟩ := hB
  have hD1 : 0 ≤ D := by linarith [le_max_left d₁ d₂]
  have hE : Real.exp (-(T.m / 2 * (D / 3))) = Real.exp (-(T.m / 6 * D)) := by congr 1; ring
  have hE' : Real.exp (-(T.m / 2 * D)) ≤ Real.exp (-(T.m / 6 * D)) := Real.exp_le_exp.2 (by nlinarith)
  have hle : C₁ * p * Real.exp (-(T.m / 2 * (D / 3))) ≤ rd T (C₁ + 2 * C₂) P D := by
    unfold rd
    rw [hE]
    gcongr
    linarith
  have hk : ∀ k ≥ k₁, _ := fun k hk => H k hk ι κ β p D B ((le_max_left _ _).trans hD) hcov hsep (hle.trans hsmall)
  have hopR : Ultra.OpBdd fun k => S.readN k β B := opBdd_of_ge 2 k₁ fun k hk' => (hk k hk').2.1
  have hopN : Ultra.OpBdd fun k => S.readN k β (nbhd (D / 3) B) := opBdd_of_ge 2 k₁ fun k hk' => (hk k hk').2.2.2.2.2
  have hev := ev_ge hω k₁
  have hrd : 0 ≤ rd T (C₁ + 2 * C₂) P D := by unfold rd; positivity
  refine ⟨fun f => norm_map_apply_le hopR 2 (hev.mono fun k hk' => (hk k hk').2.1) f, fun f => ?_, fun f g => ?_, fun X hX f => ?_, fun t f => ?_, fun X f => ?_, fun u hu => ?_,
    ⟨k₁, fun k hk' => ⟨(hk k hk').1, (hk k hk').2.1⟩⟩⟩
  · have e : (S.Kread ω β B).comp (S.KE ω B) = S.Kread ω β B :=
      (Ultra.map_comp _ _ hopR (opBdd_EB B)).trans (map_congr_ev (hopR.comp (opBdd_EB B)) hopR (hev.mono fun k hk' => (hk k hk').1.1))
    exact congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω κ => L f) e
  · obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω f
    obtain ⟨y, hy, rfl⟩ := Ultra.exists_mk hω g
    have e1 : ∀ z : ∀ k, S.L2 ι k, Ultra.Bdd z → S.Kread ω β B (Ultra.mk ω z) = Ultra.mk ω fun k => S.readN k β B (z k) := fun z hz => Ultra.map_mk _ hopR _ hz
    have e2 : ∀ z : ∀ k, S.L2 ι k, Ultra.Bdd z → S.KE ω B (Ultra.mk ω z) = Ultra.mk ω fun k => S.EB k B (z k) := fun z hz => Ultra.map_mk _ (opBdd_EB B) _ hz
    rw [e1 x hx, e1 y hy, e2 x hx, e2 y hy]
    have h1 := (Ultra.inner_mk (ω := ω) _ _ (hopR.apply hx) (hopR.apply hy)).sub (Ultra.inner_mk (ω := ω) _ _ ((opBdd_EB B).apply hx) ((opBdd_EB B).apply hy))
    have h2 := ((Ultra.norm_mk (ω := ω) x hx).const_mul (rd T (C₁ + 2 * C₂) P D)).mul (Ultra.norm_mk (ω := ω) y hy)
    refine le_of_tendsto_of_tendsto h1.norm h2 (hev.mono fun k hk' => ?_)
    exact ((hk k hk').2.2.1 (x k) (y k)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (norm_nonneg _))
  · have e : (S.KE ω X).comp (S.Kread ω β B) = S.Kread ω β B :=
      (Ultra.map_comp _ _ (opBdd_EB X) hopR).trans (map_congr_ev ((opBdd_EB X).comp hopR) hopR (hev.mono fun k hk' => read_img (hk k hk').1 hX))
    exact congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω κ => L f) e
  · have hO1 := (opBdd_heatN (S := S) (ι := κ) fun k i => ⌈t i * S.R k⌉₊).comp hopR
    have hO2 := hopN.comp ((opBdd_heatN (S := S) (ι := ι) fun k i => ⌈(t ∘ β) i * S.R k⌉₊).comp (opBdd_EB B))
    have e : S.Kheat ω t (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.Kheat ω (t ∘ β) (S.KE ω B f)) =
        Ultra.map ω (fun k => (S.heatN k fun i => ⌈t i * S.R k⌉₊).comp (S.readN k β B) - (S.readN k β (nbhd (D / 3) B)).comp ((S.heatN k fun i => ⌈(t ∘ β) i * S.R k⌉₊).comp (S.EB k B))) f := by
      rw [Ultra.map_sub _ _ hO1 hO2, ← Ultra.map_comp _ _ (opBdd_heatN _) hopR, ← Ultra.map_comp _ _ hopN ((opBdd_heatN _).comp (opBdd_EB B)), ← Ultra.map_comp _ _ (opBdd_heatN _) (opBdd_EB B)]
      rfl
    rw [e]
    refine norm_map_apply_le (hO1.sub hO2) _ (hev.mono fun k hk' => ContinuousLinearMap.opNorm_le_bound _ hrd fun x => ?_) f
    exact ((hk k hk').2.2.2.1 (fun i => ⌈t i * S.R k⌉₊) x).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · have hO1 := (opBdd_EB (S := S) X).comp hopR
    have hO2 := hopN.comp ((opBdd_EB (S := S) (liftReg β X)).comp (opBdd_EB B))
    have e : S.KE ω X (S.Kread ω β B f) - S.Kread ω β (nbhd (D / 3) B) (S.KE ω (liftReg β X) (S.KE ω B f)) =
        Ultra.map ω (fun k => (S.EB k X).comp (S.readN k β B) - (S.readN k β (nbhd (D / 3) B)).comp ((S.EB k (liftReg β X)).comp (S.EB k B))) f := by
      rw [Ultra.map_sub _ _ hO1 hO2, ← Ultra.map_comp _ _ (opBdd_EB X) hopR, ← Ultra.map_comp _ _ hopN ((opBdd_EB _).comp (opBdd_EB B)), ← Ultra.map_comp _ _ (opBdd_EB _) (opBdd_EB B)]
      rfl
    rw [e]
    refine norm_map_apply_le (hO1.sub hO2) _ (hev.mono fun k hk' => ContinuousLinearMap.opNorm_le_bound _ hrd fun x => ?_) f
    exact ((hk k hk').2.2.2.2.1 X x).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · -- surjectivity
    have hsur : ∀ k ≥ k₂, ∀ u : S.L2 κ k, S.EB k (Clus.imgReg β B) u = u → ∃ G : S.L2 ι k, S.EB k B G = G ∧ S.readN k β B G = u ∧ ‖G‖ ≤ 2 * ‖u‖ := by
      intro k hk' u hu
      obtain ⟨hR, hM⟩ := H2 k hk'
      have hMix : Clus.MixAt S k C₂ d₂ (T.m / 2) := hM
      have hpat : Clus.Patched (S.R k) p (onRow (S.R k) B) := by
        have := Clus.Covered.patched hR hcov fun _ => 0
        rwa [Clus.shiftSites_zero] at this
      have hc := Clus.closeOn_sites hMix hC₂.le β ((le_max_right _ _).trans hD) (W := onRow (S.R k) B) (fun x hx y hy hne hβ =>
        (mul_le_mul_of_nonneg_right (hsep _ hx.2 _ hy.2 hne hβ) (Nat.cast_nonneg _)).trans (Clus.dist_pos_le hR _ _)) hpat
      set δ := 2 * (C₂ * p * Real.exp (-(T.m / 2 * D))) with hδ
      have hδ0 : 0 ≤ δ := by positivity
      have hδ1 : δ ≤ 1 / 2 := by
        refine le_trans ?_ hsmall
        unfold rd
        calc δ = 2 * C₂ * p * Real.exp (-(T.m / 2 * D)) := by rw [hδ]; ring
          _ ≤ (C₁ + 2 * C₂) * P * Real.exp (-(T.m / 6 * D)) := by gcongr; linarith
      obtain ⟨J, hJ⟩ := Clus.exists_sread hδ0 hc
      rw [Clus.readN_eq hJ.isReading]
      obtain ⟨G, h1, h2, h3⟩ := hJ.surj subset_rfl hc (u := u) (by rw [Clus.imgSites_onRow, ← Clus.EB_eq]; exact hu)
      refine ⟨G, h1, h2, h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
      have h4 : Real.exp (δ / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
      have h5 : Real.exp (1 / 2) ^ 2 ≤ 3 := by rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    obtain ⟨x, hx, rfl⟩ := Ultra.exists_mk hω u
    have e2 : S.KE ω (Clus.imgReg β B) (Ultra.mk ω x) = Ultra.mk ω fun k => S.EB k (Clus.imgReg β B) (x k) := Ultra.map_mk _ (opBdd_EB _) _ hx
    have hG : ∀ k, ∃ G : S.L2 ι k, ‖G‖ ≤ 2 * ‖x k‖ ∧ (k₂ ≤ k → S.EB k B G = G ∧ S.readN k β B G = S.EB k (Clus.imgReg β B) (x k)) := fun k => by
      by_cases h : k₂ ≤ k
      · obtain ⟨G, h1, h2, h3⟩ := hsur k h (S.EB k (Clus.imgReg β B) (x k)) (congrArg (fun L : S.L2 κ k →L[ℂ] S.L2 κ k => L (x k)) (EB_comp_of_subset S k _ _ subset_rfl).1)
        exact ⟨G, h3.trans (mul_le_mul_of_nonneg_left (Clus.EB_apply_norm_le S k _ _) zero_le_two), fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, by simp, fun h' => absurd h' h⟩
    choose G hG1 hG2 using hG
    have hGb : Ultra.Bdd G := by
      obtain ⟨M, hM⟩ := hx
      exact ⟨2 * M, fun k => (hG1 k).trans (mul_le_mul_of_nonneg_left (hM k) zero_le_two)⟩
    have hev2 := ev_ge hω k₂
    refine ⟨Ultra.mk ω G, ?_, ?_, ?_⟩
    · have e3 : S.KE ω B (Ultra.mk ω G) = Ultra.mk ω fun k => S.EB k B (G k) := Ultra.map_mk _ (opBdd_EB _) _ hGb
      rw [e3]
      refine Ultra.mk_congr _ _ ((opBdd_EB B).apply hGb) hGb (tendsto_const_nhds.congr' (hev2.mono fun k hk' => ?_))
      change 0 = ‖S.EB k B (G k) - G k‖
      rw [(hG2 k hk').1, sub_self, norm_zero]
    · have e3 : S.Kread ω β B (Ultra.mk ω G) = Ultra.mk ω fun k => S.readN k β B (G k) := Ultra.map_mk _ hopR _ hGb
      rw [e3, ← hu, e2]
      refine Ultra.mk_congr _ _ (hopR.apply hGb) ((opBdd_EB _).apply hx) (tendsto_const_nhds.congr' (hev2.mono fun k hk' => ?_))
      change 0 = ‖S.readN k β B (G k) - S.EB k (Clus.imgReg β B) (x k)‖
      rw [(hG2 k hk').2, sub_self, norm_zero]
    · exact le_of_tendsto_of_tendsto (Ultra.norm_mk (ω := ω) G hGb) ((Ultra.norm_mk (ω := ω) x hx).const_mul 2) (Eventually.of_forall hG1)

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {C : ℝ} {β : ι → κ} {P D P' D' : ℝ} {B B' : Set (ι × Plane)}

theorem KRead.opBdd (h : KRead T ω C β P D B) : Ultra.OpBdd fun k => S.readN k β B := by
  obtain ⟨k₀, hk⟩ := h.read
  exact opBdd_of_ge 2 k₀ fun k hk' => (hk k hk').2

/-- The reading of a larger region agrees with the reading of the smaller one. -/
theorem KRead.agree (hω : (ω : Filter ℕ) ≤ atTop) (h : KRead T ω C β P D B) (h' : KRead T ω C β P' D' B') (hB : B ⊆ B') (f : S.KK ω ι) :
    S.Kread ω β B' (S.KE ω B f) = S.Kread ω β B f := by
  obtain ⟨k₀, hk⟩ := h.read
  obtain ⟨k₁, hk₁⟩ := h'.read
  have e : (S.Kread ω β B').comp (S.KE ω B) = S.Kread ω β B := by
    refine (Ultra.map_comp _ _ h'.opBdd (opBdd_EB B)).trans (map_congr_ev (h'.opBdd.comp (opBdd_EB B)) h.opBdd ?_)
    filter_upwards [ev_ge hω k₀, ev_ge hω k₁] with k h1 h2
    exact read_agree (hk k h1).1 (hk₁ k h2).1 hB
  exact congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω κ => L f) e

/-- Readings of vectors that live on the smaller region up to `ε`. -/
theorem KRead.agree_tail (hω : (ω : Filter ℕ) ≤ atTop) (h : KRead T ω C β P D B) (h' : KRead T ω C β P' D' B') (hB : B ⊆ B') (f : S.KK ω ι) :
    ‖S.Kread ω β B' f - S.Kread ω β B f‖ ≤ 2 * ‖f - S.KE ω B f‖ := by
  rw [← h.agree hω h' hB f, ← map_sub]
  exact h'.norm _

theorem KRead.norm_sq_le (h : KRead T ω C β P D B) (f : S.KK ω ι) : ‖S.Kread ω β B f‖ ^ 2 ≤ (1 + rd T C P D) * ‖f‖ ^ 2 := by
  have h1 := h.inner f f
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have e : ((RCLike.ofReal ‖S.Kread ω β B f‖ : ℂ) ^ 2 - (RCLike.ofReal ‖S.KE ω B f‖ : ℂ) ^ 2) = ((‖S.Kread ω β B f‖ ^ 2 - ‖S.KE ω B f‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := (abs_le.1 h1).2
  have h3 : ‖S.KE ω B f‖ ^ 2 ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_KE_le B f) 2
  nlinarith

/-- Readings can be composed. -/
theorem KRead.comp {κ' : Type} [Fintype κ'] (hω : (ω : Filter ℕ) ≤ atTop) {β' : κ → κ'} {A : Set (κ × Plane)} {P₁ D₁ : ℝ} (h : KRead T ω C β P D B) (h' : KRead T ω C β' P' D' A)
    (h'' : KRead T ω C (β' ∘ β) P₁ D₁ B) (hB : B ⊆ liftReg β A) (f : S.KK ω ι) : S.Kread ω β' A (S.Kread ω β B f) = S.Kread ω (β' ∘ β) B f := by
  obtain ⟨k₀, hk⟩ := h.read
  obtain ⟨k₁, hk₁⟩ := h'.read
  have e : (S.Kread ω β' A).comp (S.Kread ω β B) = S.Kread ω (β' ∘ β) B := by
    refine (Ultra.map_comp _ _ h'.opBdd h.opBdd).trans (map_congr_ev (h'.opBdd.comp h.opBdd) h''.opBdd ?_)
    filter_upwards [ev_ge hω k₀, ev_ge hω k₁] with k h1 h2
    exact (read_comp S k β β' B A hB (hk k h1).1 (hk₁ k h2).1).2
  exact congrArg (fun L : S.KK ω ι →L[ℂ] S.KK ω κ' => L f) e

end

end

end IsingCompleteness.Mot
