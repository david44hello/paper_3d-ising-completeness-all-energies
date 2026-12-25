-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialName
public import IsingCompleteness.Calculus.SpecialCells
public import IsingCompleteness.Calculus.SpecialMap

/-!
# The pieces of the proof for one cluster in every factor

The cutoffs of the energy commute with translations. The quantized cutoffs are the identity on states in small balls. The block of the symbol is the product of the cutoffs with a Fourier transform. The mean of the translations keeps the state in its cells.
-/

@[expose] public section

namespace IsingCompleteness.Spc
open scoped BigOperators InnerProductSpace SchwartzMap
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω) {P : CalcParam}

/-! ### Commuting operators -/

lemma heat_vac : T.heat 1 T.vac = T.vac := by
  have h := T.heat_locVec 1 0 (fun l => l.elim0) (fun _ => 1) zero_le_one (fun l => l.elim0) (Emb.polyGrowth_of_bdd continuous_const ⟨1, fun _ => by simp⟩)
  rwa [T.locVec_one, T.locVec_one] at h

lemma heat_U (t : Vec3) : (T.heat 1).comp (T.U t) = (T.U t).comp (T.heat 1) := by
  have m1 : Measurable fun k : Vec3 => Complex.exp (Complex.I * (mink k t : ℝ)) := by unfold mink; fun_prop
  have b1 : ∀ k : Vec3, 0 ≤ k.2.2 → ‖Complex.exp (Complex.I * (mink k t : ℝ))‖ ≤ 1 := fun k _ => by rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le
  have b2 : ∀ k : Vec3, 0 ≤ k.2.2 → ‖LimB.eE ((1 : ℝ) : ℂ) k‖ ≤ 1 := fun k hk => LimB.norm_eE_le (by simp) k hk
  have h1 := (LimB.rep_heat T zero_le_one).comp (LimB.rep_U T t) (LimB.measurable_eE _) m1 1 b2 b1
  have h2 := (LimB.rep_U T t).comp (LimB.rep_heat T zero_le_one) m1 (LimB.measurable_eE _) 1 b1 b2
  exact LimB.Rep.ext h1 (h2.congr fun k _ => mul_comm _ _)

lemma heat_pvac (v : T.H) : T.heat 1 (pvac T v) = pvac T (T.heat 1 v) := by
  have h : ⟪T.vac, T.heat 1 v⟫_ℂ = ⟪T.vac, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, LimB.heat_adjoint T zero_le_one, heat_vac]
  rw [pvac_apply, pvac_apply, map_smul, heat_vac, h]

/-- Operators in the factors that commute with `e^{-H}` commute with the cutoff of the energy. -/
lemma ecut_comm (φ : ℝ → ℝ) {ι : Type} [Fintype ι] {X : ι → T.H →L[ℂ] T.H} (hX : ∀ i, (T.heat 1).comp (X i) = (X i).comp (T.heat 1)) (y : T.HH ι) : T.ecut φ ι (HT.map X y) = HT.map X (T.ecut φ ι y) := by
  unfold ScalingLimit.ecut
  split_ifs
  · rfl
  · have h1 : Commute (T.stepH ι) (HT.map X) := by
      change (T.stepH ι).comp (HT.map X) = (HT.map X).comp (T.stepH ι)
      unfold ScalingLimit.stepH
      rw [HT.map_comp, HT.map_comp]
      congr 1; funext i; exact hX i
    exact congrArg (fun A => A y) (h1.cfc_real (ofEnergy φ))

lemma ecut_UN (φ : ℝ → ℝ) {ι : Type} [Fintype ι] (t : ι → Vec3) (y : T.HH ι) : T.ecut φ ι (UN T t y) = UN T t (T.ecut φ ι y) := ecut_comm φ (fun i => heat_U (t i)) y

lemma ecut_occ (φ : ℝ → ℝ) {ι : Type} [Fintype ι] (y : T.HH ι) : T.ecut φ ι (T.occ y) = T.occ (T.ecut φ ι y) := by
  refine ecut_comm φ (fun i => ?_) y
  ext v
  change T.heat 1 (v - pvac T v) = T.heat 1 v - pvac T (T.heat 1 v)
  rw [map_sub, heat_pvac]

lemma occ_UN {ι : Type} [Fintype ι] (t : ι → Vec3) (y : T.HH ι) : T.occ (UN T t y) = UN T t (T.occ y) := by
  have h : UN T t = T.expoN (fun _ => 0) 1 fun i => (t i, 0) := by
    unfold UN ScalingLimit.expoN; congr 1; funext i; rw [T.expo_trans]
  rw [h, occ_expoN]

/-! ### The cutoffs are the identity -/

lemma cutB_one (𝒟 : OpData P) {n : ℕ} {l : Fin n → Pt} (h : Room P.m P.Y (1 / 8) l) (hk : ∀ i, ‖(l i).2.2‖ ≤ 𝒟.κ / 2) : cutB 𝒟 n l = 1 := by
  have hm := P.m_pos
  have hY := hm.trans_le P.Y_large
  have hpos : ∀ i, 7 / 8 * P.m < (l i).1 := fun i => by have := (h.1 i).1; linarith
  have hE : ∀ i, (l i).1 ≤ 9 / 8 * P.Y := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => (l i).1) (fun j _ => by have := hpos j; linarith) (Finset.mem_univ i)
    have h2 := h.2
    linarith
  unfold cutB
  rw [𝒟.χ_one n l h, one_mul, Finset.prod_eq_one, Complex.ofReal_one]
  intro i _
  refine 𝒟.ρ_one (l i) ?_ ?_ ?_ (hk i)
  · have := hpos i; linarith
  · have := hE i; linarith
  · have := (h.1 i).2; have := hE i; linarith

/-- One vector as a state. -/
lemma single_state {n : ℕ} {c L Y q : ℝ} {B : Set (Fin n × Plane)} {x : T.HH (Fin n)} (hq : 0 ≤ q) (h1 : T.Occupied x) (h2 : EnergiesIn (T.stepH (Fin n)) (Set.Iic Y) x) (h3 : ‖x‖ ≤ q)
    (h4 : ‖Em.emb (Fin n) x - S.KE ω B (Em.emb (Fin n) x)‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) : IsState Em c L Y q (I := Idx.pts Unit n) (fun _ => B) (T.famSingle (Idx.pts Unit n) () x) := by
  set v := T.famSingle (Idx.pts Unit n) () x with hv
  have hvv : ∀ w : Unit, v w = x := fun w => famSingle_self (I := Idx.pts Unit n) () x
  let f : Unit → ℝ := fun w => ‖Em.emb (Fin n) (v w) - S.KE ω B (Em.emb (Fin n) (v w))‖ ^ 2
  have hf : ∀ w, f w = ‖Em.emb (Fin n) x - S.KE ω B (Em.emb (Fin n) x)‖ ^ 2 := fun w => congrArg (fun y : T.HH (Fin n) => ‖Em.emb (Fin n) y - S.KE ω B (Em.emb (Fin n) y)‖ ^ 2) (hvv w)
  have hsum : Summable f := (hasSum_fintype f).summable
  refine ⟨fun w => ?_, ⟨v, fun w => ?_, ?_⟩, ?_, hsum, ?_⟩
  · have := hvv w; exact this ▸ h1
  · have := hvv w; exact this ▸ h2
  · rw [sub_self, norm_zero]; positivity
  · rw [hv, (T.famSingle (Idx.pts Unit n) ()).norm_map x]; exact h3
  · have h5 : tailSq Em (I := Idx.pts Unit n) (fun _ => B) v = f () := (fun g : Unit → ℝ => (tsum_eq_single () fun b hb => absurd rfl hb : ∑' w, g w = g ())) f
    rw [h5, hf]
    exact pow_le_pow_left₀ (norm_nonneg _) h4 2

/-- **The quantized cutoffs are the identity** on states in balls of radius `s L`. -/
lemma cut_one (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : P.m = T.m) (𝒟 : OpData P) : ∃ s > 0, ∀ c > 0, ∃ C L₀ : ℝ, 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (n : ℕ) (ι : Type) [Fintype ι] (e : Fin n ≃ ι) (z : ι → Plane) (q : ℝ) (y : T.HH ι),
    n ≤ P.n₀ → 0 ≤ q → ‖y‖ ≤ q → T.Occupied y → EnergiesIn (T.stepH ι) (Set.Iic (21 / 20 * P.Y)) y → ‖Em.emb ι y - S.KE ω (balls z fun _ => s * L) (Em.emb ι y)‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) →
      ‖T.quant (fun j => z (e j)) L (cutB 𝒟 n) (rix T e y) - rix T e y‖ ≤ C * (q * L ^ (-(1 : ℝ))) := by
  obtain ⟨C₁, hC₁, h1⟩ := blk_one Em hIn hω hm
  obtain ⟨Kc, hKc0, hKc⟩ := cutB_bounds 𝒟 P.n₀
  obtain ⟨C₃, h3⟩ := blk_apply (T := T) (P := P) Kc P.n₀
  have hκ := 𝒟.κ_pos
  set s := min P.ε₀ (𝒟.κ / (2 * C₁)) with hs
  have hs0 : 0 < s := lt_min P.ε₀_pos (by positivity)
  refine ⟨s, hs0, fun c hc => ?_⟩
  obtain ⟨C₂, L₂, h2⟩ := h1 Kc P.n₀ s 1 hs0 (min_le_left _ _) c hc 1
  refine ⟨|C₂|, max 1 L₂, abs_nonneg _, fun L hL n ι _ e z q y hn hq hy hocc hen hloc => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  set zz : Unit → Fin n → Plane := fun _ j => z (e j) with hzz
  set F : Unit → Unit → (Fin n → Pt) → ℂ := fun _ _ => cutB 𝒟 n with hF
  have hblk : IsBlk P Kc L 1 zz zz F := cutB_isBlk 𝒟 hKc0 hKc hL1 hn _
  let v := T.famSingle (Idx.pts Unit n) () (rix T e y)
  let B₀ : Set (Fin n × Plane) := {x | dist x.2 (z (e x.1)) ≤ s * L}
  have himg : Clus.imgReg e B₀ = balls z fun _ => s * L := by
    ext x
    constructor
    · rintro ⟨j, hj, hx⟩
      have hj : e j = x.1 := hj
      have hx : dist x.2 (z (e j)) ≤ s * L := hx
      change dist x.2 (z x.1) ≤ s * L
      rwa [← hj]
    · intro hx
      have hx : dist x.2 (z x.1) ≤ s * L := hx
      refine ⟨e.symm x.1, e.apply_symm_apply _, ?_⟩
      change dist x.2 (z (e (e.symm x.1))) ≤ s * L
      rwa [e.apply_symm_apply]
  have hloc' : ‖Em.emb (Fin n) (rix T e y) - S.KE ω B₀ (Em.emb (Fin n) (rix T e y))‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) := by
    rw [rix_loc Em hω e, himg]; exact hloc
  have hst : IsState Em c L (21 / 20 * P.Y) q (ptReg zz (s * L)) v :=
    single_state Em hq (by change T.occ _ = _; rw [← rix_occ, hocc]) (rix_energies e hen) (by rw [LinearIsometryEquiv.norm_map]; exact hy) hloc'
  have hcond : ∀ (w : Unit) l, Room P.m P.Y (1 / 8) l → (∀ i, ‖(l i).2.2‖ ≤ C₁ * s) → cutB 𝒟 n l = 1 := fun _ l h h' => cutB_one 𝒟 h fun i => (h' i).trans (by
    calc C₁ * s ≤ C₁ * (𝒟.κ / (2 * C₁)) := by gcongr; exact min_le_right _ _
      _ = 𝒟.κ / 2 := by field_simp)
  have main := h2 L ((le_max_right _ _).trans hL) Unit n zz (fun _ => cutB 𝒟 n) q v F hn hblk (fun w w' h => absurd rfl h) (fun _ => rfl) hst hcond
  -- the only component
  have k1 := ((h3 L hL1 Unit Unit n zz zz F 1 hn hblk).2 v ()).2.1
  have k2 : (∑' w : Unit, T.quant (zz w) L (F w ()) (v w)) = T.quant (fun j => z (e j)) L (cutB 𝒟 n) (rix T e y) := by
    rw [tsum_eq_single () (fun b hb => absurd rfl hb)]
    exact congrArg _ (famSingle_self (I := Idx.pts Unit n) () _)
  have k3 : ((blkOp T zz L F v - v) () : T.HH (Fin n)) = T.quant (fun j => z (e j)) L (cutB 𝒟 n) (rix T e y) - rix T e y := by
    have a1 : ((blkOp T zz L F v) () : T.HH (Fin n)) = T.quant (fun j => z (e j)) L (cutB 𝒟 n) (rix T e y) := k1.trans k2
    have a2 : (v () : T.HH (Fin n)) = rix T e y := famSingle_self (I := Idx.pts Unit n) () _
    exact congrArg₂ (fun a b : T.HH (Fin n) => a - b) a1 a2
  have k4 := (lp.norm_apply_le_norm (p := 2) (by norm_num) (blkOp T zz L F v - v) ()).trans main
  have k5 : ‖((blkOp T zz L F v - v) () : T.HH (Fin n))‖ ≤ C₂ * q * L ^ (-((1 : ℕ) : ℝ)) := k4
  rw [k3, Nat.cast_one] at k5
  refine k5.trans ?_
  have hp : 0 ≤ q * L ^ (-(1 : ℝ)) := mul_nonneg hq (Real.rpow_nonneg hL0.le _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) hp

/-! ### The block of the symbol -/

/-- **The block of the symbol** is the product of the cutoffs with a Fourier transform. -/
lemma blk_point (𝒟 : OpData P) {L : ℝ} (hL : 0 < L) {n : ℕ} {ι : Type} [Fintype ι] (e : Fin n ≃ ι) (z : ι → Plane) {h : (ι → Mv) → ℂ} {f : (Fin n → Pt) → ℂ}
    (hf : ∀ l, Room P.m P.Y (1 / 6) l → f l = ∫ a, h a * Complex.exp (Complex.I * ((∑ i, ((l (e.symm i)).1 * (a i).1.2.2 - (l (e.symm i)).2.1 0 * (a i).1.1 - (l (e.symm i)).2.1 1 * (a i).1.2.1 +
      (l (e.symm i)).1 * ((l (e.symm i)).2.2 0 * (a i).2.1 + (l (e.symm i)).2.2 1 * (a i).2.2) / L) : ℝ) : ℂ))) :
    𝒟.blk L (fun j => z (e j)) f = symG (cutB 𝒟 n) h (sig e z L) := by
  funext l
  rw [blk_eq]
  unfold symG
  by_cases h0 : cutB 𝒟 n l = 0
  · rw [h0, zero_mul, zero_mul]
  have hm := P.m_pos
  have hY := hm.trans_le P.Y_large
  have h1 := (cutB_supp 𝒟 h0).1
  congr 1
  refine (hf (fun i => ptAt (z (e i)) L (l i)) (room_mono hm hY (by norm_num) (by norm_num) (r := 1 / 7) ⟨fun c => h1.1 c, h1.2⟩)).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  beta_reduce
  congr 3
  unfold phase
  norm_cast
  refine (Fintype.sum_equiv e _ _ fun j => ?_).symm
  rw [e.symm_apply_apply]
  have hE : (l j).1 ≠ 0 := by have := (h1.1 j).1; exact ne_of_gt (by linarith)
  simp only [ptAt, sig, shp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply]
  field_simp
  ring

/-! ### The mean of the translations -/

/-- **The mean of the translations keeps the state in its cells**, up to `L^{-1/2}`. -/
lemma mean_loc (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) : ∀ c > 0, ∃ (M : ℕ) (C L₀ : ℝ), 0 ≤ C ∧ ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] (z z' : ι → Plane) (h : (ι → Mv) → ℂ) (q : ℝ) (y : T.HH ι),
    Fintype.card ι ≤ n₀ → Integrable h → Continuous h → Integrable (fun a => (1 + ‖a‖) ^ M * ‖h a‖) → (∀ i, ‖z' i‖ ≤ 2 * L ^ δ * L) → 0 ≤ q → ‖y‖ ≤ q → T.Occupied y → EnergiesIn (T.stepH ι) (Set.Iic Y) y →
      ‖Em.emb ι y - S.KE ω (balls z fun _ => 3 * L ^ (1 / 2 : ℝ)) (Em.emb ι y)‖ ≤ q * Real.exp (-(c * L ^ (1 / 20 : ℝ))) →
        ‖Em.emb ι (∫ a, h a • UN T (fun i => shp (z' i) L (a i)) y) - S.KE ω (balls z fun _ => 5 * L ^ (1 / 2 : ℝ)) (Em.emb ι (∫ a, h a • UN T (fun i => shp (z' i) L (a i)) y))‖ ≤
          C * ((∫ a, ‖h a‖) + ∫ a, (1 + ‖a‖) ^ M * ‖h a‖) * (q * L ^ (-(1 / 2) : ℝ)) := by
  classical
  intro c hc
  obtain ⟨c₁, L₁, hc₁, h1⟩ := expo_state Em hIn hω Y n₀ δ hδ hδ1
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / (2 * δ))
  have hMδ : 1 / 2 ≤ δ * M := by
    rw [div_le_iff₀ (by positivity)] at hM; linarith
  have ev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ L ^ (1 / 4 : ℝ) ≤ L ^ (1 / 2 : ℝ) ∧ 3 * L ^ (1 / 2 : ℝ) ≤ 1 * L ^ (1 + 2 * δ) ∧ 1 * L ^ (1 / 25 : ℝ) ≤ c / 2 * L ^ (1 / 20 : ℝ) ∧ L ^ (0 : ℝ) * Real.exp (-(c / 2 * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(1 / 2) : ℝ) ∧
      L ^ (0 : ℝ) * Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) ≤ L ^ (-(1 / 2) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1, rpow_small 3 one_pos (by linarith : (1 / 2 : ℝ) < 1 + 2 * δ), rpow_small 1 (half_pos hc) (by norm_num : (1 / 25 : ℝ) < 1 / 20), asy_neg 0 (1 / 2) (half_pos hc) (by norm_num : (0 : ℝ) < 1 / 20),
      asy_neg 0 (1 / 2) hc₁ (by norm_num : (0 : ℝ) < 1 / 20)] with L a1 a2 a3 a4 a5
    exact ⟨a1, Real.rpow_le_rpow_of_exponent_le a1 (by norm_num), a2, a3, a4, a5⟩
  obtain ⟨L₂, h2⟩ := eventually_atTop.1 ev
  refine ⟨M, 2 + 6 ^ M, max L₁ L₂, by positivity, fun L hL ι _ z z' h q y hι hh hhc hhM hz hq hy hocc hen hloc => ?_⟩
  obtain ⟨hL1, b1, b2, b3, b4, b5⟩ := h2 L ((le_max_right _ _).trans hL)
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_zero, one_mul] at b4 b5
  rw [one_mul] at b2 b3
  set w := L ^ (-(1 / 2) : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hL0 _
  set B := balls z fun _ => 5 * L ^ (1 / 2 : ℝ) with hB
  -- one translation
  have key : ∀ t : ι → Vec3, (∀ i, ‖t i‖ ≤ L ^ (2 * δ)) → ‖Em.emb ι (UN T t y) - S.KE ω B (Em.emb ι (UN T t y))‖ ≤ 2 * (q * w) := by
    intro t ht
    have e1 : (HT.map fun i => T.expo (z i) L (t i, 0)) = UN T t := by unfold UN; congr 1; funext i; rw [T.expo_trans]
    have h3 := (h1 L ((le_max_left _ _).trans hL) ι (balls z fun _ => 3 * L ^ (1 / 2 : ℝ)) z (fun i => (t i, 0)) y (q * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) Y hι
      (fun i => by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact ht i) (fun x hx => le_trans hx b2) hocc le_rfl hen hloc).2.2
    rw [e1] at h3
    have hsub : nbhd (L ^ (1 / 4 : ℝ)) (balls z fun _ => 3 * L ^ (1 / 2 : ℝ)) ⊆ B := fun x hx =>
      le_trans (show dist x.2 (z x.1) ≤ 3 * L ^ (1 / 2 : ℝ) + L ^ (1 / 4 : ℝ) from LimB.nbhd_balls z _ _ hx) (show 3 * L ^ (1 / 2 : ℝ) + L ^ (1 / 4 : ℝ) ≤ 5 * L ^ (1 / 2 : ℝ) by
        have := Real.rpow_nonneg hL0.le (1 / 2 : ℝ); linarith)
    refine ((LimB.norm_sub_KE_mono S hsub _).trans h3).trans ?_
    have e2 : Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ))) ≤ w := by
      rw [← Real.exp_add]
      exact le_trans (Real.exp_le_exp.2 (by linarith)) b4
    calc _ = q * (Real.exp (L ^ (1 / 25 : ℝ)) * Real.exp (-(c * L ^ (1 / 20 : ℝ)))) + Real.exp (-(c₁ * L ^ (1 / 20 : ℝ))) * ‖y‖ := by ring
      _ ≤ q * w + w * q := by gcongr
      _ = _ := by ring
  -- all parameters
  have hδ0 : 0 ≤ L ^ δ := Real.rpow_nonneg hL0.le _
  have hδL : 1 ≤ L ^ δ := Real.one_le_rpow hL1 hδ.le
  have key' : ∀ a : ι → Mv, ‖Em.emb ι (UN T (fun i => shp (z' i) L (a i)) y) - S.KE ω B (Em.emb ι (UN T (fun i => shp (z' i) L (a i)) y))‖ ≤ 2 * (q * w) + 6 ^ M * (1 + ‖a‖) ^ M * (q * w) := by
    intro a
    have ha := norm_nonneg a
    by_cases hsm : 6 * ‖a‖ ≤ L ^ δ
    · refine (key _ fun i => ?_).trans (le_add_of_nonneg_right (by positivity))
      refine (shp_norm hL0 (hz i) (by linarith) (a i)).trans ?_
      have h4 := norm_le_pi_norm a i
      calc 3 * (2 * L ^ δ) * ‖a i‖ ≤ 3 * (2 * L ^ δ) * ‖a‖ := by gcongr
        _ = L ^ δ * (6 * ‖a‖) := by ring
        _ ≤ L ^ δ * L ^ δ := by gcongr
        _ = L ^ (2 * δ) := by rw [← Real.rpow_add hL0]; congr 1; ring
    · have h5 := (not_le.1 hsm).le
      refine (LimB.norm_sub_KE_le S _ _).trans ?_
      rw [LinearIsometry.norm_map, UN_norm]
      have h6 : 1 ≤ 6 ^ M * (1 + ‖a‖) ^ M * w := by
        have h7 : L ^ (1 / 2 : ℝ) ≤ (6 * (1 + ‖a‖)) ^ M := by
          calc L ^ (1 / 2 : ℝ) ≤ L ^ (δ * M) := Real.rpow_le_rpow_of_exponent_le hL1 hMδ
            _ = (L ^ δ) ^ M := by rw [Real.rpow_mul hL0.le, Real.rpow_natCast]
            _ ≤ (6 * (1 + ‖a‖)) ^ M := pow_le_pow_left₀ hδ0 (by linarith) M
        have h8 : w = (L ^ (1 / 2 : ℝ))⁻¹ := by rw [hw, Real.rpow_neg hL0.le]
        rw [← mul_pow, h8, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL0 _), one_mul]
        exact h7
      calc ‖y‖ ≤ q * 1 := by rw [mul_one]; exact hy
        _ ≤ q * (6 ^ M * (1 + ‖a‖) ^ M * w) := by gcongr
        _ ≤ _ := by have : 0 ≤ 2 * (q * w) := by positivity
                    linarith
  -- the mean
  have hBc : Continuous fun a : ι → Mv => UN T (fun i => shp (z' i) L (a i)) y := UN_continuous (continuous_pi fun i => (shp_continuous _ L).comp (continuous_apply i)) y
  have j3 : Integrable fun a : ι → Mv => h a • UN T (fun i => shp (z' i) L (a i)) y := hh.smul_bdd ‖y‖ hBc.aestronglyMeasurable (Eventually.of_forall fun a => (UN_norm _ y).le)
  let Λ : T.HH ι →L[ℂ] S.KK ω ι := (ContinuousLinearMap.id ℂ _ - S.KE ω B).comp (Em.emb ι).toContinuousLinearMap
  have hΛ : ∀ x, Λ x = Em.emb ι x - S.KE ω B (Em.emb ι x) := fun x => rfl
  rw [← hΛ, ← ContinuousLinearMap.integral_comp_comm Λ j3]
  have j4 : Integrable fun a : ι → Mv => 2 * (q * w) * ‖h a‖ + 6 ^ M * (q * w) * ((1 + ‖a‖) ^ M * ‖h a‖) := (hh.norm.const_mul _).add (hhM.const_mul _)
  refine (norm_integral_le_of_norm_le j4 (Eventually.of_forall fun a => ?_)).trans ?_
  · rw [map_smul, norm_smul, hΛ]
    calc ‖h a‖ * _ ≤ ‖h a‖ * (2 * (q * w) + 6 ^ M * (1 + ‖a‖) ^ M * (q * w)) := mul_le_mul_of_nonneg_left (key' a) (norm_nonneg _)
      _ = _ := by ring
  · rw [integral_add (hh.norm.const_mul _) (hhM.const_mul _), integral_const_mul, integral_const_mul]
    have i1 : 0 ≤ ∫ a, ‖h a‖ := integral_nonneg fun _ => norm_nonneg _
    have i2 : 0 ≤ ∫ a, (1 + ‖a‖) ^ M * ‖h a‖ := integral_nonneg fun a => by positivity
    have i3 : 0 ≤ q * w := by positivity
    have i4 : (0 : ℝ) ≤ 6 ^ M := by positivity
    nlinarith [mul_nonneg i3 i1, mul_nonneg i3 i2, mul_nonneg i4 (mul_nonneg i3 i1)]

end

end IsingCompleteness.Spc
