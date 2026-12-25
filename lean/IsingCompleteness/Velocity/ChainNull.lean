-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.ChainShell
public import IsingCompleteness.Velocity.ChainRelabel
public import IsingCompleteness.Velocity.ChainGraph

/-!
# A vector orthogonal to the outgoing states has no part with several velocities

`chain_null` is the chain rule for discs whose boundaries avoid the velocities of the particles: there the composed symbol only renames the factors, or it is zero. For `disc_null` the limit of the glued symbol is approximated by products of outgoing states (`nice_dense`), and the discs of
the second symbol are chosen after the approximation.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

variable (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

lemma tendsto_inner_zero_of_close {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {a z v : ℝ → X} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ t, ‖v t‖ ≤ M) (h : Tendsto (fun t => ‖a t - z t‖) atTop (nhds 0)) (hz : ∀ t, ⟪z t, v t⟫_ℂ = 0) :
    Tendsto (fun t => ⟪a t, v t⟫_ℂ) atTop (nhds 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (by simpa using h.mul_const M))
  have h1 : ⟪a t, v t⟫_ℂ = ⟪a t - z t, v t⟫_ℂ := by rw [inner_sub_left, hz, sub_zero]
  rw [h1]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv t) (norm_nonneg _))

/-- (c) **The chain rule.** The glued symbol of the discs maps the product of outgoing states to outgoing states or to zero, so its values are asymptotically orthogonal to `u`. -/
theorem chain_null (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : BosonFock T.particles} {W : F.space →ₗᵢ[ℂ] T.H} (hW : ScalingLimit.IsScattering F atTop W) {u : T.H} (hu : ∀ f, ⟪W f, u⟫_ℂ = 0)
    {Z : Cut} {P : CalcParam} {c C : ℝ} (hm : P.m = T.m) (hZ : CutFits Z P c C) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : 8 * P.ε₂ ≤ c * ε) {k : ℕ} (hk : 0 < k) {d : Fin k → ℝ × ℝ} {r r' : ℝ} {G : Fin k → Graf.V2 → ℝ}
    (hG1 : ∀ i x, dist (toPlane x) (d i) < r' → G i x = 1) (hG0 : ∀ i x, G i x ≠ 0 → dist (toPlane x) (d i) < r) {KΦ : ℕ → ℝ} (hΦ : IsSym P KΦ 1 1 (Z.glue P.m P.Y ε fun i (_ : Unit) => G i)) {y : ℝ} {N₀ : ℕ} (X : Nice T (fun i => Metric.ball (d i) r) y N₀)
    (hy : 0 ≤ y) (hE : X.N * y ≤ P.Y / 8) {D : Fin X.N → Set (ℝ × ℝ)} {μ R : ℝ} {g g' : Fin X.N → Graf.V2 → ℝ} (hS : Shell X.K D μ R g g') (hμ : 32 * (C * ε) ≤ μ)
    (hside : ∀ p : Σ i, Fin (X.n i), D (X.e p) ⊆ Metric.ball (d p.1) r' ∨ D (X.e p) ⊆ (closure (Metric.ball (d p.1) r))ᶜ) :
    Tendsto (fun t => ⟪opV (𝒦 P hm) (Z.glue P.m P.Y ε fun i (_ : Unit) => G i) t (ev T (X.vec F W) t), ev T (up T u) t⟫_ℂ) atTop (nhds 0) := by
  classical
  have hC1 := hZ.C_ge
  have hCε : ε ≤ C * ε := le_mul_of_one_le_left hε.le hC1
  have hcε : c * ε ≤ ε := mul_le_of_le_one_left hε.le hZ.c_le
  have hp0 := P.ε₀_pos
  have hp2 := P.ε₀_small
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hμ0 := hS.μ_pos
  let β : Fin X.N → Fin k := fun j => (X.e.symm j).1
  have hβe : ∀ p, β (X.e p) = p.1 := fun p => by simp only [β, Equiv.symm_apply_apply]
  have hβ : Function.Surjective β := fun i => ⟨X.e ⟨i, ⟨0, X.n_pos i⟩⟩, hβe _⟩
  have hN : 0 < X.N := (Nat.zero_le _).trans_lt (X.e ⟨⟨0, hk⟩, ⟨0, X.n_pos _⟩⟩).2
  have : Nonempty (Fin X.N) := ⟨⟨0, hN⟩⟩
  -- the vector of the particles
  set v : T.HH (Fin X.N) := HT.tp fun j => (X.x j : T.H) with hv
  have hvocc : T.Occupied v := occupied_tp fun j => (particle_isSlow_aux 𝒦 hIn hω (X.x j).2 ⟨y, X.energy j⟩).1
  have hvE : EnergiesIn (T.stepH (Fin X.N)) (Set.Iic (X.N * y)) v := by
    have h := energies_tp (T := T) (y := fun _ : Fin X.N => y) (x := fun j => (X.x j : T.H)) X.energy
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hvE' := energies_mono hvE (Set.Iic_subset_Iic.2 hE)
  have hvA : AS Em P.δ P.Y (ev T v) := as_evol Em hIn hω hm hvocc (by linarith) hE hvE
  obtain ⟨M, hM, hvb⟩ := hvA.bdd
  -- the relabelling symbol
  have hb := hS.bumps
  obtain ⟨KR, hKR⟩ := glue_isSym hZ hε hε1 (gr_bumps β hb) (by linarith) (by linarith)
  have hrel : Tendsto (fun t => ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε (gr β g')) t (ev T v t) - ev T (X.vec F W) t‖) atTop (nhds 0) :=
    relabel_out 𝒦 h𝒦 hIn hω hW X.n_pos X.e X.x X.vel hS hm hZ hε hε1 hε₂ hμ hvE'
  have hH := isSym_comp hKR hΦ
  have hcomp := as_comp (𝒦 P hm) hKR hΦ hH rfl (fun _ _ _ _ _ _ _ h0 i => glue_bdd hZ hε (gr_bumps β hb) h0 i) (y := P.Y) le_rfl hvA
  -- the product symbol
  obtain ⟨z, hz, hzu⟩ : ∃ z : ℝ → T.Fam (Idx.single Unit), Tendsto (fun t => ‖opV (𝒦 P hm) ((Z.glue P.m P.Y ε fun i (_ : Unit) => G i).comp (Z.glue P.m P.Y ε (gr β g'))) t (ev T v t) - z t‖) atTop (nhds 0) ∧ ∀ t, ⟪z t, ev T (up T u) t⟫_ℂ = 0 := by
    by_cases hall : ∀ p : Σ i, Fin (X.n i), D (X.e p) ⊆ Metric.ball (d p.1) r'
    · -- all particles are inside of their discs
      have h1 := out_glue 𝒦 h𝒦 hIn hω hW hN X.x X.vel hS hm hZ hε hε1 hε₂ hμ hvE'
      have h2 : (Z.glue P.m P.Y ε fun i (_ : Unit) => G i).comp (Z.glue P.m P.Y ε (gr β g')) = Z.glue P.m P.Y ε fun j (_ : Unit) => g' j := by
        refine graph_comp_one hZ hε hβ g' _ (fun z n o t l hl ho h0 ht => ?_) fun z n a t l h0 => (glue_ne hZ hε h0).2.2.1
        obtain ⟨x, hx⟩ := glueR_ne hZ hε hl h0
        have h3 : glueR Z ε (fun i (_ : Unit) => G i) (β ∘ o) t l = 1 := by
          refine glueR_eq_one hZ hε hl (fun i j hij => ⟨?_, rfl⟩) fun i x' hx' => ?_
          · by_contra hne
            have h4 := hS.sep (o i) (o j) (x i) (x j) (fun e => hne (congrArg β e)) (hx i).2 (hx j).2
            have h5 : x i - x j = ((l i).2.2 - (l j).2.2) - ((l i).2.2 - x i) + ((l j).2.2 - x j) := by abel
            have h6 : ‖x i - x j‖ ≤ ‖(l i).2.2 - (l j).2.2‖ + ‖(l i).2.2 - x i‖ + ‖(l j).2.2 - x j‖ := by rw [h5]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
            linarith [(hx i).1, (hx j).1]
          · have h4 : ‖x' - x i‖ ≤ μ := by
              have h5 : x' - x i = ((l i).2.2 - x i) - ((l i).2.2 - x') := by abel
              rw [h5]; exact (norm_sub_le _ _).trans (by linarith [(hx i).1])
            have h5 := hS.inside (o i) x' (x i) (hx i).2 h4
            refine hG1 _ _ ?_
            obtain ⟨p, hp⟩ := X.e.surjective (o i)
            have h6 := hall p (by rw [hp]; exact h5)
            have h7 : (β ∘ o) i = p.1 := by simp only [Function.comp, ← hp, hβe]
            rw [h7]; exact h6
        refine (glue_apply P.m P.Y ε (fun i (_ : Unit) => G i) () z (β ∘ o) t l).trans ((ite_eq_left ⟨hl, hβ.comp ho, ht⟩).trans ?_)
        rw [h3, Complex.ofReal_one]
      refine ⟨ev T (up T (W (F.prod X.N X.x))), ?_, fun t => ?_⟩
      · rw [h2]; exact h1
      · rw [inner_ev, LinearIsometryEquiv.inner_map_map, hu]
    · -- one particle is outside
      push Not at hall
      obtain ⟨p, hp⟩ := hall
      have hp' := (hside p).resolve_left hp
      have h2 := graph_comp_zero hZ hε β g' (Z.glue P.m P.Y ε fun i (_ : Unit) => G i) fun z n o t l x hl ho hx => by
        by_contra h0
        obtain ⟨-, -, -, x', hx'⟩ := glue_ne hZ hε h0
        obtain ⟨i, hi⟩ := ho (X.e p)
        have h4 : ‖x' i - x i‖ ≤ μ := by
          have h5 : x' i - x i = ((l i).2.2 - x i) - ((l i).2.2 - x' i) := by abel
          rw [h5]; exact (norm_sub_le _ _).trans (by linarith [(hx i).1, (hx' i).1])
        have h5 := hS.inside (o i) (x' i) (x i) (hx i).2 h4
        have h6 : dist (toPlane (x' i)) (d (β (o i))) < r := hG0 _ _ (hx' i).2
        have h7 : β (o i) = p.1 := by rw [hi, hβe]
        rw [h7] at h6
        rw [hi] at h5
        exact hp' h5 (subset_closure h6)
      refine ⟨fun _ => 0, ?_, fun t => inner_zero_left _⟩
      have h3 : Null (𝒦 P hm) _ (ev T v) := null_zero_room hH (fun w z n o t l _ => h2 w z n o t l) hM hvb
      exact (show Tendsto _ _ _ from h3).congr fun t => by simp only [sub_zero]
  -- the values on the product of the outgoing states
  obtain ⟨M₁, hM₁, hΦb⟩ := opV_bdd (𝒦 P hm) hΦ
  refine tendsto_inner_zero_of_close (norm_nonneg (up T u)) (fun t => (norm_ev _ t).le) (z := z) ?_ hzu
  have h1 : Tendsto (fun t => M₁ * ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε (gr β g')) t (ev T v t) - ev T (X.vec F W) t‖ + ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε fun i (_ : Unit) => G i) t (opV (𝒦 P hm) (Z.glue P.m P.Y ε (gr β g')) t (ev T v t)) - opV (𝒦 P hm) ((Z.glue P.m P.Y ε fun i (_ : Unit) => G i).comp (Z.glue P.m P.Y ε (gr β g'))) t (ev T v t)‖ +
      ‖opV (𝒦 P hm) ((Z.glue P.m P.Y ε fun i (_ : Unit) => G i).comp (Z.glue P.m P.Y ε (gr β g'))) t (ev T v t) - z t‖) atTop (nhds (M₁ * 0 + 0 + 0)) := ((hrel.const_mul M₁).add hcomp).add hz
  rw [mul_zero, add_zero, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h1
  filter_upwards [hΦb] with t a1
  set Φt := opV (𝒦 P hm) (Z.glue P.m P.Y ε fun i (_ : Unit) => G i) t
  set b := opV (𝒦 P hm) (Z.glue P.m P.Y ε (gr β g')) t (ev T v t)
  set q := opV (𝒦 P hm) ((Z.glue P.m P.Y ε fun i (_ : Unit) => G i).comp (Z.glue P.m P.Y ε (gr β g'))) t (ev T v t)
  have h2 : Φt (ev T (X.vec F W) t) - z t = (Φt b - q) + (q - z t) - Φt (b - ev T (X.vec F W) t) := by rw [map_sub]; abel
  have h3 := (Φt.le_opNorm (b - ev T (X.vec F W) t)).trans (mul_le_mul_of_nonneg_right a1 (norm_nonneg _))
  rw [h2]
  linarith [norm_sub_le ((Φt b - q) + (q - z t)) (Φt (b - ev T (X.vec F W) t)), norm_add_le (Φt b - q) (q - z t)]

/-- The estimate at the end of the proof of `disc_null`. -/
lemma final_estimate {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {un E₁ E₂ : X} {wn F₀ D₁ D₂ vn ρt : Y} {Φt : Y →L[ℂ] X} {U w₀ e : ℝ} (hun : ‖un‖ = U) (hwn : ‖wn‖ = w₀) (hΦ : ‖Φt‖ ≤ 2)
    {ι : Type} [Fintype ι] (a : ι → ℂ) (Xs : ι → Y) (hv : vn = ∑ σ, a σ • Xs σ + ρt) (hρ : ‖ρt‖ ≤ e) :
    w₀ ^ 2 ≤ ‖F₀ - wn‖ * w₀ + ‖⟪wn, F₀⟫_ℂ - ⟪E₁, un⟫_ℂ‖ + (‖E₁ - E₂‖ + ‖Φt D₂ - E₂‖ + 2 * (‖D₁ - D₂‖ + ‖D₁ - vn‖)) * U + ‖∑ σ, (starRingEnd ℂ) (a σ) * ⟪Φt (Xs σ), un⟫_ℂ‖ + 2 * e * U := by
  have hU0 : 0 ≤ U := by rw [← hun]; exact norm_nonneg _
  have b1 : ((w₀ ^ 2 : ℝ) : ℂ) = ⟪wn, wn⟫_ℂ := by rw [← hwn, inner_self_eq_norm_sq_to_K]; norm_cast
  have b3 : ⟪Φt vn, un⟫_ℂ = ∑ σ, (starRingEnd ℂ) (a σ) * ⟪Φt (Xs σ), un⟫_ℂ + ⟪Φt ρt, un⟫_ℂ := by
    rw [hv, map_add, inner_add_left, map_sum, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by rw [map_smul, inner_smul_left]
  have b4 : ‖⟪Φt ρt, un⟫_ℂ‖ ≤ 2 * e * U := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hun]
    exact mul_le_mul_of_nonneg_right ((Φt.le_opNorm _).trans (mul_le_mul hΦ hρ (norm_nonneg _) (by norm_num))) hU0
  have b5 : ‖⟪E₁ - Φt vn, un⟫_ℂ‖ ≤ (‖E₁ - E₂‖ + ‖Φt D₂ - E₂‖ + 2 * (‖D₁ - D₂‖ + ‖D₁ - vn‖)) * U := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hun]
    refine mul_le_mul_of_nonneg_right ?_ hU0
    have h1 : E₁ - Φt vn = (E₁ - E₂) - (Φt D₂ - E₂) + Φt (D₂ - vn) := by rw [map_sub]; abel
    have h2 : ‖Φt (D₂ - vn)‖ ≤ 2 * (‖D₁ - D₂‖ + ‖D₁ - vn‖) := by
      refine (Φt.le_opNorm _).trans (mul_le_mul hΦ ?_ (norm_nonneg _) (by norm_num))
      have h3 : D₂ - vn = (D₁ - vn) - (D₁ - D₂) := by abel
      rw [h3]
      exact (norm_sub_le _ _).trans (by linarith)
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) h2)
  have b6 : ‖⟪wn, F₀ - wn⟫_ℂ‖ ≤ ‖F₀ - wn‖ * w₀ := by
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    rw [hwn, mul_comm]
  have b7 : ((w₀ ^ 2 : ℝ) : ℂ) = -⟪wn, F₀ - wn⟫_ℂ + (⟪wn, F₀⟫_ℂ - ⟪E₁, un⟫_ℂ) + ⟪E₁ - Φt vn, un⟫_ℂ + ∑ σ, (starRingEnd ℂ) (a σ) * ⟪Φt (Xs σ), un⟫_ℂ + ⟪Φt ρt, un⟫_ℂ := by
    rw [b1, inner_sub_right, inner_sub_left, b3]; ring
  have b8 : w₀ ^ 2 = ‖((w₀ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [b8, b7]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) b5)) le_rfl)) b4)
  rw [norm_neg]; exact b6

set_option maxHeartbeats 1600000 in
/-- (e) **No part of `u` has several velocities.** -/
theorem disc_null (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {F : BosonFock T.particles} {W : F.space →ₗᵢ[ℂ] T.H} (hW : ScalingLimit.IsScattering F atTop W)
    {u : T.H} {y y₂ : ℝ} (hu0 : ⟪T.vac, u⟫_ℂ = 0) (hu : ∀ f, ⟪W f, u⟫_ℂ = 0) (hy : T.m ≤ y) (hyy : y < y₂ + T.m) (hE : T.spec u {k | y < k.2.2} = 0) (hind : ∀ v, T.spec v {k | y₂ < k.2.2} = 0 → ∃ f, W f = v)
    {Z : Cut} {P : CalcParam} {c C : ℝ} (hm : P.m = T.m) (hZ : CutFits Z P c C) (hY : 8 * ((y / T.m) ^ 2 * y) ≤ P.Y) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : 8 * P.ε₂ ≤ c * ε)
    {k : ℕ} (hk : 2 ≤ k) (d : Fin k → Graf.V2) {s : ℝ} (h : Fin k → Graf.V2 → ℝ) (hs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (h i)) (h01 : ∀ i x, |h i x| ≤ 1) (hsupp : ∀ i x, h i x ≠ 0 → ‖x - d i‖ ≤ s) (hd : ∀ i j, i ≠ j → 20 * s ≤ ‖d i - d j‖)
    (hC : 8 * (C * ε) ≤ s) : Tendsto (fun t => ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε fun (_ : Unit) i => h i) t (ev T (up T u) t)‖) atTop (nhds 0) := by
  classical
  have hm0 := T.m_pos
  have hy0 : 0 < y := hm0.trans_le hy
  have hym : 1 ≤ y / T.m := (one_le_div hm0).2 hy
  have hyb : y ≤ (y / T.m) ^ 2 * y := le_mul_of_one_le_left hy0.le (one_le_pow₀ hym)
  have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
  have hC1 := hZ.C_ge
  have hc := hZ.c_pos
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hCε : ε ≤ C * ε := le_mul_of_one_le_left hε.le hC1
  have hcε : c * ε ≤ ε := mul_le_of_le_one_left hε.le hZ.c_le
  have hp0 := P.ε₀_pos
  have hp2 := P.ε₀_small
  have hs0 : 0 < s := by linarith
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  -- the symbols of the discs
  have hb : Bumps (s + ∑ i, ‖d i‖) (18 * s) fun i (_ : Unit) => h i :=
    ⟨fun i _ => hs i, fun i _ x => h01 i x, fun i _ x hx => by
      have h1 := norm_sub_norm_le x (d i)
      have h2 : ‖d i‖ ≤ ∑ i, ‖d i‖ := Finset.single_le_sum (f := fun i => ‖d i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      linarith [hsupp i x hx], fun i _ j _ x x' hx hx' hne => by
      have h1 := hd i j fun e => hne (by rw [e])
      have h2 : d i - d j = (x - x') - (x - d i) + (x' - d j) := by abel
      have h3 : ‖d i - d j‖ ≤ ‖x - x'‖ + ‖x - d i‖ + ‖x' - d j‖ := by rw [h2]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      linarith [hsupp i x hx, hsupp j x' hx']⟩
  have hRn : 0 ≤ s + ∑ i, ‖d i‖ := add_nonneg hs0.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have e1 : P.ε₀ ≤ c * ε := by linarith
  have e2 : P.ε₂ + 2 * (C * ε) ≤ 18 * s := by linarith
  obtain ⟨KF, hKF⟩ := glue_inS hZ hε hε1 hb.swap hRn e1 e2
  obtain ⟨KE, hKE⟩ := glue_isSym hZ hε hε1 hb e1 e2
  obtain ⟨KD, hKD⟩ := glue_inS hZ hε hε1 (gr_bumps (id : Fin k → Fin k) hb) hRn e1 e2
  have hFS : IsSym P KF 1 1 (Z.glue P.m P.Y ε fun (_ : Unit) i => h i) := by have := (hKF.sym 1 le_rfl).1; rwa [scaled_one] at this
  have hDS : IsSym P KD 1 1 (Z.glue P.m P.Y ε (gr (id : Fin k → Fin k) h)) := by have := (hKD.sym 1 le_rfl).1; rwa [scaled_one] at this
  have hadj : (Z.glue P.m P.Y ε fun (_ : Unit) i => h i).adj = Z.glue P.m P.Y ε fun i (_ : Unit) => h i := glue_adj P.m P.Y
  -- the sequence and its limit
  have hocc : T.Occupied (up T u) := occupied_up hu0
  have hEn : EnergiesIn (T.stepH Unit) (Set.Iic y) (up T u) := energiesIn_up hE
  have hy8 : y ≤ P.Y / 8 := by linarith
  have hεs : ∀ e ∈ ({ε} : Finset ℝ), 0 < e ∧ e ≤ 1 ∧ 8 * P.ε₂ ≤ c * e := fun e he => by rw [Finset.mem_singleton.1 he]; exact ⟨hε, hε1, hε₂⟩
  have hAS : AS Em P.δ P.Y (ev T (up T u)) := as_evol Em hIn hω hm hocc (by linarith) hy8 hEn
  obtain ⟨w, hw0, hwE, hwlim⟩ := exists_lim (𝒦 P hm) hIn hω hm hZ hεs hKF hocc hy8 hEn
  suffices hw : w = 0 by
    rw [hw] at hwlim
    refine hwlim.congr fun t => ?_
    rw [ev_zero, sub_zero]
  by_cases hkm : y < k * T.m
  · exact occupied_eq_zero hw0 hwE (by rw [Fintype.card_fin]; exact hkm)
  have hkm' := not_lt.1 hkm
  have hwA : AS Em P.δ P.Y (ev T w) := as_evol Em hIn hω hm hw0 (by linarith) hy8 hwE
  -- the second limit
  obtain ⟨v, hv0, hvE, hvlim⟩ := exists_lim (𝒦 P hm) hIn hω hm hZ hεs hKD hw0 hy8 hwE
  -- the energies of the factors
  set y₃ := min y₂ y with hy₃
  have hind' : ∀ v, T.spec v {k | y₃ < k.2.2} = 0 → ∃ f, W f = v := fun v hv => hind v (measure_mono_null (fun k hk => (min_le_left _ _).trans_lt (show y₂ < k.2.2 from hk)) hv)
  have hyy' : y < y₃ + ((Fintype.card (Fin k) : ℝ) - 1) * T.m := by
    rw [Fintype.card_fin]
    have h1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : y < y₃ + T.m := by rw [hy₃, ← min_add_add_right]; exact lt_min hyy (by linarith)
    nlinarith
  obtain ⟨B, hB, hB0, hBv⟩ := energies_factor hv0 hvE hyy'
  -- the main estimate
  have key : ∀ e : ℝ, 0 < e → ‖w‖ ^ 2 ≤ 2 * e * ‖up T u‖ := by
    intro e he
    obtain ⟨r, ⟨hr1, hr2⟩, M, a, X, hX⟩ := nice_dense hW hy (min_le_right y₂ y) hind' hB hB0 hBv (fun i => toPlane (d i)) (show 2 * s < 3 * s by linarith) he
    -- the margins of the discs
    have hin : ∀ (σ : Fin M) (p : Σ i, Fin ((X σ).n i)), ∃ ρ < r, (X σ).K ((X σ).e p) ⊆ interior (Metric.ball (toPlane (d p.1)) r) → (X σ).K ((X σ).e p) ⊆ Metric.ball (toPlane (d p.1)) ρ := fun σ p => by
      by_cases h1 : (X σ).K ((X σ).e p) ⊆ interior (Metric.ball (toPlane (d p.1)) r)
      · rw [Metric.isOpen_ball.interior_eq] at h1
        obtain ⟨ρ, h2, h3⟩ := exists_lt_subset_ball ((X σ).vel _).1.isClosed h1
        exact ⟨ρ, h2, fun _ => h3⟩
      · exact ⟨r - 1, by linarith, fun h2 => absurd h2 h1⟩
    choose ρ hρ hρ' using hin
    obtain ⟨η₁, hη₁, hη₁'⟩ := ReadingsAux.exists_le_all (fun x : Σ σ : Fin M, Σ i, Fin ((X σ).n i) => r - ρ x.1 x.2) fun x => sub_pos.2 (hρ x.1 x.2)
    set r' := max (r - η₁) (2 * s) with hr'
    have hr'r : r' < r := max_lt (by linarith) hr1
    -- the shells
    have hsh : ∀ σ : Fin M, ∃ (D : Fin (X σ).N → Set (ℝ × ℝ)) (μ R : ℝ) (g g' : Fin (X σ).N → Graf.V2 → ℝ), Shell (X σ).K D μ R g g' ∧ ∀ p : Σ i, Fin ((X σ).n i), D ((X σ).e p) ⊆ Metric.ball (toPlane (d p.1)) r' ∨ D ((X σ).e p) ⊆ (closure (Metric.ball (toPlane (d p.1)) r))ᶜ := by
      intro σ
      let O : Fin (X σ).N → Set (ℝ × ℝ) := fun j => if (X σ).K j ⊆ interior (Metric.ball (toPlane (d ((X σ).e.symm j).1)) r) then Metric.ball (toPlane (d ((X σ).e.symm j).1)) r' else (closure (Metric.ball (toPlane (d ((X σ).e.symm j).1)) r))ᶜ
      obtain ⟨D, μ, R, g, g', hS, hDO⟩ := exists_shell (K := (X σ).K) (O := O) (fun j => ((X σ).vel j).1) (fun j => by
        simp only [O]; split_ifs
        · exact Metric.isOpen_ball
        · exact isClosed_closure.isOpen_compl) (fun j => by
        obtain ⟨p, rfl⟩ := (X σ).e.surjective j
        simp only [O, Equiv.symm_apply_apply]
        split_ifs with h1
        · refine (hρ' σ p h1).trans (Metric.ball_subset_ball ?_)
          have := hη₁' ⟨σ, p⟩
          simp only at this
          exact le_trans (by linarith) (le_max_left _ _)
        · exact Set.subset_compl_iff_disjoint_right.2 (((X σ).side p).resolve_left h1)) (X σ).disjoint
      refine ⟨D, μ, R, g, g', hS, fun p => ?_⟩
      have h1 := hDO ((X σ).e p)
      simp only [O, Equiv.symm_apply_apply] at h1
      split_ifs at h1
      · exact Or.inl h1
      · exact Or.inr h1
    choose D μ R g g' hS hside using hsh
    obtain ⟨μ₀, hμ₀, hμ₀'⟩ := ReadingsAux.exists_le_all μ fun σ => (hS σ).μ_pos
    -- the fine resolution and the fine parameters
    set εm := min 1 (min (μ₀ / (32 * C)) (s / (8 * C))) with hεm
    have hεm0 : 0 < εm := lt_min one_pos (lt_min (by positivity) (by positivity))
    have hεm1 : εm ≤ 1 := min_le_left _ _
    have hCm1 : 32 * (C * εm) ≤ μ₀ := by
      have h1 : εm ≤ μ₀ / (32 * C) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have hCm2 : 8 * (C * εm) ≤ s := by
      have h1 : εm ≤ s / (8 * C) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    let η : ℝ := min (4 * P.ε₀) (c * εm / 8)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hη1 : η ≤ 4 * P.ε₀ := min_le_left _ _
    have hη2 : 8 * η ≤ c * εm := by have := min_le_right (4 * P.ε₀) (c * εm / 8); simp only [η]; linarith
    let P' : CalcParam := P.fine η hη
    have hsep := hZ.sep
    have hZ' : CutFits Z P' c C := { hZ with sep := by change η ≤ c / 8; linarith }
    have hm' : P'.m = T.m := hm
    have hP0' : P'.ε₀ = η / 4 := rfl
    have hP2' : P'.ε₂ = η := rfl
    have hcm : c * εm ≤ εm := mul_le_of_le_one_left hεm0.le hZ.c_le
    have hCm : εm ≤ C * εm := le_mul_of_one_le_left hεm0.le hC1
    -- the functions of the discs
    have hGex : ∀ i : Fin k, ∃ f : Graf.V2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ {x | dist (toPlane x) (toPlane (d i)) ≤ r'}, f x = 1) ∧ ∀ x, f x ≠ 0 → x ∈ {x | dist (toPlane x) (toPlane (d i)) < r} := fun i => by
      have hct : Continuous fun x : Graf.V2 => dist (toPlane x) (toPlane (d i)) := by unfold toPlane; fun_prop
      exact exists_smooth_between (isClosed_le hct continuous_const) (isOpen_lt hct continuous_const) fun x hx => lt_of_le_of_lt (show dist (toPlane x) (toPlane (d i)) ≤ r' from hx) hr'r
    choose G hGs hG01 hG1 hG0 using hGex
    have hGd : ∀ i x, G i x ≠ 0 → ‖x - d i‖ ≤ 9 / 2 * s := fun i x hx => by
      have h1 : dist (toPlane x) (toPlane (d i)) < r := hG0 i x hx
      exact (norm_le_dist _ _ h1.le).trans (by linarith)
    have hGb : Bumps (9 / 2 * s + ∑ i, ‖d i‖) (11 * s) fun i (_ : Unit) => G i :=
      ⟨fun i _ => hGs i, fun i _ x => by rw [abs_of_nonneg (hG01 i x).1]; exact (hG01 i x).2, fun i _ x hx => by
        have h1 := norm_sub_norm_le x (d i)
        have h2 : ‖d i‖ ≤ ∑ i, ‖d i‖ := Finset.single_le_sum (f := fun i => ‖d i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
        linarith [hGd i x hx], fun i _ j _ x x' hx hx' hne => by
        have h1 := hd i j fun e => hne (by rw [e])
        have h2 : d i - d j = (x - x') - (x - d i) + (x' - d j) := by abel
        have h3 : ‖d i - d j‖ ≤ ‖x - x'‖ + ‖x - d i‖ + ‖x' - d j‖ := by rw [h2]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        linarith [hGd i x hx, hGd j x' hx']⟩
    have e3 : P'.ε₂ + 2 * (C * εm) ≤ 11 * s := by rw [hP2']; linarith
    obtain ⟨KΦ, hKΦ⟩ := glue_isSym hZ' hεm0 hεm1 hGb (by rw [hP0']; linarith) e3
    have hΦ1 := glue_supLE hZ' hεm0 hGb e3
    set Φ : Sym (Idx.single (Fin k)) (Idx.single Unit) := Z.glue P'.m P'.Y εm fun i (_ : Unit) => G i with hΦ
    have hEP : IsSym P' KE 1 1 (Z.glue P.m P.Y ε fun i (_ : Unit) => h i) := isSym_param hKE rfl rfl rfl (by rw [hP0']; linarith) (by rw [hP2']; linarith)
    have hDP : IsSym P' KD 1 1 (Z.glue P.m P.Y ε (gr (id : Fin k → Fin k) h)) := isSym_param hDS rfl rfl rfl (by rw [hP0']; linarith) (by rw [hP2']; linarith)
    -- `Φ` is one on the discs
    have hprod : Φ.comp (Z.glue P.m P.Y ε (gr (id : Fin k → Fin k) h)) = Z.glue P.m P.Y ε fun i (_ : Unit) => h i := by
      refine graph_comp_one hZ hε Function.surjective_id h Φ (fun z n o t l hl ho h0 ht => ?_) fun z n a t l h0 => (glue_ne hZ' hεm0 h0).2.2.1
      obtain ⟨x, hx⟩ := glueR_ne hZ hε hl h0
      have hnear : ∀ i, ‖(l i).2.2 - d (o i)‖ ≤ 9 / 8 * s := fun i => by
        have h1 : (l i).2.2 - d (o i) = ((l i).2.2 - x i) + (x i - d (o i)) := by abel
        rw [h1]
        exact (norm_add_le _ _).trans (by linarith [(hx i).1, hsupp _ _ (hx i).2])
      have h3 : glueR Z εm (fun i (_ : Unit) => G i) (id ∘ o) t l = 1 := by
        refine glueR_eq_one hZ' hεm0 hl (fun i j hij => ⟨?_, rfl⟩) fun i x' hx' => ?_
        · by_contra hne
          have h4 := hd (o i) (o j) hne
          have h5 : d (o i) - d (o j) = ((l i).2.2 - (l j).2.2) - ((l i).2.2 - d (o i)) + ((l j).2.2 - d (o j)) := by abel
          have h6 : ‖d (o i) - d (o j)‖ ≤ ‖(l i).2.2 - (l j).2.2‖ + ‖(l i).2.2 - d (o i)‖ + ‖(l j).2.2 - d (o j)‖ := by rw [h5]; exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          linarith [hnear i, hnear j]
        · refine hG1 _ _ ?_
          have h4 : x' - d (o i) = ((l i).2.2 - d (o i)) - ((l i).2.2 - x') := by abel
          have h5 : ‖x' - d (o i)‖ ≤ 5 / 4 * s := by rw [h4]; exact (norm_sub_le _ _).trans (by linarith [hnear i])
          exact (dist_toPlane_le _ _).trans (h5.trans ((by linarith : 5 / 4 * s ≤ 2 * s).trans (le_max_right _ _)))
      refine (glue_apply P'.m P'.Y εm (fun i (_ : Unit) => G i) () z (id ∘ o) t l).trans ((ite_eq_left ⟨hl, Function.surjective_id.comp ho, ht⟩).trans ?_)
      rw [h3, Complex.ofReal_one]
    -- the limits
    set un := ev T (up T u) with hun
    set wn := ev T w with hwn
    set vn := ev T v with hvn
    have l1 := as_adj (𝒦 P hm) hFS (fun _ _ _ _ _ _ _ h0 i => glue_bdd hZ hε hb.swap h0 i) (y := P.Y) le_rfl hAS (b := wn) (norm_nonneg w) (Eventually.of_forall fun t => (norm_ev w t).le)
    rw [hadj] at l1
    have l2 := as_compat h𝒦 hm hm' (P := P) (P' := P') rfl hKE hEP (y := P.Y) le_rfl le_rfl hwA
    have l3 := as_comp (𝒦 P' hm') hDP hKΦ hEP hprod (fun _ _ _ _ _ _ _ h0 i => glue_bdd hZ hε (gr_bumps (id : Fin k → Fin k) hb) h0 i) (y := P.Y) le_rfl hwA
    have l4 := as_compat h𝒦 hm hm' (P := P) (P' := P') rfl hDS hDP (y := P.Y) le_rfl le_rfl hwA
    have l5 := opV_le (𝒦 P' hm') hKΦ hΦ1 one_pos
    -- the products of outgoing states
    have l6 : Tendsto (fun t => ∑ σ, (starRingEnd ℂ) (a σ) * ⟪opV (𝒦 P' hm') Φ t (ev T ((X σ).vec F W) t), un t⟫_ℂ) atTop (nhds (∑ σ, (starRingEnd ℂ) (a σ) * 0)) := by
      refine tendsto_finsetSum _ fun σ _ => Tendsto.const_mul _ ?_
      refine chain_null 𝒦 h𝒦 hIn hω hW hu (P := P') hm' hZ' hεm0 hεm1 hη2 (by omega) (fun i x hx => hG1 i x hx.le) (fun i x hx => hG0 i x hx) hKΦ (X σ) hy0.le ?_ (hS σ) (hCm1.trans (hμ₀' σ)) (hside σ)
      -- the number of the particles
      have h1 : (X σ).N = ∑ i, (X σ).n i := by
        have h2 := Fintype.card_congr (X σ).e
        rw [Fintype.card_sigma, Fintype.card_fin] at h2
        simpa using h2.symm
      have h2 : ((X σ).N : ℝ) ≤ k * (y / T.m) := by
        rw [h1]
        push_cast
        refine (Finset.sum_le_card_nsmul _ _ (y / T.m) fun i _ => ?_).trans (by simp)
        exact (Nat.cast_le.2 ((X σ).n_le i)).trans (Nat.floor_le (by positivity))
      have h3 : (k : ℝ) ≤ y / T.m := (le_div_iff₀ hm0).2 hkm'
      have h4 : ((X σ).N : ℝ) ≤ (y / T.m) ^ 2 := by rw [sq]; exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
      change ((X σ).N : ℝ) * y ≤ P.Y / 8
      have h5 := mul_le_mul_of_nonneg_right h4 hy0.le
      linarith
    simp only [mul_zero, Finset.sum_const_zero] at l6
    set U := ‖up T u‖ with hU
    have hU0 : 0 ≤ U := norm_nonneg _
    -- all errors together
    have ltot : Tendsto (fun t => ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε fun (_ : Unit) i => h i) t (un t) - wn t‖ * ‖w‖ + ‖⟪wn t, opV (𝒦 P hm) (Z.glue P.m P.Y ε fun (_ : Unit) i => h i) t (un t)⟫_ℂ - ⟪opV (𝒦 P hm) (Z.glue P.m P.Y ε fun i (_ : Unit) => h i) t (wn t), un t⟫_ℂ‖ +
        (‖opV (𝒦 P hm) (Z.glue P.m P.Y ε fun i (_ : Unit) => h i) t (wn t) - opV (𝒦 P' hm') (Z.glue P.m P.Y ε fun i (_ : Unit) => h i) t (wn t)‖ + ‖opV (𝒦 P' hm') Φ t (opV (𝒦 P' hm') (Z.glue P.m P.Y ε (gr (id : Fin k → Fin k) h)) t (wn t)) - opV (𝒦 P' hm') (Z.glue P.m P.Y ε fun i (_ : Unit) => h i) t (wn t)‖ +
          2 * (‖opV (𝒦 P hm) (Z.glue P.m P.Y ε (gr (id : Fin k → Fin k) h)) t (wn t) - opV (𝒦 P' hm') (Z.glue P.m P.Y ε (gr (id : Fin k → Fin k) h)) t (wn t)‖ + ‖opV (𝒦 P hm) (Z.glue P.m P.Y ε (gr (id : Fin k → Fin k) h)) t (wn t) - vn t‖)) * U +
        ‖∑ σ, (starRingEnd ℂ) (a σ) * ⟪opV (𝒦 P' hm') Φ t (ev T ((X σ).vec F W) t), un t⟫_ℂ‖ + 2 * e * U) atTop (nhds (0 * ‖w‖ + ‖(0 : ℂ)‖ + (0 + 0 + 2 * (0 + 0)) * U + ‖(0 : ℂ)‖ + 2 * e * U)) :=
      (((((hwlim.mul_const _).add l1.norm).add (((l2.add l3).add ((l4.add hvlim).const_mul 2)).mul_const U)).add l6.norm).add tendsto_const_nhds)
    simp only [zero_mul, norm_zero, add_zero, mul_zero, zero_add] at ltot
    refine ge_of_tendsto ltot ?_
    filter_upwards [l5] with t a5
    rw [one_add_one_eq_two] at a5
    have b2 : vn t = ∑ σ, a σ • ev T ((X σ).vec F W) t + ev T (v - ∑ σ, a σ • (X σ).vec F W) t := by
      have h1 : v = (∑ σ, a σ • (X σ).vec F W) + (v - ∑ σ, a σ • (X σ).vec F W) := by abel
      have h2 : ev T (∑ σ, a σ • (X σ).vec F W) t = ∑ σ, a σ • ev T ((X σ).vec F W) t := by
        simp only [ev, map_sum, map_smul]
      rw [← h2, ← ev_add, ← h1]
    exact final_estimate (norm_ev _ t) (norm_ev _ t) a5 a _ b2 ((norm_ev _ t).trans_le hX)
  -- the conclusion
  have h1 : ‖w‖ ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    have h2 := key (e / (2 * (‖up T u‖ + 1))) (by positivity)
    rw [zero_add]
    refine h2.trans ?_
    have h3 : 2 * (e / (2 * (‖up T u‖ + 1))) * ‖up T u‖ = e * (‖up T u‖ / (‖up T u‖ + 1)) := by field_simp
    rw [h3]
    refine mul_le_of_le_one_right he.le ?_
    rw [div_le_one (by positivity)]; linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

end IsingCompleteness.VelMain
