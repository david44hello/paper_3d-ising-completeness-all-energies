-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalPairComp

/-!
# The shells, and the sum over the components

`E_k` is the conditional expectation of the balls of radius `R + k`. The pairing with `E_K V` is the pairing with `E_0 V` and with the shells `(E_{k+1} - E_k) V = E_{k+1} (1 - E_k) V` for `k < K`. In every term Cauchy-Schwarz gives the tail of `V` and the square sum of `E_k b'` over the lattice points, which is bounded by `comp_sum`:
by the operator with compact fibers for the finitely many `k ≤ M`, and by the norm of `b` for all `k`.
-/

@[expose] public section

namespace IsingCompleteness.FPair
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter VelMain
open Fin6 hiding vec

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

/-! ### Sums -/

/-- Cauchy-Schwarz for finitely many pairs of vectors. -/
theorem cs_sum {J : Type*} {H : J → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)] (F : Finset J) (u v : ∀ x, H x) :
    ‖∑ x ∈ F, ⟪u x, v x⟫_ℂ‖ ≤ Real.sqrt (∑ x ∈ F, ‖u x‖ ^ 2) * Real.sqrt (∑ x ∈ F, ‖v x‖ ^ 2) :=
  (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => norm_inner_le_norm (𝕜 := ℂ) (u x) (v x)).trans (Real.sum_mul_le_sqrt_mul_sqrt F _ _))

/-- A sum over components and lattice points, bounded in every component. -/
theorem sum_components {W : Type*} {Z : W → Type*} (f : (Σ w, Z w) → ℝ) (hf : ∀ x, 0 ≤ f x) (F : Finset (Σ w, Z w)) (g : W → ℝ) (hg : ∀ w, 0 ≤ g w) {Q α : ℝ} (hα : 0 ≤ α) (hQ : HasSum g Q)
    (h : ∀ w, (∃ z, (⟨w, z⟩ : Σ w, Z w) ∈ F) → ∀ G : Finset (Z w), ∑ z ∈ G, f ⟨w, z⟩ ≤ α * g w) : ∑ x ∈ F, f x ≤ α * Q := by
  classical
  let V : Finset W := F.image Sigma.fst
  let G : ∀ w, Finset (Z w) := fun w => F.preimage (Sigma.mk w) sigma_mk_injective.injOn
  have hsub : F ⊆ V.sigma G := fun x hx => Finset.mem_sigma.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_preimage.2 hx⟩
  calc ∑ x ∈ F, f x ≤ ∑ x ∈ V.sigma G, f x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf x
    _ = ∑ w ∈ V, ∑ z ∈ G w, f ⟨w, z⟩ := Finset.sum_sigma _ _ _
    _ ≤ ∑ w ∈ V, α * g w := Finset.sum_le_sum fun w hw => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        exact h _ ⟨x.2, hx⟩ _
    _ = α * ∑ w ∈ V, g w := (Finset.mul_sum _ _ _).symm
    _ ≤ α * Q := mul_le_mul_of_nonneg_left (sum_le_hasSum V (fun w _ => hg w) hQ) hα

/-- The number of the classes of lattice points for the radius `R + k`. -/
noncomputable def cls (C₂ : ℝ) (k : ℕ) : ℕ := ⌈4 * C₂⌉₊ + 4 * k + 1

/-- The constant for the radius `R + k`. -/
noncomputable def cst (C₂ : ℝ) (k : ℕ) : ℝ := 2 * (cls C₂ k : ℝ) ^ 2

theorem one_le_cst (C₂ : ℝ) (k : ℕ) : 1 ≤ cst C₂ k := by
  have h : (1 : ℝ) ≤ cls C₂ k := by unfold cls; push_cast; have := Nat.cast_nonneg (α := ℝ) ⌈4 * C₂⌉₊; have := Nat.cast_nonneg (α := ℝ) k; linarith
  unfold cst; nlinarith

/-- The constants grow like a power, the tails decrease faster. -/
theorem shell_summable (C₂ : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) : Summable fun k : ℕ => Real.exp (-(c * Real.sqrt k)) * cst C₂ (k + 1) ^ n := by
  obtain ⟨C, hC, h⟩ := Fib.pow_mul_exp_le (2 * n + 2) hc
  set L : ℝ := (⌈4 * C₂⌉₊ : ℝ) + 5 with hL
  have hL0 : 0 ≤ L := by positivity
  have h1 : Summable fun k : ℕ => (2 * L ^ 2) ^ n * C * (1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    exact (by simpa using this : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2).mul_left _
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans (one_le_cst C₂ _)) _)) (fun k => ?_) h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (cls C₂ (k + 1) : ℝ) ≤ L * (1 + k) := by
    unfold cls; push_cast; rw [hL]
    have := Nat.cast_nonneg (α := ℝ) ⌈4 * C₂⌉₊
    nlinarith [mul_nonneg this hk]
  have h3 : cst C₂ (k + 1) ^ n ≤ (2 * L ^ 2) ^ n * (1 + (k : ℝ)) ^ (2 * n) := by
    have : cst C₂ (k + 1) ≤ 2 * L ^ 2 * (1 + (k : ℝ)) ^ 2 := by
      unfold cst
      calc _ ≤ 2 * (L * (1 + (k : ℝ))) ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ (2 * L ^ 2 * (1 + (k : ℝ)) ^ 2) ^ n := pow_le_pow_left₀ (zero_le_one.trans (one_le_cst C₂ _)) this n
      _ = _ := by rw [mul_pow, ← pow_mul]
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  calc Real.exp (-(c * Real.sqrt k)) * cst C₂ (k + 1) ^ n * ((k : ℝ) + 1) ^ 2 ≤ Real.exp (-(c * Real.sqrt k)) * ((2 * L ^ 2) ^ n * (1 + (k : ℝ)) ^ (2 * n)) * ((k : ℝ) + 1) ^ 2 := by gcongr
    _ = (2 * L ^ 2) ^ n * ((1 + (k : ℝ)) ^ (2 * n + 2) * Real.exp (-(c * Real.sqrt k))) := by rw [pow_add]; ring
    _ ≤ (2 * L ^ 2) ^ n * C := mul_le_mul_of_nonneg_left (h k hk) (by positivity)

/-- The sum of the terms from `M` on. -/
theorem late_sum {θ : ℕ → ℝ} (h0 : ∀ k, 0 ≤ θ k) (hθ : Summable θ) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, ∀ K : ℕ, ∑ k ∈ Finset.range K, (if k < M then 0 else θ k) ≤ ε := by
  obtain ⟨M, hM⟩ := ((tendsto_sum_nat_add θ).eventually (ge_mem_nhds hε)).exists
  refine ⟨M, fun K => ?_⟩
  have h1 : ∀ j, ∑ k ∈ Finset.range (M + j), (if k < M then 0 else θ k) ≤ ε := fun j => by
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun k hk => ite_eq_left (Finset.mem_range.1 hk), zero_add]
    have h2 : ∀ k ∈ Finset.range j, (if M + k < M then 0 else θ (M + k)) = θ (k + M) := fun k _ => by rw [ite_eq_right (by omega), add_comm]
    rw [Finset.sum_congr rfl h2]
    exact (((summable_nat_add_iff M).2 hθ).sum_le_tsum _ fun k _ => h0 _).trans hM
  refine le_trans ?_ (h1 K)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => by split_ifs; exacts [le_rfl, h0 k]

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω}

theorem posReg_mono (I : Idx) (σ : ℝ) {r r' : ℝ} (h : r ≤ r') (x : (posI I).W) : posReg I σ r x ⊆ posReg I σ r' x := fun _ hy => le_trans hy h

/-- The operator with compact fibers does not see the vacuum. -/
theorem qf_fibOp_occ (X : Wigner T) {t : ℝ × ℝ → X.h →L[ℂ] X.h} (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C) (u : T.H) : qf (fibOp X ht hb) (occ₁ T u) = qf (fibOp X ht hb) u := by
  rw [qf, qf, inner_fibOp, inner_fibOp, occ₁_apply, toFun_noVac]

/-- **The shells.** The pairing of `u` with a localized family, in terms of the square sums `B k` of `E_k u`. -/
theorem shells {σ R A c Y : ℝ} {I : Idx} {V : T.Fam (posI I)} (hV : LocFam Em σ R A c Y V) (hc : 0 < c) (F : Finset (posI I).W) (u : ∀ x : (posI I).W, T.HH (I.ι x.1)) (B : ℕ → ℝ)
    (hB : ∀ k : ℕ, Real.sqrt (∑ x ∈ F, ‖S.KE ω (posReg I σ (R + k) x) (Em.emb _ (u x))‖ ^ 2) ≤ B k) {Q : ℝ} (hQ : ∀ K : ℕ, B 0 + ∑ k ∈ Finset.range K, Real.exp (-(c * Real.sqrt k)) * B (k + 1) ≤ Q) :
    ‖∑ x ∈ F, ⟪u x, V x⟫_ℂ‖ ≤ A * Q := by
  have hA := hV.size
  let E : ℕ → ∀ x : (posI I).W, S.KK ω (I.ι x.1) →L[ℂ] S.KK ω (I.ι x.1) := fun k x => S.KE ω (posReg I σ (R + k) x)
  let y : ℕ → ℂ := fun K => ∑ x ∈ F, ⟪Em.emb _ (u x), E K x (Em.emb _ (V x))⟫_ℂ
  -- the tails
  have htail : ∀ k : ℕ, Real.sqrt (∑ x ∈ F, ‖Em.emb (I.ι x.1) (V x) - E k x (Em.emb _ (V x))‖ ^ 2) ≤ A * Real.exp (-(c * Real.sqrt k)) := fun k => by
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hA (Real.exp_pos _).le, le_trans ?_ (hV.tail k (Nat.cast_nonneg k))⟩
    exact (hV.summable k (Nat.cast_nonneg k)).sum_le_tsum F fun x _ => sq_nonneg _
  have hnorm : Real.sqrt (∑ x ∈ F, ‖Em.emb (I.ι x.1) (V x)‖ ^ 2) ≤ A := by
    refine Real.sqrt_le_iff.2 ⟨hA, le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) hV.norm 2)⟩
    simp only [LinearIsometry.norm_map]
    exact sum_le_hasSum F (fun x _ => sq_nonneg _) (fam_norm_sq V)
  -- the partial sums of the shells
  have hy : ∀ K : ℕ, ‖y K‖ ≤ A * (B 0 + ∑ k ∈ Finset.range K, Real.exp (-(c * Real.sqrt k)) * B (k + 1)) := by
    intro K
    induction K with
    | zero =>
      have e : y 0 = ∑ x ∈ F, ⟪E 0 x (Em.emb _ (u x)), Em.emb (I.ι x.1) (V x)⟫_ℂ := Finset.sum_congr rfl fun x _ => (KE_inner _ _ _).symm
      rw [e, Finset.sum_range_zero, add_zero, mul_comm A]
      exact (cs_sum F _ _).trans (mul_le_mul (hB 0) hnorm (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hB 0)))
    | succ K ih =>
      have e : y (K + 1) = y K + ∑ x ∈ F, ⟪E (K + 1) x (Em.emb _ (u x)), Em.emb (I.ι x.1) (V x) - E K x (Em.emb _ (V x))⟫_ℂ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : E (K + 1) x (E K x (Em.emb _ (V x))) = E K x (Em.emb _ (V x)) := KE_right (posReg_mono I σ (by push_cast; linarith) x) _
        have h2 : ⟪E (K + 1) x (Em.emb _ (u x)), Em.emb (I.ι x.1) (V x) - E K x (Em.emb _ (V x))⟫_ℂ = ⟪Em.emb _ (u x), E (K + 1) x (Em.emb (I.ι x.1) (V x) - E K x (Em.emb _ (V x)))⟫_ℂ := KE_inner _ _ _
        rw [h2, map_sub, h1, inner_sub_right]; ring
      have h3 : ‖∑ x ∈ F, ⟪E (K + 1) x (Em.emb _ (u x)), Em.emb (I.ι x.1) (V x) - E K x (Em.emb _ (V x))⟫_ℂ‖ ≤ B (K + 1) * (A * Real.exp (-(c * Real.sqrt K))) :=
        (cs_sum F _ _).trans (mul_le_mul (hB (K + 1)) (htail K) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hB (K + 1))))
      rw [e, Finset.sum_range_succ]
      refine (norm_add_le _ _).trans ((add_le_add ih h3).trans (le_of_eq ?_))
      ring
  -- the limit
  set D := Real.sqrt (∑ x ∈ F, ‖Em.emb (I.ι x.1) (u x)‖ ^ 2) with hD
  have hlim : ∀ K : ℕ, ‖∑ x ∈ F, ⟪u x, V x⟫_ℂ‖ ≤ A * Q + D * (A * Real.exp (-(c * Real.sqrt K))) := fun K => by
    have e : ∑ x ∈ F, ⟪u x, V x⟫_ℂ = y K + ∑ x ∈ F, ⟪Em.emb (I.ι x.1) (u x), Em.emb (I.ι x.1) (V x) - E K x (Em.emb _ (V x))⟫_ℂ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [inner_sub_right, add_sub_cancel]
      exact ((Em.emb (I.ι x.1)).inner_map_map _ _).symm
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((hy K).trans (mul_le_mul_of_nonneg_left (hQ K) hA)) ?_)
    exact (cs_sum F _ _).trans (mul_le_mul le_rfl (htail K) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h6 : Tendsto (fun K : ℕ => A * Q + D * (A * Real.exp (-(c * Real.sqrt K)))) atTop (nhds (A * Q + D * (A * 0))) := by
    have h7 : Tendsto (fun N : ℕ => c * Real.sqrt N) atTop atTop := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
    exact (((Real.tendsto_exp_neg_atTop_nhds_zero.comp h7).const_mul A).const_mul D).const_add _
  rw [mul_zero, mul_zero, add_zero] at h6
  exact ge_of_tendsto' h6 hlim

/-- **The pairing with a localized family** (`Fin6.loc_pair`). -/
theorem loc_pair_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (X : Wigner T) {c C₂ : ℝ} (hc : 0 < c) (Y : ℝ) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ ε > 0, ∃ σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ R₁ : ℝ,
    ∃ (t : ℝ × ℝ → X.h →L[ℂ] X.h) (ht : Continuous t) (hb : ∃ C, ∀ p, ‖t p‖ ≤ C), (∀ p, IsCompactOperator (t p) ∧ (t p).IsPositive) ∧
      ∀ (σ R A : ℝ) (I : Idx) (V : T.Fam (posI I)), σ₀ ≤ σ → 0 ≤ R → R ≤ C₂ * σ → R ≤ R₁ → LocFam Em σ R A c Y V → ∀ (s : ∀ w, Option (I.ι w)) (b : T.Fam I), (∀ w, s w = none → b w = 0) →
        ∀ F : Finset (posI I).W, ‖∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ‖ ≤ C₁ * A * Real.sqrt (qf (selOp T I s (fibOp X ht hb)) b) + ε * A * ‖b‖ := by
  classical
  have hm := T.m_pos
  -- the cutoff
  obtain ⟨Λ, φ, -, hφ, h01, h1⟩ := exists_gevrey_cutoff (T.m / 2) T.m (max T.m (Y + 1)) (max T.m (Y + 1) + 1) (by linarith) (le_max_left _ _) (by linarith)
  have h1' : ∀ x ∈ Set.Icc T.m (Y + 1), φ x = 1 := fun x hx => h1 x ⟨hx.1, hx.2.trans (le_max_right _ _)⟩
  obtain ⟨x₀, hx₀, hbes⟩ := ball_bessel T hIn.lattice hω
  -- the number of the factors, and the constants
  set n₁ : ℕ := ⌊Y / T.m⌋₊ with hn₁
  let a : ℕ → ℝ := fun k => cst C₂ k ^ (n₁ + 1)
  have ha1 : ∀ k, 1 ≤ a k := fun k => one_le_pow₀ (one_le_cst C₂ k)
  let θ : ℕ → ℝ := fun k => Real.exp (-(c * Real.sqrt k)) * a (k + 1)
  have hθ0 : ∀ k, 0 ≤ θ k := fun k => mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (ha1 _))
  have hθ : Summable θ := shell_summable C₂ hc (n₁ + 1)
  refine ⟨a 0 + ∑' k, θ k, add_nonneg (zero_le_one.trans (ha1 0)) (tsum_nonneg hθ0), fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := late_sum hθ0 hθ hε
  refine ⟨x₀, hx₀, fun R₁ => ?_⟩
  obtain ⟨t, ht, hb, hp, hfib⟩ := fiber_sum X Em hIn hω (R₁ + M) (half_pos hm) hφ
  refine ⟨t, ht, hb, hp, fun σ R A I V hσ hR0 hR hR1 hV s b hs F => ?_⟩
  have hσ1 : 1 ≤ σ := hx₀.trans hσ
  set fib := fibOp X ht hb with hfibdef
  have hfibp : fib.IsPositive := fibOp_nonneg X ht hb fun p => (hp p).2
  set q := qf (selOp T I s fib) b with hq
  have hq0 : 0 ≤ q := selOp_nonneg I s hfibp b
  -- Bessel's inequality for the radius `R + k`
  have hB : ∀ (k : ℕ) (G : Finset (ℤ × ℤ)) (f : S.KK ω Unit), S.KE ω ∅ f = 0 → ∑ z ∈ G, ‖S.KE ω (prodReg fun _ : Unit => bal σ z (R + k)) f‖ ^ 2 ≤ cst C₂ k * ‖f‖ ^ 2 := fun k G f hf => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hN : (1 : ℝ) ≤ cls C₂ k := by exact_mod_cast (by unfold cls; omega : 1 ≤ cls C₂ k)
    refine hbes σ (R + k) (cls C₂ k) (by linarith) (by unfold cls; omega) (hσ.trans (le_mul_of_one_le_right (by linarith) hN)) (by linarith) ?_ G f hf
    have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * C₂)) (zero_le_one.trans hσ1)
    have h3 := mul_le_mul_of_nonneg_left hσ1 hk
    have h4 : σ * (cls C₂ k : ℝ) = ⌈4 * C₂⌉₊ * σ + 4 * (k * σ) + σ := by unfold cls; push_cast; ring
    rw [h4]; linarith
  -- the vectors with the projections and the cutoff
  let b' : ∀ w : I.W, T.HH (I.ι w) := fun w => (s w).elim 0 fun i => HT.map (E := fun _ : I.ι w => T.H) (F := fun _ => T.H) (pre T φ i) (b w)
  have hpair : ∀ x : (posI I).W, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ = ⟪b' x.1, V x⟫_ℂ := fun x => by
    rcases hsx : s x.1 with _ | i
    · have e : b' x.1 = 0 := by simp only [b', hsx]; rfl
      rw [e, hs _ hsx, inner_zero_left]
    · have e : b' x.1 = HT.map (E := fun _ : I.ι x.1 => T.H) (F := fun _ => T.H) (pre T φ i) (b x.1) := by simp only [b', hsx]; rfl
      rw [e, ← ContinuousLinearMap.adjoint_inner_right, pre_adj hφ h1' i (hV.occupied x) (hV.energy x)]
  -- components with many factors do not occur
  set F' := F.filter fun x => Fintype.card (I.ι x.1) ≤ n₁ with hF'
  have hsum : ∑ x ∈ F, ⟪(b x.1 : T.HH (I.ι x.1)), V x⟫_ℂ = ∑ x ∈ F', ⟪b' x.1, V x⟫_ℂ := by
    rw [hF', Finset.sum_filter_of_ne]
    · exact Finset.sum_congr rfl fun x _ => hpair x
    · intro x _ hne
      have hVx : V x ≠ 0 := fun h => hne (by rw [h, inner_zero_right])
      exact Nat.le_floor ((le_div_iff₀ hm).2 (card_of_state (hV.occupied x) (hV.energy x) hVx))
  have hcard : ∀ w, (∃ z, (⟨w, z⟩ : (posI I).W) ∈ F') → Fintype.card (I.ι w) ≤ n₁ := fun w ⟨z, hz⟩ => (Finset.mem_filter.1 hz).2
  -- the square sums
  have hS1 : ∀ k : ℕ, k ≤ M → ∑ x ∈ F', ‖S.KE ω (posReg I σ (R + k) x) (Em.emb _ (b' x.1))‖ ^ 2 ≤ a k * q := fun k hk => by
    refine sum_components (fun x : (posI I).W => ‖S.KE ω (posReg I σ (R + k) x) (Em.emb _ (b' x.1))‖ ^ 2) (fun x => sq_nonneg _) F' (fun w => qf (selC I s fib w) (b w)) (fun w => qf_nonneg (selC_pos I s hfibp w) _)
      (zero_le_one.trans (ha1 k)) (selOp_hasSum I s fib b) fun w hw G => ?_
    rcases hsw : s w with _ | i
    · have e : b' w = 0 := by simp only [b', hsw]; rfl
      have e0 : ∑ z ∈ G, ‖S.KE ω (posReg I σ (R + k) ⟨w, z⟩) (Em.emb _ (b' w))‖ ^ 2 = 0 := Finset.sum_eq_zero fun z _ => by rw [e, map_zero, map_zero, norm_zero]; norm_num
      exact e0.le.trans (mul_nonneg (zero_le_one.trans (ha1 k)) (qf_nonneg (selC_pos I s hfibp w) _))
    · have e : b' w = HT.map (E := fun _ : I.ι w => T.H) (F := fun _ => T.H) (pre T φ i) (b w) := by simp only [b', hsw]; rfl
      have e1 : selC I s fib w = atF i fib := by unfold selC; rw [hsw]; rfl
      have h5 := comp_sum Em hω (half_pos hm) hφ h01 (one_le_cst C₂ k) (hB k) i hfibp (fun G u => ?_) (b w) G
      · rw [e1]
        refine le_trans (le_of_eq ?_) (h5.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_cst C₂ k) ((hcard w hw).trans (Nat.le_succ _))) (qf_nonneg (atF_pos i hfibp) _)))
        exact Finset.sum_congr rfl fun z _ => by rw [e]; rfl
      · have h6 := hfib σ (R + k) hσ1 (add_le_add hR1 (by exact_mod_cast hk)) G (occ₁ T u)
        rw [qf_fibOp_occ] at h6
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) h6
        unfold pre; rw [Function.update_self]; rfl
  have hS2 : ∀ k : ℕ, ∑ x ∈ F', ‖S.KE ω (posReg I σ (R + k) x) (Em.emb _ (b' x.1))‖ ^ 2 ≤ a k * ‖b‖ ^ 2 := fun k => by
    refine sum_components (fun x : (posI I).W => ‖S.KE ω (posReg I σ (R + k) x) (Em.emb _ (b' x.1))‖ ^ 2) (fun x => sq_nonneg _) F' (fun w => ‖b w‖ ^ 2) (fun w => sq_nonneg _)
      (zero_le_one.trans (ha1 k)) (fam_norm_sq b) fun w hw G => ?_
    rcases hsw : s w with _ | i
    · have e : b' w = 0 := by simp only [b', hsw]; rfl
      have e0 : ∑ z ∈ G, ‖S.KE ω (posReg I σ (R + k) ⟨w, z⟩) (Em.emb _ (b' w))‖ ^ 2 = 0 := Finset.sum_eq_zero fun z _ => by rw [e, map_zero, map_zero, norm_zero]; norm_num
      exact e0.le.trans (mul_nonneg (zero_le_one.trans (ha1 k)) (sq_nonneg _))
    · have e : b' w = HT.map (E := fun _ : I.ι w => T.H) (F := fun _ => T.H) (pre T φ i) (b w) := by simp only [b', hsw]; rfl
      have h5 := comp_sum_norm Em hω (half_pos hm) hφ h01 (one_le_cst C₂ k) (hB k) i (b w) G
      refine le_trans (le_of_eq ?_) (h5.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_cst C₂ k) (Nat.succ_le_succ (hcard w hw))) (sq_nonneg _)))
      exact Finset.sum_congr rfl fun z _ => by rw [e]; rfl
  -- the bounds of the shells
  have hroot : ∀ k, Real.sqrt (a k) ≤ a k := fun k => Real.sqrt_le_iff.2 ⟨zero_le_one.trans (ha1 k), by nlinarith [ha1 k]⟩
  let B : ℕ → ℝ := fun k => a k * (if k ≤ M then Real.sqrt q else ‖b‖)
  have hBk : ∀ k : ℕ, Real.sqrt (∑ x ∈ F', ‖S.KE ω (posReg I σ (R + k) x) (Em.emb _ (b' x.1))‖ ^ 2) ≤ B k := fun k => by
    simp only [B]
    split_ifs with hk
    · refine (Real.sqrt_le_sqrt (hS1 k hk)).trans ?_
      rw [Real.sqrt_mul (zero_le_one.trans (ha1 k))]
      exact mul_le_mul_of_nonneg_right (hroot k) (Real.sqrt_nonneg _)
    · refine (Real.sqrt_le_sqrt (hS2 k)).trans ?_
      rw [Real.sqrt_mul (zero_le_one.trans (ha1 k)), Real.sqrt_sq (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hroot k) (norm_nonneg _)
  have hQ : ∀ K : ℕ, B 0 + ∑ k ∈ Finset.range K, Real.exp (-(c * Real.sqrt k)) * B (k + 1) ≤ (a 0 + ∑' k, θ k) * Real.sqrt q + ε * ‖b‖ := fun K => by
    have h5 : ∀ k ∈ Finset.range K, Real.exp (-(c * Real.sqrt k)) * B (k + 1) ≤ θ k * Real.sqrt q + (if k < M then 0 else θ k) * ‖b‖ := fun k _ => by
      simp only [B]
      by_cases hk : k < M
      · rw [ite_eq_left (show k + 1 ≤ M by omega), ite_eq_left hk, zero_mul, add_zero]
        exact le_of_eq (by simp only [θ]; ring)
      · rw [ite_eq_right (show ¬ k + 1 ≤ M by omega), ite_eq_right hk]
        have := mul_nonneg (hθ0 k) (Real.sqrt_nonneg q)
        have e : Real.exp (-(c * Real.sqrt k)) * (a (k + 1) * ‖b‖) = θ k * ‖b‖ := by simp only [θ]; ring
        rw [e]; linarith
    have h6 : B 0 = a 0 * Real.sqrt q := by simp only [B]; rw [ite_eq_left (Nat.zero_le M)]
    have h7 : ∑ k ∈ Finset.range K, θ k ≤ ∑' k, θ k := hθ.sum_le_tsum _ fun k _ => hθ0 k
    have h8 := (Finset.sum_le_sum h5)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h8
    have h9 := mul_le_mul_of_nonneg_right h7 (Real.sqrt_nonneg q)
    have h10 := mul_le_mul_of_nonneg_right (hM K) (norm_nonneg b)
    rw [h6, add_mul]
    linarith
  rw [hsum]
  refine (shells hV hc F' (fun x => b' x.1) B hBk hQ).trans (le_of_eq ?_)
  ring

end

end IsingCompleteness.FPair
