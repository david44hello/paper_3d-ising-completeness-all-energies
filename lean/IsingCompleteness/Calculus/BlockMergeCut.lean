-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantSpec
public import IsingCompleteness.Calculus.QuantBridge

/-!
# The cutoff of the energies and momenta, and first differences of translations

`gE` is the density of a smooth function `chiE` of all energies and momenta that is one on the spectrum of the occupied states of bounded energy and zero outside of a slightly larger set. The operator of `gE` is the identity on such states, without an error. So translations by
`b` change them by at most `C |b|`.
-/

@[expose] public section

namespace IsingCompleteness.Merge
open scoped BigOperators InnerProductSpace SchwartzMap FourierTransform ContDiff Topology
open MeasureTheory Filter Quant

/-! ### The function -/

/-- The space of the energies and momenta of `n` clusters. -/
abbrev EP (n : ℕ) : Type := EuclideanSpace ℝ (Fin n × Fin 3)

/-- The cutoff of the energies and momenta. -/
noncomputable def chiE (n : ℕ) (m Y : ℝ) (x : EP n) : ℝ :=
  (∏ i, (Real.smoothTransition ((x (i, 0) - 9 / 10 * m) / (m / 10)) * Real.smoothTransition ((6 / 5 * x (i, 0) ^ 2 - (x (i, 1) ^ 2 + x (i, 2) ^ 2)) / (m ^ 2 / 10)))) *
    Real.smoothTransition ((111 / 100 * Y - ∑ i, x (i, 0)) / (Y / 100))

theorem chiE_smooth (n : ℕ) (m Y : ℝ) : ContDiff ℝ ∞ (chiE n m Y) := by
  have hc : ∀ q : Fin n × Fin 3, ContDiff ℝ ∞ fun x : EP n => x q := fun q => (EuclideanSpace.proj (𝕜 := ℝ) q).contDiff
  unfold chiE
  refine ContDiff.mul (contDiff_prod fun i _ => ContDiff.mul (Real.smoothTransition.contDiff.comp ?_) (Real.smoothTransition.contDiff.comp ?_)) (Real.smoothTransition.contDiff.comp ?_)
  · exact ((hc _).sub contDiff_const).div_const _
  · exact ((contDiff_const.mul ((hc _).pow 2)).sub (((hc _).pow 2).add ((hc _).pow 2))).div_const _
  · exact (contDiff_const.sub (ContDiff.sum fun i _ => hc (i, 0))).div_const _

theorem chiE_one {n : ℕ} {m Y : ℝ} (hm : 0 < m) (hY : 0 < Y) {x : EP n} (h1 : ∀ i, m ≤ x (i, 0) ∧ x (i, 1) ^ 2 + x (i, 2) ^ 2 ≤ x (i, 0) ^ 2) (h2 : ∑ i, x (i, 0) ≤ 11 / 10 * Y) : chiE n m Y x = 1 := by
  unfold chiE
  rw [Finset.prod_eq_one fun i _ => ?_, one_mul]
  · refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by positivity)]; linarith
  · obtain ⟨h3, h4⟩ := h1 i
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
    · rw [le_div_iff₀ (by positivity)]
      have : m ^ 2 ≤ x (i, 0) ^ 2 := pow_le_pow_left₀ hm.le h3 2
      nlinarith
    · rw [le_div_iff₀ (by positivity)]; linarith

/-- The closed set outside of which the cutoff vanishes. -/
def setE (n : ℕ) (m Y : ℝ) : Set (EP n) := {x | (∀ i, 9 / 10 * m ≤ x (i, 0) ∧ x (i, 1) ^ 2 + x (i, 2) ^ 2 ≤ 6 / 5 * x (i, 0) ^ 2) ∧ ∑ i, x (i, 0) ≤ 111 / 100 * Y}

theorem chiE_supp {n : ℕ} {m Y : ℝ} (hm : 0 < m) (hY : 0 < Y) {x : EP n} (h : chiE n m Y x ≠ 0) : x ∈ setE n m Y := by
  unfold chiE at h
  have h1 := left_ne_zero_of_mul h
  have h2 := right_ne_zero_of_mul h
  rw [Finset.prod_ne_zero_iff] at h1
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · by_contra hc
    push Not at hc
    exact left_ne_zero_of_mul (h1 i (Finset.mem_univ i)) (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  · by_contra hc
    push Not at hc
    exact right_ne_zero_of_mul (h1 i (Finset.mem_univ i)) (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  · by_contra hc
    push Not at hc
    exact h2 (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))

theorem setE_closed (n : ℕ) (m Y : ℝ) : IsClosed (setE n m Y) := by
  have hc : ∀ q : Fin n × Fin 3, Continuous fun x : EP n => x q := fun q => (EuclideanSpace.proj (𝕜 := ℝ) q).continuous
  have h1 : setE n m Y = (⋂ i, ({x : EP n | 9 / 10 * m ≤ x (i, 0)} ∩ {x | x (i, 1) ^ 2 + x (i, 2) ^ 2 ≤ 6 / 5 * x (i, 0) ^ 2})) ∩ {x | ∑ i, x (i, 0) ≤ 111 / 100 * Y} := by
    ext x; simp [setE, Set.mem_iInter]
  rw [h1]
  refine IsClosed.inter (isClosed_iInter fun i => (isClosed_le continuous_const (hc _)).inter (isClosed_le (((hc _).pow 2).add ((hc _).pow 2)) (continuous_const.mul ((hc _).pow 2)))) ?_
  exact isClosed_le (continuous_finsetSum _ fun i _ => hc _) continuous_const

theorem setE_bound {n : ℕ} {m Y : ℝ} (hm : 0 < m) {x : EP n} (h : x ∈ setE n m Y) (q : Fin n × Fin 3) : |x q| ≤ 2 * Y := by
  obtain ⟨h1, h2⟩ := h
  have h0 : ∀ i, 0 < x (i, 0) := fun i => by linarith [(h1 i).1]
  obtain ⟨i, k⟩ := q
  have h3 : x (i, 0) ≤ 111 / 100 * Y := (Finset.single_le_sum (f := fun i => x (i, 0)) (fun j _ => (h0 j).le) (Finset.mem_univ i)).trans h2
  have h4 := h0 i
  have h5 := (h1 i).2
  have hY : 0 < Y := by linarith
  fin_cases k
  · change |x (i, 0)| ≤ _
    rw [abs_of_pos h4]; linarith
  · change |x (i, 1)| ≤ _
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (x (i, 2))]
  · change |x (i, 2)| ≤ _
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    nlinarith [sq_nonneg (x (i, 1))]

theorem chiE_compact {n : ℕ} {m Y : ℝ} (hm : 0 < m) (hY : 0 < Y) : HasCompactSupport fun x => ((chiE n m Y x : ℝ) : ℂ) := by
  let e : EP n ≃ₜ (Fin n × Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin n × Fin 3) ℝ).toHomeomorph
  have hK : IsCompact (e ⁻¹' (Set.pi Set.univ fun _ => Set.Icc (-(2 * Y)) (2 * Y))) := e.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_Icc)
  refine HasCompactSupport.intro hK fun x hx => ?_
  by_contra h
  refine hx fun q _ => ?_
  exact abs_le.1 (setE_bound hm (chiE_supp hm hY fun h0 => h (by rw [h0]; simp)) q)

theorem chiE_smoothC (n : ℕ) (m Y : ℝ) : ContDiff ℝ ∞ fun x : EP n => ((chiE n m Y x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (chiE_smooth n m Y)

/-- The cutoff as a Schwartz function. -/
noncomputable def chiS (n : ℕ) {m Y : ℝ} (hm : 0 < m) (hY : 0 < Y) : 𝓢(EP n, ℂ) := (chiE_compact (n := n) hm hY).toSchwartzMap (chiE_smoothC n m Y)

/-- The density of the cutoff. -/
noncomputable def gE (n : ℕ) {m Y : ℝ} (hm : 0 < m) (hY : 0 < Y) : 𝓢(EP n, ℂ) := 𝓕 (chiS n hm hY)

/-- The parameters of the translations. -/
noncomputable def etaE (n : ℕ) : EP n →L[ℝ] Quant.Par n := LinearMap.toContinuousLinearMap
  { toFun := fun y => WithLp.toLp 2 fun q => 2 * Real.pi * ![y (q.1, 0), y (q.1, 1), y (q.1, 2), 0, 0] q.2
    map_add' := fun y y' => by
      refine PiLp.ext fun q => ?_
      obtain ⟨i, k⟩ := q
      fin_cases k <;> simp <;> ring
    map_smul' := fun c y => by
      refine PiLp.ext fun q => ?_
      obtain ⟨i, k⟩ := q
      fin_cases k <;> simp <;> ring }

theorem etaE_apply {n : ℕ} (y : EP n) (i : Fin n) (k : Fin 5) : etaE n y (i, k) = 2 * Real.pi * ![y (i, 0), y (i, 1), y (i, 2), 0, 0] k := rfl

/-- The energies and momenta of a point. -/
noncomputable def piE (n : ℕ) : Quant.Par n →L[ℝ] EP n := LinearMap.toContinuousLinearMap
  { toFun := fun l => WithLp.toLp 2 fun q => l (q.1, Fin.castLE (by norm_num) q.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem piE_apply {n : ℕ} (l : Quant.Par n) (i : Fin n) (k : Fin 3) : piE n l (i, k) = l (i, Fin.castLE (by norm_num) k) := rfl

theorem inner_etaE {n : ℕ} (l : Quant.Par n) (y : EP n) : ⟪l, etaE n y⟫_ℝ = ⟪piE n l, (2 * Real.pi) • y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, etaE_apply, piE_apply]
  simp

/-- The symbol of the density is the cutoff. -/
theorem symE {n : ℕ} {m Y : ℝ} (hm : 0 < m) (hY : 0 < Y) (l : Quant.Par n) : ∫ y, gE n hm hY y * Complex.exp (Complex.I * (⟪l, etaE n y⟫_ℝ : ℝ)) = (chiE n m Y (piE n l) : ℂ) := by
  have h1 := Dat.sym_ofS (chiS n hm hY) (piE n l)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h1
  change gE n hm hY y * Complex.exp (Complex.I * ((⟪l, etaE n y⟫_ℝ : ℝ) : ℂ)) = Complex.exp (Complex.I * ((⟪piE n l, (2 * Real.pi) • y⟫_ℝ : ℝ) : ℂ)) • gE n hm hY y
  rw [inner_etaE, smul_eq_mul, mul_comm]

/-! ### The operator -/

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- The representation on the vectors of `n` clusters. -/
noncomputable abbrev Gam (T : ScalingLimit S) {n : ℕ} (y : Fin n → Plane) (L : ℝ) (hL : L ≠ 0) : LocRep (qGroup n) L⁻¹ (T.HH (Fin n)) := tRep T (Equiv.refl (Fin n)) y L hL

/-- **The cutoff acts as the identity.** -/
theorem cutE_id {n : ℕ} (y : Fin n → Plane) (L : ℝ) (hL : L ≠ 0) {Y Yb : ℝ} (hY : 0 < Y) (hYb : Yb < 11 / 10 * Y) {u : T.HH (Fin n)} (ho : T.Occupied u) (hE : EnergiesIn (T.stepH (Fin n)) (Set.Iic Yb) u) :
    (Dat.ofLin (T.HH (Fin n)) (gE n T.m_pos hY) (etaE n)).op (Gam T y L hL) u = u := by
  set v : Fml Unit (T.HH (Fin n)) := WithLp.toLp 2 fun _ => u with hv
  have h1 := op_cutoff_eq (T := T) (Equiv.refl (Fin n)) y L hL (W := Unit) (gE n T.m_pos hY) (etaE n) (fun b i => by simp [etaE_apply]) hYb (fun l h2 h3 => by
    rw [symE, chiE_one T.m_pos hY (fun i => ?_) h3, Complex.ofReal_one]
    · obtain ⟨a1, a2, a3⟩ := h2 i
      change T.m ≤ l (i, 0) ∧ l (i, 1) ^ 2 + l (i, 2) ^ 2 ≤ l (i, 0) ^ 2
      refine ⟨a3.trans (Real.sqrt_le_iff.2 ⟨a1, by nlinarith [sq_nonneg (l (i, 1)), sq_nonneg (l (i, 2))]⟩), a2⟩) v (fun _ => ho) (fun _ => hE)
  have h2 := congrArg (fun x : Fml Unit (T.HH (Fin n)) => x ()) h1
  refine Eq.trans ?_ h2
  let ev : Fml Unit (T.HH (Fin n)) →L[ℂ] T.HH (Fin n) := PiLp.proj 2 (fun _ : Unit => T.HH (Fin n)) ()
  have hint := (Dat.ofLin (Fml Unit (T.HH (Fin n))) (gE n T.m_pos hY) (etaE n)).int_app ((qRep T (Equiv.refl (Fin n)) y L hL Unit).cont_G v) (C := ‖v‖) (n := 0) fun a => by
    simp [(qRep T (Equiv.refl (Fin n)) y L hL Unit).norm_G]
  have h3 := ev.integral_comp_comm hint
  exact h3

/-- The motions of the cutoff are translations. -/
theorem G_etaE {n : ℕ} (y : Fin n → Plane) (L : ℝ) (hL : L ≠ 0) (b : EP n) (x : T.HH (Fin n)) :
    (Gam T y L hL).G (etaE n b) x = HT.map (fun i => T.U (2 * Real.pi * -b (i, 1), 2 * Real.pi * -b (i, 2), 2 * Real.pi * b (i, 0))) x := by
  change HT.map (fun i => (rep₁ T (y i) L hL).G (prj n (etaE n b) i)) x = _
  congr 2
  funext i
  rw [rep₁_tr (y i) hL (by simp [prj_apply, etaE_apply]) (by simp [prj_apply, etaE_apply])]
  congr 1
  ext <;> simp [prj_apply, etaE_apply]

theorem G_etaE_add {n : ℕ} (y : Fin n → Plane) (L : ℝ) (hL : L ≠ 0) (a b : EP n) (x : T.HH (Fin n)) :
    (Gam T y L hL).G (etaE n a) ((Gam T y L hL).G (etaE n b) x) = (Gam T y L hL).G (etaE n (a + b)) x := by
  rw [G_etaE, G_etaE, G_etaE, ← ContinuousLinearMap.comp_apply, HT.map_comp]
  congr 2
  funext i
  refine ContinuousLinearMap.ext fun z => ?_
  rw [ContinuousLinearMap.comp_apply, ← T.U_add]
  congr 2
  ext <;> simp <;> ring

end

/-! ### Schwartz functions are Lipschitz in the mean -/

theorem schwartz_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] (g : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : E, ∫ x, ‖g (x - b) - g x‖ ≤ C * ‖b‖ := by
  set k : ℕ := Module.finrank ℝ E + 1 with hk
  set M : ℝ := 2 ^ k * (Finset.Iic (k, 1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g with hM
  have hM1 : ∀ x, (1 + ‖x‖) ^ k * ‖fderiv ℝ g x‖ ≤ M := fun x => by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 1)) (k := k) (n := 1) le_rfl le_rfl g x
    rwa [norm_iteratedFDeriv_one] at this
  have hM0 : 0 ≤ M := (by positivity : 0 ≤ (1 + ‖(0 : E)‖) ^ k * ‖fderiv ℝ g 0‖).trans (hM1 0)
  have hi : Integrable fun x : E => (1 + ‖x‖) ^ (-(k : ℝ)) := integrable_one_add_norm (by rw [hk]; push_cast; linarith)
  have hgi : Integrable fun x => ‖g x‖ := g.integrable.norm
  refine ⟨2 ^ k * M * (∫ x : E, (1 + ‖x‖) ^ (-(k : ℝ))) + 2 * ∫ x, ‖g x‖, by positivity, fun b => ?_⟩
  have hI1 : 0 ≤ ∫ x : E, (1 + ‖x‖) ^ (-(k : ℝ)) := integral_nonneg fun _ => by positivity
  have hI2 : 0 ≤ ∫ x, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
  have hdi : Integrable fun x => ‖g (x - b) - g x‖ := ((g.integrable.comp_sub_right b).sub g.integrable).norm
  by_cases hb : ‖b‖ ≤ 1
  · have h1 : ∀ x, ‖g (x - b) - g x‖ ≤ 2 ^ k * M * ‖b‖ * (1 + ‖x‖) ^ (-(k : ℝ)) := fun x => by
      have h2 : ∀ z ∈ Metric.closedBall x 1, ‖fderiv ℝ g z‖ ≤ 2 ^ k * M * (1 + ‖x‖) ^ (-(k : ℝ)) := fun z hz => by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have h3 : 1 + ‖x‖ ≤ 2 * (1 + ‖z‖) := by
          have : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by rw [norm_sub_rev]; have := norm_add_le z (x - z); simpa using this
          linarith [norm_nonneg z]
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        calc ‖fderiv ℝ g z‖ * (1 + ‖x‖) ^ k ≤ ‖fderiv ℝ g z‖ * (2 * (1 + ‖z‖)) ^ k := by gcongr
          _ = 2 ^ k * ((1 + ‖z‖) ^ k * ‖fderiv ℝ g z‖) := by rw [mul_pow]; ring
          _ ≤ _ := by gcongr; exact hM1 z
      have h4 := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (fun z _ => g.differentiableAt) h2 (Metric.mem_closedBall_self zero_le_one)
        (show x - b ∈ Metric.closedBall x 1 by rw [Metric.mem_closedBall, dist_eq_norm]; simpa using hb)
      refine h4.trans (le_of_eq ?_)
      rw [sub_sub_cancel_left, norm_neg]; ring
    calc ∫ x, ‖g (x - b) - g x‖ ≤ ∫ x, 2 ^ k * M * ‖b‖ * (1 + ‖x‖) ^ (-(k : ℝ)) := integral_mono hdi (hi.const_mul _) h1
      _ = 2 ^ k * M * (∫ x : E, (1 + ‖x‖) ^ (-(k : ℝ))) * ‖b‖ := by rw [integral_const_mul]; ring
      _ ≤ _ := by gcongr; linarith
  · push Not at hb
    have h1 : ∫ x, ‖g (x - b) - g x‖ ≤ ∫ x, (‖g (x - b)‖ + ‖g x‖) := integral_mono hdi ((g.integrable.comp_sub_right b).norm.add hgi) fun x => norm_sub_le _ _
    have h2 : ∫ x, ‖g (x - b)‖ = ∫ x, ‖g x‖ := integral_sub_right_eq_self (fun x => ‖g x‖) b
    rw [integral_add (g.integrable.comp_sub_right b).norm hgi, h2] at h1
    have h3 : 0 ≤ 2 ^ k * M * ∫ x : E, (1 + ‖x‖) ^ (-(k : ℝ)) := by positivity
    nlinarith

section
variable {S : ScalingSequence} {T : ScalingLimit S}

/-- **First differences of translations.** -/
theorem trans_first (n : ℕ) {m Y : ℝ} (hm : 0 < m) (hY : 0 < Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : ScalingSequence) (T : ScalingLimit S) (_ : m = T.m) (Yb : ℝ) (u : T.HH (Fin n)) (a : Fin n → Vec3) (h : ℝ), Yb < 11 / 10 * Y → (∀ i, ‖a i‖ ≤ h) → T.Occupied u →
    EnergiesIn (T.stepH (Fin n)) (Set.Iic Yb) u → ‖HT.map (fun i => T.U (a i)) u - u‖ ≤ C * h * ‖u‖ := by
  obtain ⟨C, hC, hlip⟩ := schwartz_lip (gE n hm hY)
  refine ⟨C * (3 * n), by positivity, fun S T hmT Yb u a h hYb ha ho hE => ?_⟩
  subst hmT
  set Γ := Gam T (0 : Fin n → Plane) 1 one_ne_zero with hΓ
  set g := gE n T.m_pos hY with hg
  let b : EP n := WithLp.toLp 2 fun q => (2 * Real.pi)⁻¹ * ![(a q.1).2.2, -(a q.1).1, -(a q.1).2.1] q.2
  have hb : ∀ i k, b (i, k) = (2 * Real.pi)⁻¹ * ![(a i).2.2, -(a i).1, -(a i).2.1] k := fun i k => rfl
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hUb : ∀ x, HT.map (fun i => T.U (a i)) x = Γ.G (etaE n b) x := fun x => by
    rw [hΓ, G_etaE]
    congr 2
    funext i
    congr 1
    ext <;> simp [hb] <;> field_simp
  have hbn : ‖b‖ ≤ 3 * n * h := by
    have h1 : b = ∑ q, EuclideanSpace.single q (b q) := by
      refine PiLp.ext fun q => ?_
      simp [Finset.sum_apply]
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ q : Fin n × Fin 3, ‖EuclideanSpace.single q (b q)‖ ≤ h := fun q => by
      obtain ⟨i, k⟩ := q
      rw [PiLp.norm_single, hb, norm_mul]
      have h3 : ‖(2 * Real.pi)⁻¹‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      have h4 := ha i
      have h5 : ‖(![(a i).2.2, -(a i).1, -(a i).2.1] : Fin 3 → ℝ) k‖ ≤ h := by
        have e1 := norm_fst_le (a i)
        have e2 := norm_snd_le (a i)
        have e3 := norm_fst_le (a i).2
        have e4 := norm_snd_le (a i).2
        fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, norm_neg] <;> linarith
      calc _ ≤ 1 * h := mul_le_mul h3 h5 (norm_nonneg _) zero_le_one
        _ = h := one_mul h
    refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => h2 q).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hid := cutE_id (0 : Fin n → Plane) 1 one_ne_zero hY hYb ho hE
  rw [Dat.op_ofLin] at hid
  have hint : Integrable fun y => g y • Γ.G (etaE n y) u := by
    refine (g.integrable.norm.mul_const ‖u‖).mono' (g.continuous.smul ((Γ.cont_G u).comp (etaE n).continuous)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Γ.norm_G]
  have e1 : HT.map (fun i => T.U (a i)) u = ∫ y, g (y - b) • Γ.G (etaE n y) u := by
    conv_lhs => rw [← hid]
    rw [← ContinuousLinearMap.integral_comp_comm _ hint, ← integral_sub_right_eq_self (fun y => (HT.map fun i => T.U (a i)) (g y • Γ.G (etaE n y) u)) b]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [map_smul, hUb, hΓ, G_etaE_add, add_sub_cancel]
  have hint' : Integrable fun y => g (y - b) • Γ.G (etaE n y) u := by
    refine ((g.integrable.comp_sub_right b).norm.mul_const ‖u‖).mono' ((g.continuous.comp (continuous_id.sub continuous_const)).smul ((Γ.cont_G u).comp (etaE n).continuous)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Γ.norm_G]
  have e2 : HT.map (fun i => T.U (a i)) u - u = ∫ y, (g (y - b) - g y) • Γ.G (etaE n y) u := by
    rw [e1]
    conv_lhs => rw [← hid]
    simp only [sub_smul]
    rw [integral_sub hint' hint, hid]
  rw [e2]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_smul, Γ.norm_G]
  rw [integral_mul_const]
  refine mul_le_mul_of_nonneg_right ((hlip b).trans ?_) (norm_nonneg _)
  calc C * ‖b‖ ≤ C * (3 * n * h) := mul_le_mul_of_nonneg_left hbn hC
    _ = _ := by ring

end

end IsingCompleteness.Merge
