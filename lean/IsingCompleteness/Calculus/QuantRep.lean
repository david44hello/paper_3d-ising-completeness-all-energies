-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantGroup

/-!
# The representation of the Poincaré group on the space of the limit theory

`ScalingLimit` has translations and boosts in two directions only. An affine map of space-time that is a product of these acts on the vectors `φ(f) Ω` geometrically, and these vectors are total, so the operator of a group
element does not depend on the product. This gives the operators of the rotations, the group law and the strong continuity.
-/

@[expose] public section

namespace IsingCompleteness.Quant
open Set Metric Filter
open scoped ContDiff Topology SchwartzMap

variable {S : ScalingSequence} (T : ScalingLimit S)

/-- `A` is the operator of the affine map `g`: it is an isometry and acts on the smeared fields geometrically, `k` is the inverse of `g`. -/
def Rel (g : Af) (A : Bd T.H) : Prop :=
  Lor g ∧ ∃ k : Af, k * g = 1 ∧ g * k = 1 ∧ Lor k ∧ (∀ (n : ℕ) (f : 𝓢(Fin n → Vec3, ℂ)), ∃ f' : 𝓢(Fin n → Vec3, ℂ), (∀ x, f' x = f fun l => (k (x l, 1)).1) ∧ A (T.field n f) = T.field n f') ∧ ∀ x, ‖A x‖ = ‖x‖

variable {T}

theorem Rel.one : Rel T 1 1 := ⟨⟨fun _ => rfl, fun _ => rfl⟩, 1, one_mul 1, one_mul 1, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ f => ⟨f, fun _ => rfl, rfl⟩, fun _ => rfl⟩

theorem Rel.mul {g g' : Af} {A A' : Bd T.H} (h : Rel T g A) (h' : Rel T g' A') : Rel T (g * g') (A * A') := by
  obtain ⟨hL, k, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨hL', k', h1', h2', h3', h4', h5'⟩ := h'
  refine ⟨hL.mul hL', k' * k, ?_, ?_, h3'.mul h3, fun n f => ?_, fun x => (h5 _).trans (h5' x)⟩
  · rw [mul_assoc, ← mul_assoc k, h1, one_mul, h1']
  · rw [mul_assoc, ← mul_assoc g', h2', one_mul, h2]
  · obtain ⟨f₁, hf₁, e₁⟩ := h4' n f
    obtain ⟨f₂, hf₂, e₂⟩ := h4 n f₁
    refine ⟨f₂, fun x => ?_, ?_⟩
    · rw [hf₂, hf₁]
      congr 1
      funext l
      have : k (x l, 1) = ((k (x l, 1)).1, 1) := Prod.ext rfl (h3.aff _)
      change (k' ((k (x l, 1)).1, 1)).1 = (k' (k (x l, 1))).1
      rw [← this]
    · change A (A' _) = _
      rw [e₁, e₂]

theorem Rel.unique {g : Af} {A A' : Bd T.H} (h : Rel T g A) (h' : Rel T g A') : A = A' := by
  obtain ⟨-, k, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨-, k', h1', h2', h3', h4', h5'⟩ := h'
  have hk : k = k' := by
    calc k = k * (g * k') := by rw [h2', mul_one]
      _ = k' := by rw [← mul_assoc, h1, one_mul]
  subst hk
  refine ContinuousLinearMap.ext_on (s := ((⨆ n, LinearMap.range (T.field n).toLinearMap : Submodule ℂ T.H) : Set T.H)) ?_ fun x hx => ?_
  · rw [Submodule.span_eq]
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 T.field_dense
  · have hle : (⨆ n, LinearMap.range (T.field n).toLinearMap) ≤ LinearMap.eqLocus A.toLinearMap A'.toLinearMap := by
      refine iSup_le fun n => ?_
      rintro _ ⟨f, rfl⟩
      obtain ⟨f₁, hf₁, e₁⟩ := h4 n f
      obtain ⟨f₂, hf₂, e₂⟩ := h4' n f
      have : f₁ = f₂ := SchwartzMap.ext fun x => by rw [hf₁, hf₂]
      change A (T.field n f) = A' (T.field n f)
      rw [e₁, e₂, this]
    exact hle hx

theorem Rel.tr (a : Vec3) : Rel T (trA a) (T.U a) := by
  refine ⟨Lor.tr a, trA (-a), trA_neg a, by simpa using trA_neg (-a), Lor.tr _, fun n f => ?_, T.U_norm a⟩
  let f' : 𝓢(Fin n → Vec3, ℂ) := f.compSubConstCLM ℂ fun _ => a
  have hf' : ∀ x, f' x = f fun i => x i - a := fun x => rfl
  refine ⟨f', fun x => ?_, T.field_U a n f f' hf'⟩
  rw [hf']
  congr 1
  funext l
  simp only [trA_apply, one_mul]
  ext <;> simp [sub_eq_add_neg]

/-- The boost as a linear equivalence of space-time. -/
noncomputable def boE (i : Fin 2) (η : ℝ) : Vec3 ≃L[ℝ] Vec3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := boostMap i η
      invFun := boostMap i (-η)
      map_add' := fun x y => by
        have h := map_add (boA i η) (x, 0) (y, 0)
        rw [Prod.mk_add_mk, add_zero] at h
        exact congrArg Prod.fst h
      map_smul' := fun c x => by
        have h := map_smul (boA i η) c ((x, 0) : Q4)
        rw [Prod.smul_mk, smul_zero] at h
        exact congrArg Prod.fst h
      left_inv := fun x => congrArg Prod.fst (DFunLike.congr_fun (boA_neg i η) (x, 0))
      right_inv := fun x => congrArg Prod.fst (DFunLike.congr_fun (boA_neg' i η) (x, 0)) }

theorem Rel.bo (i : Fin 2) (η : ℝ) : Rel T (boA i η) (T.boost i η) := by
  refine ⟨Lor.bo i η, boA i (-η), boA_neg i η, boA_neg' i η, Lor.bo i _, fun n f => ?_, T.boost_norm i η⟩
  let f' : 𝓢(Fin n → Vec3, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.piCongrRight fun _ : Fin n => boE i (-η)) f
  have hf' : ∀ x, f' x = f fun l => boostMap i (-η) (x l) := fun x => rfl
  exact ⟨f', hf', T.field_boost i η n f f' hf'⟩

/-- The rotation as a product of boosts. -/
noncomputable def ro₄ (T : ScalingLimit S) (α β : ℝ) : Bd T.H :=
  T.boost 1 (-Real.arsinh (Real.sinh β * Real.cosh α)) * T.boost 0 (-Real.arsinh (Real.sinh α / √(1 + (Real.sinh β * Real.cosh α) ^ 2))) * T.boost 1 β * T.boost 0 α

theorem Rel.ro₄ {w α β : ℝ} (h : Real.sinh α * Real.tanh β = w) : Rel T (roA w) (ro₄ T α β) := by
  rw [roA_eq h]
  exact (((Rel.bo 1 _).mul (Rel.bo 0 _)).mul (Rel.bo 1 _)).mul (Rel.bo 0 _)

variable (T)

/-- The rapidity that is used for the rotation with the tangent `w`. -/
noncomputable def alp (w : ℝ) : ℝ := Real.arsinh (w / Real.tanh 1)

theorem sinh_alp (w : ℝ) : Real.sinh (alp w) * Real.tanh 1 = w := by
  have : Real.tanh 1 ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact (div_pos (Real.sinh_pos_iff.2 one_pos) (Real.cosh_pos 1)).ne'
  rw [alp, Real.sinh_arsinh, div_mul_cancel₀ _ this]

/-- The operator of a rotation. -/
noncomputable def oRo (w : ℝ) : Bd T.H := ro₄ T (alp w) 1

theorem Rel.ro (w : ℝ) : Rel T (roA w) (oRo T w) := Rel.ro₄ (sinh_alp w)

open Classical in
/-- The operator of an affine map. -/
noncomputable def ope (g : Af) : Bd T.H := if h : ∃ A, Rel T g A then h.choose else 0

/-- The affine maps that have an operator. -/
def HasOpe (g : Af) : Prop := ∃ A, Rel T g A

variable {T}

theorem rel_ope {g : Af} (h : HasOpe T g) : Rel T g (ope T g) := by
  rw [ope, dif_pos (show ∃ A, Rel T g A from h)]; exact Exists.choose_spec h

theorem Rel.eq {g : Af} {A : Bd T.H} (h : Rel T g A) : ope T g = A := (rel_ope ⟨A, h⟩).unique h

theorem HasOpe.mul {g g' : Af} (h : HasOpe T g) (h' : HasOpe T g') : HasOpe T (g * g') := ⟨_, (rel_ope h).mul (rel_ope h')⟩

theorem ope_mul {g g' : Af} (h : HasOpe T g) (h' : HasOpe T g') : ope T (g * g') = ope T g * ope T g' := ((rel_ope h).mul (rel_ope h')).eq

theorem ope_one : ope T 1 = 1 := Rel.one.eq

theorem norm_ope {g : Af} (h : HasOpe T g) (x : T.H) : ‖ope T g x‖ = ‖x‖ := (rel_ope h).2.choose_spec.2.2.2.2 x

theorem HasOpe.pow {g : Af} (h : HasOpe T g) (n : ℕ) : HasOpe T (g ^ n) := by
  induction n with
  | zero => exact ⟨1, by rw [pow_zero]; exact Rel.one⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

variable (T)

/-- The operator of the group element with the coordinates `ξ`, as a product. -/
noncomputable def oC (ξ : E₁) : Bd T.H := T.U ξ.1 * (T.boost 0 ξ.2.1 * (T.boost 1 ξ.2.2.1 * oRo T ξ.2.2.2))

theorem Rel.cA (ξ : E₁) : Rel T (cA ξ) (oC T ξ) := (Rel.tr _).mul ((Rel.bo 0 _).mul ((Rel.bo 1 _).mul (Rel.ro T _)))

variable {T}

theorem continuous_mul_apply {Θ X : Type} [TopologicalSpace Θ] [NormedAddCommGroup X] [NormedSpace ℂ X] {A B : Θ → Bd X} (hA : ∀ θ x, ‖A θ x‖ = ‖x‖) (hA' : ∀ x, Continuous fun θ => A θ x)
    (hB : ∀ x, Continuous fun θ => B θ x) (x : X) : Continuous fun θ => (A θ * B θ) x := continuous_apply₂ hA hA' (hB x)

theorem continuous_oRo (x : T.H) : Continuous fun w => oRo T w x := by
  have ha : Continuous alp := Real.continuous_arsinh.comp (continuous_id.div_const _)
  have h1 : Continuous fun w => -Real.arsinh (Real.sinh 1 * Real.cosh (alp w)) := (Real.continuous_arsinh.comp (continuous_const.mul (Real.continuous_cosh.comp ha))).neg
  have h2 : Continuous fun w => -Real.arsinh (Real.sinh (alp w) / √(1 + (Real.sinh 1 * Real.cosh (alp w)) ^ 2)) := by
    refine (Real.continuous_arsinh.comp ((Real.continuous_sinh.comp ha).div (Real.continuous_sqrt.comp (continuous_const.add ((continuous_const.mul (Real.continuous_cosh.comp ha)).pow 2)))
      fun w => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne')).neg
  have k0 : ∀ i (x : T.H) {f : ℝ → ℝ}, Continuous f → Continuous fun w => T.boost i (f w) x := fun i x f hf => (T.boost_cont i x).comp hf
  have n2 : ∀ w (x : T.H), ‖(T.boost 1 (-Real.arsinh (Real.sinh 1 * Real.cosh (alp w))) * T.boost 0 (-Real.arsinh (Real.sinh (alp w) / √(1 + (Real.sinh 1 * Real.cosh (alp w)) ^ 2)))) x‖ = ‖x‖ :=
    fun w x => (T.boost_norm _ _ _).trans (T.boost_norm _ _ _)
  have c2 := continuous_mul_apply (fun w x => T.boost_norm 1 _ x) (fun x => k0 1 x h1) fun x => k0 0 x h2
  have c3 := continuous_mul_apply n2 c2 fun x => (continuous_const : Continuous fun _ : ℝ => T.boost 1 1 x)
  have n3 : ∀ w (x : T.H), ‖(T.boost 1 (-Real.arsinh (Real.sinh 1 * Real.cosh (alp w))) * T.boost 0 (-Real.arsinh (Real.sinh (alp w) / √(1 + (Real.sinh 1 * Real.cosh (alp w)) ^ 2))) *
      T.boost 1 1) x‖ = ‖x‖ := fun w x => (n2 w (T.boost 1 1 x)).trans (T.boost_norm 1 1 x)
  exact continuous_mul_apply n3 c3 (fun x => k0 0 x ha) x

theorem continuous_oC (x : T.H) : Continuous fun ξ => oC T ξ x :=
  continuous_mul_apply (fun ξ x => T.U_norm _ x) (fun x => (T.U_cont x).comp continuous_fst)
    (fun x => continuous_mul_apply (fun ξ x => T.boost_norm 0 _ x) (fun x => (T.boost_cont 0 x).comp (continuous_fst.comp continuous_snd))
      (fun x => continuous_mul_apply (fun ξ x => T.boost_norm 1 _ x) (fun x => (T.boost_cont 1 x).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
        (fun x => (continuous_oRo x).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))) x) x) x

/-- **Strong continuity** of the representation. -/
theorem continuous_ope {Θ : Type} [TopologicalSpace Θ] {g : Θ → Af} (hg : Continuous g) (h : ∀ θ, HasOpe T (g θ)) (x : T.H) : Continuous fun θ => ope T (g θ) x := by
  refine continuous_iff_continuousAt.2 fun θ₀ => ?_
  obtain ⟨hL₀, k, h1, h2, h3, -, -⟩ := rel_ope (h θ₀)
  have hc : Tendsto (fun θ => k * g θ) (𝓝 θ₀) (𝓝 1) := by
    have h' : Tendsto (fun θ => k * g θ) (𝓝 θ₀) (𝓝 (k * g θ₀)) := (continuous_const.mul hg).tendsto θ₀
    rwa [h1] at h'
  have hn : ∀ᶠ θ in 𝓝 θ₀, Near (k * g θ) := hc.eventually_mem (isOpen_near.mem_nhds near_one)
  have he : ∀ᶠ θ in 𝓝 θ₀, ope T (g θ₀) (oC T (chA (k * g θ)) x) = ope T (g θ) x := by
    filter_upwards [hn] with θ hθ
    have hL := h3.mul (rel_ope (h θ)).1
    have e1 : g θ = g θ₀ * cA (chA (k * g θ)) := by rw [cA_chA hL hθ, ← mul_assoc, h2, one_mul]
    have e2 : ope T (g θ) = ope T (g θ₀) * oC T (chA (k * g θ)) := by
      conv_lhs => rw [e1]
      rw [ope_mul (h θ₀) ⟨_, Rel.cA T _⟩, (Rel.cA T _).eq]
    rw [e2]; rfl
  have hch : Tendsto (fun θ => chA (k * g θ)) (𝓝 θ₀) (𝓝 0) := by
    have : ContinuousAt chA 1 := (contDiffOn_chA.contDiffAt (isOpen_near.mem_nhds near_one)).continuousAt
    have h' := this.tendsto.comp hc
    rwa [chA_one] at h'
  have hlim : Tendsto (fun θ => ope T (g θ₀) (oC T (chA (k * g θ)) x)) (𝓝 θ₀) (𝓝 (ope T (g θ₀) (oC T 0 x))) :=
    ((ope T (g θ₀)).continuous.tendsto _).comp (((continuous_oC x).tendsto 0).comp hch)
  have h0 : oC T 0 = 1 := by rw [← (Rel.cA T 0).eq, cA_zero, ope_one]
  have hfin := hlim.congr' he
  rw [h0] at hfin
  exact hfin

/-! ### The scale and the base point -/

/-- The dilation by `L`. -/
noncomputable def diA (L : ℝ) : Af := LinearMap.toContinuousLinearMap
  { toFun := fun z => (L • z.1, z.2)
    map_add' := fun z z' => by ext <;> simp <;> ring
    map_smul' := fun c z => by ext <;> simp <;> ring }

theorem diA_apply (L : ℝ) (z : Q4) : diA L z = (L • z.1, z.2) := rfl

/-- A point of the plane as a point of space-time. -/
def pl (z : ℝ × ℝ) : Vec3 := (z.1, z.2, 0)

/-- The element in physical units and with the base point `z`. -/
noncomputable def cj (z : ℝ × ℝ) (L : ℝ) (g : Af) : Af := trA (pl z) * (diA L * g * diA L⁻¹) * trA (-pl z)

theorem diA_mul {L : ℝ} (hL : L ≠ 0) : diA L⁻¹ * diA L = 1 := by
  refine ContinuousLinearMap.ext fun z => ?_
  change diA L⁻¹ (diA L z) = z
  rw [diA_apply, diA_apply, smul_smul, inv_mul_cancel₀ hL, one_smul]

theorem diA_mul' {L : ℝ} (hL : L ≠ 0) : diA L * diA L⁻¹ = 1 := by simpa using diA_mul (inv_ne_zero hL)

theorem cj_mul (z : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) (g g' : Af) : cj z L (g * g') = cj z L g * cj z L g' := by
  unfold cj
  calc trA (pl z) * (diA L * (g * g') * diA L⁻¹) * trA (-pl z) = trA (pl z) * (diA L * g * 1 * g' * diA L⁻¹) * trA (-pl z) := by simp only [mul_one, mul_assoc]
    _ = trA (pl z) * (diA L * g * (diA L⁻¹ * (trA (-pl z) * trA (pl z)) * diA L) * g' * diA L⁻¹) * trA (-pl z) := by rw [trA_neg, mul_one (diA L⁻¹), diA_mul hL]
    _ = _ := by simp only [mul_assoc]

theorem cj_one (z : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) : cj z L 1 = 1 := by
  rw [cj, mul_one, diA_mul' hL, mul_one, trA_add, add_neg_cancel, trA_zero]

theorem cj_pow (z : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) (g : Af) (n : ℕ) : cj z L (g ^ n) = cj z L g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, cj_one z hL]
  | succ n ih => rw [pow_succ, pow_succ, cj_mul z hL, ih]

theorem di_tr {L : ℝ} (a : Vec3) : diA L * trA a = trA (L • a) * diA L := by
  refine ContinuousLinearMap.ext fun z => ?_
  change diA L (trA a z) = trA (L • a) (diA L z)
  ext <;> simp [diA_apply, trA_apply] <;> ring

theorem di_bo {L : ℝ} (i : Fin 2) (η : ℝ) : diA L * boA i η = boA i η * diA L := by
  refine ContinuousLinearMap.ext fun z => ?_
  change diA L (boA i η z) = boA i η (diA L z)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · ext <;> simp [diA_apply, boA_apply, bo0] <;> ring
  · ext <;> simp [diA_apply, boA_apply, bo1] <;> ring

theorem di_ro {L : ℝ} (w : ℝ) : diA L * roA w = roA w * diA L := by
  refine ContinuousLinearMap.ext fun z => ?_
  change diA L (roA w z) = roA w (diA L z)
  ext <;> simp [diA_apply, roA_apply] <;> ring

/-- **The motions of the six generators as products**: translation by `L a`, boosts with the rapidities `x`, `y`, and the rotation with the tangent `w`, all about the base point `z`. -/
theorem cj_cA (z : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) (ξ : E₁) :
    cj z L (cA ξ) = trA (pl z) * cA (L • ξ.1, ξ.2) * trA (-pl z) := by
  have h : diA L * cA ξ = cA (L • ξ.1, ξ.2) * diA L := by
    unfold cA
    calc diA L * (trA ξ.1 * (boA 0 ξ.2.1 * (boA 1 ξ.2.2.1 * roA ξ.2.2.2))) = (diA L * trA ξ.1) * (boA 0 ξ.2.1 * (boA 1 ξ.2.2.1 * roA ξ.2.2.2)) := by simp only [mul_assoc]
      _ = trA (L • ξ.1) * (diA L * boA 0 ξ.2.1) * (boA 1 ξ.2.2.1 * roA ξ.2.2.2) := by rw [di_tr]; simp only [mul_assoc]
      _ = trA (L • ξ.1) * boA 0 ξ.2.1 * (diA L * boA 1 ξ.2.2.1) * roA ξ.2.2.2 := by rw [di_bo]; simp only [mul_assoc]
      _ = trA (L • ξ.1) * boA 0 ξ.2.1 * boA 1 ξ.2.2.1 * (diA L * roA ξ.2.2.2) := by rw [di_bo]; simp only [mul_assoc]
      _ = _ := by rw [di_ro]; simp only [mul_assoc]
  rw [cj, h, mul_assoc (cA _), diA_mul' hL, mul_one]

theorem hasOpe_cj_cA (T : ScalingLimit S) (z : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) (ξ : E₁) : HasOpe T (cj z L (cA ξ)) := by
  rw [cj_cA z hL]
  exact (HasOpe.mul ⟨_, Rel.tr _⟩ ⟨_, Rel.cA T _⟩).mul ⟨_, Rel.tr _⟩

theorem hasOpe_cj_exA (T : ScalingLimit S) (z : ℝ × ℝ) {L : ℝ} (hL : L ≠ 0) (v : V₁) : HasOpe T (cj z L (exA v)) := by
  have hr := poincare.r_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / poincare.r)
  have hn0 : 0 < (n : ℝ) := (div_nonneg (norm_nonneg v) hr.le).trans_lt hn
  have h1 : (n : ℝ)⁻¹ • v ∈ ball (0 : V₁) poincare.r := by
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ hn0]
    rwa [div_lt_iff₀ hr] at hn
  have h2 : v = n • ((n : ℝ)⁻¹ • v) := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
  rw [h2, exA_nsmul, cj_pow z hL, ← near_ex h1]
  exact (hasOpe_cj_cA T z hL _).pow n

theorem continuous_cj (z : ℝ × ℝ) (L : ℝ) : Continuous (cj z L) := by unfold cj; fun_prop

/-- **The representation of the local group on one factor**, at the scale `L` and with the base point `z`. -/
noncomputable def rep₁ (T : ScalingLimit S) (z : ℝ × ℝ) (L : ℝ) (hL : L ≠ 0) : LocRep poincare L⁻¹ T.H where
  R ξ := ope T (cj z L (cA ξ))
  G v := ope T (cj z L (exA (L⁻¹ • v)))
  norm_R ξ x := norm_ope (hasOpe_cj_cA T z hL ξ) x
  norm_G v x := norm_ope (hasOpe_cj_exA T z hL _) x
  cont_R x := continuous_ope ((continuous_cj z L).comp contDiff_cA.continuous) (hasOpe_cj_cA T z hL) x
  cont_G x := continuous_ope ((continuous_cj z L).comp (contDiff_exA.continuous.comp (continuous_const_smul L⁻¹))) (fun v => hasOpe_cj_exA T z hL _) x
  R_zero := by rw [cA_zero, cj_one z hL, ope_one]
  R_mul ξ hξ ζ hζ := by rw [near_mul hξ hζ, cj_mul z hL, ope_mul (hasOpe_cj_cA T z hL ξ) (hasOpe_cj_cA T z hL ζ)]
  G_eq v hv := by rw [near_ex hv]
  G_neg v := by
    rw [← ope_mul (hasOpe_cj_exA T z hL _) (hasOpe_cj_exA T z hL _), ← cj_mul z hL, smul_neg, exA_neg, cj_one z hL, ope_one]

end IsingCompleteness.Quant
