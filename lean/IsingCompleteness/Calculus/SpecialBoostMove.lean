-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.SpecialBoostSmooth
public import IsingCompleteness.Calculus.QuantBridge

/-!
# The motions of the six generators in small cells

A small motion about the origin, with the parameter `ξ / L`, is a product of ten translations and boosts about the centre `z` of a cell. The translations are at most `C ‖ξ‖` if `|z| ≤ C L`, and the rapidities are at most `2 √(‖ξ‖ / L)`: a rotation about `z` is a
product of four such boosts. In a cell of side `L^{2/5}` these boosts move the points by less than one. So the motions map localized vectors to localized vectors, and the first differences are small.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter Quant

/-! ### One factor -/

section factor
variable {S : ScalingSequence} {T : ScalingLimit S}

theorem abs_cosh_sub_one_le {η : ℝ} (h : |η| ≤ 1) : |Real.cosh η - 1| ≤ 2 * |η| := by
  have h1 := Real.abs_exp_sub_one_le h
  have h2 := Real.abs_exp_sub_one_le (x := -η) (by rwa [abs_neg])
  rw [abs_neg] at h2
  rw [Real.cosh_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_sinh_le_two {η : ℝ} (h : |η| ≤ 1) : |Real.sinh η| ≤ 2 * |η| := by
  have h1 := Real.abs_exp_sub_one_le h
  have h2 := Real.abs_exp_sub_one_le (x := -η) (by rwa [abs_neg])
  rw [abs_neg] at h2
  rw [Real.sinh_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- How far a boost about the origin moves the point `z`. -/
noncomputable def dispB (i : Fin 2) (η : ℝ) (z : Plane) : Vec3 := boostMap i η (pl z) - pl z

theorem norm_vec3_le {a : Vec3} {c : ℝ} (h1 : |a.1| ≤ c) (h2 : |a.2.1| ≤ c) (h3 : |a.2.2| ≤ c) : ‖a‖ ≤ c := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le h1 (max_le h2 h3)

theorem dispB_le (i : Fin 2) {η : ℝ} (h : |η| ≤ 1) (z : Plane) : ‖dispB i η z‖ ≤ 2 * |η| * ‖z‖ := by
  have hz1 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have hz2 : |z.2| ≤ ‖z‖ := norm_snd_le z
  have h1 := abs_cosh_sub_one_le h
  have h2 := abs_sinh_le_two h
  have h0 : 0 ≤ 2 * |η| * ‖z‖ := by positivity
  have key : ∀ x y : ℝ, |x| ≤ 2 * |η| → |y| ≤ ‖z‖ → |x * y| ≤ 2 * |η| * ‖z‖ := fun x y hx hy => by rw [abs_mul]; gcongr
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · refine norm_vec3_le ?_ ?_ ?_
    · have e : (dispB 0 η z).1 = (Real.cosh η - 1) * z.1 := by simp [dispB, bo0, pl]; ring
      rw [e]; exact key _ _ h1 hz1
    · have e : (dispB 0 η z).2.1 = 0 := by simp [dispB, bo0, pl]
      rw [e, abs_zero]; exact h0
    · have e : (dispB 0 η z).2.2 = Real.sinh η * z.1 := by simp [dispB, bo0, pl]
      rw [e]; exact key _ _ h2 hz1
  · refine norm_vec3_le ?_ ?_ ?_
    · have e : (dispB 1 η z).1 = 0 := by simp [dispB, bo1, pl]
      rw [e, abs_zero]; exact h0
    · have e : (dispB 1 η z).2.1 = (Real.cosh η - 1) * z.2 := by simp [dispB, bo1, pl]; ring
      rw [e]; exact key _ _ h1 hz2
    · have e : (dispB 1 η z).2.2 = Real.sinh η * z.2 := by simp [dispB, bo1, pl]
      rw [e]; exact key _ _ h2 hz2

theorem cbst_eq (j : Fin 2) (z : Plane) (η : ℝ) : cbst T j z η = T.U (pl z) * T.boost j η * T.U (-pl z) := by
  have : -pl z = (-z.1, -z.2, 0) := by ext <;> simp [pl]
  rw [this]; rfl

/-- A boost about the origin is a boost about `z` and a translation. -/
theorem boost_move (i : Fin 2) (η : ℝ) (z : Plane) : T.boost i η = T.U (dispB i η z) * cbst T i z η := by
  have h1 : Rel T (trA (dispB i η z) * (trA (pl z) * boA i η * trA (-pl z))) (T.U (dispB i η z) * (T.U (pl z) * T.boost i η * T.U (-pl z))) :=
    (Rel.tr _).mul (((Rel.tr _).mul (Rel.bo i η)).mul (Rel.tr _))
  have e : trA (dispB i η z) * (trA (pl z) * boA i η * trA (-pl z)) = boA i η := by
    refine ContinuousLinearMap.ext fun y => ?_
    change trA (dispB i η z) (trA (pl z) (boA i η (trA (-pl z) y))) = _
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · ext <;> simp [trA_apply, boA_apply, dispB, bo0, pl] <;> ring
    · ext <;> simp [trA_apply, boA_apply, dispB, bo1, pl] <;> ring
  rw [e] at h1
  rw [cbst_eq]
  exact (Rel.bo i η).unique h1

/-- How far a rotation about the origin moves the point `z`. -/
noncomputable def dispR (w : ℝ) (z : Plane) : Vec3 := (roA w (pl z, 0)).1 - pl z

theorem dispR_le (w : ℝ) (z : Plane) : ‖dispR w z‖ ≤ 2 * |w| * ‖z‖ := by
  have hz1 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have hz2 : |z.2| ≤ ‖z‖ := norm_snd_le z
  set s := (√(1 + w ^ 2))⁻¹ with hs
  have h1 : 1 ≤ √(1 + w ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg w])
  have h2 : √(1 + w ^ 2) ≤ 1 + |w| := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg w, sq_abs w]⟩
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ h1
  have hs2 : 1 - |w| ≤ s := by
    have h3 : (1 + |w|)⁻¹ ≤ s := inv_anti₀ (by positivity) h2
    refine le_trans ?_ h3
    rw [← sub_nonneg]
    have : (1 + |w|)⁻¹ - (1 - |w|) = |w| ^ 2 * (1 + |w|)⁻¹ := by field_simp; ring
    rw [this]; positivity
  have h3 : |s - 1| ≤ |w| := by rw [abs_le]; constructor <;> linarith [abs_nonneg w]
  have h4 : |s * w| ≤ |w| := by rw [abs_mul, abs_of_pos hs0]; exact mul_le_of_le_one_left (abs_nonneg w) hs1
  have h0 : 0 ≤ 2 * |w| * ‖z‖ := by positivity
  refine norm_vec3_le ?_ ?_ ?_
  · have e : (dispR w z).1 = (s - 1) * z.1 - s * w * z.2 := by simp [dispR, roA_apply, pl]; ring
    rw [e]
    calc _ ≤ |(s - 1) * z.1| + |s * w * z.2| := abs_sub _ _
      _ ≤ |w| * ‖z‖ + |w| * ‖z‖ := by rw [abs_mul, abs_mul (s * w)]; gcongr
      _ = _ := by ring
  · have e : (dispR w z).2.1 = s * w * z.1 + (s - 1) * z.2 := by simp [dispR, roA_apply, pl]; ring
    rw [e]
    calc _ ≤ |s * w * z.1| + |(s - 1) * z.2| := abs_add_le _ _
      _ ≤ |w| * ‖z‖ + |w| * ‖z‖ := by rw [abs_mul, abs_mul (s - 1)]; gcongr
      _ = _ := by ring
  · have e : (dispR w z).2.2 = 0 := by simp [dispR, roA_apply, pl]
    rw [e, abs_zero]; exact h0

/-- A rotation about the origin is a rotation about `z` and a translation. -/
theorem rot_move (w : ℝ) (z : Plane) : oRo T w = T.U (dispR w z) * (T.U (pl z) * oRo T w * T.U (-pl z)) := by
  have h1 : Rel T (trA (dispR w z) * (trA (pl z) * roA w * trA (-pl z))) (T.U (dispR w z) * (T.U (pl z) * oRo T w * T.U (-pl z))) :=
    (Rel.tr _).mul (((Rel.tr _).mul (Rel.ro T w)).mul (Rel.tr _))
  have e : trA (dispR w z) * (trA (pl z) * roA w * trA (-pl z)) = roA w := by
    refine ContinuousLinearMap.ext fun y => ?_
    change trA (dispR w z) (trA (pl z) (roA w (trA (-pl z) y))) = _
    ext <;> simp [trA_apply, roA_apply, dispR, pl] <;> ring
  rw [e] at h1
  exact (Rel.ro T w).unique h1

theorem U_neg_mul (a : Vec3) : T.U (-a) * T.U a = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  change T.U (-a) (T.U a x) = x
  rw [← T.U_add, neg_add_cancel, T.U_zero]; rfl

/-- **A small motion about the origin** is a product of translations and of boosts about `z`. -/
theorem factor_move {L R₀ t : ℝ} (hL : 0 < L) (hR : 0 ≤ R₀) (z : Plane) (hz : ‖z‖ ≤ R₀ * L) (ξ : E₁) (hξ : ‖ξ‖ ≤ t) (ht : t / L ≤ 1 / 4) :
    ∃ (q : Fin 3 → Vec3) (η : Fin 6 → ℝ), (∀ k, ‖q k‖ ≤ 2 * R₀ * t) ∧ (∀ k, |η k| ≤ 2 * √(t / L)) ∧ (rep₁ T 0 L hL.ne').R (L⁻¹ • ξ) =
      T.U ξ.1 * (T.U (q 0) * (cbst T 0 z (η 0) * (T.U (q 1) * (cbst T 1 z (η 1) * (T.U (q 2) * (cbst T 1 z (η 2) * (cbst T 0 z (η 3) * (cbst T 1 z (η 4) * cbst T 0 z (η 5)))))))))  := by
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hξ
  have hq0 : 0 ≤ t / L := by positivity
  have hx : |ξ.2.1| ≤ t := ((norm_fst_le ξ.2).trans (norm_snd_le ξ)).trans hξ
  have hy : |ξ.2.2.1| ≤ t := (((norm_fst_le ξ.2.2).trans (norm_snd_le ξ.2)).trans (norm_snd_le ξ)).trans hξ
  have hw : |ξ.2.2.2| ≤ t := (((norm_snd_le ξ.2.2).trans (norm_snd_le ξ.2)).trans (norm_snd_le ξ)).trans hξ
  have hdiv : ∀ {x : ℝ}, |x| ≤ t → |x / L| ≤ t / L := fun {x} hx => by rw [abs_div, abs_of_pos hL]; gcongr
  have hsq : t / L ≤ √(t / L) := by
    have h1 := Real.sq_sqrt hq0
    have h2 := Real.sqrt_nonneg (t / L)
    have h3 : √(t / L) ≤ 1 := Real.sqrt_le_iff.2 ⟨zero_le_one, by linarith⟩
    nlinarith
  have hsmall : ∀ {x : ℝ}, |x| ≤ t → 2 * |x / L| * ‖z‖ ≤ 2 * R₀ * t := fun {x} hx => by
    calc 2 * |x / L| * ‖z‖ ≤ 2 * (t / L) * (R₀ * L) := by
          have := hdiv hx
          gcongr
      _ = 2 * R₀ * t := by field_simp
  obtain ⟨α, β, x, y, ha, hb, hx', hy', hrot⟩ := exists_small_boosts (T := T) ((hdiv hw).trans ht)
  have hsw : 2 * √|ξ.2.2.2 / L| ≤ 2 * √(t / L) := by gcongr; exact hdiv hw
  refine ⟨![dispB 0 (ξ.2.1 / L) z, dispB 1 (ξ.2.2.1 / L) z, dispR (ξ.2.2.2 / L) z], ![ξ.2.1 / L, ξ.2.2.1 / L, y, x, β, α], fun k => ?_, fun k => ?_, ?_⟩
  · fin_cases k
    · exact (dispB_le 0 ((hdiv hx).trans (by linarith)) z).trans (hsmall hx)
    · exact (dispB_le 1 ((hdiv hy).trans (by linarith)) z).trans (hsmall hy)
    · exact (dispR_le _ z).trans (hsmall hw)
  · have h2 := Real.sqrt_nonneg (t / L)
    fin_cases k
    · exact (hdiv hx).trans (by linarith)
    · exact (hdiv hy).trans (by linarith)
    · exact hy'.trans hsw
    · exact hx'.trans hsw
    · exact hb.trans hsw
    · exact ha.trans hsw
  · rw [rep₁_R 0 hL.ne' ξ]
    have e0 : T.U (pl 0) = 1 := by rw [show pl 0 = 0 from rfl, T.U_zero]; rfl
    have e0' : T.U (-pl 0) = 1 := by rw [show -pl 0 = 0 by ext <;> simp [pl], T.U_zero]; rfl
    have h4 : T.U (pl z) * oRo T (ξ.2.2.2 / L) * T.U (-pl z) = cbst T 1 z y * (cbst T 0 z x * (cbst T 1 z β * cbst T 0 z α)) := by
      have hc := U_neg_mul (T := T) (pl z)
      rw [hrot]
      simp only [cbst_eq]
      calc _ = T.U (pl z) * T.boost 1 y * 1 * T.boost 0 x * 1 * T.boost 1 β * 1 * T.boost 0 α * T.U (-pl z) := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← hc]; simp only [mul_assoc]
    rw [e0, e0', one_mul, mul_one, boost_move 0 (ξ.2.1 / L) z, boost_move 1 (ξ.2.2.1 / L) z, rot_move (ξ.2.2.2 / L) z, h4]
    simp only [mul_assoc]
    rfl

end factor

/-! ### All factors -/

section elt
variable {S : ScalingSequence} {T : ScalingLimit S} {ι : Type} [Fintype ι]

/-- A translation, or a boost in the direction `j`, with parameters of its own for every factor. -/
abbrev Elt (ι : Type) : Type := (ι → Vec3) ⊕ (Fin 2 × (ι → ℝ))

/-- The operator of such a motion; the boosts are about the points `z`. -/
noncomputable def elop (T : ScalingLimit S) (z : ι → Plane) : Elt ι → T.HH ι →L[ℂ] T.HH ι
  | Sum.inl q => HT.map fun i => T.U (q i)
  | Sum.inr p => HT.map fun i => cbst T p.1 (z i) (p.2 i)

/-- The translations are at most `K` and the rapidities at most `h`. -/
def Small (K h : ℝ) : Elt ι → Prop
  | Sum.inl q => ∀ i, ‖q i‖ ≤ K
  | Sum.inr p => ∀ i, |p.2 i| ≤ h

theorem elop_norm (z : ι → Plane) (e : Elt ι) (x : T.HH ι) : ‖elop T z e x‖ = ‖x‖ := by
  rcases e with q | p
  · exact HT.norm_map_of_isometry _ (fun i v => T.U_norm _ v) x
  · exact HT.norm_map_of_isometry _ (fun i v => cbst_norm _ _ _ v) x

/-- **The motions of the calculus as products** of ten translations and boosts. -/
theorem move_list {n : ℕ} {L R₀ t : ℝ} (hL : 0 < L) (hR : 0 ≤ R₀) (z : Fin n → Plane) (hz : ∀ i, ‖z i‖ ≤ R₀ * L) (ξ : Fin n → E₁) (hξ : ‖ξ‖ ≤ t) (ht : t / L ≤ 1 / 4) :
    ∃ l : List (Elt (Fin n)), l.length = 10 ∧ (∀ e ∈ l, Small ((1 + 2 * R₀) * t) (2 * √(t / L)) e) ∧ (tRep T (Equiv.refl (Fin n)) 0 L hL.ne').R (L⁻¹ • ξ) = (l.map (elop T z)).prod := by
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hξ
  choose q η hq hη hr using fun i => factor_move (T := T) hL hR (z i) (hz i) (ξ i) ((norm_le_pi_norm ξ i).trans hξ) ht
  have hK : 2 * R₀ * t ≤ (1 + 2 * R₀) * t := by nlinarith
  have hK' : ∀ i, ‖(ξ i).1‖ ≤ (1 + 2 * R₀) * t := fun i => ((norm_fst_le (ξ i)).trans ((norm_le_pi_norm ξ i).trans hξ)).trans (by nlinarith [mul_nonneg hR ht0])
  refine ⟨[Sum.inl fun i => (ξ i).1, Sum.inl fun i => q i 0, Sum.inr (0, fun i => η i 0), Sum.inl fun i => q i 1, Sum.inr (1, fun i => η i 1), Sum.inl fun i => q i 2, Sum.inr (1, fun i => η i 2), Sum.inr (0, fun i => η i 3),
    Sum.inr (1, fun i => η i 4), Sum.inr (0, fun i => η i 5)], rfl, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hK', fun i => (hq i 0).trans hK, fun i => hη i 0, fun i => (hq i 1).trans hK, fun i => hη i 1, fun i => (hq i 2).trans hK, fun i => hη i 2, fun i => hη i 3, fun i => hη i 4, fun i => hη i 5⟩
  · change (HT.map fun i => (rep₁ T 0 L hL.ne').R (L⁻¹ • ξ i)) = _
    have hm : ∀ A B : Fin n → (T.H →L[ℂ] T.H), (HT.map fun i => A i * B i) = (HT.map A : T.HH (Fin n) →L[ℂ] T.HH (Fin n)) * HT.map B := fun A B => (HT.map_comp A B).symm
    simp only [hr, hm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, elop]

/-- The first difference of a product of isometries. -/
theorem list_diff (z : ι → Plane) (l : List (Elt ι)) (u : T.HH ι) (b : ℝ) (h : ∀ e ∈ l, ‖elop T z e u - u‖ ≤ b) : ‖(l.map (elop T z)).prod u - u‖ ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    have h1 := ih fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have h2 := h e List.mem_cons_self
    have e1 : (elop T z e * (l.map (elop T z)).prod) u - u = elop T z e ((l.map (elop T z)).prod u - u) + (elop T z e u - u) := by
      rw [map_sub, ContinuousLinearMap.mul_apply]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [elop_norm]
    push_cast
    linarith

theorem list_norm (z : ι → Plane) (l : List (Elt ι)) (u : T.HH ι) : ‖(l.map (elop T z)).prod u‖ = ‖u‖ := by
  induction l with
  | nil => simp
  | cons e l ih => rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, elop_norm, ih]

end elt

/-! ### Localized vectors -/

section loc
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} (Em : T.Embedding ω)

/-- Occupied vectors with energies at most `Y` that live in balls of radius `r` about the points `z`, up to `ε`. -/
structure Lc {ι : Type} [Fintype ι] (z : ι → Plane) (r ε Y : ℝ) (u : T.HH ι) : Prop where
  occ : T.Occupied u
  energy : EnergiesIn (T.stepH ι) (Set.Iic Y) u
  tail : tlB Em (balls z fun _ => r) u ≤ ε

variable {Em}

theorem Lc.mono {ι : Type} [Fintype ι] {z : ι → Plane} {r r' ε ε' Y Y' : ℝ} {u : T.HH ι} (h : Lc Em z r ε Y u) (hr : r ≤ r') (hε : ε ≤ ε') (hY : Y ≤ Y') : Lc Em z r' ε' Y' u :=
  ⟨h.occ, Steps.energiesIn_mono (Set.Iic_subset_Iic.2 hY) h.energy, ((LimB.norm_sub_KE_mono S (fun x hx => le_trans hx hr) _).trans h.tail).trans hε⟩

variable (Em)

/-- The motions as exponentials about the points `z` at the scale `M`. -/
theorem elop_expo {ι : Type} [Fintype ι] (z : ι → Plane) {M : ℝ} (hM : 0 < M) {K h : ℝ} {e : Elt ι} (he : Small K h e) (hh : M * h ≤ K) :
    ∃ a : ι → Vec3 × (ℝ × ℝ), (∀ i, ‖a i‖ ≤ K) ∧ elop T z e = HT.map fun i => T.expo (z i) M (a i) := by
  rcases e with q | p
  · refine ⟨fun i => (q i, 0), fun i => ?_, ?_⟩
    · rw [Prod.norm_def, norm_zero]
      exact max_le (he i) ((norm_nonneg _).trans (he i))
    · change HT.map _ = _
      congr 1; funext i; exact (T.expo_trans (z i) M (q i)).symm
  · obtain ⟨j, η⟩ := p
    refine ⟨fun i => (0, if j = 0 then (M * η i, 0) else (0, M * η i)), fun i => ?_, ?_⟩
    · have h1 : |M * η i| ≤ K := by rw [abs_mul, abs_of_pos hM]; exact (mul_le_mul_of_nonneg_left (he i) hM.le).trans hh
      have hK : 0 ≤ K := (abs_nonneg _).trans h1
      rw [Prod.norm_def, norm_zero]
      refine max_le hK ?_
      split_ifs
      · rw [Prod.norm_def, norm_zero]; exact max_le h1 hK
      · rw [Prod.norm_def, norm_zero]; exact max_le hK h1
    · change HT.map _ = _
      congr 1; funext i
      rw [T.expo_boost (z i) M j (M * η i), mul_div_cancel_left₀ _ hM.ne']
      have : -atZero (z i) = (-(z i).1, -(z i).2, 0) := by ext <;> simp [atZero]
      rw [this]; rfl

/-- **Products of at most ten small motions keep vectors localized.** `M` is the size of the cells. -/
theorem list_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (hY : 0 ≤ Y) (n₁ : ℕ) : ∃ c M₀ : ℝ, 0 < c ∧ 1 ≤ M₀ ∧ ∀ M ≥ M₀, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (z : ι → Plane) (r ε K h : ℝ) (u : T.HH ι) (l : List (Elt ι)),
    Fintype.card ι ≤ n₁ → K ≤ M ^ (1 / 500 : ℝ) → M * h ≤ K → r + 10 * M ^ (1 / 4 : ℝ) ≤ M ^ (1 + 1 / 500 : ℝ) → 0 ≤ ε → Lc Em z r ε Y u → l.length ≤ 10 → (∀ e ∈ l, Small K h e) →
      Lc Em z (r + 10 * M ^ (1 / 4 : ℝ)) (Real.exp (10 * M ^ (1 / 25 : ℝ)) * (ε + 10 * Real.exp (-(c * M ^ (1 / 20 : ℝ))) * ‖u‖)) (1024 * Y) ((l.map (elop T z)).prod u) := by
  obtain ⟨c, L₀, hc, hst⟩ := expo_state Em hIn hω (1024 * Y) n₁ (1 / 1000) (by norm_num) le_rfl
  refine ⟨c, max L₀ 1, hc, le_max_right _ _, fun M hM ι _ _ z r ε K h u l hι hK hh hr hε hu hl hs => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  have hM0 : 0 < M := by linarith
  set s := M ^ (1 / 4 : ℝ) with hs'
  have hs0 : 0 ≤ s := by positivity
  set a := Real.exp (M ^ (1 / 25 : ℝ)) with ha
  have ha1 : 1 ≤ a := Real.one_le_exp (by positivity)
  set b := Real.exp (-(c * M ^ (1 / 20 : ℝ))) with hb
  have hb0 : 0 < b := Real.exp_pos _
  have hu0 := norm_nonneg u
  have hg1 : 0 ≤ M ^ (-(1 / 2) : ℝ) := by positivity
  have hg2 : M ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by norm_num)
  have key : ∀ l : List (Elt ι), l.length ≤ 10 → (∀ e ∈ l, Small K h e) → Lc Em z (r + l.length * s) (a ^ l.length * (ε + l.length * b * ‖u‖)) (2 ^ l.length * Y) ((l.map (elop T z)).prod u) := by
    intro l
    induction l with
    | nil => intro _ _; simpa using hu
    | cons e l ih =>
      intro hl hs
      rw [List.length_cons] at hl ⊢
      have h1 := ih (by omega) fun e' he' => hs e' (List.mem_cons_of_mem _ he')
      obtain ⟨p, hp, hpe⟩ := elop_expo (T := T) z hM0 (hs e List.mem_cons_self) hh
      have hlr : (l.length : ℝ) ≤ 9 := by exact_mod_cast (by omega : l.length ≤ 9)
      have h2k : (2 : ℝ) ^ l.length * Y ≤ 1024 * Y := by
        refine mul_le_mul_of_nonneg_right ?_ hY
        calc (2 : ℝ) ^ l.length ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 1024 := by norm_num
      have h2 := hst M ((le_max_left _ _).trans hM) ι (balls z fun _ => r + l.length * s) z p ((l.map (elop T z)).prod u) _ (2 ^ l.length * Y) hι
        (fun i => (hp i).trans (hK.trans (le_of_eq (by norm_num)))) (fun x hx => by
          have hx' : dist x.2 (z x.1) ≤ r + l.length * s := hx
          change dist x.2 (z x.1) ≤ _
          have e1 : M ^ (1 + 2 * (1 / 1000) : ℝ) = M ^ (1 + 1 / 500 : ℝ) := by norm_num
          rw [e1]
          refine hx'.trans (le_trans ?_ hr)
          nlinarith) h1.occ h2k h1.energy h1.tail
      obtain ⟨k1, k2, k3⟩ := h2
      rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, hpe]
      refine ⟨k1, Steps.energiesIn_mono (Set.Iic_subset_Iic.2 ?_) k2, ?_⟩
      · have : 0 ≤ (2 : ℝ) ^ l.length * Y := by positivity
        calc (1 + M ^ (-(1 / 2) : ℝ)) * (2 ^ l.length * Y) ≤ 2 * (2 ^ l.length * Y) := mul_le_mul_of_nonneg_right (by linarith) this
          _ = _ := by rw [pow_succ]; ring
      · rw [list_norm] at k3
        refine ((LimB.norm_sub_KE_mono S (fun x hx => ?_) _).trans k3).trans ?_
        · obtain ⟨y, hy, hxy⟩ := hx
          have hy' : dist y (z x.1) ≤ r + l.length * s := hy
          have := dist_triangle x.2 y (z x.1)
          change dist x.2 (z x.1) ≤ r + ((l.length + 1 : ℕ) : ℝ) * s
          push_cast
          linarith
        · change a * (a ^ l.length * (ε + l.length * b * ‖u‖)) + b * ‖u‖ ≤ _
          have h3 : 1 ≤ a ^ (l.length + 1) := one_le_pow₀ ha1
          have h4 : 0 ≤ b * ‖u‖ := by positivity
          push_cast
          calc _ = a ^ (l.length + 1) * (ε + l.length * b * ‖u‖) + 1 * (b * ‖u‖) := by rw [pow_succ]; ring
            _ ≤ a ^ (l.length + 1) * (ε + l.length * b * ‖u‖) + a ^ (l.length + 1) * (b * ‖u‖) := by gcongr
            _ = _ := by ring
  have h1 := key l hl hs
  have hlr : (l.length : ℝ) ≤ 10 := by exact_mod_cast hl
  refine h1.mono (by nlinarith) ?_ ?_
  · have h2 : a ^ l.length ≤ Real.exp (10 * M ^ (1 / 25 : ℝ)) := by
      calc a ^ l.length ≤ a ^ 10 := pow_le_pow_right₀ ha1 hl
        _ = _ := by rw [ha, ← Real.exp_nat_mul]; norm_num
    gcongr
  · refine mul_le_mul_of_nonneg_right ?_ hY
    calc (2 : ℝ) ^ l.length ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) hl
      _ = 1024 := by norm_num

/-- **First differences** of one small motion. -/
theorem elt_first (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (Y : ℝ) (n₁ : ℕ) : ∃ C c d₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ d₀ ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι] (z : ι → Plane) (r ε K h : ℝ) (u : T.HH ι) (e : Elt ι),
    Fintype.card ι ≤ n₁ → d₀ ≤ r → Lc Em z r ε Y u → Small K h e → 0 ≤ K → 0 ≤ h → 0 ≤ ε → ‖elop T z e u - u‖ ≤ C * ((K + r * h) * ‖u‖ + ε + (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt r)) * ‖u‖) := by
  obtain ⟨C, c, d₀, hC, hc, hd₀, h1⟩ := boost_first Em hIn hω Y
  refine ⟨C * (n₁ + 1) + n₁ * 12 * Real.exp Y, c, d₀, by positivity, hc, hd₀, fun ι _ _ z r ε K h u e hι hr hu he hK hh hε => ?_⟩
  have hu0 := norm_nonneg u
  have hn : (Fintype.card ι : ℝ) ≤ n₁ := by exact_mod_cast hι
  have hr0 : 0 ≤ r := by linarith
  have hE0 := (Real.exp_pos (-(c * Real.sqrt r))).le
  have hn0 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
  have hY0 := (Real.exp_pos Y).le
  set X := (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt r)) * ‖u‖ with hX
  have hX0 : 0 ≤ X := by positivity
  have hrh : 0 ≤ r * h * ‖u‖ := by positivity
  have hKu : 0 ≤ K * ‖u‖ := by positivity
  rcases e with q | p
  · refine (trans_first Y ι q K he u hu.energy).trans ?_
    calc (Fintype.card ι : ℝ) * (12 * K * (Real.exp Y * ‖u‖)) ≤ n₁ * (12 * K * (Real.exp Y * ‖u‖)) := by gcongr
      _ = n₁ * 12 * Real.exp Y * (K * ‖u‖) := by ring
      _ ≤ (C * (n₁ + 1) + n₁ * 12 * Real.exp Y) * ((K + r * h) * ‖u‖ + ε + X) := by
        refine mul_le_mul (le_add_of_nonneg_left (by positivity)) (by nlinarith) hKu (by positivity)
  · refine (h1 ι z r p.1 p.2 h u hr hu.occ hu.energy he).trans ?_
    have h2 := hu.tail
    calc _ ≤ C * n₁ * (r * h) * ‖u‖ + C * (ε + n₁ * (1 + r) ^ 2 * Real.exp (-(c * Real.sqrt r)) * ‖u‖) := by gcongr
      _ = C * n₁ * (r * h * ‖u‖) + C * ε + C * n₁ * X := by rw [hX]; ring
      _ ≤ C * (n₁ + 1) * ((K + r * h) * ‖u‖ + ε + X) := by
        have h3 : 0 ≤ C * n₁ := by positivity
        nlinarith [mul_nonneg hC.le hrh, mul_nonneg hC.le hX0, mul_nonneg h3 hKu, mul_nonneg h3 hε, mul_nonneg hC.le hKu]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ?_
        have : (K + r * h) * ‖u‖ = K * ‖u‖ + r * h * ‖u‖ := by ring
        rw [this]; positivity

end loc

end IsingCompleteness.Bst
