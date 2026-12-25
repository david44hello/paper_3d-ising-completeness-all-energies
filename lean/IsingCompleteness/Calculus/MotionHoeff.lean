-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.MotionOcc

/-!
# The decomposition of a vector by the occupied copies

`hoe s f` is the part of `f` that depends on the copies `s` only and has mean zero over every copy of `s`.
-/

@[expose] public section

namespace IsingCompleteness.Mot
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter RowsAux

/-! ### Inclusion and exclusion -/

section mob
variable {κ X : Type} [DecidableEq κ] [AddCommGroup X] [Module ℂ X]

/-- The alternating sums of a function of finite sets. -/
noncomputable def mob (m : Finset κ → X) (s : Finset κ) : X := ∑ K ∈ s.powerset, ((-1 : ℂ) ^ (s.card + K.card)) • m K

theorem mob_insert (m : Finset κ → X) {a : κ} {s : Finset κ} (ha : a ∉ s) : mob m (insert a s) = mob (fun K => m (insert a K)) s - mob m s := by
  unfold mob
  rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun K hK => ?_
    rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.1 hK h), show s.card + 1 + (K.card + 1) = s.card + K.card + 2 by ring, pow_add]
    norm_num
  · refine Finset.sum_congr rfl fun K _ => ?_
    rw [show s.card + 1 + K.card = s.card + K.card + 1 by ring, pow_succ, mul_neg_one, neg_smul]

theorem sum_mob (m : Finset κ → X) (U : Finset κ) : ∑ s ∈ U.powerset, mob m s = m U := by
  induction U using Finset.induction_on generalizing m with
  | empty => simp [mob]
  | insert a U ha ih =>
    rw [Finset.sum_powerset_insert ha, ih m]
    have h : ∑ s ∈ U.powerset, mob m (insert a s) = ∑ s ∈ U.powerset, mob (fun K => m (insert a K)) s - ∑ s ∈ U.powerset, mob m s := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s hs => mob_insert m fun h => ha (Finset.mem_powerset.1 hs h)
    rw [h, ih m, ih fun K => m (insert a K)]
    abel

theorem mob_zero {m : Finset κ → X} {a : κ} {s : Finset κ} (ha : a ∈ s) (h : ∀ K, m (insert a K) = m K) : mob m s = 0 := by
  rw [← Finset.insert_erase ha, mob_insert m (Finset.notMem_erase a s)]
  have e : (fun K => m (insert a K)) = m := funext h
  rw [e, sub_self]

theorem mob_map {Z : Type} [AddCommGroup Z] [Module ℂ Z] (A : X →ₗ[ℂ] Z) (m : Finset κ → X) (s : Finset κ) : A (mob m s) = mob (fun K => A (m K)) s := by
  unfold mob
  rw [map_sum]
  exact Finset.sum_congr rfl fun K _ => map_smul _ _ _

theorem mob_congr {m m' : Finset κ → X} {s : Finset κ} (h : ∀ K ⊆ s, m K = m' K) : mob m s = mob m' s :=
  Finset.sum_congr rfl fun K hK => by rw [h K (Finset.mem_powerset.1 hK)]

end mob

theorem norm_mob_le {κ X : Type} [DecidableEq κ] [NormedAddCommGroup X] [NormedSpace ℂ X] (m : Finset κ → X) (s : Finset κ) (C : ℝ) (h : ∀ K, ‖m K‖ ≤ C) : ‖mob m s‖ ≤ 2 ^ s.card * C := by
  unfold mob
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C) fun K _ => ?_).trans (le_of_eq ?_))
  · rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact h K
  · rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast
    ring

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

section hoe
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The part of `f` with exactly the occupied copies `s`. -/
noncomputable def hoe (s : Finset κ) (f : S.KK ω κ) : S.KK ω κ := mob (fun K => S.KE ω (copyReg (K : Set κ)) f) s

theorem KE_copyReg (K K' : Set κ) (f : S.KK ω κ) : S.KE ω (copyReg K) (S.KE ω (copyReg K') f) = S.KE ω (copyReg (K' ∩ K)) f := (KE_copy K (copyReg K') f).1

/-- **The parts sum up to the vector.** -/
theorem sum_hoe (f : S.KK ω κ) (hf : S.KE ω Set.univ f = f) : ∑ s : Finset κ, hoe s f = f := by
  have h := sum_mob (fun K : Finset κ => S.KE ω (copyReg (K : Set κ)) f) Finset.univ
  rw [Finset.powerset_univ] at h
  refine h.trans ?_
  have e : copyReg ((Finset.univ : Finset κ) : Set κ) = Set.univ := by ext x; simp [copyReg]
  rw [e, hf]

theorem hoe_copy (s : Finset κ) (f : S.KK ω κ) : S.KE ω (copyReg (s : Set κ)) (hoe s f) = hoe s f := by
  refine (mob_map (S.KE ω (copyReg (s : Set κ))).toLinearMap _ s).trans (mob_congr fun K hK => ?_)
  refine (KE_copyReg _ _ f).trans ?_
  rw [Set.inter_eq_left.2 (Finset.coe_subset.2 hK)]

theorem hoe_mean {s : Finset κ} {a : κ} (ha : a ∈ s) (f : S.KK ω κ) : S.KE ω (copyReg ({a}ᶜ : Set κ)) (hoe s f) = 0 := by
  refine (mob_map (S.KE ω (copyReg ({a}ᶜ : Set κ))).toLinearMap _ s).trans (mob_zero ha fun K => ?_)
  change S.KE ω (copyReg ({a}ᶜ : Set κ)) (S.KE ω (copyReg ((insert a K : Finset κ) : Set κ)) f) = S.KE ω (copyReg ({a}ᶜ : Set κ)) (S.KE ω (copyReg (K : Set κ)) f)
  rw [KE_copyReg, KE_copyReg]
  congr 2
  ext x
  change x.1 ∈ ((insert a K : Finset κ) : Set κ) ∩ {a}ᶜ ↔ x.1 ∈ (K : Set κ) ∩ {a}ᶜ
  simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_insert_iff, Finset.mem_coe, Set.mem_compl_iff, Set.mem_singleton_iff]
  tauto

theorem hoe_KE (s : Finset κ) (B : Set (κ × Plane)) (f : S.KK ω κ) (hf : S.KE ω B f = f) : S.KE ω B (hoe s f) = hoe s f := by
  refine (mob_map (S.KE ω B).toLinearMap _ s).trans (mob_congr fun K _ => ?_)
  change S.KE ω B (S.KE ω (copyReg (K : Set κ)) f) = S.KE ω (copyReg (K : Set κ)) f
  rw [(KE_copy _ B f).2, ← (KE_copy _ B f).1, hf]

theorem norm_hoe_le (s : Finset κ) (f : S.KK ω κ) : ‖hoe s f‖ ≤ 2 ^ s.card * ‖f‖ := norm_mob_le _ s _ fun K => norm_KE_le _ f

end hoe

/-! ### Injective renaming is isometric -/

/-- The product maps with their estimates, for all renamings. -/
def ReadAll (T : ScalingLimit S) (ω : Ultrafilter ℕ) (C d₀ : ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (P D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Cov P B → SeparatedBy β D B → rd T C P D ≤ 1 / 2 → KRead T ω C β P D B

variable {ν κ : Type} [Fintype ν] [Fintype κ] {e : ν → κ} {C d₀ : ℝ}

theorem inj_norm (hC : 0 < C) (H : ReadAll T ω C d₀) (he : Function.Injective e) {P : ℝ} {B : Set (ν × Plane)} (hB : Cov P B) (f : S.KK ω ν) : ‖S.Kread ω e B f‖ = ‖S.KE ω B f‖ := by
  have h1 : |‖S.Kread ω e B f‖ ^ 2 - ‖S.KE ω B f‖ ^ 2| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨D, h1, h2, -, -, -⟩ := inj_kread (T := T) (ω := ω) hC H he hB (ε / (‖f‖ ^ 2 + 1)) (by positivity)
    have h3 := h2.inner f f
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
    have e1 : ((RCLike.ofReal ‖S.Kread ω e B f‖ : ℂ) ^ 2 - (RCLike.ofReal ‖S.KE ω B f‖ : ℂ) ^ 2) = ((‖S.Kread ω e B f‖ ^ 2 - ‖S.KE ω B f‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, Complex.norm_real, Real.norm_eq_abs] at h3
    rw [zero_add]
    refine h3.trans ?_
    have h4 : rd T C P D * ‖f‖ * ‖f‖ ≤ ε / (‖f‖ ^ 2 + 1) * ‖f‖ ^ 2 := by rw [mul_assoc, ← pow_two]; gcongr
    refine h4.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖f‖]
  have h2 : ‖S.Kread ω e B f‖ ^ 2 = ‖S.KE ω B f‖ ^ 2 := sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- **A vector in the copies of the range of `e`** is the image of a vector in the copies `ν`, and it is occupied if the vector is. -/
theorem inj_pull (hω : (ω : Filter ℕ) ≤ atTop) (hC : 0 < C) (H : ReadAll T ω C d₀) (he : Function.Injective e) {P : ℝ} {B : Set (κ × Plane)} (hB : Cov P (liftReg e B)) (h : S.KK ω κ)
    (h1 : S.KE ω B h = h) (h2 : S.KE ω (copyReg (Set.range e)) h = h) (h3 : ∀ a, S.KE ω (copyReg {e a}ᶜ) h = 0) :
    ∃ G : S.KK ω ν, S.KE ω (liftReg e B) G = G ∧ S.Kread ω e (liftReg e B) G = h ∧ ‖G‖ = ‖h‖ ∧ KOcc G := by
  obtain ⟨D, -, hK, -, -, -⟩ := inj_kread (T := T) (ω := ω) hC H he hB 1 one_pos
  have e1 : Clus.imgReg e (liftReg e B) = B ∩ copyReg (Set.range e) := by
    ext x
    constructor
    · rintro ⟨i, hi, hx⟩
      refine ⟨?_, ⟨i, hi⟩⟩
      have hx' : (e i, x.2) ∈ B := hx
      rwa [hi] at hx'
    · rintro ⟨hx, ⟨i, hi⟩⟩
      refine ⟨i, hi, ?_⟩
      change (e i, x.2) ∈ B
      rwa [hi]
  obtain ⟨G, hG, hGh, -⟩ := hK.surj h (by rw [e1, ← (KE_copy _ B h).2, h2, h1])
  have hn := inj_norm hC H he hB G
  rw [hGh, hG] at hn
  refine ⟨G, hG, hGh, hn.symm, fun a => ?_⟩
  have h4 := inj_copy (T := T) hω hC H he hB a G
  rw [hGh, h3 a] at h4
  have h5 := inj_norm hC H he hB (S.KE ω (copyReg {a}ᶜ) G)
  rw [← h4, norm_zero, (KE_copy _ _ G).2, ← (KE_copy _ _ G).1, hG] at h5
  exact norm_eq_zero.1 h5.symm

end

end IsingCompleteness.Mot
