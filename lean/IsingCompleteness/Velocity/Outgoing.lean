-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutInner
public import IsingCompleteness.Velocity.OutBoost
public import IsingCompleteness.Velocity.OutDense
public import IsingCompleteness.Velocity.OutShift
public import IsingCompleteness.Velocity.OutGroup

/-!
# The outgoing scattering map (Proposition 5.21)
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n : ℕ} {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H} {w : T.H}

/-- A linear isometry of the particle states acts on the Fock space. -/
theorem exists_gamma (F : BosonFock T.particles) (A : T.particles →ₗᵢ[ℂ] T.particles) : ∃ Γ : F.space →ₗᵢ[ℂ] F.space, ∀ (n : ℕ) (x : Fin n → T.particles), Γ (F.prod n x) = F.prod n fun i => A (x i) := by
  obtain ⟨Γ, hΓ, -⟩ := exists_isometry_of_gram (α := Σ n, (Fin n → T.particles)) (fun a => F.prod a.1 a.2) (fun a => F.prod a.1 fun i => A (a.2 i)) (by
    have h1 : Set.range (fun a : Σ n, (Fin n → T.particles) => F.prod a.1 a.2) = {v | ∃ (n : ℕ) (x : Fin n → T.particles), v = F.prod n x} := by
      ext v
      exact ⟨fun ⟨a, ha⟩ => ⟨a.1, a.2, ha.symm⟩, fun ⟨n, x, hv⟩ => ⟨⟨n, x⟩, hv.symm⟩⟩
    rw [h1]
    exact F.dense) (fun ⟨n, x⟩ ⟨k, y⟩ => by
    by_cases e : n = k
    · subst e
      simp only [F.inner_prod, LinearIsometry.inner_map_map]
    · simp only [F.inner_ne _ _ _ _ e])
  exact ⟨Γ, fun n x => hΓ ⟨n, x⟩⟩

/-- Two isometries that agree on the products of adapted families are equal. -/
theorem ext_adapted (F : BosonFock T.particles) {A B : F.space →ₗᵢ[ℂ] T.H} (h : ∀ v ∈ adaptedProds F, A v = B v) (v : F.space) : A v = B v := by
  have hd : Dense (Submodule.span ℂ (adaptedProds F) : Set F.space) := (Submodule.dense_iff_topologicalClosure_eq_top).2 (adapted_dense F)
  have h1 : A.toContinuousLinearMap = B.toContinuousLinearMap := ContinuousLinearMap.ext_on hd fun v hv => h v hv
  exact congrArg (fun C : F.space →L[ℂ] T.H => C v) h1

/-- The outgoing state is unique. -/
theorem IsOut.unique (hIn : LimitInputs T) (h : Adapted T D K x) {w w' : T.H} (hw : IsOut T D x w) (hw' : IsOut T D x w') : w = w' := by
  obtain ⟨A, hA⟩ := exists_localizes hIn h
  exact tendsto_nhds_unique (hw A hA) (hw' A hA)

/-- Boosts map particle states to particle states. -/
theorem boost_particles (j : Fin 2) (η : ℝ) {x : T.H} (hx : x ∈ T.particles) : T.boost j η x ∈ T.particles := by
  have hc : IsClosed (T.particles : Set T.H) := Submodule.isClosed_topologicalClosure _
  rw [← SetLike.mem_coe, ← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x', hx', ⟨K, hK⟩, h1⟩ := bounded_dense hx (half_pos hε)
  obtain ⟨r, hr⟩ := hK.1.isBounded.subset_ball (0 : ℝ × ℝ)
  have h2 : Adapted T (fun _ : Fin 1 => Metric.ball (0 : ℝ × ℝ) r) (fun _ => K) (fun _ => x') :=
    ⟨fun _ => hx', fun _ => ⟨Metric.isOpen_ball, Metric.isBounded_ball, hr⟩, fun i k hik => absurd (Subsingleton.elim i k) hik, fun _ => hK⟩
  obtain ⟨D', K', h3⟩ := adapted_boost h2 j η
  refine ⟨_, h3.particle 0, ?_⟩
  rw [dist_eq_norm, ← map_sub, T.boost_norm]
  linarith

variable {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- **Proposition 5.21: the outgoing scattering map.** -/
theorem exists_outgoing (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (F : BosonFock T.particles) :
    ∃ W : F.space →ₗᵢ[ℂ] T.H, ScalingLimit.IsScattering F atTop W := by
  let α := {q : Σ n, (Fin n → Set (ℝ × ℝ)) × (Fin n → Set (ℝ × ℝ)) × (Fin n → T.particles) // Adapted T q.2.1 q.2.2.1 (fun i => (q.2.2.2 i : T.H))}
  choose w hw _ using fun a : α => exists_out 𝒦 h𝒦 hIn hω a.2
  obtain ⟨W, hW, -⟩ := exists_isometry_of_gram (α := α) (fun a => F.prod a.1.1 a.1.2.2.2) w (by
    have h1 : Set.range (fun a : α => F.prod a.1.1 a.1.2.2.2) = adaptedProds F := by
      ext v
      exact ⟨fun ⟨a, ha⟩ => ⟨a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2, a.2, ha.symm⟩, fun ⟨n, D, K, x, h, hv⟩ => ⟨⟨⟨n, D, K, x⟩, h⟩, hv.symm⟩⟩
    rw [h1]
    exact adapted_dense F) (fun a b => by
    obtain ⟨⟨n, D, K, x⟩, h⟩ := a
    obtain ⟨⟨k, D', K', y⟩, h'⟩ := b
    by_cases e : n = k
    · subst e
      have e1 : IsOut T D (fun i => (x i : T.H)) (w ⟨⟨n, D, K, x⟩, h⟩) := hw ⟨⟨n, D, K, x⟩, h⟩
      have e2 : IsOut T D' (fun i => (y i : T.H)) (w ⟨⟨n, D', K', y⟩, h'⟩) := hw ⟨⟨n, D', K', y⟩, h'⟩
      rw [out_inner 𝒦 h𝒦 hIn hω h h' e1 e2]
      exact (F.inner_prod n x y).symm
    · have e1 : IsOut T D (fun i => (x i : T.H)) (w ⟨⟨n, D, K, x⟩, h⟩) := hw ⟨⟨n, D, K, x⟩, h⟩
      have e2 : IsOut T D' (fun i => (y i : T.H)) (w ⟨⟨k, D', K', y⟩, h'⟩) := hw ⟨⟨k, D', K', y⟩, h'⟩
      rw [out_inner_ne 𝒦 h𝒦 hIn hω e h h' e1 e2]
      exact (F.inner_ne n k x y e).symm)
  have key : ∀ (n : ℕ) (D K : Fin n → Set (ℝ × ℝ)) (x : Fin n → T.particles), Adapted T D K (fun i => (x i : T.H)) → IsOut T D (fun i => (x i : T.H)) (W (F.prod n x)) := fun n D K x h => by
    have h1 := hW ⟨⟨n, D, K, x⟩, h⟩
    have h2 := hw ⟨⟨n, D, K, x⟩, h⟩
    rw [← h1] at h2
    exact h2
  -- the action of an operator that maps the outgoing states of adapted families to outgoing states
  have cov : ∀ (A : T.H →ₗᵢ[ℂ] T.H) (hA : ∀ x ∈ T.particles, A x ∈ T.particles), (∀ (n : ℕ) (D K : Fin n → Set (ℝ × ℝ)) (x : Fin n → T.particles), Adapted T D K (fun i => (x i : T.H)) →
      A (W (F.prod n x)) = W (F.prod n fun i => ⟨A (x i), hA _ (x i).2⟩)) → ∀ (n : ℕ) (x x' : Fin n → T.particles), (∀ i, (x' i : T.H) = A (x i)) → A (W (F.prod n x)) = W (F.prod n x') := fun A hA h n x x' hx => by
    let A' : T.particles →ₗᵢ[ℂ] T.particles := ⟨(A.toLinearMap.restrict hA), fun x => A.norm_map x⟩
    obtain ⟨Γ, hΓ⟩ := exists_gamma F A'
    have h1 := ext_adapted F (A := A.comp W) (B := W.comp Γ) (fun v ⟨n, D, K, x, hx, hv⟩ => by
      subst hv
      change A (W (F.prod n x)) = W (Γ (F.prod n x))
      rw [hΓ, h n D K x hx]
      rfl) (F.prod n x)
    change A (W (F.prod n x)) = W (Γ (F.prod n x)) at h1
    rw [h1, hΓ]
    congr 2
    funext i
    exact Subtype.ext (hx i).symm
  refine ⟨W, ⟨fun x => ?_, fun x => ?_, fun a n x x' hx => ?_, fun j η n x x' hx => ?_, fun n D K x h1 h2 h3 => ?_, fun n D K x h1 h2 h3 => ?_⟩⟩
  · exact out_zero hIn (key 0 (fun _ => ∅) (fun _ => ∅) x ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩)
  · -- one particle
    have hn : ∀ y : Fin 1 → T.particles, ‖F.prod 1 y‖ = ‖y 0‖ := fun y => by
      have h1 : ((‖F.prod 1 y‖ ^ 2 : ℝ) : ℂ) = ((‖y 0‖ ^ 2 : ℝ) : ℂ) := by
        have h2 := F.inner_prod 1 y y
        rw [inner_self_eq_norm_sq_to_K] at h2
        simpa [inner_self_eq_norm_sq_to_K] using h2
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_injective h1)
    refine eq_of_sub_eq_zero (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨y, hy, ⟨K, hK⟩, h1⟩ := bounded_dense (x 0).2 (half_pos hε)
    obtain ⟨r, hr⟩ := hK.1.isBounded.subset_ball (0 : ℝ × ℝ)
    have h2 : Adapted T (fun _ : Fin 1 => Metric.ball (0 : ℝ × ℝ) r) (fun _ => K) (fun i => (((fun _ => ⟨y, hy⟩ : Fin 1 → T.particles) i : T.particles) : T.H)) :=
      ⟨fun _ => hy, fun _ => ⟨Metric.isOpen_ball, Metric.isBounded_ball, hr⟩, fun i k hik => absurd (Subsingleton.elim i k) hik, fun _ => hK⟩
    have h3 := out_one hIn h2 (key 1 _ _ _ h2)
    have h4 : F.prod 1 x = F.prod 1 (fun _ => ⟨y, hy⟩) + F.prod 1 (fun _ => x 0 - ⟨y, hy⟩) := by
      have h5 := (F.prod 1).map_update_add (fun _ => 0) 0 ⟨y, hy⟩ (x 0 - ⟨y, hy⟩)
      have h6 : ∀ z : T.particles, Function.update (fun _ : Fin 1 => (0 : T.particles)) 0 z = fun _ => z := fun z => by
        funext i
        rw [Subsingleton.elim i 0, Function.update_self]
      rw [h6, h6, h6, add_sub_cancel] at h5
      rw [← h5]
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
    have h7 : ‖W (F.prod 1 fun _ => x 0 - ⟨y, hy⟩)‖ ≤ ε / 2 := by
      rw [W.norm_map, hn]
      exact h1
    rw [h4, map_add, h3, zero_add]
    have h8 : y + W (F.prod 1 fun _ => x 0 - ⟨y, hy⟩) - (x 0 : T.H) = W (F.prod 1 fun _ => x 0 - ⟨y, hy⟩) - ((x 0 : T.H) - y) := by abel
    rw [h8]
    exact (norm_sub_le _ _).trans (by linarith)
  · -- translations
    refine cov ⟨(T.U a).toLinearMap, fun v => T.U_norm a v⟩ (fun x hx => U_particles a hx) (fun n D K x h => ?_) n x x' hx
    obtain ⟨h1, h2⟩ := out_translate 𝒦 h𝒦 hIn hω a h (key n D K x h)
    exact IsOut.unique hIn h1 h2 (key n D K (fun i => ⟨T.U a (x i), U_particles a (x i).2⟩) h1)
  · -- boosts
    refine cov ⟨(T.boost j η).toLinearMap, fun v => T.boost_norm j η v⟩ (fun x hx => boost_particles j η hx) (fun n D K x h => ?_) n x x' hx
    let bx : ℝ → Fin n → T.particles := fun s i => ⟨T.boost j s (x i), boost_particles j s (x i).2⟩
    have hadd : ∀ s r i, ((bx (s + r) i : T.particles) : T.H) = T.boost j r (bx s i) := fun s r i => by
      change T.boost j (s + r) (x i) = T.boost j r (T.boost j s (x i))
      rw [add_comm, T.boost_add]
    have hloc : IsLocallyConstant fun s => T.boost j (-s) (W (F.prod n (bx s))) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
      obtain ⟨D', K', h1⟩ := adapted_boost h j s
      obtain ⟨b, hb, h2⟩ := out_boost 𝒦 h𝒦 hIn hω h1 (key n D' K' (bx s) h1) j
      obtain ⟨b', hb', h3⟩ := adapted_boost_small h1 j
      filter_upwards [Metric.ball_mem_nhds s (lt_min hb hb')] with r hr
      rw [Metric.mem_ball, Real.dist_eq] at hr
      obtain ⟨K₁, h4⟩ := h3 (r - s) (hr.le.trans (min_le_right _ _))
      have h5 := h2 (r - s) (hr.le.trans (min_le_left _ _))
      have e : (fun i => T.boost j (r - s) (T.boost j s (x i))) = fun i => ((bx r i : T.particles) : T.H) := by
        funext i
        rw [← T.boost_add, sub_add_cancel]
      have e' : (fun i => T.boost j (r - s) ((bx s i : T.particles) : T.H)) = fun i => ((bx r i : T.particles) : T.H) := e
      rw [e] at h4
      rw [e'] at h5
      have h6 := IsOut.unique hIn h4 h5 (key n D' K₁ (bx r) h4)
      rw [← h6, ← T.boost_add]
      congr 2
      ring
    have h1 := hloc.apply_eq_of_preconnectedSpace η 0
    have h2 : bx 0 = x := by
      funext i
      exact Subtype.ext (by change T.boost j 0 (x i) = x i; rw [T.boost_zero]; rfl)
    simp only [h2, neg_zero, T.boost_zero, ContinuousLinearMap.id_apply] at h1
    change T.boost j η (W (F.prod n x)) = W (F.prod n (bx η))
    rw [← h1, ← T.boost_add, add_neg_cancel, T.boost_zero]
    rfl
  · exact exists_localizes hIn ⟨fun i => (x i).2, h1, h2, h3⟩
  · exact key n D K x ⟨fun i => (x i).2, h1, h2, h3⟩

end

end IsingCompleteness.VelMain
