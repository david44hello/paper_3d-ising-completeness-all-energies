-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Limit.EmbeddingMain
public import IsingCompleteness.Limit.EmbeddingCompact

/-!
# The embedding of the limit theory, and the compactness of localized states
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} (T : ScalingLimit S) {ω : Ultrafilter ℕ}

/-- The limit theory is contained in the ultraproduct. -/
theorem exists_embedding_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) : Nonempty (T.Embedding ω) :=
  Emb.exists_embedding_aux T hIn hω

variable {T} (Em : T.Embedding ω)

/-- The boosts in the direction `j` with the speeds `α i` about the points `z i`, as a unitary group. -/
theorem exists_boostGroup_proof {ι : Type} [Fintype ι] (j : Fin 2) (z : ι → Plane) (α : ι → ℝ) :
    ∃ V : UGroup (T.HH ι), ∀ τ, V.op τ = T.boostH j z fun i => τ * α i := by
  have hU : ∀ (y : Plane) (x : T.H), T.U (-y.1, -y.2, 0) (T.U (y.1, y.2, 0) x) = x := fun y x => by
    rw [← T.U_add]
    have : ((-y.1, -y.2, 0) : Vec3) + (y.1, y.2, 0) = 0 := by ext <;> simp
    rw [this, T.U_zero]; rfl
  have hU' : ∀ (y : Plane) (x : T.H), T.U (y.1, y.2, 0) (T.U (-y.1, -y.2, 0) x) = x := fun y x => by
    rw [← T.U_add]
    have : ((y.1, y.2, 0) : Vec3) + (-y.1, -y.2, 0) = 0 := by ext <;> simp
    rw [this, T.U_zero]; rfl
  let W : ι → ℝ → T.H →L[ℂ] T.H := fun i τ => (T.U ((z i).1, (z i).2, 0)).comp ((T.boost j (τ * α i)).comp (T.U (-(z i).1, -(z i).2, 0)))
  have hW : ∀ i τ x, W i τ x = T.U ((z i).1, (z i).2, 0) (T.boost j (τ * α i) (T.U (-(z i).1, -(z i).2, 0) x)) := fun _ _ _ => rfl
  have hn : ∀ i τ x, ‖W i τ x‖ = ‖x‖ := fun i τ x => by rw [hW, T.U_norm, T.boost_norm, T.U_norm]
  refine ⟨⟨fun τ => T.boostH j z fun i => τ * α i, ?_, fun s t => ?_, fun t x => ?_, fun x => ?_⟩, fun τ => rfl⟩
  · change HT.map (fun i => W i 0) = _
    rw [← HT.map_id]
    refine congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun x => ?_)
    rw [hW, zero_mul, T.boost_zero]
    exact hU' (z i) x
  · change HT.map (fun i => W i (s + t)) = (HT.map fun i => W i s).comp (HT.map fun i => W i t)
    rw [HT.map_comp]
    refine congrArg HT.map (funext fun i => ContinuousLinearMap.ext fun x => ?_)
    change W i (s + t) x = W i s (W i t x)
    rw [hW, hW, hW, hU (z i), add_mul, T.boost_add]
  · exact HT.norm_map_of_isometry (fun i => W i t) (fun i x => hn i t x) x
  · refine HT.continuous_map_apply (fun i τ => W i τ) 1 (fun i τ => ?_) (fun i x => ?_) x
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [hn, one_mul]
    · exact (T.U ((z i).1, (z i).2, 0)).continuous.comp ((T.boost_cont j _).comp (continuous_id.mul continuous_const))

/-- **Lemma 4.1, localized states are states of the limit theory.** `s` is the time, one number for all copies. -/
theorem lim_compact_proof (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {ι : Type} [Fintype ι] (s : ℝ) (hs : 0 < s) (B : Set (ι × Plane)) (hB : Bornology.IsBounded (Prod.snd '' B)) :
    ∃ Q : S.KK ω ι →L[ℂ] T.HH ι, IsCompactOperator Q ∧ (∀ f, Em.emb ι (Q f) = S.Kheat ω (fun _ => s) (S.KE ω B f)) ∧
      ∀ f, ∃ A : ℕ → CopyFunctional ι, (∀ n, (A n).Over (nbhd (min s 1 / 4) B) (Set.Ioo (s / 2) (3 * s / 2)) ∧ (A n).MomentLE S (‖f‖ ^ 2)) ∧
        Tendsto (fun n => ‖Ultra.mk ω ((A n).rowVec S) - Em.emb ι (Q f)‖) atTop (nhds 0) := by
  set E := (Em.emb ι).toContinuousLinearMap with hE
  set K := (S.Kheat ω fun _ : ι => s).comp (S.KE ω B) with hK
  have hcl : IsClosed (Set.range (Em.emb ι)) := (Em.emb ι).isometry.isClosedEmbedding.isClosed_range
  -- the values lie in the limit theory
  have hmem : ∀ f, K f ∈ Set.range (Em.emb ι) := fun f => by
    rw [← hcl.closure_eq]
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨A, -, hA⟩ := Emb.local_approx T hIn.screening hω s hs B hB f (half_pos hε)
    obtain ⟨v, hv⟩ := Em.emb_functional ι A
    refine ⟨_, ⟨v, rfl⟩, ?_⟩
    rw [hv, dist_comm, dist_eq_norm]
    exact hA.trans_lt (half_lt_self hε)
  have hQ : ∀ f, Em.emb ι ((ContinuousLinearMap.adjoint E) (K f)) = K f := fun f => by
    obtain ⟨v, hv⟩ := hmem f
    rw [← hv]
    congr 1
    refine ext_inner_right ℂ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (Em.emb ι).inner_map_map v u
  refine ⟨(ContinuousLinearMap.adjoint E).comp K, (Emb.heat_EB_compact T hIn.screening hω s hs B hB).clm_comp (ContinuousLinearMap.adjoint E), hQ, fun f => ?_⟩
  choose A hA hAd using fun n : ℕ => Emb.local_approx T hIn.screening hω s hs B hB f (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  refine ⟨A, hA, squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rw [ContinuousLinearMap.comp_apply, hQ]
  exact hAd n

end

end IsingCompleteness
