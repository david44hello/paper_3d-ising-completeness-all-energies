-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutInnerCells

/-!
# The scalar products of outgoing states (Proposition 5.21, first part)

The velocities of two families of particles are cut into common cells `K i ∩ K₁ j` and rests with a positive distance to them. In cells the scalar products are known (`out_cells`), and both sides
are multilinear and continuous.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

namespace OutInner

/-! ### Cutting the velocities -/

section cutting
variable {S : ScalingSequence} {T : ScalingLimit S}

lemma E_biUnion_fin {m : ℕ} (s : Finset (Fin m)) (A : Fin m → Set Vec3) (hA : ∀ j, MeasurableSet (A j)) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (x : T.H) :
    T.E (⋃ j ∈ s, A j) x = ∑ j ∈ s, T.E (A j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HR.E_empty T x]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, HR.E_union T (hA a) (Finset.measurableSet_biUnion s fun j _ => hA j) ?_, ih, Finset.sum_insert ha]
    refine Set.disjoint_iUnion₂_right.2 fun j hj => hd a j ?_
    rintro rfl
    exact ha hj

/-- A state with velocities in `K` is a limit of sums of states with velocities in the cells `K ∩ L j` and in a compact rest away from the sets `L j`. -/
lemma exists_split {m : ℕ} {K : Set (ℝ × ℝ)} (hK : IsCompact K) (L : Fin m → Set (ℝ × ℝ)) (hL : ∀ j, IsCompact (L j)) (hd : ∀ i j, i ≠ j → Disjoint (L i) (L j)) {x : T.H}
    (hx : x ∈ velP T K) : ∃ N : ℕ → Set (ℝ × ℝ), (∀ q, IsCompact (N q) ∧ N q ⊆ K ∧ ∀ j, Disjoint (N q) (L j)) ∧
      Tendsto (fun q => T.E (HR.vv ⁻¹' N q) x + ∑ j, T.E (HR.vv ⁻¹' (K ∩ L j)) x) atTop (nhds x) := by
  have hBm : MeasurableSet (K \ ⋃ j ∈ (Finset.univ : Finset (Fin m)), L j) := hK.measurableSet.diff (Finset.measurableSet_biUnion _ fun j _ => (hL j).measurableSet)
  obtain ⟨N, hN, hlim⟩ := HR.E_inner_regular T hBm x
  refine ⟨N, fun q => ⟨(hN q).2, (hN q).1.trans Set.sdiff_subset, fun j => Set.disjoint_left.2 fun v hv hv' => ((hN q).1 hv).2 ?_⟩, ?_⟩
  · exact Set.mem_iUnion₂.2 ⟨j, Finset.mem_univ j, hv'⟩
  · have hm : ∀ j, MeasurableSet (HR.vv ⁻¹' (K ∩ L j)) := fun j => HR.measurable_vv (hK.measurableSet.inter (hL j).measurableSet)
    have h1 : x = T.E (HR.vv ⁻¹' (K \ ⋃ j ∈ (Finset.univ : Finset (Fin m)), L j)) x + ∑ j, T.E (HR.vv ⁻¹' (K ∩ L j)) x := by
      rw [← E_biUnion_fin Finset.univ (fun j => HR.vv ⁻¹' (K ∩ L j)) hm (fun i j hij => ((hd i j hij).mono Set.inter_subset_right Set.inter_subset_right).preimage _),
        ← HR.E_union T (HR.measurable_vv hBm) (Finset.measurableSet_biUnion _ fun j _ => hm j) ?_]
      · conv_lhs => rw [← hx.2.1]
        congr 2
        ext v
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_univ, exists_prop, true_and]
        constructor
        · intro h
          by_cases h' : ∃ j, HR.vv v ∈ L j
          · exact Or.inr (h'.imp fun j hj => ⟨h, hj⟩)
          · exact Or.inl ⟨h, h'⟩
        · rintro (h | ⟨j, h⟩)
          exacts [h.1, h.1]
      · refine Set.disjoint_iUnion₂_right.2 fun j hj => Disjoint.preimage _ (Set.disjoint_left.2 fun v hv hv' => hv.2 ?_)
        exact Set.mem_iUnion₂.2 ⟨j, hj, hv'.2⟩
    have h2 := hlim.add_const (∑ j, T.E (HR.vv ⁻¹' (K ∩ L j)) x)
    rwa [← h1] at h2

/-- A product of scalar products of sums. -/
lemma gram_sum {n n' : ℕ} {α β : Type} [Fintype α] [Fintype β] (z : Fin n → α → T.H) (z' : Fin n' → β → T.H) (π : Fin n ≃ Fin n') :
    ∏ i, ⟪∑ o, z i o, ∑ o, z' (π i) o⟫_ℂ = ∑ r : Fin n → α, ∑ s : Fin n' → β, ∏ i, ⟪z i (r i), z' (π i) (s (π i))⟫_ℂ := by
  classical
  have key : ∀ {m : ℕ} {γ : Type} [Fintype γ] (f : Fin m → γ → ℂ), ∏ i, ∑ o, f i o = ∑ r : Fin m → γ, ∏ i, f i (r i) := fun f => by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [sum_inner]
  rw [key fun i o => ⟪z i o, ∑ o, z' (π i) o⟫_ℂ]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : ∀ g : Fin n' → T.H, ∏ i, ⟪z i (r i), g (π i)⟫_ℂ = ∏ j, ⟪z (π.symm j) (r (π.symm j)), g j⟫_ℂ := fun g => by
    rw [← Equiv.prod_comp π]
    simp only [Equiv.symm_apply_apply]
  rw [h1 fun j => ∑ o, z' j o]
  simp only [inner_sum]
  rw [key fun j o => ⟪z (π.symm j) (r (π.symm j)), z' j o⟫_ℂ]
  exact Finset.sum_congr rfl fun s _ => (h1 fun j => z' j (s j)).symm

end cutting

/-! ### The cells of two families of particles -/

/-- The common cell of the particle `i` of the first and the particle `j` of the second family, the rest of `i`, and the rest of `j`. -/
abbrev Cell (n n' : ℕ) : Type := (Fin n × Fin n') ⊕ (Fin n ⊕ Fin n')

section cells
variable {n n' : ℕ}

/-- The cells of the particle `i` of the first family. -/
def lab (i : Fin n) : Option (Fin n') → Cell n n'
  | none => Sum.inr (Sum.inl i)
  | some j => Sum.inl (i, j)

/-- The cells of the particle `j` of the second family. -/
def lab' (j : Fin n') : Option (Fin n) → Cell n n'
  | none => Sum.inr (Sum.inr j)
  | some i => Sum.inl (i, j)

/-- The particle of the first family that owns a cell. -/
def own : Cell n n' → Option (Fin n)
  | Sum.inl p => some p.1
  | Sum.inr (Sum.inl i) => some i
  | Sum.inr (Sum.inr _) => none

/-- The particle of the second family that owns a cell. -/
def own' : Cell n n' → Option (Fin n')
  | Sum.inl p => some p.2
  | Sum.inr (Sum.inl _) => none
  | Sum.inr (Sum.inr j) => some j

lemma own_lab (i : Fin n) (o : Option (Fin n')) : own (lab i o) = some i := by cases o <;> rfl

lemma own_lab' (j : Fin n') (o : Option (Fin n)) : own' (lab' j o) = some j := by cases o <;> rfl

lemma lab_injective (r : Fin n → Option (Fin n')) : Function.Injective fun i => lab i (r i) := fun i i' h => by
  have h1 := congrArg own h
  simp only [own_lab] at h1
  exact Option.some_injective _ h1

lemma lab_injective' (s : Fin n' → Option (Fin n)) : Function.Injective fun j => lab' j (s j) := fun i i' h => by
  have h1 := congrArg own' h
  simp only [own_lab'] at h1
  exact Option.some_injective _ h1

/-- The sets of velocities of the cells: `N i` and `N' j` are the rests. -/
def cellSet (K N : Fin n → Set (ℝ × ℝ)) (K' N' : Fin n' → Set (ℝ × ℝ)) : Cell n n' → Set (ℝ × ℝ)
  | Sum.inl p => K p.1 ∩ K' p.2
  | Sum.inr (Sum.inl i) => N i
  | Sum.inr (Sum.inr j) => N' j

variable {K N : Fin n → Set (ℝ × ℝ)} {K' N' : Fin n' → Set (ℝ × ℝ)}

lemma cellSet_compact (hK : ∀ i, IsCompact (K i)) (hK' : ∀ j, IsCompact (K' j)) (hN : ∀ i, IsCompact (N i)) (hN' : ∀ j, IsCompact (N' j)) :
    ∀ c, IsCompact (cellSet K N K' N' c)
  | Sum.inl p => (hK p.1).inter (hK' p.2)
  | Sum.inr (Sum.inl i) => hN i
  | Sum.inr (Sum.inr j) => hN' j

lemma cellSet_sub (hN : ∀ i, N i ⊆ K i) (i : Fin n) : ∀ o, cellSet K N K' N' (lab i o) ⊆ K i
  | none => hN i
  | some _ => Set.inter_subset_left

lemma cellSet_sub' (hN' : ∀ j, N' j ⊆ K' j) (j : Fin n') : ∀ o, cellSet K N K' N' (lab' j o) ⊆ K' j
  | none => hN' j
  | some _ => Set.inter_subset_right

lemma cellSet_disjoint (hK : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hK' : ∀ i j, i ≠ j → Disjoint (K' i) (K' j)) (hN : ∀ i, N i ⊆ K i ∧ ∀ j, Disjoint (N i) (K' j))
    (hN' : ∀ j, N' j ⊆ K' j ∧ ∀ i, Disjoint (N' j) (K i)) : ∀ c c' : Cell n n', c ≠ c' → Disjoint (cellSet K N K' N' c) (cellSet K N K' N' c') := by
  have a1 : ∀ (p : Fin n × Fin n') i, Disjoint (K p.1 ∩ K' p.2) (N i) := fun p i => ((hN i).2 p.2).symm.mono_left Set.inter_subset_right
  have a2 : ∀ (p : Fin n × Fin n') j, Disjoint (K p.1 ∩ K' p.2) (N' j) := fun p j => ((hN' j).2 p.1).symm.mono_left Set.inter_subset_left
  have a3 : ∀ i j, Disjoint (N i) (N' j) := fun i j => ((hN i).2 j).mono_right (hN' j).1
  rintro (⟨i, j⟩ | i | j) (⟨i', j'⟩ | i' | j') hne
  · by_cases hi : i = i'
    · have hj : j ≠ j' := fun hj => hne (by rw [hi, hj])
      exact (hK' j j' hj).mono Set.inter_subset_right Set.inter_subset_right
    · exact (hK i i' hi).mono Set.inter_subset_left Set.inter_subset_left
  · exact a1 (i, j) i'
  · exact a2 (i, j) j'
  · exact (a1 (i', j') i).symm
  · exact (hK i i' fun hi => hne (by rw [hi])).mono (hN i).1 (hN i').1
  · exact a3 i j'
  · exact (a2 (i', j') j).symm
  · exact (a3 i' j).symm
  · exact (hK' j j' fun hj => hne (by rw [hj])).mono (hN' j).1 (hN' j').1

end cells

end OutInner

open OutInner

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n n' : ℕ}
variable {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H} {D' K' : Fin n' → Set (ℝ × ℝ)} {x' : Fin n' → T.H} {w w' : T.H}

variable {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- The scalar products of outgoing states with `n` and `n'` particles: a sum over all ways to match the particles. There is none if `n ≠ n'`. -/
theorem out_inner_all (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : Adapted T D K x) (h' : Adapted T D' K' x') (hw : IsOut T D x w)
    (hw' : IsOut T D' x' w') : ⟪w, w'⟫_ℂ = ∑ π : Fin n ≃ Fin n', ∏ i, ⟪x i, x' (π i)⟫_ℂ := by
  classical
  have hK : ∀ i, IsCompact (K i) := fun i => (h.velocity i).1
  have hK' : ∀ i, IsCompact (K' i) := fun i => (h'.velocity i).1
  have hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := fun i j hij =>
    (h.disjoint i j hij).mono ((h.region i).2.2.trans subset_closure) ((h.region j).2.2.trans subset_closure)
  have hKd' : ∀ i j, i ≠ j → Disjoint (K' i) (K' j) := fun i j hij =>
    (h'.disjoint i j hij).mono ((h'.region i).2.2.trans subset_closure) ((h'.region j).2.2.trans subset_closure)
  have hx : ∀ i, x i ∈ velP T (K i) := fun i => (mem_velP (hK i) _).2 ⟨h.particle i, h.velocity i⟩
  have hx' : ∀ i, x' i ∈ velP T (K' i) := fun i => (mem_velP (hK' i) _).2 ⟨h'.particle i, h'.velocity i⟩
  obtain ⟨W, hW⟩ := exists_outMap 𝒦 h𝒦 hIn hω h.region h.disjoint hK
  obtain ⟨W', hW'⟩ := exists_outMap 𝒦 h𝒦 hIn hω h'.region h'.disjoint hK'
  have ew : w = W fun i => ⟨x i, hx i⟩ := isOut_unique hIn h hw (hW fun i => ⟨x i, hx i⟩)
  have ew' : w' = W' fun i => ⟨x' i, hx' i⟩ := isOut_unique hIn h' hw' (hW' fun i => ⟨x' i, hx' i⟩)
  choose N hN hNlim using fun i => exists_split (hK i) K' hK' hKd' (hx i)
  choose N' hN' hNlim' using fun i => exists_split (hK' i) K hK hKd (hx' i)
  -- the cells
  let Q : ℕ → Cell n n' → Set (ℝ × ℝ) := fun q => cellSet K (fun i => N i q) K' fun j => N' j q
  have hQ : ∀ q c, IsCompact (Q q c) := fun q => cellSet_compact hK hK' (fun i => (hN i q).1) fun j => (hN' j q).1
  have hQd : ∀ q c c', c ≠ c' → Disjoint (Q q c) (Q q c') := fun q => cellSet_disjoint hKd hKd' (fun i => (hN i q).2) fun j => (hN' j q).2
  have hsub : ∀ q i o, Q q (lab i o) ⊆ K i := fun q => cellSet_sub fun i => (hN i q).2.1
  have hsub' : ∀ q j o, Q q (lab' j o) ⊆ K' j := fun q => cellSet_sub' fun j => (hN' j q).2.1
  -- the pieces
  have hz : ∀ q i o, T.E (HR.vv ⁻¹' Q q (lab i o)) (x i) ∈ velP T (Q q (lab i o)) := fun q i o => E_velP (hQ q _).measurableSet (hx i)
  have hz' : ∀ q i o, T.E (HR.vv ⁻¹' Q q (lab' i o)) (x' i) ∈ velP T (Q q (lab' i o)) := fun q i o => E_velP (hQ q _).measurableSet (hx' i)
  let z : ℕ → ∀ i, Option (Fin n') → velP T (K i) := fun q i o => ⟨_, velP_mono (hQ q _).measurableSet (hK i).measurableSet (hsub q i o) (hz q i o)⟩
  let z' : ℕ → ∀ i, Option (Fin n) → velP T (K' i) := fun q i o => ⟨_, velP_mono (hQ q _).measurableSet (hK' i).measurableSet (hsub' q i o) (hz' q i o)⟩
  have lz : ∀ i, Tendsto (fun q => ∑ o, z q i o) atTop (nhds ⟨x i, hx i⟩) := fun i => by
    refine tendsto_subtype_rng.2 ((hNlim i).congr fun q => ?_)
    rw [Submodule.coe_sum, Fintype.sum_option]
    rfl
  have lz' : ∀ i, Tendsto (fun q => ∑ o, z' q i o) atTop (nhds ⟨x' i, hx' i⟩) := fun i => by
    refine tendsto_subtype_rng.2 ((hNlim' i).congr fun q => ?_)
    rw [Submodule.coe_sum, Fintype.sum_option]
    simp only [Set.inter_comm (K' i)]
    rfl
  -- the identity for the pieces
  have key : ∀ q, ⟪W fun i => ∑ o, z q i o, W' fun i => ∑ o, z' q i o⟫_ℂ =
      ∑ π : Fin n ≃ Fin n', ∏ i, ⟪((∑ o, z q i o : velP T (K i)) : T.H), ((∑ o, z' q (π i) o : velP T (K' (π i))) : T.H)⟫_ℂ := fun q => by
    simp only [Submodule.coe_sum]
    rw [Finset.sum_congr rfl fun π _ => gram_sum (fun i o => (z q i o : T.H)) (fun i o => (z' q i o : T.H)) π, Finset.sum_comm, W.map_sum, W'.map_sum, sum_inner]
    simp only [inner_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact out_cells hIn (hQ q) (hQd q) (lab_injective r) (lab_injective' s) (fun i => ⟨(h.region i).1, (hsub q i _).trans (h.region i).2.2⟩)
      (fun i => ⟨(h'.region i).1, (hsub' q i _).trans (h'.region i).2.2⟩) h.disjoint h'.disjoint (fun i => hz q i (r i)) (fun i => hz' q i (s i)) (hW fun i => z q i (r i)) (hW' fun i => z' q i (s i))
  -- the limit
  have l1 : Tendsto (fun q => ⟪W fun i => ∑ o, z q i o, W' fun i => ∑ o, z' q i o⟫_ℂ) atTop (nhds ⟪w, w'⟫_ℂ) := by
    rw [ew, ew']
    exact ((W.cont.tendsto _).comp (tendsto_pi_nhds.2 lz)).inner ((W'.cont.tendsto _).comp (tendsto_pi_nhds.2 lz'))
  refine tendsto_nhds_unique l1 (Tendsto.congr (fun q => (key q).symm) ?_)
  exact tendsto_finsetSum _ fun π _ => tendsto_finsetProd _ fun i _ => (tendsto_subtype_rng.1 (lz i)).inner (tendsto_subtype_rng.1 (lz' (π i)))

/-- **The scalar products** of outgoing states with the same number of particles. -/
theorem out_inner (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {D₁ K₁ : Fin n → Set (ℝ × ℝ)} {x₁ : Fin n → T.H} {w₁ : T.H} (h : Adapted T D K x) (h₁ : Adapted T D₁ K₁ x₁) (hw : IsOut T D x w)
    (hw₁ : IsOut T D₁ x₁ w₁) : ⟪w, w₁⟫_ℂ = ∑ π : Equiv.Perm (Fin n), ∏ i, ⟪x i, x₁ (π i)⟫_ℂ :=
  out_inner_all 𝒦 h𝒦 hIn hω h h₁ hw hw₁

/-- Outgoing states with different numbers of particles are orthogonal. -/
theorem out_inner_ne (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hn : n ≠ n') (h : Adapted T D K x) (h' : Adapted T D' K' x') (hw : IsOut T D x w)
    (hw' : IsOut T D' x' w') : ⟪w, w'⟫_ℂ = 0 := by
  rw [out_inner_all 𝒦 h𝒦 hIn hω h h' hw hw']
  exact Finset.sum_eq_zero fun π _ => absurd (by simpa using Fintype.card_congr π) hn

end

end IsingCompleteness.VelMain
