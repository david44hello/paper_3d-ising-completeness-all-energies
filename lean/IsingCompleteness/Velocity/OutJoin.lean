-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutCore
public import IsingCompleteness.Velocity.OutSymbolMake

/-!
# The operator of the symbol and the localized approximations

At late times the operator of the symbol on the evolution of a product of particle states is close to the vector of the product of every localized approximation.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} {n : ℕ}

/-- `e^{itH} Op_t(F) e^{-itH} (⊗ x i)`. -/
noncomputable def outVec {P : CalcParam} (𝒞 : Calculus Em P) (F : Sym (Idx.single (Fin n)) Idx.one) (x : Fin n → T.H) (t : ℝ) : T.Fam Idx.one :=
  T.evolF Idx.one (-t) (𝒞.op t (wide P t _) (F.scaled t) (T.evolF (Idx.single (Fin n)) t (T.famSingle (Idx.single (Fin n)) () (HT.tp x : T.HH (Fin n)))))

lemma outVec_eq {P : CalcParam} (𝒞 : Calculus Em P) (F : Sym (Idx.single (Fin n)) Idx.one) (x : Fin n → T.H) (t : ℝ) :
    outVec 𝒞 F x t = T.evolF Idx.one (-t) (𝒞.op t (wide P t _) (F.scaled t) (oneFam (T.evol t (HT.tp x)))) := by
  have h1 := evolF_single (T := T) t (HT.tp x : T.HH (Fin n))
  exact congrArg (fun v => T.evolF Idx.one (-t) (𝒞.op t (wide P t _) (F.scaled t) v)) h1

lemma norm_outVec {P : CalcParam} (𝒞 : Calculus Em P) (F : Sym (Idx.single (Fin n)) Idx.one) (x : Fin n → T.H) (t : ℝ) : ‖outVec 𝒞 F x t‖ = ‖symOp 𝒞 F t (T.evol t (HT.tp x))‖ := by
  rw [outVec_eq, norm_evolF, symOp_apply, LinearIsometry.norm_map]
  set f := 𝒞.op t (wide P t _) (F.scaled t) (oneFam (T.evol t (HT.tp x)))
  conv_lhs => rw [← toFam_of_valOne f, norm_toFam, LinearIsometryEquiv.norm_map]

/-- The distance to an evolved vector is computed in the row space. -/
lemma norm_outVec_sub {P : CalcParam} (𝒞 : Calculus Em P) (F : Sym (Idx.single (Fin n)) Idx.one) (x : Fin n → T.H) (t : ℝ) (z : T.H) :
    ‖outVec 𝒞 F x t - T.toFam (T.U (0, 0, t) z)‖ = ‖symOp 𝒞 F t (T.evol t (HT.tp x)) - Em.emb Unit (up T z)‖ := by
  have h1 : T.toFam (T.U (0, 0, t) z) = T.evolF Idx.one (-t) (T.toFam z) := by rw [evolF_toFam, neg_neg]
  rw [outVec_eq, h1, ← map_sub, norm_evolF, symOp_apply, ← map_sub, LinearIsometry.norm_map]
  set f := 𝒞.op t (wide P t _) (F.scaled t) (oneFam (T.evol t (HT.tp x)))
  have h2 : f - T.toFam z = T.toFam ((up T).symm (valOne f - up T z)) := by
    rw [map_sub, LinearIsometryEquiv.symm_apply_apply, map_sub, toFam_of_valOne]
  rw [h2, norm_toFam, LinearIsometryEquiv.norm_map]

lemma evol_tp (t : ℝ) (x : Fin n → T.H) : T.evol t (HT.tp x) = HT.tp fun i => T.U (0, 0, -t) (x i) := by rw [ScalingLimit.evol, HT.map_tp]

variable (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P) {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H}

/-- **The comparison.** The operator of the symbol on the evolution of the particle states is close to the products of all localized approximations, and it has in the limit the norm of the product of the particle states. -/
theorem out_compare (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hn : 0 < n) (h : Adapted T D K x) {P : CalcParam} (hm : P.m = T.m) {M : ℕ → ℝ} {F : Sym (Idx.single (Fin n)) Idx.one}
    (hF : ∀ t ≥ 1, IsSym P M t 1 (F.scaled t)) {V : Fin n → Set (ℝ × ℝ)} (hV : ∀ i, IsOpen (V i) ∧ K i ⊆ V i)
    (hone : ∀ (o : Equiv.Perm (Fin n)) (u : Fin n → Unit) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (l i).2.2 ∈ V (o i)) → F () () n o u l = 1)
    {y : Fin n → ℝ} (hy : ∀ i, T.m ≤ y i) (hyP : 2 * ∑ i, y i ≤ P.Y) (hE : ∀ i, T.spec (x i) {k | y i < k.2.2} = 0) :
    (∀ A, T.Localizes atTop D x A → Tendsto (fun t => ‖outVec (𝒦 P hm) F x t - T.toFam (T.U (0, 0, t) (T.vecOf (LocalFunctional.product (A t))))‖) atTop (nhds 0)) ∧
      Tendsto (fun t => ‖outVec (𝒦 P hm) F x t‖) atTop (nhds (∏ i, ‖x i‖)) := by
  have hb : ∀ i, Bornology.IsBounded (D i) := fun i => (h.region i).2.1
  obtain ⟨d, hd0, hd⟩ := exists_dist hb h.disjoint
  obtain ⟨r1, r2⟩ := symOp_particles 𝒦 h𝒦 hIn hω hn hm hF (D := D) (V := V) (K := K) (fun i => ⟨(h.region i).1, (h.region i).2.1⟩) hd0 hd (fun i => ⟨(h.velocity i).1, (h.region i).2.2⟩) hV hone hy hyP
    h.particle (fun i => (h.velocity i).2.1) hE
  refine ⟨fun A hA => ?_, ?_⟩
  · have r3 := product_near Em hIn hω hb hd0 hd hA
    have r4 := r1.add r3
    rw [add_zero] at r4
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) r4
    rw [norm_outVec_sub, evol_tp, norm_sub_rev (Em.emb Unit (up T (T.vecOf (LocalFunctional.product (A t)))))]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have r5 := r1.add (tendsto_iff_norm_sub_tendsto_zero.1 r2)
    rw [add_zero] at r5
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) r5
    rw [norm_outVec]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ‖S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (Em.emb (Fin n) (T.evol t (HT.tp x)))‖ _).trans (add_le_add ?_ le_rfl)
    exact abs_norm_sub_norm_le _ _

/-- The parameters of the calculus for given energies and distances. -/
lemma exists_param {m Y e : ℝ} (hm : 0 < m) (hY : m ≤ Y) (he : 0 < e) : ∃ P : CalcParam, P.m = m ∧ P.Y = Y ∧ P.ε₂ = e := by
  have h1 : 0 < 1000 * (1 + Y / m) ^ 4 := by
    have : 0 < Y / m := div_pos (hm.trans_le hY) hm
    positivity
  exact ⟨{ m := m, Y := Y, δ := (1000 * (1 + Y / m) ^ 4)⁻¹, ε₀ := e / 4, ε₂ := e, m_pos := hm, Y_large := hY, δ_pos := inv_pos.2 h1, δ_small := (inv_mul_cancel₀ h1.ne').le, ε₀_pos := by linarith, ε₀_small := by linarith }, rfl, rfl, rfl⟩

/-- Particle states are orthogonal to the vacuum. -/
lemma particles_vac {u : T.H} (hu : u ∈ T.particles) : ⟪T.vac, u⟫_ℂ = 0 := by
  have h1 : T.particles ≤ (ℂ ∙ T.vac)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ v hv => ?_) (Submodule.isClosed_orthogonal _)
    have hmeas : MeasurableSet {k | mass k ∈ ({μ} : Set ℝ)} := HR.measurable_shell μ
    have hv' := (HR.mem_massSpace T (measurableSet_singleton μ) v).1 hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hv', ← T.E_symm _ hmeas]
    have h2 : T.E {k | mass k ∈ ({μ} : Set ℝ)} T.vac = 0 := by
      refine HR.E_eq_zero T hmeas ?_
      rw [spec_vac, Measure.dirac_apply' _ hmeas]
      have h3 : (0 : Vec3) ∉ {k | mass k ∈ ({μ} : Set ℝ)} := fun h4 => (ne_of_lt (show (0 : ℝ) < μ from hμ)) (HR.mass_zero.symm.trans h4)
      exact Set.indicator_of_notMem h3 _
    rw [h2, inner_zero_left]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (h1 hu)

/-- A functional without tests and with the value one gives the vacuum. -/
lemma vecOf_vac (B : LocalFunctional) (hd : B.d = 0) (hB : ∀ y, B.F y = 1) : T.vecOf B = T.vac := by
  obtain ⟨d, f, F, h1, h2, h3⟩ := B
  simp only at hd hB
  subst hd
  have h4 : F = fun _ => 1 := funext hB
  subst h4
  exact T.locVec_one f

end IsingCompleteness.VelMain
