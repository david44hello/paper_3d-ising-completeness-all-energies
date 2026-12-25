-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.Localizes
public import IsingCompleteness.Velocity.OutJoin

/-!
# Every localized approximation gives the same limit (Lemma 5.20)

The proof uses the calculus for smaller parameters `ε₀`, `ε₂` (`Compatible`). There all points of one factor near the state may be merged, so `hone` gives the value of the symbol (`rename_value` in `OutCore.lean`). The comparison with the localized approximations is `out_compare` in `OutJoin.lean`, the symbol is
`exists_symbol` in `OutSymbolMake.lean`.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n n' : ℕ}
variable {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H} {w w' : T.H}

variable {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- **Lemma 5.20 (i), (ii):** the limit exists, and it has the norm of the product. -/
theorem exists_out (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : Adapted T D K x) : ∃ w, IsOut T D x w ∧ ‖w‖ = ∏ i, ‖x i‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no particles: the vacuum
    refine ⟨T.vac, fun A _ => ?_, by rw [T.vac_norm, Finset.univ_eq_empty, Finset.prod_empty]⟩
    have h1 : ∀ t, T.U (0, 0, t) (T.vecOf (LocalFunctional.product (A t))) = T.vac := fun t => by
      have hd : (LocalFunctional.product (A t)).d = 0 := Fin.sum_univ_zero fun i : Fin 0 => (A t i).d
      have hF : ∀ z, (LocalFunctional.product (A t)).F z = 1 := fun z => Fin.prod_univ_zero fun i : Fin 0 => (A t i).F fun j => z (finSigmaFinEquiv ⟨i, j⟩)
      rw [vecOf_vac _ hd hF, HR.U_vac]
    simp only [h1]
    exact tendsto_const_nhds
  have hm := T.m_pos
  -- bounds for the energies
  have hen : ∀ i, ∃ y : ℝ, T.m ≤ y ∧ T.spec (x i) {k | y < k.2.2} = 0 := fun i => by
    obtain ⟨y, hy⟩ := (h.velocity i).2.2
    exact ⟨max T.m y, le_max_left _ _, measure_mono_null (fun k hk => (le_max_right T.m y).trans_lt hk) hy⟩
  choose y hy hyE using hen
  have hsum : T.m ≤ ∑ i, y i := (hy ⟨0, hn⟩).trans (Finset.single_le_sum (f := y) (fun i _ => hm.le.trans (hy i)) (Finset.mem_univ _))
  -- the cut, the symbol and the parameters
  obtain ⟨Z, c, C, hF⟩ := exists_farH T.m (8 * ∑ i, y i) hm (by linarith)
  obtain ⟨ε, hε, hε1, hsym⟩ := exists_symbol hn (D := D) (K := K) (fun i => ⟨(h.region i).1, (h.region i).2.1⟩) (fun i => ⟨(h.velocity i).1, (h.region i).2.2⟩) h.disjoint hF
  have hcε : 0 < c * ε := mul_pos hF.c_pos hε
  obtain ⟨P, hPm, hPY, hPε⟩ := exists_param hm (Y := 8 * ∑ i, y i) (by linarith) (e := c * ε / 8) (by positivity)
  obtain ⟨M, F, V, hInS, hV, hone, -⟩ := hsym P hPm hPY (by rw [hPε]; linarith)
  have hcut : CutFits Z P c C := by
    refine ⟨hF.c_pos, hF.c_le, hF.C_ge, ?_, ?_, by rw [hPm, hPY]; exact hF.noise⟩
    · rw [hPm, hPY]; exact hF.far
    · rw [hPε]
      have := mul_le_of_le_one_right hF.c_pos.le hε1
      linarith
  -- the limit
  have hvac : ∀ i, ⟪T.vac, x i⟫_ℂ = 0 := fun i => particles_vac (h.particle i)
  have hocc : T.Occupied (T.comp1 (T.famSingle (Idx.single (Fin n)) () (HT.tp x : T.HH (Fin n)))) := by
    have h1 : T.Occupied (T.comp1 (oneFam (HT.tp x : T.HH (Fin n)))) := by rw [single_apply]; exact occupied_tp hvac
    exact h1
  have hEn : EnergiesIn (T.stepH (Fin n)) (Set.Iic (P.Y / 8)) (T.comp1 (T.famSingle (Idx.single (Fin n)) () (HT.tp x : T.HH (Fin n)))) := by
    have h1 : EnergiesIn (T.stepH (Fin n)) (Set.Iic (P.Y / 8)) (T.comp1 (oneFam (HT.tp x : T.HH (Fin n)))) := by
      have h2 : P.Y / 8 = ∑ i, y i := by rw [hPY]; ring
      rw [single_apply, h2]
      exact energiesIn_tp hyE
    exact h1
  obtain ⟨v, hv⟩ := velocity_limit (𝒦 P hPm) hIn hω hPm hcut {ε} (fun e he => by
    rw [Finset.mem_singleton.1 he]; exact ⟨hε, hε1, by rw [hPε]; linarith⟩) M (Fin n) Unit F hInS (T.famSingle (Idx.single (Fin n)) () (HT.tp x : T.HH (Fin n))) hocc hEn
  have hv' : Tendsto (fun t => outVec (𝒦 P hPm) F x t) atTop (nhds (v : T.Fam Idx.one)) := hv
  obtain ⟨r1, r2⟩ := out_compare 𝒦 h𝒦 hIn hω hn h hPm (fun t ht => (hInS.sym t ht).1) hV hone hy (by rw [hPY]; linarith) hyE
  set w : T.H := (up T).symm (valOne v) with hw
  have hwv : T.toFam w = v := toFam_of_valOne v
  refine ⟨w, fun A hA => ?_, ?_⟩
  · have r3 := r1 A hA
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have r4 := r3.add (tendsto_iff_norm_sub_tendsto_zero.1 hv')
    rw [add_zero] at r4
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) r4
    rw [← norm_toFam, map_sub, hwv, norm_sub_rev (outVec (𝒦 P hPm) F x t)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  · rw [← norm_toFam, hwv]
    exact tendsto_nhds_unique hv'.norm r2

/-- **Lemma 5.20 (iii):** the outgoing state as a limit of operators of the calculus. The symbol `F` gives all points the same label, it is one if there is one point in each factor, near the velocities that occur, and it vanishes unless the points of the factor `i` lie in `D i`. -/
theorem out_formula (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hn : 0 < n) (h : Adapted T D K x) (hw : IsOut T D x w)
    {Z : Cut} {P : CalcParam} {c C : ℝ} (hm : P.m = T.m) (hZ : CutFits Z P c C) (εs : Finset ℝ) (hεs : ∀ ε ∈ εs, 0 < ε ∧ ε ≤ 1 ∧ 8 * P.ε₂ ≤ c * ε) (M : ℕ → ℝ) (F : Sym (Idx.single (Fin n)) Idx.one) (hF : InS Z P εs M F)
    (hE : EnergiesIn (T.stepH (Fin n)) (Set.Iic (P.Y / 8)) (HT.tp x)) (V : Fin n → Set (ℝ × ℝ)) (hV : ∀ i, IsOpen (V i) ∧ K i ⊆ V i)
    (hone : ∀ (o : Equiv.Perm (Fin n)) (t : Fin n → Unit) (l : Fin n → Pt), Room P.m P.Y (1 / 6) l → (∀ i, toPlane (l i).2.2 ∈ V (o i)) → F () () n o t l = 1)
    (hzero : ∀ (k : ℕ) (o : Fin k → Fin n) (t : Fin k → Unit) (l : Fin k → Pt), F () () k o t l ≠ 0 → ∀ i, toPlane (l i).2.2 ∈ D (o i)) :
    Tendsto (fun t : ℝ => T.evolF Idx.one (-t) ((𝒦 P hm).op t (wide P t _) (F.scaled t) (T.evolF (Idx.single (Fin n)) t (T.famSingle (Idx.single (Fin n)) () (HT.tp x : T.HH (Fin n)))))) atTop (nhds (T.toFam w)) := by
  change Tendsto (fun t => outVec (𝒦 P hm) F x t) atTop (nhds (T.toFam w))
  obtain ⟨A, hA⟩ := exists_localizes hIn h
  have hlim := hw A hA
  by_cases hx0 : ∃ i, x i = 0
  · -- one of the vectors is zero, so everything is zero
    obtain ⟨i, hi⟩ := hx0
    have htp : (HT.tp x : T.HH (Fin n)) = 0 := by
      rw [← norm_eq_zero, HT.norm_tp]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, norm_zero])
    obtain ⟨d, hd0, hd⟩ := exists_dist (fun i => (h.region i).2.1) h.disjoint
    have r1 := product_near Em hIn hω (fun i => (h.region i).2.1) hd0 hd hA
    have r2 : ∀ t : ℝ, (HT.tp fun i => T.U (0, 0, -t) (x i) : T.HH (Fin n)) = 0 := fun t => by rw [← evol_tp, htp, map_zero]
    have r3 : Tendsto (fun t : ℝ => ‖T.U (0, 0, t) (T.vecOf (LocalFunctional.product (A t)))‖) atTop (nhds 0) := by
      refine r1.congr fun t => ?_
      rw [r2, map_zero, map_zero, sub_zero, LinearIsometry.norm_map, LinearIsometryEquiv.norm_map, T.U_norm]
    have hw0 : w = 0 := norm_eq_zero.1 (tendsto_nhds_unique hlim.norm r3)
    have r4 : ∀ t : ℝ, outVec (𝒦 P hm) F x t = 0 := fun t => norm_eq_zero.1 (by rw [norm_outVec, htp, map_zero, map_zero, norm_zero])
    rw [hw0, map_zero]
    exact tendsto_const_nhds.congr fun t => (r4 t).symm
  · push Not at hx0
    have hvac : ∀ i, ⟪T.vac, x i⟫_ℂ = 0 := fun i => particles_vac (h.particle i)
    obtain ⟨y, hy, hyP⟩ := exists_bounds hE hx0 hvac fun i => (h.velocity i).2.2
    have hY0 : 0 < P.Y := P.m_pos.trans_le P.Y_large
    obtain ⟨r1, -⟩ := out_compare 𝒦 h𝒦 hIn hω hn h hm (fun t ht => (hF.sym t ht).1) hV hone (fun i => (hy i).1) (by linarith) fun i => (hy i).2
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    have r4 := (r1 A hA).add (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
    rw [add_zero] at r4
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) r4
    rw [← norm_toFam (T.U (0, 0, t) (T.vecOf (LocalFunctional.product (A t))) - w), map_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end

end IsingCompleteness.VelMain
