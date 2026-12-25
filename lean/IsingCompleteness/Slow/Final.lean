-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalTowers
public import IsingCompleteness.Velocity.Main

/-!
# Slow states are particles, and the masses are discrete (Sections 6.6 and 6.7 of the paper)

Both theorems follow from the steps of the towers (`Slow/FinalTowers.lean`) by `Slow/Steps.lean` (the tower output), `Slow/FinalEnd.lean` (the masses are near finitely many sums of masses of particles), `Slow/FinalSum.lean` and `Slow/FinalDiscrete.lean`.
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

open Fin6 in
/-- **Theorem 6.15: every slow vector is a sum of eigenvectors of the mass operator.** -/
theorem slow_isParticle (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (X : Wigner T) (c₀ : ℝ) (hc₀ : 0 < c₀) : ∀ u, IsSlow 𝒦 c₀ u → u ∈ T.particles := by
  intro u hu
  rcases eq_or_ne u 0 with rfl | hu0
  · exact Submodule.zero_mem _
  obtain ⟨y, hy, hslow⟩ := slowAt_of_isSlow hu T.m
  obtain ⟨P, 𝒞, Z, C₃, L, hL, h1, h2, h3, h4, h5⟩ := exists_towers 𝒦 h𝒦 hIn hω X hc₀ hy
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
  set v : T.H := ((‖u‖⁻¹ : ℝ) : ℂ) • u with hv
  have hv1 : ‖v‖ ≤ 1 := by rw [hv, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  obtain ⟨𝒰, C₁, -, hC₁, hout⟩ := towerOutput_of_steps X 𝒦 c₀ y 𝒞 Z C₃ L hL h1 h2 h3 h4 h5 (fun _ => v) (fun _ => hv1) (fun _ => hslow.smul _)
  have hmem : v ∈ T.particles := by
    refine mem_particles v fun ε hε => ?_
    obtain ⟨F, hF, hg⟩ := end_sum X 𝒰 _ _ _ C₁ hC₁ _ hout hε
    refine ⟨F, fun μ hμ => ?_, fun g V a1 a2 a3 a4 a5 => ?_⟩
    · obtain ⟨s, h6, -, h7, rfl⟩ := hF μ hμ
      obtain ⟨m, hm⟩ := Multiset.card_pos_iff_exists_mem.1 (lt_of_lt_of_le zero_lt_one h6)
      obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hm
      rw [Multiset.sum_cons]
      exact add_pos_of_pos_of_nonneg (h7 m hm).1 (Multiset.sum_nonneg fun x hx => (h7 x (Multiset.mem_cons_of_mem hx)).1.le)
    · obtain ⟨n, hn⟩ := (hg g V a1 a2 a3 a4 a5).exists
      exact hn
  have huv : u = ((‖u‖ : ℝ) : ℂ) • v := by
    rw [hv, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn, Complex.ofReal_one, one_smul]
  rw [huv]; exact Submodule.smul_mem _ _ hmem

open Fin6 VelMain in
/-- Particle states with a common bound `y` of the energies are slow with this bound. (For a given bound `y` of the energies.) -/
theorem particle_slowAt (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {x : T.H} (hx : x ∈ T.particles) {y : ℝ} (hy : T.spec x {k | y < k.2.2} = 0) : SlowAt 𝒦 1 y x := by
  refine ⟨(particle_isSlow_aux 𝒦 hIn hω hx ⟨y, hy⟩).1, hy, fun ε hε Z P hP c C h hY hε₂ => ?_⟩
  obtain ⟨D, hD, hmem⟩ := slow_closed (𝒦 P hP) h hε hε₂
  have hA : MeasurableSet {k : Vec3 | k.2.2 ≤ y} := measurableSet_le (by fun_prop) measurable_const
  have h1 : T.particles ≤ D.comap (T.E {k : Vec3 | k.2.2 ≤ y}).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun μ hμ u hu => ?_) (hD.preimage (T.E {k : Vec3 | k.2.2 ≤ y}).continuous)
    have hu' := (HR.mem_massSpace T (measurableSet_singleton μ) u).1 hu
    refine (hmem _).2 (slowOp_shell (𝒦 P hP) hIn hω h hε hε₂ (y := y) (μ := μ) ?_ hμ ?_ ?_)
    · have hY0 := P.m_pos.trans_le P.Y_large
      linarith
    · change T.E {k | mass k ∈ ({μ} : Set ℝ)} (T.E {k : Vec3 | k.2.2 ≤ y} u) = T.E {k : Vec3 | k.2.2 ≤ y} u
      rw [HR.E_comm T (HR.measurable_shell μ) hA, hu']
    · change T.spec (T.E {k : Vec3 | k.2.2 ≤ y} u) {k | y < k.2.2} = 0
      rw [HR.spec_E_apply T hA (measurableSet_lt measurable_const (by fun_prop))]
      have h2 : {k : Vec3 | y < k.2.2} ∩ {k : Vec3 | k.2.2 ≤ y} = ∅ := Set.eq_empty_of_forall_notMem fun k hk => lt_irrefl _ (lt_of_lt_of_le (show y < k.2.2 from hk.1) (show k.2.2 ≤ y from hk.2))
      rw [h2, measure_empty]
  have h3 : T.E {k : Vec3 | k.2.2 ≤ y} x = x := HR.E_fix T hA (measure_mono_null (fun k (hk : ¬ k.2.2 ≤ y) => show y < k.2.2 from not_le.1 hk) hy)
  have h4 : T.E {k : Vec3 | k.2.2 ≤ y} x ∈ D := h1 hx
  rw [h3] at h4
  exact (hmem x).1 h4

open Fin6 in
/-- **Corollary 6.16.** -/
theorem masses_discrete (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (X : Wigner T) : T.MassesDiscrete := by
  refine masses_of_towers X fun u y hu hp hy hfade => ?_
  obtain ⟨P, 𝒞, Z, C₃, L, hL, h1, h2, h3, h4, h5⟩ := exists_towers 𝒦 h𝒦 hIn hω X one_pos (le_max_right y T.m)
  obtain ⟨𝒰, C₁, h𝒰, hC₁, hout⟩ := towerOutput_of_steps X 𝒦 1 (max y T.m) 𝒞 Z C₃ L hL h1 h2 h3 h4 h5 u hu fun n => (particle_slowAt 𝒦 hIn hω (hp n) (hy n)).mono (le_max_left _ _)
  refine ⟨𝒰, P.Y, maxF P, C₁, h𝒰, hC₁, fun ε hε => ?_⟩
  obtain ⟨t, ht, hb, hcp, hrest⟩ := hout ε hε
  refine ⟨t, ht, hb, hcp, fun N₁ η g hG hK a1 a2 a3 a4 a5 => ?_⟩
  filter_upwards [hrest N₁ η g hG hK a1 a2 a3 a4 a5] with n hn
  obtain ⟨J, w, t₀, b1, b2, b3, b4, b5⟩ := hn
  exact ⟨J, w, t₀, b1, b2, b3, fun _ => b4 hfade, b5⟩

end

end IsingCompleteness
