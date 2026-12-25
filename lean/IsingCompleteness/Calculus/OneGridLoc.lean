-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.OneGridEmb

/-!
# Localization of vectors, and the parts of a vector that are good for one grid

`out B f` is the norm of the part of `f` outside of the region `B`. `QlAt` collects the two locality estimates for one step `s` with one error `ε`. The part number `j` of a vector for good sets `G 0, G 1, …` of the plane is `F E_{G_j} (1 - E_{G_{j-1}}) ⋯ (1 - E_{G_0}) E_B F`
with a cutoff `F` of the energy.
-/

@[expose] public section

namespace IsingCompleteness.OG
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

section loc
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-- The norm of the part outside of the region. -/
noncomputable def out (B : Set (ι × Plane)) (f : S.KK ω ι) : ℝ := ‖f - S.KE ω B f‖

theorem out_nonneg (B : Set (ι × Plane)) (f : S.KK ω ι) : 0 ≤ out B f := norm_nonneg _

theorem out_le (B : Set (ι × Plane)) (f : S.KK ω ι) : out B f ≤ ‖f‖ := sub_KE_norm_le B f

theorem out_mono {A B : Set (ι × Plane)} (h : A ⊆ B) (f : S.KK ω ι) : out B f ≤ out A f := sub_KE_mono h f

theorem out_add (B : Set (ι × Plane)) (f g : S.KK ω ι) : out B (f + g) ≤ out B f + out B g := by
  unfold out
  rw [map_add, add_sub_add_comm]
  exact norm_add_le _ _

/-- The region lies in one ball of radius `R` in every copy. -/
def InBalls (R : ℝ) (A : Set (ι × Plane)) : Prop := ∃ z : ι → Plane, A ⊆ {x | dist x.2 (z x.1) ≤ R}

omit [Fintype ι] in
theorem InBalls.mono {R R' : ℝ} {A A' : Set (ι × Plane)} (h : InBalls R A) (hA : A' ⊆ A) (hR : R ≤ R') : InBalls R' A' := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, fun x hx => le_trans (show dist x.2 (z x.1) ≤ R from hz (hA hx)) hR⟩

omit [Fintype ι] in
theorem InBalls.nbhd {R s : ℝ} {A : Set (ι × Plane)} (h : InBalls R A) : InBalls (R + s) (IsingCompleteness.nbhd s A) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hx
  have h1 : dist y (z x.1) ≤ R := hz hy
  change dist x.2 (z x.1) ≤ R + s
  linarith [dist_triangle x.2 y (z x.1)]

theorem InBalls.bounded {R : ℝ} {A : Set (ι × Plane)} (h : InBalls R A) : Bornology.IsBounded (Prod.snd '' A) := by
  obtain ⟨z, hz⟩ := h
  refine (Bornology.isBounded_iUnion.2 fun i : ι => (Metric.isBounded_closedBall (x := z i) (r := R))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_iUnion.2 ⟨x.1, hz hx⟩

omit [Fintype ι] in
theorem nbhd_nbhd (s t : ℝ) (A : Set (ι × Plane)) : nbhd s (nbhd t A) ⊆ nbhd (s + t) A := by
  rintro x ⟨y, ⟨z, hz, hyz⟩, hxy⟩
  exact ⟨z, hz, by have := dist_triangle x.2 y z; simp only at hyz; linarith⟩

omit [Fintype ι] in
theorem nbhd_mono {s t : ℝ} {A B : Set (ι × Plane)} (hst : s ≤ t) (h : A ⊆ B) : nbhd s A ⊆ nbhd t B := by
  rintro x ⟨y, hy, hxy⟩
  exact ⟨y, h hy, hxy.trans hst⟩

variable (S ω) in
/-- The locality estimates for one step `s` with the error `ε`, for regions in balls of radius `R` and at most `n₁` factors. -/
structure QlAt (n₁ : ℕ) (ε s R : ℝ) (Ψ : Set (ℝ → ℝ)) : Prop where
  s_nonneg : 0 ≤ s
  ε_nonneg : 0 ≤ ε
  cut : ∀ (ι : Type) [Fintype ι] (A X X' : Set (ι × Plane)), Fintype.card ι ≤ n₁ → InBalls R A → X' ⊆ X → (∀ x ∈ X, x ∉ X' → ∀ y, (x.1, y) ∈ A → s ≤ dist x.2 y) →
    ∀ f : S.KK ω ι, ‖S.KE ω X (S.KE ω A f) - S.KE ω X' (S.KE ω A f)‖ ≤ ε * ‖f‖
  fn : ∀ (ι : Type) [Fintype ι] (A : Set (ι × Plane)), Fintype.card ι ≤ n₁ → InBalls R A → ∀ ψ ∈ Ψ, ∀ f : S.KK ω ι, out (nbhd s A) (cutK S ω ψ ι (S.KE ω A f)) ≤ ε * ‖f‖

variable {n₁ : ℕ} {ε s R : ℝ} {Ψ : Set (ℝ → ℝ)} (hQ : QlAt S ω n₁ ε s R Ψ) (hι : Fintype.card ι ≤ n₁)
include hQ hι

/-- A conditional expectation of a localized vector is localized on the intersection. -/
theorem out_KE {A : Set (ι × Plane)} (hA : InBalls R A) (X : Set (ι × Plane)) (f : S.KK ω ι) : out (X ∩ nbhd s A) (S.KE ω X f) ≤ 2 * (ε * ‖f‖ + out A f) := by
  refine (sub_KE_le _ (S.KE ω (X ∩ nbhd s A) (S.KE ω A f)) (KE_idem _ _)).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have e : S.KE ω X f - S.KE ω (X ∩ nbhd s A) (S.KE ω A f) = (S.KE ω X (S.KE ω A f) - S.KE ω (X ∩ nbhd s A) (S.KE ω A f)) + S.KE ω X (f - S.KE ω A f) := by
    rw [map_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (KE_apply_le X _))
  exact hQ.cut ι A X _ hι hA Set.inter_subset_left (fun x hx hx' => Clus.not_mem_nbhd fun h => hx' ⟨hx, h⟩) f

variable {m Y Λ d e : ℝ} {ψ : ℝ → ℝ} (hψ : IsCut m Y Λ d e ψ) (hΨ : ψ ∈ Ψ)
include hψ hΨ

variable (Em : T.Embedding ω) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hm : 0 < m)
include hIn hω hm

/-- The cutoff of the energy and the projection to occupied vectors: `F`. -/
noncomputable def cutH (T : ScalingLimit S) (ψ : ℝ → ℝ) (ι : Type) [Fintype ι] : T.HH ι →L[ℂ] T.HH ι := (T.ecut ψ ι).comp T.occ

omit hQ hι hψ hΨ hIn hω hm in
theorem cutH_ap (ψ : ℝ → ℝ) (x : T.HH ι) : cutH T ψ ι x = T.ecut ψ ι (T.occ x) := rfl

omit hQ hι hΨ hIn hω hm in
theorem cutH_norm_le (x : T.HH ι) : ‖cutH T ψ ι x‖ ≤ ‖x‖ := (ecut_norm_le hψ _).trans (occ_norm_le x)

theorem out_cutH_back {A : Set (ι × Plane)} (hA : InBalls R A) (g : S.KK ω ι) : out (nbhd s A) (Em.emb ι (cutH T ψ ι (Em.back ι g))) ≤ ε * ‖g‖ + out A g := by
  rw [cutH_ap, ← ecut_occ hm hψ]
  refine (out_occ Em hIn.lattice hω _ _).trans ?_
  have e : Em.emb ι (T.ecut ψ ι (Em.back ι g)) = cutK S ω ψ ι (S.KE ω A g) + Em.emb ι (T.ecut ψ ι (Em.back ι (g - S.KE ω A g))) := by
    rw [← emb_ecut_back Em hIn hω hm hψ A hA.bounded g, ← map_add, ← map_add, ← map_add, add_sub_cancel]
  change out _ _ ≤ _
  rw [e]
  refine (out_add _ _ _).trans (add_le_add (hQ.fn ι A hι hA ψ hΨ g) ((out_le _ _).trans ?_))
  rw [(Em.emb ι).norm_map]
  exact (ecut_norm_le hψ _).trans (back_norm_le Em _)

end loc

/-! ### The parts -/

section parts
variable {S : ScalingSequence} {ω : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-- The points over a set of the plane, in every copy. -/
def ov (ι : Type) (X : Set Plane) : Set (ι × Plane) := {x | x.2 ∈ X}

/-- `(1 - E_{G_{j-1}}) ⋯ (1 - E_{G_0})`. -/
noncomputable def wK (S : ScalingSequence) (ω : Ultrafilter ℕ) (ι : Type) [Fintype ι] (G : ℕ → Set Plane) : ℕ → S.KK ω ι →L[ℂ] S.KK ω ι
  | 0 => ContinuousLinearMap.id ℂ _
  | j + 1 => (ContinuousLinearMap.id ℂ _ - S.KE ω (ov ι (G j))).comp (wK S ω ι G j)

theorem wK_succ (G : ℕ → Set Plane) (j : ℕ) (f : S.KK ω ι) : wK S ω ι G (j + 1) f = wK S ω ι G j f - S.KE ω (ov ι (G j)) (wK S ω ι G j f) := rfl

theorem wK_norm_le (G : ℕ → Set Plane) (j : ℕ) (f : S.KK ω ι) : ‖wK S ω ι G j f‖ ≤ ‖f‖ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [wK_succ]; exact (sub_KE_norm_le _ _).trans ih

end parts

end IsingCompleteness.OG
