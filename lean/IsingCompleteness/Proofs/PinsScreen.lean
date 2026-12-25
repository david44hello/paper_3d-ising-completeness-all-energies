-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Defs.Pairs
public import IsingCompleteness.Defs.Challenge

/-!
# Mixing with pinned spins: screening by a boundary (Lemma 2.1 of the paper)
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight of all rows that agree with `σ` on `A`. -/
noncomputable def margW (p : Row V → ℝ) (A : Finset V) (σ : Row V) : ℝ :=
  ∑ τ, if AgreeOn A σ τ then p τ else 0

/-- The logarithm that measures the dependence of the spins on `U` and on `D`, given those on `N`. -/
noncomputable def logDep (p : Row V → ℝ) (U D N : Finset V) (η : Row V) : ℝ :=
  Real.log (margW p (U ∪ D ∪ N) η * margW p N η / (margW p (U ∪ N) η * margW p (D ∪ N) η))

private lemma margW_pos {p : Row V → ℝ} (hp : ∀ σ, 0 < p σ) (A : Finset V) (σ : Row V) :
    0 < margW p A σ := by
  have hle : (if AgreeOn A σ σ then p σ else 0) ≤ margW p A σ :=
    Finset.single_le_sum (f := fun τ => if AgreeOn A σ τ then p τ else 0)
      (fun τ _ => by by_cases h : AgreeOn A σ τ <;> simp [h, le_of_lt (hp τ)])
      (Finset.mem_univ σ)
  have hself : AgreeOn A σ σ := fun _ _ => rfl
  rw [if_pos hself] at hle
  exact lt_of_lt_of_le (hp σ) hle

private lemma margW_congr_row {p : Row V → ℝ} {A : Finset V} {σ₁ σ₂ : Row V}
    (h : AgreeOn A σ₁ σ₂) : margW p A σ₁ = margW p A σ₂ := by
  unfold margW
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hiff : AgreeOn A σ₁ τ ↔ AgreeOn A σ₂ τ :=
    ⟨fun h1 x hx => (h x hx).symm.trans (h1 x hx),
     fun h2 x hx => (h x hx).trans (h2 x hx)⟩
  by_cases h1 : AgreeOn A σ₁ τ
  · rw [if_pos h1, if_pos (hiff.1 h1)]
  · rw [if_neg h1, if_neg (mt hiff.2 h1)]

private lemma splice_of_mem {A : Finset V} {σ τ : Row V} {x : V} (hx : x ∈ A) :
    splice A σ τ x = σ x := by
  simp [splice, hx]

private lemma splice_of_not_mem {A : Finset V} {σ τ : Row V} {x : V} (hx : x ∉ A) :
    splice A σ τ x = τ x := by
  simp [splice, hx]

private lemma splice_self (A : Finset V) (σ : Row V) : splice A σ σ = σ := by
  funext x
  by_cases hx : x ∈ A <;> simp [splice, hx]

private lemma splice_invol_left (A : Finset V) (σ τ : Row V) :
    splice A (splice A σ τ) (splice A τ σ) = σ := by
  funext x
  by_cases hx : x ∈ A <;> simp [splice, hx]

private lemma splice_invol_right (A : Finset V) (σ τ : Row V) :
    splice A (splice A τ σ) (splice A σ τ) = τ := by
  funext x
  by_cases hx : x ∈ A <;> simp [splice, hx]

private noncomputable def swapSplice (A : Finset V) : Row V × Row V ≃ Row V × Row V where
  toFun p := (splice A p.1 p.2, splice A p.2 p.1)
  invFun p := (splice A p.1 p.2, splice A p.2 p.1)
  left_inv p := Prod.ext (splice_invol_left A p.1 p.2) (splice_invol_right A p.1 p.2)
  right_inv p := Prod.ext (splice_invol_left A p.1 p.2) (splice_invol_right A p.1 p.2)

private noncomputable def countAgree (A : Finset V) : ℝ :=
  ∑ τ : Row V, if AgreeOn A (fun _ => false) τ then (1 : ℝ) else 0

private def flipDiff (σ : Row V) : Row V ≃ Row V where
  toFun τ x := if σ x then !τ x else τ x
  invFun τ x := if σ x then !τ x else τ x
  left_inv τ := by funext x; dsimp only; cases σ x <;> cases τ x <;> simp
  right_inv τ := by funext x; dsimp only; cases σ x <;> cases τ x <;> simp

private lemma sum_agree_one (A : Finset V) (σ : Row V) :
    (∑ τ : Row V, if AgreeOn A σ τ then (1 : ℝ) else 0) = countAgree A := by
  unfold countAgree
  refine Fintype.sum_equiv (flipDiff σ) _ _ fun τ => ?_
  have hiff : AgreeOn A σ τ ↔ AgreeOn A (fun _ => false) (flipDiff σ τ) := by
    refine forall₂_congr fun x _ => ?_
    cases h1 : σ x <;> cases h2 : τ x <;> simp [flipDiff, h1, h2]
  by_cases h : AgreeOn A σ τ
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg (mt hiff.2 h)]

private lemma countAgree_pos (A : Finset V) : 0 < countAgree A :=
  margW_pos (p := fun _ : Row V => (1 : ℝ)) (fun _ => zero_lt_one) A (fun _ => false)

private lemma sum_margW_union (p : Row V → ℝ) (A X : Finset V) (σ : Row V) :
    (∑ ρ : Row V, if AgreeOn A σ ρ then margW p (A ∪ X) ρ else 0) =
      margW p A σ * countAgree (A ∪ X) := by
  have h1 : (∑ ρ : Row V, if AgreeOn A σ ρ then margW p (A ∪ X) ρ else 0) =
      ∑ ρ : Row V, ∑ τ : Row V,
        if AgreeOn A σ ρ ∧ AgreeOn (A ∪ X) ρ τ then p τ else 0 := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    unfold margW
    by_cases hρ : AgreeOn A σ ρ
    · rw [if_pos hρ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hτ : AgreeOn (A ∪ X) ρ τ <;> simp [hρ, hτ]
    · rw [if_neg hρ]
      symm
      refine Finset.sum_eq_zero fun τ _ => ?_
      simp [hρ]
  rw [h1, Finset.sum_comm]
  have h2 : (∑ τ : Row V, ∑ ρ : Row V,
      if AgreeOn A σ ρ ∧ AgreeOn (A ∪ X) ρ τ then p τ else 0) =
      ∑ τ : Row V, (if AgreeOn A σ τ then p τ else 0) * countAgree (A ∪ X) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hiff : ∀ ρ : Row V,
        (AgreeOn A σ ρ ∧ AgreeOn (A ∪ X) ρ τ) ↔ (AgreeOn A σ τ ∧ AgreeOn (A ∪ X) τ ρ) := by
      intro ρ
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨fun x hx => (ha x hx).trans (hb x (Finset.mem_union_left X hx)),
          fun x hx => (hb x hx).symm⟩
      · rintro ⟨ha, hb⟩
        exact ⟨fun x hx => (ha x hx).trans (hb x (Finset.mem_union_left X hx)),
          fun x hx => (hb x hx).symm⟩
    calc
      (∑ ρ : Row V, if AgreeOn A σ ρ ∧ AgreeOn (A ∪ X) ρ τ then p τ else 0)
        = ∑ ρ : Row V, if AgreeOn A σ τ ∧ AgreeOn (A ∪ X) τ ρ then p τ else 0 := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            by_cases h : AgreeOn A σ ρ ∧ AgreeOn (A ∪ X) ρ τ
            · rw [if_pos h, if_pos ((hiff ρ).1 h)]
            · rw [if_neg h, if_neg (mt (hiff ρ).2 h)]
      _ = (if AgreeOn A σ τ then p τ else 0) *
            ∑ ρ : Row V, if AgreeOn (A ∪ X) τ ρ then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            by_cases hτ : AgreeOn A σ τ <;> by_cases hρ : AgreeOn (A ∪ X) τ ρ <;> simp [hτ, hρ]
      _ = (if AgreeOn A σ τ then p τ else 0) * countAgree (A ∪ X) := by
            rw [sum_agree_one]
  rw [h2, ← Finset.sum_mul]
  rfl

private lemma margW_factor {p q out : Row V → ℝ} (hfac : ∀ σ, p σ = q σ * out σ)
    {I B : Finset V} (hIB : Disjoint I B)
    (hqdep : DependsOnSites (I ∪ B) q) (hodep : DependsOnSites Iᶜ out)
    (A : Finset V) (σ : Row V) :
    margW p (A ∪ B) σ * countAgree B =
      margW q ((A ∩ I) ∪ B) σ * margW out ((A \ I) ∪ B) σ := by
  symm
  calc
    margW q ((A ∩ I) ∪ B) σ * margW out ((A \ I) ∪ B) σ
      = ∑ x : Row V × Row V,
          if AgreeOn ((A ∩ I) ∪ B) σ x.1 ∧ AgreeOn ((A \ I) ∪ B) σ x.2
          then q x.1 * out x.2 else 0 := by
          unfold margW
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun τ₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ₂ _ => ?_
          by_cases h1 : AgreeOn ((A ∩ I) ∪ B) σ τ₁ <;>
            by_cases h2 : AgreeOn ((A \ I) ∪ B) σ τ₂ <;> simp [h1, h2]
    _ = ∑ y : Row V × Row V,
          if AgreeOn (A ∪ B) σ y.1 ∧ AgreeOn B σ y.2 then p y.1 else 0 := by
          refine Fintype.sum_equiv (swapSplice I) _ _ fun x => ?_
          change (if AgreeOn ((A ∩ I) ∪ B) σ x.1 ∧ AgreeOn ((A \ I) ∪ B) σ x.2
              then q x.1 * out x.2 else 0) =
            (if AgreeOn (A ∪ B) σ (splice I x.1 x.2) ∧ AgreeOn B σ (splice I x.2 x.1)
              then p (splice I x.1 x.2) else 0)
          have hcond :
              (AgreeOn ((A ∩ I) ∪ B) σ x.1 ∧ AgreeOn ((A \ I) ∪ B) σ x.2) ↔
              (AgreeOn (A ∪ B) σ (splice I x.1 x.2) ∧ AgreeOn B σ (splice I x.2 x.1)) := by
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨fun v hv => ?_, fun v hvB => ?_⟩
              · rcases Finset.mem_union.1 hv with hvA | hvB
                · by_cases hvI : v ∈ I
                  · rw [splice_of_mem hvI]
                    exact h1 v (Finset.mem_union_left B (Finset.mem_inter.2 ⟨hvA, hvI⟩))
                  · rw [splice_of_not_mem hvI]
                    exact h2 v (Finset.mem_union_left B (Finset.mem_sdiff.2 ⟨hvA, hvI⟩))
                · have hvI : v ∉ I := Finset.disjoint_right.1 hIB hvB
                  rw [splice_of_not_mem hvI]
                  exact h2 v (Finset.mem_union_right _ hvB)
              · have hvI : v ∉ I := Finset.disjoint_right.1 hIB hvB
                rw [splice_of_not_mem hvI]
                exact h1 v (Finset.mem_union_right _ hvB)
            · rintro ⟨h1, h2⟩
              refine ⟨fun v hv => ?_, fun v hv => ?_⟩
              · rcases Finset.mem_union.1 hv with hvAI | hvB
                · rcases Finset.mem_inter.1 hvAI with ⟨hvA, hvI⟩
                  have h := h1 v (Finset.mem_union_left B hvA)
                  rwa [splice_of_mem hvI] at h
                · have hvI : v ∉ I := Finset.disjoint_right.1 hIB hvB
                  have h := h2 v hvB
                  rwa [splice_of_not_mem hvI] at h
              · rcases Finset.mem_union.1 hv with hvAI | hvB
                · rcases Finset.mem_sdiff.1 hvAI with ⟨hvA, hvI⟩
                  have h := h1 v (Finset.mem_union_left B hvA)
                  rwa [splice_of_not_mem hvI] at h
                · have hvI : v ∉ I := Finset.disjoint_right.1 hIB hvB
                  have h := h1 v (Finset.mem_union_right A hvB)
                  rwa [splice_of_not_mem hvI] at h
          by_cases hx : AgreeOn ((A ∩ I) ∪ B) σ x.1 ∧ AgreeOn ((A \ I) ∪ B) σ x.2
          · rw [if_pos hx, if_pos (hcond.1 hx), hfac]
            have hqeq : q x.1 = q (splice I x.1 x.2) := by
              refine hqdep _ _ fun v hv => ?_
              rcases Finset.mem_union.1 hv with hvI | hvB
              · rw [splice_of_mem hvI]
              · have hvI : v ∉ I := Finset.disjoint_right.1 hIB hvB
                rw [splice_of_not_mem hvI]
                exact (hx.1 v (Finset.mem_union_right _ hvB)).symm.trans
                  (hx.2 v (Finset.mem_union_right _ hvB))
            have hoeq : out x.2 = out (splice I x.1 x.2) := by
              refine hodep _ _ fun v hv => ?_
              rw [splice_of_not_mem (Finset.mem_compl.1 hv)]
            rw [hqeq, hoeq]
          · rw [if_neg hx, if_neg (mt hcond.2 hx)]
    _ = margW p (A ∪ B) σ * countAgree B := by
          rw [Fintype.sum_prod_type]
          unfold margW
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [← sum_agree_one B σ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          by_cases h1 : AgreeOn (A ∪ B) σ y₁ <;> by_cases h2 : AgreeOn B σ y₂ <;> simp [h1, h2]

private lemma screening_cross_ratio (p q out : Row V → ℝ) (hp : ∀ σ, 0 < p σ)
    (hq : ∀ σ, 0 < q σ) (hfac : ∀ σ, p σ = q σ * out σ) (I B U D N : Finset V)
    (hIB : Disjoint I B) (hqdep : DependsOnSites (I ∪ B) q) (hodep : DependsOnSites Iᶜ out)
    (hU : U ⊆ I) (hD : Disjoint D (I ∪ B)) (Γ : ℝ)
    (hΓ : ∀ σ τ : Row V, AgreeOn (N ∩ (I ∪ B)) σ τ →
      Real.log (margW q (U ∪ B ∪ N ∩ I) σ * margW q (U ∪ B ∪ N ∩ I) τ /
        (margW q (U ∪ B ∪ N ∩ I) (splice U σ τ) *
          margW q (U ∪ B ∪ N ∩ I) (splice U τ σ))) ≤ Γ)
    {σ τ : Row V} (hστ : AgreeOn N σ τ) :
    margW p (U ∪ D ∪ N) σ * margW p (U ∪ D ∪ N) τ ≤
      Real.exp Γ *
        (margW p (U ∪ D ∪ N) (splice U σ τ) * margW p (U ∪ D ∪ N) (splice U τ σ)) := by
  have hout : ∀ ρ, 0 < out ρ := fun ρ => pos_of_mul_pos_right (hfac ρ ▸ hp ρ) (hq ρ).le
  set A : Finset V := U ∪ D ∪ N
  set S_Q : Finset V := U ∪ B ∪ N ∩ I
  set S_O : Finset V := (A \ I) ∪ B
  set K : ℝ := countAgree (A ∪ B) * countAgree B
  have hK_pos : 0 < K := mul_pos (countAgree_pos _) (countAgree_pos _)
  have hDI : Disjoint D I := Disjoint.mono_right Finset.subset_union_left hD
  have hSQ : (A ∩ I) ∪ B = S_Q := by
    ext x
    simp only [A, S_Q, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨(hxU | hxD) | hxN, hxI⟩ | hxB)
      · exact Or.inl (Or.inl hxU)
      · exact absurd hxI (Finset.disjoint_left.1 hDI hxD)
      · exact Or.inr ⟨hxN, hxI⟩
      · exact Or.inl (Or.inr hxB)
    · rintro ((hxU | hxB) | ⟨hxN, hxI⟩)
      · exact Or.inl ⟨Or.inl (Or.inl hxU), hU hxU⟩
      · exact Or.inr hxB
      · exact Or.inl ⟨Or.inr hxN, hxI⟩
  have hSO_disj : Disjoint U S_O := by
    rw [Finset.disjoint_left]
    intro x hxU hx
    have hxI : x ∈ I := hU hxU
    rcases Finset.mem_union.1 hx with hx1 | hxB
    · exact (Finset.mem_sdiff.1 hx1).2 hxI
    · exact Finset.disjoint_left.1 hIB hxI hxB
  let F : Row V → ℝ := fun ρ => margW q S_Q ρ * margW out S_O ρ
  have hrep : ∀ ξ : Row V,
      margW p A ξ * K = ∑ ρ : Row V, if AgreeOn A ξ ρ then F ρ else 0 := by
    intro ξ
    calc
      margW p A ξ * K
        = (margW p A ξ * countAgree (A ∪ B)) * countAgree B := by rw [mul_assoc]
      _ = (∑ ρ : Row V, if AgreeOn A ξ ρ then margW p (A ∪ B) ρ else 0) * countAgree B := by
            rw [sum_margW_union]
      _ = ∑ ρ : Row V, if AgreeOn A ξ ρ then margW p (A ∪ B) ρ * countAgree B else 0 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            by_cases h : AgreeOn A ξ ρ <;> simp [h]
      _ = ∑ ρ : Row V, if AgreeOn A ξ ρ then F ρ else 0 := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            by_cases h : AgreeOn A ξ ρ
            · rw [if_pos h, if_pos h, margW_factor hfac hIB hqdep hodep A ρ, hSQ]
            · rw [if_neg h, if_neg h]
  have hprod : ∀ ξ₁ ξ₂ : Row V,
      (margW p A ξ₁ * K) * (margW p A ξ₂ * K) =
        ∑ x : Row V × Row V,
          if AgreeOn A ξ₁ x.1 ∧ AgreeOn A ξ₂ x.2 then F x.1 * F x.2 else 0 := by
    intro ξ₁ ξ₂
    rw [hrep ξ₁, hrep ξ₂, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ₂ _ => ?_
    by_cases h1 : AgreeOn A ξ₁ ρ₁ <;> by_cases h2 : AgreeOn A ξ₂ ρ₂ <;> simp [h1, h2]
  have hterm : ∀ x : Row V × Row V,
      (if AgreeOn A σ x.1 ∧ AgreeOn A τ x.2 then F x.1 * F x.2 else 0) ≤
      Real.exp Γ *
        (if AgreeOn A (splice U σ τ) (splice U x.1 x.2) ∧
            AgreeOn A (splice U τ σ) (splice U x.2 x.1)
         then F (splice U x.1 x.2) * F (splice U x.2 x.1) else 0) := by
    intro x
    have hcond : (AgreeOn A σ x.1 ∧ AgreeOn A τ x.2) ↔
        (AgreeOn A (splice U σ τ) (splice U x.1 x.2) ∧
         AgreeOn A (splice U τ σ) (splice U x.2 x.1)) := by
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> intro v hv <;> by_cases hvU : v ∈ U
        · rw [splice_of_mem hvU, splice_of_mem hvU]; exact h1 v hv
        · rw [splice_of_not_mem hvU, splice_of_not_mem hvU]; exact h2 v hv
        · rw [splice_of_mem hvU, splice_of_mem hvU]; exact h2 v hv
        · rw [splice_of_not_mem hvU, splice_of_not_mem hvU]; exact h1 v hv
      · rintro ⟨h1, h2⟩
        constructor <;> intro v hv <;> by_cases hvU : v ∈ U
        · have h := h1 v hv; rwa [splice_of_mem hvU, splice_of_mem hvU] at h
        · have h := h2 v hv; rwa [splice_of_not_mem hvU, splice_of_not_mem hvU] at h
        · have h := h2 v hv; rwa [splice_of_mem hvU, splice_of_mem hvU] at h
        · have h := h1 v hv; rwa [splice_of_not_mem hvU, splice_of_not_mem hvU] at h
    by_cases hx : AgreeOn A σ x.1 ∧ AgreeOn A τ x.2
    · rw [if_pos hx, if_pos (hcond.1 hx)]
      have hNagree : AgreeOn (N ∩ (I ∪ B)) x.1 x.2 := by
        intro v hv
        have hvN : v ∈ N := (Finset.mem_inter.1 hv).1
        have hvA : v ∈ A := Finset.mem_union_right _ hvN
        exact (hx.1 v hvA).symm.trans ((hστ v hvN).trans (hx.2 v hvA))
      have hlog := hΓ x.1 x.2 hNagree
      set q1 := margW q S_Q x.1
      set q2 := margW q S_Q x.2
      set q12 := margW q S_Q (splice U x.1 x.2)
      set q21 := margW q S_Q (splice U x.2 x.1)
      have hq12_pos : 0 < q12 * q21 := mul_pos (margW_pos hq _ _) (margW_pos hq _ _)
      have hq_ratio_pos : 0 < q1 * q2 / (q12 * q21) :=
        div_pos (mul_pos (margW_pos hq _ _) (margW_pos hq _ _)) hq12_pos
      have hq_div : q1 * q2 / (q12 * q21) ≤ Real.exp Γ := by
        have h := Real.exp_le_exp.2 hlog
        rwa [Real.exp_log hq_ratio_pos] at h
      have hq_ineq : q1 * q2 ≤ Real.exp Γ * (q12 * q21) := (div_le_iff₀ hq12_pos).1 hq_div
      have ho1 : margW out S_O (splice U x.2 x.1) = margW out S_O x.1 :=
        margW_congr_row fun v hv => splice_of_not_mem (Finset.disjoint_right.1 hSO_disj hv)
      have ho2 : margW out S_O (splice U x.1 x.2) = margW out S_O x.2 :=
        margW_congr_row fun v hv => splice_of_not_mem (Finset.disjoint_right.1 hSO_disj hv)
      have ho_nonneg : 0 ≤ margW out S_O x.1 * margW out S_O x.2 :=
        (mul_pos (margW_pos hout _ _) (margW_pos hout _ _)).le
      calc
        F x.1 * F x.2
          = (q1 * q2) * (margW out S_O x.1 * margW out S_O x.2) := by
              dsimp only [F]; rw [mul_mul_mul_comm]
        _ ≤ (Real.exp Γ * (q12 * q21)) * (margW out S_O x.1 * margW out S_O x.2) :=
              mul_le_mul_of_nonneg_right hq_ineq ho_nonneg
        _ = Real.exp Γ * (F (splice U x.1 x.2) * F (splice U x.2 x.1)) := by
              dsimp only [F]
              rw [ho1, ho2, mul_assoc, mul_comm (margW out S_O x.1) (margW out S_O x.2),
                mul_mul_mul_comm q12 q21 (margW out S_O x.2) (margW out S_O x.1)]
    · rw [if_neg hx, if_neg (mt hcond.2 hx), mul_zero]
  have hsum :
      (margW p A σ * K) * (margW p A τ * K) ≤
        Real.exp Γ * ((margW p A (splice U σ τ) * K) * (margW p A (splice U τ σ) * K)) := by
    rw [hprod σ τ, hprod (splice U σ τ) (splice U τ σ), Finset.mul_sum]
    calc
      (∑ x : Row V × Row V, if AgreeOn A σ x.1 ∧ AgreeOn A τ x.2 then F x.1 * F x.2 else 0)
        ≤ ∑ x : Row V × Row V,
            Real.exp Γ *
              (if AgreeOn A (splice U σ τ) (splice U x.1 x.2) ∧
                  AgreeOn A (splice U τ σ) (splice U x.2 x.1)
               then F (splice U x.1 x.2) * F (splice U x.2 x.1) else 0) :=
            Finset.sum_le_sum fun x _ => hterm x
      _ = ∑ y : Row V × Row V,
            Real.exp Γ *
              (if AgreeOn A (splice U σ τ) y.1 ∧ AgreeOn A (splice U τ σ) y.2
               then F y.1 * F y.2 else 0) :=
            Fintype.sum_equiv (swapSplice U) _ _ fun _ => rfl
  have hsum' :
      (margW p A σ * margW p A τ) * (K * K) ≤
        (Real.exp Γ * (margW p A (splice U σ τ) * margW p A (splice U τ σ))) * (K * K) := by
    rw [← mul_mul_mul_comm (margW p A σ) K (margW p A τ) K,
      mul_assoc (Real.exp Γ),
      ← mul_mul_mul_comm (margW p A (splice U σ τ)) K (margW p A (splice U τ σ)) K]
    exact hsum
  exact le_of_mul_le_mul_right hsum' (mul_pos hK_pos hK_pos)

private lemma sum_splice_margW (p : Row V → ℝ) (U D N : Finset V)
    (hUD : Disjoint U D) (hUN : Disjoint U N) (η : Row V) :
    (∑ τ : Row V, if AgreeOn N η τ then
        margW p (U ∪ D ∪ N) (splice U η τ) * margW p (U ∪ D ∪ N) (splice U τ η) else 0) =
      margW p (U ∪ N) η * margW p (D ∪ N) η * countAgree (U ∪ D ∪ N) := by
  set A : Finset V := U ∪ D ∪ N
  have hc : 0 < countAgree A := countAgree_pos A
  have hUN_eq : (U ∪ N) ∪ D = A := by
    rw [Finset.union_assoc U N D, Finset.union_comm N D, ← Finset.union_assoc U D N]
  have hDN_eq : (D ∪ N) ∪ U = A := by
    rw [Finset.union_comm (D ∪ N) U, ← Finset.union_assoc U D N]
  have h1 : margW p (U ∪ N) η * countAgree A =
      ∑ τ₁ : Row V, if AgreeOn (U ∪ N) η τ₁ then margW p A τ₁ else 0 := by
    have h := sum_margW_union p (U ∪ N) D η
    rw [hUN_eq] at h
    exact h.symm
  have h2 : margW p (D ∪ N) η * countAgree A =
      ∑ τ₂ : Row V, if AgreeOn (D ∪ N) η τ₂ then margW p A τ₂ else 0 := by
    have h := sum_margW_union p (D ∪ N) U η
    rw [hDN_eq] at h
    exact h.symm
  have hmain :
      (margW p (U ∪ N) η * countAgree A) * (margW p (D ∪ N) η * countAgree A) =
        countAgree A * ∑ τ : Row V, if AgreeOn N η τ then
          margW p A (splice U η τ) * margW p A (splice U τ η) else 0 := by
    calc
      (margW p (U ∪ N) η * countAgree A) * (margW p (D ∪ N) η * countAgree A)
        = ∑ x : Row V × Row V,
            if AgreeOn (U ∪ N) η x.1 ∧ AgreeOn (D ∪ N) η x.2
            then margW p A x.1 * margW p A x.2 else 0 := by
            rw [h1, h2, Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun τ₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ₂ _ => ?_
            by_cases ha : AgreeOn (U ∪ N) η τ₁ <;>
              by_cases hb : AgreeOn (D ∪ N) η τ₂ <;> simp [ha, hb]
      _ = ∑ y : Row V × Row V,
            if AgreeOn A η y.1 ∧ AgreeOn N η y.2
            then margW p A (splice U η y.2) * margW p A (splice U y.2 η) else 0 := by
            refine Fintype.sum_equiv (swapSplice U) _ _ fun x => ?_
            change (if AgreeOn (U ∪ N) η x.1 ∧ AgreeOn (D ∪ N) η x.2
                then margW p A x.1 * margW p A x.2 else 0) =
              (if AgreeOn A η (splice U x.1 x.2) ∧ AgreeOn N η (splice U x.2 x.1)
                then margW p A (splice U η (splice U x.2 x.1)) *
                  margW p A (splice U (splice U x.2 x.1) η) else 0)
            have hcond :
                (AgreeOn (U ∪ N) η x.1 ∧ AgreeOn (D ∪ N) η x.2) ↔
                (AgreeOn A η (splice U x.1 x.2) ∧ AgreeOn N η (splice U x.2 x.1)) := by
              constructor
              · rintro ⟨ha, hb⟩
                refine ⟨fun v hv => ?_, fun v hvN => ?_⟩
                · rcases Finset.mem_union.1 hv with hvUD | hvN
                  · rcases Finset.mem_union.1 hvUD with hvU | hvD
                    · rw [splice_of_mem hvU]
                      exact ha v (Finset.mem_union_left N hvU)
                    · have hvU : v ∉ U := Finset.disjoint_right.1 hUD hvD
                      rw [splice_of_not_mem hvU]
                      exact hb v (Finset.mem_union_left N hvD)
                  · have hvU : v ∉ U := Finset.disjoint_right.1 hUN hvN
                    rw [splice_of_not_mem hvU]
                    exact hb v (Finset.mem_union_right D hvN)
                · have hvU : v ∉ U := Finset.disjoint_right.1 hUN hvN
                  rw [splice_of_not_mem hvU]
                  exact ha v (Finset.mem_union_right U hvN)
              · rintro ⟨ha, hb⟩
                refine ⟨fun v hv => ?_, fun v hv => ?_⟩
                · rcases Finset.mem_union.1 hv with hvU | hvN
                  · have h := ha v (Finset.mem_union_left N (Finset.mem_union_left D hvU))
                    rwa [splice_of_mem hvU] at h
                  · have hvU : v ∉ U := Finset.disjoint_right.1 hUN hvN
                    have h := hb v hvN
                    rwa [splice_of_not_mem hvU] at h
                · rcases Finset.mem_union.1 hv with hvD | hvN
                  · have hvU : v ∉ U := Finset.disjoint_right.1 hUD hvD
                    have h := ha v (Finset.mem_union_left N (Finset.mem_union_right U hvD))
                    rwa [splice_of_not_mem hvU] at h
                  · have hvU : v ∉ U := Finset.disjoint_right.1 hUN hvN
                    have h := ha v (Finset.mem_union_right (U ∪ D) hvN)
                    rwa [splice_of_not_mem hvU] at h
            by_cases hx : AgreeOn (U ∪ N) η x.1 ∧ AgreeOn (D ∪ N) η x.2
            · have hy := hcond.1 hx
              rw [if_pos hx, if_pos hy]
              have hm1 : margW p A x.1 = margW p A (splice U η (splice U x.2 x.1)) := by
                refine margW_congr_row fun v hv => ?_
                by_cases hvU : v ∈ U
                · rw [splice_of_mem hvU]
                  have h := hy.1 v hv
                  rw [splice_of_mem hvU] at h
                  exact h.symm
                · rw [splice_of_not_mem hvU, splice_of_not_mem hvU]
              have hm2 : margW p A x.2 = margW p A (splice U (splice U x.2 x.1) η) := by
                refine margW_congr_row fun v hv => ?_
                by_cases hvU : v ∈ U
                · rw [splice_of_mem hvU, splice_of_mem hvU]
                · rw [splice_of_not_mem hvU]
                  have h := hy.1 v hv
                  rw [splice_of_not_mem hvU] at h
                  exact h.symm
              rw [hm1, hm2]
            · rw [if_neg hx, if_neg (mt hcond.2 hx)]
      _ = countAgree A * ∑ τ : Row V, if AgreeOn N η τ then
            margW p A (splice U η τ) * margW p A (splice U τ η) else 0 := by
            rw [Fintype.sum_prod_type, ← sum_agree_one A η, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y₂ _ => ?_
            by_cases h1 : AgreeOn A η y₁ <;> by_cases h2 : AgreeOn N η y₂ <;> simp [h1, h2]
  apply mul_right_cancel₀ (ne_of_gt hc)
  calc
    (∑ τ : Row V, if AgreeOn N η τ then
        margW p A (splice U η τ) * margW p A (splice U τ η) else 0) * countAgree A
      = countAgree A * ∑ τ : Row V, if AgreeOn N η τ then
          margW p A (splice U η τ) * margW p A (splice U τ η) else 0 := by rw [mul_comm]
    _ = (margW p (U ∪ N) η * countAgree A) * (margW p (D ∪ N) η * countAgree A) := hmain.symm
    _ = (margW p (U ∪ N) η * margW p (D ∪ N) η * countAgree A) * countAgree A := by
          rw [mul_mul_mul_comm (margW p (U ∪ N) η) (countAgree A) (margW p (D ∪ N) η)
            (countAgree A), ← mul_assoc]

/-- **Screening.** Let the weight `p = q · out` factorize across the boundary `B` of the region `I`: `q`
depends on the spins in `I ∪ B` and `out` on those outside of `I`. Let `Γ` bound the log cross ratios under `q`
of assignments on `U ⊆ I` and on `B`, for all pins on `N`. Then the spins on `U` and on a set `D` outside of
`I ∪ B` are independent given those on `N` up to `exp (± 2 Γ)`. -/
theorem screening_bound (p q out : Row V → ℝ) (hp : ∀ σ, 0 < p σ) (hq : ∀ σ, 0 < q σ)
    (hfac : ∀ σ, p σ = q σ * out σ) (I B U D N : Finset V) (hIB : Disjoint I B)
    (hqdep : DependsOnSites (I ∪ B) q) (hodep : DependsOnSites Iᶜ out)
    (hU : U ⊆ I) (hD : Disjoint D (I ∪ B)) (hUN : Disjoint U N) (hDN : Disjoint D N) (Γ : ℝ)
    (hΓ : ∀ σ τ : Row V, AgreeOn (N ∩ (I ∪ B)) σ τ →
      Real.log (margW q (U ∪ B ∪ N ∩ I) σ * margW q (U ∪ B ∪ N ∩ I) τ /
        (margW q (U ∪ B ∪ N ∩ I) (splice U σ τ) * margW q (U ∪ B ∪ N ∩ I) (splice U τ σ))) ≤ Γ)
    (η : Row V) : |logDep p U D N η| ≤ 2 * Γ := by
  have hUD : Disjoint U D := Disjoint.mono (hU.trans Finset.subset_union_left) le_rfl hD.symm
  have hΓ_nonneg : 0 ≤ Γ := by
    have h := hΓ η η (fun _ _ => rfl)
    have hm : margW q (U ∪ B ∪ N ∩ I) η ≠ 0 := ne_of_gt (margW_pos hq _ η)
    rw [splice_self, div_self (mul_ne_zero hm hm), Real.log_one] at h
    exact h
  set A : Finset V := U ∪ D ∪ N
  have hc : 0 < countAgree A := countAgree_pos A
  have hLHS :
      (∑ τ : Row V, if AgreeOn N η τ then margW p A η * margW p A τ else 0) =
        margW p A η * margW p N η * countAgree A := by
    have hA_N : N ∪ (U ∪ D) = A := Finset.union_comm N (U ∪ D)
    have hsumN := sum_margW_union p N (U ∪ D) η
    rw [hA_N] at hsumN
    calc
      (∑ τ : Row V, if AgreeOn N η τ then margW p A η * margW p A τ else 0)
        = margW p A η * ∑ τ : Row V, if AgreeOn N η τ then margW p A τ else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            by_cases h : AgreeOn N η τ <;> simp [h]
      _ = margW p A η * (margW p N η * countAgree A) := by rw [hsumN]
      _ = margW p A η * margW p N η * countAgree A := by rw [mul_assoc]
  have hRHS :
      (∑ τ : Row V, if AgreeOn N η τ then
          margW p A (splice U η τ) * margW p A (splice U τ η) else 0) =
        margW p (U ∪ N) η * margW p (D ∪ N) η * countAgree A :=
    sum_splice_margW p U D N hUD hUN η
  have hupper_mul :
      margW p A η * margW p N η ≤ Real.exp Γ * (margW p (U ∪ N) η * margW p (D ∪ N) η) := by
    have hsum :
        (∑ τ : Row V, if AgreeOn N η τ then margW p A η * margW p A τ else 0) ≤
        Real.exp Γ * (∑ τ : Row V, if AgreeOn N η τ then
          margW p A (splice U η τ) * margW p A (splice U τ η) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ => ?_
      by_cases hτ : AgreeOn N η τ
      · rw [if_pos hτ, if_pos hτ]
        exact screening_cross_ratio p q out hp hq hfac I B U D N hIB hqdep hodep hU hD Γ hΓ hτ
      · rw [if_neg hτ, if_neg hτ, mul_zero]
    rw [hLHS, hRHS, ← mul_assoc] at hsum
    exact le_of_mul_le_mul_right hsum hc
  have hlower_mul :
      margW p (U ∪ N) η * margW p (D ∪ N) η ≤ Real.exp Γ * (margW p A η * margW p N η) := by
    have hsum :
        (∑ τ : Row V, if AgreeOn N η τ then
          margW p A (splice U η τ) * margW p A (splice U τ η) else 0) ≤
        Real.exp Γ * (∑ τ : Row V, if AgreeOn N η τ then margW p A η * margW p A τ else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ => ?_
      by_cases hτ : AgreeOn N η τ
      · rw [if_pos hτ, if_pos hτ]
        have hNsp : AgreeOn N (splice U η τ) (splice U τ η) := by
          intro v hvN
          have hvU : v ∉ U := Finset.disjoint_right.1 hUN hvN
          rw [splice_of_not_mem hvU, splice_of_not_mem hvU]
          exact (hτ v hvN).symm
        have hcr := screening_cross_ratio p q out hp hq hfac I B U D N hIB hqdep hodep hU hD Γ hΓ
          hNsp
        rwa [splice_invol_left, splice_invol_right] at hcr
      · rw [if_neg hτ, if_neg hτ, mul_zero]
    rw [hRHS, hLHS, ← mul_assoc] at hsum
    exact le_of_mul_le_mul_right hsum hc
  set num : ℝ := margW p A η * margW p N η
  set den : ℝ := margW p (U ∪ N) η * margW p (D ∪ N) η
  have hnum : 0 < num := mul_pos (margW_pos hp _ η) (margW_pos hp _ η)
  have hden : 0 < den := mul_pos (margW_pos hp _ η) (margW_pos hp _ η)
  have hratio : 0 < num / den := div_pos hnum hden
  have hlog_le : logDep p U D N η ≤ Γ := by
    unfold logDep
    have hdiv : num / den ≤ Real.exp Γ := (div_le_iff₀ hden).2 hupper_mul
    calc
      Real.log (num / den) ≤ Real.log (Real.exp Γ) := Real.log_le_log hratio hdiv
      _ = Γ := Real.log_exp Γ
  have hle_log : -Γ ≤ logDep p U D N η := by
    unfold logDep
    have hdiv : Real.exp (-Γ) ≤ num / den := by
      rw [le_div_iff₀ hden]
      calc
        Real.exp (-Γ) * den ≤ Real.exp (-Γ) * (Real.exp Γ * num) :=
          mul_le_mul_of_nonneg_left hlower_mul (Real.exp_pos (-Γ)).le
        _ = (Real.exp (-Γ) * Real.exp Γ) * num := by rw [mul_assoc]
        _ = Real.exp (-Γ + Γ) * num := by rw [← Real.exp_add]
        _ = num := by simp
    calc
      -Γ = Real.log (Real.exp (-Γ)) := (Real.log_exp (-Γ)).symm
      _ ≤ Real.log (num / den) := Real.log_le_log (Real.exp_pos (-Γ)) hdiv
  calc
    |logDep p U D N η| ≤ Γ := abs_le.2 ⟨hle_log, hlog_le⟩
    _ ≤ Γ + Γ := le_add_of_nonneg_right hΓ_nonneg
    _ = 2 * Γ := (two_mul Γ).symm

private lemma logDep_empty {p : Row V → ℝ} (hp : ∀ σ, 0 < p σ) (D N : Finset V) (η : Row V) :
    logDep p ∅ D N η = 0 := by
  unfold logDep
  simp only [Finset.empty_union]
  have h1 : margW p (D ∪ N) η ≠ 0 := ne_of_gt (margW_pos hp _ η)
  have h2 : margW p N η ≠ 0 := ne_of_gt (margW_pos hp _ η)
  rw [mul_comm (margW p (D ∪ N) η), div_self (mul_ne_zero h2 h1), Real.log_one]

private lemma logDep_union {p : Row V → ℝ} (hp : ∀ σ, 0 < p σ) (W' U' D N : Finset V) (η : Row V) :
    logDep p (W' ∪ U') D N η = logDep p W' D N η + logDep p U' D (N ∪ W') η := by
  unfold logDep
  have h1 : (W' ∪ U') ∪ D ∪ N = U' ∪ D ∪ (N ∪ W') := by
    rw [Finset.union_comm W' U', Finset.union_assoc U' W' D, Finset.union_comm W' D,
      ← Finset.union_assoc U' D W', Finset.union_assoc (U' ∪ D) W' N, Finset.union_comm W' N]
  have h2 : (W' ∪ U') ∪ N = U' ∪ (N ∪ W') := by
    rw [Finset.union_comm W' U', Finset.union_assoc U' W' N, Finset.union_comm W' N]
  have h3 : W' ∪ D ∪ N = D ∪ (N ∪ W') := by
    rw [Finset.union_comm W' D, Finset.union_assoc D W' N, Finset.union_comm W' N]
  have h4 : W' ∪ N = N ∪ W' := Finset.union_comm W' N
  rw [h1, h2, h3, h4]
  set a := margW p (U' ∪ D ∪ (N ∪ W')) η
  set b := margW p N η
  set c := margW p (U' ∪ (N ∪ W')) η
  set d := margW p (D ∪ N) η
  set e := margW p (D ∪ (N ∪ W')) η
  set f := margW p (N ∪ W') η
  have ha : a ≠ 0 := ne_of_gt (margW_pos hp _ η)
  have hb : b ≠ 0 := ne_of_gt (margW_pos hp _ η)
  have hc : c ≠ 0 := ne_of_gt (margW_pos hp _ η)
  have hd : d ≠ 0 := ne_of_gt (margW_pos hp _ η)
  have he : e ≠ 0 := ne_of_gt (margW_pos hp _ η)
  have hf : f ≠ 0 := ne_of_gt (margW_pos hp _ η)
  have hx : e * b / (f * d) ≠ 0 := div_ne_zero (mul_ne_zero he hb) (mul_ne_zero hf hd)
  have hy : a * f / (c * e) ≠ 0 := div_ne_zero (mul_ne_zero ha hf) (mul_ne_zero hc he)
  rw [← Real.log_mul hx hy]
  congr 1
  calc
    a * b / (c * d)
      = (a * b) * (e * f) / ((c * d) * (e * f)) := by
          rw [div_eq_div_iff (mul_ne_zero hc hd)
            (mul_ne_zero (mul_ne_zero hc hd) (mul_ne_zero he hf))]
          rw [mul_comm (c * d) (e * f), ← mul_assoc]
    _ = (e * b * (a * f)) / (f * d * (c * e)) := by
          congr 1
          · rw [mul_mul_mul_comm a b e f, mul_comm a e, mul_mul_mul_comm e a b f]
          · rw [mul_comm e f, mul_comm c d, mul_mul_mul_comm d c f e, mul_comm d f]
    _ = (e * b / (f * d)) * (a * f / (c * e)) := by rw [div_mul_div_comm]

private lemma patches_add_finset {p : Row V → ℝ} (hp : ∀ σ, 0 < p σ) {r : ℕ}
    (W : Fin r → Finset V) (hW : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (D : Finset V)
    (hWD : ∀ i, Disjoint (W i) D) (δ : ℝ)
    (hδ : ∀ (i : Fin r) (N' : Finset V), Disjoint (W i) N' → Disjoint D N' → ∀ η,
      |logDep p (W i) D N' η| ≤ δ) (η : Row V) :
    ∀ (s : Finset (Fin r)) (N : Finset V),
      (∀ i ∈ s, Disjoint (W i) N) → Disjoint D N →
      |logDep p (s.biUnion W) D N η| ≤ (s.card : ℝ) * δ := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro N _ _
    simp [logDep_empty hp]
  | @insert a s ha ih =>
    intro N hN hDN
    rw [Finset.biUnion_insert, logDep_union hp]
    have haN : Disjoint (W a) N := hN a (Finset.mem_insert_self a s)
    have h1 : |logDep p (W a) D N η| ≤ δ := hδ a N haN hDN η
    have hN' : ∀ i ∈ s, Disjoint (W i) (N ∪ W a) := by
      intro i hi
      refine Finset.disjoint_union_right.2 ⟨hN i (Finset.mem_insert_of_mem hi), hW i a ?_⟩
      intro hia
      exact ha (hia ▸ hi)
    have hDN' : Disjoint D (N ∪ W a) := Finset.disjoint_union_right.2 ⟨hDN, (hWD a).symm⟩
    have h2 : |logDep p (s.biUnion W) D (N ∪ W a) η| ≤ (s.card : ℝ) * δ :=
      ih (N ∪ W a) hN' hDN'
    have hcard : ((insert a s).card : ℝ) = (s.card : ℝ) + 1 := by simp [ha]
    calc
      |logDep p (W a) D N η + logDep p (s.biUnion W) D (N ∪ W a) η|
        ≤ |logDep p (W a) D N η| + |logDep p (s.biUnion W) D (N ∪ W a) η| := abs_add_le _ _
      _ ≤ δ + (s.card : ℝ) * δ := add_le_add h1 h2
      _ = ((insert a s).card : ℝ) * δ := by rw [hcard, add_mul, one_mul, add_comm]

/-- **Patch by patch.** If `U` is the disjoint union of the sets `W i` and for each of them the dependence on `D`
is at most `δ`, whatever else is pinned, then the dependence of `U` and `D` is at most `r δ`. -/
theorem patches_add (p : Row V → ℝ) (hp : ∀ σ, 0 < p σ) (r : ℕ) (W : Fin r → Finset V)
    (hW : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (D N : Finset V) (hWD : ∀ i, Disjoint (W i) D)
    (hWN : ∀ i, Disjoint (W i) N) (hDN : Disjoint D N) (δ : ℝ)
    (hδ : ∀ (i : Fin r) (N' : Finset V), Disjoint (W i) N' → Disjoint D N' → ∀ η,
      |logDep p (W i) D N' η| ≤ δ) (η : Row V) :
    |logDep p (Finset.univ.biUnion W) D N η| ≤ r * δ := by
  have h := patches_add_finset hp W hW D hWD δ hδ η Finset.univ N (fun i _ => hWN i) hDN
  simpa [Finset.card_univ, Fintype.card_fin] using h

end

end IsingCompleteness
