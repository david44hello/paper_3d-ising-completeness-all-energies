-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Independence.Basic
public import IsingCompleteness.Rows.ClustersSites

/-!
# Clusters: separated pieces in one copy and pieces in independent copies have almost the same law
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

/-- The conclusion of the lemma on pinned spins at the scale `k`, with fixed constants. -/
def MixAt (S : ScalingSequence) (k : ℕ) (C d₀ ν : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ℕ) (d : ℝ) (U V N : Set (ι × Site)), d₀ ≤ d → Patched (S.R k) p U → Apart (S.R k) d U V →
    Mix (S.lawN ι k) (copyAlg U) (copyAlg V) (copyAlg N) (Real.exp (C * p * Real.exp (-(ν * d))))

/-- The spins of the copy `i` are taken from the copy `β i`. -/
def pull {ι κ : Type} (β : ι → κ) (σ : κ → Spins) : ι → Spins := fun i => σ (β i)

theorem measurable_pull {ι κ : Type} (β : ι → κ) : Measurable (pull β : (κ → Spins) → ι → Spins) :=
  Measurable.of_eval fun i => measurable_pi_apply (β i)

/-- The sites `W` of the copies `ι` in the copies `κ`. -/
def imgSites {ι κ : Type} (β : ι → κ) (W : Set (ι × Site)) : Set (κ × Site) := {z | ∃ i, β i = z.1 ∧ (i, z.2) ∈ W}

theorem measurable_pull_sites {ι κ : Type} (β : ι → κ) (W : Set (ι × Site)) : Measurable[copyAlg (imgSites β W), copyAlg W] (pull β) :=
  measurable_copyAlg_of fun z hz => ⟨(β z.1, z.2), ⟨z.1, rfl, hz⟩, fun _ => rfl⟩

section law
variable (S : ScalingSequence) (k : ℕ)

theorem map_pull_injective {ι κ : Type} [Fintype ι] [Fintype κ] {e : ι → κ} (he : Function.Injective e) :
    (S.lawN κ k).map (pull e) = S.lawN ι k := by
  have h1 : ProbabilityTheory.iIndepFun (fun (j : κ) (σ : κ → Spins) => σ j) (S.lawN κ k) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : κ => S.μ k) (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := h1.precomp he
  have h3 := h2.map_fun_eq_pi_map fun i => (measurable_pi_apply (e i)).aemeasurable
  refine Eq.trans h3 ?_
  unfold ScalingSequence.lawN
  congr 1
  funext i
  exact (measurePreserving_eval (fun _ : κ => S.μ k) (e i)).map_eq

end law

/-! ### Two measures that agree up to a factor -/

/-- The two measures agree on the sets of `m` up to the factor `e^δ`. -/
def CloseOn {Ω : Type*} (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (P Q : Measure Ω) (δ : ℝ) : Prop :=
  ∀ s, MeasurableSet[m] s → P s ≤ ENNReal.ofReal (Real.exp δ) * Q s ∧ Q s ≤ ENNReal.ofReal (Real.exp δ) * P s

theorem ofReal_exp_add (a b : ℝ) : ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) = ENNReal.ofReal (Real.exp (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos a).le, Real.exp_add]

theorem CloseOn.trans {Ω : Type*} {m m0 :MeasurableSpace Ω} {P Q Q' : Measure Ω} {a b : ℝ} (h1 : CloseOn m P Q a) (h2 : CloseOn m Q Q' b) :
    CloseOn m P Q' (a + b) := by
  intro s hs
  constructor
  · calc P s ≤ ENNReal.ofReal (Real.exp a) * Q s := (h1 s hs).1
      _ ≤ ENNReal.ofReal (Real.exp a) * (ENNReal.ofReal (Real.exp b) * Q' s) := by gcongr; exact (h2 s hs).1
      _ = _ := by rw [← mul_assoc, ofReal_exp_add]
  · calc Q' s ≤ ENNReal.ofReal (Real.exp b) * Q s := (h2 s hs).2
      _ ≤ ENNReal.ofReal (Real.exp b) * (ENNReal.ofReal (Real.exp a) * P s) := by gcongr; exact (h1 s hs).2
      _ = _ := by rw [← mul_assoc, ofReal_exp_add, add_comm]

theorem CloseOn.refl {Ω : Type*} {m m0 :MeasurableSpace Ω} (P : Measure Ω) : CloseOn m P P 0 := fun s _ => by simp

theorem CloseOn.mono {Ω : Type*} {m m0 :MeasurableSpace Ω} {P Q : Measure Ω} {a b : ℝ} (h : CloseOn m P Q a) (hab : a ≤ b) : CloseOn m P Q b := by
  intro s hs
  have : ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp b) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hab)
  exact ⟨(h s hs).1.trans (by gcongr), (h s hs).2.trans (by gcongr)⟩

theorem CloseOn.anti {Ω : Type*} {m m' m0 :MeasurableSpace Ω} {P Q : Measure Ω} {a : ℝ} (h : CloseOn m P Q a) (hm : m' ≤ m) : CloseOn m' P Q a :=
  fun s hs => h s (hm s hs)

/-- Independence without pinned spins. -/
theorem Mix.bot {Ω : Type*} {U V m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : ℝ} (h : Mix μ U V ⊥ (Real.exp δ))
    {A B : Set Ω} (hA : MeasurableSet[U] A) (hB : MeasurableSet[V] B) :
    μ (A ∩ B) ≤ ENNReal.ofReal (Real.exp δ) * (μ A * μ B) ∧ μ A * μ B ≤ ENNReal.ofReal (Real.exp δ) * μ (A ∩ B) := by
  have mA := h.hU _ hA
  have mB := h.hV _ hB
  have e0 : ∀ {A : Set Ω}, MeasurableSet A → ∫ x, ind A x ∂μ = μ.real A := by
    intro A hA
    have := integral_ind_mul μ hA (fun _ => 1)
    simpa using this
  have e1 : ∫ x, ind Set.univ x * (ind A x * ind B x) ∂μ = μ.real (A ∩ B) := by
    rw [← e0 (mA.inter mB)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold ind; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]
  have e2 : ∫ x, ind Set.univ x * ((μ[ind A|⊥]) x * (μ[ind B|⊥]) x) ∂μ = μ.real A * μ.real B := by
    rw [condExp_bot, condExp_bot, e0 mA, e0 mB]
    simp [ind]
  have k1 := h.up A B Set.univ hA hB (@MeasurableSet.univ _ ⊥)
  have k2 := h.lo A B Set.univ hA hB (@MeasurableSet.univ _ ⊥)
  rw [e1, e2] at k1 k2
  have t1 : μ (A ∩ B) = ENNReal.ofReal (μ.real (A ∩ B)) := (ofReal_measureReal (measure_ne_top _ _)).symm
  have t2 : μ A * μ B = ENNReal.ofReal (μ.real A * μ.real B) := by
    rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _), ofReal_measureReal (measure_ne_top _ _)]
  rw [t1, t2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ⟨ENNReal.ofReal_le_ofReal k1, ENNReal.ofReal_le_ofReal k2⟩

section step
variable {S : ScalingSequence} {k : ℕ} {C d₀ ν : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The copy `i` is put into the copy `β i` if it is in `s`, and stays alone if not. -/
noncomputable def hyb (β : ι → κ) (s : Finset ι) (i : ι) : κ ⊕ ι := by
  classical exact if i ∈ s then Sum.inl (β i) else Sum.inr i

/-- Pieces that satisfy the lemma on pinned spins without pins. -/
theorem split_law (h : MixAt S k C d₀ ν) (b : ι → κ) {p : ℕ} {d : ℝ} (hd : d₀ ≤ d) {W₁ W₂ : Set (ι × Site)} (hp : Patched (S.R k) p (imgSites b W₁))
    (hap : Apart (S.R k) d (imgSites b W₁) (imgSites b W₂)) {A₁ A₂ : Set (ι → Spins)} (h₁ : MeasurableSet[copyAlg W₁] A₁)
    (h₂ : MeasurableSet[copyAlg W₂] A₂) :
    let P := (S.lawN κ k).map (pull b)
    P (A₁ ∩ A₂) ≤ ENNReal.ofReal (Real.exp (C * p * Real.exp (-(ν * d)))) * (P A₁ * P A₂) ∧
      P A₁ * P A₂ ≤ ENNReal.ofReal (Real.exp (C * p * Real.exp (-(ν * d)))) * P (A₁ ∩ A₂) := by
  intro P
  have hm := h κ p d _ _ ∅ hd hp hap
  rw [copyAlg_empty] at hm
  have m₁ := copyAlg_le W₁ _ h₁
  have m₂ := copyAlg_le W₂ _ h₂
  have := hm.bot (measurable_pull_sites b W₁ h₁) (measurable_pull_sites b W₂ h₂)
  simp only [P]
  rw [Measure.map_apply (measurable_pull b) (m₁.inter m₂), Measure.map_apply (measurable_pull b) m₁, Measure.map_apply (measurable_pull b) m₂,
    Set.preimage_inter]
  exact this

/-- One more copy is put into its place. -/
theorem hyb_step (h : MixAt S k C d₀ ν) (hC : 0 ≤ C) (β : ι → κ) {d : ℝ} (hd : d₀ ≤ d) {W : Set (ι × Site)}
    (hsep : ∀ x ∈ W, ∀ y ∈ W, x.1 ≠ y.1 → β x.1 = β y.1 → d * S.R k ≤ (siteDist x.2 y.2 : ℝ)) {s : Finset ι} {i : ι} (hi : i ∉ s) {p : ℕ}
    (hp : ∃ z : Fin p → Site, ∀ x ∈ W, x.1 = i → ∃ j, siteDist x.2 (z j) ≤ S.R k) [DecidableEq ι] :
    CloseOn (copyAlg W) ((S.lawN (κ ⊕ ι) k).map (pull (hyb β (insert i s)))) ((S.lawN (κ ⊕ ι) k).map (pull (hyb β s)))
      (2 * (C * p * Real.exp (-(ν * d)))) := by
  classical
  set W₁ : Set (ι × Site) := {x | x ∈ W ∧ x.1 = i} with hW₁
  set W₂ : Set (ι × Site) := {x | x ∈ W ∧ x.1 ≠ i} with hW₂
  have hW : W = W₁ ∪ W₂ := by ext x; simp only [hW₁, hW₂, Set.mem_union, Set.mem_ofPred_eq]; tauto
  set P := (S.lawN (κ ⊕ ι) k).map (pull (hyb β s)) with hP
  set P' := (S.lawN (κ ⊕ ι) k).map (pull (hyb β (insert i s))) with hP'
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff (measurable_pull _).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff (measurable_pull _).aemeasurable).2 inferInstance
  obtain ⟨z, hz⟩ := hp
  have hpat : ∀ b : ι → κ ⊕ ι, Patched (S.R k) p (imgSites b W₁) := by
    intro b
    refine ⟨fun j => (b i, z j), ?_⟩
    rintro x ⟨l, hl, hx⟩
    obtain ⟨j, hj⟩ := hz _ hx.1 hx.2
    exact ⟨j, by rw [← hl]; exact congrArg b hx.2.symm, hj⟩
  have hs : hyb β s i = Sum.inr i := by simp [hyb, hi]
  have hs' : hyb β (insert i s) i = Sum.inl (β i) := by simp [hyb]
  have hne : ∀ l, l ≠ i → hyb β (insert i s) l = hyb β s l := by intro l hl; simp [hyb, hl]
  have ap : Apart (S.R k) d (imgSites (hyb β s) W₁) (imgSites (hyb β s) W₂) := by
    rintro x ⟨l, hl, hx⟩ y ⟨l', hl', hy⟩ hxy
    exfalso
    have e1 : l = i := hx.2
    have e2 : l' ≠ i := hy.2
    rw [← hl, ← hl', e1, hs] at hxy
    unfold hyb at hxy
    split_ifs at hxy
    exact e2 (Sum.inr.inj hxy).symm
  have ap' : Apart (S.R k) d (imgSites (hyb β (insert i s)) W₁) (imgSites (hyb β (insert i s)) W₂) := by
    rintro x ⟨l, hl, hx⟩ y ⟨l', hl', hy⟩ hxy
    have e1 : l = i := hx.2
    have e2 : l' ≠ i := hy.2
    rw [← hl, ← hl', e1, hs', hne l' e2] at hxy
    unfold hyb at hxy
    split_ifs at hxy
    have e3 : β l = β l' := by rw [e1]; exact Sum.inl.inj hxy
    have e4 : l ≠ l' := by rw [e1]; exact fun h => e2 h.symm
    exact hsep (l, x.2) hx.1 (l', y.2) hy.1 e4 e3
  have eq₂ : ∀ A, MeasurableSet[copyAlg W₂] A → P' A = P A := by
    intro A hA
    have mA := copyAlg_le W₂ _ hA
    rw [hP, hP', Measure.map_apply (measurable_pull _) mA, Measure.map_apply (measurable_pull _) mA]
    congr 1
    ext σ
    refine mem_iff_of_measurable hA fun x hx => ?_
    simp only [pull]; rw [hne _ hx.2]
  have eq₁ : ∀ A, MeasurableSet[copyAlg W₁] A → P' A = P A := by
    intro A hA
    have mA := copyAlg_le W₁ _ hA
    set e : κ ⊕ ι ≃ κ ⊕ ι := Equiv.swap (Sum.inr i) (Sum.inl (β i)) with he
    have hinv := map_pull_injective S k e.injective
    rw [hP, hP', Measure.map_apply (measurable_pull _) mA, Measure.map_apply (measurable_pull _) mA]
    conv_rhs => rw [← hinv]
    rw [Measure.map_apply (measurable_pull _) (measurable_pull _ mA)]
    congr 1
    ext σ
    refine mem_iff_of_measurable hA fun x hx => ?_
    simp only [pull]
    rw [hx.2, hs, hs', he, Equiv.swap_apply_left]
  set c := ENNReal.ofReal (Real.exp (C * p * Real.exp (-(ν * d)))) with hc
  have cc : ENNReal.ofReal (Real.exp (2 * (C * p * Real.exp (-(ν * d))))) = c * c := by rw [hc, ofReal_exp_add, two_mul]
  have fin : ∀ Q : Measure (ι → Spins), IsProbabilityMeasure Q → IsFiniteMeasure ((c * c) • Q) := by
    intro Q hQ
    exact ⟨by simp [hc, ENNReal.mul_lt_top]⟩
  intro A hA
  rw [hW, copyAlg_union] at hA
  rw [cc]
  constructor
  · have := fin P inferInstance
    refine measure_le_of_inter (copyAlg_le W₁) (copyAlg_le W₂) P' ((c * c) • P) ?_ hA
    intro A₁ A₂ h₁ h₂
    have k1 := (split_law h _ hd (hpat _) ap' h₁ h₂).1
    have k2 := (split_law h _ hd (hpat _) ap h₁ h₂).2
    simp only [← hP, ← hP', ← hc] at k1 k2
    rw [eq₁ _ h₁, eq₂ _ h₂] at k1
    rw [Measure.smul_apply, smul_eq_mul, mul_assoc]
    exact k1.trans (by gcongr)
  · have := fin P' inferInstance
    refine measure_le_of_inter (copyAlg_le W₁) (copyAlg_le W₂) P ((c * c) • P') ?_ hA
    intro A₁ A₂ h₁ h₂
    have k1 := (split_law h _ hd (hpat _) ap' h₁ h₂).2
    have k2 := (split_law h _ hd (hpat _) ap h₁ h₂).1
    simp only [← hP, ← hP', ← hc] at k1 k2
    rw [eq₁ _ h₁, eq₂ _ h₂] at k1
    rw [Measure.smul_apply, smul_eq_mul, mul_assoc]
    exact k2.trans (by gcongr)

/-- **The law of separated pieces.** -/
theorem closeOn_sites (h : MixAt S k C d₀ ν) (hC : 0 ≤ C) (β : ι → κ) {d : ℝ} (hd : d₀ ≤ d) {W : Set (ι × Site)} {p : ℕ}
    (hsep : ∀ x ∈ W, ∀ y ∈ W, x.1 ≠ y.1 → β x.1 = β y.1 → d * S.R k ≤ (siteDist x.2 y.2 : ℝ)) (hp : Patched (S.R k) p W) :
    CloseOn (copyAlg W) ((S.lawN κ k).map (pull β)) (S.lawN ι k) (2 * (C * p * Real.exp (-(ν * d)))) := by
  classical
  obtain ⟨z, hz⟩ := hp
  let q : ι → ℕ := fun i => (Finset.univ.filter fun j => (z j).1 = i).card
  have hq : ∀ i, ∃ w : Fin (q i) → Site, ∀ x ∈ W, x.1 = i → ∃ j, siteDist x.2 (w j) ≤ S.R k := by
    intro i
    refine ⟨fun j => (z ((Finset.univ.filter fun j => (z j).1 = i).equivFin.symm j).1).2, fun x hx hxi => ?_⟩
    obtain ⟨j, hj1, hj2⟩ := hz x hx
    refine ⟨(Finset.univ.filter fun j => (z j).1 = i).equivFin ⟨j, by simp [hj1, hxi]⟩, ?_⟩
    simpa using hj2
  have ind : ∀ s : Finset ι, CloseOn (copyAlg W) ((S.lawN (κ ⊕ ι) k).map (pull (hyb β s))) ((S.lawN (κ ⊕ ι) k).map (pull (hyb β ∅)))
      (∑ i ∈ s, 2 * (C * q i * Real.exp (-(ν * d)))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using CloseOn.refl _
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hyb_step h hC β hd hsep hi (hq i)).trans ih
  have e1 : (S.lawN (κ ⊕ ι) k).map (pull (hyb β ∅)) = S.lawN ι k := by
    refine map_pull_injective S k (e := hyb β ∅) ?_
    intro a b hab; simpa [hyb] using hab
  have e2 : (S.lawN (κ ⊕ ι) k).map (pull (hyb β Finset.univ)) = (S.lawN κ k).map (pull β) := by
    rw [← map_pull_injective S k (e := (Sum.inl : κ → κ ⊕ ι)) Sum.inl_injective, Measure.map_map (measurable_pull _) (measurable_pull _)]
    congr 1
    funext σ i; simp [pull, hyb]
  have := ind Finset.univ
  rw [e1, e2] at this
  refine this.mono (le_of_eq ?_)
  have hsum : ∑ i, q i = p := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin p))) (t := (Finset.univ : Finset ι)) (f := fun j => (z j).1) (by simp)
    simpa using this.symm
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, hsum]

end step

end Clus

end IsingCompleteness
