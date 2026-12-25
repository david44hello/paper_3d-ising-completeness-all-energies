-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutCore

/-!
# The product map of a map of the factors, at late times

The theorems of `OutRead.lean` for a map `β : Fin n → κ` of the factors in place of the map to one factor.

1. `read_lateB`, `diag_lateB`: the product map of `β` for the regions near `t D i`.
2. `product_nearB`: the product over `i` of the vectors of the products of the localized approximations with `β j = i` is close to the product map of `β` of the particle states.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter IsingCompleteness.Clus

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

section regions
variable {n : ℕ} {κ : Type} [Fintype κ]

/-- **The product map at late times**, for a map `β` of the factors. -/
theorem read_lateB (β : Fin n → κ) (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {D : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y) :
    ∀ᶠ t : ℝ in atTop, (∀ f, ‖S.Kread ω β (timeReg D d t) f‖ ≤ 2 * ‖f‖) ∧
      (∀ f, |‖S.Kread ω β (timeReg D d t) f‖ ^ 2 - ‖S.KE ω (timeReg D d t) f‖ ^ 2| ≤ t ^ (-(1 : ℝ)) * ‖f‖ ^ 2) ∧
        ∀ A ⊆ timeReg D d t, ∀ f, S.Kread ω β A f = S.Kread ω β (timeReg D d t) (S.KE ω A f) := by
  have hm := T.m_pos
  obtain ⟨C, d₀, hC, hd₀, h⟩ := Kread_rules (T := T) hIn (T.m / 2) (half_pos hm) (half_lt_self hm)
  obtain ⟨R, hR0, hR⟩ := exists_bound_all hb
  have hc : 0 < T.m / 2 * (d / 9) := by positivity
  filter_upwards [growth_patches C n (a := R + d / 3) (by positivity) hc, eventually_ge_atTop (max 1 (3 * d₀ / d))] with t ht h0
  have h1 : 1 ≤ t := (le_max_left _ _).trans h0
  have ht0 : 0 ≤ t := zero_le_one.trans h1
  have h2 : d₀ ≤ d * t / 3 := by
    have := (div_le_iff₀ hd0).1 ((le_max_right _ _).trans h0)
    linarith
  have h3 : t ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have h3' : 0 ≤ t ^ (-(1 : ℝ)) := by positivity
  have hsep : SeparatedBy β (d * t / 3) (timeReg D d t) := by
    have h4 := sep_nbhd (s := d * t / 3) (farReg_sep β hd ht0)
    have h5 : d * t - 2 * (d * t / 3) = d * t / 3 := by ring
    rwa [h5] at h4
  have hcov := covered_mono (timeReg_ball (d := d) hR ht0) (out_covered_ball n (s := (R + d / 3) * t) (by positivity))
  have he : T.m / 2 * (d * t / 3 / 3) = T.m / 2 * (d / 9) * t := by ring
  have hs : C * (n * (2 * ⌈(R + d / 3) * t⌉₊ + 1) ^ 2 : ℕ) * Real.exp (-(T.m / 2 * (d * t / 3 / 3))) ≤ t ^ (-(1 : ℝ)) / 2 := by
    rw [he]
    refine le_trans ?_ ht
    gcongr
    exact le_abs_self C
  obtain ⟨a1, a2, a3⟩ := h ω hω (Fin n) κ β _ (d * t / 3) (timeReg D d t) h2 hcov hsep (by linarith)
  refine ⟨a1, fun f => (a2 f).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), a3⟩

/-- **Functionals over the regions `t D i`** are read by the product map of `β`. -/
theorem diag_lateB (β : Fin n → κ) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : ℕ) {D : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y) :
    ∀ᶠ t : ℝ in atTop, ∀ (A : CopyFunctional (Fin n)) (a : ℝ), NearT h A (farReg D t) → 0 ≤ a → (∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN (Fin n) k) ≤ a ^ 2) →
      ‖LimB.Kv S ω (LimB.relA β A) - S.Kread ω β (timeReg D d t) (LimB.Kv S ω A)‖ ≤ t ^ (-(1 : ℝ)) * a := by
  have hm := T.m_pos
  obtain ⟨C, d₀, k₀, hC, hd₀, h'⟩ := lattice_diag_time (T := T) hIn h (T.m / 2) (half_pos hm) (half_lt_self hm)
  obtain ⟨C', d₁, k₁, hC', hd₁, h''⟩ := prop_products' T hIn.lattice (T.m / 2) (half_pos hm) (half_lt_self hm)
  obtain ⟨R, hR0, hR⟩ := exists_bound_all hb
  have hc : 0 < T.m / 2 * (d / 3) := by positivity
  filter_upwards [growth_patches C n hR0.le hc, growth_patches C' n hR0.le hc, eventually_ge_atTop (max 1 (max d₀ d₁ / d))] with t ht ht' h0 A a hA ha hmom
  have h1 : 1 ≤ t := (le_max_left _ _).trans h0
  have ht0 : 0 ≤ t := zero_le_one.trans h1
  have h2 : max d₀ d₁ ≤ d * t := by
    have := (div_le_iff₀ hd0).1 ((le_max_right _ _).trans h0)
    linarith
  have h3 : t ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have h3' : 0 ≤ t ^ (-(1 : ℝ)) := by positivity
  have hsep := farReg_sep β hd ht0
  have hball : farReg D t ⊆ {x | dist x.2 0 ≤ R * t} := by
    rintro ⟨i, _⟩ ⟨b, hb', rfl⟩
    change dist (t • b) 0 ≤ _
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR i b hb') ht0
  have hcov := covered_mono hball (out_covered_ball n (s := R * t) (by positivity))
  have he : T.m / 2 * (d * t / 3) = T.m / 2 * (d / 3) * t := by ring
  have hs : ∀ {X : ℝ}, |X| * (n * (2 * ⌈R * t⌉₊ + 1) ^ 2 : ℕ) * Real.exp (-(T.m / 2 * (d / 3) * t)) ≤ t ^ (-(1 : ℝ)) / 2 → X * (n * (2 * ⌈R * t⌉₊ + 1) ^ 2 : ℕ) * Real.exp (-(T.m / 2 * (d * t / 3))) ≤ t ^ (-(1 : ℝ)) / 2 := fun {X} hX => by
    rw [he]
    refine le_trans ?_ hX
    gcongr
    exact le_abs_self X
  have q1 := fun k hk => h' k hk (Fin n) κ β _ (d * t) (farReg D t) ((le_max_left _ _).trans h2) hcov hsep ((hs ht).trans (by linarith)) A hA
  have b2 : Ultra.OpBdd fun k => S.readN k β (timeReg D d t) := LimB.opBdd_of_ev k₁ 2 fun k hk =>
    (h'' k hk (Fin n) κ β _ (d * t) (farReg D t) ((le_max_right _ _).trans h2) hcov hsep ((hs ht').trans (by linarith))).2.2.2.2.2
  have e1 : LimB.Kv S ω (LimB.relA β A) - S.Kread ω β (timeReg D d t) (LimB.Kv S ω A) =
      Ultra.mk ω fun k => (LimB.relA β A).rowVec S k - S.readN k β (timeReg D d t) (A.rowVec S k) := by
    unfold LimB.Kv ScalingSequence.Kread
    rw [Ultra.map_mk _ b2 _ (LimB.bdd_rowVec A), ← Ultra.mk_sub _ _ (LimB.bdd_rowVec _) (b2.apply (LimB.bdd_rowVec A))]
  rw [e1]
  refine le_of_tendsto (Ultra.norm_mk _ ((LimB.bdd_rowVec _).sub (b2.apply (LimB.bdd_rowVec A)))) ?_
  filter_upwards [hω (eventually_ge_atTop k₀), hmom] with k hk hmk
  refine (q1 k hk).trans (mul_le_mul ((hs ht).trans (by linarith)) ?_ (norm_nonneg _) h3')
  refine le_of_sq_le_sq ?_ ha
  rw [LimB.norm_toLp_sq]; exact hmk

end regions

/-! ### Localized approximations -/

section approx
variable {n k : ℕ} {m : Fin k → ℕ}

lemma locF_product (A : Fin n → LocalFunctional) (N : ℕ) (σ : Spins) : Emb.locF S (LocalFunctional.product A) N σ = ∏ i, Emb.locF S (A i) N σ := by
  change ∏ i, (A i).F (fun j => S.field N ((LocalFunctional.product A).f (finSigmaFinEquiv ⟨i, j⟩)) σ) = ∏ i, Emb.locF S (A i) N σ
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Emb.locF
  congr 1
  funext j
  have h2 : (LocalFunctional.product A).f (finSigmaFinEquiv ⟨i, j⟩) = (A i).f j := by
    have h3 : ∀ q : Σ i, Fin (A i).d, q = ⟨i, j⟩ → (A q.1).f q.2 = (A i).f j := by rintro _ rfl; rfl
    exact h3 _ (Equiv.symm_apply_apply finSigmaFinEquiv (⟨i, j⟩ : Σ i, Fin (A i).d))
  rw [h2]

/-- One product of functionals for every new factor. -/
lemma products_rowVec (e : (Σ i, Fin (m i)) ≃ Fin n) (A : Fin n → LocalFunctional) :
    LimB.Kv S ω (Emb.cop fun i => LocalFunctional.product fun j => A (e ⟨i, j⟩)) = LimB.Kv S ω (LimB.relA (fun j => (e.symm j).1) (Emb.cop A)) := by
  unfold LimB.Kv
  congr 1
  funext N
  refine Emb.rowVec_congr _ _ fun σ => ?_
  have h1 : (LimB.relA (fun j => (e.symm j).1) (Emb.cop A)).onLattice S N σ = (Emb.cop A).onLattice S N fun j => σ (e.symm j).1 := rfl
  rw [h1, Emb.cop_onLattice, Emb.cop_onLattice]
  change ∏ i, Emb.locF S (LocalFunctional.product fun j => A (e ⟨i, j⟩)) N (σ i) = ∏ j, Emb.locF S (A j) N (σ (e.symm j).1)
  simp only [locF_product]
  rw [← Equiv.prod_comp e, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  rw [Equiv.symm_apply_apply]

variable (Em : T.Embedding ω)

/-- **The product over the new factors of the vectors of the products of a localized approximation** is close to the product map of the particle states. -/
theorem product_nearB (e : (Σ i, Fin (m i)) ≃ Fin n) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {D : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y)
    {x : Fin n → T.H} {A : ℝ → Fin n → LocalFunctional} (hA : T.Localizes atTop D x A) :
    Tendsto (fun t : ℝ => ‖Em.emb (Fin k) (HT.tp fun i => T.vecOf (LocalFunctional.product fun j => A t (e ⟨i, j⟩))) - S.Kread ω (fun j => (e.symm j).1) (timeReg D d t) (Em.emb (Fin n) (HT.tp fun i => T.U (0, 0, -t) (x i)))‖) atTop (nhds 0) := by
  set β : Fin n → Fin k := fun j => (e.symm j).1 with hβ
  obtain ⟨h₀, hover⟩ := hA.over
  obtain ⟨C, hmom⟩ := hA.moment
  obtain ⟨h, hh⟩ := exists_nat_gt h₀
  set M := ∑ i, ‖x i‖ + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  have hxM : ∀ i, ‖x i‖ + 1 ≤ M := fun i => by
    have := Finset.single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  let δ : ℝ → ℝ := fun t => ∑ i, ‖T.vecOf (A t i) - T.U (0, 0, -t) (x i)‖
  have hδ : Tendsto δ atTop (nhds 0) := by
    have := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun i _ => hA.approx i
    simpa using this
  set a : ℝ := Real.sqrt ((max C 0) ^ n) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hlim : Tendsto (fun t : ℝ => t ^ (-(1 : ℝ)) * a + 2 * (Fintype.card (Fin n) * M ^ (Fintype.card (Fin n) - 1) * δ t)) atTop (nhds (0 * a + 2 * (Fintype.card (Fin n) * M ^ (Fintype.card (Fin n) - 1) * 0))) :=
    ((tendsto_rpow_neg_atTop one_pos).mul_const a).add ((hδ.const_mul _).const_mul 2)
  rw [zero_mul, mul_zero, mul_zero, add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [hover, hmom, diag_lateB (T := T) β hIn hω h hb hd0 hd, read_lateB (T := T) β hIn.lattice hω hb hd0 hd, hδ.eventually_le_const one_pos] with t b1 b2 b3 b4 b5
  have hδi : ∀ i, ‖T.vecOf (A t i) - T.U (0, 0, -t) (x i)‖ ≤ δ t := fun i =>
    Finset.single_le_sum (f := fun i => ‖T.vecOf (A t i) - T.U (0, 0, -t) (x i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hδ0 : 0 ≤ δ t := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have e1 : Em.emb (Fin k) (HT.tp fun i => T.vecOf (LocalFunctional.product fun j => A t (e ⟨i, j⟩))) = LimB.Kv S ω (LimB.relA β (Emb.cop (A t))) :=
    (emb_tp_vecOf Em fun i => LocalFunctional.product fun j => A t (e ⟨i, j⟩)).trans (products_rowVec e (A t))
  have e2 : Em.emb (Fin n) (HT.tp fun i => T.vecOf (A t i)) = LimB.Kv S ω (Emb.cop (A t)) := emb_tp_vecOf Em (A t)
  have hnear : NearT h (Emb.cop (A t)) (farReg D t) := by
    intro l y hy
    have h1 := b1 ((Fintype.equivFin (Σ i, Fin (A t i).d)).symm l).1
    have h2 := h1.1 ((Fintype.equivFin (Σ i, Fin (A t i).d)).symm l).2 y hy
    exact ⟨⟨(y.1, y.2.1), h2, by rw [dist_self]; exact zero_le_one⟩, (h1.2 _ y hy).trans_lt hh⟩
  have hmo : ∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖(Emb.cop (A t)).onLattice S k σ‖ ^ 2 ∂(S.lawN (Fin n) k) ≤ a ^ 2 := by
    filter_upwards [hω (eventually_all.2 b2)] with k hk
    rw [ha, Real.sq_sqrt (by positivity), Emb.cop_onLattice]
    have h1 : ∀ σ : Fin n → Spins, ‖Emb.prodF (fun i => Emb.locF S (A t i) k) σ‖ ^ 2 = ∏ i, ‖Emb.locF S (A t i) k (σ i)‖ ^ 2 := fun σ => by rw [Emb.prodF, norm_prod, Finset.prod_pow]
    simp only [h1]
    have h2 : ∫ σ : Fin n → Spins, ∏ i, ‖Emb.locF S (A t i) k (σ i)‖ ^ 2 ∂(S.lawN (Fin n) k) = ∏ i, ∫ σ, ‖Emb.locF S (A t i) k σ‖ ^ 2 ∂(S.μ k) :=
      integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin n => Spins) (fun i σ => ‖Emb.locF S (A t i) k σ‖ ^ 2) (μ := fun _ => S.μ k)
    rw [h2]
    refine (Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => sq_nonneg _) fun i _ => (hk i).trans (le_max_left C 0)).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have e3 := b3 _ a hnear ha0 hmo
  have e4 : ‖(HT.tp fun i => T.vecOf (A t i) : T.HH (Fin n)) - HT.tp fun i => T.U (0, 0, -t) (x i)‖ ≤ Fintype.card (Fin n) * M ^ (Fintype.card (Fin n) - 1) * δ t := by
    refine tp_sub_le hM0 hδ0 _ _ (fun i => ?_) (fun i => ?_) hδi
    · have h1 := norm_le_norm_add_norm_sub' (T.vecOf (A t i)) (T.U (0, 0, -t) (x i))
      rw [T.U_norm] at h1
      linarith [hδi i, hxM i]
    · rw [T.U_norm]; linarith [hxM i]
  rw [e1]
  set J := S.Kread ω β (timeReg D d t)
  calc _ ≤ ‖LimB.Kv S ω (LimB.relA β (Emb.cop (A t))) - J (LimB.Kv S ω (Emb.cop (A t)))‖ + ‖J (LimB.Kv S ω (Emb.cop (A t))) - J (Em.emb (Fin n) (HT.tp fun i => T.U (0, 0, -t) (x i)))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ t ^ (-(1 : ℝ)) * a + 2 * (Fintype.card (Fin n) * M ^ (Fintype.card (Fin n) - 1) * δ t) := by
        refine add_le_add e3 ?_
        rw [← map_sub, ← e2, ← map_sub]
        refine (b4.1 _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [LinearIsometry.norm_map]; exact e4

end approx

end IsingCompleteness.VelMain
