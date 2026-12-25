-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.OutPins
public import IsingCompleteness.Velocity.OutTensor
public import IsingCompleteness.Velocity.OutGeo

/-!
# The product map for regions at distances of the order `t`

1. The product map for the regions near `t D i` has a bounded norm, it is almost isometric, and it does not depend on the regions.
2. The vector of the product of a localized approximation is close to the product map of the tensor product of the particle states.
-/

@[expose] public section

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace Pointwise
open MeasureTheory Filter IsingCompleteness.Clus

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ}

/-! ### Rules for the product map -/

section rules
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A reading for a region is a reading for a smaller region, after the conditional expectation. -/
lemma readN_sub {k : ℕ} {β : ι → κ} {A B : Set (ι × Plane)} (hAB : A ⊆ B) (h : S.IsReading k β B (S.readN k β B)) : S.readN k β A = (S.readN k β B).comp (S.EB k A) := by
  refine readN_eq ⟨?_, fun g hg hb f hf => ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, (EB_comp_of_subset S k A A subset_rfl).1]
  · have h1 : S.EB k A f = f := (EB_eq_self_iff S k A f).2 ⟨g, hg, hf⟩
    change S.readN k β B (S.EB k A f) =ᵐ[S.lawN κ k] _
    rw [h1]
    exact h.2 g (hg.mono (Clus.copyAlg_mono (onRow_mono hAB)) le_rfl) hb f hf

/-- **Rules for the product map** on the ultraproduct. -/
theorem Kread_rules (hIn : LatticeInputs T) (ν : ℝ) (hν : 0 < ν) (hνm : ν < T.m) : ∃ (C d₀ : ℝ), 0 < C ∧ 1 ≤ d₀ ∧ ∀ (ω : Ultrafilter ℕ), (ω : Filter ℕ) ≤ atTop →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (β : ι → κ) (p : ℕ) (D : ℝ) (B : Set (ι × Plane)), d₀ ≤ D → Covered p B → SeparatedBy β D B →
      C * p * Real.exp (-(ν * (D / 3))) ≤ 1 / 2 →
      (∀ f, ‖S.Kread ω β B f‖ ≤ 2 * ‖f‖) ∧ (∀ f, |‖S.Kread ω β B f‖ ^ 2 - ‖S.KE ω B f‖ ^ 2| ≤ C * p * Real.exp (-(ν * (D / 3))) * ‖f‖ ^ 2) ∧
      ∀ A ⊆ B, ∀ f, S.Kread ω β A f = S.Kread ω β B (S.KE ω A f) := by
  obtain ⟨C, d₀, k₀, hC, hd, h⟩ := prop_products' T hIn ν hν hνm
  refine ⟨C, d₀, hC, hd, fun ω hω ι κ _ _ β p D B hD hB hsep hsmall => ?_⟩
  have q := fun k hk => h k hk ι κ β p D B hD hB hsep hsmall
  have b1 : Ultra.OpBdd fun k => S.readN k β B := LimB.opBdd_of_ev k₀ 2 fun k hk => (q k hk).2.1
  have ev : ∀ᶠ k in (ω : Filter ℕ), k₀ ≤ k := hω (eventually_ge_atTop k₀)
  refine ⟨fun f => ?_, fun f => ?_, fun A hA f => ?_⟩
  · exact (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right (Ultra.norm_map_le _ b1 2 (ev.mono fun k hk => (q k hk).2.1)) (norm_nonneg f))
  · -- almost isometric
    revert f
    refine Ultra.induction_mk (isClosed_le (by fun_prop) (by fun_prop)) fun x hx => ?_
    have hoB := VelMain.opBdd_EB (S := S) (ι := ι) B
    rw [ScalingSequence.KE, ScalingSequence.Kread, Ultra.map_mk _ hoB _ hx, Ultra.map_mk _ b1 _ hx]
    have h1 := (((Ultra.norm_mk (ω := ω) _ (b1.apply hx)).pow 2).sub ((Ultra.norm_mk (ω := ω) _ (hoB.apply hx)).pow 2)).abs
    have h2 := ((Ultra.norm_mk (ω := ω) x hx).pow 2).const_mul (C * p * Real.exp (-(ν * (D / 3))))
    refine le_of_tendsto_of_tendsto h1 h2 (ev.mono fun k hk => ?_)
    have h3 := (q k hk).2.2.1 (x k) (x k)
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
    have h4 : ((‖S.readN k β B (x k)‖ : ℂ)) ^ 2 - ((‖S.EB k B (x k)‖ : ℂ)) ^ 2 = ((‖S.readN k β B (x k)‖ ^ 2 - ‖S.EB k B (x k)‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h5 : ‖((‖S.readN k β B (x k)‖ ^ 2 - ‖S.EB k B (x k)‖ ^ 2 : ℝ) : ℂ)‖ ≤ C * p * Real.exp (-(ν * (D / 3))) * ‖x k‖ * ‖x k‖ := by rw [← h4]; exact h3
    rw [Complex.norm_real, Real.norm_eq_abs] at h5
    change |‖S.readN k β B (x k)‖ ^ 2 - ‖S.EB k B (x k)‖ ^ 2| ≤ C * p * Real.exp (-(ν * (D / 3))) * ‖x k‖ ^ 2
    rw [sq ‖x k‖, ← mul_assoc]
    exact h5
  · -- the region
    have hoA := VelMain.opBdd_EB (S := S) (ι := ι) A
    have e1 : ∀ᶠ k in (ω : Filter ℕ), S.readN k β A = (S.readN k β B).comp (S.EB k A) := ev.mono fun k hk => readN_sub hA (q k hk).1
    have b2 : Ultra.OpBdd fun k => S.readN k β A := LimB.opBdd_of_ev k₀ 2 fun k hk => by
      rw [readN_sub hA (q k hk).1]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      calc ‖S.readN k β B‖ * ‖S.EB k A‖ ≤ 2 * 1 := mul_le_mul (q k hk).2.1 (norm_EB_le S k A) (norm_nonneg _) (by norm_num)
        _ = 2 := mul_one 2
    have h1 : S.Kread ω β A = (S.Kread ω β B).comp (S.KE ω A) := by
      unfold ScalingSequence.Kread ScalingSequence.KE
      rw [Ultra.map_comp _ _ b1 hoA]
      refine Ultra.map_congr _ _ b2 (b1.comp hoA) (tendsto_const_nhds.congr' (e1.mono fun k hk => ?_))
      simp only [hk, sub_self, norm_zero]
    exact congrArg (fun P : S.KK ω ι →L[ℂ] S.KK ω κ => P f) h1

end rules

/-! ### The regions at the time `t` -/

section regions
variable {n : ℕ}

/-- The regions `t D i` in the copies `i`. -/
def farReg (D : Fin n → Set (ℝ × ℝ)) (t : ℝ) : Set (Fin n × Plane) := prodReg fun i => t • D i

/-- Their neighborhoods of the radius `d t / 3`. -/
def timeReg (D : Fin n → Set (ℝ × ℝ)) (d t : ℝ) : Set (Fin n × Plane) := nbhd (d * t / 3) (farReg D t)

lemma farReg_sep {κ : Type} (β : Fin n → κ) {D : Fin n → Set (ℝ × ℝ)} {d : ℝ} (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y) {t : ℝ} (ht : 0 ≤ t) : SeparatedBy β (d * t) (farReg D t) := by
  rintro ⟨i, _⟩ ⟨a, ha, rfl⟩ ⟨j, _⟩ ⟨b, hb, rfl⟩ hij -
  change d * t ≤ dist (t • a) (t • b)
  rw [dist_smul₀, Real.norm_of_nonneg ht, mul_comm]
  exact mul_le_mul_of_nonneg_left (hd i j hij a ha b hb) ht

lemma sep_nbhd {ι κ : Type} {β : ι → κ} {B : Set (ι × Plane)} {D s : ℝ} (h : SeparatedBy β D B) : SeparatedBy β (D - 2 * s) (nbhd s B) := by
  rintro x ⟨a, ha, hxa⟩ y ⟨b, hb, hyb⟩ hne hβ
  have h1 := h _ ha _ hb hne hβ
  simp only at h1
  have h2 : dist a b ≤ dist x.2 a + dist x.2 y.2 + dist y.2 b := by
    calc dist a b ≤ dist a x.2 + dist x.2 b := dist_triangle _ _ _
      _ ≤ dist a x.2 + (dist x.2 y.2 + dist y.2 b) := by gcongr; exact dist_triangle _ _ _
      _ = _ := by rw [dist_comm a x.2]; ring
  linarith

lemma covered_mono {ι : Type} {p : ℕ} {A B : Set (ι × Plane)} (h : A ⊆ B) (hB : Covered p B) : Covered p A := by
  obtain ⟨z, hz⟩ := hB
  exact ⟨z, fun x hx => hz x (h hx)⟩

/-- A bounded region at the scale `t` is covered by `C t²` balls. -/
lemma out_covered_ball (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : Covered (n * (2 * ⌈s⌉₊ + 1) ^ 2) {x : Fin n × Plane | dist x.2 0 ≤ s} := by
  have h1 : Covered n {x : Fin n × Plane | x.2 = 0} := ⟨fun j => (j, 0), fun x hx => ⟨x.1, rfl, by rw [show x.2 = 0 from hx, dist_self]; exact zero_le_one⟩⟩
  have h2 : Covered (n * (2 * ⌈s⌉₊ + 1) ^ 2) (nbhd s {x : Fin n × Plane | x.2 = 0}) := Clus.Covered.nbhd' h1 (Nat.le_ceil s)
  refine covered_mono (B := nbhd s {x : Fin n × Plane | x.2 = 0}) ?_ h2
  rintro x hx
  exact ⟨0, rfl, hx⟩

lemma timeReg_ball {D : Fin n → Set (ℝ × ℝ)} {R d : ℝ} (hR : ∀ i, ∀ x ∈ D i, ‖x‖ ≤ R) {t : ℝ} (ht : 0 ≤ t) : timeReg D d t ⊆ {x | dist x.2 0 ≤ (R + d / 3) * t} := by
  rintro ⟨i, y⟩ ⟨_, ⟨a, ha, rfl⟩, h⟩
  have h1 : ‖t • a‖ ≤ t * R := by rw [norm_smul, Real.norm_of_nonneg ht]; exact mul_le_mul_of_nonneg_left (hR i a ha) ht
  have h2 : dist y (t • a) ≤ d * t / 3 := h
  change dist y 0 ≤ _
  refine (dist_triangle _ (t • a) _).trans ?_
  rw [dist_zero_right]
  linarith

/-- An exponential beats the number of the patches. -/
lemma growth_patches (C : ℝ) (n : ℕ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) : ∀ᶠ t : ℝ in atTop, |C| * (n * (2 * ⌈a * t⌉₊ + 1) ^ 2 : ℕ) * Real.exp (-(c * t)) ≤ t ^ (-(1 : ℝ)) / 2 := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop hc (-3)).bound (c := 1 / (2 * (|C| * (n * (2 * a + 3) ^ 2) + 1))) (by positivity)
  filter_upwards [h1, eventually_ge_atTop 1] with t ht h0
  have ht0 : 0 < t := zero_lt_one.trans_le h0
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), neg_mul] at ht
  have h2 : (⌈a * t⌉₊ : ℝ) ≤ a * t + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h3 : (2 * (⌈a * t⌉₊ : ℝ) + 1) ^ 2 ≤ ((2 * a + 3) * t) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h4 : ((n * (2 * ⌈a * t⌉₊ + 1) ^ 2 : ℕ) : ℝ) ≤ n * (2 * a + 3) ^ 2 * t ^ 2 := by
    push_cast
    calc (n : ℝ) * (2 * (⌈a * t⌉₊ : ℝ) + 1) ^ 2 ≤ n * ((2 * a + 3) * t) ^ 2 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
      _ = _ := by ring
  set Q := |C| * (n * (2 * a + 3) ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have h5 : t ^ 2 * t ^ (-(3 : ℝ)) = t ^ (-(1 : ℝ)) := by rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; norm_num
  calc |C| * (n * (2 * ⌈a * t⌉₊ + 1) ^ 2 : ℕ) * Real.exp (-(c * t)) ≤ |C| * (n * (2 * a + 3) ^ 2 * t ^ 2) * (1 / (2 * (Q + 1)) * t ^ (-(3 : ℝ))) := by gcongr
    _ = Q / (Q + 1) * (t ^ 2 * t ^ (-(3 : ℝ))) / 2 := by rw [hQ]; field_simp
    _ ≤ 1 * (t ^ 2 * t ^ (-(3 : ℝ))) / 2 := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = _ := by rw [one_mul, h5]

/-- **The product map at late times.** -/
theorem read_late (hIn : LatticeInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {D : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y) :
    ∀ᶠ t : ℝ in atTop, (∀ f, ‖S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) f‖ ≤ 2 * ‖f‖) ∧
      (∀ f, |‖S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) f‖ ^ 2 - ‖S.KE ω (timeReg D d t) f‖ ^ 2| ≤ t ^ (-(1 : ℝ)) * ‖f‖ ^ 2) ∧
        ∀ A ⊆ timeReg D d t, ∀ f, S.Kread ω (fun _ : Fin n => ()) A f = S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (S.KE ω A f) := by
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
  have hsep : SeparatedBy (fun _ : Fin n => ()) (d * t / 3) (timeReg D d t) := by
    have h4 := sep_nbhd (s := d * t / 3) (farReg_sep (fun _ : Fin n => ()) hd ht0)
    have h5 : d * t - 2 * (d * t / 3) = d * t / 3 := by ring
    rwa [h5] at h4
  have hcov := covered_mono (timeReg_ball (d := d) hR ht0) (out_covered_ball n (s := (R + d / 3) * t) (by positivity))
  have he : T.m / 2 * (d * t / 3 / 3) = T.m / 2 * (d / 9) * t := by ring
  have hs : C * (n * (2 * ⌈(R + d / 3) * t⌉₊ + 1) ^ 2 : ℕ) * Real.exp (-(T.m / 2 * (d * t / 3 / 3))) ≤ t ^ (-(1 : ℝ)) / 2 := by
    rw [he]
    refine le_trans ?_ ht
    gcongr
    exact le_abs_self C
  obtain ⟨a1, a2, a3⟩ := h ω hω (Fin n) Unit (fun _ => ()) _ (d * t / 3) (timeReg D d t) h2 hcov hsep (by linarith)
  refine ⟨a1, fun f => (a2 f).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), a3⟩

/-- **Functionals over the regions `t D i`** are read by the product map. -/
theorem diag_late (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : ℕ) {D : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y) :
    ∀ᶠ t : ℝ in atTop, ∀ (A : CopyFunctional (Fin n)) (a : ℝ), NearT h A (farReg D t) → 0 ≤ a → (∀ᶠ k in (ω : Filter ℕ), ∫ σ, ‖A.onLattice S k σ‖ ^ 2 ∂(S.lawN (Fin n) k) ≤ a ^ 2) →
      ‖LimB.Kv S ω (LimB.relA (fun _ : Fin n => ()) A) - S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (LimB.Kv S ω A)‖ ≤ t ^ (-(1 : ℝ)) * a := by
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
  have hsep := farReg_sep (fun _ : Fin n => ()) hd ht0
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
  have q1 := fun k hk => h' k hk (Fin n) Unit (fun _ => ()) _ (d * t) (farReg D t) ((le_max_left _ _).trans h2) hcov hsep ((hs ht).trans (by linarith)) A hA
  have b2 : Ultra.OpBdd fun k => S.readN k (fun _ : Fin n => ()) (timeReg D d t) := LimB.opBdd_of_ev k₁ 2 fun k hk =>
    (h'' k hk (Fin n) Unit (fun _ => ()) _ (d * t) (farReg D t) ((le_max_right _ _).trans h2) hcov hsep ((hs ht').trans (by linarith))).2.2.2.2.2
  have e1 : LimB.Kv S ω (LimB.relA (fun _ : Fin n => ()) A) - S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (LimB.Kv S ω A) =
      Ultra.mk ω fun k => (LimB.relA (fun _ : Fin n => ()) A).rowVec S k - S.readN k (fun _ : Fin n => ()) (timeReg D d t) (A.rowVec S k) := by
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
variable {n : ℕ} (Em : T.Embedding ω)

/-- Tensor products are Lipschitz on balls. -/
lemma tp_sub_le {ι : Type} [Fintype ι] {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (x y : ι → T.H) (hx : ∀ i, ‖x i‖ ≤ M) (hy : ∀ i, ‖y i‖ ≤ M) (h : ∀ i, ‖x i - y i‖ ≤ δ) :
    ‖(HT.tp x : T.HH ι) - HT.tp y‖ ≤ Fintype.card ι * M ^ (Fintype.card ι - 1) * δ := by
  have h1 := (HT.tpL fun _ : ι => T.H).norm_image_sub_le x y
  have h2 : ‖HT.tpL fun _ : ι => T.H‖ ≤ 1 := ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun u => by
    rw [one_mul]; exact (HT.norm_tp u).le
  refine h1.trans ?_
  have h3 : max ‖x‖ ‖y‖ ≤ M := max_le ((pi_norm_le_iff_of_nonneg hM).2 hx) ((pi_norm_le_iff_of_nonneg hM).2 hy)
  have h4 : ‖x - y‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).2 h
  have h5 : 0 ≤ max ‖x‖ ‖y‖ := (norm_nonneg _).trans (le_max_left _ _)
  calc ‖HT.tpL fun _ : ι => T.H‖ * Fintype.card ι * max ‖x‖ ‖y‖ ^ (Fintype.card ι - 1) * ‖x - y‖ ≤ 1 * Fintype.card ι * M ^ (Fintype.card ι - 1) * δ := by gcongr
    _ = _ := by rw [one_mul]

lemma product_rowVec (A : Fin n → LocalFunctional) : LimB.Kv S ω (oneCopy (LocalFunctional.product A)) = LimB.Kv S ω (LimB.relA (fun _ : Fin n => ()) (Emb.cop A)) := by
  unfold LimB.Kv
  congr 1
  funext k
  refine Emb.rowVec_congr _ _ fun σ => ?_
  have h1 : (LimB.relA (fun _ : Fin n => ()) (Emb.cop A)).onLattice S k σ = (Emb.cop A).onLattice S k fun _ => σ () := rfl
  rw [h1, Emb.cop_onLattice]
  change ∏ i, (A i).F (fun j => S.field k ((LocalFunctional.product A).f (finSigmaFinEquiv ⟨i, j⟩)) (σ ())) = ∏ i, Emb.locF S (A i) k (σ ())
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Emb.locF
  congr 1
  funext j
  have h2 : (LocalFunctional.product A).f (finSigmaFinEquiv ⟨i, j⟩) = (A i).f j := by
    have h3 : ∀ q : Σ i, Fin (A i).d, q = ⟨i, j⟩ → (A q.1).f q.2 = (A i).f j := by rintro _ rfl; rfl
    exact h3 _ (Equiv.symm_apply_apply finSigmaFinEquiv (⟨i, j⟩ : Σ i, Fin (A i).d))
  rw [h2]

/-- **The vector of the product of a localized approximation** is close to the product map of the particle states. -/
theorem product_near (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) {D : Fin n → Set (ℝ × ℝ)} (hb : ∀ i, Bornology.IsBounded (D i)) {d : ℝ} (hd0 : 0 < d) (hd : ∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, d ≤ dist x y)
    {x : Fin n → T.H} {A : ℝ → Fin n → LocalFunctional} (hA : T.Localizes atTop D x A) :
    Tendsto (fun t : ℝ => ‖Em.emb Unit (up T (T.vecOf (LocalFunctional.product (A t)))) - S.Kread ω (fun _ : Fin n => ()) (timeReg D d t) (Em.emb (Fin n) (HT.tp fun i => T.U (0, 0, -t) (x i)))‖) atTop (nhds 0) := by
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
  filter_upwards [hover, hmom, diag_late (T := T) hIn hω h hb hd0 hd, read_late (T := T) hIn.lattice hω hb hd0 hd, hδ.eventually_le_const one_pos] with t b1 b2 b3 b4 b5
  have hδi : ∀ i, ‖T.vecOf (A t i) - T.U (0, 0, -t) (x i)‖ ≤ δ t := fun i =>
    Finset.single_le_sum (f := fun i => ‖T.vecOf (A t i) - T.U (0, 0, -t) (x i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hδ0 : 0 ≤ δ t := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have e1 : Em.emb Unit (up T (T.vecOf (LocalFunctional.product (A t)))) = LimB.Kv S ω (LimB.relA (fun _ : Fin n => ()) (Emb.cop (A t))) := by
    rw [emb_vecOf]; exact product_rowVec (A t)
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
  set J := S.Kread ω (fun _ : Fin n => ()) (timeReg D d t)
  calc _ ≤ ‖LimB.Kv S ω (LimB.relA (fun _ : Fin n => ()) (Emb.cop (A t))) - J (LimB.Kv S ω (Emb.cop (A t)))‖ + ‖J (LimB.Kv S ω (Emb.cop (A t))) - J (Em.emb (Fin n) (HT.tp fun i => T.U (0, 0, -t) (x i)))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ t ^ (-(1 : ℝ)) * a + 2 * (Fintype.card (Fin n) * M ^ (Fintype.card (Fin n) - 1) * δ t) := by
        refine add_le_add e3 ?_
        rw [← map_sub, ← e2, ← map_sub]
        refine (b4.1 _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [LinearIsometry.norm_map]; exact e4

end approx

end IsingCompleteness.VelMain
