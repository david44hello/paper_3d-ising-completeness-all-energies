-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.ClustersDensity

/-!
# Clusters: several separated excitations (Lemma 3.2)

The joint density of the spins on a finite set at two times, relative to independent rows, is a product up to a small error. So a function of the row that is
excited in `n` separated sets has a small matrix element, like `n` independent excitations.
-/

@[expose] public section

namespace IsingCompleteness
open scoped ENNReal InnerProductSpace
open MeasureTheory Filter

namespace Clus

/-! ### Cylinders -/

section cyl
variable {ι : Type}

/-- The configurations that agree with `σ` on `W`. -/
def cyl (W : Set (ι × Site)) (σ : ι → Spins) : Set (ι → Spins) := {ω | ∀ z ∈ W, ω z.1 z.2 = σ z.1 z.2}

theorem cyl_eq (W : Set (ι × Site)) (σ : ι → Spins) : cyl W σ = restr W ⁻¹' {restr W σ} := by
  ext ω
  constructor
  · intro h; exact funext fun z => h z.1 z.2
  · intro h z hz; exact congrFun (h : restr W ω = restr W σ) ⟨z, hz⟩

theorem cyl_meas {W : Set (ι × Site)} (hW : W.Finite) (σ : ι → Spins) : MeasurableSet[copyAlg W] (cyl W σ) := by
  have := hW.to_subtype
  rw [cyl_eq]
  exact measurable_restr W (measurableSet_singleton _)

theorem cyl_congr {W : Set (ι × Site)} {σ τ : ι → Spins} (h : ∀ z ∈ W, σ z.1 z.2 = τ z.1 z.2) : cyl W σ = cyl W τ := by
  ext ω; exact forall₂_congr fun z hz => by rw [h z hz]

theorem cyl_union (U V : Set (ι × Site)) (σ : ι → Spins) : cyl (U ∪ V) σ = cyl U σ ∩ cyl V σ := by
  ext ω
  exact ⟨fun h => ⟨fun z hz => h z (Or.inl hz), fun z hz => h z (Or.inr hz)⟩, fun h z hz => hz.elim (h.1 z) (h.2 z)⟩

/-- A function that depends on the spins of a finite set is measurable for these spins. -/
theorem measurable_of_dep {Y : Set (ι × Site)} (hY : Y.Finite) {Z : Type*} [MeasurableSpace Z] {f : (ι → Spins) → Z}
    (h : ∀ σ τ : ι → Spins, (∀ z ∈ Y, σ z.1 z.2 = τ z.1 z.2) → f σ = f τ) : Measurable[copyAlg Y] f := by
  classical
  have := hY.to_subtype
  let ex : (Y → Bool) → ι → Spins := fun u i x => if hx : (i, x) ∈ Y then u ⟨(i, x), hx⟩ else true
  have e : f = (fun u => f (ex u)) ∘ restr Y := by
    funext σ
    refine h _ _ fun z hz => ?_
    simp only [ex, restr]
    rw [dite_eq_left hz]
  rw [e]
  exact (measurable_of_finite fun u => f (ex u)).comp (measurable_restr Y)

variable (S : ScalingSequence) (k : ℕ) [Fintype ι]

/-- The probability of a cylinder. -/
noncomputable def qq (W : Set (ι × Site)) (σ : ι → Spins) : ℝ := (S.lawN ι k).real (cyl W σ)

theorem qq_pos {W : Set (ι × Site)} (hW : W.Finite) (σ : ι → Spins) : 0 < qq S k W σ := by
  classical
  let A : ι → Finset Site := fun i => (hW.toFinset.filter fun z => z.1 = i).image Prod.snd
  have e : cyl W σ = Set.pi Set.univ fun i => {τ : Spins | AgreeOn (A i) (σ i) τ} := by
    ext ω
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, AgreeOn, A, Finset.mem_image, Finset.mem_filter,
      Set.Finite.mem_toFinset]
    constructor
    · rintro h i x ⟨z, ⟨hz, rfl⟩, rfl⟩; exact (h z hz).symm
    · intro h z hz; exact (h z.1 z.2 ⟨z, ⟨hz, rfl⟩, rfl⟩).symm
  unfold qq Measure.real
  rw [e, ScalingSequence.lawN, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_pos fun i _ => cylProb_pos (S.β k) (S.μ k) (S.bulk k) (A i) (σ i)

theorem qq_congr {W : Set (ι × Site)} {σ τ : ι → Spins} (h : ∀ z ∈ W, σ z.1 z.2 = τ z.1 z.2) : qq S k W σ = qq S k W τ := by
  unfold qq; rw [cyl_congr h]

theorem qq_empty (σ : ι → Spins) : qq S k ∅ σ = 1 := by
  have : cyl (∅ : Set (ι × Site)) σ = Set.univ := by ext ω; simp [cyl]
  unfold qq; rw [this]; simp

variable {S k}

/-- Mixing with pinned spins, for cylinders. -/
theorem cyl_pins {U V N : Set (ι × Site)} {c : ℝ} (hM : Mix (S.lawN ι k) (copyAlg U) (copyAlg V) (copyAlg N) c) (hU : U.Finite) (hV : V.Finite)
    (hN : N.Finite) (σ : ι → Spins) :
    qq S k (U ∪ V ∪ N) σ * qq S k N σ ≤ c * (qq S k (U ∪ N) σ * qq S k (V ∪ N) σ) ∧
      qq S k (U ∪ N) σ * qq S k (V ∪ N) σ ≤ c * (qq S k (U ∪ V ∪ N) σ * qq S k N σ) := by
  set P := S.lawN ι k with hP
  have mU := cyl_meas hU σ
  have mV := cyl_meas hV σ
  have mN := cyl_meas hN σ
  have mU' := copyAlg_le U _ mU
  have mV' := copyAlg_le V _ mV
  have mN' := copyAlg_le N _ mN
  have hσ : σ ∈ cyl N σ := fun z _ => rfl
  have hcN := copyAlg_le N
  have const : ∀ A : Set (ι → Spins), ∀ ω ∈ cyl N σ, (P[ind A|copyAlg N]) ω = (P[ind A|copyAlg N]) σ := fun A ω hω =>
    dep_of_measurable (A := N) (stronglyMeasurable_condExp.measurable) hω
  have e0 : ∀ {A : Set (ι → Spins)}, MeasurableSet A → ∫ x, ind A x ∂P = P.real A := by
    intro A hA
    have := integral_ind_mul P hA (fun _ => 1)
    simpa using this
  have val : ∀ {A : Set (ι → Spins)}, MeasurableSet A → (P[ind A|copyAlg N]) σ * qq S k N σ = P.real (A ∩ cyl N σ) := by
    intro A hA
    have h1 := integral_mul_condExp hcN (memLp_ind P hA 2) (memLp_ind P mN' 2) (ind_sm mN)
    have h2 : ∫ x, ind A x * ind (cyl N σ) x ∂P = P.real (A ∩ cyl N σ) := by
      rw [← e0 (hA.inter mN')]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      unfold ind; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ cyl N σ <;> simp [h1, h2]
    have h3 : ∫ x, (P[ind A|copyAlg N]) x * ind (cyl N σ) x ∂P = (P[ind A|copyAlg N]) σ * qq S k N σ := by
      rw [qq, ← hP, ← e0 mN', ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ cyl N σ
      · simp only [const A x hx]
      · simp [ind, hx]
    rw [← h3, ← h1, h2]
  have l1 : ∫ x, ind (cyl N σ) x * (ind (cyl U σ) x * ind (cyl V σ) x) ∂P = qq S k (U ∪ V ∪ N) σ := by
    rw [qq, ← hP, cyl_union, cyl_union, ← e0 ((mU'.inter mV').inter mN')]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold ind; by_cases h1 : x ∈ cyl U σ <;> by_cases h2 : x ∈ cyl V σ <;> by_cases h3 : x ∈ cyl N σ <;> simp [h1, h2, h3]
  have l2 : ∫ x, ind (cyl N σ) x * ((P[ind (cyl U σ)|copyAlg N]) x * (P[ind (cyl V σ)|copyAlg N]) x) ∂P =
      (P[ind (cyl U σ)|copyAlg N]) σ * (P[ind (cyl V σ)|copyAlg N]) σ * qq S k N σ := by
    rw [qq, ← hP, ← e0 mN', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ cyl N σ
    · simp only [const _ x hx]; ring
    · simp [ind, hx]
  have k1 := hM.up _ _ _ mU mV mN
  have k2 := hM.lo _ _ _ mU mV mN
  rw [l1, l2] at k1 k2
  have vU := val mU'
  have vV := val mV'
  rw [← cyl_union] at vU vV
  have hq := (qq_pos S k hN σ).le
  have e3 : qq S k (U ∪ N) σ * qq S k (V ∪ N) σ =
      ((P[ind (cyl U σ)|copyAlg N]) σ * (P[ind (cyl V σ)|copyAlg N]) σ * qq S k N σ) * qq S k N σ := by
    rw [show qq S k (U ∪ N) σ = P.real (cyl (U ∪ N) σ) from rfl, show qq S k (V ∪ N) σ = P.real (cyl (V ∪ N) σ) from rfl, ← vU, ← vV]; ring
  rw [e3]
  constructor
  · calc _ ≤ (c * ((P[ind (cyl U σ)|copyAlg N]) σ * (P[ind (cyl V σ)|copyAlg N]) σ * qq S k N σ)) * qq S k N σ := mul_le_mul_of_nonneg_right k1 hq
      _ = _ := by ring
  · calc _ ≤ (c * qq S k (U ∪ V ∪ N) σ) * qq S k N σ := mul_le_mul_of_nonneg_right k2 hq
      _ = _ := by ring

end cyl

/-! ### Two times -/

section two
variable {ι : Type}

/-- `σ` at time zero and `σ'` at the time `t`. -/
def gl (t : ℕ) (σ σ' : ι → Spins) : ι → Spins := fun i x => if x.2.2 = 0 then σ i x else σ' i (x.1, x.2.1, x.2.2 - t)

/-- The sites of `A` at the two times. -/
def two (t : ℕ) (A : Set (ι × Site)) : Set (ι × Site) := A ∪ shiftSites (fun _ => t) A

theorem two_union (t : ℕ) (A B : Set (ι × Site)) : two t (A ∪ B) = two t A ∪ two t B := by
  ext z; simp only [two, shiftSites, Set.mem_union, Set.mem_ofPred_eq]; tauto

/-- The set consists of sites of the row at time zero. -/
def IsRow (A : Set (ι × Site)) : Prop := ∀ z ∈ A, z.2.2.2 = 0

theorem IsRow.mono {A B : Set (ι × Site)} (h : IsRow B) (hAB : A ⊆ B) : IsRow A := fun z hz => h z (hAB hz)

theorem shiftSites_finite {A : Set (ι × Site)} (hA : A.Finite) (t : ℕ) : (shiftSites (fun _ => t) A).Finite := by
  refine (hA.image fun z : ι × Site => ((z.1, (z.2.1, z.2.2.1, z.2.2.2 + (t : ℤ))) : ι × Site)).subset fun z hz =>
    ⟨(z.1, (z.2.1, z.2.2.1, z.2.2.2 - (t : ℤ))), hz, ?_⟩
  simp

theorem two_finite {A : Set (ι × Site)} (hA : A.Finite) (t : ℕ) : (two t A).Finite := hA.union (shiftSites_finite hA t)

theorem gl_left {t : ℕ} {σ σ' : ι → Spins} {A : Set (ι × Site)} (hA : IsRow A) : ∀ z ∈ A, gl t σ σ' z.1 z.2 = σ z.1 z.2 := by
  intro z hz; unfold gl; rw [ite_eq_left (hA z hz)]

theorem gl_right {t : ℕ} (ht : 0 < t) {σ σ' : ι → Spins} {A : Set (ι × Site)} (hA : IsRow A) :
    ∀ z ∈ shiftSites (fun _ => t) A, gl t σ σ' z.1 z.2 = σ' z.1 (z.2.1, z.2.2.1, z.2.2.2 - t) := by
  intro z hz; unfold gl
  have h : z.2.2.2 - (t : ℤ) = 0 := hA _ hz
  rw [ite_eq_right (by omega)]

theorem gl_congr {t : ℕ} (ht : 0 < t) {σ τ σ' τ' : ι → Spins} {A : Set (ι × Site)} (hA : IsRow A) (h : ∀ z ∈ A, σ z.1 z.2 = τ z.1 z.2)
    (h' : ∀ z ∈ A, σ' z.1 z.2 = τ' z.1 z.2) : ∀ z ∈ two t A, gl t σ σ' z.1 z.2 = gl t τ τ' z.1 z.2 := by
  rintro z (hz | hz)
  · rw [gl_left hA z hz, gl_left hA z hz, h z hz]
  · rw [gl_right ht hA z hz, gl_right ht hA z hz]; exact h' _ hz

theorem cyl_two {t : ℕ} (ht : 0 < t) {A : Set (ι × Site)} (hA : IsRow A) (σ σ' : ι → Spins) :
    cyl (two t A) (gl t σ σ') = cyl A σ ∩ shiftTime (fun _ => t) ⁻¹' cyl A σ' := by
  rw [two, cyl_union, cyl_congr (gl_left hA)]
  congr 1
  ext ω
  constructor
  · intro h z hz
    have hz' : ((z.1, (z.2.1, z.2.2.1, z.2.2.2 + t)) : ι × Site) ∈ shiftSites (fun _ => t) A := by simpa [shiftSites] using hz
    have h1 := h _ hz'
    rw [gl_right ht hA _ hz'] at h1
    simpa [shiftTime] using h1
  · intro h z hz
    rw [gl_right ht hA _ hz]
    have h1 := h _ hz
    simpa [shiftTime] using h1

variable (S : ScalingSequence) (k : ℕ) [Fintype ι]

/-- The joint density of the spins on `A` at the two times, relative to independent rows. -/
noncomputable def gg (t : ℕ) (A : Set (ι × Site)) (σ σ' : ι → Spins) : ℝ := qq S k (two t A) (gl t σ σ') / (qq S k A σ * qq S k A σ')

variable {S k}

theorem gg_pos {t : ℕ} {A : Set (ι × Site)} (hA : A.Finite) (σ σ' : ι → Spins) : 0 < gg S k t A σ σ' :=
  div_pos (qq_pos S k (two_finite hA t) _) (mul_pos (qq_pos S k hA _) (qq_pos S k hA _))

theorem gg_congr {t : ℕ} (ht : 0 < t) {A : Set (ι × Site)} (hA : IsRow A) {σ τ σ' τ' : ι → Spins} (h : ∀ z ∈ A, σ z.1 z.2 = τ z.1 z.2)
    (h' : ∀ z ∈ A, σ' z.1 z.2 = τ' z.1 z.2) : gg S k t A σ σ' = gg S k t A τ τ' := by
  unfold gg
  rw [qq_congr S k (gl_congr ht hA h h'), qq_congr S k h, qq_congr S k h']

/-- The density is close to one if the time is long. -/
theorem gg_near_one {C d₀ ν : ℝ} (hM : MixAt S k C d₀ ν) {n p : ℕ} (hn : 0 < n) (hR : 0 < S.R k) (hd : d₀ ≤ n)
    (hθ : MeasurePreserving (shiftTime fun _ => n * S.R k) (S.lawN ι k) (S.lawN ι k)) {A : Set (ι × Site)} (hA : IsRow A) (hp : Patched (S.R k) p A)
    (σ σ' : ι → Spins) :
    gg S k (n * S.R k) A σ σ' ≤ Real.exp (C * p * Real.exp (-(ν * n))) ∧ 1 ≤ Real.exp (C * p * Real.exp (-(ν * n))) * gg S k (n * S.R k) A σ σ' := by
  set t := n * S.R k with ht
  have ht0 : 0 < t := Nat.mul_pos hn hR
  have hfin := hp.finite
  have hap : Apart (S.R k) (n : ℝ) A (shiftSites (fun _ => t) A) := by
    intro x hx y hy _
    have h1 : x.2.2.2 = 0 := hA x hx
    have h2 : y.2.2.2 - (t : ℤ) = 0 := hA _ hy
    have h3 : (t : ℤ) ≤ siteDist x.2 y.2 := by
      have : |x.2.2.2 - y.2.2.2| = (t : ℤ) := by rw [h1, show y.2.2.2 = (t : ℤ) by omega]; simp
      rw [← this]; exact (le_max_right _ _).trans (le_max_right _ _)
    have h4 : ((t : ℤ) : ℝ) ≤ (siteDist x.2 y.2 : ℝ) := by exact_mod_cast h3
    calc (n : ℝ) * S.R k = ((t : ℤ) : ℝ) := by rw [ht]; push_cast; ring
      _ ≤ _ := h4
  have key := cyl_pins (hM ι p n A _ ∅ hd hp hap) hfin (shiftSites_finite hfin t) Set.finite_empty (gl t σ σ')
  simp only [Set.union_empty, qq_empty, mul_one] at key
  have e1 : qq S k A (gl t σ σ') = qq S k A σ := qq_congr S k (gl_left hA)
  have e2 : qq S k (shiftSites (fun _ => t) A) (gl t σ σ') = qq S k A σ' := by
    unfold qq Measure.real
    rw [← hθ.measure_preimage (copyAlg_le A _ (cyl_meas hfin σ')).nullMeasurableSet]
    congr 2
    ext ω
    constructor
    · intro h z hz
      have hz' : ((z.1, (z.2.1, z.2.2.1, z.2.2.2 + t)) : ι × Site) ∈ shiftSites (fun _ => t) A := by simpa [shiftSites] using hz
      have h1 := h _ hz'
      rw [gl_right ht0 hA _ hz'] at h1
      simpa [shiftTime] using h1
    · intro h z hz
      rw [gl_right ht0 hA _ hz]
      have h1 := h _ hz
      simpa [shiftTime] using h1
  rw [e1, e2] at key
  have hq := mul_pos (qq_pos S k hfin σ) (qq_pos S k hfin σ')
  constructor
  · unfold gg; rw [div_le_iff₀ hq]; exact key.1
  · unfold gg; rw [← mul_div_assoc, le_div_iff₀ hq, one_mul]; exact key.2

theorem three_factors {c x y u v u' v' : ℝ} (hc : 0 < c) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) (hu' : 0 < u') (hv' : 0 < v')
    (h1 : x ≤ c * y) (h2 : u ≤ c * v) (h3 : u' ≤ c * v') : x / (v * v') ≤ c ^ 3 * (y / (u * u')) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hv hv') (mul_pos hu hu')]
  calc x * (u * u') ≤ (c * y) * ((c * v) * (c * v')) :=
        mul_le_mul h1 (mul_le_mul h2 h3 hu'.le (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- The density factorizes over sets at a large distance, given the spins on `N`. -/
theorem gg_step {U V N : Set (ι × Site)} {t : ℕ} {c : ℝ} (hc : 0 < c) (hU : U.Finite) (hV : V.Finite) (hN : N.Finite) (rU : IsRow U)
    (rV : IsRow V) (rN : IsRow N) (ht : 0 < t)
    (h1 : Mix (S.lawN ι k) (copyAlg U) (copyAlg V) (copyAlg N) c)
    (h2 : Mix (S.lawN ι k) (copyAlg (two t U)) (copyAlg (two t V)) (copyAlg (two t N)) c) (σ σ' : ι → Spins) :
    gg S k t (U ∪ V ∪ N) σ σ' * gg S k t N σ σ' ≤ c ^ 3 * (gg S k t (U ∪ N) σ σ' * gg S k t (V ∪ N) σ σ') ∧
      gg S k t (U ∪ N) σ σ' * gg S k t (V ∪ N) σ σ' ≤ c ^ 3 * (gg S k t (U ∪ V ∪ N) σ σ' * gg S k t N σ σ') := by
  have a := cyl_pins h1 hU hV hN σ
  have a' := cyl_pins h1 hU hV hN σ'
  have b := cyl_pins h2 (two_finite hU t) (two_finite hV t) (two_finite hN t) (gl t σ σ')
  rw [← two_union, ← two_union, ← two_union, ← two_union] at b
  have p : ∀ {W : Set (ι × Site)}, W.Finite → ∀ τ, 0 < qq S k W τ := fun hW τ => qq_pos S k hW τ
  have fUV := (hU.union hV).union hN
  have fU := hU.union hN
  have fV := hV.union hN
  have e : ∀ A B : Set (ι × Site), gg S k t A σ σ' * gg S k t B σ σ' =
      (qq S k (two t A) (gl t σ σ') * qq S k (two t B) (gl t σ σ')) / ((qq S k A σ * qq S k B σ) * (qq S k A σ' * qq S k B σ')) := by
    intro A B; unfold gg; rw [div_mul_div_comm]; congr 1; ring
  rw [e, e]
  exact ⟨three_factors hc (mul_pos (p (two_finite fU t) _) (p (two_finite fV t) _)) (mul_pos (p fU _) (p fV _)) (mul_pos (p fUV _) (p hN _))
      (mul_pos (p fU _) (p fV _)) (mul_pos (p fUV _) (p hN _)) b.1 a.2 a'.2,
    three_factors hc (mul_pos (p (two_finite fUV t) _) (p (two_finite hN t) _)) (mul_pos (p fUV _) (p hN _)) (mul_pos (p fU _) (p fV _))
      (mul_pos (p fUV _) (p hN _)) (mul_pos (p fU _) (p fV _)) b.2 a.1 a'.1⟩

theorem Apart.two {R : ℕ} {d : ℝ} {U V : Set (ι × Site)} (hR : 0 < R) (rU : IsRow U) (rV : IsRow V)
    (h : ∀ x ∈ U, ∀ y ∈ V, x.1 = y.1 → d ≤ dist (pos R x.2) (pos R y.2)) (t : ℕ) : Apart R d (two t U) (two t V) := by
  have key : ∀ {A : Set (ι × Site)}, ∀ x ∈ Clus.two t A, ∃ x' ∈ A, x'.1 = x.1 ∧ pos R x'.2 = pos R x.2 := by
    rintro A x (hx | hx)
    · exact ⟨x, hx, rfl, rfl⟩
    · exact ⟨_, hx, rfl, rfl⟩
  refine apart_of_dist hR fun x hx y hy hxy => ?_
  obtain ⟨x', h1, h2, h3⟩ := key x hx
  obtain ⟨y', h4, h5, h6⟩ := key y hy
  rw [← h3, ← h6]
  exact h x' h1 y' h4 (by rw [h2, h5, hxy])

/-- The density of many separated sets. -/
theorem gg_prod {C d₀ ν : ℝ} (hM : MixAt S k C d₀ ν) (hR : 0 < S.R k) {J : Type} [DecidableEq J] (K : Finset J) (a : J → Set (ι × Site))
    (b : Set (ι × Site)) {p : ℕ} {d : ℝ} (hd : d₀ ≤ d) (hC : 0 ≤ C) (ha : ∀ i ∈ K, Patched (S.R k) p (a i)) (hb : b.Finite) (ra : ∀ i ∈ K, IsRow (a i)) (rb : IsRow b)
    (hsep : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → ∀ x ∈ a i, ∀ y ∈ a j, x.1 = y.1 → d ≤ dist (pos (S.R k) x.2) (pos (S.R k) y.2)) {t : ℕ} (ht : 0 < t) (σ σ' : ι → Spins) :
    let c := Real.exp (C * (p + p : ℕ) * Real.exp (-(ν * d))) ^ 3
    let w := fun i => gg S k t (a i ∪ b) σ σ' / gg S k t b σ σ'
    ∀ L ⊆ K, gg S k t ((⋃ i ∈ L, a i) ∪ b) σ σ' / gg S k t b σ σ' ≤ c ^ L.card * ∏ i ∈ L, w i ∧
      ∏ i ∈ L, w i ≤ c ^ L.card * (gg S k t ((⋃ i ∈ L, a i) ∪ b) σ σ' / gg S k t b σ σ') := by
  intro c w L
  have gb := gg_pos (S := S) (k := k) (t := t) hb σ σ'
  have hc0 : 0 < Real.exp (C * (p + p : ℕ) * Real.exp (-(ν * d))) := Real.exp_pos _
  have hc : 0 < c := pow_pos hc0 3
  induction L using Finset.induction_on with
  | empty => intro _; simp [div_self gb.ne']
  | insert i L hi ih =>
    intro hL
    have hiK : i ∈ K := hL (Finset.mem_insert_self i L)
    have hLK : L ⊆ K := (Finset.subset_insert i L).trans hL
    obtain ⟨h1, h2⟩ := ih hLK
    set V := ⋃ j ∈ L, a j with hV
    have hVf : V.Finite := L.finite_toSet.biUnion fun j hj => (ha j (hLK hj)).finite
    have rV : IsRow V := by
      intro z hz
      obtain ⟨j, hj, hz⟩ := Set.mem_iUnion₂.1 hz
      exact ra j (hLK hj) z hz
    have sepV : ∀ x ∈ a i, ∀ y ∈ V, x.1 = y.1 → d ≤ dist (pos (S.R k) x.2) (pos (S.R k) y.2) := by
      intro x hx y hy hxy
      obtain ⟨j, hj, hy⟩ := Set.mem_iUnion₂.1 hy
      exact hsep i hiK j (hLK hj) (fun h => hi (h ▸ hj)) x hx y hy hxy
    have pat1 : Patched (S.R k) (p + p) (a i) := by
      have := (ha i hiK).union (ha i hiK); rwa [Set.union_self] at this
    have pat2 : Patched (S.R k) (p + p) (two t (a i)) := by
      refine (ha i hiK).union ?_
      obtain ⟨z, hz⟩ := ha i hiK
      refine ⟨fun j => ((z j).1, ((z j).2.1, (z j).2.2.1, (z j).2.2.2 + t)), fun x hx => ?_⟩
      obtain ⟨j, hj1, hj2⟩ := hz _ hx
      refine ⟨j, hj1, ?_⟩
      simp only [siteDist] at hj2 ⊢
      rw [show x.2.2.2 - ((z j).2.2.2 + (t : ℤ)) = x.2.2.2 - t - (z j).2.2.2 by ring]
      exact hj2
    have ap1 : Apart (S.R k) d (a i) V := apart_of_dist hR sepV
    have st := gg_step hc0 (ha i hiK).finite hVf hb (ra i hiK) rV rb ht (hM ι (p + p) d _ _ b hd pat1 ap1)
      (hM ι (p + p) d _ _ (two t b) hd pat2 (Apart.two hR (ra i hiK) rV sepV t)) σ σ'
    have eU : (⋃ j ∈ insert i L, a j) = a i ∪ V := by rw [Finset.set_biUnion_insert]
    rw [eU, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    set g0 := gg S k t b σ σ'
    set gU := gg S k t (a i ∪ b) σ σ'
    set gV := gg S k t (V ∪ b) σ σ'
    set gA := gg S k t (a i ∪ V ∪ b) σ σ'
    have gUp : 0 < gU := gg_pos ((ha i hiK).finite.union hb) σ σ'
    have gVp : 0 < gV := gg_pos (hVf.union hb) σ σ'
    have gAp : 0 < gA := gg_pos (((ha i hiK).finite.union hVf).union hb) σ σ'
    have wi : w i = gU / g0 := rfl
    have wp : 0 < w i := div_pos gUp gb
    have cp : 0 < c ^ L.card := pow_pos hc _
    have pp : 0 ≤ ∏ j ∈ L, w j := Finset.prod_nonneg fun j hj => (div_pos (gg_pos ((ha j (hLK hj)).finite.union hb) σ σ') gb).le
    have s1 : gA / g0 ≤ c * (w i * (gV / g0)) := by
      rw [wi, div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ gb (mul_pos gb gb)]
      nlinarith [st.1]
    have s2 : w i * (gV / g0) ≤ c * (gA / g0) := by
      rw [wi, div_mul_div_comm, ← mul_div_assoc, div_le_div_iff₀ (mul_pos gb gb) gb]
      nlinarith [st.2]
    constructor
    · calc gA / g0 ≤ c * (w i * (gV / g0)) := s1
        _ ≤ c * (w i * (c ^ L.card * ∏ j ∈ L, w j)) := by gcongr
        _ = _ := by ring
    · calc w i * ∏ j ∈ L, w j ≤ w i * (c ^ L.card * (gV / g0)) := by gcongr
        _ = c ^ L.card * (w i * (gV / g0)) := by ring
        _ ≤ c ^ L.card * (c * (gA / g0)) := by gcongr
        _ = _ := by ring

end two

end Clus

end IsingCompleteness
