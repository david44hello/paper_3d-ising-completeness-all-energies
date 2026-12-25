-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Calculus.QuantCommThm

/-!
# Commutators with a motion, with a condition for every row of a matrix

`comm_avg_row` is the group commutator average for matrices of symbols: at every point and for every row the first symbol is locally constant or the second one vanishes, and the neighborhoods may depend on the row. The proof is the one in `QuantCommThm.lean`, only the
symbols of the product data are computed row by row.
-/

@[expose] public section

namespace IsingCompleteness.Bst
open Quant Set Metric MeasureTheory Filter
open scoped ContDiff Topology

section rm
variable {B X : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The data multiplied from the right with an operator. -/
noncomputable def rmD (σ : Dat B (Bd X)) (A : Bd X) : Dat B (Bd X) where
  P := σ.P
  μ := σ.μ
  f p := σ.f p * A
  j := σ.j
  j_meas := σ.j_meas
  mom n := by
    have h := ((ContinuousLinearMap.mul ℂ (Bd X)).flip A).integrable_comp (σ.mom n)
    refine h.congr (Eventually.of_forall fun p => ?_)
    change (_ • σ.f p) * A = _ • (σ.f p * A)
    rw [smul_mul_assoc]

theorem symL_mul_right [BorelSpace B] [CompleteSpace X] (σ : Dat B (Bd X)) (A : Bd X) (l : B →L[ℝ] ℝ) : σ.symL l * A = ∫ p, Complex.exp (Complex.I * (l (σ.j p) : ℝ)) • (σ.f p * A) ∂σ.μ := by
  have h := (((ContinuousLinearMap.mul ℂ (Bd X)).flip A).integral_comp_comm (σ.int_exp l)).symm
  refine h.trans (integral_congr_ae (Eventually.of_forall fun p => ?_))
  change (_ • σ.f p) * A = _ • (σ.f p * A)
  rw [smul_mul_assoc]

end rm

section tup
variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem row_alg {A : Type} [Ring A] {a b P : A} (h2 : P * P = P) (hb : P * b = b * P) : (a * (1 * (b * 1))) * P = (a * P) * (1 * ((b * P) * 1)) := by
  rw [one_mul, mul_one, one_mul, mul_one, mul_assoc a P, ← mul_assoc P, hb, mul_assoc b P, h2, mul_assoc]

/-- The product data of three symbols, written out. -/
noncomputable def tri (a b c : Dat V (Bd X)) : Dat (Fin 3 → V) (Bd X) :=
  (a.prod ((b.prod ((c.prod (Dat.tup (![] : Fin 0 → Dat V (Bd X)))).push (Dat.consL V 0))).push (Dat.consL V 1))).push (Dat.consL V 2)

omit [CompleteSpace X] in
theorem tup3_eq (a b c : Dat V (Bd X)) : Dat.tup ![a, b, c] = tri a b c := rfl

/-- The symbol of the product data on one row. -/
theorem mulFn_tup_row (σ : Dat V (Bd X)) (c : V) (η : Dat V (Bd X)) (P : Bd X) (hP2 : P * P = P) (hPη : ∀ p, P * η.f p = η.f p * P) (g : (Fin 3 → V) → ℝ) (hg : Dat.Poly g) (l : (Fin 3 → V) →L[ℝ] ℝ) :
    ((Dat.tup ![σ, Dat.pt c 1, η]).mulFn g hg).symL l * P = ((Dat.tup ![rmD σ P, Dat.pt c 1, rmD η P]).mulFn g hg).symL l := by
  rw [tup3_eq, tup3_eq, symL_mul_right]
  change ∫ q, Complex.exp (Complex.I * (l ((tri σ (Dat.pt c 1) η).j q) : ℝ)) • ((((g ((tri σ (Dat.pt c 1) η).j q) : ℝ) : ℂ) • (σ.f q.1 * (1 * (η.f q.2.2.1 * 1)))) * P) ∂(tri σ (Dat.pt c 1) η).μ =
    ∫ q, Complex.exp (Complex.I * (l ((tri σ (Dat.pt c 1) η).j q) : ℝ)) • (((g ((tri σ (Dat.pt c 1) η).j q) : ℝ) : ℂ) • ((σ.f q.1 * P) * (1 * ((η.f q.2.2.1 * P) * 1)))) ∂(tri σ (Dat.pt c 1) η).μ
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only
  rw [smul_mul_assoc, row_alg hP2 (hPη _)]

end tup

section sym
variable {V X : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

theorem sym_rmD (σ : Dat V (Bd X)) (A : Bd X) (l : V) : (rmD σ A).sym l = σ.sym l * A := (symL_mul_right σ A (innerSL ℝ l)).symm

end sym

section
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 800000 in
/-- The commutator on the image of an average under `η`, if for every row `j` and at every point `σ` is locally constant or `η` vanishes. This is the group commutator average with a condition for every row of its own. -/
theorem comm_avg_row (𝔾 : LocGroup E V) {υ : E → ℝ} (hυ : IsBump υ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s h θ : ℝ, 0 < s → 0 < h → 0 < θ → 4 * s ≤ 𝔾.ρ → h / θ ≤ c₀ → (h / θ) ^ 2 ≤ c₀ * s →
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Γ : LocRep 𝔾 h X) (v : X) (σ η : Dat V (Bd X)), σ.Comm Γ → η.Comm Γ →
        ∀ (J : Type) [Fintype J] (Pr : J → Bd X), ∑ i, Pr i = 1 → (∀ i, Pr i * Pr i = Pr i) → (∀ i p, Pr i * η.f p = η.f p * Pr i) →
        (∀ i l, (∃ m, ∀ᶠ l' in 𝓝 l, (rmD σ (Pr i)).sym l' = m) ∨ ∀ᶠ l' in 𝓝 l, (rmD η (Pr i)).sym l' = 0) → ∀ c : V,
          ‖σ.op Γ (Γ.G c (η.op Γ (Γ.avg υ s v))) - Γ.G c (σ.op Γ (η.op Γ (Γ.avg υ s v)))‖ ≤
            C * θ ^ (n + 1) * (σ.momN (n + 1) * (1 + ‖c‖) ^ (n + 1) * η.momN (n + 1)) * ‖v‖ := by
  have hprop : ProperSpace V := FiniteDimensional.proper ℝ V
  let πs : (Fin 3 → V) →L[ℝ] (Fin 3 → V) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Equiv.swap (0 : Fin 3) 1 i)
  have hπs : ∀ x, πs x = ![x 1, x 0, x 2] := fun x => by funext i; fin_cases i <;> rfl
  have hπn : ∀ x, ‖πs x‖ ≤ ‖x‖ := fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm x _
  obtain ⟨r, hr, hG⟩ := 𝔾.Gpr_eq_dev 3
  have hg2 : Germ (𝔾.dev ∘ fun x => πs x) 0 := by simpa using (𝔾.germ_dev 3).comp (Germ.linear πs)
  obtain ⟨C₁, hC₁, c₁, hc₁, k1⟩ := 𝔾.expand_global (𝔾.germ_dev 3) hr hυ.smooth hυ.supp n
  obtain ⟨C₂, hC₂, c₂, hc₂, k2⟩ := 𝔾.expand_global hg2 hr hυ.smooth hυ.supp n
  refine ⟨2 * (C₁ + C₂), by positivity, min c₁ c₂, lt_min hc₁ hc₂, fun s h θ hs hh hθ hs4 h1 h2 X _ _ _ Γ v σ η hσ hη J _ Pr hP1 hP2 hPη hdis c => ?_⟩
  obtain ⟨u₁, -, x1⟩ := k1 s h θ hs hh hθ hs4 (h1.trans (min_le_left _ _)) (h2.trans (by gcongr; exact min_le_left _ _)) h X Γ v
  obtain ⟨u₂, -, x2⟩ := k2 s h θ hs hh hθ hs4 (h1.trans (min_le_right _ _)) (h2.trans (by gcongr; exact min_le_right _ _)) h X Γ v
  set y := Γ.avg υ s v with hy
  let S := LocGroup.sumL V 3
  have hS : ∀ x, S x = x 0 + x 1 + x 2 := fun x => by simp [S, LocGroup.sumL_apply, Fin.sum_univ_three]
  have hSπ : ∀ x, S (πs x) = S x := fun x => by rw [hS, hS, hπs]; simp; abel
  let W₁ : (Fin 3 → V) → X := fun x => Γ.Gpr x y
  let W₂ : (Fin 3 → V) → X := fun x => Γ.Gpr (πs x) y
  have hW₁ : Continuous W₁ := Γ.cont_Gpr y
  have hW₂ : Continuous W₂ := (Γ.cont_Gpr y).comp πs.continuous
  have hn1 : ∀ x, ‖W₁ x‖ ≤ ‖y‖ := fun x => (Γ.norm_Gpr x y).le
  have hn2 : ∀ x, ‖W₂ x‖ ≤ ‖y‖ := fun x => (Γ.norm_Gpr _ y).le
  have hback : ∀ (a : V) (z : X), Γ.G a (Γ.G (-a) z) = z := fun a z => by
    have := Γ.G_neg (-a)
    rw [neg_neg] at this
    exact DFunLike.congr_fun this z
  -- the two polynomials
  let p : (Fin 3 → V) → X := fun x => ∑ k, (mon k (θ • x) : ℝ) • (u₁ k - u₂ k)
  let e : (Fin 3 → V) → ℝ := fun x => (C₁ + C₂) * θ ^ (n + 1) * (1 + ‖x‖) ^ (n + 1) * ‖v‖
  have hpt : ∀ x, ‖(Γ.G (-(S x)) (W₁ x) - Γ.G (-(S x)) (W₂ x)) - p x‖ ≤ e x := fun x => by
    have a1 := x1 x (Γ.G (-(S x)) (W₁ x)) (by rw [Γ.norm_G]; exact hn1 x) fun hx => by
      change Γ.G (-(S x)) (Γ.Gpr x y) = _
      rw [hG h X Γ x hx]
      exact DFunLike.congr_fun (Γ.G_neg (S x)) _
    have a2 := x2 x (Γ.G (-(S x)) (W₂ x)) (by rw [Γ.norm_G]; exact hn2 x) fun hx => by
      have hx' : h • πs x ∈ ball (0 : Fin 3 → V) r := by
        rw [mem_ball_zero_iff] at hx ⊢
        rw [← map_smul]; exact (hπn _).trans_lt hx
      change Γ.G (-(S x)) (Γ.Gpr (πs x) y) = Γ.R (𝔾.dev (πs (h • x))) y
      rw [hG h X Γ _ hx', map_smul]
      have : LocGroup.sumL V 3 (πs x) = S x := hSπ x
      rw [this]
      exact DFunLike.congr_fun (Γ.G_neg (S x)) _
    have a3 : (Γ.G (-(S x)) (W₁ x) - Γ.G (-(S x)) (W₂ x)) - p x =
        (Γ.G (-(S x)) (W₁ x) - ∑ k, (mon k (θ • x) : ℝ) • u₁ k) - (Γ.G (-(S x)) (W₂ x) - ∑ k, (mon k (θ • x) : ℝ) • u₂ k) := by
      simp only [p, smul_sub, Finset.sum_sub_distrib]; abel
    rw [a3]
    refine (norm_sub_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_))
    simp only [e]; ring
  let Z := Dat.zer V 2
  have hZn : ∀ x, ‖Z x‖ ≤ ‖x‖ := fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · change ‖(0 : V)‖ ≤ _; simp
    · exact norm_le_pi_norm x i.succ
  have hWZ : ∀ x, W₁ (Z x) = W₂ (Z x) := fun x => by
    have b1 : W₁ (Z x) = Γ.G 0 (Γ.G (x 1) (Γ.G (x 2) y)) := rfl
    have b2 : W₂ (Z x) = Γ.G (x 1) (Γ.G 0 (Γ.G (x 2) y)) := by
      change Γ.Gpr (πs (Z x)) y = _
      rw [hπs]; rfl
    rw [b1, b2, Γ.G_zero]; rfl
  have hpZ : ∀ x, ‖p (Z x)‖ ≤ e x := fun x => by
    have := hpt (Z x)
    rw [hWZ, sub_self, zero_sub, norm_neg] at this
    refine this.trans ?_
    simp only [e]
    gcongr
    exact hZn x
  let Q : Mon (Fin 3 → V) (n + 1) → (Fin 3 → V) → X := fun k x => (mon k (θ • x) - mon k (θ • Z x) : ℝ) • Γ.G (S x) (u₁ k - u₂ k)
  have hQsum : ∀ x, ∑ k, Q k x = Γ.G (S x) (p x - p (Z x)) := fun x => by
    simp only [Q, p, map_sub, map_sum, sub_smul, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [← map_sub, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  have hdiff : ∀ x, ‖(W₁ x - W₂ x) - ∑ k, Q k x‖ ≤ (2 * (C₁ + C₂) * θ ^ (n + 1) * ‖v‖) * (1 + ‖x‖) ^ (n + 1) := fun x => by
    have b1 : (W₁ x - W₂ x) - ∑ k, Q k x = Γ.G (S x) (((Γ.G (-(S x)) (W₁ x) - Γ.G (-(S x)) (W₂ x)) - p x) + p (Z x)) := by
      rw [hQsum]
      simp only [map_sub, map_add, hback]; abel
    rw [b1, Γ.norm_G]
    refine (norm_add_le _ _).trans ((add_le_add (hpt x) (hpZ x)).trans (le_of_eq ?_))
    simp only [e]; ring
  -- the data
  let τ := Dat.tup ![σ, Dat.pt c 1, η]
  let l₁ : ∀ k : Mon (Fin 3 → V) (n + 1), Fin k.1 → (Fin 3 → V) →L[ℝ] ℝ := fun k i => θ • (crd (k.2 i) : (Fin 3 → V) →L[ℝ] ℝ)
  have hg : ∀ k, Dat.Poly fun x => (∏ i, l₁ k i x) - ∏ i, l₁ k i (Z x) := fun k => (Dat.Poly.prod (l₁ k)).sub (Dat.Poly.prod fun i => (l₁ k i).comp Z)
  have hge : ∀ k x, (∏ i, l₁ k i x) - ∏ i, l₁ k i (Z x) = mon k (θ • x) - mon k (θ • Z x) := fun k x => by simp [l₁, mon]
  have hrow : ∀ (i : J) (k : Mon (Fin 3 → V) (n + 1)) (l : V), ((Dat.tup ![rmD σ (Pr i), Dat.pt c 1, rmD η (Pr i)]).mulFn (fun x => (∏ i, l₁ k i x) - ∏ i, l₁ k i (Z x)) (hg k)).symL ((innerSL ℝ l : V →L[ℝ] ℝ).comp S) = 0 := fun i k l => by
    have hcomp : ∀ i : Fin 3, ((innerSL ℝ l : V →L[ℝ] ℝ).comp S).comp (ContinuousLinearMap.single ℝ (fun _ => V) i) = innerSL ℝ l := fun i => by
      ext x
      simp [S, LocGroup.sumL_apply]
    have hdual : ∀ {P : Bd X → Prop} {ρ' : Dat V (Bd X)}, (∀ᶠ l' in 𝓝 l, P (ρ'.sym l')) → ∀ᶠ l' in 𝓝 (innerSL ℝ l : V →L[ℝ] ℝ), P (ρ'.symL l') := fun {P ρ'} hP => by
      have : CompleteSpace V := FiniteDimensional.complete ℝ V
      let d := InnerProductSpace.toDual ℝ V
      have h1 : Tendsto d.symm (𝓝 (innerSL ℝ l : V →L[ℝ] ℝ)) (𝓝 l) := by
        have := d.symm.continuous.tendsto (d l)
        rwa [d.symm_apply_apply] at this
      filter_upwards [h1.eventually hP] with l' hl'
      have h2 : (innerSL ℝ (d.symm l') : V →L[ℝ] ℝ) = l' := d.apply_symm_apply l'
      rw [Dat.sym, h2] at hl'
      exact hl'
    refine (Dat.symL_first ![rmD σ (Pr i), Dat.pt c 1, rmD η (Pr i)] ((innerSL ℝ l : V →L[ℝ] ℝ).comp S) ?_ (l₁ k)).self_of_nhds
    rcases hdis i l with ⟨m, hm⟩ | hv
    · refine Or.inl ⟨m, ?_⟩
      rw [hcomp]
      exact hdual (P := fun z => z = m) hm
    · refine Or.inr ⟨1, ?_⟩
      rw [hcomp]
      exact hdual (P := fun z => z = 0) hv
  have hQ0 : ∀ k, τ.app (Q k) = 0 := fun k => by
    have b1 := Dat.app_mon_eq_zero τ S (hg k) (fun l => ?_) (Γ.cont_G (u₁ k - u₂ k)) fun a => (Γ.norm_G a _).le
    · simp only [hge] at b1; exact b1
    · set M := (τ.mulFn (fun x => (∏ i, l₁ k i x) - ∏ i, l₁ k i (Z x)) (hg k)).symL ((innerSL ℝ l : V →L[ℝ] ℝ).comp S) with hM
      have h1 : ∀ i, M * Pr i = 0 := fun i => by
        rw [← hrow i k l, hM]
        exact mulFn_tup_row σ c η (Pr i) (hP2 i) (hPη i) _ (hg k) _
      calc M = M * ∑ i, Pr i := by rw [hP1, mul_one]
        _ = 0 := by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => h1 i
  have hQi : ∀ k, Integrable (fun q => τ.f q (Q k (τ.j q))) τ.μ := fun k => by
    obtain ⟨hgc, C', m', hC', hgb⟩ := hg k
    have hQc : Continuous (Q k) := by
      have : Continuous fun x => (mon k (θ • x) - mon k (θ • Z x) : ℝ) := by simpa only [hge] using hgc
      exact this.smul ((Γ.cont_G _).comp S.continuous)
    refine τ.int_app hQc (C := C' * ‖u₁ k - u₂ k‖) (n := m') fun x => ?_
    change ‖(mon k (θ • x) - mon k (θ • Z x) : ℝ) • Γ.G (S x) (u₁ k - u₂ k)‖ ≤ _
    rw [norm_smul, Γ.norm_G, Real.norm_eq_abs, ← hge]
    calc |(∏ i, l₁ k i x) - ∏ i, l₁ k i (Z x)| * ‖u₁ k - u₂ k‖ ≤ (C' * (1 + ‖x‖) ^ m') * ‖u₁ k - u₂ k‖ := by gcongr; exact hgb x
      _ = _ := by ring
  have hW12 : Integrable (fun q => τ.f q (W₁ (τ.j q) - W₂ (τ.j q))) τ.μ := τ.int_app (ψ := fun x => W₁ x - W₂ x) (hW₁.sub hW₂) (C := 2 * ‖y‖) (n := 0) fun x => by
    rw [pow_zero, mul_one]; exact (norm_sub_le _ _).trans (by linarith [hn1 x, hn2 x])
  have hzero : (τ.app fun x => W₁ x - W₂ x) = τ.app fun x => (W₁ x - W₂ x) - ∑ k, Q k x := by
    have b1 : (τ.app fun x => (W₁ x - W₂ x) - ∑ k, Q k x) = (τ.app fun x => W₁ x - W₂ x) - ∑ k, τ.app (Q k) := by
      simp only [Dat.app]
      rw [← integral_finsetSum _ fun k _ => hQi k, ← integral_sub hW12 (integrable_finsetSum _ fun k _ => hQi k)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [map_sub, map_sum]
    rw [b1, Finset.sum_eq_zero fun k _ => hQ0 k, sub_zero]
  -- the operators as integrals
  have hby : ∀ (x : X) a, ‖Γ.G a x‖ ≤ ‖x‖ := fun x a => (Γ.norm_G a x).le
  set z := η.op Γ y with hz
  have hin : ∀ A : Bd X, (∀ p x, η.f p (A x) = A (η.f p x)) → (η.app fun d => A (Γ.G d y)) = A z := fun A hA => η.app_clm A hA (Γ.cont_G y) (hby y)
  have hone : ∀ φ : V → X, (Dat.pt c (1 : Bd X)).app φ = φ c := fun φ => by
    change ∫ _p : Unit, (1 : Bd X) (φ c) ∂(Measure.dirac ()) = _
    simp
  have o1 : σ.op Γ (Γ.G c z) = τ.app W₁ := by
    have b1 := Dat.app_tup3 σ (Dat.pt c 1) η hW₁ hn1
    rw [show τ.app W₁ = _ from b1, Dat.op_apply]
    congr 1
    funext a
    rw [hone]
    exact (hin (Γ.G a * Γ.G c) fun p x => by
      change η.f p (Γ.G a (Γ.G c x)) = Γ.G a (Γ.G c (η.f p x))
      rw [hη, hη]).symm
  have o2 : Γ.G c (σ.op Γ z) = τ.app W₂ := by
    have b1 := Dat.app_tup3 σ (Dat.pt c 1) η hW₂ hn2
    rw [show τ.app W₂ = _ from b1, Dat.op_apply, ← σ.app_clm (Γ.G c) (fun p x => hσ p c x) (Γ.cont_G z) (hby z)]
    congr 1
    funext a
    rw [hone]
    refine (hin (Γ.G c * Γ.G a) fun p x => ?_).symm.trans ?_
    · change η.f p (Γ.G c (Γ.G a x)) = Γ.G c (Γ.G a (η.f p x))
      rw [hη, hη]
    · congr 1
  have o3 : σ.op Γ (Γ.G c z) - Γ.G c (σ.op Γ z) = τ.app fun x => W₁ x - W₂ x := by
    rw [o1, o2]
    exact (τ.app_sub hW₁ hW₂ (C := ‖y‖) (D := ‖y‖) (n := 0) (m := 0) (fun a => by simpa using hn1 a) fun a => by simpa using hn2 a).symm
  rw [o3, hzero]
  refine (τ.norm_app_le hdiff).trans ?_
  have hX : max 1 ‖(1 : Bd X)‖ ≤ 1 := max_le le_rfl ContinuousLinearMap.norm_id_le
  have hm : τ.momN (n + 1) ≤ σ.momN (n + 1) * (1 + ‖c‖) ^ (n + 1) * η.momN (n + 1) := by
    have b1 := Dat.momN_tup_le ![σ, Dat.pt c 1, η] (n + 1)
    have hσ0 := σ.momN_nonneg (n + 1)
    have hη0 := η.momN_nonneg (n + 1)
    have hpt0 : (Dat.pt c (1 : Bd X)).momN (n + 1) ≤ (1 + ‖c‖) ^ (n + 1) := by
      rw [Dat.momN_pt]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    have hpt1 := (Dat.pt c (1 : Bd X)).momN_nonneg (n + 1)
    refine b1.trans ?_
    rw [Fin.prod_univ_three]
    change _ * (σ.momN (n + 1) * (Dat.pt c (1 : Bd X)).momN (n + 1) * η.momN (n + 1)) ≤ _
    calc _ ≤ 1 * (σ.momN (n + 1) * (Dat.pt c (1 : Bd X)).momN (n + 1) * η.momN (n + 1)) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr
  calc 2 * (C₁ + C₂) * θ ^ (n + 1) * ‖v‖ * τ.momN (n + 1) ≤ 2 * (C₁ + C₂) * θ ^ (n + 1) * ‖v‖ * (σ.momN (n + 1) * (1 + ‖c‖) ^ (n + 1) * η.momN (n + 1)) := by gcongr
    _ = _ := by ring

/-- **The commutator with a motion of bounded parameter is negligible** after an operator `η` whose support does not meet the support of the gradient of `σ`, row by row. -/
theorem comm_row (𝔾 : LocGroup E V) (K : ℕ → ℝ) (hK : ∀ j, 1 ≤ K j) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) (κ : ℝ) (hκ : 0 ≤ κ) (H : ℕ → ℝ) (hH : ∀ n, 1 ≤ H n) (N j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (L δ' : ℝ), L₀ ≤ L → δ' ≤ δ → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (Γ : LocRep 𝔾 L⁻¹ X) (W : ℕ → ℝ → Set X),
      Chain L δ δ' Γ K W → ∀ (q : ℝ) (v : X), v ∈ W j q → ∀ σ η : Dat V (Bd X), σ.Comm Γ → η.Comm Γ → (∀ n, σ.momN n ≤ H n) → (∀ n, η.momN n ≤ H n) →
        ∀ (J : Type) [Fintype J] (Pr : J → Bd X), ∑ i, Pr i = 1 → (∀ i, Pr i * Pr i = Pr i) → (∀ i p, Pr i * η.f p = η.f p * Pr i) →
        (∀ i l, (∃ m, ∀ᶠ l' in 𝓝 l, (rmD σ (Pr i)).sym l' = m) ∨ ∀ᶠ l' in 𝓝 l, (rmD η (Pr i)).sym l' = 0) → ∀ c : V, ‖c‖ ≤ κ →
          ‖σ.op Γ (Γ.G c (η.op Γ v)) - Γ.G c (σ.op Γ (η.op Γ v))‖ ≤ C * L ^ (-(N : ℝ)) * q := by
  obtain ⟨υ, hυ⟩ := exists_bump E
  set n : ℕ := 4 * N with hn
  obtain ⟨C₁, hC₁, h1⟩ := Chain.exists_avg 𝔾 K hK hδ hδ1 hυ N j
  obtain ⟨C₂, hC₂, c₀, hc₀, h2⟩ := comm_avg_row 𝔾 hυ n
  have hρ := 𝔾.ρ_spec.1
  have hHn := hH (n + 1)
  have hH0 := hH 0
  refine ⟨C₂ * (H (n + 1) * (1 + κ) ^ (n + 1) * H (n + 1)) * C₁ + 2 * H 0 * H 0 * C₁, by positivity, max 1 (max (4 / 𝔾.ρ) (c₀⁻¹ ^ 4)), le_max_left _ _,
    fun L δ' hL hδ' X _ _ _ Γ W hW q v hv σ η hσ hη hσm hηm J _ Pr hP1 hP2 hPη hdis c hc => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hLρ : 4 / 𝔾.ρ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLc : c₀⁻¹ ^ 4 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hq : 0 ≤ q := (norm_nonneg v).trans (hW.norm_le j q v hv)
  obtain ⟨v', hv'1, hv'2, -⟩ := h1 L δ' hL1 hδ' X Γ W hW q v hv
  set s : ℝ := L⁻¹ * L ^ (-(6 * δ)) with hs
  set θ : ℝ := L ^ (-(1 / 4) : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hL0 _
  have hs0 : 0 < s := by positivity
  have hsL : L⁻¹ / θ = L ^ (-(3 / 4) : ℝ) := by
    rw [hθ, ← Real.rpow_neg_one, ← Real.rpow_sub hL0]; norm_num
  have hquart : L ^ (-(1 / 4) : ℝ) ≤ c₀ := by
    rw [Real.rpow_neg hL0.le]
    refine inv_le_of_inv_le₀ hc₀ ?_
    refine (Real.le_rpow_inv_iff_of_pos (z := 4) (by positivity) hL0.le (by norm_num)).2 ?_ |>.trans (le_of_eq (by norm_num))
    exact_mod_cast hLc
  have cond1 : 4 * s ≤ 𝔾.ρ := by
    rw [div_le_iff₀ hρ] at hLρ
    have : L ^ (-(6 * δ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    calc 4 * s ≤ 4 * (L⁻¹ * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) (by norm_num)
      _ = 4 * L⁻¹ := by ring
      _ ≤ L * 𝔾.ρ * L⁻¹ := by gcongr
      _ = 𝔾.ρ := by field_simp
  have cond2 : L⁻¹ / θ ≤ c₀ := by rw [hsL]; exact (rpow_mono hL1 (by norm_num)).trans hquart
  have cond3 : (L⁻¹ / θ) ^ 2 ≤ c₀ * s := by
    rw [hsL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, hs, ← Real.rpow_neg_one, ← Real.rpow_add hL0]
    calc L ^ (-(3 / 4) * ((2 : ℕ) : ℝ) : ℝ) ≤ L ^ (-(1 / 4) + (-1 + -(6 * δ)) : ℝ) := rpow_mono hL1 (by push_cast; linarith)
      _ = L ^ (-(1 / 4) : ℝ) * L ^ (-1 + -(6 * δ)) := Real.rpow_add hL0 _ _
      _ ≤ _ := by gcongr
  have h3 := h2 s L⁻¹ θ hs0 (by positivity) hθ0 cond1 cond2 cond3 X Γ v' σ η hσ hη J Pr hP1 hP2 hPη hdis c
  set y := Γ.avg υ s v' with hy
  have b1 : ‖σ.op Γ (Γ.G c (η.op Γ y)) - Γ.G c (σ.op Γ (η.op Γ y))‖ ≤ C₂ * (H (n + 1) * (1 + κ) ^ (n + 1) * H (n + 1)) * C₁ * L ^ (-(N : ℝ)) * q := by
    refine h3.trans ?_
    have hσ0 := σ.momN_nonneg (n + 1)
    have hη0 := η.momN_nonneg (n + 1)
    calc C₂ * θ ^ (n + 1) * (σ.momN (n + 1) * (1 + ‖c‖) ^ (n + 1) * η.momN (n + 1)) * ‖v'‖
        ≤ C₂ * θ ^ (n + 1) * (H (n + 1) * (1 + κ) ^ (n + 1) * H (n + 1)) * (C₁ * q) := by
          gcongr
          · exact hσm _
          · exact hηm _
      _ = C₂ * (H (n + 1) * (1 + κ) ^ (n + 1) * H (n + 1)) * C₁ * θ ^ (n + 1) * q := by ring
      _ ≤ _ := by
        gcongr
        rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        refine rpow_mono hL1 ?_
        rw [hn]
        push_cast
        linarith
  have c1 : ∀ x, ‖σ.op Γ x‖ ≤ H 0 * ‖x‖ := fun x => ((σ.op Γ).le_opNorm x).trans (by gcongr; exact (σ.norm_op_le Γ).trans (hσm 0))
  have c2 : ‖η.op Γ (v - y)‖ ≤ H 0 * (C₁ * L ^ (-(N : ℝ)) * q) := ((η.op Γ).le_opNorm _).trans (mul_le_mul ((η.norm_op_le Γ).trans (hηm 0)) hv'2 (norm_nonneg _) (by linarith))
  have b2 : ‖σ.op Γ (Γ.G c (η.op Γ (v - y))) - Γ.G c (σ.op Γ (η.op Γ (v - y)))‖ ≤ 2 * H 0 * H 0 * C₁ * L ^ (-(N : ℝ)) * q := by
    refine (norm_sub_le _ _).trans ?_
    have c4 := c1 (Γ.G c (η.op Γ (v - y)))
    have c5 := c1 (η.op Γ (v - y))
    rw [Γ.norm_G] at c4
    rw [Γ.norm_G]
    have c6 : H 0 * ‖η.op Γ (v - y)‖ ≤ H 0 * (H 0 * (C₁ * L ^ (-(N : ℝ)) * q)) := mul_le_mul_of_nonneg_left c2 (by linarith)
    calc _ ≤ H 0 * ‖η.op Γ (v - y)‖ + H 0 * ‖η.op Γ (v - y)‖ := add_le_add c4 c5
      _ ≤ H 0 * (H 0 * (C₁ * L ^ (-(N : ℝ)) * q)) + H 0 * (H 0 * (C₁ * L ^ (-(N : ℝ)) * q)) := add_le_add c6 c6
      _ = _ := by ring
  have e3 : σ.op Γ (Γ.G c (η.op Γ v)) - Γ.G c (σ.op Γ (η.op Γ v)) = (σ.op Γ (Γ.G c (η.op Γ y)) - Γ.G c (σ.op Γ (η.op Γ y))) + (σ.op Γ (Γ.G c (η.op Γ (v - y))) - Γ.G c (σ.op Γ (η.op Γ (v - y)))) := by
    simp only [map_sub]; abel
  rw [e3]
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq (by ring)))

end

end IsingCompleteness.Bst
