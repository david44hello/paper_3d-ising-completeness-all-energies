-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import IsingCompleteness.Proofs.LocaltraceSymm
public import IsingCompleteness.Proofs.PinsCylinder
public import IsingCompleteness.Proofs.PerronExists
public import IsingCompleteness.Defs.Challenge

/-!
# Reflection positivity of the bulk law, for polynomials of the transfer operator

For a function `F` of finitely many spins at times `≥ 0` the numbers `c_t = E[conj F(θσ) F(σ shifted by t)]` are the moments of a positive
measure on `[0, 1]`: this holds on the cylinder over the periodic row, and the comparison of the cylinder with the bulk gives it for the bulk.
-/

@[expose] public section

namespace IsingCompleteness.Localtrace
open scoped BigOperators
open MeasureTheory Filter PinsAux

/-! ### Chains with one factor for each state -/

section chain
variable {X : Type*} [Fintype X] (K : X → X → ℂ) (v : X → ℂ)

/-- The operator with the kernel `K`. -/
noncomputable def app (w : X → ℂ) : X → ℂ := fun x => ∑ y, K x y * w y

/-- `h₀ K h₁ K ⋯ h_J v`. -/
noncomputable def zz : ℕ → (ℕ → X → ℂ) → X → ℂ
  | 0, h => fun x => h 0 x * v x
  | J + 1, h => fun x => h 0 x * app K (zz J fun i => h (i + 1)) x

lemma chain_prod (J : ℕ) : ∀ (a : X → ℂ) (h : ℕ → X → ℂ),
    ∑ s : Fin (J + 1) → X, a (s 0) * ((∏ i : Fin (J + 1), h i (s i)) *
      ((∏ i : Fin J, K (s i.castSucc) (s i.succ)) * v (s (Fin.last J)))) = ∑ x, a x * zz K v J h x := by
  induction J with
  | zero =>
    intro a h
    rw [← (Equiv.funUnique (Fin 1) X).symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [zz]
  | succ J ih =>
    intro a h
    rw [← (Fin.consEquiv (fun _ : Fin (J + 2) => X)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := ih (fun y => K x y) fun i => h (i + 1)
    change _ = a x * (h 0 x * ∑ y, K x y * zz K v J (fun i => h (i + 1)) y)
    rw [← h1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : ∀ i : Fin (J + 1), (Fin.consEquiv (fun _ : Fin (J + 2) => X)) (x, s) i.succ = s i :=
      fun i => Fin.cons_succ (α := fun _ => X) x s i
    have h3 : (Fin.consEquiv (fun _ : Fin (J + 2) => X)) (x, s) 0 = x := Fin.cons_zero (α := fun _ => X) x s
    generalize (Fin.consEquiv (fun _ : Fin (J + 2) => X)) (x, s) = g at h2 h3
    rw [Fin.prod_univ_succ (f := fun i : Fin (J + 1) => K (g i.castSucc) (g i.succ)),
      Fin.prod_univ_succ (f := fun i : Fin (J + 1 + 1) => h i (g i)), h3, Fin.castSucc_zero, h3, ← Fin.succ_last]
    simp only [← Fin.succ_castSucc, h2, Fin.val_zero, Fin.val_succ]
    ring

/-- The vector `a`, moved through the first `j` factors. -/
noncomputable def push : ℕ → (ℕ → X → ℂ) → (X → ℂ) → X → ℂ
  | 0, _, a => a
  | j + 1, h, a => push j (fun i => h (i + 1)) (app K fun x => a x * h 0 x)

variable {K} (hK : ∀ x y, K x y = K y x)

include hK in
lemma app_symm (a b : X → ℂ) : ∑ x, a x * app K b x = ∑ x, app K a x * b x := by
  unfold app
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hK x y]; ring

include hK in
lemma zz_split (j : ℕ) : ∀ (J : ℕ) (a : X → ℂ) (h : ℕ → X → ℂ),
    ∑ x, a x * zz K v (j + J) h x = ∑ x, push K j h a x * zz K v J (fun i => h (i + j)) x := by
  induction j with
  | zero => intro J a h; simp [push]
  | succ j ih =>
    intro J a h
    have h1 : j + 1 + J = (j + J) + 1 := by omega
    rw [h1]
    change ∑ x, a x * (h 0 x * app K (zz K v (j + J) fun i => h (i + 1)) x) = _
    simp_rw [← mul_assoc]
    rw [app_symm hK (fun x => a x * h 0 x), ih]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : (fun i => h (i + j + 1)) = fun i => h (i + (j + 1)) := by funext i; rw [add_assoc]
    rw [h2]
    rfl

lemma push_congr (j : ℕ) : ∀ (h h' : ℕ → X → ℂ) (a : X → ℂ), (∀ i < j, h i = h' i) → push K j h a = push K j h' a := by
  induction j with
  | zero => intro h h' a _; rfl
  | succ j ih =>
    intro h h' a hh
    unfold push
    rw [hh 0 (by omega)]
    exact ih _ _ _ fun i hi => hh (i + 1) (by omega)

lemma push_last (j : ℕ) : ∀ (h : ℕ → X → ℂ) (a : X → ℂ), push K (j + 1) h a = app K fun x => push K j h a x * h j x := by
  induction j with
  | zero => intro h a; rfl
  | succ j ih =>
    intro h a
    rw [push, ih]
    rfl

lemma push_one (j : ℕ) : ∀ (h : ℕ → X → ℂ) (a : X → ℂ), (∀ i < j, h i = fun _ => 1) → push K j h a = (app K)^[j] a := by
  induction j with
  | zero => intro h a _; rfl
  | succ j ih =>
    intro h a hh
    rw [push_last, ih h a fun i hi => hh i (by omega), hh j (by omega), Function.iterate_succ_apply']
    simp

/-- The factors in the reversed order. -/
lemma push_rev (M : ℕ) : ∀ g : ℕ → X → ℂ, (fun x => push K M (fun i => g (M - i)) v x * g 0 x) = zz K v M g := by
  induction M with
  | zero => intro g; funext x; simp [push, zz, mul_comm]
  | succ M ih =>
    intro g
    funext x
    have h1 : push K M (fun i => g (M + 1 - i)) v = push K M (fun i => g (M - i + 1)) v :=
      push_congr M _ _ _ fun i hi => by
        have : M + 1 - i = M - i + 1 := by omega
        simp only [this]
    have h2 := ih fun i => g (i + 1)
    have h3 : M + 1 - M = 0 + 1 := by omega
    rw [push_last, h1, h3, h2, mul_comm]
    rfl

lemma zz_first (J : ℕ) (h h' : ℕ → X → ℂ) (c : X → ℂ) (h0 : ∀ x, h 0 x = c x * h' 0 x) (h1 : ∀ i, h (i + 1) = h' (i + 1)) (x : X) :
    zz K v J h x = c x * zz K v J h' x := by
  cases J with
  | zero => simp only [zz, h0]; ring
  | succ J => simp only [zz, h0, h1]; ring

include hK in
/-- Two groups of factors, the first one in the reversed order, with `t` steps between them. -/
lemma chain_two (M t : ℕ) (g g' h : ℕ → X → ℂ)
    (hh : ∀ i x, h i x = (if i ≤ M then g (M - i) x else 1) * (if M + t ≤ i then g' (i - M - t) x else 1)) :
    ∑ x, v x * zz K v (M + (t + M)) h x = ∑ x, (app K)^[t] (zz K v M g) x * zz K v M g' x := by
  by_cases ht : t = 0
  · subst ht
    rw [zz_split v hK M]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : push K M h v = push K M (fun i => g (M - i)) v := by
      refine push_congr M _ _ _ fun i hi => ?_
      funext y
      rw [hh, if_pos hi.le, if_neg (by omega), mul_one]
    have h2 : zz K v (0 + M) (fun i => h (i + M)) x = g 0 x * zz K v M g' x := by
      rw [zero_add]
      refine zz_first v M _ _ _ (fun y => ?_) (fun i => ?_) x
      · rw [hh, if_pos (by omega), if_pos (by omega)]
        simp
      · funext y
        rw [hh, if_neg (by omega), if_pos (by omega), one_mul]
        congr 1
        omega
    rw [h1, h2, ← mul_assoc]
    congr 1
    exact congrFun (push_rev v M g) x
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [zz_split v hK M, zz_split v hK (t + 1)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : push K M h v = push K M (fun i => g (M - i)) v := by
      refine push_congr M _ _ _ fun i hi => ?_
      funext y
      rw [hh, if_pos hi.le, if_neg (by omega), mul_one]
    have h2 : (fun i => h (i + (t + 1) + M)) = g' := by
      funext i y
      rw [hh, if_neg (by omega), if_pos (by omega), one_mul]
      congr 1
      omega
    have h3 : push K (t + 1) (fun i => h (i + M)) (push K M h v) = (app K)^[t + 1] (zz K v M g) := by
      rw [push, push_one t, Function.iterate_succ_apply, h1]
      · congr 1
        rw [← push_rev v M g]
        congr 1
        funext y
        rw [hh, if_pos (by omega), if_neg (by omega), mul_one]
        simp
      · intro i hi
        funext y
        rw [hh, if_neg (by omega), if_neg (by omega), one_mul]
    rw [h3, h2]

end chain

/-! ### Positivity for a kernel with a basis of eigenvectors -/

section spectral
variable {X : Type*} [Fintype X] [DecidableEq X]

lemma basis_complete (φ : X → X → ℝ) (horth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0) (σ τ : X) :
    ∑ i, φ i σ * φ i τ = if σ = τ then 1 else 0 := by
  let A : Matrix X X ℝ := Matrix.of φ
  have h1 : A * A.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact horth i j
  have h2 : A.transpose * A = 1 := mul_eq_one_comm.1 h1
  have h3 := congrFun (congrFun h2 σ) τ
  rw [Matrix.mul_apply, Matrix.one_apply] at h3
  exact h3

lemma parseval_basis (φ : X → X → ℝ) (horth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0) (a b : X → ℂ) :
    ∑ σ, a σ * b σ = ∑ i, (∑ σ, (φ i σ : ℂ) * a σ) * ∑ σ, (φ i σ : ℂ) * b σ := by
  have h : ∀ i, (∑ σ, (φ i σ : ℂ) * a σ) * (∑ σ, (φ i σ : ℂ) * b σ) = ∑ σ, ∑ τ, ((φ i σ * φ i τ : ℝ) : ℂ) * (a σ * b τ) := fun i => by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    push_cast
    ring
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  have h' : ∀ τ, ∑ i, ((φ i σ * φ i τ : ℝ) : ℂ) * (a σ * b τ) = if σ = τ then a σ * b τ else 0 := fun τ => by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, basis_complete φ horth]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun τ _ => h' τ]
  simp

lemma coeff_iterate (K : X → X → ℂ) (hK : ∀ x y, K x y = K y x) (φ : X → ℝ) (e : ℝ)
    (heig : app K (fun x => (φ x : ℂ)) = fun x => (e : ℂ) * φ x) (w : X → ℂ) (t : ℕ) :
    ∑ σ, (φ σ : ℂ) * (app K)^[t] w σ = (e : ℂ) ^ t * ∑ σ, (φ σ : ℂ) * w σ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', app_symm hK, heig, pow_succ', mul_assoc, ← ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring

/-- The polynomial `q` of the operator is positive if `q ≥ 0` on the eigenvalues. -/
lemma poly_nonneg (K : X → X → ℂ) (hK : ∀ x y, K x y = K y x) (φ : X → X → ℝ) (e : X → ℝ)
    (horth : ∀ i j, ∑ σ, φ i σ * φ j σ = if i = j then 1 else 0) (heig : ∀ i, app K (fun x => (φ i x : ℂ)) = fun x => (e i : ℂ) * φ i x)
    (q : Polynomial ℝ) (hq : ∀ i, 0 ≤ q.eval (e i)) (Ψ : X → ℂ) :
    0 ≤ ∑ t ∈ q.support, q.coeff t * (∑ σ, (app K)^[t] (fun x => star (Ψ x)) σ * Ψ σ).re := by
  have h1 : ∀ t : ℕ, (∑ σ, (app K)^[t] (fun x => star (Ψ x)) σ * Ψ σ).re = ∑ i, e i ^ t * Complex.normSq (∑ σ, (φ i σ : ℂ) * Ψ σ) := by
    intro t
    rw [parseval_basis φ horth, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_iterate K hK (φ i) (e i) (heig i)]
    have h2 : ∑ σ, (φ i σ : ℂ) * star (Ψ σ) = star (∑ σ, (φ i σ : ℂ) * Ψ σ) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [star_mul']
      congr 1
      exact (Complex.conj_ofReal _).symm
    rw [h2, mul_assoc, show star (∑ σ, (φ i σ : ℂ) * Ψ σ) * ∑ σ, (φ i σ : ℂ) * Ψ σ =
      ((Complex.normSq (∑ σ, (φ i σ : ℂ) * Ψ σ) : ℝ) : ℂ) from (Complex.normSq_eq_conj_mul_self).symm, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun i _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  refine mul_nonneg ?_ (Complex.normSq_nonneg _)
  have h3 := hq i
  rwa [Polynomial.eval_eq_sum, Polynomial.sum_def] at h3

end spectral

/-! ### The cylinder -/

/-- The point of the periodic square below `x`. -/
def prS {n : ℕ} (hn : 0 < n) (x : Site) : Square n :=
  (⟨(x.1 % n).toNat, by have := Int.emod_lt_of_pos x.1 (by omega : (0 : ℤ) < n); omega⟩,
   ⟨(x.2.1 % n).toNat, by have := Int.emod_lt_of_pos x.2.1 (by omega : (0 : ℤ) < n); omega⟩)

lemma unroll_apply {J n : ℕ} (hn : 0 < n) (σ : Row (Window J n)) (x : Site) (i : Fin (J + 1)) (hi : x.2.2 = (i.1 : ℤ)) :
    unroll σ x = rowAt σ i (prS hn x) := by
  have h : 0 < n ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ J := ⟨hn, by omega, by have := i.2; omega⟩
  unfold unroll
  rw [dif_pos h]
  unfold rowAt prS
  congr 2
  exact Fin.ext (by simp [hi])

section cylinder
variable {n : ℕ} {β : ℝ} (P : Perron n β)

/-- The step of the row chain, as a complex kernel. -/
noncomputable def ker (σ τ : Row (Square n)) : ℂ := (P.power 1 σ τ : ℂ)

lemma ker_symm (σ τ : Row (Square n)) : ker P σ τ = ker P τ σ := by
  unfold ker
  rw [power_one_apply, power_one_apply, PinsAux.transfer_symm]

/-- The mean of a product of functions of the rows. -/
lemma window_prod (J : ℕ) (h : ℕ → Row (Square n) → ℂ) :
    ∑ σ : Row (Window J n), (P.window J σ : ℂ) * ∏ i : Fin (J + 1), h i (rowAt σ i) =
      ∑ x, (P.vec x : ℂ) * zz (ker P) (fun x => (P.vec x : ℂ)) J h x := by
  rw [← chain_prod, ← (Equiv.curry (Fin (J + 1)) (Square n) Bool).symm.sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ∀ i, rowAt ((Equiv.curry (Fin (J + 1)) (Square n) Bool).symm s) i = s i := fun i => rfl
  unfold Perron.window ker
  simp only [h1]
  push_cast
  ring

/-- The indicator that a row has at the time `i` the pattern `u`. -/
noncomputable def pat (hn : 0 < n) (A : Finset Site) (u : A → Bool) (i : ℕ) (ρ : Row (Square n)) : ℂ := by
  classical exact if ∀ x : A, x.1.2.2 = (i : ℤ) → ρ (prS hn x.1) = u x then 1 else 0

lemma star_pat (hn : 0 < n) (A : Finset Site) (u : A → Bool) (i : ℕ) (ρ : Row (Square n)) : star (pat hn A u i ρ) = pat hn A u i ρ := by
  classical
  unfold pat
  split_ifs <;> simp

lemma star_zz (hn : 0 < n) (A : Finset Site) (u : A → Bool) (J : ℕ) : ∀ (j : ℕ) (x : Row (Square n)),
    star (zz (ker P) (fun x => (P.vec x : ℂ)) J (fun i => pat hn A u (i + j)) x) =
      zz (ker P) (fun x => (P.vec x : ℂ)) J (fun i => pat hn A u (i + j)) x := by
  induction J with
  | zero =>
    intro j x
    simp only [zz]
    rw [star_mul', star_pat]
    congr 1
    exact Complex.conj_ofReal _
  | succ J ih =>
    intro j x
    simp only [zz]
    rw [star_mul', star_pat]
    congr 1
    unfold app
    rw [star_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul']
    have h1 : (fun i => pat hn A u (i + 1 + j)) = fun i => pat hn A u (i + (j + 1)) := by
      funext i; congr 1; omega
    rw [h1, ih]
    congr 1
    exact Complex.conj_ofReal _

lemma prod_ind {ι : Type*} [Fintype ι] (p : ι → Prop) [∀ i, Decidable (p i)] (s : Set Spins) (ζ : Spins) (h : (∀ i, p i) ↔ ζ ∈ s) :
    s.indicator (fun _ => (1 : ℂ)) ζ = ∏ i, if p i then (1 : ℂ) else 0 := by
  by_cases hζ : ζ ∈ s
  · rw [Set.indicator_of_mem hζ]
    exact (Finset.prod_eq_one fun i _ => if_pos (h.2 hζ i)).symm
  · rw [Set.indicator_of_notMem hζ]
    have : ∃ i, ¬ p i := by
      by_contra hc
      push Not at hc
      exact hζ (h.1 hc)
    obtain ⟨i, hi⟩ := this
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

/-- The mean on the cylinder of two patterns, the first one reflected, with `t` steps between them. -/
lemma window_pat (hn : 0 < n) (A : Finset Site) (M : ℕ) (hA : ∀ x ∈ A, 0 ≤ x.2.2 ∧ x.2.2 ≤ M) (t : ℕ) (u u' : A → Bool) :
    ∑ σ : Row (Window (M + (t + M)) n), (P.window (M + (t + M)) σ : ℂ) *
      ({ζ : Spins | AgreeOn A (extA A u) ζ}.indicator (fun _ => (1 : ℂ)) (reflS (shiftS (0, 0, (M : ℤ)) (unroll σ))) *
        {ζ : Spins | AgreeOn A (extA A u') ζ}.indicator (fun _ => (1 : ℂ)) (shiftS (0, 0, (t : ℤ)) (shiftS (0, 0, (M : ℤ)) (unroll σ)))) =
      ∑ x, (app (ker P))^[t] (zz (ker P) (fun x => (P.vec x : ℂ)) M (pat hn A u)) x *
        zz (ker P) (fun x => (P.vec x : ℂ)) M (pat hn A u') x := by
  classical
  let h : ℕ → Row (Square n) → ℂ := fun i x => (if i ≤ M then pat hn A u (M - i) x else 1) * (if M + t ≤ i then pat hn A u' (i - M - t) x else 1)
  rw [← chain_two (fun x => (P.vec x : ℂ)) (ker_symm P) M t (pat hn A u) (pat hn A u') h fun _ _ => rfl, ← window_prod]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  simp only [h]
  rw [Finset.prod_mul_distrib]
  congr 1
  · have h1 : ∀ i : Fin (M + (t + M) + 1), (if i.1 ≤ M then pat hn A u (M - i.1) (rowAt σ i) else 1) =
        if (∀ x : A, (M : ℤ) - x.1.2.2 = (i.1 : ℤ) → rowAt σ i (prS hn x.1) = u x) then (1 : ℂ) else 0 := by
      intro i
      by_cases hi : i.1 ≤ M
      · rw [if_pos hi]
        unfold pat
        refine if_congr (forall_congr' fun x => ?_) rfl rfl
        have : x.1.2.2 = ((M - i.1 : ℕ) : ℤ) ↔ (M : ℤ) - x.1.2.2 = (i.1 : ℤ) := by omega
        rw [this]
      · rw [if_neg hi, if_pos]
        intro x hx
        have := (hA x.1 x.2).1
        omega
    rw [Finset.prod_congr rfl fun i _ => h1 i]
    refine prod_ind _ _ _ (Iff.symm ?_)
    rw [Set.mem_setOf_eq, agreeOn_extA]
    constructor
    · intro hs i x hx
      rw [← hs]
      symm
      exact unroll_apply hn σ (x.1.1 + 0, x.1.2.1 + 0, -x.1.2.2 + M) i (by simp only; omega) |>.trans (by simp [prS])
    · intro hs
      funext x
      have hx := hA x.1 x.2
      obtain ⟨i, hi⟩ : ∃ i : Fin (M + (t + M) + 1), (M : ℤ) - x.1.2.2 = (i.1 : ℤ) :=
        ⟨⟨((M : ℤ) - x.1.2.2).toNat, by omega⟩, by simp only; omega⟩
      rw [← hs i x hi]
      exact unroll_apply hn σ (x.1.1 + 0, x.1.2.1 + 0, -x.1.2.2 + M) i (by simp only; omega) |>.trans (by simp [prS])
  · have h1 : ∀ i : Fin (M + (t + M) + 1), (if M + t ≤ i.1 then pat hn A u' (i.1 - M - t) (rowAt σ i) else 1) =
        if (∀ x : A, x.1.2.2 + (t : ℤ) + (M : ℤ) = (i.1 : ℤ) → rowAt σ i (prS hn x.1) = u' x) then (1 : ℂ) else 0 := by
      intro i
      by_cases hi : M + t ≤ i.1
      · rw [if_pos hi]
        unfold pat
        refine if_congr (forall_congr' fun x => ?_) rfl rfl
        have : x.1.2.2 = ((i.1 - M - t : ℕ) : ℤ) ↔ x.1.2.2 + (t : ℤ) + (M : ℤ) = (i.1 : ℤ) := by omega
        rw [this]
      · rw [if_neg hi, if_pos]
        intro x hx
        have := (hA x.1 x.2).1
        omega
    rw [Finset.prod_congr rfl fun i _ => h1 i]
    refine prod_ind _ _ _ (Iff.symm ?_)
    rw [Set.mem_setOf_eq, agreeOn_extA]
    constructor
    · intro hs i x hx
      rw [← hs]
      symm
      exact unroll_apply hn σ (x.1.1 + 0 + 0, x.1.2.1 + 0 + 0, x.1.2.2 + t + M) i (by simp only; omega) |>.trans (by simp [prS])
    · intro hs
      funext x
      have hx := hA x.1 x.2
      obtain ⟨i, hi⟩ : ∃ i : Fin (M + (t + M) + 1), x.1.2.2 + (t : ℤ) + (M : ℤ) = (i.1 : ℤ) :=
        ⟨⟨(x.1.2.2 + (t : ℤ) + (M : ℤ)).toNat, by omega⟩, by simp only; omega⟩
      rw [← hs i x hi]
      exact unroll_apply hn σ (x.1.1 + 0 + 0, x.1.2.1 + 0 + 0, x.1.2.2 + t + M) i (by simp only; omega) |>.trans (by simp [prS])

/-- Positivity on the cylinder. -/
lemma window_poly_nonneg (hβ : 0 < β) (hn : 0 < n) (A : Finset Site) (M : ℕ) (hA : ∀ x ∈ A, 0 ≤ x.2.2 ∧ x.2.2 ≤ M) (F : Spins → ℂ)
    (hF : ∀ σ τ, AgreeOn A σ τ → F σ = F τ) (q : Polynomial ℝ) (hq : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) :
    0 ≤ ∑ t ∈ q.support, q.coeff t * (∑ σ : Row (Window (M + (t + M)) n), (P.window (M + (t + M)) σ : ℂ) *
      (star (F (reflS (shiftS (0, 0, (M : ℤ)) (unroll σ)))) * F (shiftS (0, 0, (t : ℤ)) (shiftS (0, 0, (M : ℤ)) (unroll σ))))).re := by
  classical
  obtain ⟨E, odd, φ, o, horth, heig, -, -, -, hEo, hE, -⟩ := torus_eigenbasis 1 n β one_pos hβ P
  have hE0 : ∀ i, 0 ≤ E i := fun i => by
    by_cases hi : i = o
    · rw [hi, hEo]
    · exact (hE i hi).le
  let Z : (A → Bool) → Row (Square n) → ℂ := fun u => zz (ker P) (fun x => (P.vec x : ℂ)) M (pat hn A u)
  have hZ : ∀ u x, star (Z u x) = Z u x := fun u x => star_zz P hn A u M 0 x
  let Ψ : Row (Square n) → ℂ := fun x => ∑ u, F (extA A u) * Z u x
  have happ : ∀ (t : ℕ) (c : (A → Bool) → ℂ) (x : Row (Square n)),
      (app (ker P))^[t] (fun x => ∑ u, c u * Z u x) x = ∑ u, c u * (app (ker P))^[t] (Z u) x := by
    intro t
    induction t with
    | zero => intro c x; rfl
    | succ t ih =>
      intro c x
      rw [Function.iterate_succ_apply', show (app (ker P))^[t] (fun x => ∑ u, c u * Z u x) = fun x => ∑ u, c u * (app (ker P))^[t] (Z u) x from
        funext (ih c)]
      simp only [Function.iterate_succ_apply', app, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => by ring
  have key : ∀ t : ℕ, ∑ σ : Row (Window (M + (t + M)) n), (P.window (M + (t + M)) σ : ℂ) *
      (star (F (reflS (shiftS (0, 0, (M : ℤ)) (unroll σ)))) * F (shiftS (0, 0, (t : ℤ)) (shiftS (0, 0, (M : ℤ)) (unroll σ)))) =
      ∑ x, (app (ker P))^[t] (fun x => star (Ψ x)) x * Ψ x := by
    intro t
    have h1 : ∀ ζ : Spins, F ζ = ∑ u : A → Bool, F (extA A u) * {σ : Spins | AgreeOn A (extA A u) σ}.indicator (fun _ => (1 : ℂ)) ζ := fun ζ => by
      rw [local_eq_sum A F hF ζ]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : ζ ∈ {σ : Spins | AgreeOn A (extA A u) σ}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, mul_one]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
    have h2 : ∀ ζ : Spins, star (F ζ) = ∑ u : A → Bool, star (F (extA A u)) *
        {σ : Spins | AgreeOn A (extA A u) σ}.indicator (fun _ => (1 : ℂ)) ζ := fun ζ => by
      rw [h1 ζ, star_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [star_mul']
      congr 1
      by_cases h : ζ ∈ {σ : Spins | AgreeOn A (extA A u) σ}
      · rw [Set.indicator_of_mem h, star_one]
      · rw [Set.indicator_of_notMem h, star_zero]
    have h3 : (fun x => star (Ψ x)) = fun x => ∑ u, star (F (extA A u)) * Z u x := by
      funext x
      simp only [Ψ]
      rw [star_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [star_mul', hZ]
    rw [h3]
    simp_rw [happ]
    have h4 : ∀ x, (∑ u, star (F (extA A u)) * (app (ker P))^[t] (Z u) x) * Ψ x =
        ∑ u, ∑ u', star (F (extA A u)) * F (extA A u') * ((app (ker P))^[t] (Z u) x * Z u' x) := fun x => by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
    simp_rw [h4]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Row (Square n)))), ← Finset.mul_sum]
    have h5 : ∀ u u', ∑ x, (app (ker P))^[t] (Z u) x * Z u' x = _ := fun u u' => (window_pat P hn A M hA t u u').symm
    simp_rw [h5, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h2, h1 (shiftS (0, 0, (t : ℤ)) (shiftS (0, 0, (M : ℤ)) (unroll σ))), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u' _ => by ring
  simp_rw [key]
  refine poly_nonneg (ker P) (ker_symm P) φ (fun i => Real.exp (-E i)) horth (fun i => ?_) q (fun i => hq _ ⟨(Real.exp_pos _).le, ?_⟩) Ψ
  · funext σ
    have h1 := congrFun (heig i) σ
    have h2 : ∑ τ, transfer n β σ τ * φ i τ = P.lam * Real.exp (-(E i / (1 : ℕ))) * φ i σ := h1
    have h3 : ∑ τ, P.power 1 σ τ * φ i τ = Real.exp (-E i) * φ i σ := by
      simp_rw [power_one_apply, mul_assoc]
      rw [← Finset.mul_sum, h2, mul_assoc, inv_mul_cancel_left₀ P.lam_pos.ne']
      simp
    change ∑ τ, (P.power 1 σ τ : ℂ) * (φ i τ : ℂ) = ((Real.exp (-E i) : ℝ) : ℂ) * (φ i σ : ℂ)
    rw [← Complex.ofReal_mul, ← h3]
    push_cast
    rfl
  · exact Real.exp_le_one_iff.2 (by linarith [hE0 i])

end cylinder

/-! ### The bulk -/

/-- `F` depends on finitely many spins at times `≥ 0`. -/
def Loc (F : Spins → ℂ) : Prop := ∃ A : Finset Site, (∀ x ∈ A, 0 ≤ x.2.2) ∧ ∀ σ τ, AgreeOn A σ τ → F σ = F τ

/-- `F` at times that are later by `t` steps. -/
def tsh (t : ℕ) (F : Spins → ℂ) : Spins → ℂ := fun σ => F (shiftS (0, 0, (t : ℤ)) σ)

/-- The reflection positive form `E[conj F(θσ) G(σ)]`. -/
noncomputable def os (μ : Measure Spins) (F G : Spins → ℂ) : ℂ := ∫ σ, star (F (reflS σ)) * G σ ∂μ

/-- **Reflection positivity in the bulk for polynomials of the transfer operator.** -/
theorem rp_poly {S : ScalingSequence} (hcyl : CylinderComparison S) : ∃ k₀ : ℕ, ∀ k ≥ k₀, 1 ≤ S.R k → ∀ F : Spins → ℂ, Loc F →
    ∀ q : Polynomial ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q.eval x) →
      0 ≤ ∑ t ∈ q.support, q.coeff t * (os (S.μ k) F (tsh t F)).re := by
  classical
  obtain ⟨C, c, k₀, w₀, hC, hc, h⟩ := hcyl
  refine ⟨k₀, fun k hk hR F ⟨A, hA0, hF⟩ q hq => ?_⟩
  have hμ := S.bulk k
  haveI := hμ.1
  have hβ := (S.β_mem k).1
  -- a bound for the coordinates of `A`
  let M : ℕ := ∑ x ∈ A, (x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs)
  have hM : ∀ x ∈ A, x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs ≤ M := fun x hx =>
    Finset.single_le_sum (f := fun x : Site => x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs) (fun _ _ => Nat.zero_le _) hx
  have hA : ∀ x ∈ A, 0 ≤ x.2.2 ∧ x.2.2 ≤ M := fun x hx => ⟨hA0 x hx, by have := hM x hx; omega⟩
  let G : ℕ → Spins → ℂ := fun t σ => star (F (reflS (shiftS (0, 0, (M : ℤ)) σ))) * F (shiftS (0, 0, (t : ℤ)) (shiftS (0, 0, (M : ℤ)) σ))
  have hG : ∀ (t : ℕ) (σ τ : Spins), (∀ x : Site, 0 ≤ x.2.2 → x.2.2 ≤ (M + (t + M) : ℕ) → -(M : ℤ) ≤ x.1 → x.1 ≤ M → -(M : ℤ) ≤ x.2.1 → x.2.1 ≤ M →
      σ x = τ x) → G t σ = G t τ := by
    intro t σ τ hστ
    have h1 : F (reflS (shiftS (0, 0, (M : ℤ)) σ)) = F (reflS (shiftS (0, 0, (M : ℤ)) τ)) := hF _ _ fun x hx => by
      have h2 := hM x hx
      have h3 := hA x hx
      refine hστ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    have h4 : F (shiftS (0, 0, (t : ℤ)) (shiftS (0, 0, (M : ℤ)) σ)) = F (shiftS (0, 0, (t : ℤ)) (shiftS (0, 0, (M : ℤ)) τ)) := hF _ _ fun x hx => by
      have h2 := hM x hx
      have h3 := hA x hx
      refine hστ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
    simp only [G, h1, h4]
  -- the box that contains all these spins
  let B : ℕ → Finset Site := fun t => Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (0 : ℤ) (M + (t + M) : ℕ)
  have hGB : ∀ (t : ℕ) (σ τ : Spins), AgreeOn (B t) σ τ → G t σ = G t τ := fun t σ τ hστ => hG t σ τ fun x h1 h2 h3 h4 h5 h6 =>
    hστ x (by simp only [B, Finset.mem_product, Finset.mem_Icc]; exact ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h1, h2⟩)
  have hos : ∀ t : ℕ, os (S.μ k) F (tsh t F) = ∫ σ, G t σ ∂(S.μ k) := by
    intro t
    unfold os tsh
    let B' : Finset Site := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) (M + (t + M) : ℕ)
    refine (mp_integral (bulk_shift hβ.le hμ (0, 0, (M : ℤ))) B' (fun σ => star (F (reflS σ)) * F (shiftS (0, 0, (t : ℤ)) σ)) ?_).symm
    intro σ τ hστ
    have h1 : F (reflS σ) = F (reflS τ) := hF _ _ fun x hx => by
      have h2 := hM x hx
      have h3 := hA x hx
      refine hστ _ ?_
      simp only [B', Finset.mem_product, Finset.mem_Icc]
      omega
    have h4 : F (shiftS (0, 0, (t : ℤ)) σ) = F (shiftS (0, 0, (t : ℤ)) τ) := hF _ _ fun x hx => by
      have h2 := hM x hx
      have h3 := hA x hx
      refine hστ _ ?_
      simp only [B', Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add]
      omega
    simp only [h1, h4]
  simp_rw [hos]
  -- the cylinder of side `w`
  have hlim : ∀ t : ℕ, Tendsto (fun w : ℕ => (∑ σ : Row (Window (M + (t + M)) (S.R k * w)),
      ((exists_perron (S.R k * w) (S.β k)).some.window (M + (t + M)) σ : ℂ) * G t (unroll σ)).re) atTop
      (nhds (∫ σ, G t σ ∂(S.μ k)).re) := by
    intro t
    have hGi : Integrable (G t) (S.μ k) := integrable_local _ (B t) _ (hGB t)
    have hre : (∫ σ, G t σ ∂(S.μ k)).re = ∫ σ, (G t σ).re ∂(S.μ k) := (integral_re hGi).symm
    rw [hre, tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun w : ℕ => C * Real.exp (-(c * w)) * ∫ σ, |(G t σ).re| ∂(S.μ k)) atTop (nhds 0) := by
      have h1 : Tendsto (fun w : ℕ => Real.exp (-(c * w))) atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
      simpa using (h1.const_mul C).mul_const (∫ σ, |(G t σ).re| ∂(S.μ k))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop w₀, eventually_ge_atTop (3 * (M + (t + M)))] with w hw1 hw2
    have hRw : w ≤ S.R k * w := Nat.le_mul_of_pos_left w hR
    have h1 := h k w (M + (t + M)) hk hw1 (by omega) (exists_perron (S.R k * w) (S.β k)).some (-(M : ℤ), -(M : ℤ)) (fun σ => (G t σ).re)
      fun σ τ hστ => congrArg Complex.re (hG t σ τ fun x a1 a2 a3 a4 a5 a6 => by
        refine hστ x a1 a2 a3 ?_ a5 ?_
        · have : (w : ℤ) ≤ (S.R k : ℤ) * w := by exact_mod_cast hRw
          simp only
          omega
        · have : (w : ℤ) ≤ (S.R k : ℤ) * w := by exact_mod_cast hRw
          simp only
          omega)
    rw [Real.norm_eq_abs]
    refine le_of_eq_of_le ?_ h1
    congr 2
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun σ _ => Complex.re_ofReal_mul _ _
  have hsum : Tendsto (fun w : ℕ => ∑ t ∈ q.support, q.coeff t * (∑ σ : Row (Window (M + (t + M)) (S.R k * w)),
      ((exists_perron (S.R k * w) (S.β k)).some.window (M + (t + M)) σ : ℂ) * G t (unroll σ)).re) atTop
      (nhds (∑ t ∈ q.support, q.coeff t * (∫ σ, G t σ ∂(S.μ k)).re)) :=
    tendsto_finsetSum _ fun t _ => (hlim t).const_mul _
  refine ge_of_tendsto hsum ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  exact window_poly_nonneg _ hβ (Nat.mul_pos hR hw) A M hA F hF q hq

end IsingCompleteness.Localtrace
