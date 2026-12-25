-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Velocity.Out
public import IsingCompleteness.Velocity.OutBoostBasics
public import IsingCompleteness.Velocity.OutBoostOneStep

/-!
# Boosts of outgoing states (Proposition 5.21, second part)

The parts of the proof: `OutBoostBasics` (boosts of adapted states), `OutBoostTail`, `OutBoostSmear`, `OutBoostOrbit` (Lemma 5.11: `boost_tail`, `orbit_one`), `OutBoostSymbol` (the symbols `F` and `ξ`), `OutBoostParticle` (Lemma 5.19 for several factors),
`OutBoostStep` (`boost_comm` for symbols between two families), `OutBoostSum` (one step of size `1/t`, and the sum of the steps).
-/

@[expose] public section

namespace IsingCompleteness.VelMain.OutBoost
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n n' : ℕ}
variable {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H} {D' K' : Fin n' → Set (ℝ × ℝ)} {x' : Fin n' → T.H} {w w' : T.H}

variable {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- The tensor product of the vectors `x i`, boosted with the rapidity `η`, as a family. -/
noncomputable def orb (x : Fin n → T.H) (j : Fin 2) (η : ℝ) : T.Fam (Idx.single (Fin n)) := T.famSingle (Idx.single (Fin n)) () (HT.tp (fun i => T.boost j η (x i)) : T.HH (Fin n))

/-- `e^{itH} Op_t(F) e^{-itH}`. -/
noncomputable def Gop {P : CalcParam} (𝒞 : Calculus Em P) (F : Sym (Idx.single (Fin n)) Idx.one) (t : ℝ) (v : T.Fam (Idx.single (Fin n))) : T.Fam Idx.one :=
  T.evolF Idx.one (-t) (𝒞.op t (wide P t _) (F.scaled t) (T.evolF (Idx.single (Fin n)) t v))

lemma orb_add (x : Fin n → T.H) (j : Fin 2) (a h : ℝ) : orb x j (a + h) = bF T _ j h (orb x j a) := by
  unfold orb
  rw [bF_tp]
  congr 2
  funext i
  rw [add_comm, T.boost_add]

lemma continuous_orb (x : Fin n → T.H) (j : Fin 2) : Continuous (orb x j) :=
  (LinearIsometry.continuous _).comp (HT.continuous_tp.comp (continuous_pi fun i => T.boost_cont j (x i)))

/-- **The operators of the symbol commute with small fixed boosts in the limit**, on particle states. -/
theorem Gop_boost {P : CalcParam} (𝒞 : Calculus Em P) (hδ1 : P.δ ≤ 1) {M K' : ℕ → ℝ} {F : Sym (Idx.single (Fin n)) Idx.one} {ξ : ℝ → ∀ k : ℕ, (Fin k → Fin n) → (Fin k → Pt) → ℂ}
    (hF : ∀ t ≥ 1, IsSym P M t 1 (F.scaled t) ∧ Flat P M t 1 (F.scaled t)) (hcomp : ∀ w z k o u l, F w z k o u l ≠ 0 → ∀ c, ‖(l c).2.2‖ ≤ M 0) (hK'0 : ∀ N, 0 ≤ K' N)
    (hξ : ∀ t ≥ 1, IsSym P K' t 1 (dgS (ξ t)) ∧ Flat P K' t 1 (dgS (ξ t)))
    (hgrad : ∀ (t : ℝ) (k : ℕ) (o : Fin k → Fin n) (u : Fin k → Unit) (l : Fin k → Pt), Room P.m P.Y (1 / 6) l →
        (∀ᶠ l' in nhds l, F.scaled t () () k o u l' = F.scaled t () () k o u l) ∨ ∀ᶠ l' in nhds l, ξ t k o l' = 1)
    {x : Fin n → T.H} {Y' : ℝ} (hY' : Y' ≤ P.Y)
    (horb : ∀ ε > 0, ∃ x' : Fin n → T.H, (∀ i, ‖x i - x' i‖ ≤ ε) ∧ ∃ q : ℝ, 0 ≤ q ∧ ∀ᶠ t : ℝ in atTop, ∀ (j : Fin 2) (η : ℝ), |η| ≤ 1 → ∃ u : T.Fam (Idx.single (Fin n)),
      IsState Em 1 t Y' q (ball0 (2 * t ^ (1 + P.δ)) _) u ∧ ‖T.evolF (Idx.single (Fin n)) t (orb x' j η) - u‖ ≤ q * (t ^ 2)⁻¹)
    {b : ℝ} (hb1 : b ≤ 1) (j : Fin 2) (hsmall : ∀ η ∈ Set.Icc (-b) b, Tendsto (fun t : ℝ => ‖𝒞.op t (wide P t _) (dgS (ξ t)) (T.evolF (Idx.single (Fin n)) t (orb x j η))‖) atTop (nhds 0)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ η : ℝ, |η| ≤ b → ∀ᶠ t : ℝ in atTop, ‖Gop 𝒞 F t (orb x j η) - bF T Idx.one j η (Gop 𝒞 F t (orb x j 0))‖ ≤ C₀ * ε := by
  set K : ℕ → ℝ := fun N => |M N| + K' N with hKdef
  have hK : ∀ N, 0 ≤ K N := fun N => add_nonneg (abs_nonneg _) (hK'0 N)
  have hMK : ∀ N, M N ≤ K N := fun N => (le_abs_self _).trans (le_add_of_nonneg_right (hK'0 N))
  have hK'K : ∀ N, K' N ≤ K N := fun N => le_add_of_nonneg_left (abs_nonneg _)
  obtain ⟨C, t₀, hC, hstep⟩ := one_step (n := n) 𝒞 hK
  obtain ⟨B₁, hB₁0, hB₁⟩ := op_bound 𝒞 (Ψ := fun t => F.scaled t) fun t ht => (hF t ht).1
  obtain ⟨B₂, hB₂0, hB₂⟩ := op_bound 𝒞 (Ψ := fun t => dgS (ξ t)) fun t ht => (hξ t ht).1
  set M₁ := 2 + ∑ i, ‖x i‖ with hM₁
  have hsum : 0 ≤ ∑ i, ‖x i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM₁1 : 1 ≤ M₁ := by linarith
  have hxle : ∀ i, ‖x i‖ + 1 ≤ M₁ := fun i => by
    have : ‖x i‖ ≤ ∑ i, ‖x i‖ := Finset.single_le_sum (f := fun i => ‖x i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
    linarith
  set κ := (n : ℝ) * M₁ ^ n with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨2 * (B₁ * κ) + (2 * C * (1 + B₂ * κ) + 2 * C), by positivity, fun ε hε hε1 η hη => ?_⟩
  obtain ⟨x', hx', q, hq0, hq⟩ := horb ε hε
  -- the approximation
  have hclose : ∀ ζ : ℝ, ‖orb x j ζ - orb x' j ζ‖ ≤ κ * ε := fun ζ => by
    refine (norm_famSingle_sub _ _).le.trans ?_
    refine tp_close hM₁1 (fun i => ?_) (fun i => ?_) hε.le fun i => ?_
    · rw [T.boost_norm]; linarith [hxle i]
    · rw [T.boost_norm]
      have h1 : ‖x' i‖ ≤ ‖x i‖ + ‖x i - x' i‖ := by
        have := norm_sub_le (x i) (x i - x' i)
        rwa [sub_sub_cancel] at this
      linarith [hxle i, hx' i]
    · rw [← map_sub, T.boost_norm]; exact hx' i
  have hunif := unif_small (A := fun t => (𝒞.op t (wide P t _) (dgS (ξ t))).comp (T.evolF (Idx.single (Fin n)) t)) hB₂0 (by
      filter_upwards [hB₂] with t a1 v
      exact (a1 _).trans (le_of_eq (congrArg (B₂ * ·) (norm_evolF t v)))) (continuous_orb x j) (isCompact_Icc (a := -b) (b := b)) hsmall hε
  have hdecay : ∀ᶠ t : ℝ in atTop, q * t ^ (-(1 / 2) : ℝ) ≤ ε := by
    have h1 : Tendsto (fun t : ℝ => q * t ^ (-(1 / 2) : ℝ)) atTop (nhds (q * 0)) := (tendsto_rpow_neg_atTop (by norm_num)).const_mul q
    rw [mul_zero] at h1
    exact (h1.eventually_lt_const hε).mono fun t ht => ht.le
  filter_upwards [hB₁, hB₂, hunif, hdecay, hq, eventually_ge_atTop t₀, eventually_ge_atTop 1] with t a1 a2 a3 a4 a5 a6 a7
  have ht0 : 0 < t := by linarith
  have hG : ∀ v v' : T.Fam (Idx.single (Fin n)), ‖Gop 𝒞 F t v - Gop 𝒞 F t v'‖ ≤ B₁ * ‖v - v'‖ := fun v v' => by
    unfold Gop
    rw [← map_sub, norm_evolF, ← map_sub, ← map_sub]
    refine (a1 _).trans (le_of_eq ?_)
    rw [norm_evolF]
  -- the number of the steps
  set N : ℕ := max 1 ⌈|η| * t⌉₊ with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hηt : |η| * t ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hη1 : |η| ≤ 1 := hη.trans hb1
  have hN2 : (N : ℝ) ≤ 2 * t := by
    rw [hN, Nat.cast_max]
    refine max_le (by push_cast; linarith) ?_
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ |η| * t by positivity)).le
    have h2 : |η| * t ≤ t := mul_le_of_le_one_left ht0.le hη1
    linarith
  set h := η / N with hh
  have hNh : (N : ℝ) * h = η := by rw [hh]; field_simp
  have hτ : |h * t| ≤ 1 := by
    rw [hh, abs_mul, abs_div, abs_of_pos hN0, abs_of_pos ht0, div_mul_eq_mul_div, div_le_one hN0]; exact hηt
  have hkh : ∀ k : ℕ, k ≤ N → |(k : ℝ) * h| ≤ |η| := fun k hk => by
    rw [hh, abs_mul, abs_div, abs_of_pos hN0, abs_of_nonneg (Nat.cast_nonneg k), mul_div_assoc', div_le_iff₀ hN0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (abs_nonneg _)
  set W := ε + B₂ * (κ * ε) with hW
  set e := C / t * W + C * q * t ^ (-(3 / 2) : ℝ) with he
  have hsteps := telescope (fun a v => bF T Idx.one j a v) (bF_zero Idx.one j) (bF_add Idx.one j) (fun a v v' => by rw [← map_sub, norm_bF]) (fun ζ => Gop 𝒞 F t (orb x' j ζ)) (h := h) (e := e) (N := N) fun k hk => by
    set ζ := (k : ℝ) * h with hζ
    have k1 : |ζ| ≤ |η| := hkh k hk.le
    have k2 : |ζ + h| ≤ |η| := by
      have := hkh (k + 1) hk
      have e1 : ((k + 1 : ℕ) : ℝ) * h = ζ + h := by push_cast; ring
      rwa [e1] at this
    obtain ⟨u, hu, hvu⟩ := a5 j ζ (k1.trans hη1)
    obtain ⟨u', hu', hvu'⟩ := a5 j (ζ + h) (k2.trans hη1)
    set v := T.evolF (Idx.single (Fin n)) t (orb x' j ζ) with hv
    have hht : h * t / t = h := mul_div_cancel_right₀ h ht0.ne'
    have hv' : T.evolF (Idx.single (Fin n)) t (orb x' j (ζ + h)) = T.boostStep _ j t (h * t) v := by
      rw [boostStep_eq, hv, (evolF_cancel _ t _).1, hht, orb_add]
    rw [hv'] at hvu'
    have hFs := hF t a7
    have hξs := hξ t a7
    have key := hstep t a6 (F.scaled t) (ξ t) (hFs.1.mono hMK) (Flat.mono zero_le_one hFs.2 hMK) (hξs.1.mono hK'K) (Flat.mono zero_le_one hξs.2 hK'K) (fun k o u l _ h0 c => by
        have h1 := hcomp () () k o u _ h0 c
        change ‖t⁻¹ • (l c).2.2‖ ≤ M 0 at h1
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0, mul_comm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (hMK 0) ht0.le)) (hgrad t) Y' q (h * t) j v u u' hY' hq0 hτ hu hu' hvu hvu'
    have hw : ‖𝒞.op t (wide P t _) (dgS (ξ t)) v‖ ≤ W := by
      have h1 : v = T.evolF (Idx.single (Fin n)) t (orb x j ζ) - T.evolF (Idx.single (Fin n)) t (orb x j ζ - orb x' j ζ) := by rw [← map_sub, sub_sub_cancel]
      rw [h1, map_sub]
      refine (norm_sub_le _ _).trans (add_le_add (a3 ζ (abs_le.1 (k1.trans hη))) ?_)
      refine (a2 _).trans (mul_le_mul_of_nonneg_left ?_ hB₂0)
      rw [norm_evolF]; exact hclose ζ
    have h2 : Gop 𝒞 F t (orb x' j (ζ + h)) - bF T Idx.one j h (Gop 𝒞 F t (orb x' j ζ)) =
        T.evolF Idx.one (-t) (𝒞.op t (wide P t _) (F.scaled t) (T.boostStep _ j t (h * t) v) - T.boostStep _ j t (h * t) (𝒞.op t (wide P t _) (F.scaled t) v)) := by
      rw [map_sub, boostStep_eq Idx.one, (evolF_cancel _ t _).1, hht]
      unfold Gop
      rw [hv']
    change ‖Gop 𝒞 F t (orb x' j (ζ + h)) - bF T Idx.one j h (Gop 𝒞 F t (orb x' j ζ))‖ ≤ e
    rw [h2, norm_evolF]
    exact key.trans (add_le_add (mul_le_mul_of_nonneg_left hw (by positivity)) le_rfl)
  have hlast := hsteps N le_rfl
  rw [hNh] at hlast
  have hNe : (N : ℝ) * e ≤ (2 * C * (1 + B₂ * κ) + 2 * C) * ε := by
    have hW0 : 0 ≤ W := by positivity
    have he0 : 0 ≤ e := by positivity
    refine (mul_le_mul_of_nonneg_right hN2 he0).trans ?_
    have h1 : t * t ^ (-(3 / 2) : ℝ) = t ^ (-(1 / 2) : ℝ) := by
      conv_lhs => rw [← Real.rpow_one t, ← Real.rpow_mul ht0.le, one_mul, ← Real.rpow_add ht0]
      norm_num
    have h2 : 2 * t * e = 2 * C * W + 2 * C * (q * (t * t ^ (-(3 / 2) : ℝ))) := by rw [he]; field_simp
    rw [h2, h1]
    have h3 : 2 * C * (q * t ^ (-(1 / 2) : ℝ)) ≤ 2 * C * ε := mul_le_mul_of_nonneg_left a4 (by positivity)
    have h4 : 2 * C * W = 2 * C * (1 + B₂ * κ) * ε := by rw [hW]; ring
    rw [h4]; linarith
  have r1 := (hG (orb x j η) (orb x' j η)).trans (mul_le_mul_of_nonneg_left (hclose η) hB₁0)
  have r2 : ‖bF T Idx.one j η (Gop 𝒞 F t (orb x' j 0) - Gop 𝒞 F t (orb x j 0))‖ ≤ B₁ * (κ * ε) :=
    (norm_bF _ _ _ _).le.trans ((hG (orb x' j 0) (orb x j 0)).trans (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).le.trans (hclose 0)) hB₁0))
  have hdec : Gop 𝒞 F t (orb x j η) - bF T Idx.one j η (Gop 𝒞 F t (orb x j 0)) = (Gop 𝒞 F t (orb x j η) - Gop 𝒞 F t (orb x' j η)) + (Gop 𝒞 F t (orb x' j η) - bF T Idx.one j η (Gop 𝒞 F t (orb x' j 0))) +
      bF T Idx.one j η (Gop 𝒞 F t (orb x' j 0) - Gop 𝒞 F t (orb x j 0)) := by rw [map_sub]; abel
  rw [hdec]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add r1 (LE.le.trans hlast hNe))) r2).trans (le_of_eq ?_))
  ring

/-- The proof of `out_boost`, see below. -/
theorem out_boost_proof (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : Adapted T D K x) (hw : IsOut T D x w) (j : Fin 2) :
    ∃ b > 0, ∀ η : ℝ, |η| ≤ b → IsOut T D (fun i => T.boost j η (x i)) (T.boost j η w) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no particles
    refine ⟨1, one_pos, fun η _ => ?_⟩
    have h1 : (fun i => T.boost j η (x i)) = x := funext fun i => i.elim0
    have h2 := isOut_zero hw
    rw [h1, h2, Fib.boost_vac, ← h2]
    exact hw
  have hm0 := T.m_pos
  obtain ⟨b, hb0, hb1, K₁, hK₁, hadp⟩ := adapted_boost h j
  obtain ⟨y, hy, hcut⟩ := exists_cut (fun i => particles_vac (h.particle i)) fun i => (h.velocity i).2.2
  obtain ⟨Y₀, hY₀⟩ := orbit_states Em hIn hω hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy0 : 0 < y := hm0.trans_le hy
  have hny : 0 < (n : ℝ) * y := by positivity
  -- the parameters and the symbols
  set Y := T.m + 24 * (n * y) + |(n : ℝ) * Y₀| with hY
  have hYm : T.m ≤ Y := by linarith [abs_nonneg ((n : ℝ) * Y₀)]
  obtain ⟨Z, c, C, P, ε, M, K', F, ξ, V, hm, hPY, hfit, ⟨hε0, hε1, hε₂⟩, hInS, hV, hone, hzero, hK'0, hξ, hξ0, hgrad⟩ := exists_pair hn (fun i => ⟨(h.region i).1, (h.region i).2.1⟩) hK₁ h.disjoint hm0 hYm
  have hPY1 : 24 * (n * y) ≤ P.Y := by rw [hPY]; linarith [abs_nonneg ((n : ℝ) * Y₀)]
  have hPY2 : (n : ℝ) * Y₀ ≤ P.Y := by rw [hPY]; linarith [le_abs_self ((n : ℝ) * Y₀)]
  have hδ1 : P.δ ≤ 1 := by
    have h1 := P.δ_small
    have h2 : 0 < P.Y := P.m_pos.trans_le P.Y_large
    have h3 : 1 ≤ (1 + P.Y / P.m) ^ 4 := one_le_pow₀ (by have : 0 < P.Y / P.m := div_pos h2 P.m_pos
                                                         linarith)
    nlinarith [P.δ_pos]
  have hsum : ∀ a : ℝ, ∑ _i : Fin n, a = n * a := fun a => by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcutη : ∀ η : ℝ, |η| ≤ b → ∀ i, Fib.Cut T (3 * y) (T.boost j η (x i)) := fun η hη i => cut_boost (hcut i) j (hη.trans hb1)
  -- the operators commute with the boosts in the limit
  obtain ⟨C₀, hC₀, hcomm⟩ := Gop_boost (𝒦 P hm) hδ1 hInS.sym (fun w z k o u l h0 => hInS.compact w z k o u l h0) hK'0 hξ hgrad hPY2 (x := x) (fun e he => by
      obtain ⟨x', h1, h2⟩ := hY₀ n x hcut e he
      exact ⟨x', h1, h2 P.δ P.δ_pos hδ1⟩) hb1 j (fun η hη => by
      have hη' : |η| ≤ b := abs_le.2 hη
      exact particles_symbol 𝒦 h𝒦 hIn hω hm (fun t ht => (hξ t ht).1) (fun i => (hK₁ i).1) hV hξ0 (y := fun _ => 3 * y) (fun _ => by linarith) (by rw [hsum]; linarith) (hadp η hη').particle
        (fun i => ((hadp η hη').velocity i).2.1) fun i => (hcutη η hη' i).2)
  -- the formula for the outgoing states
  have hform : ∀ η : ℝ, |η| ≤ b → ∀ v : T.H, IsOut T D (fun i => T.boost j η (x i)) v → Tendsto (fun t : ℝ => Gop (𝒦 P hm) F t (orb x j η)) atTop (nhds (T.toFam v)) := fun η hη v hv => by
    refine out_formula 𝒦 h𝒦 hIn hω hn (hadp η hη) hv hm hfit {ε} (fun e he => by rw [Finset.mem_singleton.1 he]; exact ⟨hε0, hε1, hε₂⟩) M F hInS ?_ V hV hone hzero
    have h1 := energiesIn_tp (T := T) (y := fun _ : Fin n => P.Y / (8 * n)) (x := fun i => T.boost j η (x i)) fun i => measure_mono_null (fun k hk => ?_) (hcutη η hη i).2
    · rw [hsum] at h1
      have h2 : (n : ℝ) * (P.Y / (8 * n)) = P.Y / 8 := by field_simp
      rwa [h2] at h1
    · have h2 : 3 * y ≤ P.Y / (8 * n) := by rw [le_div_iff₀ (by positivity)]; linarith
      exact lt_of_le_of_lt h2 hk
  refine ⟨b, hb0, fun η hη => ?_⟩
  obtain ⟨v, hv, -⟩ := exists_out 𝒦 h𝒦 hIn hω (hadp η hη)
  have hx0 : (fun i => T.boost j 0 (x i)) = x := funext fun i => by rw [T.boost_zero]; rfl
  have t1 := hform η hη v hv
  have t2 := hform 0 (by rw [abs_zero]; exact hb0.le) w (by rw [hx0]; exact hw)
  have t3 := (t1.sub (((bF T Idx.one j η).continuous.tendsto _).comp t2)).norm
  have hle : ∀ e > 0, ‖T.toFam v - bF T Idx.one j η (T.toFam w)‖ ≤ 0 + e := fun e he => by
    have h1 : 0 < min 1 (e / (C₀ + 1)) := lt_min one_pos (by positivity)
    refine (le_of_tendsto t3 (hcomm _ h1 (min_le_left _ _) η hη)).trans ?_
    calc C₀ * min 1 (e / (C₀ + 1)) ≤ C₀ * (e / (C₀ + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀
      _ ≤ 0 + e := by
          rw [zero_add, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have h1 : T.toFam v = T.toFam (T.boost j η w) := by
    rw [← bF_toFam]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add hle))
  rw [← LinearIsometry.injective _ h1]
  exact hv

end

end IsingCompleteness.VelMain.OutBoost

namespace IsingCompleteness.VelMain
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

attribute [-instance] PiTensorProduct.instNorm PiTensorProduct.instSeminormedAddCommGroup PiTensorProduct.instNormedSpace

section
variable {S : ScalingSequence} {T : ScalingLimit S} {n n' : ℕ}
variable {D K : Fin n → Set (ℝ × ℝ)} {x : Fin n → T.H} {w w' : T.H}

variable {ω : Ultrafilter ℕ} {Em : T.Embedding ω} (𝒦 : ∀ P : CalcParam, P.m = T.m → Calculus Em P)

/-- **Small boosts** act on the factors. -/
theorem out_boost (h𝒦 : Compatible Em 𝒦) (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (h : Adapted T D K x) (hw : IsOut T D x w) (j : Fin 2) :
    ∃ b > 0, ∀ η : ℝ, |η| ≤ b → IsOut T D (fun i => T.boost j η (x i)) (T.boost j η w) := OutBoost.out_boost_proof 𝒦 h𝒦 hIn hω h hw j

end

end IsingCompleteness.VelMain
