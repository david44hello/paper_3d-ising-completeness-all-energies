-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.FinalTightBes
public import IsingCompleteness.Slow.FinalTightRename
public import IsingCompleteness.Slow.FinalTightSym
public import IsingCompleteness.Calculus.SpecialFam
public import IsingCompleteness.Calculus.OneGridFam

/-!
# Vectors that sit in the cells of a lattice

`atom φ K R u g` is the vector `φ(H) E g` for the conditional expectation `E` of the cell `cellB K R u`, projected to the occupied vectors. Its energies are bounded, and it is localized near the cell up to an exponentially small part. Sums of atoms over a lattice are bounded by the square sums of the `g`
(`atoms_le`, from Bessel's inequality), and they are states (`atoms_state`).
-/

@[expose] public section

namespace IsingCompleteness.Fin6.Tight
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Filter

/-! ### The cutoff of the energy -/

/-- The cutoff `φ` of the energy: it does nothing to occupied vectors with energies at most `Y₁`, and vanishes above `b`. -/
structure Cutoff {S : ScalingSequence} (T : ScalingLimit S) (Y₁ b Λ : ℝ) (φ : ℝ → ℝ) : Prop where
  gev : φ ∈ Gevrey Λ (T.m / 4) b
  one_le : 1 ≤ Λ
  lt : T.m / 4 < b
  mem : ∀ E, 0 ≤ φ E ∧ φ E ≤ 1
  id : ∀ (ι : Type) [Fintype ι], Nonempty ι → ∀ y : T.HH ι, T.Occupied y → EnergiesIn (T.stepH ι) (Set.Iic Y₁) y → funOf φ (T.stepH ι) y = y

theorem exists_cutoff {S : ScalingSequence} (T : ScalingLimit S) {Y : ℝ} (hY : T.m ≤ Y) : ∃ (b Λ : ℝ) (φ : ℝ → ℝ), Cutoff T (5 / 8 * Y) b Λ φ ∧ b ≤ 3 / 4 * Y := by
  have hm := T.m_pos
  obtain ⟨A₀, hA₀, h⟩ := Steps.exists_sharp T.m hm
  by_cases h1 : T.m ≤ 5 / 8 * Y
  · obtain ⟨φ, hφ, h01, hone⟩ := h (5 / 8 * Y) (1 / 10) h1 (by norm_num) (by norm_num)
    refine ⟨_, _, φ, ⟨hφ, ?_, by linarith, h01, fun ι _ hne y hy hE => ?_⟩, by linarith⟩
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · exact Steps.funOf_id (by positivity) hφ hone hy hE
  · refine ⟨3 / 4 * Y, 1, fun _ => 0, ⟨⟨contDiff_const, ?_, fun k x => ?_⟩, le_rfl, by linarith, fun _ => ⟨le_rfl, zero_le_one⟩, fun ι _ hne y hy hE => ?_⟩, le_rfl⟩
    · have : tsupport (fun _ : ℝ => (0 : ℝ)) = ∅ := by simp [tsupport]
      rw [this]; exact Set.empty_subset _
    · have h2 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by simp [iteratedDeriv_const]
      rw [h2, abs_zero]; positivity
    · have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      have h3 : y = 0 := Steps.eq_zero_of_energies hy hE (by nlinarith)
      rw [h3, map_zero]

section
variable {S : ScalingSequence} {T : ScalingLimit S} {ω : Ultrafilter ℕ} {Y₁ b Λ : ℝ} {φ : ℝ → ℝ}

theorem funOf_norm_le {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] (hφ : ∀ E, 0 ≤ φ E ∧ φ E ≤ 1) (A : X →L[ℂ] X) (x : X) : ‖funOf φ A x‖ ≤ ‖x‖ := by
  have h1 : ‖funOf φ A‖ ≤ 1 := by
    refine norm_cfc_le zero_le_one fun y _ => ?_
    unfold ofEnergy
    split_ifs
    · simp
    · rw [Real.norm_of_nonneg (hφ _).1]; exact (hφ _).2
  simpa using (funOf φ A).le_of_opNorm_le h1 x

theorem occ_cfc {ι : Type} [Fintype ι] (g : ℝ → ℝ) (y : T.HH ι) : cfc g (T.stepH ι) (T.occ y) = T.occ (cfc g (T.stepH ι) y) :=
  congrArg (fun A : T.HH ι →L[ℂ] T.HH ι => A y) ((Steps.commute_occ T ι).cfc_real g).eq

/-! ### Atoms -/

variable (Em : T.Embedding ω)

/-- The vector `φ(H) E g` for the cell of the lattice at the position `u`, projected to the occupied vectors. -/
noncomputable def atom (φ : ℝ → ℝ) (K R : ℝ) {ι : Type} [Fintype ι] (u : ι → ℤ × ℤ) : S.KK ω ι →L[ℂ] T.HH ι := T.occ.comp ((funOf φ (T.stepH ι)).comp ((Em.back ι).comp (S.KE ω (cellB K R u))))

variable {ι κ : Type} [Fintype ι] [Fintype κ] {K R : ℝ}

theorem atom_apply (u : ι → ℤ × ℤ) (g : S.KK ω ι) : atom Em φ K R u g = T.occ (funOf φ (T.stepH ι) (Em.back ι (S.KE ω (cellB K R u) g))) := rfl

theorem atom_norm_le (hφ : Cutoff T Y₁ b Λ φ) (u : ι → ℤ × ℤ) (g : S.KK ω ι) : ‖atom Em φ K R u g‖ ≤ ‖g‖ :=
  (norm_occ_le _).trans ((funOf_norm_le hφ.mem _ _).trans ((Spc.norm_back_le Em _).trans (OG.KE_apply_le _ g)))

theorem atom_occupied (u : ι → ℤ × ℤ) (g : S.KK ω ι) : T.Occupied (atom Em φ K R u g) := occ_idem _

theorem atom_energies (hφ : Cutoff T Y₁ b Λ φ) (u : ι → ℤ × ℤ) (g : S.KK ω ι) : EnergiesIn (T.stepH ι) (Set.Iic b) (atom Em φ K R u g) :=
  Steps.occ_energies (Steps.funOf_energies (by have := T.m_pos; positivity) hφ.gev _)

/-- Atoms with too many factors vanish. -/
theorem atom_zero (hφ : Cutoff T Y₁ b Λ φ) (hc : b < Fintype.card ι * T.m) (u : ι → ℤ × ℤ) (g : S.KK ω ι) : atom Em φ K R u g = 0 := Steps.eq_zero_of_energies (atom_occupied Em u g) (atom_energies Em hφ u g) hc

/-- The test of an atom. -/
theorem inner_atom (u : ι → ℤ × ℤ) (v : T.HH ι) (g : S.KK ω ι) : ⟪v, atom Em φ K R u g⟫_ℂ = ⟪S.KE ω (cellB K R u) (Em.emb ι (funOf φ (T.stepH ι) (T.occ v))), g⟫_ℂ := by
  rw [atom_apply, ← Steps.occ_inner, ← Spc.funOf_symm, OG.KE_inner, ← inner_conj_symm, Spc.back_inner, inner_conj_symm]

theorem cutoff_occupied (v : T.HH ι) : T.Occupied (funOf φ (T.stepH ι) (T.occ v)) := by
  change T.occ (cfc _ (T.stepH ι) (T.occ v)) = cfc _ (T.stepH ι) (T.occ v)
  rw [occ_cfc, occ_idem]

/-- Occupied vectors have mean zero in every copy. -/
theorem mean_zero (hω : (ω : Filter ℕ) ≤ atTop) {v : T.HH ι} (hv : T.Occupied v) (i : ι) : S.KE ω (Spc.cpl {i}ᶜ) (Em.emb ι v) = 0 := by
  rw [← Spc.emb_vpk Em hω, Spc.vpk_occupied hv, map_zero]

/-- An atom with other names of the factors. -/
theorem renH_atom (hω : (ω : Filter ℕ) ≤ atTop) (hφ : Cutoff T Y₁ b Λ φ) (e : ι ≃ κ) (u : ι → ℤ × ℤ) (g : S.KK ω ι) : renH T e (atom Em φ K R u g) = atom Em φ K R (fun j => u (e.symm j)) (renK S ω e g) := by
  have h1 : Clus.imgReg e (cellB K R u) = cellB K R fun j => u (e.symm j) := by
    ext ⟨j, x⟩
    constructor
    · rintro ⟨i, hi, hx⟩
      simp only at hi
      subst hi
      change dist x (gridPt R (u (e.symm (e i)))) ≤ K * R
      rw [e.symm_apply_apply]; exact hx
    · exact fun h => ⟨e.symm j, e.apply_symm_apply j, h⟩
  have hc : Continuous (ofEnergy φ) := Clus.continuous_ofEnergy (by have := T.m_pos; positivity) hφ.gev
  rw [atom_apply, atom_apply, renH_occ, ← h1, renK_KE, back_renK Em hω]
  congr 1
  exact renH_cfc e _ hc _

/-! ### Sums of atoms -/

/-- **Sums of atoms are bounded by the square sums.** -/
theorem exists_atoms_le (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hφ : Cutoff T Y₁ b Λ φ) {K : ℝ} (hK : 0 ≤ K) : ∃ A R₀ : ℝ, 1 ≤ A ∧ 1 ≤ R₀ ∧ ∀ (ι : Type) [Fintype ι], ∀ R ≥ R₀, ∀ (N : Finset (ι → ℤ × ℤ)) (g : (ι → ℤ × ℤ) → S.KK ω ι),
    ‖∑ u ∈ N, atom Em φ K R u (g u)‖ ^ 2 ≤ A * ∑ u ∈ N, ‖g u‖ ^ 2 := by
  have hm := T.m_pos
  obtain ⟨A, R₀, hA, hR₀, h⟩ := exists_bessel (ω := ω) T hIn.lattice hω hK ⌈b / T.m⌉₊
  refine ⟨A, R₀, hA, hR₀, fun ι _ R hR N g => ?_⟩
  have hs0 : 0 ≤ ∑ u ∈ N, ‖g u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hc : Fintype.card ι ≤ ⌈b / T.m⌉₊
  · set x := ∑ u ∈ N, atom Em φ K R u (g u) with hx
    set v := funOf φ (T.stepH ι) (T.occ x) with hv
    have hvn : ‖v‖ ≤ ‖x‖ := (funOf_norm_le hφ.mem _ _).trans (norm_occ_le _)
    have h1 := h ι hc R hR Set.univ N (fun _ _ _ _ i hi => absurd (Set.mem_univ i) hi) (Em.emb ι v) fun i _ => mean_zero Em hω (cutoff_occupied x) i
    rw [(Em.emb ι).norm_map] at h1
    have h2 : ‖x‖ ^ 2 ≤ ∑ u ∈ N, ‖S.KE ω (cellB K R u) (Em.emb ι v)‖ * ‖g u‖ := by
      have e1 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ∑ u ∈ N, ⟪S.KE ω (cellB K R u) (Em.emb ι v), g u⟫_ℂ := by
        have e2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        rw [e2]
        conv_lhs => rw [hx, ← hx]
        rw [show ⟪x, x⟫_ℂ = ⟪x, ∑ u ∈ N, atom Em φ K R u (g u)⟫_ℂ from rfl, inner_sum]
        exact Finset.sum_congr rfl fun u _ => inner_atom Em u x (g u)
      have e3 : ‖x‖ ^ 2 = ‖((‖x‖ ^ 2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [e3, e1]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => norm_inner_le_norm _ _)
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq N (fun u => ‖S.KE ω (cellB K R u) (Em.emb ι v)‖) fun u => ‖g u‖
    have h4 : (‖x‖ ^ 2) * (‖x‖ ^ 2) ≤ (A * ∑ u ∈ N, ‖g u‖ ^ 2) * ‖x‖ ^ 2 := by
      calc (‖x‖ ^ 2) * (‖x‖ ^ 2) = (‖x‖ ^ 2) ^ 2 := by ring
        _ ≤ (∑ u ∈ N, ‖S.KE ω (cellB K R u) (Em.emb ι v)‖ * ‖g u‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ ≤ (A * ‖x‖ ^ 2) * ∑ u ∈ N, ‖g u‖ ^ 2 := h3.trans (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hvn 2) (by linarith))) hs0)
        _ = _ := by ring
    rcases (sq_nonneg ‖x‖).eq_or_lt with h5 | h5
    · rw [← h5]; positivity
    · exact le_of_mul_le_mul_right h4 h5
  · have h1 : b < Fintype.card ι * T.m := by
      rw [← div_lt_iff₀ hm]; exact (Nat.le_ceil _).trans_lt (by exact_mod_cast not_le.1 hc)
    rw [Finset.sum_eq_zero fun u _ => atom_zero Em hφ h1 u (g u), norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by linarith) hs0

omit Em in
/-- A power times a constant is smaller than the exponential function of a small power. -/
theorem poly_exp (D M : ℝ) {c ρ : ℝ} (hc : 0 < c) (hρ : 1 / 10 < ρ) : ∀ᶠ L : ℝ in atTop, D * L ^ M * Real.exp (-(c * L ^ ρ)) ≤ Real.exp (-(L ^ (1 / 10 : ℝ))) / 2 := by
  have h1 := Spc.asy_neg M 1 (show 0 < c / 2 by positivity) (show 0 < ρ by linarith)
  have h2 := Spc.rpow_small 1 (show 0 < c / 2 by positivity) hρ
  filter_upwards [h1, h2, eventually_ge_atTop (2 * |D|), eventually_gt_atTop 0] with L a1 a2 a3 a4
  rw [one_mul] at a2
  have e1 : Real.exp (-(c * L ^ ρ)) = Real.exp (-(c / 2 * L ^ ρ)) * Real.exp (-(c / 2 * L ^ ρ)) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(c / 2 * L ^ ρ)) ≤ Real.exp (-(L ^ (1 / 10 : ℝ))) := Real.exp_le_exp.2 (by linarith)
  have e3 : |D| * L ^ (-(1 : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ a4]; linarith
  have e4 : 0 ≤ L ^ M := Real.rpow_nonneg a4.le _
  calc D * L ^ M * Real.exp (-(c * L ^ ρ)) ≤ |D| * L ^ M * Real.exp (-(c * L ^ ρ)) := by gcongr; exact le_abs_self D
    _ = |D| * (L ^ M * Real.exp (-(c / 2 * L ^ ρ))) * Real.exp (-(c / 2 * L ^ ρ)) := by rw [e1]; ring
    _ ≤ |D| * L ^ (-(1 : ℝ)) * Real.exp (-(L ^ (1 / 10 : ℝ))) := by gcongr
    _ ≤ 1 / 2 * Real.exp (-(L ^ (1 / 10 : ℝ))) := mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
    _ = _ := by ring

omit Em in
/-- A cell of the lattice is covered by balls of radius one. -/
theorem covered_cellB (u : ι → ℤ × ℤ) {L : ℝ} (hL : 1 ≤ L) (hR : K * R ≤ L) : ∃ p : ℕ, Covered p (cellB K R u) ∧ (p : ℝ) ≤ 100 * L ^ 2 * Fintype.card ι := by
  obtain ⟨p, hp, hpc⟩ := LimB.covered_balls (fun j => gridPt R (u j)) L hL
  refine ⟨p, ?_, hpc.trans ?_⟩
  · obtain ⟨z, hz⟩ := hp
    exact ⟨z, fun x hx => hz x (le_trans (show dist x.2 (gridPt R (u x.1)) ≤ K * R from hx) hR)⟩
  · have h1 : 25 * (1 + L) ^ 2 ≤ 100 * L ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

/-- **The localization of the atoms.** -/
theorem exists_atom_tail (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hφ : Cutoff T Y₁ b Λ φ) (K : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (ι : Type) [Fintype ι] (R : ℝ), K * R ≤ L → ∀ (u : ι → ℤ × ℤ) (g : S.KK ω ι),
    ‖Em.emb ι (atom Em φ K R u g) - S.KE ω (nbhd (L ^ (1 / 2 : ℝ)) (cellB K R u)) (Em.emb ι (atom Em φ K R u g))‖ ≤ Real.exp (-(L ^ (1 / 10 : ℝ))) * ‖g‖ := by
  have hm := T.m_pos
  obtain ⟨C₁, d₁, hC₁, hd₁, h1⟩ := Steps.occ_local Em hIn hω
  obtain ⟨C₂, c, d₂, hC₂, hc, h2⟩ := Steps.K_fun_local (ω := ω) hIn.lattice hω (T.m / 4) b (by positivity) hφ.lt
  have hΛ := hφ.one_le
  set k₀ : ℕ := ⌈b / T.m⌉₊ with hk₀
  have hΛ0 : 0 < Λ := by linarith
  have hsq : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.2 (by positivity)
  have a1 := poly_exp (2 ^ k₀ * C₁ * (1600 * k₀)) 4 (show 0 < T.m / 4 by positivity) (show (1 / 10 : ℝ) < 1 / 2 by norm_num)
  have a2 := poly_exp (2 ^ k₀ * C₂ * (100 * k₀) * Λ ^ 3) 2 (show 0 < c / Real.sqrt (2 * Λ) by positivity) (show (1 / 10 : ℝ) < 1 / 4 by norm_num)
  have a3 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (2 * max d₁ d₂)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (a1.and (a2.and a3))
  refine ⟨max 1 L₀, le_max_left _ _, fun L hL ι _ R hR u g => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  obtain ⟨b1, b2, b3⟩ := hL₀ L ((le_max_right _ _).trans hL)
  by_cases hcard : Fintype.card ι ≤ k₀
  swap
  · have h3 : b < Fintype.card ι * T.m := by
      rw [← div_lt_iff₀ hm]; exact (Nat.le_ceil _).trans_lt (by exact_mod_cast not_le.1 hcard)
    rw [atom_zero Em hφ h3 u g, map_zero, map_zero, sub_zero, norm_zero]
    positivity
  set s : ℝ := L ^ (1 / 2 : ℝ) / 2 with hs
  have hs1 : d₁ ≤ s := by rw [hs]; linarith [le_max_left d₁ d₂]
  have hs2 : d₂ ≤ s := by rw [hs]; linarith [le_max_right d₁ d₂]
  have hs0 : 0 ≤ s := by positivity
  have hsL : s ≤ L / 2 := by
    have : L ^ (1 / 2 : ℝ) ≤ L := by
      calc L ^ (1 / 2 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        _ = L := Real.rpow_one L
    rw [hs]; linarith
  set A := cellB K R u with hA
  obtain ⟨p, hp, hpc⟩ := covered_cellB (K := K) (R := R) u hL1 hR
  have hp' := Clus.Covered.nbhd' hp (Nat.le_ceil s)
  set p' : ℕ := p * (2 * ⌈s⌉₊ + 1) ^ 2 with hp'def
  have hcR : (Fintype.card ι : ℝ) ≤ k₀ := by exact_mod_cast hcard
  have hpk : (p : ℝ) ≤ 100 * k₀ * L ^ 2 := hpc.trans (by nlinarith [sq_nonneg L])
  have hpk' : (p' : ℝ) ≤ 1600 * k₀ * L ^ 4 := by
    have e1 : (2 * (⌈s⌉₊ : ℝ) + 1) ≤ 4 * L := by linarith [(Nat.ceil_lt_add_one hs0).le]
    calc (p' : ℝ) = p * (2 * (⌈s⌉₊ : ℝ) + 1) ^ 2 := by rw [hp'def]; push_cast; ring
      _ ≤ (100 * k₀ * L ^ 2) * (4 * L) ^ 2 := by gcongr
      _ = _ := by ring
  set y : T.HH ι := funOf φ (T.stepH ι) (Em.back ι (S.KE ω A g)) with hy
  have hyn : ‖y‖ ≤ ‖g‖ := (funOf_norm_le hφ.mem _ _).trans ((Spc.norm_back_le Em _).trans (OG.KE_apply_le _ g))
  have hye : Em.emb ι y = funOf φ (Steps.KH1 S ω ι) (S.KE ω A g) := Spc.emb_funOf_back Em hIn hω (by positivity) hφ.lt hφ.gev hp (OG.KE_idem A g)
  have t1 := h2 ι p s Λ φ A hs2 hΛ hφ.gev hp g
  rw [← hye] at t1
  have t2 := h1 ι p' s (nbhd s A) y hs1 hp'
  have hsub : nbhd s (nbhd s A) ⊆ nbhd (L ^ (1 / 2 : ℝ)) A := by
    rintro x ⟨y₁, ⟨y₂, h3, h4⟩, h5⟩
    refine ⟨y₂, h3, (dist_triangle _ _ _).trans ((add_le_add h5 h4).trans (le_of_eq ?_))⟩
    rw [hs]; ring
  have hatom : atom Em φ K R u g = T.occ y := rfl
  rw [hatom]
  refine (norm_sub_KE_le hsub _).trans (t2.trans ?_)
  -- the numbers
  have e1 : T.m / 2 * s = T.m / 4 * L ^ (1 / 2 : ℝ) := by rw [hs]; ring
  have e2 : c * Real.sqrt (s / Λ) = c / Real.sqrt (2 * Λ) * L ^ (1 / 4 : ℝ) := by
    have e3 : s / Λ = L ^ (1 / 2 : ℝ) / (2 * Λ) := by rw [hs, div_div]
    have e4 : Real.sqrt (L ^ (1 / 2 : ℝ)) = L ^ (1 / 4 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]; norm_num
    rw [e3, Real.sqrt_div (by positivity), e4]; ring
  rw [e1]
  rw [e2] at t1
  have hg0 := norm_nonneg g
  have h2k : (2 : ℝ) ^ Fintype.card ι ≤ 2 ^ k₀ := pow_le_pow_right₀ one_le_two hcard
  have r4 : L ^ (4 : ℝ) = L ^ 4 := by exact_mod_cast Real.rpow_natCast L 4
  have r2 : L ^ (2 : ℝ) = L ^ 2 := by exact_mod_cast Real.rpow_natCast L 2
  rw [r4] at b1
  rw [r2] at b2
  have f1 : 2 ^ k₀ * (C₁ * p' * Real.exp (-(T.m / 4 * L ^ (1 / 2 : ℝ))) * ‖y‖) ≤ Real.exp (-(L ^ (1 / 10 : ℝ))) / 2 * ‖g‖ := by
    calc _ ≤ 2 ^ k₀ * (C₁ * (1600 * k₀ * L ^ 4) * Real.exp (-(T.m / 4 * L ^ (1 / 2 : ℝ))) * ‖g‖) := by gcongr
      _ = 2 ^ k₀ * C₁ * (1600 * k₀) * L ^ 4 * Real.exp (-(T.m / 4 * L ^ (1 / 2 : ℝ))) * ‖g‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b1 hg0
  have f2 : 2 ^ k₀ * (C₂ * p * Λ ^ 3 * Real.exp (-(c / Real.sqrt (2 * Λ) * L ^ (1 / 4 : ℝ))) * ‖g‖) ≤ Real.exp (-(L ^ (1 / 10 : ℝ))) / 2 * ‖g‖ := by
    calc _ ≤ 2 ^ k₀ * (C₂ * (100 * k₀ * L ^ 2) * Λ ^ 3 * Real.exp (-(c / Real.sqrt (2 * Λ) * L ^ (1 / 4 : ℝ))) * ‖g‖) := by gcongr
      _ = 2 ^ k₀ * C₂ * (100 * k₀) * Λ ^ 3 * L ^ 2 * Real.exp (-(c / Real.sqrt (2 * Λ) * L ^ (1 / 4 : ℝ))) * ‖g‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b2 hg0
  have f3 : 0 ≤ C₁ * p' * Real.exp (-(T.m / 4 * L ^ (1 / 2 : ℝ))) * ‖y‖ := by positivity
  calc _ ≤ 2 ^ k₀ * (C₁ * p' * Real.exp (-(T.m / 4 * L ^ (1 / 2 : ℝ))) * ‖y‖ + C₂ * p * Λ ^ 3 * Real.exp (-(c / Real.sqrt (2 * Λ) * L ^ (1 / 4 : ℝ))) * ‖g‖) :=
        mul_le_mul h2k (add_le_add le_rfl t1) (add_nonneg f3 (norm_nonneg _)) (by positivity)
    _ ≤ _ := by rw [mul_add]; linarith

/-! ### Families -/

/-- Families of vectors of the ultraproduct. -/
abbrev KFam (S : ScalingSequence) (ω : Ultrafilter ℕ) (I : Idx) : Type := lp (fun w : I.W => S.KK ω (I.ι w)) 2

/-- The atoms of a family: the component `(w, u)` sits in the cell at the position `u`. -/
noncomputable def atomF (hφ : Cutoff T Y₁ b Λ φ) (K R : ℝ) (I : Idx) : KFam S ω (un I) →L[ℂ] T.Fam (un I) :=
  lp.mapCLM 2 (fun x : (un I).W => atom Em φ K R x.2) zero_le_one fun x => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by rw [one_mul]; exact atom_norm_le Em hφ x.2 g

theorem atomF_apply (hφ : Cutoff T Y₁ b Λ φ) (K R : ℝ) (I : Idx) (G : KFam S ω (un I)) (x : (un I).W) : atomF Em hφ K R I G x = atom Em φ K R x.2 (G x) := rfl

theorem atomF_norm_le (hφ : Cutoff T Y₁ b Λ φ) (K R : ℝ) (I : Idx) (G : KFam S ω (un I)) : ‖atomF Em hφ K R I G‖ ≤ ‖G‖ := by
  simpa using (atomF Em hφ K R I).le_of_opNorm_le (lp.norm_mapCLM_le _ _ _ _) G

/-- `F` is the sum of the components of `V` over finitely many positions in every component. -/
def IsSum {I : Idx} (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (V : T.Fam (un I)) (F : T.Fam I) : Prop := ∀ w, F w = ∑ u ∈ N w, V ⟨w, u⟩

theorem sqLe_sigma {I : Idx} {E : (un I).W → Type} [∀ x, NormedAddCommGroup (E x)] (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : lp E 2) (s : Finset I.W) : ∑ w ∈ s, ∑ u ∈ N w, ‖G ⟨w, u⟩‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  have h := (OG.sqLe_norm G).2 (s.sigma N)
  rwa [Finset.sum_sigma] at h

/-- **Sums of atoms exist**, and they are bounded. -/
theorem exists_sum (hφ : Cutoff T Y₁ b Λ φ) {K A R : ℝ} (hA : 0 ≤ A) (h : ∀ (ι : Type) [Fintype ι] (N : Finset (ι → ℤ × ℤ)) (g : (ι → ℤ × ℤ) → S.KK ω ι), ‖∑ u ∈ N, atom Em φ K R u (g u)‖ ^ 2 ≤ A * ∑ u ∈ N, ‖g u‖ ^ 2)
    {I : Idx} (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) : ∃ F : T.Fam I, IsSum N (atomF Em hφ K R I G) F ∧ ‖F‖ ≤ Real.sqrt A * ‖G‖ := by
  let g : ∀ w : I.W, (I.ι w → ℤ × ℤ) → S.KK ω (I.ι w) := fun w u => G ⟨w, u⟩
  let x : ∀ w : I.W, T.HH (I.ι w) := fun w => ∑ u ∈ N w, atom Em φ K R u (g w u)
  have h0 : ∀ w, ‖x w‖ ^ 2 ≤ A * ∑ u ∈ N w, ‖g w u‖ ^ 2 := fun w => h (I.ι w) (N w) (g w)
  have h2 : ∀ s : Finset I.W, ∑ w ∈ s, ∑ u ∈ N w, ‖g w u‖ ^ 2 ≤ ‖G‖ ^ 2 := fun s => sqLe_sigma N G s
  have h1 : OG.SqLe (fun w => ‖x w‖) (Real.sqrt A * ‖G‖) := by
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), fun s => ?_⟩
    refine (Finset.sum_le_sum fun w _ => h0 w).trans ?_
    rw [← Finset.mul_sum, mul_pow, Real.sq_sqrt hA]
    exact mul_le_mul_of_nonneg_left (h2 s) hA
  obtain ⟨F, hF⟩ := OG.exists_fam x h1
  refine ⟨F, fun w => (hF w).trans rfl, OG.norm_le_of_sqLe (h1.mono (fun w => ⟨norm_nonneg _, ?_⟩) le_rfl)⟩
  rw [hF w]

/-- **Sums of atoms are states.** -/
theorem exists_atoms_state (hIn : LimitInputs T) (hω : (ω : Filter ℕ) ≤ atTop) (hφ : Cutoff T Y₁ b Λ φ) (K : ℝ) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (R : ℝ), K * R ≤ L → ∀ (I : Idx) (N : ∀ w : I.W, Finset (I.ι w → ℤ × ℤ)) (G : KFam S ω (un I)) (F : T.Fam I) (B : Reg I) (q : ℝ),
    IsSum N (atomF Em hφ K R I G) F → (∀ w, ((N w).card : ℝ) ≤ Real.exp (L ^ (1 / 40 : ℝ))) → (∀ w, ∀ u ∈ N w, nbhd (L ^ (1 / 2 : ℝ)) (cellB K R u) ⊆ B w) → ‖G‖ ≤ q → ‖F‖ ≤ q → IsState Em 1 L b q B F := by
  obtain ⟨L₁, hL₁, h1⟩ := exists_atom_tail Em hIn hω hφ K
  have h2 := Spc.rpow_small 1 (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 40 : ℝ) < 1 / 10 by norm_num)
  have h3 := Spc.rpow_small 1 (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 20 : ℝ) < 1 / 10 by norm_num)
  obtain ⟨L₂, h4⟩ := eventually_atTop.1 (h2.and h3)
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun L hL R hR I N G F B q hF hN hB hG hq => ?_⟩
  obtain ⟨b1, b2⟩ := h4 L ((le_max_right _ _).trans hL)
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  rw [one_mul] at b1 b2
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq
  set t : ℝ := Real.exp (-(L ^ (1 / 10 : ℝ))) with ht
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  rw [OG.isState_iff]
  refine ⟨fun w => ?_, ⟨F, fun w => ?_, ?_⟩, (OG.sqLe_norm F).mono (fun w => ⟨norm_nonneg _, le_rfl⟩) hq, ?_⟩
  · rw [hF w]
    change T.occ (∑ u ∈ N w, atom Em φ K R u (G ⟨w, u⟩)) = ∑ u ∈ N w, atom Em φ K R u (G ⟨w, u⟩)
    rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => atom_occupied Em u _
  · rw [hF w]
    intro g hg h0
    rw [map_sum]
    exact Finset.sum_eq_zero fun u _ => atom_energies Em hφ u _ g hg h0
  · refine (OG.SqLe.zero (by positivity : 0 ≤ q * Real.exp (-(1 * L ^ (1 / 20 : ℝ))))).mono (fun w => ⟨norm_nonneg _, by rw [sub_self, norm_zero]⟩) le_rfl
  · -- the part outside of the regions
    have hout : ∀ w, OG.out (B w) (Em.emb _ (F w)) ^ 2 ≤ (Real.exp (L ^ (1 / 40 : ℝ)) * t ^ 2) * ∑ u ∈ N w, ‖G ⟨w, u⟩‖ ^ 2 := fun w => by
      have e1 : OG.out (B w) (Em.emb _ (F w)) ≤ ∑ u ∈ N w, t * ‖G ⟨w, u⟩‖ := by
        unfold OG.out
        rw [hF w, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
        exact (norm_sub_KE_le (hB w u hu) _).trans (h1 L hL1 (I.ι w) R hR u (G ⟨w, u⟩))
      have e2 := Finset.sum_mul_sq_le_sq_mul_sq (N w) (fun _ => (1 : ℝ)) fun u => t * ‖G ⟨w, u⟩‖
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at e2
      calc _ ≤ (∑ u ∈ N w, t * ‖G ⟨w, u⟩‖) ^ 2 := pow_le_pow_left₀ (OG.out_nonneg _ _) e1 2
        _ ≤ (N w).card * ∑ u ∈ N w, t ^ 2 * ‖G ⟨w, u⟩‖ ^ 2 := e2
        _ ≤ Real.exp (L ^ (1 / 40 : ℝ)) * ∑ u ∈ N w, t ^ 2 * ‖G ⟨w, u⟩‖ ^ 2 := mul_le_mul_of_nonneg_right (hN w) (Finset.sum_nonneg fun _ _ => by positivity)
        _ = _ := by rw [← Finset.mul_sum]; ring
    refine ⟨by positivity, fun s => ?_⟩
    calc ∑ w ∈ s, OG.out (B w) (Em.emb _ (F w)) ^ 2 ≤ ∑ w ∈ s, (Real.exp (L ^ (1 / 40 : ℝ)) * t ^ 2) * ∑ u ∈ N w, ‖G ⟨w, u⟩‖ ^ 2 := Finset.sum_le_sum fun w _ => hout w
      _ = (Real.exp (L ^ (1 / 40 : ℝ)) * t ^ 2) * ∑ w ∈ s, ∑ u ∈ N w, ‖G ⟨w, u⟩‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ (Real.exp (L ^ (1 / 40 : ℝ)) * t ^ 2) * q ^ 2 := mul_le_mul_of_nonneg_left ((sqLe_sigma N G s).trans (pow_le_pow_left₀ (norm_nonneg _) hG 2)) (by positivity)
      _ ≤ (Real.exp (-(1 * L ^ (1 / 20 : ℝ)))) ^ 2 * q ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg q)
          rw [ht, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have : 0 ≤ L ^ (1 / 10 : ℝ) := Real.rpow_nonneg hL0.le _
          push_cast; linarith
      _ = _ := by ring

end

end IsingCompleteness.Fin6.Tight
