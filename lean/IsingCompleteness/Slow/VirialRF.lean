-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Slow.VirialFun

/-!
# The functions of the virial estimate: bounds, merging and signs
-/

@[expose] public section

namespace IsingCompleteness
open scoped BigOperators InnerProductSpace
open MeasureTheory Filter

namespace Virial

/-- `ψ`: the difference of `φ` at two resolutions, cut off at the distance `r`. -/
noncomputable def psi (Z : Cut) (M r : ℝ) (n : ℕ) (l : Fin n → Pt) : ℝ := phi Z M l * Z.one r l - phi Z (2 * M) l * Z.one r l

/-- `δ`: the change of `φ χ` in one unit of time. -/
noncomputable def del (Z : Cut) (M r : ℝ) (n : ℕ) (l : Fin n → Pt) : ℝ := phi Z M (fl 1 l) * Z.one r (fl 1 l) - phi Z M l * Z.one r l

theorem psi_fl (Z : Cut) (M r : ℝ) (n : ℕ) (l : Fin n → Pt) : psi Z M r n (fl 1 l) - psi Z M r n l = del Z M r n l - del Z (2 * M) r n l := by
  unfold psi del; ring

section
variable {m Y : ℝ} {Z : Cut} {c C : ℝ}

theorem RF.absorb {M : ℕ → ℝ} {s L A B : ℝ} {f : ∀ n, (Fin n → Pt) → ℝ} (h : RF m Y M s L A f) (hA : A ≤ B) : RF m Y (fun N => M N * B) s L 1 f :=
  ⟨fun N => mul_nonneg (h.nn N) (h.amp.trans hA), zero_le_one, h.perm, fun n l hl => (h.db n l hl).mono fun N => by rw [mul_one]; exact mul_le_mul_of_nonneg_left hA (h.nn N), h.merge⟩

theorem phione_merge (h : FarH Z m Y c C) {M r : ℝ} (hM : 0 < M) (hr : M ≤ r) {n n' : ℕ} {π : Fin n → Fin n'} {l : Fin n → Pt} {l' : Fin n' → Pt} (hπ : Function.Surjective π) (hMe : MergedPts π l l')
    (hl : Adm m Y l) (hd : ∀ i j, π i = π j → ‖(l i).2.2 - (l j).2.2‖ ≤ c * M) : phi Z M l * Z.one r l = phi Z M l' * Z.one r l' := by
  have hc := h.c_pos
  rw [phi_merge hM hπ hMe (h.noCut hM hl hd), one_merge (hM.trans_le hr) hπ hMe (h.noCut (hM.trans_le hr) hl fun x y hxy => (hd x y hxy).trans (by gcongr))]

theorem exists_gtone_DB (h : FarH Z m Y c C) : ∃ K : ℕ → ℝ, ∀ (n : ℕ) (L M r : ℝ) (l : Fin n → Pt), 0 < L → L ≤ M → L ≤ r → Adm m Y l → DB K (fun u => gt Z M (movePts L l u) * Z.one r (movePts L l u)) 0 := by
  obtain ⟨G, hG⟩ := exists_gt_DB Z h.m_pos h.Y_ge
  obtain ⟨W, hW⟩ := exists_wt_DB Z h.m_pos h.Y_ge
  exact ⟨mulB G W, fun n L M r l hL hM hr hl => (db_rescale hL hM (hG n M l (hL.trans_le hM) hl)).mul (hW (Fin n) n id Function.injective_id _ L r l hL hr hl)⟩

theorem exists_psi_RF (h : FarH Z m Y c C) : ∃ K : ℕ → ℝ, ∀ M r : ℝ, 0 < M → M ≤ r → RF m Y K c M M (psi Z M r) := by
  obtain ⟨G, hG⟩ := exists_gtone_DB h
  refine ⟨fun N => |G N| + |2 * G N|, fun M r hM hr => ⟨fun N => by positivity, hM.le, fun n π l => ?_, fun n l hl => ?_, fun n n' π l l' hπ hMe hl hd => ?_⟩⟩
  · unfold psi
    rw [phi_perm hM, phi_perm (by linarith), one_perm (hM.trans_le hr)]
  · have h1 := db_const_mul M (db_sub (hG n M M r l hM le_rfl hr hl) (db_const_mul 2 (hG n M (2 * M) r l hM (by linarith) hr hl)))
    refine (h1.mono fun N => ?_).congr (Eventually.of_forall fun u => ?_)
    · rw [abs_of_pos hM, mul_comm]
      refine mul_le_mul_of_nonneg_right (add_le_add (le_abs_self _) ?_) hM.le
      rw [abs_of_pos two_pos]
      exact le_abs_self _
    · simp only [psi, phi_eq hM.ne', phi_eq (show 2 * M ≠ 0 by positivity)]
      ring
  · unfold psi
    have hc := h.c_pos
    have h1 : phi Z (2 * M) l = phi Z (2 * M) l' := phi_merge (by linarith) hπ hMe (h.noCut (by linarith) hl fun x y hxy => (hd x y hxy).trans (by nlinarith))
    have h2 : Z.one r l = Z.one r l' := one_merge (hM.trans_le hr) hπ hMe (h.noCut (hM.trans_le hr) hl fun x y hxy => (hd x y hxy).trans (by gcongr))
    rw [phione_merge h hM hr hπ hMe hl hd, h1, h2]

theorem exists_del_RF (h : FarH Z m Y c C) : ∃ K : ℕ → ℝ, ∀ M₁ M r : ℝ, 1 ≤ M₁ → M₁ ≤ M → 8 / c ≤ M → M ≤ r → RF m Y K (c / 2) M₁ 1 (del Z M r) := by
  have hc := h.c_pos
  have hm := h.m_pos
  obtain ⟨G, hG⟩ := exists_gtone_DB h
  obtain ⟨Q, hQ⟩ := exists_qone_DB h
  obtain ⟨G', hG0, hG'⟩ := exists_flowdiff hm h.Y_ge G
  obtain ⟨Q', hQ0, hQ'⟩ := exists_flowdiff hm h.Y_ge Q
  refine ⟨fun N => G' N + Q' N, fun M₁ M r h1 hM₁ hcM hr => ?_⟩
  have hM1 : 1 ≤ M := h1.trans hM₁
  have hM : 0 < M := by linarith
  have hr0 : 0 < r := by linarith
  have h8 : 8 ≤ c * M := by rwa [div_le_iff₀ hc, mul_comm] at hcM
  refine RF.scale (L' := M) ⟨fun N => add_nonneg (hG0 N) (hQ0 N), zero_le_one, fun n π l => ?_, fun n l hl => ?_, fun n n' π l l' hπ hMe hl hd => ?_⟩ (by linarith) (by linarith) hM₁
  · have h2 : fl 1 (l ∘ π) = fl 1 l ∘ π := rfl
    unfold del
    rw [h2, phi_perm hM, phi_perm hM, one_perm hr0, one_perm hr0]
  · have a1 := db_const_mul M (hG' n (fun l => gt Z M l * Z.one r l) M 1 l hM1 zero_le_one le_rfl (fun l hl => hG n M M r l hM le_rfl hr hl) hl)
    have a2 := db_rescale (f := fun l => r * (qone Z r (fl 1 l) - qone Z r l)) hM hr (db_const_mul r (hQ' n (fun l => qone Z r l) r 1 l (hM1.trans hr) zero_le_one le_rfl (fun l hl => hQ n r l hr0 hl) hl))
    refine ((a1.add a2).mono fun N => ?_).congr (Eventually.of_forall fun u => ?_)
    · rw [abs_of_pos hM, abs_of_pos hr0]
      exact le_of_eq (by field_simp)
    · simp only [del, qone, phi_eq hM.ne']
      field_simp
      ring
  · unfold del
    rw [phione_merge h hM hr hπ hMe hl fun i j hij => (hd i j hij).trans (by nlinarith),
      phione_merge h hM hr hπ (merged_fl hm hπ hMe hl 1) (adm_fl.2 hl) fun i j hij => (dist_fl hm hl zero_le_one le_rfl i j).trans (by linarith [hd i j hij])]

theorem exists_weights_RF (h : FarH Z m Y c C) : ∃ K : ℕ → ℝ, 1 ≤ K 0 ∧ ∀ L r : ℝ, 0 < L → L ≤ r → RF m Y K c L 1 (fun _ l => Z.spread r l) ∧ RF m Y K c L 1 (fun _ l => Z.kin r l) := by
  obtain ⟨W, hW⟩ := exists_wt_DB Z h.m_pos h.Y_ge
  obtain ⟨V, hV⟩ := exists_kin_DB Z h.m_pos h.Y_ge
  have hc := h.c_pos
  refine ⟨fun N => (1 + |W N|) + |V N|, by have := abs_nonneg (W 0); have := abs_nonneg (V 0); linarith, fun L r hL hr => ⟨⟨fun N => by positivity, zero_le_one, fun n π l => ?_, fun n l hl => ?_, fun n n' π l l' hπ hMe hl hd => ?_⟩,
    ⟨fun N => by positivity, zero_le_one, fun n π l => kin_perm (hL.trans_le hr) π l, fun n l hl => ?_, fun n n' π l l' hπ hMe hl hd => ?_⟩⟩⟩
  · unfold Cut.spread; rw [one_perm (hL.trans_le hr)]
  · refine (db_sub (DB.const (1 : ℝ) (0 : Fin n → Pt)) (hW (Fin n) n id Function.injective_id (kerPart fun _ => ()) L r l hL hr hl)).mono fun N => ?_
    rw [mul_one, norm_one]
    have h1 : (if N = 0 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    linarith [le_abs_self (W N), abs_nonneg (V N)]
  · unfold Cut.spread
    rw [one_merge (hL.trans_le hr) hπ hMe (h.noCut (hL.trans_le hr) hl fun x y hxy => (hd x y hxy).trans (by gcongr))]
  · exact (hV n L r l hL hr hl).mono fun N => by rw [mul_one]; linarith [le_abs_self (V N), abs_nonneg (W N)]
  · exact kin_merge (hL.trans_le hr) hπ hMe (h.noCut (hL.trans_le hr) hl fun x y hxy => (hd x y hxy).trans (by gcongr))

/-- The function of the lower bound. -/
noncomputable def low (Z : Cut) (c₅ C₁ L r : ℝ) (n : ℕ) (l : Fin n → Pt) : ℝ := ((del Z L r n l + -2 * Z.kin L l) + C₁ * Z.spread (c₅ * r) l) + C₁ / L

/-- The function at the top of the telescope. -/
noncomputable def top (Z : Cut) (c₅ C₁ M r : ℝ) (n : ℕ) (l : Fin n → Pt) : ℝ := C₁ * Z.spread (c₅ * r) l + -1 * del Z M r n l

theorem spread_eq_one {r : ℝ} {n : ℕ} {l : Fin n → Pt} (h : Z.one r l = 0) : Z.spread r l = 1 := by unfold Cut.spread; rw [h, sub_zero]

/-- **All functions of the virial estimate.** -/
theorem exists_functions (h : FarH Z m Y c C) : ∃ (K : ℕ → ℝ) (c₅ C₁ L₁ : ℝ), 0 < c₅ ∧ c₅ ≤ 1 / 2 ∧ 0 ≤ C₁ ∧ 1 ≤ L₁ ∧ 1 ≤ K 0 ∧
    (∀ M r : ℝ, L₁ ≤ M → M ≤ r → RF m Y K (c / 2) M M (psi Z M r) ∧ RF m Y K (c / 2) M M fun n l => psi Z M r n (fl 1 l)) ∧
    (∀ M₁ M r : ℝ, 1 ≤ M₁ → M₁ ≤ M → L₁ ≤ M → M ≤ r → RF m Y K (c / 2) M₁ 1 (del Z M r)) ∧
    (∀ L r : ℝ, 0 < L → L ≤ r → RF m Y K (c / 2) L 1 (fun _ l => Z.spread r l) ∧ RF m Y K (c / 2) L 1 (fun _ l => Z.kin r l)) ∧
    (∀ L r : ℝ, L₁ ≤ L → L ≤ c₅ * r → RF m Y K (c / 2) L 1 (low Z c₅ C₁ L r) ∧ ∀ n l, Adm m Y l → 0 ≤ low Z c₅ C₁ L r n l) ∧
    ∀ M r : ℝ, r / 2 ≤ M → M ≤ r → L₁ ≤ c₅ * r → RF m Y K (c / 2) (c₅ * r) 1 (top Z c₅ C₁ M r) ∧ ∀ n l, Adm m Y l → 0 ≤ top Z c₅ C₁ M r n l := by
  have hc := h.c_pos
  have hm := h.m_pos
  have hC : 0 < C := by linarith [h.C_ge]
  obtain ⟨K₁, h1⟩ := exists_psi_RF h
  obtain ⟨K₂, h2⟩ := exists_RF_diff hm h.Y_ge K₁
  obtain ⟨K₃, h3⟩ := exists_del_RF h
  obtain ⟨K₄, h40, h4⟩ := exists_weights_RF h
  obtain ⟨K₅, h50, h5⟩ := exists_flowdiff hm h.Y_ge fun N => K₄ N * 1
  have p1 := (h1 1 1 one_pos le_rfl).nn
  have p2 := (h2 c (c / 2) (8 / c) (8 / c) _ ((one_le_div hc).2 (by linarith [h.c_le])) (by field_simp; norm_num) (h1 (8 / c) (8 / c) (by positivity) le_rfl)).nn
  have p3 := (h3 (8 / c) (8 / c) (8 / c) ((one_le_div hc).2 (by linarith [h.c_le])) le_rfl le_rfl le_rfl).nn
  have p4 := (h4 1 1 one_pos le_rfl).1.nn
  let K₀ : ℕ → ℝ := fun N => K₁ N + K₂ N + K₃ N + K₄ N
  let C₁ : ℝ := K₃ 0 + 2 * K₄ 0 + 2 * K₅ 0
  have hC₁ : 0 ≤ C₁ := by have := p3 0; have := p4 0; have := h50 0; positivity
  let B : ℝ := 3 + 2 * C₁
  have hB : 1 ≤ B := by simp only [B]; linarith
  have hK₀ : ∀ N, 0 ≤ K₀ N := fun N => by have := p1 N; have := p2 N; have := p3 N; have := p4 N; positivity
  have hKB : ∀ N, K₀ N ≤ K₀ N * B := fun N => le_mul_of_one_le_right (hK₀ N) hB
  have k1 : ∀ N, K₁ N ≤ K₀ N := fun N => by have := p2 N; have := p3 N; have := p4 N; simp only [K₀]; linarith
  have k2 : ∀ N, K₂ N ≤ K₀ N := fun N => by have := p1 N; have := p3 N; have := p4 N; simp only [K₀]; linarith
  have k3 : ∀ N, K₃ N ≤ K₀ N := fun N => by have := p1 N; have := p2 N; have := p4 N; simp only [K₀]; linarith
  have k4 : ∀ N, K₄ N ≤ K₀ N := fun N => by have := p1 N; have := p2 N; have := p3 N; simp only [K₀]; linarith
  have hc₅ : c / (8 * C) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [h.c_le, h.C_ge]
  have hc₅0 : 0 < c / (8 * C) := by positivity
  have h8c : 1 ≤ 8 / c := (one_le_div hc).2 (by linarith [h.c_le])
  have d0 : ∀ M₁ M r : ℝ, 1 ≤ M₁ → M₁ ≤ M → 8 / c ≤ M → M ≤ r → RF m Y K₀ (c / 2) M₁ 1 (del Z M r) := fun M₁ M r h h' h'' h''' => (h3 M₁ M r h h' h'' h''').mono k3 le_rfl (by linarith) le_rfl
  have w0 : ∀ L r : ℝ, 0 < L → L ≤ r → RF m Y K₀ (c / 2) L 1 (fun _ l => Z.spread r l) ∧ RF m Y K₀ (c / 2) L 1 (fun _ l => Z.kin r l) := fun L r hL hr =>
    ⟨(h4 L r hL hr).1.mono k4 (by linarith) hL.le le_rfl, (h4 L r hL hr).2.mono k4 (by linarith) hL.le le_rfl⟩
  have hspread : ∀ (r : ℝ) (n : ℕ) (l : Fin n → Pt), 0 < r → 0 ≤ Z.spread r l := fun r n l hr => by unfold Cut.spread; linarith [one_le_one (Z := Z) hr l]
  -- close points at the resolution `c₅ r`
  have hclose : ∀ (r : ℝ) (n : ℕ) (l : Fin n → Pt), 0 < r → Adm m Y l → Z.one (c / (8 * C) * r) l ≠ 0 → ∀ i j, ‖(l i).2.2 - (l j).2.2‖ ≤ c * r / 8 := fun r n l hr hl h0 i j => by
    refine (dist_of_one h (by positivity) hl h0 i j).trans (le_of_eq ?_)
    field_simp
  refine ⟨fun N => K₀ N * B, c / (8 * C), C₁, 8 / c, hc₅0, by linarith, hC₁, h8c, ?_, fun M r hM hr => ⟨?_, ?_⟩, fun M₁ M r hM₁ hM hM' hr => (d0 M₁ M r hM₁ hM hM' hr).mono hKB le_rfl (by linarith) le_rfl,
    fun L r hL hr => ⟨(w0 L r hL hr).1.mono hKB le_rfl hL.le le_rfl, (w0 L r hL hr).2.mono hKB le_rfl hL.le le_rfl⟩, fun L r hL hr => ⟨?_, fun n l hl => ?_⟩, fun M r hM hr hr' => ⟨?_, fun n l hl => ?_⟩⟩
  · have := p1 0; have := p2 0; have := p3 0
    refine le_trans ?_ (hKB 0)
    simp only [K₀]; linarith
  · exact (h1 M r (by linarith) hr).mono (fun N => (k1 N).trans (hKB N)) (by linarith) (by linarith) le_rfl
  · have hM0 : 0 < M := by linarith
    have a1 := h1 M r hM0 hr
    have a2 := h2 c (c / 2) M M _ (by linarith) (by have : 8 ≤ c * M := by { rwa [div_le_iff₀ hc, mul_comm] at hM }
                                                    linarith) a1
    rw [div_self hM0.ne'] at a2
    have a3 := (a1.mono (M' := K₀) (s' := c / 2) k1 (by linarith) hM0.le le_rfl).add (a2.mono (M' := K₀) k2 le_rfl hM0.le le_rfl)
    have a4 : RF m Y (fun N => K₀ N * B) (c / 2) M M fun n l => psi Z M r n l + (psi Z M r n (fl 1 l) - psi Z M r n l) :=
      ⟨fun N => mul_nonneg (hK₀ N) (by linarith), hM0.le, a3.perm, fun n l hl => (a3.db n l hl).mono fun N => by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hK₀ N)
        nlinarith, a3.merge⟩
    simpa only [add_sub_cancel] using a4
  · have hL0 : 0 < L := by linarith
    have hr0 : 0 < r := by by_contra hneg; nlinarith
    have hLr : L ≤ r := by nlinarith
    have a1 := (((d0 L L r (by linarith) le_rfl hL hLr).add ((w0 L L hL0 le_rfl).2.smul (-2))).add ((w0 L (c / (8 * C) * r) hL0 hr).1.smul C₁)).add
      (RF.const (m := m) (Y := Y) (s := c / 2) (L := L) hK₀ (h40.trans (k4 0)) (C₁ / L))
    refine a1.absorb ?_
    have : |C₁ / L| ≤ C₁ := by rw [abs_of_nonneg (by positivity)]; exact div_le_self hC₁ (by linarith)
    rw [abs_of_nonneg hC₁, abs_neg, abs_two]
    simp only [B]; linarith
  · have hL0 : 0 < L := by linarith
    have hr0 : 0 < r := by by_contra hneg; nlinarith
    have hLr : L ≤ r := by nlinarith
    have h8 : 8 ≤ c * r := by
      have h9 : 8 / c ≤ r := hL.trans hLr
      rwa [div_le_iff₀ hc, mul_comm] at h9
    have hE : ∀ i, 0 < (l i).1 := fun i => hl.pos hm i
    unfold low
    by_cases h0 : Z.one (c / (8 * C) * r) l = 0
    · rw [spread_eq_one h0]
      have a1 := (h3 L L r (by linarith) le_rfl hL hLr).val hl
      have a2 := (h4 L L hL0 le_rfl).2.val hl
      have a3 := (abs_le.1 a1).1
      have a4 := (abs_le.1 a2).2
      have a5 : 0 ≤ C₁ / L := by positivity
      have := h50 0
      simp only [C₁] at a5 ⊢
      linarith
    · have hd := hclose r n l hr0 hl h0
      have b1 : Z.one r l = 1 := one_eq_one h hr0 hl fun i j => (hd i j).trans (by linarith)
      have b2 : Z.one r (fl 1 l) = 1 := one_eq_one h hr0 (adm_fl.2 hl) fun i j => (dist_fl hm hl zero_le_one le_rfl i j).trans (by linarith [hd i j])
      have b3 : 2 * (Z.kin L l - K₅ 0 / L) ≤ phi Z L (fl 1 l) - phi Z L l := phi_fl_ge hL0 hE fun s hs0 hs1 => by
        have b4 := (h5 n (fun l => Z.kin L l) L s l (by linarith) hs0 hs1 (fun l hl => (h4 L L hL0 le_rfl).2.db n l hl) hl).val
        rw [movePts_zero, Real.norm_eq_abs] at b4
        have b5 : K₅ 0 * (s / L) ≤ K₅ 0 / L := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hs1) (h50 0)
        have := (abs_le.1 b4).1
        linarith
      have b6 := mul_nonneg hC₁ (hspread (c / (8 * C) * r) n l (by positivity))
      have b7 : 2 * (K₅ 0 / L) ≤ C₁ / L := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hL0.le
        have := p3 0; have := p4 0
        simp only [C₁]; linarith
      unfold del
      rw [b1, b2]
      linarith
  · have hr0 : 0 < r := by by_contra hneg; nlinarith
    have hM5 : c / (8 * C) * r ≤ M := by nlinarith
    have a1 := ((w0 (c / (8 * C) * r) (c / (8 * C) * r) (by positivity) le_rfl).1.smul C₁).add ((d0 (c / (8 * C) * r) M r (by linarith) hM5 (by linarith) hr).smul (-1))
    refine a1.absorb ?_
    rw [abs_of_nonneg hC₁, abs_neg, abs_one]
    simp only [B]; linarith
  · have hr0 : 0 < r := by by_contra hneg; nlinarith
    have hM5 : c / (8 * C) * r ≤ M := by nlinarith
    have hM0 : 0 < M := by linarith
    have h8 : 8 ≤ c * M := by
      have h9 : 8 / c ≤ M := hr'.trans hM5
      rwa [div_le_iff₀ hc, mul_comm] at h9
    unfold top
    by_cases h0 : Z.one (c / (8 * C) * r) l = 0
    · rw [spread_eq_one h0]
      have a1 := (abs_le.1 ((h3 M M r (by linarith) le_rfl (by linarith) hr).val hl)).2
      have := p4 0; have := h50 0
      simp only [C₁]
      linarith
    · have hd := hclose r n l hr0 hl h0
      have b1 : phi Z M l = 0 := phi_eq_zero h hM0 hl fun i j => (hd i j).trans (by nlinarith)
      have b2 : phi Z M (fl 1 l) = 0 := phi_eq_zero h hM0 (adm_fl.2 hl) fun i j => (dist_fl hm hl zero_le_one le_rfl i j).trans (by nlinarith [hd i j])
      have b6 := mul_nonneg hC₁ (hspread (c / (8 * C) * r) n l (by positivity))
      unfold del
      rw [b1, b2]
      linarith

end

end Virial

end IsingCompleteness
