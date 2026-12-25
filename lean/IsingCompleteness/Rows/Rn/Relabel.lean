-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingCompleteness.Rows.Rn.Product

/-!
# Independent copies as one model on far cubes of the lattice

The copies of the cube of radius `n` are put side by side into the lattice, with a gap between them. So the result on the oscillation after observations, which holds
for all finite sets of sites, applies to the copies.
-/

@[expose] public section

namespace IsingCompleteness
namespace ReadingsAux
open scoped BigOperators
open MeasureTheory

section
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] (E : V ≃ V')

/-- The rows on `V'` read as rows on `V`. -/
def pull (σ : Row V') : Row V := fun x => σ (E x)

theorem sum_pull (f : Row V → ℝ) : ∑ σ, f σ = ∑ σ : Row V', f (pull E σ) :=
  (Fintype.sum_equiv (Equiv.arrowCongr E.symm (Equiv.refl Bool)) (fun σ : Row V' => f (pull E σ)) f fun σ => rfl).symm

theorem meanW_pull (W F : Row V → ℝ) : meanW W F = meanW (fun σ => W (pull E σ)) fun σ => F (pull E σ) := by
  unfold meanW
  rw [sum_pull E, sum_pull E W]

theorem pinW_pull (B : Finset V) (ξ : Row V) (W : Row V → ℝ) (σ : Row V') :
    pinW B ξ W (pull E σ) = pinW (B.map E.toEmbedding) (fun x => ξ (E.symm x)) (fun σ => W (pull E σ)) σ := by
  have hiff : AgreeOn B ξ (pull E σ) ↔ AgreeOn (B.map E.toEmbedding) (fun x => ξ (E.symm x)) σ := by
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      have := h y hy
      simpa [pull] using this
    · intro h x hx
      have := h (E x) (Finset.mem_map.2 ⟨x, hx, rfl⟩)
      simpa [pull] using this
  by_cases h : AgreeOn B ξ (pull E σ)
  · rw [pinW_of_agree _ h, pinW_of_agree _ (hiff.1 h)]
  · rw [pinW_of_not _ h, pinW_of_not _ fun h' => h (hiff.2 h')]

theorem tiltW_pull (y : V → ℝ) (W : Row V → ℝ) (σ : Row V') :
    tiltW y W (pull E σ) = tiltW (fun x => y (E.symm x)) (fun σ => W (pull E σ)) σ := by
  unfold tiltW
  congr 2
  exact Fintype.sum_equiv E _ _ fun x => by simp [pull]

theorem oscW_pull (B : Finset V) (W F : Row V → ℝ) :
    oscW B W F = oscW (B.map E.toEmbedding) (fun σ => W (pull E σ)) fun σ => F (pull E σ) := by
  unfold oscW
  rw [meanW_pull E, meanW_pull E (pinW B (fun _ => false) W)]
  simp only [pinW_pull]

theorem stdN_pull : (stdN V').map (fun n x => n (E x)) = stdN V := by
  have hm : Measurable fun (n : V' → ℝ) (x : V) => n (E x) := measurable_pi_iff.2 fun x => measurable_pi_apply _
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have e : (fun (n : V' → ℝ) (x : V) => n (E x)) ⁻¹' (Set.univ.pi S) = Set.univ.pi fun x' => S (E.symm x') := by
    ext n
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h x' => by simpa using h (E.symm x'), fun h x => by simpa using h (E x)⟩
  unfold stdN
  rw [e, Measure.pi_pi]
  exact Fintype.prod_equiv E.symm _ _ fun x => rfl

theorem obsMean_pull (τ : V → ℝ) (W : Row V → ℝ) (φ : (V → ℝ) → ℝ) (hφ : Measurable φ) :
    obsMean τ W φ = obsMean (fun x => τ (E.symm x)) (fun σ => W (pull E σ)) fun y => φ fun x => y (E x) := by
  unfold obsMean
  rw [meanW_pull E]
  congr 1
  funext σ
  change ∫ n : V → ℝ, _ ∂(stdN V) = ∫ n : V' → ℝ, _ ∂(stdN V')
  have hm : Measurable fun (n : V' → ℝ) (x : V) => n (E x) := measurable_pi_iff.2 fun x => measurable_pi_apply _
  have hm2 : Measurable fun n : V → ℝ => φ fun x => Real.sqrt (τ x) * (Real.sqrt (τ x) * spin (pull E σ x) + n x) :=
    hφ.comp (measurable_pi_iff.2 fun x => measurable_const.mul (measurable_const.add (measurable_pi_apply x)))
  rw [← stdN_pull E, integral_map hm.aemeasurable hm2.aestronglyMeasurable]
  simp [pull]

end

/-! ### The embedding -/

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The site `x` of the copy `j`, in the lattice with all copies. -/
noncomputable def farSite (n : ℕ) (j : κ) (x : Site) : Site := x + (((Fintype.equivFin κ j).1 : ℤ) * (2 * n + 3), 0, 0)

theorem farSite_adj {n : ℕ} (j : κ) (x y : Site) : Adj (farSite n j x) (farSite n j y) ↔ Adj x y := by
  unfold farSite Adj
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

theorem farSite_ne {n : ℕ} {j j' : κ} (hj : j ≠ j') {x y : Site} (hx : x ∈ cube n) (hy : y ∈ cube n) :
    3 ≤ |(farSite n j x).1 - (farSite n j' y).1| := by
  rw [mem_cube] at hx hy
  have h : (Fintype.equivFin κ j).1 ≠ (Fintype.equivFin κ j').1 := fun h => hj ((Fintype.equivFin κ).injective (Fin.ext h))
  simp only [farSite, Prod.fst_add]
  set p : ℤ := ((Fintype.equivFin κ j).1 : ℤ)
  set q : ℤ := ((Fintype.equivFin κ j').1 : ℤ)
  have hpq : p ≠ q := by simpa [p, q] using h
  have h1 : 2 * (n : ℤ) + 3 ≤ |(p - q) * (2 * n + 3)| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * n + 3)]
    have : 1 ≤ |p - q| := Int.one_le_abs (sub_ne_zero.2 hpq)
    nlinarith
  have e : x.1 + p * (2 * n + 3) - (y.1 + q * (2 * n + 3)) = (x.1 - y.1) + (p - q) * (2 * n + 3) := by ring
  rw [e]
  generalize (p - q) * (2 * (n : ℤ) + 3) = t at *
  rw [abs_eq_max_neg] at *
  omega

/-- All copies of the cube. -/
noncomputable def farCube (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) : Finset Site :=
  (Finset.univ : Finset (κ × cube n)).image fun z => farSite n z.1 z.2.1

theorem farSite_inj (n : ℕ) : Function.Injective fun z : κ × cube n => farSite n z.1 z.2.1 := by
  rintro ⟨j, x⟩ ⟨j', y⟩ h
  by_cases hj : j = j'
  · subst hj
    have h' : x.1 = y.1 := add_right_cancel (h : x.1 + _ = y.1 + _)
    rw [Subtype.ext h']
  · have h1 := farSite_ne hj x.2 y.2
    have h2 : farSite n j x.1 = farSite n j' y.1 := h
    rw [h2, sub_self, abs_zero] at h1
    omega

/-- The sites of the copies are the sites of the image. -/
noncomputable def farEquiv (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) : κ × cube n ≃ farCube κ n :=
  Equiv.ofBijective (fun z => ⟨farSite n z.1 z.2.1, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩)
    ⟨fun _ _ h => farSite_inj n (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      obtain ⟨z, -, hz⟩ := Finset.mem_image.1 hy
      exact ⟨z, Subtype.ext hz⟩⟩

theorem farEquiv_val (n : ℕ) (z : κ × cube n) : (farEquiv κ n z).1 = farSite n z.1 z.2.1 := rfl

theorem far_bond (β : ℝ) (n : ℕ) (x y : κ × cube n) :
    bondJ β (farCube κ n) (farEquiv κ n x) (farEquiv κ n y) = copyJ (bondJ β (cube n)) x y := by
  unfold bondJ copyJ
  by_cases h : x.1 = y.1
  · have hiff : Adj (farEquiv κ n x).1 (farEquiv κ n y).1 ↔ Adj x.2.1 y.2.1 := by
      rw [farEquiv_val, farEquiv_val, h]; exact farSite_adj _ _ _
    rw [ite_eq_left h]
    change _ = if Adj x.2.1 y.2.1 then β else 0
    by_cases h1 : Adj x.2.1 y.2.1
    · rw [ite_eq_left h1, ite_eq_left (hiff.2 h1)]
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (hiff.1 h2)]
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    rw [farEquiv_val, farEquiv_val] at h'
    have h1 := farSite_ne h x.2.2 y.2.2
    unfold Adj at h'
    have h2 := abs_nonneg ((farSite n x.1 x.2.1).2.1 - (farSite n y.1 y.2.1).2.1)
    have h3 := abs_nonneg ((farSite n x.1 x.2.1).2.2 - (farSite n y.1 y.2.1).2.2)
    omega

theorem far_weight (β : ℝ) (n : ℕ) (σ : Row (farCube κ n)) :
    isingWeight (copyJ (bondJ β (cube n))) 0 (pull (farEquiv κ n) σ) = boxWeight β (farCube κ n) 0 σ := by
  rw [boxWeight_eq]
  unfold isingWeight
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  congr 2
  refine Fintype.sum_equiv (farEquiv κ n) _ _ fun x => Fintype.sum_equiv (farEquiv κ n) _ _ fun y => ?_
  rw [far_bond]
  rfl

/-- The sites of the set `Q` in the copy `j`. -/
def insideN (Λ : Finset Site) (j : κ) (Q : Finset Site) : Finset (κ × Λ) := Finset.univ.filter fun x => x.1 = j ∧ x.2.1 ∈ Q

theorem mem_insideN {Λ : Finset Site} {j : κ} {Q : Finset Site} {x : κ × Λ} : x ∈ insideN Λ j Q ↔ x.1 = j ∧ x.2.1 ∈ Q := by
  simp [insideN]

theorem mem_far_cubeAt {n : ℕ} {j : κ} {z x : Site} {r : ℕ} : farSite n j x ∈ cubeAt (farSite n j z) r ↔ x ∈ cubeAt z r := by
  rw [mem_cubeAt, mem_cubeAt]
  unfold farSite
  rw [add_sub_add_right_eq_sub]

theorem far_inside_iff {n : ℕ} {j : κ} {z : Site} {r : ℕ} (h : cubeAt z r ⊆ cube n) (x : κ × cube n) :
    (farEquiv κ n x).1 ∈ cubeAt (farSite n j z) r ↔ x.1 = j ∧ x.2.1 ∈ cubeAt z r := by
  rw [farEquiv_val]
  constructor
  · intro hx
    -- the point is the image of a point of the cube in the copy `j`
    let y : Site := farSite n x.1 x.2.1 - (((Fintype.equivFin κ j).1 : ℤ) * (2 * n + 3), 0, 0)
    have hy : farSite n j y = farSite n x.1 x.2.1 := sub_add_cancel _ _
    rw [← hy, mem_far_cubeAt] at hx
    have h1 := farSite_inj n (a₁ := (j, ⟨y, h hx⟩)) (a₂ := x) hy
    rw [← h1]
    exact ⟨rfl, hx⟩
  · rintro ⟨h1, h2⟩
    rw [h1]
    exact mem_far_cubeAt.2 h2

theorem far_map_inside {n : ℕ} {j : κ} {z : Site} {r : ℕ} (h : cubeAt z r ⊆ cube n) :
    (insideN (cube n) j (cubeAt z r)).map (farEquiv κ n).toEmbedding =
      Finset.univ.filter fun x : farCube κ n => x.1 ∈ cubeAt (farSite n j z) r := by
  ext x
  obtain ⟨y, rfl⟩ := (farEquiv κ n).surjective x
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_insideN, far_inside_iff h]

/-- **The oscillation after observations for independent copies.** -/
theorem osc_copies {β : ℝ} {n D l N : ℕ} {T C : ℝ} (hlD : l ≤ D)
    (hosc : ∀ (z : Site) (Λ : Finset Site), cubeAt z D ⊆ Λ → ∀ (h : Λ → ℝ) (P : Finset Λ) (η : Row Λ),
        (∀ x : Λ, x.1 ∈ cubeAt z D → h x = 0 ∧ x ∉ P) →
        ∀ f : Row Λ → ℝ, Monotone f → (∀ σ τ : Row Λ, (∀ x : Λ, x.1 ∉ cubeAt z D → σ x = τ x) → f σ = f τ) →
          ∀ τ : Λ → ℝ, (∀ x, 0 ≤ τ x) → (∀ x : Λ, x.1 ∈ cubeAt z D → x.1 ∉ cubeAt z l → T ≤ τ x) →
            let W := pinW P η (boxWeight β Λ h)
            let inside := fun Q : Finset Site => Finset.univ.filter fun x : Λ => x.1 ∈ Q
            obsMean τ W (fun y => oscW (inside (cubeAt z l)) (tiltW y W) f) ≤
              C * ((max l l : ℕ) / (D : ℝ)) ^ N * oscW (inside (cubeAt z D)) W f)
    (j : κ) (z : Site) (hz : cubeAt z D ⊆ cube n) (P : Finset (κ × cube n)) (hP : Disjoint (insideN (cube n) j (cubeAt z D)) P)
    (η : Row (κ × cube n)) (F : Row (κ × cube n) → ℝ) (hF : Monotone F)
    (hloc : ∀ σ τ : Row (κ × cube n), (∀ x, ¬ (x.1 = j ∧ x.2.1 ∈ cubeAt z D) → σ x = τ x) → F σ = F τ)
    (τ : κ × cube n → ℝ) (hτ : ∀ x, 0 ≤ τ x) (hτ' : ∀ x, x.1 = j → x.2.1 ∈ cubeAt z D → T ≤ τ x) :
    obsMean τ (pinW P η (isingWeight (copyJ (bondJ β (cube n))) 0))
        (fun y => oscW (insideN (cube n) j (cubeAt z l)) (tiltW y (pinW P η (isingWeight (copyJ (bondJ β (cube n))) 0))) F) ≤
      C * ((max l l : ℕ) / (D : ℝ)) ^ N *
        oscW (insideN (cube n) j (cubeAt z D)) (pinW P η (isingWeight (copyJ (bondJ β (cube n))) 0)) F := by
  set E := farEquiv κ n with hE
  set W₀ := isingWeight (copyJ (κ := κ) (bondJ β (cube n))) 0 with hW₀
  have h0 : ∀ σ, 0 ≤ pinW P η W₀ σ := pinW_nonneg (fun σ => (ising_pos _ _ σ).le) P η
  have hzl : cubeAt z l ⊆ cube n := fun x hx => hz (by rw [mem_cubeAt] at *; exact cube_subset hlD hx)
  have hw : (fun σ => pinW P η W₀ (pull E σ)) = pinW (P.map E.toEmbedding) (fun x => η (E.symm x)) (boxWeight β (farCube κ n) 0) := by
    funext σ
    rw [pinW_pull]
    congr 1
    funext σ
    exact far_weight β n σ
  have hsub : cubeAt (farSite n j z) D ⊆ farCube κ n := by
    intro x hx
    have hy : farSite n j (x - (((Fintype.equivFin κ j).1 : ℤ) * (2 * n + 3), 0, 0)) = x := sub_add_cancel _ _
    rw [← hy, mem_far_cubeAt] at hx
    exact Finset.mem_image.2 ⟨(j, ⟨_, hz hx⟩), Finset.mem_univ _, hy⟩
  have key := hosc (farSite n j z) (farCube κ n) hsub 0 (P.map E.toEmbedding) (fun x => η (E.symm x))
    (fun x hx => ⟨rfl, fun hxP => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hxP
      exact Finset.disjoint_left.1 hP (mem_insideN.2 ((far_inside_iff hz y).1 hx)) hy⟩)
    (fun σ => F (pull E σ)) (fun σ σ' h => hF fun x => h (E x))
    (fun σ σ' h => hloc _ _ fun x hx => h (E x) fun hx' => hx ((far_inside_iff hz x).1 hx'))
    (fun x => τ (E.symm x)) (fun x => hτ _) (fun x hx _ => by
      obtain ⟨y, rfl⟩ := E.surjective x
      rw [Equiv.symm_apply_apply]
      have := (far_inside_iff hz y).1 hx
      exact hτ' y this.1 this.2)
  have hm : Measurable fun y : κ × cube n → ℝ => oscW (insideN (cube n) j (cubeAt z l)) (tiltW y (pinW P η W₀)) F := by
    have := continuous_osc_pin (W := pinW P η W₀) h0 (insideN (cube n) j (cubeAt z l)) ∅ (fun _ => true) F
    simp only [pinW_empty] at this
    exact this.measurable
  rw [obsMean_pull E τ _ _ hm, oscW_pull E]
  simp only [oscW_pull E (insideN (cube n) j (cubeAt z l)), tiltW_pull, hw, Equiv.apply_symm_apply]
  rw [far_map_inside hz, far_map_inside hzl]
  exact key

end

end ReadingsAux
end IsingCompleteness
