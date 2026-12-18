import TetraStereo.Combinatorics.UniversalMolClarTorCostLimits
import TetraStereo.Combinatorics.UniversalMolClarLoopStarPatch

/-! # A two-spin diagonal logical probe

The residual must violate at least one of the opposite-bit
constraints of the drawing P. The corresponding Z pair gives
distinct diagonal entries and uses no off-axis spins.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

def contact (i : Circle.Site) : Probe := both (.inl (Circle.pStar i)) (.inr i) Z

def equalBits (i : Circle.Site) (x : Circle.State) := x (.inl (Circle.pStar i)) = x (.inr i)

theorem contact_z (i : Circle.Site) : ZWord (contact i) := by
  intro j
  unfold contact both
  split <;> simp

theorem contact_flips (i : Circle.Site) : other Z (contact i) = 0 := by
  apply card_eq_zero.mpr
  ext j
  have g := contact_z i j
  rcases g with e|e <;> simp [e]

theorem contact_value (i : Circle.Site) (x : Circle.State) :
    matrix (contact i) x x = if equalBits i x then 1 else -1 := by
  rw [contact,pair_entry (by simp)]
  simp only [imp_true_iff,ite_true,equalBits]
  split
  next e => rw [e];cases x (.inr i) <;> simp [entry,sign]
  next n =>
    cases l : x (.inl (Circle.pStar i)) <;> cases r : x (.inr i) <;> simp_all [entry,sign]

theorem contact_mass (i : Circle.Site) (s : Bool) :
    1 + (cell (contact i) s s).re =
      ∑ x, if equalBits i x then 2 * Complex.normSq (localKet s x) else 0 := by
  have a (x : Circle.State) : (∑ y, conj (localKet s x) * localKet s y * matrix (contact i) x y) =
      (Complex.normSq (localKet s x) : ℂ) * matrix (contact i) x x := by
    rw [sum_eq_single_of_mem x (mem_univ _),Complex.normSq_eq_conj_mul_self]
    intro y _ ne
    rw [diagonal_matrix (contact_z i) x y ne.symm,mul_zero]
  rw [cell,pull,form,← local_norm s,Complex.re_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [a,contact_value]
  split <;> simp
  ring

theorem equal_forbidden (i : Circle.Site) (x : Circle.State) (e : equalBits i x) :
    localKet false x = 0 := by
  change Bonds.bond Circle.pStar x = 0
  apply Star.bond_off
  intro h
  have b := h.at_site i
  rw [show x (.inl (Circle.pStar i)) = x (.inr i) from e] at b
  cases g : x (.inr i) <;> simp [g] at b

theorem witness_equal (x : Circle.State) (n : localKet true x ≠ 0) :
    ∃ i, equalBits i x := by
  by_contra! a
  have p : Star.accepts Circle.pStar x := by
    intro i
    change x (.inl (Circle.pStar i)) = !(x (.inr i))
    have b : x (.inl (Circle.pStar i)) ≠ x (.inr i) := a i
    cases l : x (.inl (Circle.pStar i)) <;> cases r : x (.inr i) <;> simp_all
  have z : localKet false x = 0 :=
    (mul_eq_zero.mp (local_disjoint (show false ≠ true by decide) x)).resolve_right n
  exact Star.bond_ne p z

theorem selected_pos {U : Type*} [Fintype U] (f : U → ℂ) (q : U → Prop) [DecidablePred q]
    {x : U} (n : f x ≠ 0) (e : q x) :
    0 < ∑ y, if q y then 2 * Complex.normSq (f y) else 0 := by
  apply sum_pos'
  · intro y _
    split
    · exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
    exact le_rfl
  refine ⟨x,mem_univ x,?_⟩
  rw [if_pos e]
  exact mul_pos (by norm_num) (Complex.normSq_pos.mpr n)

theorem contact_exists :
    ∃ i, cell (contact i) false false ≠ cell (contact i) true true := by
  obtain ⟨x,n⟩ := local_point true
  obtain ⟨i,e⟩ := witness_equal x n
  have zero : 1 + (cell (contact i) false false).re = 0 := by
    rw [contact_mass]
    apply sum_eq_zero
    intro y _
    split
    next a => simp [equal_forbidden i y a]
    rfl
  have pos : 0 < 1 + (cell (contact i) true true).re := by
    rw [contact_mass]
    exact selected_pos (localKet true) (equalBits i) n e
  refine ⟨i,fun d => ?_⟩
  rw [d] at zero
  exact pos.ne zero.symm

assert_kernel_only contact_mass
assert_kernel_only contact_exists
end
end TetraStereo.Clar.TorCost
