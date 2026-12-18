import TetraStereo.Combinatorics.UniversalMolClarPhysicalProjection
import TetraStereo.Combinatorics.UniversalMolClarPhysicalAmend

/-! # Every two-X atom has zero or the same absolute contrast

The sites can be anywhere on the graph and the computational
spectators can have arbitrary labels. Thus even the choice of
a less rare spectator label cannot improve the single-atom gap.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

theorem real_bra (a o : Bool) : RealVec (bra a o) := by
  intro b
  unfold bra
  split_ifs <;> simp

theorem x_cross (o : Bool) :
    bra true o false * bra true o true = 1/2 ∨ bra true o false * bra true o true = -(1/2) := by
  cases o <;> norm_num [bra,Dimer.d_sq]

theorem scaled_ternary {a b z d : ℂ} (u : Ternary d z)
    (p : a = 1/2 ∨ a = -(1/2)) (q : b = 1/2 ∨ b = -(1/2)) : Ternary (d/4) (a*b*z) := by
  rcases u with rfl|rfl|rfl <;> rcases p with rfl|rfl <;> rcases q with rfl|rfl <;>
    unfold Ternary <;> first | left; ring1 | right; left; ring1 | right; right; ring1

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem two_sites {a : Bits I} (e : flips a = 2) (z : Bits I) :
    ∃ i j, i ≠ j ∧ setting a z = pairBra i j z (bra true (z i)) (bra true (z j)) := by
  obtain ⟨i,j,ne,h⟩ := card_eq_two.mp e
  have mask (k) : a k = true ↔ k = i ∨ k = j := by
    simpa only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton] using
      (show k ∈ (univ.filter fun k => a k = true) ↔ k ∈ ({i,j} : Finset (Sites I)) by rw [h])
  refine ⟨i,j,ne,?_⟩
  funext k
  by_cases u : k = i
  · subst k
    simp [setting,pairBra,(mask i).mpr (.inl rfl)]
  by_cases v : k = j
  · subst k
    simp [setting,pairBra,(mask j).mpr (.inr rfl),ne.symm]
  have p : a k = false := by simpa using (mt (mask k).mp (not_or.mpr ⟨u,v⟩))
  simp [setting,pairBra,u,v,p]

variable {E : I → I → Prop} {P Q R S : Matching.Drawing E}

theorem collision.atom (f : collision P Q R S) {a : Bits I} (k : flips a ≤ 2) (z : Bits I) :
    Ternary (1/2^(Fintype.card I+2)) (gap (vector (state P Q R S)) (vector (state R S P Q)) a z) := by
  by_cases low : flips a ≤ 1
  · have g : collision R S P Q := Eq.symm f
    have o := (one (drawn_state ..) f.unit (drawn_state ..) g.unit).mpr f.same
    exact Or.inl (sub_eq_zero.mpr (o a low z))
  obtain ⟨i,j,n,e⟩ := two_sites (a := a) (by omega) z
  rw [gap,e]
  change Ternary _ (pairGap _ _ i j z _ _)
  rw [f.pair_gap n z (real_bra _ _) (real_bra _ _)]
  have p : (1:ℂ)/2^(Fintype.card I+2) = ((2:ℂ)^Fintype.card I)⁻¹/4 := by
    rw [pow_add,div_eq_mul_inv,mul_inv]
    ring
  rw [p]
  exact scaled_ternary (f.coherence_value _ _) (x_cross _) (x_cross _)

theorem collision.attained (h : collision P Q R S) (ne : duo P Q ≠ duo R S) :
    ∃ a z, flips a = 2 ∧
      gap (vector (state P Q R S)) (vector (state R S P Q)) a z = 1/2^(Fintype.card I+2) := by
  obtain ⟨i,j,_,_,u⟩ := h.separates ne
  exact ⟨edgeAxes i j,edgeBits i j false true,edge_flips i j,u false true⟩

assert_kernel_only collision.atom
assert_kernel_only collision.attained
end
end TetraStereo.Clar.Physical
