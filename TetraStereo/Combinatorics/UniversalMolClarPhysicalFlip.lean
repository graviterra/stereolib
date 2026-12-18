import TetraStereo.Combinatorics.UniversalMolClarPhysicalTransition

/-! # The unique simultaneous flip on two distinguished sites -/
namespace TetraStereo.Clar.Physical
open Finset Equiv Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] {i j : Sites I}

def xmask (i j : Sites I) : Bits I := fun k => decide (k = i ∨ k = j)

def xx (i j : Sites I) : Quantum.Word (Sites I) := fun k => if k = i ∨ k = j then X else Letter.one

def turn (i j : Sites I) (x : Bits I) : Bits I :=
  fun k => if k = i ∨ k = j then !(x k) else x k

theorem turn_twice (i j : Sites I) (x : Bits I) : turn i j (turn i j x) = x := by
  funext k
  simp only [turn]
  split <;> simp

theorem xx_flip (i j : Sites I) (x : Bits I) : flipWord (xx i j) x = turn i j x := by
  funext k
  simp only [flipWord,xx,turn]
  split <;> rfl

theorem turn_fixed (i j : Sites I) (x : Bits I) : fixed i j x (turn i j x) :=
  fun _ p q => by simp [turn,p,q]

theorem fixed_put_eq {z x : Bits I} (g : fixed i j z x) (u v : Bool) :
    put i j z u v = put i j x u v := by
  funext k
  by_cases a : k = j
  · subst k; simp [put]
  by_cases b : k = i
  · subst k; simp [put,a]
  rw [fixed_put _ _ _ _ _ _ b a,fixed_put _ _ _ _ _ _ b a,g _ b a]

theorem put_labels (h : i ≠ j) (x : Bits I) :
    put i j x (x i) (x j) = x :=
  put_recover h fun _ _ _ => rfl

theorem put_turn (h : i ≠ j) (x : Bits I) :
    put i j x (!(x i)) (!(x j)) = turn i j x := by
  have e := put_recover h (turn_fixed i j x)
  simpa only [turn,or_true,true_or,if_true] using e

theorem turn_put (h : i ≠ j) (x : Bits I) (u v : Bool) :
    turn i j (put i j x u v) = put i j x (!u) (!v) := by
  rw [←put_turn h,fixed_put_eq (fixed_put i j x u v) (!u) (!v)]
  simp only [put,Function.update_of_ne h,Function.update_self]

theorem pair_setting (i j : Sites I) (z : Bits I) :
    setting (xmask i j) z = pairBra i j z (bra true (z i)) (bra true (z j)) := by
  funext k
  by_cases a : k = i
  · subst k
    simp [setting,xmask,pairBra]
  by_cases b : k = j
  · subst k
    simp [setting,xmask,pairBra,a]
  simp [setting,xmask,pairBra,a,b]

variable [Fintype I]

theorem xmask_cost (h : i ≠ j) : flips (xmask i j) = 2 := by
  have e : (univ.filter fun k => xmask i j k = true) = ({i,j} : Finset (Sites I)) := by
    ext k
    simp [xmask]
  rw [flips,e]
  simp [h]

theorem masks {a : Bits I} (k : flips a = 2) : ∃ i j, i ≠ j ∧ a = xmask i j := by
  obtain ⟨i,j,ne,h⟩ := card_eq_two.mp k
  refine ⟨i,j,ne,?_⟩
  funext x
  have p : a x = true ↔ x = i ∨ x = j := by
    simpa only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton] using
      (show x ∈ (univ.filter fun y => a y = true) ↔ x ∈ ({i,j} : Finset (Sites I)) by rw [h])
  simp [xmask,←p]

theorem balanced_turn {v w : Bits I → ℂ} (bv : Balanced v) (bw : Balanced w)
    (h : i ≠ j) {x : Bits I} (u : v x ≠ 0) (t : w (turn i j x) ≠ 0) :
    x i ≠ x j := by
  have a := put_labels h x
  have b := put_turn h x
  rcases sections h x with s|s|s
  · obtain ⟨p,q⟩ := s v bv
    intro e
    rw [e] at a
    cases k : x j <;> rw [k] at a
    · exact u (a ▸ p)
    exact u (a ▸ q)
  · obtain ⟨_,_,p⟩ := s v bv
    obtain ⟨_,_,q⟩ := s w bw
    intro e
    rw [e] at a b
    cases k : x j
    · rw [k] at a
      exact u (a ▸ p)
    · rw [k] at b
      exact t (b ▸ q)
  · obtain ⟨_,_,p⟩ := s v bv
    obtain ⟨_,_,q⟩ := s w bw
    intro e
    rw [e] at a b
    cases k : x j
    · rw [k] at b
      exact t (b ▸ q)
    · rw [k] at a
      exact u (a ▸ p)

assert_kernel_only turn_twice
assert_kernel_only turn_put
assert_kernel_only pair_setting
assert_kernel_only xmask_cost
assert_kernel_only masks
assert_kernel_only balanced_turn
end
end TetraStereo.Clar.Physical
