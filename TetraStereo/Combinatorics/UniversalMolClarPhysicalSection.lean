import TetraStereo.Combinatorics.UniversalMolClarPhysicalCoherence

/-! # Two arbitrary local bras with computational spectators -/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product Function
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] {i j : Sites I}

def put (i j : Sites I) (z : Bits I) (u v : Bool) : Bits I := update (update z i u) j v

def fixed (i j : Sites I) (z x : Bits I) := ∀ k, k ≠ i → k ≠ j → x k = z k

def pairBra (i j : Sites I) (z : Bits I) (a b : Bra) : Row (Sites I) :=
  fun k => if k = i then a else if k = j then b else bra false (z k)

theorem fixed_put (i j : Sites I) (z : Bits I) (u v : Bool) :
    fixed i j z (put i j z u v) :=
  fun _ p q => by rw [put,update_of_ne q,update_of_ne p]

theorem put_recover (h : i ≠ j) {z x : Bits I} (e : fixed i j z x) :
    put i j z (x i) (x j) = x := by
  funext k
  by_cases p : k = j
  · subst k
    rw [put,update_self]
  by_cases q : k = i
  · subst k
    rw [put,update_of_ne h,update_self]
  rw [fixed_put _ _ _ _ _ _ q p,e _ q p]

variable [Fintype I]

theorem pair_entry (h : i ≠ j) (z : Bits I) (a b : Bra) (x : Bits I) :
    (∏ k, pairBra i j z a b k (x k)) =
      if fixed i j z x then a (x i) * b (x j) else 0 := by
  split
  next t =>
    rw [←prod_subset (subset_univ ({i,j} : Finset (Sites I)))]
    · rw [prod_insert (by simp [h]),prod_singleton]
      simp [pairBra,h.symm]
    intro k _ m
    simp only [mem_insert,mem_singleton,not_or] at m
    simp [pairBra,m.1,m.2,bra,t k m.1 m.2]
  next t =>
    unfold fixed at t
    push Not at t
    obtain ⟨k,u,v,n⟩ := t
    exact prod_eq_zero (mem_univ k) (by simp [pairBra,u,v,bra,n])

theorem dot_pair (h : i ≠ j) (z : Bits I) (a b : Bra) (v : Bits I → ℂ) :
    Product.dot (pairBra i j z a b) v =
      ∑ u : Bool, ∑ w : Bool, a u * b w * v (put i j z u w) := by
  have d : Product.dot (pairBra i j z a b) v =
      ∑ x : Bits I, (∏ k, pairBra i j z a b k (x k)) * v x := by
    unfold Product.dot
    congr 2
    exact Subsingleton.elim _ _
  rw [d]
  simp only [pair_entry h,ite_mul,zero_mul,←sum_filter]
  let g := fun s : Bool × Bool => a s.1 * b s.2 * v (put i j z s.1 s.2)
  have k : (∑ s, g s) = ∑ u : Bool, ∑ w : Bool, a u * b w * v (put i j z u w) :=
    Fintype.sum_prod_type g
  rw [←k]
  symm
  refine sum_bij (fun (s : Bool × Bool) _ => put i j z s.1 s.2)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,fixed_put _ _ _ _ _⟩) ?_ ?_ ?_
  · intro s _ t _ e
    exact Prod.ext (by simpa [put,h] using congrFun e i) (by simpa [put] using congrFun e j)
  · intro x hx
    exact ⟨(x i,x j),mem_univ _,put_recover h (mem_filter.mp hx).2⟩
  · intro s _
    simp [g,put,h]

theorem four_terms (h : i ≠ j) (z : Bits I) (a b : Bra) (v : Bits I → ℂ) :
    Product.dot (pairBra i j z a b) v =
      a false*b false*v (put i j z false false) +
      a false*b true*v (put i j z false true) +
      a true*b false*v (put i j z true false) +
      a true*b true*v (put i j z true true) := by
  rw [dot_pair h]
  simp only [Fintype.sum_bool]
  ring

assert_kernel_only pair_entry
assert_kernel_only dot_pair
assert_kernel_only four_terms
end
end TetraStereo.Clar.Physical
