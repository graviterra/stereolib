import CyclicOximeCorrelation

namespace CyclicOximeCorrelation
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingCyclicOxime

/-- An injective change of names changes the absolute inversion parities
of two permutations of the same list by the same amount, in any length. -/
private theorem relabel_count (f : Nat → Nat) (inj : Function.Injective f)
    {xs ys : List Nat} (perm : xs.Perm ys) :
    (inversionCount xs + inversionCount (xs.map f)) % 2 =
      (inversionCount ys + inversionCount (ys.map f)) % 2 := by
  induction perm with
  | nil => rfl
  | cons x h ih =>
    simp only [List.map_cons,inversionCount]
    have a := (h.filter (fun y => decide (y < x))).length_eq
    have b := ((h.map f).filter (fun y => decide (y < f x))).length_eq
    omega
  | swap a b xs =>
    by_cases eqn : a = b
    · subst b; rfl
    have ne : f a ≠ f b := fun e => eqn (inj e)
    rcases lt_or_gt_of_ne eqn with ha | ha <;> rcases lt_or_gt_of_ne ne with hb | hb <;>
      simp [List.map_cons,inversionCount,ha,hb,
        Nat.not_lt_of_ge (Nat.le_of_lt ha),Nat.not_lt_of_ge (Nat.le_of_lt hb)] <;> omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem relative_parity_relabel (f : Nat → Nat) (inj : Function.Injective f)
    {xs ys : List Nat} (perm : xs.Perm ys) :
    (permutationIsEven (xs.map f) == permutationIsEven (ys.map f)) =
      (permutationIsEven xs == permutationIsEven ys) := by
  have h := relabel_count f inj perm
  unfold permutationIsEven
  generalize inversionCount xs = a at *
  generalize inversionCount ys = b at *
  generalize inversionCount (xs.map f) = c at *
  generalize inversionCount (ys.map f) = d at *
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> by_cases hc : c % 2 = 0 <;>
    by_cases hd : d % 2 = 0 <;> simp [ha,hb,hc,hd] <;> omega

def relabelOrders (f : Nat → Nat) (o : Orders) : Orders :=
  ⟨o.firstAux.map f,o.secondAux.map f,o.besideFirst.map f,o.besideSecond.map f⟩

/-- Absolute parity may flip under renumbering. The two-face prediction,
including the equal-auxiliary refusal, is invariant under a common relabeling
of the four physical rankings returned by the public graph reader. -/
theorem relabel_coupling {m i j fr} (read : frame? m i j = some fr)
    (f : Nat → Nat) (inj : Function.Injective f) :
    coupling? (relabelOrders f fr.orders) = coupling? fr.orders := by
  have ph := raw_physical read
  have a := relative_parity_relabel f inj (ph.first.trans ph.second.symm)
  have b := relative_parity_relabel f inj (ph.first.trans ph.besideFirst.symm)
  have c := relative_parity_relabel f inj (ph.first.trans ph.besideSecond.symm)
  simp only [coupling?,relabelOrders,bne,a,b,c]

end CyclicOximeCorrelation
assert_kernel_only CyclicOximeCorrelation.relative_parity_relabel
assert_kernel_only CyclicOximeCorrelation.relabel_coupling
