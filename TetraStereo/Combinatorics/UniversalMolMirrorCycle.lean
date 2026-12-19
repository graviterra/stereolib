import TetraStereo.Combinatorics.UniversalMolMirrorRegister

/-!
# An adjacency test recovers the dihedral symmetry condition

The registration algorithm deals only in pairs of atoms. On a carbon
cycle a single implication on successive positions recovers exactly all
changes of cyclic origin and direction. No starting atom is distinguished.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror
open MolIdeal HexagonStrip Fin.NatCast

variable {n : ℕ} [NeZero n]

def cycle (i j x y : Fin n) : Bool := decide (i+1 = j → x+1 = y ∨ y+1 = x)

theorem cycle_refl (i j : Fin n) : cycle i j i j = true :=
  decide_eq_true (fun e => Or.inl e)

private theorem step_cast (k : ℕ) : ((↑(k+1) : Fin n)) = (k : Fin n)+1 := by
  apply Fin.ext
  exact Nat.add_mod ..

private theorem forward (σ : Fin n → Fin n) (inj : Function.Injective σ)
    (path : ∀ i, σ i+1 = σ (i+1) ∨ σ (i+1)+1 = σ i) (start : σ 0+1 = σ 1) :
    ∀ i, σ i = σ 0 + i := by
  have go (k : ℕ) : σ k = σ 0 + (k : Fin n) ∧ σ k+1 = σ ((k:Fin n)+1) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [step_cast]
      constructor
      · rw [← ih.2,ih.1,add_assoc]
      rcases path ((k:Fin n)+1) with h|h
      · exact h
      have s : σ ((k:Fin n)+1+1) = σ k := add_right_cancel (h.trans ih.2.symm)
      have z : (1 : Fin n)+1 = 0 := by
        have sub := inj s
        rw [add_assoc] at sub
        exact add_left_cancel (sub.trans (add_zero _).symm)
      rw [s,← ih.2,add_assoc,z,add_zero]
  exact fun i => by simpa using (go i.val).1

theorem cycle_maps (σ : Equiv.Perm (Fin n)) (h : ∀ i j, cycle i j (σ i) (σ j) = true) :
    (∀ i, σ i = σ 0 + i) ∨ (∀ i, σ i = σ 0 - i) := by
  have path (i) : σ i+1 = σ (i+1) ∨ σ (i+1)+1 = σ i :=
    of_decide_eq_true (h i (i+1)) rfl
  have rev {x y : Fin n} (e : x+1 = y) : -y+1 = -x := by rw [← e,neg_add,neg_add_cancel_right]
  rcases path 0 with a|b
  · exact .inl (forward σ σ.injective path (by simpa using a))
  right
  have t := forward (fun i => -σ i) (fun i j e => σ.injective (neg_injective e))
    (fun i => (path i).symm.imp rev rev) (by simpa using rev b)
  intro i
  exact neg_injective (by simpa [sub_eq_add_neg,add_comm] using t i)

theorem cycle_iff (f : Fin n → V) :
    Symmetric cycle f ↔
      ∃ a : Fin n, ∃ rev : Bool, ∃ g, Michel.improper g ∧
        ∀ i, g (f i) = f (if rev then a-i else a+i) := by
  constructor
  · rintro ⟨σ,h,g,d,e⟩
    rcases cycle_maps σ h with a|b
    · exact ⟨_,false,g,d,fun i => (e i).trans (congrArg f (a i))⟩
    exact ⟨_,true,g,d,fun i => (e i).trans (congrArg f (b i))⟩
  rintro ⟨a,rev,g,d,e⟩
  cases rev
  · refine ⟨Equiv.addLeft a,?_,g,d,e⟩
    intro i j
    simp only [cycle,decide_eq_true_eq,Equiv.coe_addLeft]
    rintro rfl
    exact .inl (add_assoc ..)
  let σ : Equiv.Perm (Fin n) := ⟨fun i => a-i,fun i => a-i,
    fun i => sub_sub_cancel a i,fun i => sub_sub_cancel a i⟩
  refine ⟨σ,?_,g,d,e⟩
  intro i j
  apply decide_eq_true
  rintro rfl
  right
  change a-(i+1)+1 = a-i
  rw [← sub_sub,sub_add_cancel]

assert_kernel_only cycle_maps
assert_kernel_only cycle_iff
end TetraStereo.Combinatorics.UniversalStereo.MolMirror
