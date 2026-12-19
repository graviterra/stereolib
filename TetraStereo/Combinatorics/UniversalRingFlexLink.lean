import TetraStereo.Combinatorics.UniversalRingFlexCycle

/-!
# Connected linkages of degree two

The two neighbours specify a local hinge. Connectivity transports
flexibility around the entire linkage. The five-site bound enters when
one needs two nonneighbours as well as the two neighbours.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex

variable {I : Type}

structure Link (bond : I → I → Prop) : Prop where
  symm : ∀ {i j}, bond i j → bond j i
  two : ∀ i, ∃ a b, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧ ∀ j, (bond i j ↔ j = a ∨ j = b)
  connected : ∀ P : I → Prop, (∃ i, P i) → (∀ i j, P i → bond i j → P j) → ∀ i, P i

theorem Link.rich {bond : I → I → Prop} [Fintype I] (h : Link bond)
    (hn : 5 ≤ Fintype.card I) : Rich bond := by
  apply rich_of_two hn
  intro i
  obtain ⟨a,b,_,_,_,pair⟩ := h.two i
  exact ⟨a,b,fun j => (pair j).mp⟩

theorem cycle_link_of_three {n : ℕ} [NeZero n] (hn : 3 ≤ n) : Link (cycle (n := n)) where
  symm := by
    rintro i j (rfl | rfl)
    · exact Or.inr (sub_add_cancel i 1).symm
    · exact Or.inl (add_sub_cancel_right i 1).symm
  two := by
    intro i
    have nz (k : ℕ) (lo : 0 < k) (hi : k < n) : (k : ZMod n) ≠ 0 := by
      intro h
      exact (Nat.not_le_of_lt hi) (Nat.le_of_dvd lo ((ZMod.natCast_eq_zero_iff k n).mp h))
    have one : (1 : ZMod n) ≠ 0 := by simpa using nz 1 (by decide) (by omega)
    have two : (1 : ZMod n) + 1 ≠ 0 := by
      simpa [one_add_one_eq_two] using nz 2 (by decide) (by omega)
    refine ⟨i-1,i+1,?_,?_,?_,fun _ => Iff.rfl⟩
    · intro e
      exact one (add_left_cancel (show i + 1 = i + 0 by rw [add_zero]; exact eq_sub_iff_add_eq.mp e))
    · intro e
      exact one (add_left_cancel (show i + 1 = i + 0 by rw [add_zero,e.symm]))
    intro e
    apply two
    exact add_left_cancel (show i + (1+1) = i + 0 by rw [← add_assoc,add_zero,← e,sub_add_cancel])
  connected := by
    rintro P ⟨i,hi⟩ step j
    have walk (k : ℕ) : P (i + (k : ZMod n)) := by
      induction k with
      | zero => simpa using hi
      | succ k prev =>
        rw [Nat.cast_succ,← add_assoc]
        exact step _ _ prev (Or.inr rfl)
    simpa only [ZMod.natCast_zmod_val,add_sub_cancel] using walk (j-i).val

theorem cycle_link {n : ℕ} [NeZero n] (hn : 5 ≤ n) : Link (cycle (n := n)) :=
  cycle_link_of_three (by omega)

assert_kernel_only Link.rich
assert_kernel_only cycle_link_of_three
assert_kernel_only cycle_link

end TetraStereo.Combinatorics.RingBoundary.Flex
