import TetraStereo.KernelOnly
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic

/-!
# Nonedges detecting a nontrivial site permutation

At each moved site, at most one other endpoint can map to that site.
Two nonbonded partners therefore suffice to find a chord whose image
avoids the endpoint to be displaced.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex

variable {I : Type} {bond : I → I → Prop}

def Rich (bond : I → I → Prop) : Prop :=
  ∀ i : I, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ ¬ bond i j ∧ ¬ bond i k

theorem rich_of_two [Fintype I] (hn : 5 ≤ Fintype.card I)
    (two : ∀ i, ∃ a b, ∀ j, bond i j → j = a ∨ j = b) : Rich bond := by
  classical
  intro i
  obtain ⟨a,b,h⟩ := two i
  have size : 1 < (Finset.univ \ ({i,a,b} : Finset I)).card := by
    rw [Finset.card_univ_diff]
    have small : ({i,a,b} : Finset I).card ≤ 3 := Finset.card_le_three
    omega
  obtain ⟨j,k,hj,hk,jk⟩ := Finset.one_lt_card_iff.mp size
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at hj hk
  exact ⟨j,k,fun e => hj.2 (.inl e),fun e => hk.2 (.inl e),jk,
    fun e => hj.2 (.inr (h j e)),fun e => hk.2 (.inr (h k e))⟩

def cycle {n : ℕ} (i j : ZMod n) := j = i - 1 ∨ j = i + 1

theorem rich_cycle {n : ℕ} [NeZero n] (hn : 5 ≤ n) : Rich (cycle (n := n)) :=
  rich_of_two (by rwa [ZMod.card]) (fun i => ⟨i - 1,i + 1,fun _ h => h⟩)

theorem moves_endpoint (rich : Rich bond) (g : Equiv.Perm I) (ne : g ≠ 1) :
    ∃ i j, i ≠ j ∧ ¬ bond i j ∧ g i ≠ i ∧ g j ≠ i := by
  obtain ⟨i,hi⟩ : ∃ i, g i ≠ i := not_forall.mp (fun h => ne (Equiv.ext h))
  obtain ⟨j,k,ji,ki,jk,x,y⟩ := rich i
  by_cases e : g j = i
  · exact ⟨i,k,ki.symm,y,hi,fun f => jk (g.injective (e.trans f.symm))⟩
  · exact ⟨i,j,ji.symm,x,hi,e⟩

theorem moves_chord (rich : Rich bond) (g : Equiv.Perm I) (ne : g ≠ 1) :
    ∃ i j, i ≠ j ∧ ¬ bond i j ∧ ¬ ((g i = i ∧ g j = j) ∨ (g i = j ∧ g j = i)) := by
  obtain ⟨i,j,ij,b,hi,hj⟩ := moves_endpoint rich g ne
  exact ⟨i,j,ij,b,fun h => h.elim (fun e => hi e.1) (fun e => hj e.2)⟩

assert_kernel_only rich_of_two
assert_kernel_only rich_cycle
assert_kernel_only moves_endpoint
assert_kernel_only moves_chord

end TetraStereo.Combinatorics.RingBoundary.Flex
