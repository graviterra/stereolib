import TetraStereo.Combinatorics.UniversalRingFlexNormal
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Abel

/-!
# The concrete dihedral action on cycle sites

The two images of one directed edge determine the acting group element.
The normal form for adjacency-preserving permutations then shows that
the action covers all of them.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex
open DihedralGroup Finset

private def onSites {n : ℕ} : DihedralGroup n → Equiv.Perm (ZMod n)
  | r k => Equiv.addRight k
  | sr k => (Equiv.addRight k).trans (Equiv.neg _)

private theorem onSites_r {n : ℕ} (k i : ZMod n) : onSites (r k) i = i+k := rfl
private theorem onSites_sr {n : ℕ} (k i : ZMod n) : onSites (sr k) i = -(i+k) := rfl

def act (n : ℕ) : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun := onSites
  map_one' := Equiv.ext fun i => show i + 0 = i from add_zero _
  map_mul' := by
    rintro (a|a) (b|b) <;> apply Equiv.ext <;> intro i <;>
      simp only [r_mul_r,r_mul_sr,sr_mul_r,sr_mul_sr,Equiv.Perm.mul_apply,onSites_r,onSites_sr] <;>
      abel

@[simp] theorem act_r {n : ℕ} (k i : ZMod n) : act n (r k) i = i+k := rfl
@[simp] theorem act_sr {n : ℕ} (k i : ZMod n) : act n (sr k) i = -(i+k) := rfl

private theorem act_step {n : ℕ} (g : DihedralGroup n) (i j : ZMod n)
    (a : cycle i j) : cycle (act n g i) (act n g j) := by
  rcases g with k | k <;> rcases a with rfl | rfl
  · left; simp only [act_r]; abel
  · right; simp only [act_r]; abel
  · right; simp only [act_sr]; abel
  · left; simp only [act_sr]; abel

theorem act_adj {n : ℕ} [NeZero n] (g : DihedralGroup n) (i j : ZMod n) :
    cycle (act n g i) (act n g j) ↔ cycle i j := by
  refine ⟨fun h => ?_,act_step g i j⟩
  simpa using act_step g⁻¹ _ _ h

theorem edge_free {n : ℕ} [NeZero n] (hn : 5 ≤ n) (x y : DihedralGroup n)
    (e0 : act n x 0 = act n y 0) (e1 : act n x 1 = act n y 1) : x = y := by
  have different : (1 : ZMod n) ≠ -1 := by
    intro e
    have z : (1 : ZMod n) + 1 = 0 := (congrArg (· + 1) e).trans (neg_add_cancel _)
    have dvd := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa [one_add_one_eq_two] using z)
    exact (by omega : ¬n ≤ 2) (Nat.le_of_dvd (by decide) dvd)
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [act_r,act_sr,zero_add,neg_inj] at e0 e1
  · exact congrArg r e0
  · rw [e0,neg_add] at e1
    exact (different (add_right_cancel e1)).elim
  · rw [← e0,neg_add] at e1
    exact (different (add_right_cancel e1.symm)).elim
  exact congrArg sr e0

theorem act_onto {n : ℕ} [NeZero n] (hn : 5 ≤ n) (g : Equiv.Perm (ZMod n))
    (a : ∀ i j, cycle i j → cycle (g i) (g j)) : ∃ x, act n x = g := by
  classical
  obtain ⟨u,v,form⟩ := cycle_form hn
  let T := univ.image (act n)
  let R := (range n).image (fun j => u^j) ∪ (range n).image (fun j => v * u^j)
  have cover (p : Equiv.Perm (ZMod n)) (h : ∀ i j, cycle i j → cycle (p i) (p j)) :
      p ∈ R := by
    obtain ⟨j,hj,e|e⟩ := form p h
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨j,mem_range.mpr hj,e.symm⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨j,mem_range.mpr hj,e.symm⟩))
  have inc : T ⊆ R := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact cover _ (fun i j => (act_adj x i j).mpr)
  have inj : Function.Injective (act n) :=
    fun x y e => edge_free hn x y (Equiv.congr_fun e 0) (Equiv.congr_fun e 1)
  have count : R.card ≤ T.card := by
    unfold T R
    rw [card_image_of_injective _ inj,card_univ,DihedralGroup.card,two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (card_range n).le) (card_image_le.trans (card_range n).le))
  have mem : g ∈ T := by rw [eq_of_subset_of_card_le inc count]; exact cover g a
  obtain ⟨x,_,e⟩ := mem_image.mp mem
  exact ⟨x,e⟩

assert_kernel_only act_r
assert_kernel_only act_sr
assert_kernel_only act_adj
assert_kernel_only edge_free
assert_kernel_only act_onto

end TetraStereo.Combinatorics.RingBoundary.Flex
