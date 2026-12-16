import TetraStereo.Combinatorics.FourRiseSwitch
import Mathlib.Tactic.LinearCombination

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

namespace Chart
variable {r n : ℕ} (C : Chart r n)

def Tri {p : ℕ} (x : ZMod p) := x = 0 ∨ x = 1 ∨ x = -1
theorem neg_tri {p : ℕ} {x : ZMod p} (h : Tri x) : Tri (-x) := by
  rcases h with h|h|h <;> simp [Tri,h]

theorem no_end (i : Fin r) {x y : ZMod (C.p i)} (a : Tri x) (b : Tri y)
    (u : x ≠ 1) (v : y ≠ 1) (e : x+y = 1+1) : False := by
  have h2 : (2:ZMod (C.p i)) ≠ 0 := by
    simpa only [Nat.cast_two] using C.small_nonzero i 2 (by decide) (by decide)
  have h3 : (3:ZMod (C.p i)) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using C.small_nonzero i 3 (by decide) (by decide)
  have h4 : (4:ZMod (C.p i)) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using C.small_nonzero i 4 (by decide) (by decide)
  rcases a with rfl|a|rfl <;> rcases b with rfl|b|rfl <;> try contradiction
  · apply h2;linear_combination -e
  · apply h3;linear_combination -e
  · apply h3;linear_combination -e
  · apply h4;linear_combination -e

theorem center (i : Fin r) (a d : ZMod (C.p i)) (hd : d ≠ 0)
    (t : Tri a) (x : Tri (a+d)) (y : Tri (a-d)) : a = 0 := by
  rcases t with h|h|h
  · exact h
  · subst a
    exact (C.no_end i x y (by simpa using hd) (by simpa using hd) (by ring)).elim
  subst a
  apply False.elim
  refine C.no_end i (neg_tri x) (neg_tri y) ?_ ?_ (by ring)
  · intro bad;apply hd;linear_combination -bad
  intro bad;apply hd;linear_combination bad

theorem tri {x : ZMod n} (h : C.word true x = true) (i : Fin r) : Tri (C.π i x) := by
  obtain ⟨j,b,rfl⟩ := (C.mem _ _).mp h
  rw [coord,rowVec]
  have s (v) : Tri (C.signAt i v) := by cases v <;> simp [Tri,signAt]
  split
  · apply s
  split
  · apply s
  exact Or.inl rfl

def probe (i : Fin r) := C.site false i true

theorem pin (a : ZMod n) (d : (ZMod n)ˣ)
    (h : ∀ i, C.word true (a + C.probe i*d.val) = true) : a = 0 := by
  apply C.inj
  intro i
  rw [map_zero]
  have t (j) := C.tri (h j) i
  simp only [map_add,map_mul,probe] at t
  have nz : C.π i d.val ≠ 0 := by
    intro e
    have u := congrArg (C.π i) d.val_inv
    rw [map_mul,map_one,e,zero_mul] at u
    exact C.one_ne i u.symm
  obtain ⟨j,hj⟩ := C.prev i
  have p : C.π i (C.site false j true) = -1 := by
    rw [coord,rowVec,if_neg (by rw [← hj];exact C.next_ne _),if_pos hj.symm];rfl
  let l := C.next i
  have off : C.π i (C.site false l true) = 0 := by
    rw [coord,rowVec,if_neg (C.next_ne i).symm,if_neg (C.next_two i).symm]
  apply C.center i _ _ nz
  · simpa only [off,zero_mul,add_zero] using t l
  · simpa only [at_self,signAt,if_true,one_mul] using t i
  simpa only [p,neg_one_mul,sub_eq_add_neg] using t j

assert_kernel_only pin

end Chart

end Rise

end
end TetraStereo.Four
