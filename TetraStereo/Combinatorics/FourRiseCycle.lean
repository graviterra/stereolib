import TetraStereo.Combinatorics.FourRiseChart

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Rise

namespace Chart
variable {r n : ℕ} (C : Chart r n)

def start : Fin r := ⟨0,by have := C.many;omega⟩
def last : Fin r := ⟨r-1,by have := C.many;omega⟩
def next (i : Fin r) : Fin r :=
  if h : i.val+1 < r then ⟨i.val+1,h⟩ else C.start

theorem next_val (i : Fin r) : (C.next i).val = if i.val+1 < r then i.val+1 else 0 := by
  unfold next; split <;> rfl

theorem last_val (i : Fin r) : i = C.last ↔ i.val+1 = r := by
  rw [Fin.ext_iff,last]
  simp only
  omega

theorem next_ne (i : Fin r) : C.next i ≠ i := by
  have := C.many
  rw [Ne,Fin.ext_iff,next_val];split <;> omega

theorem next_two (i : Fin r) : C.next (C.next i) ≠ i := by
  have := C.many
  rw [Ne,Fin.ext_iff,next_val,next_val]
  split_ifs <;> omega

theorem prev (i : Fin r) : ∃ j, C.next j = i := by
  have := C.many
  by_cases e : i.val = 0
  · refine ⟨C.last,?_⟩
    rw [Fin.ext_iff,next_val,last];simp only; split <;> omega
  refine ⟨⟨i.val-1,by omega⟩,?_⟩
  rw [Fin.ext_iff,next_val];simp only;split <;> omega

theorem small_nonzero (i : Fin r) (j : ℕ) (l : 0 < j) (h : j ≤ 4) :
    (j : ZMod (C.p i)) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro d
  have := C.large i
  have := Nat.le_of_dvd l d
  omega

theorem one_ne (i : Fin r) : (1 : ZMod (C.p i)) ≠ 0 := by
  simpa only [Nat.cast_one] using C.small_nonzero i 1 (by decide) (by decide)

theorem signs (i : Fin r) : (1 : ZMod (C.p i)) ≠ -1 := by
  have h := C.small_nonzero i 2 (by decide) (by decide)
  intro e
  apply h
  rw [Nat.cast_two,one_add_one_eq_two.symm,← eq_neg_iff_add_eq_zero]
  exact e

def block (i : Fin r) (x : ZMod n) :=
  ∀ j, C.π j x ≠ 0 ↔ j = i ∨ j = C.next i

theorem disjoint {i j : Fin r} {x : ZMod n} (a : C.block i x) (b : C.block j x) : i = j := by
  have h := (b i).mp ((a i).mpr (Or.inl rfl))
  have t := (a j).mp ((b j).mpr (Or.inl rfl))
  rcases h with e|e
  · exact e
  rcases t with g|g
  · exact g.symm
  exact (C.next_two i (by rw [← g,← e])).elim

theorem block_mul (i : Fin r) (x : ZMod n) (d : (ZMod n)ˣ) :
    C.block i (x*d.val) ↔ C.block i x := by
  have e (j : Fin r) : C.π j (x*d.val) = 0 ↔ C.π j x = 0 := by
    rw [map_mul]
    exact (d.isUnit.map (C.π j)).mul_left_eq_zero
  simp only [block,Ne,e]

open Classical in
def color (x : ZMod n) : Fin r :=
  if h : ∃ i, C.block i x then h.choose else C.start

theorem class_of {x : ZMod n} {i : Fin r} (h : C.block i x) : C.color x = i := by
  have a : ∃ j, C.block j x := ⟨i,h⟩
  rw [color,dif_pos a]
  exact C.disjoint a.choose_spec h

theorem stable_color (x : ZMod n) (d : (ZMod n)ˣ) : C.color (x*d.val) = C.color x := by
  by_cases h : ∃ i, C.block i x
  · obtain ⟨i,t⟩ := h
    exact (C.class_of ((C.block_mul _ _ _).mpr t)).trans (C.class_of t).symm
  have a : ¬∃ i, C.block i (x*d.val) := by simpa only [block_mul] using h
  rw [color,color,dif_neg h,dif_neg a]

end Chart

end Rise

end
end TetraStereo.Four
