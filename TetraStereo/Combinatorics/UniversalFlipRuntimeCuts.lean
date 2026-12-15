import TetraStereo.Combinatorics.UniversalFlipRuntimeCoordinates

/-!
# Seven positive-width integer boxes, seven distinct indispensable cuts

The six entries are ab, ac, ad, bc, bd, cd. Across a partition use
[4,6]. Within a side use [6,8] for a balanced partition or [10,12]
for a singleton split. The boxes below are supplied independently of
the cut selector. In each case the lower table itself is positive
definite, proving that the example admits a nonflat configuration.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Replay

open UniversalStereo.Shape

def integers : List (Six × Six) :=
  [(⟨10,10,4,10,4,4⟩, ⟨12,12,6,12,6,6⟩),
   (⟨10,4,10,4,10,4⟩, ⟨12,6,12,6,12,6⟩),
   (⟨6,4,4,4,4,6⟩, ⟨8,6,6,6,6,8⟩),
   (⟨4,10,10,4,4,10⟩, ⟨6,12,12,6,6,12⟩),
   (⟨4,6,4,4,6,4⟩, ⟨6,8,6,6,8,6⟩),
   (⟨4,4,6,6,4,4⟩, ⟨6,6,8,8,6,6⟩),
   (⟨4,4,4,10,10,10⟩, ⟨6,6,6,12,12,12⟩)]

def cutRow (box : Six × Six) : List Bool :=
  seven.map fun c => test (pick box.1 box.2 c)

/-- Row i has its only failure at cut i, with bit order 0001 through 0111. -/
theorem seven_indispensable :
    integers.map cutRow = (List.range 7).map
      (fun i => (List.range 7).map fun j => decide (i ≠ j)) := by
  decide +kernel

theorem integer_inputs :
    integers.all (fun box => (orderedM box.1 box.2).out && test box.1) = true := by
  decide +kernel

theorem integer_nonflat (box : Six × Six) (hb : box ∈ integers) :
    ∃ p ∈ region box.1.table box.2.table, orient p ≠ 0 := by
  have valid := List.all_eq_true.mp integer_inputs _ hb
  simp only [Bool.and_eq_true] at valid
  obtain ⟨ho,ht⟩ := valid
  have ord := (orderedM_iff _ _).mp ho
  have pd := (test_iff _).mp ht
  obtain ⟨p,h⟩ := realize_of_psd box.1.table box.1.clean.1 box.1.clean.2
    ((pd_iff box.1.clean).mp pd).posSemidef
  have e : lengths p = box.1.table := funext fun i => funext (h i)
  refine ⟨p,fun i j => ⟨(h i j).ge,(h i j).le.trans (ord i j)⟩,(lengths_pd p).mp ?_⟩
  rwa [e]

assert_kernel_only seven_indispensable
assert_kernel_only integer_inputs
assert_kernel_only integer_nonflat

end TetraStereo.Combinatorics.Universal.Flip.Replay
