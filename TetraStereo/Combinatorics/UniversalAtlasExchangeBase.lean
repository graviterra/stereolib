import TetraStereo.Combinatorics.UniversalAtlasSenseRigid

/-!
# Ordered four-site frames in an arbitrary labelled placement
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip

abbrev Quad (I : Type) := Fin 4 → I

variable {I : Type}

def labels (q : Quad I) := (List.finRange 4).map q

noncomputable def volume (p : I → V) (q : Quad I) :=
  volumeAt (q 0) p (q 1) (q 2) (q 3)

theorem labels_length (q : Quad I) : (labels q).length = 4 := by simp [labels]

theorem mem_labels {q : Quad I} {i : I} : i ∈ labels q ↔ ∃ a, q a = i := by
  simp [labels]

theorem slot_mem (q : Quad I) (a : Fin 4) : q a ∈ labels q :=
  mem_labels.mpr ⟨a,rfl⟩

assert_kernel_only labels_length
assert_kernel_only mem_labels
assert_kernel_only slot_mem

end TetraStereo.Combinatorics.UniversalStereo.Atlas
