import TetraStereo.Combinatorics.HexagonCageLink

/-!
# Computable graph checks for a candidate overlap

All individual cycle and link checks operate on the named vertices.
The third-arm test additionally quantifies over the finite vertex set.
-/

namespace TetraStereo.Combinatorics.HexagonCage
variable {I : Type} (G : I → I → Prop) [DecidableEq I] [DecidableRel G]

instance instCycleDecidable (r : Ring I) : Decidable (Cycle G r) :=
  decidable_of_iff
    (G r.x r.a ∧ G r.a r.u ∧ G r.u r.c ∧ G r.c r.z ∧ G r.z r.b ∧ G r.b r.x ∧ r.sites.Nodup)
    ⟨fun h => by obtain ⟨a,b,c,d,e,f,g⟩ := h; exact ⟨a,b,c,d,e,f,g⟩,
      fun h => ⟨h.xa,h.au,h.uc,h.cz,h.zb,h.bx,h.nodup⟩⟩

instance instLegalDecidable (l : Link I) : Decidable (Legal G l) := by
  cases l <;> unfold Legal <;> dsimp only <;> infer_instance

variable [Fintype I]

instance instThirdDecidable (r : Ring I) : Decidable (Third G r) := by
  unfold Third
  infer_instance

end TetraStereo.Combinatorics.HexagonCage
