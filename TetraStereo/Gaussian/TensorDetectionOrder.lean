import Mathlib.Order.Preorder.Finite

/-!
# Graviterra — maximal alternatives and their down-set

The order argument is independent of tensor spaces. It also applies
to infinite families with finitely many cofinal maximal members.
-/

namespace Graviterra.TensorDetection
open Set
universe v
variable {α : Type v} [PartialOrder α] {S T : Set α} {a : α}

def down (S : Set α) := {a | ∃ b ∈ S, a ≤ b}
def peaks (S : Set α) := {a | Maximal (· ∈ S) a}

theorem below (h : a ∈ S) : a ∈ down S := ⟨a,h,le_rfl⟩

theorem peaks_sub : peaks S ⊆ S := fun _ h => h.1

theorem down_le : down S ⊆ down T ↔ S ⊆ down T := by
  refine ⟨fun h _ x => h (below x),?_⟩
  rintro h _ ⟨b,hb,le⟩
  obtain ⟨c,hc,e⟩ := h hb
  exact ⟨_,hc,le.trans e⟩

theorem down_mono (h : S ⊆ T) : down S ⊆ down T :=
  down_le.mpr (fun _ x => below (h x))

theorem peaks_down (S : Set α) : peaks (down S) = peaks S := by
  ext x
  constructor
  · rintro ⟨⟨b,hb,le⟩,maxi⟩
    have e : b = x := le_antisymm (maxi (below hb) le) le
    exact ⟨e ▸ hb,fun _ ha => maxi (below ha)⟩
  rintro ⟨hx,m⟩
  refine ⟨below hx,?_⟩
  rintro _ ⟨a,ha,h⟩ l
  exact h.trans (m ha (l.trans h))

structure Based (S : Set α) : Prop where
  finite : (peaks S).Finite
  nonempty : (peaks S).Nonempty
  covers : S ⊆ down (peaks S)

theorem based (h : S.Finite) (ne : S.Nonempty) : Based S := by
  refine ⟨h.subset peaks_sub,h.exists_maximal ne,?_⟩
  intro a ha
  obtain ⟨b,le,hb⟩ := h.exists_le_maximal ha
  exact ⟨_,hb,le⟩

theorem Based.down_peaks (h : Based S) : down (peaks S) = down S :=
  Subset.antisymm (down_mono peaks_sub) (down_le.mpr h.covers)

theorem Based.peaks_iff (h : Based S) (k : Based T) :
    peaks S = peaks T ↔ down S = down T := by
  constructor
  · exact fun e => h.down_peaks.symm.trans ((congrArg down e).trans k.down_peaks)
  exact fun e => (peaks_down S).symm.trans ((congrArg peaks e).trans (peaks_down T))

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.peaks_down
#print axioms Graviterra.TensorDetection.based
#print axioms Graviterra.TensorDetection.Based.peaks_iff
