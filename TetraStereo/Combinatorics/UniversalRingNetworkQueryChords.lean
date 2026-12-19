import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import TetraStereo.Combinatorics.UniversalRingNetworkPalette
import Mathlib.Data.Sym.Sym2

/-!
# A catalogue indexed by the missing chords

In the centre cell any equality at E already held at D. The remaining
equalities are controlled by the changes in squared distances. They
vanish on bonds, and the two directions of a nonbond have the same
change. One distinguished class accounts for unchanged distances.

Consequently the search for exact metric stabilizers can run over
partitions of the unordered missing chords and one zero label. It need
not enumerate subsets of the permutation group. Geometric feasibility
of a candidate still requires a separate common-realization test.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open Equiv Set Recover

variable {I : Type} {D E : Table I}

theorem cell_refines (h : E ∈ cell D) {a b : I × I} (e : E a = E b) : D a = D b := by
  by_contra ne
  have lt := h a b ne
  rw [e] at lt
  exact lt_asymm lt (h b a (Ne.symm ne))

/-- A symmetry at E is exactly a centre symmetry preserving the changes. -/
theorem residual_mask (h : E ∈ cell D) : mask E = mask D ∩ mask (E-D) := by
  ext g
  constructor
  · intro k
    have hd : Preserved D g := fun i j => cell_refines h (k i j)
    exact ⟨hd,fun i j => by simp only [Pi.sub_apply, k i j, hd i j]⟩
  · rintro ⟨hd,hk⟩ i j
    have e := hk i j
    rw [Pi.sub_apply,Pi.sub_apply,hd i j] at e
    exact sub_left_inj.mp e

variable [DecidableEq I] (bond : I → I → Prop) [DecidableRel bond]

/-- A diagonal or an edge in either direction is assigned the sentinel. -/
def slot (i j : I) : Option (Sym2 I) :=
  if i = j ∨ bond i j ∨ bond j i then none else some s(i,j)

def slots (atoms : List I) :=
  (none :: (atoms.product atoms).map fun ij => slot bond ij.1 ij.2).dedup

private theorem residual_values (h : E ∈ family bond D) :
    ∃ v : Option (Sym2 I) → ℝ, ∀ i j, i ≠ j → v (slot bond i j) = (E-D) (i,j) := by
  have esym (i j : I) : E (i,j) = E (j,i) := by
    obtain ⟨p,_,e⟩ := h.2.1
    rw [← e,table,table,norm_sub_rev]
  have sym (i j : I) : (E-D) (i,j) = (E-D) (j,i) := by
    simp only [Pi.sub_apply,esym i j,cell_refines h.1 (esym i j)]
  let w := Sym2.lift ⟨fun i j => (E-D) (i,j), sym⟩
  refine ⟨fun x => x.elim 0 w,fun i j ne => ?_⟩
  unfold slot
  split
  · rename_i e
    change 0 = (E-D) (i,j)
    rcases e with e|e|e
    · exact (ne e).elim
    · simp [h.2.2 i j e]
    · rw [sym]
      simp [h.2.2 j i e]
  rfl

/-- One chord partition captures the whole metric mask, even for
permutations which do not preserve the graph. -/
theorem residual_classes (h : E ∈ family bond D) (atoms : List I) (full : ∀ i, i ∈ atoms) :
    ∃ c ∈ colourings (slots bond atoms), ∀ g : Perm I,
      g ∈ mask E ↔ g ∈ mask D ∧ ∀ i j, c (slot bond (g i) (g j)) = c (slot bond i j) := by
  obtain ⟨v,hv⟩ := residual_values bond h
  have inside (i j : I) : slot bond i j ∈ slots bond atoms :=
    List.mem_dedup.mpr (List.mem_cons.mpr (.inr
      (List.mem_map.mpr ⟨(i,j),List.mem_product.mpr ⟨full i,full j⟩,rfl⟩)))
  let all := (slots bond atoms).map v
  obtain ⟨c,hc,eq⟩ := colourings_complete (slots bond atoms) (fun x => all.idxOf (v x))
  refine ⟨c,hc,fun g => ?_⟩
  rw [residual_mask h.1,mem_inter_iff]
  apply and_congr_right
  intro hd
  change Preserved (E-D) g ↔ _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases e : i = j
  · subst j
    have zero (a : I) : E (a,a) = 0 := by
      obtain ⟨p,_,he⟩ := h.2.1
      simp [← he,table]
    simp [slot,zero,hd i i]
  rw [eq _ (inside _ _) _ (inside _ _),List.idxOf_inj (List.mem_map.mpr
    ⟨_,inside (g i) (g j),rfl⟩),hv _ _ (g.injective.ne e),hv _ _ e]

assert_kernel_only cell_refines
assert_kernel_only residual_mask
assert_kernel_only residual_classes

end TetraStereo.Combinatorics.RingBoundary.Network
