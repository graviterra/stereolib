import TetraStereo.OneCenter.ExplicitHydrogens
import TetraStereo.Combinatorics.UniversalStereo

/-!
# From written tetrahedral marks to one shared placement

The input here is the hydrogen-materialized graph. Its two ends of a
ring closure can place their ring digits at different positions in
their local orders. A bracket H uses the existing materializer's
source-predecessor policy. We never sort the ligands by atom id.

A marked row requires exactly four actual neighbors, in written order.
Three-coordinate lone-pair models are outside this compiler. The sign
is the written parity of the four ligands, before any CIP permutation.
This module handles atom parities only. It does not read bond directions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolFrame
open OneCenter HexagonStrip

def sense : TetrahedralInputParity → Sense
  | .anticlockwise => .positive
  | .clockwise => .negative

/-- The independent OneCenter geometry uses a homogeneous four-point determinant. -/
def frame (a b c d : V) : TetrahedralGeometry := ⟨![a,b,c,d]⟩

def Agrees : TetrahedralInputParity → TetrahedralGeometry → Prop
  | .anticlockwise, g => 0 < g.orientedVolume
  | .clockwise, g => g.orientedVolume < 0

theorem volume (a b c d : V) :
    (frame a b c d).orientedVolume = det (a-d) (b-d) (c-d) := by
  rw [TetrahedralGeometry.orientedVolume_eq_edgeMatrix_det, Matrix.det_fin_three]
  simp [TetrahedralGeometry.edgeMatrix,frame,det]
  ring

def mark (m : RawMolecule) (i : Fin m.atomCount) :=
  (m.atoms.get i).tetrahedral?

/-- On exact graphs this is the sole structural restriction imposed on the marks. -/
def Supported (m : RawMolecule) : Prop :=
  ∀ (i : Fin m.atomCount) t, mark m i = some t → (m.writtenNeighbors i.val).length = 4

def Holds (m : RawMolecule) (p : Fin m.atomCount → V) : Prop :=
  ∀ (i : Fin m.atomCount) t, mark m i = some t →
    ∃ a b c d : Fin m.atomCount, m.writtenNeighbors i.val = [a.val,b.val,c.val,d.val] ∧
      Agrees t (frame (p a) (p b) (p c) (p d))

private def handRow (n : ℕ) (s : Sense) :
    List ℕ → Option (List (Constraint (Fin n)))
  | [a,b,c,d] =>
    if h : a < n ∧ b < n ∧ c < n ∧ d < n then
      some [.hand ⟨d,h.2.2.2⟩ ⟨a,h.1⟩ ⟨b,h.2.1⟩ ⟨c,h.2.2.1⟩ s]
    else none
  | _ => none

private def atSite (m : RawMolecule) (i : Fin m.atomCount) :
    Option (List (Constraint (Fin m.atomCount))) :=
  match mark m i with
  | none => some []
  | some t => handRow m.atomCount (sense t) (m.writtenNeighbors i.val)

private def gather {I A : Type} (f : I → Option (List A)) : List I → Option (List A)
  | [] => some []
  | i::is => do
    let row ← f i
    let tail ← gather f is
    return row ++ tail

/-- All marked sites must compile. An unmarked site emits no constraint. -/
def compile? (m : RawMolecule) : Option (List (Constraint (Fin m.atomCount))) :=
  gather (atSite m) (List.finRange m.atomCount)

private def Every {A : Type} (P : A → Prop) (out : Option (List A)) : Prop :=
  ∃ cs, out = some cs ∧ ∀ c ∈ cs, P c

private theorem every_gather {I A : Type} (P : A → Prop)
    (f : I → Option (List A)) (xs : List I) :
    Every P (gather f xs) ↔ ∀ i ∈ xs, Every P (f i) := by
  induction xs with
  | nil => simp [Every,gather]
  | cons i is ih =>
    rw [List.forall_mem_cons,← ih,gather]
    cases f i <;> cases gather f is <;> simp [Every,or_imp,forall_and]

private theorem every_hand (n : ℕ) (s : Sense) (l : List ℕ) (P : Constraint (Fin n) → Prop) :
    Every P (handRow n s l) ↔ ∃ a b c d : Fin n,
      l = [a.val,b.val,c.val,d.val] ∧ P (.hand d a b c s) := by
  constructor
  · unfold handRow
    split
    · next a b c d =>
      split
      · next h =>
        intro valid
        refine ⟨⟨a,h.1⟩,⟨b,h.2.1⟩,⟨c,h.2.2.1⟩,⟨d,h.2.2.2⟩,rfl,?_⟩
        simpa [Every] using valid
      · simp [Every]
    · simp [Every]
  rintro ⟨a,b,c,d,rfl,h⟩
  simpa [Every,handRow,a.isLt,b.isLt,c.isLt,d.isLt] using h

theorem compile_spec (m : RawMolecule) (P : Constraint (Fin m.atomCount) → Prop) :
    (∃ cs, compile? m = some cs ∧ ∀ c ∈ cs, P c) ↔
    ∀ (i : Fin m.atomCount) t, mark m i = some t →
      ∃ a b c d : Fin m.atomCount,
        m.writtenNeighbors i.val = [a.val,b.val,c.val,d.val] ∧ P (.hand d a b c (sense t)) := by
  change Every P (gather (atSite m) _) ↔ _
  rw [every_gather]
  apply forall_congr'
  intro i
  simp only [List.mem_finRange,true_implies,atSite]
  cases mark m i with
  | none => simp [Every]
  | some t => simp [every_hand]

theorem compile_iff (m : RawMolecule) (p : Fin m.atomCount → V) :
    (∃ cs, compile? m = some cs ∧ ∀ c ∈ cs, c.Holds p) ↔ Holds m p := by
  have sign (t : TetrahedralInputParity) (a b c d : V) :
      (sense t).accepts (det (a-d) (b-d) (c-d)) ↔ Agrees t (frame a b c d) := by
    cases t <;> simp [sense,Sense.accepts,Agrees,volume]
  rw [compile_spec]
  simp only [Holds,Constraint.Holds,sign]

theorem supported_iff (m : RawMolecule) (exact : m.WrittenNeighborExact) :
    (compile? m).isSome = true ↔ Supported m := by
  have criterion := compile_spec m (fun _ => True)
  have ok : (compile? m).isSome = true ↔ ∃ cs, compile? m = some cs ∧ ∀ _ ∈ cs, True := by
    cases compile? m <;> simp
  rw [ok,criterion]
  constructor
  · intro h i t ht
    obtain ⟨a,b,c,d,row,_⟩ := h i t ht
    rw [row]
    rfl
  intro h i t ht
  have len := h i t ht
  have bound := (RawMolecule.WrittenNeighborExact.at m exact i).2.1
  generalize m.writtenNeighbors i.val = l at len bound ⊢
  match l with
  | [a,b,c,d] =>
    exact ⟨⟨a,bound a (by simp)⟩,⟨b,bound b (by simp)⟩,
      ⟨c,bound c (by simp)⟩,⟨d,bound d (by simp)⟩,rfl,trivial⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

theorem expanded_iff (m : RawMolecule) :
    (compile? m.withExplicitHydrogens).isSome = true ↔ Supported m.withExplicitHydrogens :=
  supported_iff _ m.withExplicitHydrogens_writtenNeighborExact

assert_kernel_only volume
assert_kernel_only compile_spec
assert_kernel_only compile_iff
assert_kernel_only supported_iff
assert_kernel_only expanded_iff

end TetraStereo.Combinatorics.UniversalStereo.MolFrame
