import TetraStereo.Combinatorics.UniversalMolValenceFrame
import TetraStereo.Combinatorics.UniversalMolValenceFrameNormal

/-!
# One simultaneous perpendicular lift, without extra molecular sites

A lift supplies a vector at each atom index. Only configured pyramids
read a vector. The canonical lift is a polynomial function of the real
positions for each fixed graph. Its unused slots are set to the centre.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Frame
open OneCenter HexagonStrip
open MolFrame (Agrees frame mark)

variable (m : RawMolecule) (p : Fin m.atomCount → V)

def Lifted (z : Fin m.atomCount → V) : Prop :=
  ∀ (i : Fin m.atomCount) t, mark m i = some t →
    (∃ a b c d : Fin m.atomCount, m.writtenNeighbors i.val = [a.val,b.val,c.val,d.val] ∧
      Agrees t (frame (p a) (p b) (p c) (p d))) ∨
    ∃ a b c : Fin m.atomCount, m.writtenNeighbors i.val = [a.val,b.val,c.val] ∧
      eligible m i = true ∧ Outward (p i) (z i) (p a) (p b) (p c) ∧
      Agrees t (ordering (m.hydrogenHasPreceding i) (z i) (p a) (p b) (p c))

noncomputable def canonical (i : Fin m.atomCount) : V :=
  match mark m i, m.writtenNeighbors i with
  | some _, [a,b,c] =>
    if h : a < m.atomCount ∧ b < m.atomCount ∧ c < m.atomCount ∧ eligible m i then
      liftPoint (p i) (p ⟨a,h.1⟩) (p ⟨b,h.2.1⟩) (p ⟨c,h.2.2.1⟩)
    else p i
  | _,_ => p i

theorem lifted_projects {z : Fin m.atomCount → V} (fit : Lifted m p z) : Holds m p := by
  intro i t ht
  rcases fit i t ht with real|⟨a,b,c,row,e,perp,hand⟩
  · exact Or.inl real
  exact Or.inr ⟨a,b,c,row,e,(perpendicular_iff ..).mp ⟨_,perp,hand⟩⟩

theorem canonical_lifts (fit : Holds m p) : Lifted m p (canonical m p) := by
  intro i t ht
  rcases fit i t ht with real|⟨a,b,c,row,e,hand⟩
  · exact Or.inl real
  have h : height (p i) (p a) (p b) (p c) ≠ 0 := by
    obtain ⟨z,away,_⟩ := (perpendicular_iff ..).mpr hand
    intro bad
    have pos := away.2.2
    simp [bad] at pos
  refine Or.inr ⟨a,b,c,row,e,?_⟩
  rw [show canonical m p i = liftPoint (p i) (p a) (p b) (p c) by
    simp [canonical,ht,row,a.isLt,b.isLt,c.isLt,e]]
  exact ⟨lifted h,(same_side_iff (outward_side (lifted h)) ..).mpr hand⟩

theorem lifted_iff : (∃ z, Lifted m p z) ↔ Holds m p :=
  ⟨fun ⟨_,h⟩ => lifted_projects m p h,fun h => ⟨_,canonical_lifts m p h⟩⟩

theorem compiled_lift_iff :
    (∃ cs, compile? m = some cs ∧ ∀ c ∈ cs, c.Holds p) ↔
      Lifted m p (canonical m p) := by
  rw [compile_iff]
  exact ⟨canonical_lifts m p,lifted_projects m p⟩

assert_kernel_only lifted_projects
assert_kernel_only canonical_lifts
assert_kernel_only lifted_iff
assert_kernel_only compiled_lift_iff
end TetraStereo.Combinatorics.UniversalStereo.Valence.Frame
