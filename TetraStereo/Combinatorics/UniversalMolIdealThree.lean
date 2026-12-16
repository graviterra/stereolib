import TetraStereo.Combinatorics.UniversalMolIdealCatalogue
import TetraStereo.Combinatorics.UniversalMolIdealPack

/-!
# The three Z turns cancel independently of the E runs

Only three transverse residuals and the axial drift from E sites survive.
The direction triangle is forced by the three turns.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonStrip
open scoped InnerProductSpace

def word (i j k : ℕ) : List Geometry :=
  List.replicate i .E ++ (.Z :: (List.replicate j .E ++ (.Z :: (List.replicate k .E ++ [.Z]))))

def Balance (s d : ℝ) (i j k : ℕ) : Prop :=
  ∃ a b c x y z : V, Turn a b ∧ Turn b c ∧ Turn c a ∧
    DiskTest d a i x ∧ DiskTest d b j y ∧ DiskTest d c k z ∧
    advance s d i a + advance s d j b + advance s d k c + x + y + z = 0

theorem axes : ∃ a b c : V, Turn a b ∧ Turn b c ∧ Turn c a := by
  let a := Octagon.single 0
  let b := Octagon.single 1
  let c := -(a+b)
  have ab : Turn a b := by
    simpa only [a,b,Turn,UnitDir,real_inner_self_eq_norm_sq,Octagon.single_unit,one_pow,
      true_and,neg_div] using Octagon.adjacent 0
  have hc : UnitDir c := by
    simp only [UnitDir,c,inner_neg_left,inner_neg_right,neg_neg]
    exact ab.plus
  have bc : Turn b c := by
    refine ⟨ab.2.1,hc,?_⟩
    rw [real_inner_comm,show c = -(a+b) from rfl,inner_neg_left,ab.right]
  have ca : Turn c a := ⟨hc,ab.1,by rw [show c = -(a+b) from rfl,inner_neg_left,ab.left]⟩
  exact ⟨a,b,c,ab,bc,ca⟩

variable {s d : ℝ} {i j k : ℕ}

theorem rotate : Balance s d i j k → Balance s d j k i := by
  rintro ⟨a,b,c,x,y,z,ab,bc,ca,hx,hy,hz,h⟩
  exact ⟨b,c,a,y,z,x,bc,ca,ab,hy,hz,hx,by convert h using 1; abel⟩

theorem swap : Balance s d i j k → Balance s d i k j := by
  rintro ⟨a,b,c,x,y,z,ab,bc,ca,hx,hy,hz,h⟩
  exact ⟨a,c,b,x,z,y,ca.symm,bc.symm,ab.symm,hx,hz,hy,by convert h using 1; abel⟩

assert_kernel_only axes
assert_kernel_only rotate
assert_kernel_only swap
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
