import TetraStereo.Combinatorics.UniversalMolFrame

/-!
# Eliminating a virtual position at a pyramidal centre

This local model has three real bonds. Place the fourth position along
any strictly negative combination of the outgoing bond vectors.
Only the sign of the ordered volume is observed. No position is added
to the molecular graph, distance constraints or steric tests.

As in the repository's `RawMolecule.ligandsWithLonePair`, the virtual
position comes second if there is a predecessor and first otherwise.
This is a local ordering convention. It does not predict an electronic
density, a lifetime of a configuration, or a descriptor priority.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Frame
open OneCenter HexagonStrip MolFrame

noncomputable def virtualPoint (o a b c : V) (x y z : ℝ) : V :=
  o - (x • (a-o) + y • (b-o) + z • (c-o))

def ordering (incoming : Bool) (h a b c : V) : TetrahedralGeometry :=
  if incoming then frame a h b c else frame h a b c

def Pyramid (incoming : Bool) (t : TetrahedralInputParity) (o a b c : V) : Prop :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    Agrees t (ordering incoming (virtualPoint o a b c x y z) a b c)

noncomputable def base (incoming : Bool) (o a b c : V) : ℝ :=
  if incoming then det (a-o) (b-o) (c-o) else det (b-o) (a-o) (c-o)

theorem volume_factor (incoming : Bool) (o a b c : V) (x y z : ℝ) :
    (ordering incoming (virtualPoint o a b c x y z) a b c).orientedVolume =
      (1+x+y+z) * base incoming o a b c := by
  cases incoming <;> simp [ordering,volume,base,virtualPoint,det] <;> ring

theorem parity_iff (incoming : Bool) (t : TetrahedralInputParity) (o a b c : V)
    {x y z : ℝ} (h : 0 < 1+x+y+z) :
    Agrees t (ordering incoming (virtualPoint o a b c x y z) a b c) ↔
      (MolFrame.sense t).accepts (base incoming o a b c) := by
  cases t <;> simp only [MolFrame.sense,Sense.accepts,Agrees,volume_factor]
  · exact mul_pos_iff_of_pos_left h
  · rw [← mul_zero (1+x+y+z),mul_lt_mul_iff_right₀ h,mul_zero]

theorem pyramid_iff (incoming : Bool) (t : TetrahedralInputParity) (o a b c : V) :
    Pyramid incoming t o a b c ↔ (MolFrame.sense t).accepts (base incoming o a b c) := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h⟩
    exact (parity_iff _ _ _ _ _ _ (x:=x) (y:=y) (z:=z) (by linarith)).mp h
  intro h
  exact ⟨1,1,1,one_pos,one_pos,one_pos,(parity_iff _ _ _ _ _ _ (by norm_num)).mpr h⟩

theorem all_positions (incoming : Bool) (t : TetrahedralInputParity) (o a b c : V) :
    Pyramid incoming t o a b c ↔
      ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
        Agrees t (ordering incoming (virtualPoint o a b c x y z) a b c) := by
  constructor
  · intro h x y z hx hy hz
    exact (parity_iff _ _ _ _ _ _ (by linarith)).mpr ((pyramid_iff ..).mp h)
  intro h
  exact ⟨1,1,1,one_pos,one_pos,one_pos,h 1 1 1 one_pos one_pos one_pos⟩

assert_kernel_only volume_factor
assert_kernel_only parity_iff
assert_kernel_only pyramid_iff
assert_kernel_only all_positions
end TetraStereo.Combinatorics.UniversalStereo.Valence.Frame
