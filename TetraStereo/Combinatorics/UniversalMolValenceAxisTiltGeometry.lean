import TetraStereo.Combinatorics.UniversalMolValenceAxis

/-!
# Eliminating the same virtual sides at any angular tolerance

A normal from a vacant side, after the sign for exchanging carriers,
is a positive multiple of the normal of the real arm. An angular
constraint uses normalized vectors and requires each to be nonzero.
Thus the real normal may be used twice, even away from planarity.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal (Expr Formula)
open MolQuery (PointMap Rows)

noncomputable def normals (g : Geometry) (a l s r t : V) : Fin 4 → V :=
  ![cp a l, -cp a s, adjust g (cp a r), adjust (opposite g) (cp a t)]

def Possible (q : ℝ) (g : Geometry) (a l r : V) (u v : Option V) : Prop :=
  ∃ s t, Side a l u s ∧ Side (-a) r v t ∧ Good a (normals g a l s r t) q

/-- The canonical second arm stands for its normal only. It need not
itself be a point in the cone. -/
def Reduced (q : ℝ) (g : Geometry) (a l r : V) (u v : Option V) : Prop :=
  Good a (normals g a l (u.getD (-l)) r (v.getD (-r))) q

theorem rescale {ι : Type} {f h : ι → V} (a : V) (q : ℝ)
    (e : ∀ i, ∃ x : ℝ, 0 < x ∧ f i = x • h i) :
    Good a f q ↔ Good a h q := by
  have ne (i) : f i ≠ 0 ↔ h i ≠ 0 := by
    obtain ⟨x,hx,u⟩ := e i
    rw [u]; exact ⟨fun a b => a (by rw [b,smul_zero]),smul_ne_zero hx.ne'⟩
  have norm : (fun i => unit (f i)) = (fun i => unit (h i)) := by
    funext i
    obtain ⟨x,hx,u⟩ := e i
    by_cases z : h i = 0
    · simp [u,z]
    exact ((ray_scale (h i) (f i)).mpr ⟨z,x,u,hx⟩).2.2.symm
  unfold Good
  rw [norm]
  exact and_congr_right fun _ => and_congr_left fun _ => forall_congr' ne

assert_kernel_only rescale

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
