import TetraStereo.Combinatorics.UniversalTwistCompile

/-!
# The exact planar endpoint of the angular rule

At squared margin one all signed normals must lie on the same open ray.
With two carriers this is precisely the original alkene predicate. With
all four carriers it requires a consistent planar reading under each
choice of a carrier at the two ends, including both changes of reference.
-/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip UniversalStereo
open scoped InnerProductSpace

def SameRay (x y : V) : Prop := x ≠ 0 ∧ y ≠ 0 ∧ unit x = unit y

variable {x y z a : V} {ι : Type} {r : ι → V}

theorem SameRay.symm (h : SameRay x y) : SameRay y x := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem SameRay.trans (h : SameRay x y) (k : SameRay y z) : SameRay x z :=
  ⟨h.1,k.2.1,h.2.2.trans k.2.2⟩

theorem ray_neg (x y : V) : SameRay (-x) (-y) ↔ SameRay x y := by
  simp [SameRay,unit]

theorem ray_scale (x y : V) :
    SameRay x y ↔ x ≠ 0 ∧ ∃ t : ℝ, y = t • x ∧ 0 < t := by
  constructor
  · rintro ⟨u,v,e⟩
    have p := norm_pos_iff.mpr u
    have q := norm_pos_iff.mpr v
    refine ⟨u,‖y‖ / ‖x‖,?_,div_pos q p⟩
    unfold unit at e
    rw [div_eq_mul_inv,mul_smul,e,smul_inv_smul₀ q.ne']
  rintro ⟨u,t,rfl,p⟩
  refine ⟨u,smul_ne_zero p.ne' u,?_⟩
  rw [unit,unit,norm_smul,Real.norm_eq_abs,abs_of_pos p,mul_inv,
    mul_comm t⁻¹,mul_smul,inv_smul_smul₀ p.ne']

theorem Good.ray (h : Good a r 1) (i j : ι) : SameRay (r i) (r j) := by
  obtain ⟨_,n,k⟩ := h
  refine ⟨n i,n j,sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
  have norm (t : ι) := normUnit (n t)
  have p := (k.pairs norm i j).2
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real,norm,norm]
  linarith

theorem good_from_ray (i : ι) (ha : a ≠ 0) (o : ⟪a,r i⟫_ℝ = 0)
    (h : ∀ j, SameRay (r i) (r j)) : Good a r 1 := by
  have n := normUnit (h i).1
  refine ⟨ha,fun j => (h j).2.1,unit (r i),orthUnit o,n,fun j => ?_⟩
  simp only [← (h j).2.2,real_inner_self_eq_norm_sq,n]
  norm_num

noncomputable def adjust (g : Geometry) (x : V) : V := if g = .Z then x else -x

def opposite : Geometry → Geometry
  | .Z => .E
  | .E => .Z

theorem alkene_ray (g : Geometry) (a l r : V) :
    Alkene g a l r ↔ SameRay (cp a l) (adjust g (cp a r)) := by
  rw [ray_scale]
  cases g
  · rfl
  simp only [Alkene,Geometry.sense,Sense.accepts,adjust,reduceCtorEq,if_false]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,e,p⟩
    exact ⟨-t,by rw [e,neg_smul],neg_pos.mpr p⟩
  rintro ⟨t,e,p⟩
  exact ⟨-t,by rw [neg_smul,← e,neg_neg],neg_neg_of_pos p⟩

noncomputable def pairNormals (g : Geometry) (a l r : V) (i : Bool) :=
  if i then adjust g (cp a r) else cp a l

theorem planar_pair (g : Geometry) (a l r : V) :
    Good a (pairNormals g a l r) 1 ↔ Alkene g a l r := by
  constructor
  · exact fun h => (alkene_ray ..).mpr (h.ray false true)
  intro h
  have k := (alkene_ray ..).mp h
  apply good_from_ray false h.nondegenerate.1 (transverse a l)
  rintro (_|_)
  · exact k.trans k.symm
  exact k

assert_kernel_only ray_scale
assert_kernel_only Good.ray
assert_kernel_only good_from_ray
assert_kernel_only alkene_ray
assert_kernel_only planar_pair
end TetraStereo.Combinatorics.Universal.Twist

