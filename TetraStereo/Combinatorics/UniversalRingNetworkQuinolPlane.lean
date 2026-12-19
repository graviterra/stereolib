import TetraStereo.Combinatorics.UniversalRingNetworkQuinolThreshold

/-!
# The planar family in intrinsic coordinates

An affine plane is the perpendicular bisector of two distinct points.
Three fixed ring sites select the plane uniquely after registration.
The resulting criterion uses only local chemical data and coplanarity.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Flex Role UniversalStereo.Path
noncomputable section

def Coplanar (q : Site → V) : Prop :=
  ∃ x y : V, x ≠ y ∧ ∀ i, ‖x - q i‖^2 = ‖y - q i‖^2

theorem coplanar_transfer {p q : Site → V} (e : table p = table q) :
    Coplanar p → Coplanar q := by
  obtain ⟨F,f⟩ := (motion_iff (p := p) (q := q)).mp fun i j => congrFun e (i,j)
  rintro ⟨x,y,ne,h⟩
  refine ⟨F x,F y,F.injective.ne ne,fun i => ?_⟩
  rw [← f i,← dist_eq_norm,← dist_eq_norm,F.dist_eq,F.dist_eq,dist_eq_norm,dist_eq_norm]
  exact h i

theorem coplanar_pose (u v : Arm) : Coplanar (pose u v) ↔ v = 0 := by
  rw [← planar_iff (y := u)]
  constructor
  · rintro ⟨x,y,ne,h⟩
    have a := h (false,ipso)
    have b := h (true,ipso)
    have c := h (true,flank true)
    norm_num [sq3,pose,axis,offset,across,along,signZ,Matrix.cons_val_two,
      show ipso ≠ tail by decide,show flank true ≠ tail by decide] at a b c
    have first : x 0 = y 0 := by linarith only [a,b]
    rw [first] at a c
    have second : x 1 = y 1 := by
      apply mul_right_cancel₀ (by positivity : (√3:ℝ) ≠ 0)
      linarith only [a,c]
    rw [second] at a
    have third : x 2 ≠ y 2 := by
      intro bad
      apply ne
      ext k
      fin_cases k <;> assumption
    intro i
    have t := h i
    rw [sq3,sq3,first,second] at t
    apply (mul_eq_zero.mp (show (x 2 - y 2) * pose u v i 2 = 0 by
      linarith only [a,t])).resolve_left (sub_ne_zero.mpr third)
  intro h
  refine ⟨!₂[0,0,1],!₂[0,0,-1],?_,fun i => ?_⟩
  · intro eq
    have bad := congrArg (fun x : V => x 2) eq
    norm_num [Matrix.cons_val_two] at bad
  norm_num [sq3,h i,Matrix.cons_val_two]

/-- Intrinsic characterization with no nominated coordinate frame or
reference placement in the right-hand side. -/
theorem intrinsic_planar (q : Site → V) :
    table q ∈ Planar ↔ InternalCoordinates q ∧ Coplanar q := by
  constructor
  · intro e
    refine ⟨(admissible_iff q).mpr (planar_sub e),?_⟩
    obtain ⟨u,_,eq⟩ := e
    exact coplanar_transfer (p := pose u 0) eq ((coplanar_pose u 0).mpr rfl)
  rintro ⟨h,p⟩
  obtain ⟨u,v,c,e⟩ := chemistry_iff.mp h
  have zero := (coplanar_pose u v).mp (coplanar_transfer e p)
  subst v
  exact ⟨u,c,e.symm⟩

assert_kernel_only coplanar_transfer
assert_kernel_only coplanar_pose
assert_kernel_only intrinsic_planar

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
