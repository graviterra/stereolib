import TetraStereo.Combinatorics.UniversalGuardSquare
import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.UniversalDesignSpatial

/-!
# The eight-site example in the geometric input language

All twelve edges are bonds. The only adjustable length is V'A.
There are eight normalized bends and two ordered handedness tests.
No coordinates, auxiliary sites or extra polynomial conditions are
provided by the scene. The shared parameter law reads one bond length.
-/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open HexagonStrip UniversalStereo Site
open scoped InnerProductSpace

def atoms : List Site := [B,C,X,Y,U,V',A,D]

theorem atoms_all : ∀ i, i ∈ atoms := by decide

def junction (i j : Site) : List (Constraint Site) :=
  [.bond B i (.exactly 1),.bond C i (.exactly 1),.bond j i (.exactly 1),
   .bend B i C (.exactly 0),.bend B i j (.exactly 0),.bend C i j (.exactly 0)]

def squareBand : Band :=
  {lower := some 0, upper := some (1/50), openLeft := true, openRight := true}

def scene (t : ℚ) : List (Constraint Site) :=
  junction X U ++ (junction Y V' ++
    [.bond U A (.exactly 1),.bond V' A (.above 0),.bend U A V' (.exactly (-t)),
     .bend X B Y squareBand,
     .bond B A (.exactly 1),.bond C D (.exactly 1),
     .bond U D (.exactly 1),.bond V' D (.exactly 1),
     .hand X B C U .negative,.hand Y B C V' .positive])

theorem size (t : ℚ) : atoms.length = 8 ∧ (scene t).length = 22 := ⟨rfl,rfl⟩

private theorem norm_eq (x : V) {r : ℝ} (hr : 0 < r) :
    ‖x‖^2 = r^2 ↔ ‖x‖ = r :=
  sq_eq_sq₀ (norm_nonneg _) hr.le

private theorem unit_sq (x : V) : ‖x‖^2 = 1 ↔ ‖x‖ = 1 := by
  simpa using norm_eq x (by norm_num : (0:ℝ) < 1)

private theorem unit_inner (x : V) : ⟪x,x⟫_ℝ = 1 ↔ ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq,unit_sq]

private theorem right_angle {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Bend (.exactly 0) x y ↔ ⟪x,y⟫_ℝ = 0 := by
  simp [Bend,hx,hy]

theorem junction_iff (i j : Site) (p : Pose) :
    (∀ c ∈ junction i j, c.Holds p) ↔ Frame (p B-p i) (p C-p i) (p j-p i) := by
  simp only [junction,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Constraint.Holds,Band.exactly_iff,Rat.cast_one]
  constructor
  · rintro ⟨x,y,z,a,b,d⟩
    exact ⟨(unit_inner _).mpr x,(unit_inner _).mpr y,(unit_inner _).mpr z,
      (right_angle x y).mp a,(right_angle x z).mp b,(right_angle y z).mp d⟩
  rintro ⟨x,y,z,a,b,d⟩
  rw [unit_inner] at x y z
  exact ⟨x,y,z,(right_angle x y).mpr a,(right_angle x z).mpr b,(right_angle y z).mpr d⟩

private theorem square_iff (p : Pose) {i j : V}
    (f : Frame (p B-p X) (p C-p X) i) (g : Frame (p B-p Y) (p C-p Y) j) :
    Bend squareBand (p X-p B) (p Y-p B) ↔ SquareTest p := by
  have hx := (unit_inner _).mp f.xx
  have hy := (unit_inner _).mp g.xx
  rw [norm_sub_rev] at hx hy
  norm_num [Bend,hx,hy,squareBand,Band.contains,SquareTest,w]

private theorem turn_iff {r : ℝ} (hr : 0 < r) (t : ℚ) {x y : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = r) :
    Bend (.exactly (-t)) x y ↔ ⟪x,y⟫_ℝ = -t*r := by
  rw [Bend,hx,hy,one_mul,and_iff_right hr,Band.exactly_iff,Rat.cast_neg,div_eq_iff hr.ne']

theorem scene_iff (t : ℚ) {r : ℝ} (hr : 0 < r) (p : Pose) :
    (Realizes (scene t) p ∧ ‖p V'-p A‖ = r) ↔ Full p r (t:ℝ) := by
  simp only [Realizes,scene,List.forall_mem_append,junction_iff]
  simp only [List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true,Constraint.Holds,
    Band.exactly_iff,Band.above_iff,Rat.cast_one,Rat.cast_zero,Sense.accepts,Full,unit_sq]
  constructor
  · rintro ⟨⟨inj,f,g,u,_,turn,w,b,c,d,e,h,k⟩,v⟩
    exact ⟨inj,⟨f,g,(unit_sq _).mpr u,(norm_eq _ hr).mpr v,
      (turn_iff hr t u v).mp turn⟩,(square_iff p f g).mp w,b,c,d,e,h,k⟩
  rintro ⟨inj,⟨f,g,us,vs,dot⟩,w,b,c,d,e,h,k⟩
  have u := (unit_sq _).mp us
  have v := (norm_eq _ hr).mp vs
  exact ⟨⟨inj,f,g,u,hr.trans_eq v.symm,(turn_iff hr t u v).mpr dot,
    (square_iff p f g).mpr w,b,c,d,e,h,k⟩,v⟩

theorem compiled_iff (t : ℚ) {r : ℝ} (hr : 0 < r) (x : UniversalStereo.Coord Site → ℝ) :
    ((UniversalStereo.compile atoms (scene t)).Holds x ∧ ‖decode x V'-decode x A‖ = r) ↔
      Full (decode x) r (t:ℝ) := by
  rw [UniversalStereo.compile_iff _ _ _ atoms_all,scene_iff t hr]

def instanceF (t : ℚ) : Design.Family (UniversalStereo.Coord Site) Unit Unit :=
  Design.spatial atoms (fun _ => scene t) (Design.lengthF V' A ())

theorem instance_iff (t : ℚ) {r : ℝ} (hr : 0 < r) (x : UniversalStereo.Coord Site → ℝ) :
    (instanceF t ()).Holds (Sum.elim x (fun _ => r)) ↔ Full (decode x) r (t:ℝ) := by
  rw [instanceF,Design.spatial_iff _ _ _ atoms_all,Design.Pose,Design.lengthF_iff,eq_comm]
  exact scene_iff t hr _

theorem possible_iff (t : ℚ) {r : ℝ} (hr : 0 < r) :
    Design.possible (instanceF t) (fun _ => r) () ↔ ∃ p, Full p r (t:ℝ) := by
  simp only [Design.possible,instance_iff t hr]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨decode x,h⟩
  rintro ⟨p,h⟩
  exact ⟨encode p,by rwa [decode_encode]⟩

assert_kernel_only atoms_all
assert_kernel_only size
assert_kernel_only junction_iff
assert_kernel_only scene_iff
assert_kernel_only compiled_iff
assert_kernel_only instance_iff
assert_kernel_only possible_iff
end TetraStereo.Combinatorics.Universal.Guard.Bridge
