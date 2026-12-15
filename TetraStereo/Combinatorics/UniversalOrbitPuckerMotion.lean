import TetraStereo.Combinatorics.UniversalOrbitHingeFrame
import TetraStereo.Combinatorics.UniversalOrbitPuckerCircle
import TetraStereo.Combinatorics.UniversalOrbitGeometryMirror

/-! # From the radial parametrization to every labelled spatial realization -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
noncomputable section
open Set
open HexagonStrip HexagonCage UniversalStereo
abbrev Axes := XYZ (Fin 5) → ℝ

theorem level_connected {k : ℝ} (lo : 0 < k) (hi : k < 8) (regular : k ≠ 4) :
    IsPathConnected (level k) := by
  letI : PathConnectedSpace Rim := isPathConnected_iff_pathConnectedSpace.mp rim_connected
  let h : Rim ≃ₜ level k := if e : k < 4 then short lo e
    else long (lt_of_le_of_ne (le_of_not_gt e) (Ne.symm regular)) hi
  exact isPathConnected_iff_pathConnectedSpace.mpr (h.surjective.pathConnectedSpace h.continuous)

def allSites : List (Fin 5) := [0,1,2,3,4]
theorem sites_full : ∀ i, i ∈ allSites := by decide

def request := compile allSites constraints
def space : Set Axes := domain request

theorem in_space (p : Axes) : p ∈ space ↔ Realizes constraints (decode p) :=
  compile_iff _ _ p sites_full

def place (q : Frame) := encode (pose q.1.1 q.2.1 q.2.2 q.1.2)

theorem place_cont : Continuous place :=
  continuous_encode_pose (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem place_mem {p : Frame} (hp : p ∈ level 1) : place p ∈ space := by
  rw [in_space,place,decode_encode]
  exact realize hp

theorem placed_path {p q : Frame} (hp : p ∈ level 1) (hq : q ∈ level 1) :
    JoinedIn space (place p) (place q) := by
  have hc := level_connected (k := 1) (by norm_num) (by norm_num) (by norm_num)
  apply ((hc.joinedIn _ hp _ hq).map place_cont).mono
  rintro _ ⟨a,ha,rfl⟩
  exact place_mem ha

theorem to_frame {p : Axes} (hp : p ∈ space) :
    ∃ q ∈ level 1, JoinedIn space p (place q) := by
  obtain ⟨x,y,z,w,h,m⟩ := align ((in_space p).mp hp)
  refine ⟨((x,w),(y,z)),h,proper_joined (cs := constraints) sites_full hp ?_⟩
  rw [place,decode_encode]
  exact m

theorem space_joined {p q : Axes} (hp : p ∈ space) (hq : q ∈ space) :
    JoinedIn space p q := by
  obtain ⟨a,ha,pa⟩ := to_frame hp
  obtain ⟨b,hb,pb⟩ := to_frame hq
  exact pa.trans ((placed_path ha hb).trans pb.symm)

theorem space_nonempty : space.Nonempty := by
  obtain ⟨p,hp⟩ :=
    (level_connected (k := 1) (by norm_num) (by norm_num) (by norm_num)).nonempty
  exact ⟨_,place_mem hp⟩

theorem mirror_path {p : Axes} (hp : p ∈ space) : JoinedIn space p (-p) :=
  space_joined hp ((in_space _).mpr (neg_realizes ((in_space _).mp hp)))

theorem labelled_bypass (m : Marking (Fin 5)) (inj : Function.Injective m.kind)
    {p : Axes} (hp : p ∈ space) : Mirror.Is m space p .bypass := by
  refine ⟨-p,rfl,(mirror_path hp).mono ?_⟩
  exact fun q hq => ⟨hq,(Mirror.chiral_injective m q inj).mpr (chiral ((in_space _).mp hq))⟩

theorem labelled_result (m : Marking (Fin 5)) (inj : Function.Injective m.kind) :
    Mirror.always allSites m request .bypass = true ∧
    Mirror.occurs allSites m request .bypass = true := by
  obtain ⟨p,hp⟩ := space_nonempty
  exact ⟨(Mirror.always_iff _ _ _ sites_full).mpr (fun _ h => labelled_bypass m inj h),
    (Mirror.occurs_iff _ _ _ sites_full).mpr ⟨p,hp,labelled_bypass m inj hp⟩⟩

assert_kernel_only level_connected
assert_kernel_only sites_full
assert_kernel_only in_space
assert_kernel_only place_cont
assert_kernel_only place_mem
assert_kernel_only placed_path
assert_kernel_only to_frame
assert_kernel_only space_joined
assert_kernel_only space_nonempty
assert_kernel_only mirror_path
assert_kernel_only labelled_bypass
assert_kernel_only labelled_result
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
