import TetraStereo.Combinatorics.UniversalOrbitGeometryClasses
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Feasible permutation-inversions of a marked structure

An operation relabels the sites and optionally inverts every coordinate
through the origin. The admissible domain may impose arbitrary constraints.
We require each symmetry to preserve the whole domain in both directions.
This permits transport of paths, so operations reachable from a placement
form a subgroup depending only on its path component. The endpoints here
are exact placements in the given coordinate frame.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange

@[ext] structure Op (I : Type) where
  perm : Equiv.Perm I
  flip : Bool

variable {I : Type}

namespace Op

instance [DecidableEq (Equiv.Perm I)] : DecidableEq (Op I) := fun g h =>
  decidable_of_iff (g.perm = h.perm ∧ g.flip = h.flip) (Op.ext_iff.symm)

instance : Group (Op I) where
  one := ⟨1,false⟩
  mul g h := ⟨g.perm * h.perm,g.flip ^^ h.flip⟩
  inv g := ⟨g.perm⁻¹,g.flip⟩
  mul_assoc g h k := Op.ext (mul_assoc g.perm h.perm k.perm) (Bool.xor_assoc ..)
  one_mul g := Op.ext (one_mul g.perm) (Bool.false_xor _)
  mul_one g := Op.ext (mul_one g.perm) (Bool.xor_false _)
  inv_mul_cancel g := Op.ext (inv_mul_cancel g.perm) (Bool.xor_self _)

@[simp] theorem one_perm : (1 : Op I).perm = 1 := rfl
@[simp] theorem one_flip : (1 : Op I).flip = false := rfl
@[simp] theorem mul_perm (g h : Op I) : (g * h).perm = g.perm * h.perm := rfl
@[simp] theorem mul_flip (g h : Op I) : (g * h).flip = (g.flip ^^ h.flip) := rfl
@[simp] theorem inv_perm (g : Op I) : g⁻¹.perm = g.perm⁻¹ := rfl
@[simp] theorem inv_flip (g : Op I) : g⁻¹.flip = g.flip := rfl

end Op

def act (g : Op I) (x : XYZ I → ℝ) (i : XYZ I) :=
  if g.flip then -x (g.perm.symm i.1,i.2) else x (g.perm.symm i.1,i.2)

@[simp] theorem act_one (x : XYZ I → ℝ) : act 1 x = x := rfl

theorem act_mul (g h : Op I) (x : XYZ I → ℝ) : act (g * h) x = act g (act h x) := by
  funext i
  cases a : g.flip <;> cases b : h.flip <;> simp [act,a,b] <;> rfl

@[simp] theorem act_inv_act (g : Op I) (x : XYZ I → ℝ) : act g⁻¹ (act g x) = x := by
  rw [← act_mul,inv_mul_cancel,act_one]

@[simp] theorem act_act_inv (g : Op I) (x : XYZ I → ℝ) : act g (act g⁻¹ x) = x := by
  rw [← act_mul,mul_inv_cancel,act_one]

theorem act_cont (g : Op I) : Continuous (act g) := by
  apply continuous_pi
  intro i
  unfold act
  by_cases h : g.flip = true
  · simp only [h,if_true]
    exact (continuous_apply _).neg
  simp only [h]
  exact continuous_apply _

def Symmetry (m : Marking I) (D : Set (XYZ I → ℝ)) (g : Op I) :=
  Allowed m g.perm ∧ ∀ y, y ∈ D ↔ act g y ∈ D

def Moves (m : Marking I) (D : Set (XYZ I → ℝ)) (x : XYZ I → ℝ) (g : Op I) :=
  Symmetry m D g ∧ JoinedIn D x (act g x)

variable {m : Marking I} {D : Set (XYZ I → ℝ)} {x y : XYZ I → ℝ} {g h : Op I}

theorem Symmetry.one (m : Marking I) (D : Set (XYZ I → ℝ)) : Symmetry m D 1 :=
  ⟨Allowed.refl m,fun _ => Iff.rfl⟩

theorem Symmetry.mul (a : Symmetry m D g) (b : Symmetry m D h) : Symmetry m D (g * h) := by
  refine ⟨b.1.trans a.1,fun z => ?_⟩
  rw [act_mul]
  exact (b.2 z).trans (a.2 _)

theorem Symmetry.inv (a : Symmetry m D g) : Symmetry m D g⁻¹ := by
  refine ⟨a.1.symm,fun z => ?_⟩
  simpa only [act_act_inv] using (a.2 (act g⁻¹ z)).symm

theorem Symmetry.map_path (a : Symmetry m D g) (p : JoinedIn D x y) :
    JoinedIn D (act g x) (act g y) := by
  apply (p.map (act_cont g)).mono
  rintro _ ⟨z,hz,rfl⟩
  exact (a.2 z).mp hz

theorem Symmetry.pathComponentIn_image (a : Symmetry m D g) (x : XYZ I → ℝ) :
    act g '' pathComponentIn D x = pathComponentIn D (act g x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y,p,rfl⟩
    exact a.map_path p
  intro y p
  refine ⟨act g⁻¹ y,?_,act_act_inv g y⟩
  simpa only [act_inv_act] using a.inv.map_path (show JoinedIn D (act g x) y from p)

theorem moves_iff_pathComponentIn (hx : x ∈ D) : Moves m D x g ↔
    Symmetry m D g ∧ act g '' pathComponentIn D x = pathComponentIn D x := by
  constructor
  · rintro ⟨a,p⟩
    exact ⟨a,(a.pathComponentIn_image x).trans (pathComponentIn_congr p)⟩
  rintro ⟨a,e⟩
  exact ⟨a,show act g x ∈ pathComponentIn D x from
    e ▸ Set.mem_image_of_mem (act g) (mem_pathComponentIn_self hx)⟩

theorem Moves.one (m : Marking I) (hx : x ∈ D) : Moves m D x 1 :=
  ⟨Symmetry.one m D,JoinedIn.refl hx⟩

theorem Moves.mul (a : Moves m D x g) (b : Moves m D x h) : Moves m D x (g * h) := by
  refine ⟨a.1.mul b.1,?_⟩
  rw [act_mul]
  exact a.2.trans (a.1.map_path b.2)

theorem Moves.inv (a : Moves m D x g) : Moves m D x g⁻¹ := by
  refine ⟨a.1.inv,?_⟩
  simpa only [act_inv_act] using a.1.inv.map_path a.2.symm

theorem Moves.of_joined (a : Moves m D x g) (p : JoinedIn D x y) : Moves m D y g :=
  ⟨a.1,p.symm.trans (a.2.trans (a.1.map_path p))⟩

theorem moves_iff_of_joined (p : JoinedIn D x y) : Moves m D x g ↔ Moves m D y g :=
  ⟨fun a => a.of_joined p,fun a => a.of_joined p.symm⟩

theorem Symmetry.conj_moves (a : Symmetry m D g) (b : Moves m D x h) :
    Moves m D (act g x) (g * h * g⁻¹) := by
  refine ⟨(a.mul b.1).mul a.inv,?_⟩
  rw [act_mul,act_inv_act,act_mul]
  exact a.map_path b.2

/-- Changing the reference placement by a symmetry conjugates all feasible operations. -/
theorem Symmetry.moves_conj_iff (a : Symmetry m D g) :
    Moves m D (act g x) (g * h * g⁻¹) ↔ Moves m D x h := by
  refine ⟨fun b => ?_,a.conj_moves⟩
  simpa only [act_inv_act,inv_inv,← mul_assoc,inv_mul_cancel,one_mul,
    inv_mul_cancel_right] using a.inv.conj_moves b

/-- The stabilizer of the given path component among the domain symmetries. -/
def dynamic (m : Marking I) (D : Set (XYZ I → ℝ)) (x : XYZ I → ℝ) (hx : x ∈ D) :
    Subgroup (Op I) where
  carrier := {g | Moves m D x g}
  one_mem' := Moves.one m hx
  mul_mem' := Moves.mul
  inv_mem' := Moves.inv

@[simp] theorem mem_dynamic {hx : x ∈ D} : g ∈ dynamic m D x hx ↔ Moves m D x g := Iff.rfl

theorem dynamic_eq_of_joined (p : JoinedIn D x y) :
    dynamic m D x p.source_mem = dynamic m D y p.target_mem :=
  Subgroup.ext fun _ => moves_iff_of_joined p

assert_kernel_only act_one
assert_kernel_only act_mul
assert_kernel_only act_cont
assert_kernel_only Symmetry.one
assert_kernel_only Symmetry.mul
assert_kernel_only Symmetry.inv
assert_kernel_only Symmetry.map_path
assert_kernel_only Symmetry.pathComponentIn_image
assert_kernel_only moves_iff_pathComponentIn
assert_kernel_only Moves.one
assert_kernel_only Moves.mul
assert_kernel_only Moves.inv
assert_kernel_only moves_iff_of_joined
assert_kernel_only Symmetry.moves_conj_iff
assert_kernel_only mem_dynamic
assert_kernel_only dynamic_eq_of_joined

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange
