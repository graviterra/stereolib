import TetraStereo.Combinatorics.UniversalMolIdealOctagon
import TetraStereo.Combinatorics.UniversalMolIdealWalk

/-! # Explicit eight-carbon and eight-hydrogen coordinates at arbitrary lengths

The two integral tables are the contributions of the four singles and
the four doubles to each successive vertex. Each hydrogen has its own
length. The named ring carriers have reading Z at all four double bonds.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Octagon
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

abbrev Code := Fin 3 → ℤ

def lift (x : Code) : V := !₂[(x 0 : ℝ),(x 1 : ℝ),(x 2 : ℝ)]

def singles : Fin 8 → Code :=
  ![![0,0,0],![1,1,0],![1,1,0],![0,1,1],![0,1,1],![1,0,1],![1,0,1],![0,0,0]]

def doubles : Fin 8 → Code :=
  ![![0,0,0],![0,0,0],![0,1,1],![0,1,1],![0,0,2],![0,0,2],![0,-1,1],![0,-1,1]]

def pose (s d : ℝ) (i : Fin 8) : V :=
  (s*scale) • lift (singles i) + (d*scale) • lift (doubles i)

def base (i : Fin 4) : Fin 8 := ⟨2*i.val,by omega⟩

def ray : Fin 8 → V :=
  ![single 3,-single 1,single 0,-single 2,single 1,-single 3,single 2,-single 0]

def hydrogen (s d : ℝ) (h : Fin 8 → ℝ) (i : Fin 8) : V :=
  pose s d i + h i • ray i

theorem ray_unit (i : Fin 8) : ‖ray i‖ = 1 := by
  fin_cases i <;> simp [ray,single_unit]

theorem next (i : Fin 4) : base (i+1) = base i + 2 := by decide +revert

private def vec : Fin 4 → Code := ![![1,1,0],![-1,0,1],![1,-1,0],![-1,0,-1]]

private theorem code_steps : ∀ i : Fin 4,
    singles (base i+1) = singles (base i) + vec i ∧
    doubles (base i+1) = doubles (base i) ∧
    singles (base (i+1)) = singles (base i+1) ∧
    doubles (base (i+1)) = doubles (base i+1) + (vec i + vec (i+1)) := by
  decide +kernel

private theorem lift_add (x y : Code) : lift (x+y) = lift x + lift y := by
  ext j
  fin_cases j <;> simp [lift]

private theorem from_vec (i : Fin 4) : single i = scale • lift (vec i) := by
  fin_cases i <;> ext j <;> fin_cases j <;> norm_num [vec,single,lift,Matrix.cons_val_two]

theorem steps (s d : ℝ) (i : Fin 4) :
    pose s d (base i+1) - pose s d (base i) = s • single i ∧
    pose s d (base (i+1)) - pose s d (base i+1) = d • axis i := by
  obtain ⟨a,b,c,e⟩ := code_steps i
  constructor
  · rw [pose,pose,a,b,lift_add,from_vec]
    module
  rw [pose,pose,c,e,lift_add,lift_add,axis,from_vec,from_vec]
  module

theorem closes (s d : ℝ) : Closes s d [.Z,.Z,.Z,.Z] := by
  have go (i : Fin 4) :
      step s d (single i) (axis i) = pose s d (base (i+1)) - pose s d (base i) := by
    rw [step,← (steps s d i).1,← (steps s d i).2]
    abel
  have walk : Walk s d [.Z,.Z,.Z,.Z] (single 0) (single 0)
      (step s d (single 0) (axis 0) + (step s d (single 1) (axis 1) +
       (step s d (single 2) (axis 2) + (step s d (single 3) (axis 3) + 0)))) :=
    .cons (frame 0) (.cons (frame 1) (.cons (frame 2) (.cons (frame 3) (.nil _))))
  have z : (3+1 : Fin 4) = 0 := rfl
  rw [go,go,go,go,z,show (0+1:Fin 4) = 1 from rfl,show (1+1:Fin 4) = 2 from rfl,
    show (2+1:Fin 4) = 3 from rfl] at walk
  convert (show ∃ a, Walk s d [.Z,.Z,.Z,.Z] a a _ from ⟨_,walk⟩) using 1
  abel
  rfl

theorem hydrogens (i : Fin 4) :
    Trigonal (-single i) (axis i) (ray (base i+1)) ∧
    Trigonal (-axis i) (single (i+1)) (ray (base (i+1))) ∧
    MolDirection.Four .Z (axis i) (-single i) (ray (base i+1))
      (single (i+1)) (ray (base (i+1))) := by
  rw [hydrogen_iff]
  refine ⟨frame i,?_,?_⟩
  · rw [axis]
    have e : ray (base i+1) = -single (i+1) := by fin_cases i <;> rfl
    rw [e]
    abel
  rw [axis,add_sub_cancel_right]
  fin_cases i <;> rfl

theorem four_readings {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {h : Fin 8 → ℝ} (hh : ∀ j, 0 < h j) (i : Fin 4) :
    let l := base i+1
    let r := base (i+1)
    let p := pose s d
    let q := hydrogen s d h
    MolDirection.Four .Z (p r-p l) (p (base i)-p l) (q l-p l)
      (p (r+1)-p r) (q r-p r) := by
  dsimp only [hydrogen]
  rw [(steps s d i).2,← neg_sub,(steps s d i).1,← smul_neg,
    add_sub_cancel_left,(steps s d (i+1)).1,add_sub_cancel_left]
  exact (four_scale _ _ _ _ _ _ hd hs (hh _) hs (hh _)).mpr (hydrogens i).2.2

assert_kernel_only ray_unit
assert_kernel_only next
assert_kernel_only steps
assert_kernel_only closes
assert_kernel_only hydrogens
assert_kernel_only four_readings
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Octagon
