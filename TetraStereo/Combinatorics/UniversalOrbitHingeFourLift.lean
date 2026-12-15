import TetraStereo.Combinatorics.UniversalOrbitHingeFourBands

/-!
# Local inverse from four independent squared-length deviations

Keep sites 1 and 3 fixed. The height of each remaining site is
affine in its two readings. The horizontal displacement uses a
positive square root near the regular tetrahedron. Exchanging the two
rows is a mirror operation on the lifted classes.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}

open Filter
open scoped Topology

abbrev Row := ℝ × ℝ × ℝ × ℝ

def exchange (u : Row) : Row := (u.2.1,u.1,u.2.2.2,u.2.2.1)

def different (u : Row) : Prop := u.1 ≠ u.2.1 ∨ u.2.2.1 ≠ u.2.2.2

def level (a c : ℝ) := (1+a-c)/2

def rad (a c : ℝ) := 1/2+a-(level a c)^2

def lift (u : Row) : Fin 4 → V :=
  ![!₂[Real.sqrt (rad u.1 u.2.2.1),height,level u.1 u.2.2.1], !₂[0,0,0],
    !₂[-Real.sqrt (rad u.2.1 u.2.2.2),height,level u.2.1 u.2.2.2], !₂[0,0,1]]

def Ready (u : Row) : Prop := 0 < rad u.1 u.2.2.1 ∧ 0 < rad u.2.1 u.2.2.2

variable {u : Row}

theorem continuous_lift : Continuous lift := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> try exact continuous_const
  · change Continuous (fun u : Row => Real.sqrt (rad u.1 u.2.2.1))
    unfold rad level
    fun_prop
  · change Continuous (fun u : Row => level u.1 u.2.2.1)
    unfold level
    fun_prop
  · change Continuous (fun u : Row => -Real.sqrt (rad u.2.1 u.2.2.2))
    unfold rad level
    fun_prop
  change Continuous (fun u : Row => level u.2.1 u.2.2.2)
  unfold level
  fun_prop

theorem regular_lift : lift 0 = point 0 0 := by
  have r : Real.sqrt (rad 0 0) = 1/2 := by
    rw [show rad 0 0 = (1/2)^2 by norm_num [rad,level],Real.sqrt_sq (by norm_num)]
  simp [lift,point,r,level]
  norm_num

theorem near_ready : ∀ᶠ u in 𝓝 (0 : Row), Ready u := by
  have c : Continuous (fun v : Row => rad v.1 v.2.2.1) := by unfold rad level; fun_prop
  have d : Continuous (fun v : Row => rad v.2.1 v.2.2.2) := by unfold rad level; fun_prop
  have n : 0 < rad 0 0 := by norm_num [rad,level]
  exact Filter.Eventually.and (c.continuousAt.eventually (lt_mem_nhds n))
    (d.continuousAt.eventually (lt_mem_nhds n))

theorem Ready.lengths (h : Ready u) :
    (‖lift u 0-lift u 1‖^2 = 1+u.1) ∧ (‖lift u 2-lift u 1‖^2 = 1+u.2.1) ∧
    (‖lift u 0-lift u 3‖^2 = 1+u.2.2.1) ∧ (‖lift u 2-lift u 3‖^2 = 1+u.2.2.2) := by
  simp [lift,normXYZ,height_sq,Real.sq_sqrt h.1.le,Real.sq_sqrt h.2.le]
  unfold rad level
  repeat' apply And.intro
  all_goals ring

theorem Ready.volume_pos (h : Ready u) : 0 < volumeAt 1 (lift u) 0 2 3 := by
  have a := Real.sqrt_pos.mpr h.1
  have b := Real.sqrt_pos.mpr h.2
  have d := height_pos
  simp [volumeAt,lift,det]
  linarith only [mul_pos a d,mul_pos b d]

theorem Ready.chiral (h : Ready u) (d : different u) : Mirror.Chiral mark (encode (lift u)) := by
  by_contra c
  rcases achiral_iff.mp c with flat|e
  · exact h.volume_pos.ne' flat
  obtain ⟨a,b,c',d'⟩ := h.lengths
  rw [Balanced,a,b,c',d',add_right_inj,add_right_inj] at e
  exact d.elim (fun n => n e.1) (fun n => n e.2)

theorem Ready.endpoint (h : Ready u) :
    orbit mark false (encode (lift (exchange u))) = orbit mark false (-encode (lift u)) := by
  have reflect (i : Fin 4) :
      lift (exchange u) i 0 = -lift u (swap i) 0 ∧
      lift (exchange u) i 1 = lift u (swap i) 1 ∧
      lift (exchange u) i 2 = lift u (swap i) 2 := by
    fin_cases i <;> simp [exchange,lift]
  have dd (i j : Fin 4) : ‖lift (exchange u) i - lift (exchange u) j‖^2 =
      ‖(lift u ∘ swap) i - (lift u ∘ swap) j‖^2 := by
    simp only [normXYZ,PiLp.sub_apply,Function.comp_apply,(reflect i).1,(reflect i).2.1,
      (reflect i).2.2,(reflect j).1,(reflect j).2.1,(reflect j).2.2]
    ring
  rcases Atlas.proper_or_neg dd with m|m
  · have e := ((sameShape_iff 1 _ _).mpr m).2 0 2 3
    rw [volume_swap] at e
    have rev : Ready (exchange u) := ⟨h.2,h.1⟩
    linarith only [e,h.volume_pos,rev.volume_pos]
  exact orbit_proper_iff.mpr ⟨swap,swap_allowed,m⟩

assert_kernel_only continuous_lift
assert_kernel_only regular_lift
assert_kernel_only near_ready
assert_kernel_only Ready.lengths
assert_kernel_only Ready.volume_pos
assert_kernel_only Ready.chiral
assert_kernel_only Ready.endpoint
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
