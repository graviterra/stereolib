import TetraStereo.Combinatorics.UniversalExchangeBandsGcd

/-! # A cyclic backbone with equal pendants and both local orientations -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing
open UniversalStereo Set HexagonStrip HexagonCage

variable {n : ℕ} [NeZero n] {x : XYZ (Site n) → ℝ}

def orientation (i : ZMod n) := anchoredVolume (i,false) (i+1,false) (i+2,false) (i,true)
def base (i j : ZMod n) := pairSquare (i,false) (j,false)
def side (i j : ZMod n) := pairSquare (i,true) (j,false)

/-- The Pythagorean equations include unit pendant length (take i = j)
and perpendicularity to every backbone chord starting at the attachment. -/
def metric (x : XYZ (Site n) → ℝ) :=
  ∀ i j, (base (i+1) (j+1)).eval x = (base i j).eval x ∧
    (side i j).eval x = (base i j).eval x + 1

def formulaU (n : ℕ) : Formula (XYZ (Site n)) :=
  let V := vertices n
  (compile (atoms n) []).and
    ((Formula.all V fun i => Formula.all V fun j =>
      (Formula.eq (base (i+1) (j+1)) (base i j)).and
        (.eq (side i j) (base i j + .rat 1))).and
      ((Formula.all V fun i => (Formula.eq (orientation i) (.rat 0)).not).and
        ((Formula.any V fun i => .lt (.rat 0) (orientation i)).and
         (Formula.any V fun i => .lt (orientation i) (.rat 0)))))

def admissible (n : ℕ) := domain (formulaU n)

theorem admitted (x : XYZ (Site n) → ℝ) :
    x ∈ admissible n ↔ Function.Injective (decode x) ∧ metric x ∧
      (∀ i, (orientation i).eval x ≠ 0) ∧
      (∃ i, 0 < (orientation i).eval x) ∧ ∃ i, (orientation i).eval x < 0 := by
  change (formulaU n).Holds x ↔ _
  unfold formulaU
  rw [Formula.Holds,compile_iff _ _ _ cover]
  simp [Realizes,full,metric,ne_eq]

omit [NeZero n] in
theorem at_shift (i t : ZMod n) (x : XYZ (Site n) → ℝ) :
    (orientation i).eval (act (shift t) x) = (orientation (i-t)).eval x := by
  simp only [orientation,eval_anchoredVolume,volumeAt,decoded,sub_add_eq_add_sub]

omit [NeZero n] in
theorem base_shift (i j t : ZMod n) (x : XYZ (Site n) → ℝ) :
    (base i j).eval (act (shift t) x) = (base (i-t) (j-t)).eval x := by
  simp only [base,eval_pairSquare,decoded]

omit [NeZero n] in
theorem side_shift (i j t : ZMod n) (x : XYZ (Site n) → ℝ) :
    (side i j).eval (act (shift t) x) = (side (i-t) (j-t)).eval x := by
  simp only [side,eval_pairSquare,decoded]

theorem forward (h : x ∈ admissible n) (t : ZMod n) : act (shift t) x ∈ admissible n := by
  obtain ⟨inj,m,v,⟨i,hi⟩,⟨j,hj⟩⟩ := (admitted _).mp h
  refine (admitted _).mpr ⟨?_,fun a b => ?_,fun k => ?_,⟨i+t,?_⟩,j+t,?_⟩
  · intro l r e
    rw [decoded,decoded] at e
    have u := inj e
    simp only [Prod.mk.injEq,sub_left_inj] at u
    exact Prod.ext u.1 u.2
  · simp only [base_shift,side_shift,← sub_add_eq_add_sub]
    exact m _ _
  · rw [at_shift]; exact v _
  · rwa [at_shift,add_sub_cancel_right]
  rwa [at_shift,add_sub_cancel_right]

theorem shift_allowed (t : ZMod n) : Symmetry (marking n) (admissible n) (shift t) := by
  refine ⟨(symmetry (ds := []) t).1,fun y => ⟨fun h => forward h t,fun h => ?_⟩⟩
  have b := forward h (-t)
  have inv : shift (-t) = (shift t)⁻¹ := Op.ext (Equiv.ext (fun i => by
    apply (shift t).perm.eq_symm_apply.mpr
    change (i.1 + -t + t,i.2) = i
    rw [neg_add_cancel_right])) rfl
  rwa [inv,act_inv_act] at b

theorem positive {y : XYZ (Site n) → ℝ} (path : JoinedIn (admissible n) x y)
    (i : ZMod n) (a : 0 < (orientation i).eval x) : 0 < (orientation i).eval y := by
  by_contra! b
  have u := (isPathConnected_pathComponentIn path.source_mem).isConnected.isPreconnected
  obtain ⟨z,hz,e⟩ := u.intermediate_value path (mem_pathComponentIn_self path.source_mem)
    (Energy.continuous_eval (orientation i)).continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨b,a.le⟩)
  exact ((admitted z).mp (pathComponentIn_subset hz)).2.2.1 i e

theorem no_step (x : XYZ (Site n) → ℝ) : ¬ Moves (marking n) (admissible n) x (step n) := by
  intro h
  obtain ⟨_,_,_,⟨i,hi⟩,⟨j,hj⟩⟩ := (admitted _).mp h.2.source_mem
  let k := (j-i).val
  have b : Moves (marking n) (admissible n) x ((step n)^k) :=
    (dynamic _ _ _ h.2.source_mem).pow_mem h k
  rw [step_pow,show (k : ZMod n) = j-i from ZMod.natCast_zmod_val _] at b
  have v : 0 < (orientation j).eval (act (shift (j-i)) x) := by
    rwa [at_shift,sub_sub_cancel]
  exact hj.not_ge (positive b.2.symm j v).le

assert_kernel_only admitted
assert_kernel_only at_shift
assert_kernel_only base_shift
assert_kernel_only side_shift
assert_kernel_only forward
assert_kernel_only shift_allowed
assert_kernel_only positive
assert_kernel_only no_step
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing
