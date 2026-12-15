import TetraStereo.Combinatorics.UniversalOrbitPerm
import TetraStereo.Combinatorics.UniversalChoiceRelabel
import TetraStereo.Combinatorics.UniversalPathMotion

/-!
# Marked spatial classes and an exact test for mirror partners

The permutation acts on all sites at once. A positive reflection flag
forgets handedness, whereas the mirror test always compares proper
classes after inverting the second placement. A planar configuration
can agree with both hands. Neither rank nor injectivity is required.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit
open UniversalStereo HexagonCage

variable {I : Type} {m : Marking I} {reflect : Bool} {x y z : XYZ I → ℝ}

/-- The motion is proper unless the policy explicitly permits reflections. -/
def Equivalent (m : Marking I) (reflect : Bool) (x y : XYZ I → ℝ) :=
  ∃ π : Equiv.Perm I, Allowed m π ∧ ∃ (R : Shape.Motion) (b : HexagonStrip.V),
    (reflect = true ∨ Shape.Direct R) ∧ ∀ i, R (decode x i) + b = decode y (π i)

theorem Equivalent.refl (x : XYZ I → ℝ) : Equivalent m reflect x x :=
  ⟨Equiv.refl I, Allowed.refl m, LinearIsometryEquiv.refl ℝ _, 0,
    .inr (fun _ _ _ => rfl), fun _ => add_zero _⟩

theorem Equivalent.symm (h : Equivalent m reflect x y) : Equivalent m reflect y x := by
  obtain ⟨π,p,R,b,d,e⟩ := h
  refine ⟨π.symm,p.symm,R.symm,-R.symm b,d.imp_right (fun h u v w => ?_),fun i => ?_⟩
  · simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (R.symm u) (R.symm v) (R.symm w)).symm
  have a := e (π.symm i)
  rw [Equiv.apply_symm_apply] at a
  rw [← a,map_add,LinearIsometryEquiv.symm_apply_apply,add_neg_cancel_right]

theorem Equivalent.trans (h : Equivalent m reflect x y) (k : Equivalent m reflect y z) :
    Equivalent m reflect x z := by
  obtain ⟨π,p,R,b,d,e⟩ := h
  obtain ⟨σ,q,S,c,g,f⟩ := k
  refine ⟨π.trans σ,p.trans q,R.trans S,S b+c,?_,fun i => ?_⟩
  · rcases d with h|h
    · exact .inl h
    exact g.imp_right h.trans
  rw [LinearIsometryEquiv.trans_apply,← add_assoc,← map_add,e]
  exact f (π i)

def equivalence (m : Marking I) (reflect : Bool) : Setoid (XYZ I → ℝ) where
  r := Equivalent m reflect
  iseqv := ⟨Equivalent.refl,fun h => h.symm,fun h k => h.trans k⟩

def orbit (m : Marking I) (reflect : Bool) (x : XYZ I → ℝ) :=
  Quotient.mk (equivalence m reflect) x

theorem orbit_eq_iff : orbit m reflect x = orbit m reflect y ↔ Equivalent m reflect x y :=
  ⟨Quotient.exact,@Quotient.sound _ (equivalence m reflect) x y⟩

theorem proper_orbit (h : Proper (decode x) (decode y)) : orbit m reflect x = orbit m reflect y := by
  obtain ⟨R,b,d,e⟩ := h
  exact orbit_eq_iff.mpr ⟨Equiv.refl I,Allowed.refl m,R,b,.inr d,e⟩

theorem orbit_support (h : orbit m reflect x = orbit m reflect y) :
    distanceSupport x = distanceSupport y := by
  obtain ⟨π,_,R,b,_,e⟩ := orbit_eq_iff.mp h
  exact relabelled.support ⟨π,R,b,e⟩

theorem orbit_proper_iff : orbit m false x = orbit m false y ↔
    ∃ π, Allowed m π ∧ Proper (decode x) (decode y ∘ π) := by
  rw [orbit_eq_iff]
  simp only [Equivalent,Bool.false_eq_true,false_or,Proper,Shape.Direct,Function.comp_apply]

theorem orbit_any_iff : orbit m true x = orbit m true y ↔
    ∃ π, Allowed m π ∧ Congruent (decode x) (decode y ∘ π) := by
  rw [orbit_eq_iff]
  simp only [Equivalent,true_or,true_and,Congruent,Function.comp_apply]

/-- The orientation-forgetting class is the union of at most two proper classes. -/
theorem orbit_split : orbit m true x = orbit m true y ↔
    orbit m false x = orbit m false y ∨ orbit m false x = orbit m false (-y) := by
  rw [orbit_any_iff,orbit_proper_iff,orbit_proper_iff]
  constructor
  · rintro ⟨π,p,R,b,e⟩
    have dist (i j : I) : ‖decode x i - decode x j‖^2 =
        ‖(decode y ∘ π) i - (decode y ∘ π) j‖^2 := by
      rw [← e,← e,add_sub_add_right_eq_sub,← map_sub,R.norm_map]
    rcases Atlas.proper_or_neg dist with d|d
    · exact .inl ⟨π,p,d⟩
    exact .inr ⟨π,p,d⟩
  rintro (⟨π,p,R,b,_,e⟩|⟨π,p,R,b,_,e⟩)
  · exact ⟨π,p,R,b,e⟩
  refine ⟨π,p,R.trans (LinearIsometryEquiv.neg ℝ),-b,fun i => ?_⟩
  change -(R (decode x i)) + -b = (decode y ∘ π) i
  rw [← neg_add,e]
  exact neg_neg ((decode y ∘ π) i)

def features (atoms : List I) (reflect : Bool) :=
  if reflect then distances atoms else shape atoms

def alignF (es : List (Expr (XYZ I))) (π : Equiv.Perm I) : Formula (XYZ I ⊕ XYZ I) :=
  .all es fun e => .eq (e.rename Sum.inl) (e.rename fun k => .inr (π k.1,k.2))

theorem alignF_iff (es : List (Expr (XYZ I))) (π : Equiv.Perm I) (x y : XYZ I → ℝ) :
    (alignF es π).Holds (Sum.elim x y) ↔
      readings es x = readings es (fun k => y (π k.1,k.2)) := by
  simp only [alignF,Formula.holds_all,Formula.Holds,Expr.eval_rename,readings,List.map_inj_left]
  rfl

variable [DecidableEq I]

def compareF (atoms : List I) (m : Marking I) (reflect : Bool) : Formula (XYZ I ⊕ XYZ I) :=
  .any (perms atoms m) (alignF (features atoms reflect))

def invertRight {α : Type} : α ⊕ α → Expr (α ⊕ α) :=
  Sum.elim (Expr.var ∘ Sum.inl) (fun i => -Expr.var (.inr i))

def mirrorF (atoms : List I) (m : Marking I) :=
  Join.substF invertRight (compareF atoms m false)

variable {atoms : List I} (full : ∀ i, i ∈ atoms)
include full

theorem compareF_iff (m : Marking I) (reflect : Bool) (x y : XYZ I → ℝ) :
    (compareF atoms m reflect).Holds (Sum.elim x y) ↔ orbit m reflect x = orbit m reflect y := by
  simp only [compareF,Formula.holds_any,mem_perms full,alignF_iff]
  cases reflect with
  | false =>
    rw [orbit_proper_iff]
    simp only [features,Bool.false_eq_true,if_false,readings,shape_iff atoms full]
    rfl
  | true =>
    rw [orbit_any_iff]
    simp only [features,if_true,distances_iff atoms full]
    apply exists_congr
    intro π
    apply and_congr_right
    intro _
    refine ⟨UniversalStereo.Path.affine_of_sq,?_⟩
    rintro ⟨R,b,e⟩ i j
    change _ = ‖(decode y ∘ π) i - (decode y ∘ π) j‖^2
    rw [← e,← e,add_sub_add_right_eq_sub,← map_sub,R.norm_map]

theorem mirrorF_iff (m : Marking I) (x y : XYZ I → ℝ) :
    (mirrorF atoms m).Holds (Sum.elim x y) ↔ orbit m false x = orbit m false (-y) := by
  have e : (fun i => (invertRight i).eval (Sum.elim x y)) = Sum.elim x (-y) := by
    funext i
    cases i <;> simp [invertRight]
  rw [mirrorF,Join.holds_substF,e,compareF_iff full]

assert_kernel_only Equivalent.refl
assert_kernel_only Equivalent.symm
assert_kernel_only Equivalent.trans
assert_kernel_only orbit_eq_iff
assert_kernel_only proper_orbit
assert_kernel_only orbit_support
assert_kernel_only orbit_proper_iff
assert_kernel_only orbit_any_iff
assert_kernel_only orbit_split
assert_kernel_only alignF_iff
assert_kernel_only compareF_iff
assert_kernel_only mirrorF_iff

end TetraStereo.Combinatorics.Universal.Choice.Orbit
