import TetraStereo.Combinatorics.UniversalMolJointSheetsSelect
import TetraStereo.Combinatorics.UniversalCellAlgebraicRank

/-!
# Recognizing finite unions of affine graphs

The decoder is total even on a formula outside the intended class.
Force its input to be a real root of the computed cut polynomial and
to pass the selected vertical section. The generated graph is then
always a finite union of affine graphs. Testing equality with the input
is necessary and sufficient for recognition. The empty union is allowed.
Vertical lines are excluded because the lines are graphs over b.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell

def accepted (f : Graph) : Formula Unit :=
  .and (atIndex f (index f)) (.eq (codeExpr (carrier f (index f)).1) 0)

theorem accepted_iff (f : Graph) (a : ℝ) :
    (accepted f).Holds (fun _ => a) ↔ (atIndex f (index f)).Holds (fun _ => a) ∧
      a ∈ realRoots (carrier f (index f)).1 := by
  rw [accepted,Formula.Holds,Formula.Holds,codeExpr_eval,Expr.eval_ofNat,Nat.cast_zero,
    mem_realRoots,and_iff_right (show readCoeffs (carrier f (index f)).1 ≠ 0
      from (cutPolynomial_spec (atIndex f (index f))).1)]

def through (f : Graph) : Formula (Fin 3) :=
  .and ((accepted f).rename (fun _ => 2)) (.eq (.var 1)
    ((intercept f (index f)).rename (fun _ => 2) +
      .var 0 * (slope f (index f)).rename (fun _ => 2)))

def generated (f : Graph) : Graph :=
  (eliminate 2 (through f)).rename ![0,1,0]

theorem generated_iff (f : Graph) (b t : ℝ) :
    (generated f).Holds ![b,t] ↔
      ∃ a : ℝ, (accepted f).Holds (fun _ => a) ∧
        t = reading b (decoded f (index f) a) := by
  rw [generated,Formula.holds_rename,eliminate_iff]
  apply exists_congr
  intro a
  simp [through,Formula.holds_rename,Expr.eval_rename,Function.comp_def,
    Function.update,reading,decoded]

/-- The executable uses the formula alone. This finite set describes its meaning. -/
noncomputable def recovered (f : Graph) : Family := by
  classical
  exact ((realRoots (carrier f (index f)).1).filter
    (fun a => (atIndex f (index f)).Holds (fun _ => a))).image (decoded f (index f))

theorem recovered_iff (f : Graph) (p : ℝ × ℝ) :
    p ∈ recovered f ↔
      ∃ a : ℝ, (accepted f).Holds (fun _ => a) ∧ decoded f (index f) a = p := by
  classical
  simp only [recovered,Finset.mem_image,Finset.mem_filter,accepted_iff]
  exact exists_congr (fun _ => and_congr_left fun _ => and_comm)

theorem generated_covers (f : Graph) : Covers (generated f) (recovered f) := by
  intro b t
  rw [generated_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(recovered_iff _ _).mpr ⟨a,ha,rfl⟩,rfl⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨a,ha,rfl⟩ := (recovered_iff _ _).mp hp
  exact ⟨a,ha,rfl⟩

variable {f : Graph} {S : Family}

theorem Covers.recovered_eq (h : Covers f S) : recovered f = S := by
  ext p
  rw [recovered_iff]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (family_iff h _).mpr ⟨a,((accepted_iff _ _).mp ha).1,rfl⟩
  intro hp
  exact ⟨_,(accepted_iff _ _).mpr
    ⟨(atIndex_iff _ _ _).mpr ((h _ _).mpr ⟨p,hp,rfl⟩),h.root _ hp⟩,recovers h hp⟩

def agreement (f : Graph) : Graph :=
  .and (f.imp (generated f)) ((generated f).imp f)

def recognize (f : Graph) : Bool :=
  !decideSat (List.finRange 2) (agreement f).not

theorem recognize_correct (f : Graph) :
    recognize f = true ↔ Covers f (recovered f) := by
  rw [recognize,Bool.not_eq_true',reject_iff _ _ List.mem_finRange]
  simp only [agreement,Formula.Holds,Formula.holds_imp,not_not]
  constructor
  · intro ok b t
    exact (iff_def.mpr (ok ![b,t])).trans (generated_covers f b t)
  intro h ρ
  have pair : ρ = ![ρ 0,ρ 1] := by funext i; fin_cases i <;> rfl
  rw [pair]
  exact iff_def.mp ((h _ _).trans (generated_covers f _ _).symm)

theorem recognize_iff (f : Graph) :
    recognize f = true ↔ ∃ S : Family, Covers f S := by
  rw [recognize_correct]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨S,h⟩
  rw [h.recovered_eq]
  exact h

/-- On every recognized graph, the slice readings and the pairs of
line coefficients are in bijection. -/
theorem recognize_bijection (ok : recognize f = true) :
    Set.BijOn (reading (index f)) (recovered f : Set (ℝ × ℝ))
      {a : ℝ | (accepted f).Holds (fun _ => a)} := by
  have h := (recognize_correct _).mp ok
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact (accepted_iff _ _).mpr
      ⟨(atIndex_iff _ _ _).mpr ((h _ _).mpr ⟨p,hp,rfl⟩),h.root _ hp⟩
  · intro p hp q hq eq
    exact (recovers h hp).symm.trans
      ((congrArg (decoded f (index f)) eq).trans (recovers h hq))
  intro a ha
  obtain ⟨p,hp,e⟩ := (h _ _).mp ((atIndex_iff _ _ _).mp ((accepted_iff _ _).mp ha).1)
  exact ⟨p,hp,e.symm⟩

assert_kernel_only accepted_iff
assert_kernel_only generated_iff
assert_kernel_only recovered_iff
assert_kernel_only generated_covers
assert_kernel_only Covers.recovered_eq
assert_kernel_only recognize_correct
assert_kernel_only recognize_iff
assert_kernel_only recognize_bijection

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
