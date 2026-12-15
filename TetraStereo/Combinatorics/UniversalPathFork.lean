import TetraStereo.Combinatorics.UniversalPathQuadratic
import TetraStereo.Combinatorics.UniversalPathTape

/-!
# Guarded branching and intersection of triangle predictions

A submitted root is only a hint. Once certified by its quadratic, the
other root follows by reflection. Intersection with another quadratic
having a different center avoids both branches, even without a submitted
root. Failure to certify a proposed step leaves the original instance.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open HexagonStrip Atlas Instruction

variable {I : Type} [DecidableEq I] (O : Observations I)

theorem put_extends (k : Instruction I) (d : ℚ) : Extends O (k.put O d) := by
  intro i j q h
  simp [put,h]

theorem put_reads (k : Instruction I) (d : ℚ) {p : I → V} (h : Reads p O)
    (hit : ‖p k.x-p k.y‖^2 = (d:ℝ)) : Reads p (k.put O d) := by
  intro i j e he
  rw [put] at he
  split at he
  next eq =>
    cases old : O i j with
    | some v =>
      rw [old] at he
      exact h i j e (old.trans he)
    | none =>
      rw [old] at he
      obtain rfl := Option.some.inj he
      rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hit
      rw [norm_sub_rev]
      exact hit
  exact h i j e he

inductive Move (I : Type) where
  | block (k : Instruction I)
  | pin (x y : I) (a b : Triangle I)
  | fork (x y : I) (a : Triangle I) (d : ℚ)
  deriving Repr

abbrev Next (I : Type) := Observations I × Option (Observations I)

def Next.admits (p : I → V) (N : Next I) :=
  Reads p N.1 ∨ ∃ T, N.2 = some T ∧ Reads p T

def Next.single (T : Observations I) : Next I := (T,none)

omit [DecidableEq I] in
theorem Next.single_iff (p : I → V) : admits p (single O) ↔ Reads p O := by
  simp [admits,single]

namespace Move

def key (x y : I) (a : Triangle I) : Instruction I := ⟨x,y,a.tip x,a.tip y⟩

def apply : Move I → Next I
  | .block k => Next.single (k.step O)
  | .pin x y a b =>
    let f := a.roots x y (zeroFill O)
    let g := b.roots x y (zeroFill O)
    if a.ready x y O ∧ b.ready x y O ∧ f.center ≠ g.center then
      Next.single ((key x y a).put O (f.meet g))
    else Next.single O
  | .fork x y a d =>
    let f := a.roots x y (zeroFill O)
    if a.ready x y O ∧ (d - f.center)^2 = f.spread then
      let k := key x y a
      (k.put O d,some (k.put O (2*f.center-d)))
    else Next.single O

theorem apply_iff (p : I → V) (m : Move I) :
    Next.admits p (apply O m) ↔ Reads p O := by
  have back (k : Instruction I) (d) (h : Reads p (k.put O d)) : Reads p O :=
    fun i j e he => h i j e (put_extends O k d i j e he)
  cases m with
  | block k => exact (Next.single_iff _ _).trans (k.step_iff _ _)
  | pin x y a b =>
    simp only [apply]
    split
    next ok =>
      rw [Next.single_iff]
      refine ⟨back _ _,fun h => put_reads _ _ _ h ?_⟩
      exact (Roots.meet_eq (a.roots_hold x y h ok.1)
        (b.roots_hold x y h ok.2.1) ok.2.2).symm
    exact Next.single_iff _ _
  | fork x y a d =>
    simp only [apply]
    split
    next ok =>
      simp only [Next.admits,Option.some.injEq]
      constructor
      · rintro (a1|⟨_,rfl,a2⟩)
        · exact back _ _ a1
        exact back _ _ a2
      intro h
      rcases Roots.two (a.roots_hold x y h ok.1) ok.2 with l|r
      · exact .inl (put_reads O (key x y a) d h l)
      exact .inr ⟨_,rfl,put_reads O (key x y a) (2*(a.roots x y (zeroFill O)).center - d) h r⟩
    exact Next.single_iff _ _

omit [DecidableEq I] in
theorem possible_iff (cs : List (Constraint I)) (T : Observations I) :
    Feasible T cs ↔ ∃ p, Realizes cs p ∧ Reads p T := by
  constructor
  · rintro ⟨D,⟨p,e,ok⟩,h⟩
    exact ⟨p,ok,fun i j d r => (e i j).trans (h i j d r)⟩
  rintro ⟨p,g,h⟩
  exact ⟨_,⟨p,fun _ _ => rfl,g⟩,h⟩

theorem branch_iff (m : Move I) (cs : List (Constraint I)) :
    Feasible O cs ↔ Feasible (apply O m).1 cs ∨
      ∃ T, (apply O m).2 = some T ∧ Feasible T cs := by
  simp only [possible_iff]
  constructor
  · rintro ⟨p,g,r⟩
    rcases (apply_iff O p m).mpr r with a | ⟨T,e,b⟩
    · exact .inl ⟨p,g,a⟩
    exact .inr ⟨T,e,p,g,b⟩
  rintro (⟨p,g,a⟩|⟨T,e,p,g,b⟩)
  · exact ⟨p,g,(apply_iff O p m).mp (.inl a)⟩
  exact ⟨p,g,(apply_iff O p m).mp (.inr ⟨T,e,b⟩)⟩

assert_kernel_only apply_iff
assert_kernel_only branch_iff
end Move
end TetraStereo.Combinatorics.UniversalStereo.Path
