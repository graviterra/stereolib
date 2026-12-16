import TetraStereo.Combinatorics.UniversalMolIdealShort
import TetraStereo.Combinatorics.UniversalMolIdealOctagonPose

/-!
# Exact ideal closure through ten ring carbons

Two uniform positive lengths and 120 degree valence angles at every
backbone carbon. E and Z are read on ring continuations. The necessity
proof already allows self-intersections and arbitrary single-bond torsions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem hexagon (s d : ℝ) : Closes s d [.Z,.Z,.Z] := by
  let a := Octagon.single 0
  let b := Octagon.single 1
  let c := -(a+b)
  have ab : Turn a b := by
    simpa only [a,b,Turn,UnitDir,real_inner_self_eq_norm_sq,Octagon.single_unit,one_pow,
      true_and,neg_div] using Octagon.adjacent 0
  have hc : UnitDir c := by
    simp only [UnitDir,c,inner_neg_left,inner_neg_right,neg_neg]
    exact ab.plus
  have bc : Turn b c := by
    refine ⟨ab.2.1,hc,?_⟩
    rw [real_inner_comm,show c = -(a+b) from rfl,inner_neg_left,ab.right]
  have ca : Turn c a := ⟨hc,ab.1,by rw [show c = -(a+b) from rfl,inner_neg_left,ab.left]⟩
  have z {u v : V} (h : Turn u v) : Frame .Z u (u+v) v :=
    (frameZ ..).mpr ⟨h.1,h.2.1,h.2.2,rfl⟩
  refine ⟨a,?_⟩
  have w : Walk s d [.Z,.Z,.Z] a a
      (step s d a (a+b)+(step s d b (b+c)+(step s d c (c+a)+0))) :=
    .cons (z ab) (.cons (z bc) (.cons (z ca) (.nil _)))
  have e : step s d a (a+b)+(step s d b (b+c)+(step s d c (c+a)+0)) = 0 := by
    simp only [step,c]
    module
  exact e ▸ w

theorem no_e (gs : List Geometry) (h : gs.count .E = 0) :
    gs = List.replicate gs.length .Z := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g
    · simp only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and]
      apply ih
      simpa using h
    · simp at h

def shortCheck (gs : List Geometry) : Bool :=
  (gs.length == 3 || gs.length == 4) && gs.count .E == 0

theorem classify {s d : ℝ} (hd : 0 < d) (hs : d < s) (gs : List Geometry)
    (h : 0 < gs.length) (small : gs.length ≤ 5) :
    Closes s d gs ↔ gs = [.Z,.Z,.Z] ∨ gs = [.Z,.Z,.Z,.Z] := by
  constructor
  · intro w
    have n := necessary hd hs h w
    have size := counts gs
    have p : gs.count .E = 0 ∧ (gs.length = 3 ∨ gs.length = 4) := by
      obtain ⟨u,v,x,y⟩ := n
      omega
    have r := no_e gs p.1
    rcases p.2 with e|e <;> rw [e] at r
    · exact .inl r
    · exact .inr r
  rintro (rfl|rfl)
  · exact hexagon s d
  exact Octagon.closes s d

theorem shortCheck_iff {s d : ℝ} (hd : 0 < d) (hs : d < s) (gs : List Geometry)
    (h : 0 < gs.length) (small : gs.length ≤ 5) :
    shortCheck gs = true ↔ Closes s d gs := by
  rw [classify hd hs gs h small]
  simp only [shortCheck,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨a,b⟩
    have r := no_e gs b
    rcases a with e|e <;> rw [e] at r
    · exact .inl r
    · exact .inr r
  rintro (rfl|rfl) <;> decide

assert_kernel_only hexagon
assert_kernel_only no_e
assert_kernel_only classify
assert_kernel_only shortCheck_iff
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal
