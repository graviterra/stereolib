import TetraStereo.Combinatorics.UniversalHingeMeter

/-!
# Eliminating an angle measured at a private two-arm bridge

Within each bridge, both arms have the same prescribed length. The
length and the cosine band can vary between requests. Both strict
triangle bounds are enforced even if the labels are equal or the angle
band contains a collinear case.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip UniversalStereo
open scoped InnerProductSpace

structure Linkage (I : Type) where
  a : I
  b : I
  radius : ℚ
  cosine : Band
  deriving Repr

namespace Linkage
variable {I : Type}

def span (r : ℚ) (q : ℚ) := 2*r^2*(1-q)

def squared (r : ℚ) (b : Band) : Band :=
  ⟨b.upper.map (span r),b.lower.map (span r),b.openRight,b.openLeft⟩

noncomputable def angle (r : ℚ) (d : ℝ) := 1 - d/(2*(r:ℝ)^2)

theorem squared_iff {r : ℚ} (hr : 0 < (r:ℝ)) (b : Band) (d : ℝ) :
    (squared r b).contains d ↔ b.contains (angle r d) := by
  have pos : 0 < 2*(r:ℝ)^2 := by positivity
  have lt (q : ℚ) : (span r q : ℝ) < d ↔ angle r d < q := by
    rw [angle,sub_lt_comm,lt_div_iff₀ pos]
    unfold span
    push_cast
    rw [mul_comm (1-(q:ℝ))]
  have gt (q : ℚ) : d < (span r q : ℝ) ↔ (q:ℝ) < angle r d := by
    rw [angle,lt_sub_comm,div_lt_iff₀ pos]
    unfold span
    push_cast
    rw [mul_comm (1-(q:ℝ))]
  have le (q : ℚ) : (span r q : ℝ) ≤ d ↔ angle r d ≤ q := not_lt.symm.trans
    ((not_congr (gt q)).trans not_lt)
  have ge (q : ℚ) : d ≤ (span r q : ℝ) ↔ (q:ℝ) ≤ angle r d := not_lt.symm.trans
    ((not_congr (lt q)).trans not_lt)
  rw [Band.contains,Band.contains,and_comm]
  constructor <;> rintro ⟨x,y⟩ <;> constructor <;>
    cases a : b.lower <;> cases c : b.upper <;>
    simp only [squared,a,c,Option.map_none,Option.map_some,le,ge,lt,gt] at x y ⊢ <;> assumption

def tests (e : Linkage I) : List (Constraint I) :=
  [.nonbond e.a e.b ⟨some 0,some (2*e.radius),true,true⟩,
   .dot e.a e.b e.a (squared e.radius e.cosine)]

def SpanFits (e : Linkage I) (p : I → V) :=
  0 < ‖p e.a - p e.b‖ ∧ ‖p e.a - p e.b‖ < 2*(e.radius:ℝ) ∧
    e.cosine.contains (angle e.radius (‖p e.a - p e.b‖^2))

def Ends (p : I → V) (e : Linkage I) := (p e.a,p e.b)

def Arms (p : I → V) (e : Linkage I) (x : V) :=
  ‖x-p e.a‖ = (e.radius:ℝ) ∧ ‖x-p e.b‖ = (e.radius:ℝ)

def Fits (p : I → V) (e : Linkage I) (x : V) :=
  Arms p e x ∧ Bend e.cosine (p e.a-x) (p e.b-x)

theorem tests_iff (e : Linkage I) (p : I → V) : p ∈ passes e.tests ↔ e.SpanFits p := by
  simp only [passes,Set.mem_setOf_eq,tests,List.forall_mem_cons,List.not_mem_nil,
    IsEmpty.forall_iff,implies_true,and_true,Constraint.Holds,real_inner_self_eq_norm_sq]
  have u : (Band.mk (some 0) (some (2*e.radius)) true true).contains ‖p e.a - p e.b‖ ↔
      0 < ‖p e.a - p e.b‖ ∧ ‖p e.a - p e.b‖ < 2*(e.radius:ℝ) := by simp [Band.contains]
  rw [u,SpanFits,and_assoc]
  exact and_congr_right fun a => and_congr_right fun b =>
    squared_iff (r:=e.radius) (by linarith) _ _

theorem angle_iff (e : Linkage I) (p : I → V) (x : V) (hr : 0 < (e.radius:ℝ))
    (a : Arms p e x) :
    Bend e.cosine (p e.a-x) (p e.b-x) ↔
      e.cosine.contains (angle e.radius (‖p e.a-p e.b‖^2)) := by
  have g := (norm_sub_rev _ _).trans a.1
  have k := (norm_sub_rev _ _).trans a.2
  rw [Bend,g,k,and_iff_right (mul_pos hr hr)]
  rw [angle,← sub_sub_sub_cancel_right (p e.a) (p e.b) x,norm_sub_sq_real,g,k]
  field_simp
  ring_nf

assert_kernel_only squared_iff
assert_kernel_only tests_iff
assert_kernel_only angle_iff
end Linkage
end TetraStereo.Combinatorics.Universal.Hinge
