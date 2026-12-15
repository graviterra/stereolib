import TetraStereo.Combinatorics.UniversalChoiceReflectionGap
import TetraStereo.Combinatorics.UniversalFlipSeven

/-!
# Rational shortcut on the six squared distances of a realized tetrahedron

Use the existing six-distance order AB, AC, AX, BC, BX, CX. The shortcut
is conditional on the first four sites realizing those distances. A
zero determinant must defer to a general solver. When it is positive,
the gap detects coincidence exactly and the two rational coefficients
give the other intersection in any affine coordinate representation.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open HexagonStrip
open scoped InnerProductSpace
open HexagonCage.Runtime

structure ReflectionRule where
  gram : ℚ
  h : ℚ
  k : ℚ
  gap : ℚ
  deriving Repr, DecidableEq

def reflectionRuleM (s : Flip.Six) : Meter ReflectionRule :=
  (unitOp ((s.ab+s.ac-s.bc)/2)).next fun m =>
  (unitOp (s.ab*s.ac-m*m)).next fun d =>
  (unitOp (s.ab+s.ad-s.bd)).next fun p =>
  (unitOp (s.ac+s.ad-s.cd)).next fun q =>
  (unitOp ((s.ac*p-m*q)/d)).next fun h =>
  (unitOp ((s.ab*q-m*p)/d)).next fun k =>
  unitOp ⟨d,h,k,4*s.ad - (h*p + k*q)⟩

/-- Seven fixed-arity local calculations and six control steps. -/
theorem reflectionRuleM_steps (s : Flip.Six) : (reflectionRuleM s).steps = 13 := rfl

def reflectionRule (s : Flip.Six) := (reflectionRuleM s).out

def ReflectionRule.applyQ (r : ReflectionRule) (a b c x : Fin 3 → ℚ) : Fin 3 → ℚ :=
  fun i => 2 * a i - x i + r.h * (b i - a i) + r.k * (c i - a i)

def ReflectionRule.active (r : ReflectionRule) := decide (0 < r.gram ∧ 0 < r.gap)

noncomputable def ReflectionRule.applyR (r : ReflectionRule) (a b c x : V) :=
  (2:ℝ) • a - x + (r.h : ℝ) • (b-a) + (r.k : ℝ) • (c-a)

def ReadsSix (s : Flip.Six) (a b c x : V) : Prop :=
  (s.ab:ℝ) = ‖b-a‖^2 ∧ (s.ac:ℝ) = ‖c-a‖^2 ∧ (s.ad:ℝ) = ‖x-a‖^2 ∧
  (s.bc:ℝ) = ‖b-c‖^2 ∧ (s.bd:ℝ) = ‖x-b‖^2 ∧ (s.cd:ℝ) = ‖x-c‖^2

variable {s : Flip.Six} {a b c x : V}

theorem reflectionRule_spec (reads : ReadsSix s a b c x) :
    ((reflectionRule s).gram : ℝ) = reflectionGram a b c ∧
    (reflectionRule s).applyR a b c x = reflected a b c x ∧
    ((reflectionRule s).gap : ℝ) = reflectionGap a b c x := by
  obtain ⟨ab,ac,ax,bc,bx,cx⟩ := reads
  simp only [reflectionRule,reflectionRuleM,ReflectionRule.applyR,Meter.next,unitOp,
    Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,ab,ac,ax,bc,bx,cx,
    reflectionGram,reflectionWeight,reflectionDot,reflected,reflectionGap,
    norm_sub_rev c b,← sq,Rat.cast_pow,add_comm (‖c-a‖^2) (‖b-a‖^2),true_and]
  ring

theorem reflectionRule_active (reads : ReadsSix s a b c x) :
    (reflectionRule s).active = true ↔ 0 < reflectionGram a b c ∧
      ∃ y, x ≠ y ∧ ‖x-a‖^2 = ‖y-a‖^2 ∧ ‖x-b‖^2 = ‖y-b‖^2 ∧ ‖x-c‖^2 = ‖y-c‖^2 := by
  obtain ⟨g,_,r⟩ := reflectionRule_spec reads
  rw [ReflectionRule.active,decide_eq_true_eq]
  have hg : 0 < (reflectionRule s).gram ↔ 0 < reflectionGram a b c := by
    rw [← g]
    exact_mod_cast Iff.rfl
  rw [hg]
  apply and_congr_right
  intro h
  rw [other_site_iff h.ne',← r]
  exact_mod_cast Iff.rfl

theorem reflectionRule_unique (reads : ReadsSix s a b c x)
    (active : (reflectionRule s).active = true) (y : V) :
    (x ≠ y ∧ ‖x-a‖^2 = ‖y-a‖^2 ∧ ‖x-b‖^2 = ‖y-b‖^2 ∧ ‖x-c‖^2 = ‖y-c‖^2) ↔
      y = (reflectionRule s).applyR a b c x := by
  obtain ⟨d,z,hz,ha,hb,hc⟩ := (reflectionRule_active reads).mp active
  rw [(reflectionRule_spec reads).2.1,← reflection_eq hz ha hb hc d.ne']
  constructor
  · rintro ⟨ne,ra,rb,rc⟩
    exact (reflection_eq ne ra rb rc d.ne').trans (reflection_eq hz ha hb hc d.ne').symm
  rintro rfl
  exact ⟨hz,ha,hb,hc⟩

noncomputable def reflectionSpace (a : Fin 3 → ℚ) : V := WithLp.toLp 2 fun i => (a i : ℝ)

theorem ReflectionRule.applyQ_real (r : ReflectionRule) (a b c x : Fin 3 → ℚ) :
    reflectionSpace (r.applyQ a b c x) =
      r.applyR (reflectionSpace a) (reflectionSpace b) (reflectionSpace c) (reflectionSpace x) := by
  ext i
  simp [applyR,reflectionSpace,applyQ]

#guard reflectionRule ⟨1,1,1,1,1,1⟩ == ⟨3/4,2/3,2/3,8/3⟩
#guard !(reflectionRule ⟨1,1,2,2,1,1⟩).active
#guard !(reflectionRule ⟨1,4,1,1,2,5⟩).active

assert_kernel_only reflectionRuleM_steps
assert_kernel_only reflectionRule_spec
assert_kernel_only reflectionRule_active
assert_kernel_only reflectionRule_unique
assert_kernel_only ReflectionRule.applyQ_real

end TetraStereo.Combinatorics.Universal.Choice
