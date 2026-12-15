import TetraStereo.Combinatorics.UniversalBinaryStressDual

/-!
# Rational certificates suffice

Both tests on the three multipliers are strict. Their feasible set is
open, even for input vectors with irrational entries. If the two squared
lengths, inner product and squared radius are rational, verification is
a pair of rational polynomial comparisons and three sign checks.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip
open scoped InnerProductSpace

private theorem open_pass (u v : V) (r : ℝ) :
    IsOpen {x : ℝ × ℝ × ℝ | Pass u v r x.1 x.2.1 x.2.2} := by
  have x : Continuous (fun t : ℝ × ℝ × ℝ => t.1) := by fun_prop
  have y : Continuous (fun t : ℝ × ℝ × ℝ => t.2.1) := by fun_prop
  have z : Continuous (fun t : ℝ × ℝ × ℝ => t.2.2) := by fun_prop
  have d : Continuous (fun t : ℝ × ℝ × ℝ => delta t.1 t.2.1 t.2.2) := by
    unfold delta
    fun_prop
  have e : Continuous (fun t : ℝ × ℝ × ℝ => score u v r t.1 t.2.1 t.2.2) := by
    unfold score delta
    fun_prop
  exact (isOpen_lt (continuous_const (y := 1)) x).inter
    ((isOpen_lt (continuous_const (y := 0)) y).inter
      ((isOpen_lt (continuous_const (y := 0)) z).inter
        ((isOpen_lt (continuous_const (y := 0)) d).inter
          (isOpen_lt e (continuous_const (y := 0))))))

theorem stable_iff_rational {u v : V} {r : ℝ} (hr : 0 ≤ r) :
    Stable u v r ↔ ∃ a b c : ℚ, Pass u v r a b c := by
  constructor
  · intro h
    have d : DenseRange (fun x : ℚ => (x:ℝ)) := Rat.denseRange_cast
    obtain ⟨a,b,c,k⟩ := (stable_iff hr).mp h
    obtain ⟨⟨x,y,z⟩,w⟩ := (d.prodMap (d.prodMap d)).exists_mem_open
      (open_pass u v r) ⟨(a,b,c),k⟩
    exact ⟨x,y,z,w⟩
  rintro ⟨_,_,_,m⟩
  exact m.stable

def verify (xx yy xy rr a b c : ℚ) : Bool :=
  let d := 4*(a-1)*b*c-a-b-c
  decide (1 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    d*(a+b+c)*rr + b*(a+c)*xx + c*(a+b)*yy + (4*a-2)*b*c*xy < 0)

variable {u v : V} {r : ℝ} {xx yy xy rr : ℚ}

theorem verify_iff (hu : ‖u‖^2 = (xx:ℝ)) (hv : ‖v‖^2 = (yy:ℝ))
    (hxy : ⟪u,v⟫_ℝ = (xy:ℝ)) (hr : r^2 = (rr:ℝ)) (a b c : ℚ) :
    verify xx yy xy rr a b c = true ↔ Pass u v r a b c := by
  simp only [verify,decide_eq_true_eq,Pass,score,delta,hu,hv,hxy,hr]
  norm_cast

theorem stable_iff_verify (h : 0 ≤ r) (hu : ‖u‖^2 = (xx:ℝ)) (hv : ‖v‖^2 = (yy:ℝ))
    (hxy : ⟪u,v⟫_ℝ = (xy:ℝ)) (hr : r^2 = (rr:ℝ)) :
    Stable u v r ↔ ∃ a b c, verify xx yy xy rr a b c = true := by
  simp only [verify_iff hu hv hxy hr,stable_iff_rational h]

assert_kernel_only stable_iff_rational
assert_kernel_only verify_iff
assert_kernel_only stable_iff_verify
end TetraStereo.Combinatorics.Universal.Binary.Stress
