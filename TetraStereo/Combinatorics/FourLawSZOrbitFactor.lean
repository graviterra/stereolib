import TetraStereo.Combinatorics.FourLawSZOrbitRows

/-! Ordered or exchanged affine coefficients from the four-point form. -/
namespace TetraStereo.Four.Rotate
noncomputable section
set_option maxHeartbeats 1500000
variable {F I : Type*} [Field F] [CharZero F]
variable {u v w z : I → F} {c : F}

def Mixed (u v : I → F) (i j : I) := u i * v j + v i * u j

theorem scalar_second (mix : ∀ i j, Mixed w z i j = c * Mixed u v i j)
    (i : I) (wi : w i ≠ 0) (a : F) (wa : ∀ j, w j = a * u j) :
    ∃ e, a * e = c ∧ ∀ j, z j = e * v j := by
  have an : a ≠ 0 := by intro eq; simp [wa,eq] at wi
  have un : u i ≠ 0 := by intro eq; simp [wa,eq] at wi
  have m := mix i i
  simp only [Mixed,wa] at m
  have eq : a * z i = c * v i := by
    apply mul_left_cancel₀ un
    linear_combination m / 2
  refine ⟨c/a,mul_div_cancel₀ c an,?_⟩
  intro j
  have q := mix i j
  simp only [Mixed,wa] at q
  rw [div_mul_eq_mul_div,eq_div_iff an]
  apply mul_left_cancel₀ un
  linear_combination q - u j * eq

def Factors (u v w z : I → F) (c : F) : Prop :=
  ∃ a e, a * e = c ∧ (∀ j, w j = a * u j) ∧ ∀ j, z j = e * v j

theorem mixed_factors (mix : ∀ i j, Mixed w z i j = c * Mixed u v i j)
    (cn : c ≠ 0) (i : I) (wi : w i ≠ 0)
    (hu : ∃ j, u j ≠ 0) (hv : ∃ j, v j ≠ 0) : Factors u v w z c ∨ Factors v u w z c := by
  let X (j : I) := w i * u j - w j * u i
  let Y (j : I) := w i * v j - w j * v i
  have orth (j k : I) : X j * Y k + Y j * X k = 0 := by
    apply mul_left_cancel₀ cn
    unfold X Y
    unfold Mixed at mix
    linear_combination -(w i)^2 * mix j k + w i*w k * mix j i +
      w i*w j * mix i k - w j*w k * mix i i
  have alt : (∀ j, X j = 0) ∨ ∀ j, Y j = 0 := by
    by_cases all : ∀ j, X j = 0
    · exact Or.inl all
    push Not at all
    obtain ⟨j,hj⟩ := all
    have zero : Y j = 0 := by
      apply mul_left_cancel₀ hj
      linear_combination orth j j / 2
    right
    intro k
    apply mul_left_cancel₀ hj
    linear_combination orth j k - X k * zero
  have live (q r : I → F) (eq : ∀ j k, Mixed w z j k = c * Mixed q r j k)
      (rel : ∀ j, w i * q j - w j * q i = 0) (nq : ∃ j, q j ≠ 0) : Factors q r w z c := by
    obtain ⟨k,hk⟩ := nq
    have qi : q i ≠ 0 := by
      intro zero
      have bad := rel k
      rw [zero,mul_zero,sub_zero] at bad
      exact mul_ne_zero wi hk bad
    have wa (j : I) : w j = w i / q i * q j := by
      rw [div_mul_eq_mul_div,eq_div_iff qi]
      linear_combination -rel j
    obtain ⟨e,he,hz⟩ := scalar_second eq i wi _ wa
    exact ⟨_,e,he,wa,hz⟩
  rcases alt with l | r
  · left
    exact live u v mix l hu
  · right
    exact live v u (fun j k => by rw [mix]; unfold Mixed; ring) r hv


def Project (d : I → F) (i : I) (q : I → F) (j : I) := d i * q j - d j * q i

def AffineFactors (d u v w z : I → F) (c : F) : Prop :=
  ∃ a b e f, a * e = c ∧ (∀ j, w j = a * u j + b * d j) ∧ ∀ j, z j = e * v j + f * d j

omit [CharZero F] in
theorem lift_factors (d : I → F) (i : I) (di : d i ≠ 0)
    (s : Factors (Project d i u) (Project d i v) (Project d i w) (Project d i z) c) :
    AffineFactors d u v w z c := by
  obtain ⟨a,e,eq,p,q⟩ := s
  have lift (r t : I → F) (l : F) (h : ∀ j, Project d i r j = l * Project d i t j)
      (j : I) : r j = l * t j + (r i - l * t i)/d i * d j := by
    unfold Project at h
    field_simp
    linear_combination h j
  exact ⟨a,_,e,_,eq,lift w u a p,lift z v e q⟩

/-- At a fixed first vertex the mixed four-point identities imply ordered
or exchanged affine laws. The three independence hypotheses mean the
columns remain nonzero after quotienting by the difference column. -/
theorem affine_factors {d j j' : I → F}
    (mix : ∀ x y, Mixed d j' x y + Mixed w z x y =
      c * (Mixed d j x y + Mixed u v x y))
    (cn : c ≠ 0) (i : I) (di : d i ≠ 0)
    (hu : ¬ ∃ a, ∀ x, u x = a * d x)
    (hv : ¬ ∃ a, ∀ x, v x = a * d x)
    (hw : ¬ ∃ a, ∀ x, w x = a * d x) :
    AffineFactors d u v w z c ∨ AffineFactors d v u w z c := by
  have live (q : I → F) (hq : ¬ ∃ a, ∀ x, q x = a * d x) :
      ∃ x, Project d i q x ≠ 0 := by
    by_contra! zero
    apply hq
    refine ⟨q i / d i,?_⟩
    intro x
    rw [div_mul_eq_mul_div,eq_div_iff di]
    unfold Project at zero
    linear_combination zero x
  have proj (x y : I) :
      Mixed (Project d i w) (Project d i z) x y =
        c * Mixed (Project d i u) (Project d i v) x y := by
    unfold Mixed at mix ⊢
    unfold Project
    linear_combination d i^2 * mix x y - d i*d y * mix x i -
      d i*d x * mix i y + d x*d y * mix i i
  obtain ⟨x,hx⟩ := live w hw
  exact (mixed_factors proj cn x hx (live u hu) (live v hv)).imp
    (lift_factors d i di) (lift_factors d i di)

assert_kernel_only scalar_second
assert_kernel_only mixed_factors
assert_kernel_only lift_factors
assert_kernel_only affine_factors
#print axioms affine_factors
end
end TetraStereo.Four.Rotate
