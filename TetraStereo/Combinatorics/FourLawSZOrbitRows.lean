import TetraStereo.Combinatorics.FourLawSZOrbitLaw

/-! Affine row transport and the extended Cayley identity of FOURROT §2.
All entries are kept in the coefficient field until the last step. -/
namespace TetraStereo.Four.Rotate
noncomputable section
set_option maxHeartbeats 1000000

variable {G F : Type*} [Group G] [Field F] [CharZero F]
variable {D J U V : G → G → F} {a b e f : G → F} {h : G}

/-- The ordered factorization and invariance of the mixed four-point form.
Both signs are represented by the same structure, exchanging the last two
columns and their coefficient pairs. -/
structure Rows (h : G) (D J U V : G → G → F) (a b e f : G → F) : Prop where
  liveD : ∀ x, ∃ y, D x y ≠ 0
  liveA : ∀ x, a x ≠ 0
  liveE : ∀ x, e x ≠ 0
  symD : ∀ x y, D x y = D y x
  symJ : ∀ x y, J x y = J y x
  symU : ∀ x y, U x y = U y x
  symV : ∀ x y, V x y = V y x
  norm : ∀ x y, D x y * J x y + U x y * V x y = 0
  fix : ∀ x y, D (h*x) (h*y) = D x y
  lawU : ∀ x y, U (h*x) (h*y) = a x * U x y + b x * D x y
  lawV : ∀ x y, V (h*x) (h*y) = e x * V x y + f x * D x y
  mixed : ∀ x y z,
    D (h*x) (h*y) * J (h*x) (h*z) + J (h*x) (h*y) * D (h*x) (h*z)
      + U (h*x) (h*y) * V (h*x) (h*z) + V (h*x) (h*y) * U (h*x) (h*z)
    = a x * e x * (D x y * J x z + J x y * D x z + U x y * V x z + V x y * U x z)

omit [CharZero F] in
theorem Rows.swap (t : Rows h D J U V a b e f) : Rows h D J V U e f a b := by
  refine ⟨t.liveD,t.liveE,t.liveA,t.symD,t.symJ,t.symV,t.symU,?_,t.fix,t.lawV,t.lawU,?_⟩
  · intro x y
    rw [mul_comm (V x y),t.norm]
  · intro x y z
    linear_combination t.mixed x y z

theorem Rows.lawJ (t : Rows h D J U V a b e f) (x y : G) :
    J (h*x) (h*y) = a x * e x * J x y - a x * f x * U x y
      - b x * e x * V x y - b x * f x * D x y := by
  let W (u : G) := J (h*x) (h*u) - (a x * e x * J x u - a x * f x * U x u
      - b x * e x * V x u - b x * f x * D x u)
  have eq (u v : G) : D x u * W v + W u * D x v = 0 := by
    have m := t.mixed x u v
    simp only [t.fix,t.lawU,t.lawV] at m
    dsimp only [W]
    linear_combination m
  obtain ⟨z,hz⟩ := t.liveD x
  have zero : W z = 0 := by
    apply (mul_eq_zero.mp (show D x z * W z = 0 by linear_combination eq z z / 2)).resolve_left hz
  have q := eq z y
  rw [zero,zero_mul,add_zero] at q
  exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left hz)

/-- The two scalar equations for the Cayley identity, including D = 0. -/
theorem Rows.compare (t : Rows h D J U V a b e f) (x y : G)
    (nonreal : D x y ≠ 0 ∨ U x y ≠ 0 ∨ V x y ≠ 0) :
    (a x - a y) * U x y = (b y - b x) * D x y ∧
    (a x - a y) * J x y = (b x - b y) * V x y := by
  have first : (a x - a y) * U x y = (b y - b x) * D x y := by
    have q := t.symU (h*x) (h*y)
    rw [t.lawU,t.lawU,t.symU y x,t.symD y x] at q
    linear_combination q
  refine ⟨first,?_⟩
  by_cases d : D x y = 0
  · by_cases v : V x y = 0
    · have u := (nonreal.resolve_left (not_not.mpr d)).resolve_right (not_not.mpr v)
      rw [d,mul_zero] at first
      rw [(mul_eq_zero.mp first).resolve_right u,v,zero_mul,mul_zero]
    have r := t.symV (h*x) (h*y)
    rw [t.lawV,t.lawV,t.symV y x,t.symD y x,d,mul_zero,mul_zero,add_zero,add_zero] at r
    have ee := mul_right_cancel₀ v r
    have u : U x y = 0 := by
      have q := t.norm x y
      rw [d,zero_mul,zero_add] at q
      exact (mul_eq_zero.mp q).resolve_right v
    have q := t.symJ (h*x) (h*y)
    rw [t.lawJ,t.lawJ,t.symV y x,t.symU y x,t.symD y x,t.symJ y x,d,u,ee] at q
    apply mul_left_cancel₀ (t.liveE y)
    linear_combination q
  · apply mul_left_cancel₀ d
    linear_combination (a x - a y) * t.norm x y - V x y * first

variable {K : Type*} [Field K]

/-- For the positive sign take X, Y to be the two triple products, and
for the other sign conjugate the second product.  The only excluded
case is equality of real products. -/
theorem Rows.cayley (t : Rows h D J U V a b e f) (x y : G)
    (ι : F →+* K) (i X Y : K) (sq : i^2 = -1) (nz : Y ≠ 0)
    (sum : X + Y = ι (J x y) + i * ι (U x y))
    (diff : X - Y = ι (D x y) + i * ι (V x y))
    (nonreal : D x y ≠ 0 ∨ U x y ≠ 0 ∨ V x y ≠ 0) :
    -i * ι (a x - a y) * (X/Y + 1) = ι (b y - b x) * (X/Y - 1) := by
  obtain ⟨q,r⟩ := t.compare x y nonreal
  have q' := congrArg ι q
  have r' := congrArg ι r
  rw [map_mul,map_mul] at q'
  rw [map_mul,map_mul,← neg_sub (b y) (b x),map_neg] at r'
  rw [div_add_one nz,div_sub_one nz,← mul_div_assoc,← mul_div_assoc,sum,diff]
  congr 1
  linear_combination q' - i * r' - ι (a x - a y) * ι (U x y) * sq

assert_kernel_only Rows.swap
assert_kernel_only Rows.lawJ
assert_kernel_only Rows.compare
assert_kernel_only Rows.cayley
#print axioms Rows.cayley
end
end TetraStereo.Four.Rotate
