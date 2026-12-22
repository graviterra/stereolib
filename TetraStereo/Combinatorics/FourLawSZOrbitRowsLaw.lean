import TetraStereo.Combinatorics.FourLawSZOrbitRows

/-! From the mixed form and its ordered factorization to invariance of
all four real columns on odd prime orbits, and the order-eight obstruction. -/
namespace TetraStereo.Four.Rotate
noncomputable section
open Finset
set_option maxHeartbeats 1000000
variable {G F K : Type*} [Group G] [Field F] [Field K]
variable {D J U V : G → G → F} {a b e f : G → F} {h : G} {n m : ℕ}

/-- Nonproportionality alone identifies the slope product after an orbit. -/
theorem Rows.product (t : Rows h D J U V a b e f) (x : G) (s : F)
    (indep : ¬ ∃ c, ∀ y, U x y = c * D x y)
    (close : ∀ y, U (h^n*x) (h^n*y) = s * U x y) :
    (∏ i ∈ range n, a (h^i*x)) = s := by
  have aux (j : ℕ) : ∃ c, ∀ y, U (h^j*x) (h^j*y) =
      (∏ i ∈ range j, a (h^i*x)) * U x y + c * D x y ∧ D (h^j*x) (h^j*y) = D x y := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨c,hc⟩ := ih
      refine ⟨a (h^j*x)*c + b (h^j*x),?_⟩
      intro y
      rw [pow_succ',mul_assoc,mul_assoc,t.fix,t.lawU,(hc y).1,(hc y).2,prod_range_succ]
      exact ⟨by ring,rfl⟩
  obtain ⟨c,hc⟩ := aux n
  by_contra ne
  apply indep
  refine ⟨c / (s - ∏ i ∈ range n, a (h^i*x)),?_⟩
  intro y
  have q := (hc y).1
  rw [close] at q
  rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr (Ne.symm ne))]
  linear_combination q

variable [HasDistribNeg G] {ι : F →+* K} {σ : K ≃+* K}

structure Equivariance (h : G) (a b : G → F) (ι : F →+* K) (σ : K ≃+* K) : Prop where
  even : ∀ x, a (-x) = a x
  odd : ∀ x, b (-x) = -b x
  galA : ∀ x, ι (a (h*x)) = σ (ι (a x))
  galB : ∀ x, ι (b (h*x)) = σ (ι (b x))

structure Triangles (h : G) (D J : G → G → F) : Prop where
  plus : ∀ x, D x (h*x) ≠ 0
  minus : ∀ x, D x (-(h*x)) ≠ 0
  real : ∀ x, J x (h*x) ≠ 0

theorem Rows.transport (t : Rows h D J U V a b e f) (q : Equivariance h a b ι σ)
    (w : Triangles h D J) : Transport h a b (fun x y => U x y / D x y) ι σ := by
  refine ⟨t.liveA,?_,q.even,q.odd,q.galA,q.galB,?_,?_⟩
  · intro x
    apply div_ne_zero _ (w.plus x)
    intro zero
    have bad := t.norm x (h*x)
    rw [zero,zero_mul,add_zero] at bad
    exact mul_ne_zero (w.plus x) (w.real x) bad
  · intro x y
    rw [t.symU x y,t.symD x y]
  · intro x y allowed
    have nz : D x y ≠ 0 := by
      rcases allowed with r | r | r | r
      · rw [r]; exact w.plus x
      · rw [r]; exact w.minus x
      · rw [t.symD x y,r]; exact w.plus y
      · rw [t.symD x y,r]; exact w.minus y
    rw [t.lawU,t.fix]
    field_simp

variable [LinearOrder F] [IsStrictOrderedRing F] [CharZero K]
variable {z : G → G → F}

omit [CharZero K] in
theorem Transport.zero_intercept (t : Transport h a b z ι σ)
    (odd : Odd n) (cycle : h^n = 1) (one : ∀ x, a x = 1) (x : G) : b x = 0 := by
  have aux (j : ℕ) : b (h^j*x) = (-1)^j * b x := by
    induction j with
    | zero => simp
    | succ j ih =>
      have q := ((t.signed x).neg j).trans ((t.signed x).minus j).symm
      simp only [one,one_mul] at q
      rw [pow_succ (-1:F)]
      linear_combination q - ih
  have r := aux n
  rw [cycle,one_mul,odd.neg_one_pow,neg_one_mul] at r
  linear_combination r / 2

theorem Rows.odd_full [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    (t : Rows h D J U V a b e f) (q : Equivariance h a b ι σ)
    (r : Equivariance h e f ι σ) (w : Triangles h D J)
    (prime : n.Prime) (large : 5 ≤ n) (disjoint : m.Coprime n) (cycle : h^n = 1)
    (left : ∀ x, ¬ ∃ c, ∀ y, U x y = c * D x y)
    (right : ∀ x, ¬ ∃ c, ∀ y, V x y = c * D x y) :
    ∀ x y, D (h*x) (h*y) = D x y ∧ J (h*x) (h*y) = J x y ∧
      U (h*x) (h*y) = U x y ∧ V (h*x) (h*y) = V x y := by
  have u := t.transport q w
  have v := t.swap.transport r w
  have ha (x : G) : a x = 1 := u.odd_slope prime large disjoint cycle x
    (t.product x 1 (left x) (by simp [cycle]))
  have he (x : G) : e x = 1 := v.odd_slope prime large disjoint cycle x
    (t.swap.product x 1 (right x) (by simp [cycle]))
  have odd := prime.odd_of_ne_two (by omega)
  have hb := u.zero_intercept odd cycle ha
  have hf := v.zero_intercept odd cycle he
  intro x y
  simp [t.fix,t.lawJ,t.lawU,t.lawV,ha,he,hb,hf]

theorem Rows.no_eight {p : ℕ} [NeZero (4*p)] [IsCyclotomicExtension {4*p} ℚ K]
    (t : Rows h D J U V a b e f) (q : Equivariance h a b ι σ)
    (w : Triangles h D J) (odd : Odd p) (cycle : h^4 = -1)
    (neg : ∀ x y, U (-x) (-y) = -U x y) (x : G)
    (left : ¬ ∃ c, ∀ y, U x y = c * D x y) : False := by
  exact (t.transport q w).no_eight odd cycle x
    (t.product x (-1) left (by simp [cycle,neg]))


omit [CharZero K] in
theorem Rows.order_four (t : Rows h D J U V a b e f) (q : Equivariance h a b ι σ)
    (w : Triangles h D J) (cycle : h^2 = -1)
    (neg : ∀ x y, U (-x) (-y) = -U x y) (x : G)
    (left : ¬ ∃ c, ∀ y, U x y = c * D x y) :
    a x * a (h*x) = -1 ∧ b x ≠ 0 := by
  have prod : a x * a (h*x) = -1 := by
    have r := t.product (n := 2) x (-1) left (by simp [cycle,neg])
    simpa [prod_range_succ] using r
  refine ⟨prod,?_⟩
  intro zero
  have s := (t.transport q w).signed x
  have z : b (h^0*x) = 0 := by simpa
  have eq := (s.pos 0).trans (s.plus 0).symm
  rw [z,s.sameZero 0 z,add_zero,add_zero] at eq
  have same : a x = a (h*x) := by simpa using mul_right_cancel₀ (s.usable 0) eq
  rw [← same,← sq] at prod
  exact (not_lt_of_ge (sq_nonneg (a x))) (by rw [prod]; exact neg_one_lt_zero)

assert_kernel_only Rows.product
assert_kernel_only Rows.transport
assert_kernel_only Transport.zero_intercept
assert_kernel_only Rows.odd_full
assert_kernel_only Rows.no_eight
assert_kernel_only Rows.order_four
#print axioms Rows.odd_full
#print axioms Rows.no_eight
#print axioms Rows.order_four
end
end TetraStereo.Four.Rotate
