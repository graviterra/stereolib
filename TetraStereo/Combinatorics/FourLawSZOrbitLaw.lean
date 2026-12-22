import TetraStereo.Combinatorics.FourLawSZOrbitField
import Mathlib.Algebra.Ring.Units

/-! From affine actions at both orientations of the triangles to invariance
of the pair modulus along the step orbit. -/
namespace TetraStereo.Four.Rotate
noncomputable section
open Finset
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K] [CharZero K] {m n : ℕ}
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable {A B P M : ℕ → F}

/-- It is enough to map the real coefficient field into the cyclotomic
field. No real order on the latter is needed. -/
theorem Signed.odd_slope [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    (s : Signed A B P M) (embed : F →+* K)
    (prime : n.Prime) (large : 5 ≤ n) (disjoint : m.Coprime n)
    (conjugate : ∀ i, A i = A (i+1) ↔ A (i+1) = A (i+2))
    (last : A n = A 0) (norm : (∏ i ∈ range n, A i) = 1) : A 0 = 1 := by
  have adj (i : ℕ) : A 0 = A 1 ↔ A i = A (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih.trans (conjugate i)
  by_cases base : A 0 = A 1
  · have all (i : ℕ) : A i = A 0 := by
      induction i with
      | zero => rfl
      | succ i ih => exact ((adj i).mp base).symm.trans ih
    have odd : Odd n := prime.odd_of_ne_two (by omega)
    have p : A 0 ^ n = 1 := by simpa only [all,prod_const,card_range] using norm
    exact odd.pow_inj.mp (p.trans (one_pow n).symm)
  obtain ⟨c,d,r,_⟩ := s.recurrence (fun i e => base ((adj i).mpr e))
  exfalso
  apply no_prime_cycle (A := fun i => embed (A i)) (c := embed c) (d := embed d)
    prime large disjoint
  · intro i
    rw [← map_mul,r,map_sub,map_mul]
  · exact fun h => s.nz 0 (embed.injective (h.trans (map_zero embed).symm))
  · exact fun h => base (embed.injective h)
  · exact congrArg embed last
  · rw [← map_prod,norm,map_one]

theorem Signed.no_eight {p : ℕ} [NeZero (4*p)] [IsCyclotomicExtension {4*p} ℚ K]
    (s : Signed A B P M) (embed : F →+* K) (odd : Odd p)
    (conjugate : ∀ i, A i = A (i+1) ↔ A (i+1) = A (i+2))
    (last : A 4 = A 0) (prod : (∏ i ∈ range 4, A i) = -1)
    (neg : B 4 = -B 0) : False := by
  have adj (i : ℕ) : A 0 = A 1 ↔ A i = A (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => exact ih.trans (conjugate i)
  have base : A 0 ≠ A 1 := by
    intro e
    have e1 := (adj 1).mp e
    have e2 := (adj 2).mp e
    simp only [prod_range_succ,prod_range_zero,one_mul,← e2,← e1,← e] at prod
    have bad : ((A 0)^2)^2 = -1 := by linear_combination prod
    exact (not_lt_of_ge (sq_nonneg ((A 0)^2))) (by rw [bad]; exact neg_one_lt_zero)
  obtain ⟨c,hc⟩ := s.square_two (fun i e => base ((adj i).mpr e)) last prod neg
  exact no_square_two odd (embed c) (by rw [← map_pow,hc,map_ofNat])

variable {G : Type*} [Group G] [HasDistribNeg G]
variable {h : G} {a b : G → F} {z : G → G → F}
variable {ι : F →+* K} {σ : K ≃+* K}

/-- The affine action is needed only on the two signed triangles and on
the triangles obtained by exchanging their first and second entries. -/
structure Transport (h : G) (a b : G → F) (z : G → G → F)
    (ι : F →+* K) (σ : K ≃+* K) : Prop where
  live : ∀ x, a x ≠ 0
  usable : ∀ x, z x (h*x) ≠ 0
  even : ∀ x, a (-x) = a x
  odd : ∀ x, b (-x) = -b x
  galA : ∀ x, ι (a (h*x)) = σ (ι (a x))
  galB : ∀ x, ι (b (h*x)) = σ (ι (b x))
  symm : ∀ x y, z x y = z y x
  law : ∀ x y, (y = h*x ∨ y = -(h*x) ∨ x = h*y ∨ x = -(h*y)) →
    z (h*x) (h*y) = a x * z x y + b x

omit [CharZero K] [LinearOrder F] [IsStrictOrderedRing F] in
theorem Transport.compare (t : Transport h a b z ι σ) (x : G) (i : ℕ) :
    a (h^i*x) = a (h^(i+1)*x) ↔ a (h^(i+1)*x) = a (h^(i+2)*x) := by
  have next (i : ℕ) : ι (a (h^(i+1)*x)) = σ (ι (a (h^i*x))) := by
    rw [pow_succ',mul_assoc,t.galA]
  have both : σ (ι (a (h^i*x))) = σ (ι (a (h^(i+1)*x))) ↔ ι (a (h^i*x)) = ι (a (h^(i+1)*x)) := σ.injective.eq_iff
  rw [← next (i+1),← next i,ι.injective.eq_iff,ι.injective.eq_iff] at both
  exact both.symm

omit [CharZero K] [LinearOrder F] [IsStrictOrderedRing F] in
theorem Transport.signed (t : Transport h a b z ι σ) (x : G) :
    Signed (fun i => a (h^i*x)) (fun i => b (h^i*x))
      (fun i => z (h^i*x) (h^(i+1)*x)) (fun i => z (h^i*x) (-(h^(i+1)*x))) := by
  have nx (i : ℕ) : h^(i+1)*x = h*(h^i*x) := by rw [pow_succ',mul_assoc]
  constructor
  · intro i; exact t.live _
  · intro i; rw [nx]; exact t.usable _
  · intro i e
    apply ι.injective
    rw [nx,t.galB,e,map_zero,map_zero]
  · intro i
    rw [nx (i+1),nx i,t.law _ _ (.inl rfl)]
  · intro i
    rw [nx (i+1),nx i,← mul_neg h (h*(h^i*x)),t.law (h^i*x) (-(h*(h^i*x))) (.inr (.inl rfl))]
  · intro i
    rw [nx (i+1),nx i,t.symm (h^i*x) (h*(h^i*x)),t.symm (h*(h^i*x)) (h*(h*(h^i*x))),
      t.law (h*(h^i*x)) (h^i*x) (.inr (.inr (.inl rfl)))]
  · intro i
    rw [nx (i+1),nx i,t.symm (h^i*x) (-(h*(h^i*x))),t.symm (h*(h^i*x)) (-(h*(h*(h^i*x)))),← mul_neg h (h*(h^i*x)),
      t.law (-(h*(h^i*x))) (h^i*x) (.inr (.inr (.inr rfl))),t.even,t.odd,sub_eq_add_neg]

theorem Transport.odd_slope [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    (t : Transport h a b z ι σ) (prime : n.Prime) (large : 5 ≤ n)
    (disjoint : m.Coprime n) (cycle : h^n = 1) (x : G)
    (norm : (∏ i ∈ range n, a (h^i*x)) = 1) : a x = 1 := by
  have e := (t.signed x).odd_slope ι prime large disjoint (t.compare x)
    (by rw [cycle,pow_zero]) norm
  simpa using e

theorem Transport.no_eight {p : ℕ} [NeZero (4*p)] [IsCyclotomicExtension {4*p} ℚ K]
    (t : Transport h a b z ι σ) (odd : Odd p) (cycle : h^4 = -1) (x : G)
    (norm : (∏ i ∈ range 4, a (h^i*x)) = -1) : False := by
  exact (t.signed x).no_eight ι odd (t.compare x) (by simp [cycle,t.even]) norm
    (by simp [cycle,t.odd])


omit [HasDistribNeg G] [LinearOrder F] [IsStrictOrderedRing F] in
/-- The product of slopes is read off by iterating on any vector in the
kernel of the invariant coordinate on which the moving coordinate is live. -/
theorem slope_product {V : Type*} (R : V → V) (U D : G → V → F)
    (invar : ∀ x v, D (h*x) (R v) = D x v)
    (affine : ∀ x v, U (h*x) (R v) = a x * U x v + b x * D x v)
    (x : G) (v : V) (ker : D x v = 0) (live : U x v ≠ 0)
    (sign : F) (close : U (h^n*x) (R^[n] v) = sign * U x v) :
    (∏ i ∈ range n, a (h^i*x)) = sign := by
  have aux (j : ℕ) : D (h^j*x) (R^[j] v) = 0 ∧
      U (h^j*x) (R^[j] v) = (∏ i ∈ range j, a (h^i*x)) * U x v := by
    induction j with
    | zero => simp [ker]
    | succ j ih =>
      rw [pow_succ',mul_assoc,Function.iterate_succ_apply',invar,affine,
        ih.1,ih.2,prod_range_succ]
      exact ⟨rfl, by ring⟩
  exact mul_right_cancel₀ live ((aux n).2.symm.trans close)

/-- Both signed slopes are one, so the common squared modulus is invariant.
For the usual conductor disjointness follows from the step order dividing p-1. -/
theorem Transport.invariance {p : ℕ} [NeZero (4*p)] [IsCyclotomicExtension {4*p} ℚ K]
    {a' b' : G → F} {z' : G → G → F}
    (t : Transport h a b z ι σ) (u : Transport h a' b' z' ι σ)
    (pp : p.Prime) (prime : n.Prime) (large : 5 ≤ n) (dvd : n ∣ p-1)
    (cycle : h^n = 1) (L : G → F)
    (norm : ∀ x, (∏ i ∈ range n, a (h^i*x)) = 1)
    (norm' : ∀ x, (∏ i ∈ range n, a' (h^i*x)) = 1)
    (scale : ∀ x, L (h*x) = a x * a' x * L x) : ∀ x, L (h*x) = L x := by
  have disjoint : Nat.Coprime (4*p) n := by
    apply Nat.Coprime.symm
    apply prime.coprime_iff_not_dvd.mpr
    intro e
    rcases prime.dvd_mul.mp e with small | div
    · have := Nat.le_of_dvd (by decide : 0 < 4) small
      omega
    · have := pp.two_le
      have := Nat.le_of_dvd (show 0 < p-1 by omega) dvd
      rcases (Nat.dvd_prime pp).mp div with r | r <;> omega
  intro x
  rw [scale,t.odd_slope prime large disjoint cycle x (norm x),
    u.odd_slope prime large disjoint cycle x (norm' x),one_mul,one_mul]

assert_kernel_only Signed.odd_slope
assert_kernel_only Signed.no_eight
assert_kernel_only Transport.compare
assert_kernel_only Transport.signed
assert_kernel_only Transport.odd_slope
assert_kernel_only Transport.no_eight
assert_kernel_only slope_product
assert_kernel_only Transport.invariance
#print axioms Transport.invariance
#print axioms Transport.no_eight
end
end TetraStereo.Four.Rotate
