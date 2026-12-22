import TetraStereo.KernelOnly
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
The four-triple comparison for prime ring reconstruction.
The support and phase identities are explicit hypotheses.
-/

namespace TetraStereo.Four.Crossing

variable {N a m r j : ℕ}

theorem multiplier (card : N = 2^a * m) (hm : Odd m) {t : ℕ} (ht : Odd t) :
    (2 + m*t).Coprime N := by
  rw [card, Nat.coprime_mul_iff_right, Nat.coprime_add_mul_left_left]
  have ho : Odd (2 + m*t) := by
    obtain ⟨z, hz⟩ := hm.mul ht
    exact ⟨z+1, by omega⟩
  exact ⟨ho.coprime_two_right.pow_right _, hm.coprime_two_left⟩

/-- Two unit multiples of the two odd indices add to twice their sum.
The multipliers agree with doubling modulo the odd part, even for equal inputs. -/
theorem double_sum (card : N = 2^a * m) (he : Even N) (hm : Odd m)
    (hr : Odd r) (hj : Odd j) (lt : r < N) :
    ∃ u v : ℕ, u.Coprime N ∧ v.Coprime N ∧
      (u : ZMod N)*r + (v : ZMod N)*j = ((r : ZMod N)+j) + (r+j) ∧
      (∃ t, Odd t ∧ u = 2 + m*t) ∧ (∃ t, Odd t ∧ v = 2 + m*t) := by
  have hs : Odd (N-r) := by
    obtain ⟨b,hb⟩ := he
    obtain ⟨c,hc⟩ := hr
    exact ⟨b-c-1, by omega⟩
  refine ⟨2+m*j, 2+m*(N-r), multiplier card hm hj, multiplier card hm hs, ?_,
    ⟨j, hj, rfl⟩, ⟨N-r, hs, rfl⟩⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub lt.le, ZMod.natCast_self]
  push_cast
  ring

assert_kernel_only double_sum

section Phases

variable {K : Type*} [CommMonoid K] {S : Set (ZMod N)} {L : ZMod N → K}

/-- The equal-sum form of the measured four-term relation. -/
def Products (S : Set (ZMod N)) (L : ZMod N → K) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y = z + w → L x * L y = L z * L w

/-- The new four-term step after the dyadic displacement normalization.
Here σ acts like the Galois automorphism doubling on the odd part. -/
theorem crossing (card : N = 2^a * m) (he : Even N) (hm : Odd m)
    (hr : Odd r) (hj : Odd j) (lt : r < N)
    (rs : (r : ZMod N) ∈ S) (js : (j : ZMod N) ∈ S)
    (gs : (r : ZMod N)+j ∈ S) (zs : 0 ∈ S) (lz : L 0 = 1)
    (closed : ∀ u : ℕ, u.Coprime N → ∀ x ∈ S, (u : ZMod N)*x ∈ S)
    (products : Products S L) (σ : K →* K)
    (normalized : ∀ t : ℕ, Odd t → ∀ x ∈ S, L (((2+m*t : ℕ) : ZMod N)*x) = σ (L x)) :
    L ((r : ZMod N)+j) ^ 2 = σ (L ((r : ZMod N)+j)) := by
  obtain ⟨u,v,hu,hv,e,⟨s,hs,rfl⟩,⟨t,ht,rfl⟩⟩ := double_sum card he hm hr hj lt
  have h := products _ (closed _ hu _ rs) _ (closed _ hv _ js) _ gs _ gs e
  have h' := products _ rs _ js _ gs _ zs (by rw [add_zero])
  rw [lz, mul_one] at h'
  rw [normalized _ hs _ rs, normalized _ ht _ js, ← map_mul, h'] at h
  rw [pow_two, ← h]

/-- Finite Galois order turns the crossing equation into an odd power law. -/
theorem odd_power {x : K} (σ : K →* K) (h : x^2 = σ x) (n : ℕ)
    (period : (σ : K → K)^[n] x = x) : x^(2^n) = x := by
  have step (i : ℕ) : x^(2^i) = (σ : K → K)^[i] x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_mul, h, ← map_pow, ih, Function.iterate_succ_apply']
  exact (step n).trans period

/-- With signs constant on unit orbits, a single comparison directly rules
out opposite signs. No phase normalization beyond the given signs is needed. -/
theorem signs (card : N = 2^a * m) (he : Even N) (hm : Odd m)
    (hr : Odd r) (hj : Odd j) (lt : r < N)
    (rs : (r : ZMod N) ∈ S) (js : (j : ZMod N) ∈ S)
    (gs : (r : ZMod N)+j ∈ S)
    (invariant : ∀ u : ℕ, u.Coprime N → ∀ x ∈ S,
      (u : ZMod N)*x ∈ S ∧ L ((u : ZMod N)*x) = L x)
    (products : Products S L) (sq : ∀ x ∈ S, L x * L x = 1) :
    L r = L j := by
  obtain ⟨u,v,hu,hv,e,_⟩ := double_sum card he hm hr hj lt
  obtain ⟨us,ul⟩ := invariant u hu _ rs
  obtain ⟨vs,vl⟩ := invariant v hv _ js
  have h := products _ us _ vs _ gs _ gs e
  rw [ul, vl, sq _ gs] at h
  calc
    L r = L r * (L j * L j) := by rw [sq _ js, mul_one]
    _ = L j := by rw [← mul_assoc, h, one_mul]

end Phases

assert_kernel_only crossing
assert_kernel_only odd_power
assert_kernel_only signs
#print axioms crossing
#print axioms odd_power
#print axioms signs

end TetraStereo.Four.Crossing
