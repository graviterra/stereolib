import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Graviterra — dyadic valuation truncated at finite depth

The divisor is characterized by a Bézout identity. This description covers
zero and makes multiplication exact up to truncation at the stage depth.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

theorem decompose (N : ℕ) (a : ℤ) :
    ∃ k ≤ N, (2:ℤ)^k ∣ a ∧ ∃ x y : ℤ, (2:ℤ)^k = a*x + 2^N*y := by
  have hd : Int.gcd a (2^N) ∣ (2:ℕ)^N := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using Int.gcd_dvd_right a (2^N)
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hc : (↑(Int.gcd a (2^N)) : ℤ) = 2^k := by rw [he]; simp
  refine ⟨k,hk,hc ▸ Int.gcd_dvd_left a (2^N),Int.gcdA a (2^N),Int.gcdB a (2^N),?_⟩
  exact hc.symm.trans (Int.gcd_eq_gcd_ab _ _)

def bits (N : ℕ) (a : ℤ) := (decompose N a).choose

lemma bits_le (N : ℕ) (a : ℤ) : bits N a ≤ N := (decompose N a).choose_spec.1

lemma bits_dvd (N : ℕ) (a : ℤ) : (2:ℤ)^bits N a ∣ a :=
  (decompose N a).choose_spec.2.1

lemma bits_bezout (N : ℕ) (a : ℤ) :
    ∃ x y : ℤ, (2:ℤ)^bits N a = a*x + 2^N*y := (decompose N a).choose_spec.2.2

lemma le_exponent {i j : ℕ} (h : (2:ℤ)^i ∣ 2^j) : i ≤ j := by
  apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp
  exact_mod_cast h

lemma le_bits {N k : ℕ} {a : ℤ} (hk : k ≤ N) : k ≤ bits N a ↔ (2:ℤ)^k ∣ a := by
  refine ⟨fun h => (pow_dvd_pow _ h).trans (bits_dvd N a),?_⟩
  intro h
  obtain ⟨x,y,he⟩ := bits_bezout N a
  apply le_exponent
  rw [he]
  exact Int.dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _)

theorem bits_mul (N : ℕ) (a b : ℤ) :
    bits N (a*b) = min N (bits N a + bits N b) := by
  apply le_antisymm
  · refine le_min (bits_le _ _) (le_exponent ?_)
    obtain ⟨x,y,ha⟩ := bits_bezout N a
    obtain ⟨z,w,hb⟩ := bits_bezout N b
    rw [pow_add,ha,hb,show (a*x + 2^N*y)*(b*z + 2^N*w) =
      a*b*(x*z) + 2^N*(a*x*w+y*b*z+2^N*y*w) by ring]
    exact Int.dvd_add (dvd_mul_of_dvd_left (bits_dvd N _) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ (bits_le N _)) _)
  apply (le_bits (min_le_left _ _)).mpr
  refine (pow_dvd_pow _ (min_le_right _ _)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (bits_dvd N a) (bits_dvd N b)

theorem bits_add (N : ℕ) (a b : ℤ) :
    min (bits N a) (bits N b) ≤ bits N (a+b) := by
  apply (le_bits ((min_le_left _ _).trans (bits_le _ _))).mpr
  exact Int.dvd_add ((pow_dvd_pow _ (min_le_left _ _)).trans (bits_dvd N a))
    ((pow_dvd_pow _ (min_le_right _ _)).trans (bits_dvd N b))

theorem bits_power (N k : ℕ) : bits N (2^k) = min N k := by
  refine le_antisymm (le_min (bits_le _ _) (le_exponent (bits_dvd _ _))) ?_
  exact (le_bits (min_le_left _ _)).mpr (pow_dvd_pow _ (min_le_right _ _))

#print axioms decompose
#print axioms le_bits
#print axioms bits_mul
#print axioms bits_add
#print axioms bits_power

end Graviterra.Hat.Arithmetic
