import TetraStereo.Combinatorics.UniversalRecoverCollisionReadings

/-!
# A strict gap between four pooled observations and the registered word

The concrete words are x and y repeated six times. Their distances from
the 5- and 7-pulses respectively are 204. No four-count decoder separates
these words, although every registered word with at most 209 changes has
at most one candidate prime period. The obstruction to four counts persists
on repetition. Reading time seven distinguishes this particular pair.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Collision
open Finset
variable {n k t : ℕ} [NeZero n]

omit [NeZero n] in
theorem distances (e : n = k*245) :
    mismatch n (pulse 5) x = k*34 ∧ mismatch n (pulse 7) y = k*34 := by
  rw [e,mismatch_repeat (word_pulse (by decide : 2 ≤ 5)) word_x (by decide) dvd_rfl,
    mismatch_repeat (word_pulse (by decide : 2 ≤ 7)) word_y (by decide) dvd_rfl,errors_x,errors_y]
  exact ⟨rfl,rfl⟩

/-- The fourth time may change with the ring size. Both gcd conditions
descend to the 245-site block. -/
theorem scheduled (e : n = k*245) (ht : 0 < t) (h : t.gcd n = 5) (j : (t-1).gcd n = 2) :
    readings (Defect.register n x) t = readings (Defect.register n y) t := by
  have d : 245 ∣ n := e.symm ▸ dvd_mul_left _ _
  have project (i : ℕ) : i.gcd 245 = (i.gcd n).gcd 245 := by
    rw [Nat.gcd_assoc, Nat.gcd_eq_right d]
  obtain ⟨a,b⟩ := same e ht (by rw [project t,h]; decide) (by rw [project (t-1),j]; decide)
  exact a.trans b.symm

/-- The fixed times 1,2,3,5 also collide on every repetition of the blocks. -/
theorem fixed (e : n = k*245) :
    readings (Defect.register n x) 5 = readings (Defect.register n y) 5 := by
  obtain ⟨a,b⟩ := same e (by decide : 0 < 5) (by decide) (by decide)
  exact a.trans b.symm

/-- No deterministic exact decoder from these observations exists,
even with the two-element promise on the source period. -/
theorem impossible (e : n = k*245)
    (eq : readings (Defect.register n x) t = readings (Defect.register n y) t) :
    ¬ ∃ F : (ℕ × ℕ × ℕ × ℕ) → ℕ, ∀ p a (w : ZMod n → Bool), p ∈ ([5,7] : List ℕ) →
      PrimeWord n p a → Close a w (k*34) → F (readings w t) = p := by
  have d : 245 ∣ n := e.symm ▸ dvd_mul_left _ _
  have u : PrimeWord n 5 (pulse 5) := ⟨by decide,dvd_trans (by decide) d,word_pulse (by decide)⟩
  have v : PrimeWord n 7 (pulse 7) := ⟨by decide,dvd_trans (by decide) d,word_pulse (by decide)⟩
  obtain ⟨l,r⟩ := distances e
  rintro ⟨F,h⟩
  have a := h 5 _ _ (by decide) u ((close_register _ _ _).mpr l.le)
  have b := h 7 _ _ (by decide) v ((close_register _ _ _).mpr r.le)
  rw [eq] at a
  exact (by decide : (5 : ℕ) ≠ 7) (a.symm.trans b)

theorem collision_1470 :
    mismatch 1470 (pulse 5) x = 204 ∧ mismatch 1470 (pulse 7) y = 204 ∧
    readings (Defect.register 1470 x) 5 = (602208,301104,301104,212760) ∧
    readings (Defect.register 1470 y) 5 = (602208,301104,301104,212760) ∧
    traffic (Defect.register 1470 x) 7 = 300888 ∧
    traffic (Defect.register 1470 y) 7 = 233352 := by
  have e : 1470 = 6*245 := rfl
  have a := distances e
  have b := same e (by decide : 0 < 5) (by decide) (by decide)
  exact ⟨a.1,a.2,b.1,b.2,different e⟩

theorem impossible_204 :
    ¬ ∃ F : (ℕ × ℕ × ℕ × ℕ) → ℕ, ∀ p a (w : ZMod 1470 → Bool), PrimeWord 1470 p a →
      Close a w 204 → F (readings w 5) = p := by
  rintro ⟨F,h⟩
  have e : 1470 = 6*245 := rfl
  exact impossible e (fixed e) ⟨F,fun _ _ _ _ => h _ _ _⟩

private theorem allowed {p : ℕ} (a : p.Prime) (b : p ∣ 1470) :
    p ∈ ([2,3,5,7] : List ℕ) := by
  rw [show 1470 = 7*210 by decide,a.dvd_mul] at b
  rcases b with d | d
  · rw [Nat.prime_dvd_prime_iff_eq a (by decide : Nat.Prime 7)] at d
    subst p
    decide
  exact prime_210 a d

/-- Registered observations correct 209 substitutions, at least six more
than any decoder of the four counts at 1470. -/
theorem registered_threshold (r : ℕ) : ¬ Ambiguous 1470 r r ↔ r ≤ 209 := by
  rw [ambiguous_iff]
  constructor
  · intro h
    by_contra high
    have b : gap 1470 5 7 = 420 := by decide
    exact h ⟨5,7,by decide,by decide,by decide,by decide,by decide,by omega⟩
  rintro low ⟨p,q,ne,hp,hq,pn,qn,d⟩
  have table : ∀ i ∈ ([2,3,5,7] : List ℕ), ∀ j ∈ ([2,3,5,7] : List ℕ),
      i ≠ j → 420 ≤ gap 1470 i j := by decide
  have := table _ (allowed hp pn) _ (allowed hq qn) ne
  omega

assert_kernel_only distances
assert_kernel_only scheduled
assert_kernel_only fixed
assert_kernel_only impossible
assert_kernel_only collision_1470
assert_kernel_only impossible_204
assert_kernel_only registered_threshold
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Collision
