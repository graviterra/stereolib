import TetraStereo.Combinatorics.UniversalRecoverCollision
import TetraStereo.Combinatorics.UniversalRecoverCollisionFullBlocks

/-!
# From equal divisor moments to failure of the entire pooled record

For equally weighted words, equality of the complete infinite series
is equivalent to equality of the second moments at every divisor.
In particular, a certificate on the 490-site words suffices for all
their repetitions. No bound on the number of queries is needed.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
variable {n k : ℕ} [NeZero n]

theorem traffic_iff_mom {w v : ZMod n → Bool} (weightEq : upCount w = upCount v) :
    traffic w = traffic v ↔ ∀ g : ℕ, g ∣ n → mom w g = mom v g := by
  rw [traffic_iff]
  have key (g : ℕ) (hg : g ∣ n) :
      spread w g + 2*g*mom w g = spread v g + 2*g*mom v g := by
    rw [spread_mom w hg,spread_mom v hg,weightEq]
  constructor
  · intro e g hg
    have h := key g hg
    rw [e] at h
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (by decide) (Nat.pos_of_dvd_of_pos hg (NeZero.pos n))) (Nat.add_left_cancel h)
  intro h
  funext t
  have e := key _ (Nat.gcd_dvd_right t n)
  rw [h _ (Nat.gcd_dvd_right t n)] at e
  rw [spread_gcd w,spread_gcd v]
  exact Nat.add_right_cancel e

namespace Collision.Full

theorem sameBlock (h : EqualMoments) :
    traffic (Defect.register 490 x) = traffic (Defect.register 490 y) := by
  exact (traffic_iff_mom (by rw [upCount_register,upCount_register,weight_x,weight_y])).mpr h

theorem sameRepeated (h : EqualMoments) (e : n = k*490) :
    traffic (Defect.register n x) = traffic (Defect.register n y) := by
  funext t
  rw [traffic_repeat word_x e,traffic_repeat word_y e,sameBlock h]

theorem same (h : EqualMoments) :
    traffic (Defect.register 1470 x) = traffic (Defect.register 1470 y) :=
  sameRepeated h (show 1470 = 3*490 by decide)

omit [NeZero n] in
theorem distances (e : n = k*490) :
    mismatch n (pulse 5) x = k*68 ∧ mismatch n (pulse 7) y = k*68 := by
  rw [e,mismatch_repeat (word_pulse (by decide : 2 ≤ 5)) word_x (by decide) dvd_rfl,
    mismatch_repeat (word_pulse (by decide : 2 ≤ 7)) word_y (by decide) dvd_rfl,errors_x,errors_y]
  exact ⟨rfl,rfl⟩

theorem distances_1470 : mismatch 1470 (pulse 5) x = 204 ∧ mismatch 1470 (pulse 7) y = 204 :=
  distances (show 1470 = 3*490 by decide)

/-- Even the promise of a single pulse of period 5 or 7 and access to
the full sequence of counts do not suffice at this error budget. -/
theorem impossible (h : EqualMoments) (e : n = k*490) :
    ¬ ∃ F : (ℕ → ℕ) → ℕ, ∀ p (w : ZMod n → Bool), p ∈ ([5,7] : List ℕ) →
      PrimeWord n p (pulse p) → Close (pulse p) w (k*68) → F (traffic w) = p := by
  have d : 490 ∣ n := e.symm ▸ dvd_mul_left _ _
  have u : PrimeWord n 5 (pulse 5) := ⟨by decide,dvd_trans (by decide) d,word_pulse (by decide)⟩
  have v : PrimeWord n 7 (pulse 7) := ⟨by decide,dvd_trans (by decide) d,word_pulse (by decide)⟩
  obtain ⟨l,r⟩ := distances e
  rintro ⟨F,f⟩
  have a := f 5 _ (by decide) u ((close_register _ _ _).mpr l.le)
  have b := f 7 _ (by decide) v ((close_register _ _ _).mpr r.le)
  rw [sameRepeated h e] at a
  exact (by decide : (5 : ℕ) ≠ 7) (a.symm.trans b)

theorem impossible_204 (h : EqualMoments) :
    ¬ ∃ F : (ℕ → ℕ) → ℕ, ∀ p a (w : ZMod 1470 → Bool),
      PrimeWord 1470 p a → Close a w 204 → F (traffic w) = p := by
  rintro ⟨F,f⟩
  exact impossible h (show 1470 = 3*490 by decide) ⟨F,fun _ _ _ => f _ _ _⟩

theorem distinct : Defect.register 1470 x ≠ Defect.register 1470 y := by
  intro eq
  have a : Close (pulse 5) (Defect.register 1470 x) 209 :=
    (close_register _ _ _).mpr (distances_1470.1.le.trans (by decide))
  rw [eq,close_register] at a
  exact (registered_threshold 209).mpr (by decide)
    ⟨5,7,pulse 5,pulse 7,y,by decide,⟨by decide,by decide,word_pulse (by decide)⟩,
      ⟨by decide,by decide,word_pulse (by decide)⟩,a,distances_1470.2.le.trans (by decide)⟩

assert_kernel_only traffic_iff_mom
assert_kernel_only sameBlock
assert_kernel_only sameRepeated
assert_kernel_only same
assert_kernel_only distances
assert_kernel_only distances_1470
assert_kernel_only impossible
assert_kernel_only impossible_204
assert_kernel_only distinct
end Collision.Full
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
