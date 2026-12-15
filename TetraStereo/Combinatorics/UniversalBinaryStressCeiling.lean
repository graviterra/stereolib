import TetraStereo.Combinatorics.UniversalBinaryStressTurn
import TetraStereo.Combinatorics.UniversalBinaryStressCubic
import TetraStereo.Combinatorics.UniversalBinaryStabilityGap

/-!
# A certificate of the actual worst angle numerator for arbitrary arms

For positive radius the maximum over the three closed balls equals a
maximum over their boundary spheres. The three nonnegative multipliers
penalize violations of the three ball constraints. The resulting bound
is valid globally, including at singular balanced triples.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def penalized (u v i j k : V) (r a b c : ℝ) :=
  bend u v i j k + a*(r^2-‖i‖^2) + b*(r^2-‖j‖^2) + c*(r^2-‖k‖^2)

variable {u v i j k : V} {r a b c : ℝ}

theorem majorize (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : ‖i‖ ≤ r) (hj : ‖j‖ ≤ r) (hk : ‖k‖ ≤ r) (u v : V) :
    bend u v i j k ≤ penalized u v i j k r a b c := by
  unfold penalized
  have t (d : ℝ) (hd : 0 ≤ d) (w : V) (hw : ‖w‖ ≤ r) : 0 ≤ d*(r^2-‖w‖^2) :=
    mul_nonneg hd (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hw 2))
  linarith only [t a (zero_le_one.trans ha) i hi,t b hb j hj,t c hc k hk]

theorem Balance.max (m : Balance u v i j k a b c) (d : 0 ≤ delta a b c)
    (r : ℝ) (x y z : V) :
    penalized u v x y z r a b c ≤ penalized u v i j k r a b c := by
  have h := m.identity (x-i) (y-j) (z-k)
  simp only [add_sub_cancel] at h
  have t := (psd_of_cubic m.ha m.hb m.hc d).bound (x-i) (y-j) (z-k)
  unfold penalized
  linarith only [h,t]

structure Certificate (u v : V) (r : ℝ) (i j k : V) (a b c : ℝ) : Prop where
  center : ‖i‖ = r
  first : ‖j‖ = r
  second : ‖k‖ = r
  balance : Balance u v i j k a b c
  cubic : 0 ≤ delta a b c

theorem certificate_exists (u v : V) (hr : 0 < r) :
    ∃ i j k a b c, Certificate u v r i j k a b c := by
  obtain ⟨i,j,k,p⟩ := peak_exists u v hr.le
  obtain ⟨a,b,c,m⟩ := p.balance hr
  exact ⟨i,j,k,a,b,c,p.center,p.first,p.second,m,(p.psd m hr).cubic m.hb m.hc⟩

theorem Certificate.bound (h : Certificate u v r i j k a b c) (x y z : V) :
    penalized u v x y z r a b c ≤ bend u v i j k := by
  have g := h.balance.max h.cubic r x y z
  simpa only [penalized,h.center,h.first,h.second,sub_self,mul_zero,add_zero] using g

theorem Certificate.optimal (h : Certificate u v r i j k a b c)
    {x y z : V} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r) :
    bend u v x y z ≤ bend u v i j k :=
  (majorize h.balance.ha h.balance.hb h.balance.hc hx hy hz u v).trans (h.bound x y z)

theorem Certificate.stable_iff (h : Certificate u v r i j k a b c) :
    Stable u v r ↔ bend u v i j k < 0 :=
  ⟨fun p => p i j k h.center.le h.first.le h.second.le,
   fun p _ _ _ x y z => lt_of_le_of_lt (h.optimal x y z) p⟩

theorem stable_zero (u v : V) : Stable u v 0 ↔ ⟪u,v⟫_ℝ < 0 := by
  constructor
  · intro h
    simpa using h 0 0 0 (norm_zero.le) (norm_zero.le) (norm_zero.le)
  intro h i j k hi hj hk
  rwa [norm_le_zero_iff.mp hi,norm_le_zero_iff.mp hj,norm_le_zero_iff.mp hk,
    add_zero,add_zero,sub_zero,sub_zero]

assert_kernel_only majorize
assert_kernel_only Balance.max
assert_kernel_only certificate_exists
assert_kernel_only Certificate.bound
assert_kernel_only Certificate.optimal
assert_kernel_only Certificate.stable_iff
assert_kernel_only stable_zero
end
end TetraStereo.Combinatorics.Universal.Binary.Stress
