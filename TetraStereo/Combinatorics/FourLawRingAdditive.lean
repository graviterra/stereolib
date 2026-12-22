import TetraStereo.Combinatorics.FourLawRingShift
import TetraStereo.Combinatorics.FourLawQPrimeOrbit

/-! Additive Fourier transform of signed readings with a moving step. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool} {g : Steps p}

variable {f g' : Steps p → ℂ} {k : ℕ}

theorem Only.add (hf : Only v k f) (hg : Only v k g') :
    Only v k (fun d => f d + g' d) := by
  intro s nz
  by_contra bad
  have l : sig f s = 0 := by_contra fun ne => bad (hf _ ne)
  have r : sig g' s = 0 := by_contra fun ne => bad (hg _ ne)
  apply nz
  simp only [sig,mul_add,sum_add_distrib] at l r ⊢
  rw [l,r,add_zero]

theorem Only.slide (hf : Only v k f) (a : Steps p) : Only v k (fun d => f (a+d)) := by
  intro s nz
  rw [shift] at nz
  exact hf _ (right_ne_zero_of_mul nz)

theorem Only.scale (hf : Only v k f) (c : ℂ) : Only v k (fun d => c * f d) := by
  intro s nz
  simp only [sig,mul_left_comm (s _) c,← mul_sum] at nz
  exact hf _ (right_ne_zero_of_mul nz)

theorem Only.sum {I : Type} [Fintype I] {F : I → Steps p → ℂ} (h : ∀ i, Only v k (F i)) :
    Only v k (fun d => ∑ i, F i d) := by
  intro s nz
  by_contra bad
  apply nz
  simp only [sig,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by_contra fun ne => bad (h i _ ne)

theorem channel (i : Channel p k) : Only v k (fun d => light k v d i) :=
  fun _ nz => ⟨i,nz⟩

abbrev Char (p : ℕ) := AddChar (ZMod p) ℂ
def bit (v : ZMod p → Bool) (d : Steps p) (x : ZMod p) : ℂ := spin (v (x*d.toMul.val))
def amp (v : ZMod p → Bool) (s : Char p) (d : Steps p) := ∑ i, s i * bit v d i

theorem offset (v : ZMod p → Bool) (s : Char p) (d : Steps p) (x : ZMod p) :
    ∑ i, s i * bit v d (x+i) = s (-x) * amp v s d :=
  coeff_translate (fun i (_ : Unit) => bit v d i) s () x

def power (v : ZMod p → Bool) (s : Char p) (d : Steps p) := amp v s d * amp v (-s) d

theorem pair (v : ZMod p → Bool) (s : Char p) (d : Steps p) :
    power v s d = ∑ i, s i * profile v d i := by
  have one (i : ZMod p) : profile v d i = ∑ x, bit v d x * bit v d (x+i) := by
    simp [profile,Select.read,feature,trans,cons_prod,nil_prod,orient,step,bit]
  simp_rw [one,mul_sum]
  rw [sum_comm,power,mul_comm,amp,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_right_comm,AddChar.neg_apply,← offset]
  simp only [sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem pair_only (v : ZMod p → Bool) (s : Char p) : Only v 3 (power v s) := by
  rw [show power v s = _ from funext (pair v s)]
  apply Only.sum
  intro i
  exact (channel ⟨[0,i],by simp⟩).scale _

theorem triple (v : ZMod p → Bool) (s t u : Char p) (hz : s+t+u = 0) (d : Steps p) :
    amp v s d * amp v t d * amp v u d =
    ∑ i, t i * ∑ j, u j * light 3 v d ⟨[0,i,j],by simp⟩ := by
  have one (i j : ZMod p) :
      light 3 v d ⟨[0,i,j],by simp⟩ = ∑ x, bit v d x * (bit v d (x+i)*bit v d (x+j)) := by
    simp [light,feature,trans,cons_prod,nil_prod,orient,step,bit]
  have e (x : ZMod p) : s x = t (-x) * u (-x) := by
    rw [← AddChar.add_apply,← AddChar.neg_apply]
    rw [add_assoc] at hz
    rw [show s = -(t+u) from eq_neg_of_add_eq_zero_left hz]
  simp_rw [one,mul_sum]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  unfold amp
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = bit v d x * ((t (-x) * amp v t d) * (u (-x) * amp v u d)) := by
      rw [e]; unfold amp; ring
    _ = _ := by
      rw [← offset,← offset,sum_mul,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro j _
      ring

theorem triple_only (v : ZMod p → Bool) (s t u : Char p) (hz : s+t+u = 0) :
    Only v 3 (fun d => amp v s d * amp v t d * amp v u d) := by
  simp_rw [triple v s t u hz]
  apply Only.sum
  intro i
  apply Only.scale
  apply Only.sum
  intro j
  exact (channel _).scale _

assert_kernel_only triple_only
assert_kernel_only pair_only
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
