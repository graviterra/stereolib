import TetraStereo.Gaussian.PrimaryProfile

/-!
# Graviterra — extremal perturbations for primary reconstruction

For each positive length j and all sufficiently small errors ε, two
admissible profiles differ by at most 2 k ε at every power k, while the
weight at length j differs by exactly 8 j² ε. Swapping the profiles
on two equal atoms saturates the integrated event bound.
-/

noncomputable section
namespace Graviterra.Primary.Spike

def perturbed (u : ℕ → ℝ) (z : u 0 = 0)
    (small : ∀ n, |u n| ≤ (1/2:ℝ)^n / 32) : Profile where
  w n := 1 - (1/2:ℝ)^n + u n
  zero := by simp [z]
  mono := by
    apply monotone_nat_of_le_succ
    intro n
    have p := abs_le.mp (small n)
    have q := abs_le.mp (small (n+1))
    rw [pow_succ] at q ⊢
    linarith only [p.2,q.1,show 0 < (1/2:ℝ)^n by positivity]
  concave n := by
    have p := abs_le.mp (small n)
    have q := abs_le.mp (small (n+1))
    have r := abs_le.mp (small (n+2))
    simp only [pow_succ] at q r ⊢
    linarith only [p.2,q.1,r.2,show 0 < (1/2:ℝ)^n by positivity]
  bound n := by
    linarith only [(abs_le.mp (small n)).2,show 0 < (1/2:ℝ)^n by positivity]

def ground : Profile :=
  perturbed (fun _ => 0) rfl (fun _ => by rw [abs_zero]; positivity)

def radius (k : ℕ) : ℝ := (1/2:ℝ)^(k+2) / (64 * ((k:ℝ)+2))

theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

def pulse (k : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  if n = k+1 then 2*n*ε else if n ≤ k+2 then -(2*n*ε) else 0

theorem amplitude (k n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    |pulse k ε n| ≤ 2*n*ε := by
  unfold pulse
  split
  · exact (abs_of_nonneg (by positivity)).le
  split
  · rw [abs_neg,abs_of_nonneg (by positivity)]
  rw [abs_zero]
  positivity

theorem safe (k n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ radius k) :
    |pulse k ε n| ≤ (1/2:ℝ)^n / 32 := by
  by_cases h : n ≤ k+2
  · have b : (n:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast h
    have c := (le_div_iff₀ (by positivity : 0 < 64*((k:ℝ)+2))).mp he
    apply (amplitude k n hε).trans
    linarith only [c,mul_le_mul_of_nonneg_right b hε,
      pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h]
  rw [pulse,if_neg (by omega),if_neg h,abs_zero]
  positivity

def peak (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ radius k) : Profile :=
  perturbed (pulse k ε) (by simp [pulse]) (fun n => safe k n hε he)

theorem extreme (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ radius k) :
    (∀ n, |(peak k hε he).w n - ground.w n| ≤ 2*n*ε) ∧
    (peak k hε he).weight k - ground.weight k = 8*((k:ℝ)+1)^2 * ε := by
  constructor
  · intro n
    simp only [peak,ground,perturbed,add_zero,add_sub_cancel_left]
    exact amplitude k n hε
  have hk : pulse k ε k = -(2*k*ε) := by
    rw [pulse,if_neg (by omega),if_pos (by omega)]
  have hk' : pulse k ε (k+1) = 2*((k:ℝ)+1)*ε := by
    rw [pulse,if_pos rfl,Nat.cast_succ]
  have hk'' : pulse k ε (k+1+1) = -(2*((k:ℝ)+1+1)*ε) := by
    rw [pulse,if_neg (by omega),if_pos (by omega),Nat.cast_succ,Nat.cast_succ]
  simp only [Profile.weight,Profile.step,peak,ground,perturbed,hk,hk',hk'']
  ring

end Graviterra.Primary.Spike

#print axioms Graviterra.Primary.Spike.perturbed
#print axioms Graviterra.Primary.Spike.safe
#print axioms Graviterra.Primary.Spike.extreme
