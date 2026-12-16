import TetraStereo.Combinatorics.UniversalMolFluxDepthPeriod

/-!
# Dependent jumps force arbitrarily long arithmetic progressions

Suppose a step of length a has an odd period n. A block of n
signed a-steps cannot sum to zero. Periodicity transports that
whole block without changing its sum. A finite collection of
rectangles and chains therefore forces any desired number of
distinct output heights, even if each instance may use its own
choice of levels.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

variable {K : Type} {d : K → ℝ} {k : K}

theorem runSum (d : K → ℝ) (k : K) (x : ℝ) (n : ℕ) :
    Forced d (fun f => ∃ z : ℤ,
      f (x + (n : ℝ) * d k) - f x = ((n : ℝ) - 2*z) * d k) := by
  induction n with
  | zero => exact trivialForced fun _ => ⟨0,by simp⟩
  | succ n ih =>
    refine (ih.both (forceStep d k (x + (n : ℝ) * d k))).weaken ?_
    rintro f ⟨⟨z,hz⟩,hs⟩
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    rcases hs with hs|hs
    · exact ⟨z,by linarith⟩
    refine ⟨z+1,?_⟩
    push_cast
    linarith

theorem run_ne (pos : 0 < d k) {n : ℕ} (odd : ¬ Even n) :
    Forced d (fun f => f ((n : ℝ) * d k) - f 0 ≠ 0) := by
  refine (runSum d k 0 n).weaken ?_
  rintro f ⟨z,h⟩
  rw [zero_add] at h
  rw [h]
  refine mul_ne_zero (sub_ne_zero.mpr ?_) pos.ne'
  intro e
  have t : (n : ℤ) = 2 * z := by exact_mod_cast e
  exact odd ⟨z.toNat,by omega⟩

theorem transfer {t : ℝ} (p : t ∈ periods d k) (m : ℕ) :
    Forced d (fun f => f ((m : ℝ) * d k + t) - f ((m : ℝ) * d k) = f t - f 0) := by
  induction m with
  | zero => exact trivialForced fun _ => by simp
  | succ m ih =>
    refine (ih.both (p ((m : ℝ) * d k))).weaken ?_
    rintro f ⟨h,e⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_right_comm _ (d k) t]
    linarith

theorem progression {n : ℕ} (p : (n : ℝ) * d k ∈ periods d k) (m : ℕ) :
    let t := (n : ℝ) * d k
    Forced d (fun f => ∀ i : ℕ, i ≤ m → f ((i : ℝ) * t) = f 0 + i * (f t - f 0)) := by
  dsimp only
  induction m with
  | zero => exact trivialForced fun f i hi => by simp [Nat.eq_zero_of_le_zero hi]
  | succ m ih =>
    refine (ih.both (transfer p (m * n))).weaken ?_
    rintro f ⟨prev,h⟩ i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|lt
    · rw [Nat.cast_mul,mul_assoc] at h
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [prev m le_rfl]
    exact prev i (Nat.le_of_lt_succ lt)

assert_kernel_only runSum
assert_kernel_only run_ne
assert_kernel_only transfer
assert_kernel_only progression
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

