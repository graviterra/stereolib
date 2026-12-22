import TetraStereo.Combinatorics.FourLawYShift

namespace TetraStereo.Four.Law.Spectral.Split
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}

def Powers (x y : G → I → ℂ) (u : AddChar G ℂ) (c : ℂ) : Prop :=
  ∀ j : ℕ, Wave x y 2 (j • u) (c^j)

/-- A whole progression of live frequencies realizes all the powers of
its step in products of length two. -/
theorem along (hx : Rational x) (eq : Deck 5 x y) (i : I)
    (live : ∀ j : ℕ, coeff x (t + j • s) i ≠ 0) : ∃ c, Powers x y s c := by
  let r (j : ℕ) := ratio x y (t + j • s) i
  let b := ratio x y (-t) i
  have base (j : ℕ) : Wave x y 1 (t + j • s) (r j) := Wave.base i (live j)
  have zero : coeff x t i ≠ 0 := by simpa using live 0
  have back : Wave x y 1 (-t) b := Wave.base i (hx.neg _ _ zero)
  have step (j : ℕ) : Wave x y 2 (j • s) (r j*b) := by
    have e := (base j).mul back
    rwa [show t+j • s+-t = j • s by abel] at e
  have one := step 1
  rw [one_smul] at one
  refine ⟨r 1*b,fun j => ?_⟩
  have ident : (r 1*b)^j = r j*b := by
    induction j with
    | zero =>
      have h := step 0
      rw [zero_nsmul] at h
      rw [pow_zero,h.closed eq (by decide)]
    | succ j ih =>
      have w := (base j).mul one
      rw [add_assoc,← succ_nsmul] at w
      have f := w.compare (base (j+1)) (Wave.base i (hx.neg _ _ (live (j+1)))) eq
        (by decide) (by decide)
      rw [pow_succ,ih,mul_right_comm,f]
  rw [ident]
  exact step j

theorem dyadic [IsAddCyclic G] (card : Fintype.card G = 2^a*m) (odd : Odd m)
    (z : G) (hz : z+z = 0) (ht : t z = -1) (hs : s z = 1)
    (hx : Rational x) (eq : Deck 5 x y) (i : I) (live : coeff x t i ≠ 0) :
    ∃ c, Powers x y (m • s) c := by
  apply along (t := t) hx eq i
  intro j
  obtain ⟨u,hu,e⟩ := shift (s := j • s) card odd z hz ht
    (by rw [AddChar.nsmul_apply,hs,one_pow])
  rw [smul_comm j m,← e]
  exact hx.unit _ _ hu live

assert_kernel_only along
assert_kernel_only dyadic

end
end TetraStereo.Four.Law.Spectral.Split
