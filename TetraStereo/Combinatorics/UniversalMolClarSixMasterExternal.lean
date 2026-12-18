import TetraStereo.Combinatorics.UniversalMolClarSixMasterHermitian

/-! # Separating external lower bounds from the construction
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {d n : ℕ}

def bonus (d w : ℕ) :=
  if Odd d ∧ w%4 = 3 then 2 else if Odd d ∧ w%4 = 2 then 1 else 0

/-- The numerical lower-bound statement of Wang and Xu, Theorem 5.2, for d > 4.
This definition contributes no proof or axiom. -/
def WangXu (d : ℕ) :=
  ∀ t, Hermitian d t → 4*d-2-2*alpha (d-1) + bonus d (alpha (d-1)) ≤ t

/-- The rank-one obstruction for d = 2^s+2 in Kim's 2026 preprint, Theorem 7.3.
This is an explicit hypothesis wherever used. -/
def Spinor (d : ℕ) :=
  ∀ s : ℕ, 1 ≤ s → d = 2^s + 2 → ¬RankOne d (4*d-6)

theorem weight_pos (p : 0 < n) : 0 < alpha n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨r,v⟩|⟨r,v⟩
    · rw [show n = 2*r by omega,alpha_even]
      exact ih r (by omega) (by omega)
    rw [v,alpha_odd]
    omega

theorem weight_one (p : alpha n = 1) : ∃ s : ℕ, n = 2^s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have v := alpha_le n
    have q : 0 < n := by omega
    rcases Nat.even_or_odd n with ⟨r,l⟩|⟨r,l⟩
    · have a : n = 2*r := by omega
      rw [a,alpha_even] at p
      obtain ⟨s,y⟩ := ih r (by omega) p
      exact ⟨s+1,by rw [a,y,pow_succ,mul_comm]⟩
    rw [l,alpha_odd] at p
    by_cases b : r = 0
    · exact ⟨0,by omega⟩
    have t := weight_pos (show 0 < r by omega)
    omega

theorem exceptional (p : 4 < d) (e : Even d) (h : alpha (d-1) = 2) :
    ∃ s : ℕ, 1 ≤ s ∧ d = 2^s + 2 := by
  obtain ⟨m,u⟩ := e
  let r := m-1
  have a : d-1 = 2*r+1 := by unfold r;omega
  rw [a,alpha_odd] at h
  obtain ⟨s,k⟩ := weight_one (n := r) (by omega)
  exact ⟨s+1,by omega,by rw [pow_succ,←k];omega⟩

assert_kernel_only exceptional
end
end TetraStereo.Clar.Six.Master
