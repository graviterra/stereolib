import TetraStereo.Combinatorics.FourLawSZTwelve
import TetraStereo.Combinatorics.FourLawPrimes

/-! Explicit prime supremum and the nonzero-step scanner. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold
open Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {p k : ℕ} [Fact p.Prime]

def movingCounts (k : ℕ) (x : ZMod p → Bool)
    (xs : {x : List (ZMod p) // x.length + 1 = k}) : ℕ :=
  ∑ d ∈ univ.erase (0 : ZMod p), ∑ a, if product (0::xs.val) (step a d x) = -1 then 1 else 0

theorem no_zero_step (hk : Even k) (x : ZMod p → Bool) :
    movingCounts k x = parityCounts k x := by
  funext xs
  unfold movingCounts parityCounts negative
  apply sum_subset (erase_subset _ _)
  intro d hd hn
  have e : d = 0 := by by_contra h; exact hn (mem_erase.mpr ⟨h,hd⟩)
  subst d
  apply sum_eq_zero
  intro a _
  have point (l : List (ZMod p)) : product l (step a 0 x) = spin (x a) ^ l.length := by
    induction l with
    | nil => rw [nil_prod,List.length_nil,pow_zero]
    | cons i l ih => rw [cons_prod,ih,List.length_cons,pow_succ']; simp [step]
  rw [point,List.length_cons,xs.property]
  cases h : x a <;> simp [spin,hk.neg_one_pow] <;> norm_num

theorem moving_twelve (p : ℕ) [Fact p.Prime] (x y : ZMod p → Bool) :
    movingCounts 12 x = movingCounts 12 y ↔ x ∈ views y := by
  rw [no_zero_step (by decide),no_zero_step (by decide),parity_twelve]

def widths := Set.range fun q : Nat.Primes =>
  letI : Fact q.val.Prime := ⟨q.property⟩
  orderAt q.val

theorem prime_bounds : 6 ≤ sSup widths ∧ sSup widths ≤ 12 := by
  have up : ∀ n ∈ widths, n ≤ 12 := by
    rintro n ⟨q,rfl⟩
    letI : Fact q.val.Prime := ⟨q.property⟩
    exact twelve q.val
  have low : 6 ∈ widths := by
    refine ⟨⟨11,by decide⟩,?_⟩
    exact Law.eleven
  exact ⟨le_csSup ⟨12,up⟩ low,csSup_le ⟨_,low⟩ up⟩

assert_kernel_only moving_twelve
assert_kernel_only prime_bounds
#print axioms prime_bounds
#print axioms moving_twelve
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold
