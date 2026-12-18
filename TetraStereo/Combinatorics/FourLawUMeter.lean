import TetraStereo.Combinatorics.FourLawUExecute

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

variable {I : Type} [Fintype I]

/-- Number of new Schur-complement entries formed by a sweep with
materialized tables. Zero rows and early exits do not build a complement. -/
def updates (save : Table I → Table I) : List I → Table I → ℕ
  | [], _ => 0
  | i::L, A =>
    if 0 < A i i then 0
    else if A i i = 0 then
      if ∀ j, A i j = 0 then updates save L A else 0
    else (Fintype.card I)^2 + updates save L (save (cut A i))

theorem updates_bound (save : Table I → Table I) (L : List I) (A : Table I) :
    updates save L A ≤ L.length * (Fintype.card I)^2 := by
  induction L generalizing A with
  | nil => simp [updates]
  | cons i L ih =>
    rw [updates,List.length_cons,add_mul,one_mul,add_comm (L.length * _)]
    split
    · exact Nat.zero_le _
    split
    · split
      · exact (ih _).trans (Nat.le_add_left _ _)
      exact Nat.zero_le _
    exact Nat.add_le_add_left (ih _) _

def changes (D : Data n) (k : ℕ) (S : Finset (ZMod n)) (b : Word n) : ℕ :=
  let J := columns n
  updates (store J) J (store J (measured D k S b))

theorem changes_bound (D : Data n) (k : ℕ) (S : Finset (ZMod n)) (b : Word n) :
    changes D k S b ≤ (n+1)^6 := by
  unfold changes
  apply le_trans (updates_bound _ _ _)
  rw [size]
  simp only [Index,Fintype.card_prod,Fintype.card_option,ZMod.card]
  exact le_of_eq (by ring)

/-- Branches tested by front at a nonempty prefix. -/
def children (test : Oracle n) (i : ZMod n) (L : List (ZMod n)) :=
  ((front test L) ×ˢ (univ : Finset Bool)).image (extend i)

def entries (D : Data n) (k : ℕ) : List (ZMod n) → ℕ
  | [] => changes D k ∅ (fun _ => false)
  | i::L => entries D k L + ∑ b ∈ children (check D k) i L, changes D k (insert i L.toFinset) b

theorem entries_bound (D : Data n) (k : ℕ) (L : List (ZMod n)) :
    entries D k L ≤ calls (check D k) L * (n+1)^6 := by
  induction L with
  | nil => rw [entries,calls,one_mul];exact changes_bound _ _ _ _
  | cons i L ih =>
    rw [entries,calls,add_mul]
    apply Nat.add_le_add ih
    exact sum_le_card_nsmul _ _ _ (fun b _ => changes_bound _ _ _ b)

def arithmetic (D : Data n) :=
  3 * ∑ k ∈ weights D, entries D k (positions n)

theorem operations [Fact p.Prime] (hp : Odd p) (v : Word p) :
    arithmetic (parityCounts 6 v) ≤ 3 * ((2 * (1 + p*(p*p*(p+1)*2))) * (p+1)^6) := by
  apply Nat.mul_le_mul_left
  refine le_trans (sum_le_sum (fun k _ => entries_bound _ k (positions p))) ?_
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (poly_calls hp v)

assert_kernel_only operations
#print axioms operations

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
