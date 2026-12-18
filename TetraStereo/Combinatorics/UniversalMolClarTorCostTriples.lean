import TetraStereo.Combinatorics.UniversalMolClarTorCostCore

/-! # Two constant triples tested by four spins

For three Boolean bits the number of equal pairs is three when
all agree and one otherwise. Multiplying two such identities
gives a four-site test for simultaneous constancy.
-/
namespace TetraStereo.Clar.TorCost.Locality
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Finset V}
  {p q : Law V} {a b c d e f : V}

def three (a b c : V) (x : Spin V) := x a = x b ∧ x b = x c
def eqPair (a b : V) : Law V := indicator fun x => x a = x b

omit [Fintype V] [DecidableEq V] in
theorem triple_count (a b c : V) (x : Spin V) :
    2 * indicator (three a b c) x = eqPair a b x + eqPair b c x + eqPair a c x - 1 := by
  have e (u : V) : x u = true ∨ x u = false := by cases x u <;> simp
  rcases e a with t|t <;> rcases e b with u|u <;> rcases e c with v|v <;>
    norm_num [eqPair,indicator,three,t,u,v]

theorem triple_mean (p G : Law V) (a b c : V) :
    2 * mean p (fun x => G x * indicator (three a b c) x) =
    mean p (fun x => G x * eqPair a b x) + mean p (fun x => G x * eqPair b c x) +
      mean p (fun x => G x * eqPair a c x) - mean p G := by
  simp only [mean,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro x _
  linear_combination p x * G x * triple_count a b c x

theorem triple_convert {G : Law V}
    (ab : a ∈ U) (bc : b ∈ U) (ca : c ∈ U)
    (g : ∀ S ⊆ U, S.card ≤ 2 → ∀ H, reads S H →
      mean p (fun x => G x * H x) = mean q (fun x => G x * H x)) :
    mean p (fun x => G x * indicator (three a b c) x) =
      mean q (fun x => G x * indicator (three a b c) x) := by
  have one : mean p G = mean q G := by
    simpa using g ∅ (empty_subset _) (by simp) (fun _ => 1) (fun _ _ _ => rfl)
  have pair (u v : V) (m : u ∈ U) (n : v ∈ U) :
      mean p (fun x => G x * eqPair u v x) = mean q (fun x => G x * eqPair u v x) := by
    apply g {u,v} (by simp [insert_subset_iff,m,n]) card_le_two
    intro x y t
    by_cases r : y u = y v <;>
      simp [eqPair,indicator,t u (by simp),t v (by simp),r]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [triple_mean,triple_mean,pair a b ab bc,pair b c bc ca,pair a c ab ca,one]

theorem double_match (t : TestsOn U p q)
    (a' : a ∈ U) (b' : b ∈ U) (c' : c ∈ U) (d' : d ∈ U) (e' : e ∈ U) (f' : f ∈ U) :
    mean p (indicator fun x => three a b c x ∧ three d e f x) =
      mean q (indicator fun x => three a b c x ∧ three d e f x) := by
  have prod : (indicator fun x => three a b c x ∧ three d e f x) =
      fun x => indicator (three a b c) x * indicator (three d e f) x := by
    funext x
    by_cases n : three a b c x <;> simp [indicator,n]
  rw [prod]
  apply triple_convert d' e' f'
  intro S s l G g
  simp only [mul_comm _ (G _)]
  apply triple_convert a' b' c'
  intro T u v H k
  apply t (S ∪ T) (union_subset s u) ((card_union_le _ _).trans (by omega))
  intro x y z
  dsimp
  rw [g x y (fun w m => z w (mem_union_left _ m)),k x y (fun w m => z w (mem_union_right _ m))]

assert_kernel_only triple_count
assert_kernel_only double_match
end
end TetraStereo.Clar.TorCost.Locality
