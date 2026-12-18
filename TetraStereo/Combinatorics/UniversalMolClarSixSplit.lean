import TetraStereo.Combinatorics.UniversalMolClarSixOperator

/-! # Expansion of the two X projectors into four Pauli words -/
namespace TetraStereo.Clar.Six
open Finset Inertia Letter Quantum
open scoped Classical
noncomputable section
variable {J : Type*} [DecidableEq J] [Fintype J] {a b : J} {U V T : Finset J}

theorem split_tens (u v w : J → Obs Bool) (at_a : u a = v a + w a)
    (away : ∀ i, i ≠ a → u i = v i ∧ u i = w i) :
    tens u = tens v + tens w := by
  funext x y
  have e : (∏ i ∈ univ.erase a, u i (x i) (y i)) = ∏ i ∈ univ.erase a, v i (x i) (y i) :=
    prod_congr rfl (fun i h => by rw [(away i (mem_erase.mp h).1).1])
  have f : (∏ i ∈ univ.erase a, u i (x i) (y i)) = ∏ i ∈ univ.erase a, w i (x i) (y i) :=
    prod_congr rfl (fun i h => by rw [(away i (mem_erase.mp h).1).2])
  simp only [tens,Pi.add_apply]
  rw [← prod_erase_mul _ (fun i => u i (x i) (y i)) (mem_univ a),
    ← prod_erase_mul _ (fun i => v i (x i) (y i)) (mem_univ a),
    ← prod_erase_mul _ (fun i => w i (x i) (y i)) (mem_univ a),←e,←f,at_a]
  simp only [Pi.add_apply,mul_add]

theorem bundle_insert (au : a ∉ U) (av : a ∉ V) (at' : a ∉ T) :
    tens (bundle (insert a U) V T) = tens (bundle U V T) + tens (bundle U (insert a V) T) := by
  apply split_tens (a := a)
  · simp [bundle,au,labels,av,at']
  intro i m
  simp [bundle,m,labels]

theorem bundle_empty (V T : Finset J) : tens (bundle ∅ V T) = matrix (labels V T) := by
  unfold bundle
  simp [matrix,Function.comp_def]

theorem bundle_pair (ab : a ≠ b) (na : a ∉ T) (nb : b ∉ T) :
    tens (bundle {a,b} ∅ T) =
      (matrix (labels ∅ T) + matrix (labels {b} T)) +
      (matrix (labels {a} T) + matrix (labels {a,b} T)) := by
  rw [bundle_insert (show a ∉ ({b} : Finset J) by simp [ab]) (notMem_empty _) na]
  rw [show ({b} : Finset J) = insert b ∅ from rfl,
    bundle_insert (notMem_empty b) (notMem_empty b) nb,
    bundle_insert (notMem_empty b) (show b ∉ insert a (∅ : Finset J) by simp [ab.symm]) nb]
  simp only [bundle_empty,insert_empty_eq]
  rw [Finset.pair_comm b a]

theorem pair_many {H W : Type*} [Fintype H] [Fintype W] (D : Obs H) (M : W → Obs H) :
    pair D (∑ j, M j) = ∑ j, pair D (M j) := by
  simp only [Quantum.pair,sum_apply,mul_sum]
  rw [sum_comm (s := (univ : Finset W))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem two_words {r : ℕ} (A : Ens (Spin J) r) {L : List J}
    (nd : L.Nodup) (ab : a ≠ b) (na : a ∉ L) (nb : b ∉ L) :
    4 * ∑ z, character L z * read A (tens (proj ∘ choice {a,b} z)) =
      (read A (matrix (labels ∅ L.toFinset)) + read A (matrix (labels {b} L.toFinset))) +
      (read A (matrix (labels {a} L.toFinset)) + read A (matrix (labels {a,b} L.toFinset))) := by
  have an : a ∉ L.toFinset := by simpa using na
  have bn : b ∉ L.toFinset := by simpa using nb
  have dis : Disjoint ({a,b} : Finset J) L.toFinset := by simp [an,bn]
  have w := weighted nd dis
  rw [bundle_pair ab an bn] at w
  have v := congrArg (pair (gram A)) w
  rw [show (2:ℂ)^({a,b} : Finset J).card = 4 by norm_num [ab]] at v
  simp only [pair_scaled,pair_many,pair_add] at v
  exact v

assert_kernel_only bundle_pair
assert_kernel_only two_words
end
end TetraStereo.Clar.Six
