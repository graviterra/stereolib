import TetraStereo.Replication.SplitBound
import TetraStereo.Replication.SplitBend
import TetraStereo.Replication.GraphOptimum

/-!
# The minimum two-edge product as a sharp correction

One nonbipartite subgraph suffices for a lower bound. A minimum product
realized at a degree-two vertex separating the two colors of its deletion
gives the matching order.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
open scoped Classical
universe u v
variable {I : Type u} [Fintype I]

/-- A nonbipartite subgraph raises the vertex-and-edge bound by the
smallest product of two consecutive edge weights inside the subgraph. -/
theorem delay_turn_bound {J : Type v} [Fintype J] (G H : Graph I)
    (sub : ∀ i j, 0 < H.q i j → 0 < G.q i j)
    (odd : ¬ ∃ b : I → Bool, ∀ i j, b i = b j → H.q i j = 0)
    (T : ℕ) (lo : ∀ i j k, j ≠ k → 0 < H.q i j → 0 < H.q i k → T ≤ G.q i j * G.q i k)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    2 * Fintype.card I + (∑ i, ∑ j, G.q i j) + 2 * T ≤ 2 * ∑ j, w j := by
  let p := fun i j => if 0 < H.q i j then T else 0
  have hp : CutPrices G H p := by
    refine ⟨sub,fun i j => by simp only [p,H.symm i j],?_,?_⟩
    · intro i j h
      by_contra n
      simp [p,n] at h
    · intro i j k ne a b
      simpa only [p,if_pos a] using lo i j k ne a b
  obtain ⟨b,bound⟩ := delay_cut_bound G H p hp g hg w hw
  obtain ⟨i,j,e,h⟩ : ∃ i j, b i = b j ∧ 0 < H.q i j := by
    by_contra! no
    exact odd ⟨b,fun i j eq => Nat.eq_zero_of_le_zero (no i j eq)⟩
  have ne : i ≠ j := by rintro rfl; rw [H.diag] at h; omega
  let S := fun i => ∑ j, if b i = b j then p i j else 0
  have one (i j : I) (eq : b i = b j) (a : 0 < H.q i j) : T ≤ S i := by
    have t := single_le_sum (s := univ) (f := fun k => if b i = b k then p i k else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    simpa only [if_pos eq,p,if_pos a] using t
  have both := sum_le_sum_of_subset_of_nonneg (f := S) (subset_univ ({i,j} : Finset I))
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair ne] at both
  have paid := (Nat.add_le_add (one i j e h) (one j i e.symm (by rwa [H.symm]))).trans both
  rw [two_mul T]
  exact (Nat.add_le_add_left paid _).trans bound

/-- A sharp result for a graph with one optimal two-edge path. The
witness subgraph can ignore other edges, including cheap pendant edges. -/
theorem delay_one_turn (G H : Graph I) (m a b : I) (c : I → Bool)
    (hm : ∀ j, 0 < G.q m j ↔ j = a ∨ j = b)
    (hc : ∀ i j, i ≠ m → j ≠ m → 0 < G.q i j → c i ≠ c j)
    (ha : c a = false) (hb : c b = true)
    (sub : ∀ i j, 0 < H.q i j → 0 < G.q i j)
    (odd : ¬ ∃ u : I → Bool, ∀ i j, u i = u j → H.q i j = 0)
    (lo : ∀ i j k, j ≠ k → 0 < H.q i j → 0 < H.q i k →
      G.q m a * G.q m b ≤ G.q i j * G.q i k) :
    ∃ f : I → ℕ, Cheapest G f ∧
      2 * (∑ i, paths G f i) = 2 * Fintype.card I + (∑ i, ∑ j, G.q i j) +
        2 * (G.q m a * G.q m b) ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  obtain ⟨f,hf,cost⟩ := splitBend G m a b c hm hc ha hb
  refine ⟨f,⟨hf,?_⟩,cost,legal_gains (order_form G f hf),unit_totals G f,?_⟩
  · intro t ht
    have z := delay_turn_bound G H sub odd _ lo _ (legal_gains (order_form G t ht))
      (paths G t) (fun i => (unit_totals G t i).symm ▸ one_pos)
    omega
  · intro J _ g hg w hw
    have z := delay_turn_bound G H sub odd _ lo g hg w hw
    omega

#print axioms delay_turn_bound
#print axioms delay_one_turn
end Replication.GraphMargin
