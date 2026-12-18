import TetraStereo.Combinatorics.UniversalMolClarQuadratic

/-! # A finite list of exceptional scales

This statement makes no measure-theoretic assertion and applies
to every full-support input, even an exceptional one. For a chosen
pair, at most twice the number of nonidentity candidates can hide
a disagreement on that pair as their common scale varies.
-/
namespace TetraStereo.Clar.Comparison
open Finset
open scoped Classical
noncomputable section
variable {D : Type*} [Fintype D] {a : D → ℂ} {T : Finset (D × D)} {r : D}
variable {Ω : Type*} [Fintype Ω] (Q : Rows D Ω)

theorem exceptional (tree : Reaches T r univ) (f : Full a) (i j : D) :
    ∃ X : Finset ℝ, X.card ≤ 2 * (2 ^ T.card - 1) ∧
      ∀ t : ℝ, t ≠ 0 → Bad Q T i j (stretch i j t a) → t ∈ X := by
  by_cases e : i = j
  · subst j
    refine ⟨∅,by simp,fun t _ bad => ?_⟩
    obtain ⟨b,m,_,n⟩ := bad
    exact (n (by simp only [together,← two_mul,map_mul,m.1])).elim
  obtain ⟨S,eq,h⟩ := count tree f
  have self : a ∈ S := by
    rw [← mem_coe,eq]
    exact ⟨⟨fun _ => rfl,fun _ _ => rfl⟩,rfl⟩
  choose F size rule using cover Q i j e a
  refine ⟨(S.erase a).biUnion F,?_,?_⟩
  · calc
      _ ≤ ∑ b ∈ S.erase a, (F b).card := card_biUnion_le
      _ ≤ ∑ _b ∈ S.erase a, 2 := sum_le_sum fun b _ => size b
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem self,mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)
  · intro t n bad
    obtain ⟨b,hb,d,u⟩ := anchor_bad Q n f r bad
    have mem : b ∈ S := by rwa [← mem_coe,eq]
    have ne : b ≠ a := fun g => d (congrArg (together i j) g.symm)
    exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ne,mem⟩,rule b t hb.1.1 d u⟩

assert_kernel_only exceptional
end
end TetraStereo.Clar.Comparison
