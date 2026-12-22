import TetraStereo.Replication.SplitApex
import TetraStereo.Replication.GraphTables
import Mathlib.Data.Fintype.BigOperators

/-!
# Adjoining a probe and a rival to a legal score table

The fresh probe scores one on the fresh row. To make that row a sink,
charge it for each old hit and pay the total with extra fresh probes.
To make it a source, use a single fresh probe and charge the old rows.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I J : Type*}

namespace SplitTable
variable [Fintype J]

private def table (g : I → J → ℝ) (a : I → ℕ) (b : J → ℕ) :
    Option I → Option J → ℝ
  | none, none => 1
  | none, some j => -(b j : ℝ)
  | some i, none => -(a i : ℝ)
  | some i, some j => g i j

private def word (w : J → ℕ) (n : ℕ) : Option J → ℕ
  | none => n
  | some j => w j

variable (g : I → J → ℝ) (a : I → ℕ) (b : J → ℕ)

private lemma fresh (v : Option J → ℕ) :
    (∑ j, table g a b none j * (v j : ℝ)) =
      (v none : ℝ) - ((∑ j, b j * v (some j) : ℕ) : ℝ) := by
  simp [Fintype.sum_option,table,neg_mul,sum_neg_distrib,sub_eq_add_neg]

private lemma old (v : Option J → ℕ) (i : I) :
    (∑ j, table g a b (some i) j * (v j : ℝ)) =
      (∑ j, g i j * (v (some j) : ℝ)) - ((a i * v none : ℕ) : ℝ) := by
  simp [Fintype.sum_option,table,neg_mul,sub_eq_add_neg,add_comm]

private lemma incident {G : Graph I} (hg : Legal G g) (i : I) (q : ℕ)
    (charge : q ≤ a i ∨ ∀ j, 0 < g i j → q ≤ b j)
    (v : Option J → ℕ) (short : (∑ j, v j) ≤ q + 1) :
    (∑ j, table g a b none j * (v j : ℝ)) ≤ 0 ∨
      (∑ j, table g a b (some i) j * (v j : ℝ)) ≤ 0 := by
  rw [fresh,old]
  rw [Fintype.sum_option] at short
  by_contra! wins
  have net : (a i * v none : ℕ) < ∑ j, v (some j) := by
    have cap : (∑ j, g i j * (v (some j) : ℝ)) ≤ ∑ j : J, (v (some j) : ℝ) :=
      sum_le_sum fun j _ => mul_le_of_le_one_left (Nat.cast_nonneg _) (hg.cap i j)
    exact_mod_cast (sub_pos.mp wins.2).trans_le cap
  have paid : (∑ j, b j * v (some j)) < v none := by
    exact_mod_cast sub_pos.mp wins.1
  rcases charge with h | h
  · have := Nat.le_mul_of_pos_right (a i) (show 0 < v none by omega)
    omega
  obtain ⟨j,gj,wj⟩ : ∃ j, 0 < g i j ∧ 0 < v (some j) := by
    by_contra! no
    have nonpos : (∑ j, g i j * (v (some j) : ℝ)) ≤ 0 := by
      apply sum_nonpos
      intro j _
      rcases le_or_gt (g i j) 0 with u|u
      · exact mul_nonpos_of_nonpos_of_nonneg u (Nat.cast_nonneg _)
      · simp [Nat.eq_zero_of_le_zero (no j u)]
    exact (sub_pos.mp wins.2).not_ge (nonpos.trans (Nat.cast_nonneg _))
  have cost := (h j gj).trans (Nat.le_mul_of_pos_right (b j) wj)
  have le := single_le_sum (s := univ) (f := fun j => b j * v (some j))
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  have : q < v none := lt_of_le_of_lt (cost.trans le) paid
  omega

private lemma legal {G : Graph I} (hg : Legal G g) (r : I → ℕ)
    (charge : ∀ i, r i ≤ a i ∨ ∀ j, 0 < g i j → r i ≤ b j) :
    Legal (apex G r) (table g a b) := by
  constructor
  · rintro (_|i) (_|j)
    · exact le_rfl
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one
    · exact (neg_nonpos.mpr (Nat.cast_nonneg _)).trans zero_le_one
    · exact hg.cap i j
  · rintro (_|i) (_|k) (_|j) <;> simp [table]
    exact hg.single i k j
  · rintro (_|i) (_|k) ne v short
    · exact (ne rfl).elim
    · exact incident g a b hg k _ (charge k) v short
    · exact (incident g a b hg i _ (charge i) v short).symm
    rw [old,old]
    rw [Fintype.sum_option] at short
    have h := hg.block i k (fun e => ne (congrArg some e)) (fun j => v (some j))
      (le_trans (Nat.le_add_left _ _) short)
    exact h.imp (fun t => (sub_le_self _ (Nat.cast_nonneg _)).trans t)
      (fun t => (sub_le_self _ (Nat.cast_nonneg _)).trans t)

end SplitTable
open SplitTable

/-- The sink pays exactly the indicated sum of weighted old hits. -/
theorem sink_table [Fintype I] [Fintype J] (G : Graph I) (r : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Legal (apex G r) u ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
      (∑ j, v j) = 1 + ∑ j, w j + ∑ i, r i * hits g w i := by
  let b := fun j => ∑ i, if 0 < g i j then r i else 0
  let n := ∑ j, b j * w j
  refine ⟨table g 0 b,word w (1+n),legal g 0 b hg r ?_,?_,?_⟩
  · intro i
    right
    intro j pos
    have le := single_le_sum (s := univ) (f := fun i => if 0 < g i j then r i else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    simpa [b,pos] using le
  · rintro (_|i)
    · rw [fresh,sub_pos]
      change (n : ℝ) < ((1+n : ℕ) : ℝ)
      exact_mod_cast (show n < 1+n by omega)
    · simpa [table,word] using hw i
  · have eq : n = ∑ i, r i * hits g w i := by
      simp only [n,b,hits,sum_mul,mul_sum]
      rw [sum_comm]
      simp [ite_mul,mul_ite]
    rw [Fintype.sum_option]
    simp only [word,eq]
    omega

/-- The source uses one fresh probe without changing any old hit count. -/
theorem source_table [Fintype I] [Fintype J] (G : Graph I) (r : I → ℕ) (g : I → J → ℝ)
    (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) :
    ∃ (u : Option I → Option J → ℝ) (v : Option J → ℕ),
      Legal (apex G r) u ∧ (∀ i, 0 < ∑ j, u i j * (v j : ℝ)) ∧
      hits u v none = 1 ∧ (∀ i, hits u v (some i) = hits g w i) := by
  refine ⟨table g r 0,word w 1,legal g r 0 hg r (fun _ => Or.inl le_rfl),?_,?_,?_⟩
  · rintro (_|i)
    · simp [table,word]
    · rw [old,sub_pos]
      simpa [word] using hw i
  · simp [hits,Fintype.sum_option,table,word]
  · intro i
    simp [hits,Fintype.sum_option,table,word]

#print axioms sink_table
#print axioms source_table
end Replication.GraphMargin
