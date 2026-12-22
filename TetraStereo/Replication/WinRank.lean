import TetraStereo.Replication.Wins
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# A bound on the real rank of the first winning count vectors

Choose one winning word of minimum squared norm for each parity.
The chosen words span all wins. A least-energy counterexample and
its chosen representative have a winning midpoint of smaller energy.
-/

noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ} {v : I → J → ℝ}

def energy (c : J → ℕ) : ℤ := ∑ j, (c j : ℤ)^2

def vec (w : Word J N) : J → ℝ := fun j => (w.val j : ℝ)

lemma midpoint_energy {a b c : J → ℕ} (ab : a ≠ b)
    (eq : ∀ j, c j + c j = a j + b j) (le : energy a ≤ energy b) :
    energy c < energy b := by
  have key (j : J) : 4 * (c j : ℤ)^2 + ((a j : ℤ) - b j)^2 =
      2 * ((a j : ℤ)^2 + (b j : ℤ)^2) := by
    have cast : (c j : ℤ) + c j = a j + (b j : ℤ) := by
      rw [← Nat.cast_add, ← Nat.cast_add, eq]
    nlinarith [congrArg (fun x : ℤ => x^2) cast]
  have h := sum_congr (s₁ := (univ : Finset J)) rfl (fun j _ => key j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at h
  have pos : 0 < ∑ j, ((a j : ℤ) - b j)^2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ab
    apply sum_pos' (fun _ _ => sq_nonneg _)
    refine ⟨i, mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)⟩
    exact_mod_cast hi
  unfold energy at le ⊢
  omega

lemma midpoint_span {a b c : Word J N} {L : Submodule ℝ (J → ℝ)}
    (eq : ∀ j, c.val j + c.val j = a.val j + b.val j)
    (ha : vec a ∈ L) (hc : vec c ∈ L) : vec b ∈ L := by
  have e : vec b = vec c + vec c - vec a := by
    funext j
    simp only [vec, Pi.sub_apply, Pi.add_apply]
    rw [← Nat.cast_add, eq, Nat.cast_add, add_comm, add_sub_cancel_right]
  rw [e]
  exact L.sub_mem (L.add_mem hc hc) ha

/-- Ordinary linear rank of the integer count vectors, regarded as real vectors. -/
def wordRank (s : Finset (Word J N)) :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range fun w : ↥s => vec w.val))

/-- A midpoint-closed family of wins is spanned by one minimum-energy
representative of each parity. The number of parities bounds its rank. -/
theorem rank_le_parities (v : I → J → ℝ) (n : ℕ) :
    wordRank (wins v n) ≤ (parities (wins v n)).card := by
  classical
  let s := wins v n
  let P := parities s
  have select (p : ↥P) : ∃ w ∈ s, oddSet w.val = p.val ∧
      ∀ u ∈ s, oddSet u.val = p.val → energy w.val ≤ energy u.val := by
    obtain ⟨a, ha, ea⟩ := mem_parities.mp p.property
    let F := s.filter fun u => oddSet u.val = p.val
    obtain ⟨w, hw, hmin⟩ := exists_min_image F (fun u => energy u.val)
      ⟨a, mem_filter.mpr ⟨ha, ea⟩⟩
    obtain ⟨mem, eq⟩ := mem_filter.mp hw
    exact ⟨w, mem, eq, fun u hu eu => hmin u (mem_filter.mpr ⟨hu, eu⟩)⟩
  choose rep hs he opt using select
  let L := Submodule.span ℝ (Set.range fun p : ↥P => vec (rep p))
  have all (b : Word J n) (hb : b ∈ s) : vec b ∈ L := by
    by_contra contra
    let F := s.filter fun w => vec w ∉ L
    obtain ⟨w, hw, best⟩ := exists_min_image F (fun u => energy u.val)
      ⟨b, mem_filter.mpr ⟨hb, contra⟩⟩
    obtain ⟨win, bad⟩ := mem_filter.mp hw
    let p : ↥P := ⟨oddSet w.val, mem_parities.mpr ⟨w, win, rfl⟩⟩
    have incl : vec (rep p) ∈ L := Submodule.subset_span ⟨p, rfl⟩
    have ne : (rep p).val ≠ w.val := by
      intro eq
      exact bad ((show rep p = w from Subtype.ext eq) ▸ incl)
    obtain ⟨z, hz⟩ := midpoint_exists (u := rep p) (w := w) (he p)
    have zm : z ∈ s := by
      refine mem_wins.mpr fun i => ?_
      exact midpoint_win hz ((mem_wins.mp (hs p) i).le) (mem_wins.mp win i)
    have lt := midpoint_energy ne hz (opt p w win rfl)
    have small : vec z ∈ L := by
      by_contra hm
      exact lt.not_ge (best z (mem_filter.mpr ⟨zm, hm⟩))
    exact bad (midpoint_span hz incl small)
  have sub : Submodule.span ℝ (Set.range fun w : ↥s => vec w.val) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact all w.val w.property
  have cap : Module.finrank ℝ L ≤ P.card := by
    simpa using (finrank_range_le_card (R := ℝ) (fun p : ↥P => vec (rep p)))
  exact (Submodule.finrank_mono sub).trans cap

/-- Each rival and each real dimension of first wins consume different
nonzero parity slots. First wins all have the same nonzero coordinate sum. -/
theorem first_rank [Fintype I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I + wordRank (wins v (N+1)) ≤ 2 ^ Fintype.card J - 1 :=
  (Nat.add_le_add_left (rank_le_parities v (N+1)) _).trans (first_parity h)

#print axioms rank_le_parities
#print axioms first_rank

end Replication.FiniteBudget
