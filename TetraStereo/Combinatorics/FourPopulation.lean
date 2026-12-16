import TetraStereo.Combinatorics.FourSupport

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {S A B : Type} [Fintype S] {k : ℕ}

/-- Exact multiplicity of a binary configuration in a finite experiment. -/
def freq (s : Finset A) (u : A → S → Bool) (x : S → Bool) : ℕ :=
  (s.filter fun i => u i = x).card

theorem hits (s : Finset A) (u : A → S → Bool) (x : S → Bool) :
    0 < freq s u x ↔ x ∈ s.image u := by
  simp [freq,card_pos,Finset.Nonempty]

variable [DecidableEq S]

theorem regroup (s : Finset A) (u : A → S → Bool) (f : (S → Bool) → ℝ) :
    ∑ i ∈ s, f (u i) = ∑ x, (freq s u x : ℝ) * f x := by
  rw [← sum_fiberwise' _ u f]
  simp only [sum_const,nsmul_eq_mul,freq]

/-- A small support on just one side suffices. Repetitions and the size of
    the competing population are unrestricted. -/
theorem population {s : Finset A} {t : Finset B} {u : A → S → Bool} {v : B → S → Bool}
    (h : ∀ f, Order raw k f → ∑ i ∈ s, f (u i) = ∑ j ∈ t, f (v j))
    (small : (s.image u).card < 2^k) : freq s u = freq t v := by
  let δ := fun x => (freq s u x : ℝ) - freq t v x
  have zero : Invisible k univ δ := by
    intro f hf
    simp only [δ,sub_mul,sum_sub_distrib,← regroup,h f hf,sub_self]
  funext x
  by_contra neq
  have ne : δ x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast neq)
  have large := (support_bound zero ⟨x,mem_univ _,ne⟩).1
  apply small.not_ge
  refine large.trans (card_le_card ?_)
  intro y hy
  rw [← hits]
  have a := sub_pos.mp (show 0 < (freq s u y : ℝ) - freq t v y from (mem_filter.mp hy).2)
  exact lt_of_le_of_lt (Nat.zero_le (freq t v y)) (by exact_mod_cast a)

/-- The same one-sided criterion for nonnegative real masses. -/
theorem sparse_law (u v : (S → Bool) → ℝ) (hv : ∀ x, 0 ≤ v x)
    (h : ∀ f, Order raw k f → ∑ x, u x * f x = ∑ x, v x * f x)
    (small : (univ.filter fun x => 0 < u x).card < 2^k) : u = v := by
  have zero : Invisible k univ (fun x => u x - v x) := by
    intro f hf
    simp only [sub_mul,sum_sub_distrib,h f hf,sub_self]
  funext x
  by_contra neq
  have a := (support_bound zero ⟨x,mem_univ _,sub_ne_zero.mpr neq⟩).1
  refine small.not_ge (a.trans (card_le_card ?_))
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,(hv y).trans_lt (sub_pos.mp (mem_filter.mp hy).2)⟩

assert_kernel_only population
assert_kernel_only sparse_law

end
end TetraStereo.Four
