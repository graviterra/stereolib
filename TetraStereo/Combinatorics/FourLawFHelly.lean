import TetraStereo.Combinatorics.FourLawFConflict

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

/-- Helly property for character fibers on an arbitrary finite abelian group.
The dimension parameter controls the p-torsion for every prime p. -/
theorem helly {d : ℕ} (r : RankLe G d) (s : I → AddChar G ℂ) (c : I → ℂ)
    (small : ∀ T : Finset I, T.card ≤ d+1 → ∃ a : G, ∀ i ∈ T, s i a = c i)
    (T : Finset I) : ∃ a : G, ∀ i ∈ T, s i a = c i := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.card ≤ d+1
    · exact small T h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    let U := T.erase i
    obtain ⟨a,ha⟩ := ih U (erase_ssubset hi)
    obtain ⟨b,hb⟩ := small {i} (by simp)
    have b0 := hb i (mem_singleton_self _)
    have others (j : U) := ih (T.erase j.val) (erase_ssubset (mem_erase.mp j.property).2)
    choose z hz using others
    by_contra bad
    have rank : Fintype.card U ≤ d := by
      refine conflict r (fun j : U => s j.val) (s i) (b-a) ?_ (fun j => z j-a) ?_ ?_
      · intro g hg e
        apply bad
        refine ⟨g+a,fun j hj => ?_⟩
        rw [AddChar.map_add_eq_mul]
        by_cases ji : j = i
        · subst j
          rw [e,AddChar.map_sub_eq_div,div_mul_cancel₀ _ (clean _ _),b0]
        have u : j ∈ U := mem_erase.mpr ⟨ji,hj⟩
        rw [show s j g = 1 from hg ⟨j,u⟩,one_mul,ha j u]
      · intro j
        rw [AddChar.map_sub_eq_div,AddChar.map_sub_eq_div,b0,hz j i
          (mem_erase.mpr ⟨Ne.symm (mem_erase.mp j.property).1,hi⟩)]
      intro j l ne
      have jl : j.val ≠ l.val := fun e => ne (Subtype.ext e)
      rw [AddChar.map_sub_eq_div,hz l j.val (mem_erase.mpr ⟨jl,(mem_erase.mp j.property).2⟩),
          ← ha j.val j.property,div_self (clean _ _)]
    rw [Fintype.card_coe] at rank
    have sz : U.card + 1 = T.card := card_erase_add_one hi
    omega

assert_kernel_only helly

end Spectral

end Law

end
end TetraStereo.Four
