import TetraStereo.Combinatorics.FourLawVNecessary

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {u : (ZMod p)ˣ}

open Fold Anchor

/-- Exact restricted search space. The amplified rank, weighted
and symmetry conditions are consequences, never assumptions on the data. -/
theorem boundary :
    6 < orderAt p ↔ 17 ≤ p ∧ ¬ ((p-1)/2).Prime ∧
      ∃ v w : ZMod p → Bool, Tie6 v w ∧ (∃ s, Blind v s) ∧
        (∀ s, Blind v s ↔ Blind w s) ∧
        (∀ u, Around v u ↔ Around w u) ∧
        (∀ z, z ∈ views v ∨ z ∈ views w → Hard z) ∧
        ∀ C : Finset (Demand v), Covers C → ∃ T : Finset (Demand v),
          T ⊆ C ∧ T.card ≤ 2 ∧ ∀ a : Steps p, ∃ s ∈ T, s.val a ≠ Fold.request v w s := by
  rw [six_boundary]
  constructor
  · rintro ⟨large,na,v,w,t,b,e,f⟩
    have hp := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have bad : v ∉ views w := by
      intro yes
      obtain ⟨T,sub,sz,fail⟩ := f univ full_cover
      obtain ⟨a,ha⟩ := (two_requests hp t _ full_cover).mp yes T sub sz
      obtain ⟨s,hs,h⟩ := fail a
      exact h (ha s hs)
    exact ⟨large,na,v,w,t,b,e,same_symmetries hp t,whole hp t.eq bad,f⟩
  rintro ⟨large,na,v,w,t,b,e,_,_,f⟩
  exact ⟨large,na,v,w,t,b,e,f⟩

/-- A one-sided cover by the proved recovery tests is sufficient. -/
theorem cover (h : ∀ v : ZMod p → Bool, ∃ z ∈ views v, ¬ Hard z) : orderAt p ≤ 6 := by
  by_contra! lt
  obtain ⟨_,_,v,_,_,_,_,_,all,_⟩ := boundary.mp lt
  obtain ⟨z,hz,bad⟩ := h v
  exact bad (all z (Or.inl hz))

assert_kernel_only six
assert_kernel_only rank_six
assert_kernel_only tight_six
assert_kernel_only quarter_six
assert_kernel_only same_symmetries
assert_kernel_only symmetry_six
assert_kernel_only large_six
assert_kernel_only boundary
assert_kernel_only cover
#print axioms six
#print axioms tight_six
#print axioms same_symmetries
#print axioms boundary
#print axioms cover

end Closing
end Spectral

end Law

end
end TetraStereo.Four
