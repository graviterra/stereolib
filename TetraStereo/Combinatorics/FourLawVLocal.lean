import TetraStereo.Combinatorics.FourLawVExchange

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}

variable {i j : ZMod n}
omit [NeZero n] in
theorem is_swap (hi : x i = true) (hj : x j = false) : Swap x (moved x i j) i j := by
  have ne : i ≠ j := by rintro rfl;simp [hi] at hj
  refine ⟨ne,hi,by simp [moved,ne.symm],?_⟩
  intro a
  by_cases h : a = i
  · simp [raw,moved,h,hi,ne]
  by_cases g : a = j
  · simp [raw,moved,g,hj,ne.symm]
  simp [raw,moved,h,g]

theorem aligned_locate (odd : Odd n) (h : Local x)
    (e : parityCounts 6 x = parityCounts 6 y) (bad : x ∉ views y) :
    ∃ i j, x i = true ∧ x j = false ∧ moved x i j ∈ views y := by
  rw [one_arity (by decide) (by decide)] at e
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) e.symm) with a|a
  · exact locate ⟨a,no_tie odd _,e⟩ h bad
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  have back (z : ZMod n → Bool) (g : z ∈ views (flip y)) : z ∈ views y :=
    (cutoff (n := n) (k := orderAt n)).mp le_rfl z y ((view_eq g _).trans (view_eq fy _))
  obtain ⟨i,j,u,v,c⟩ := locate (y := flip y)
    ⟨a,no_tie odd _,e.trans (view_eq fy _).symm⟩ h (fun s => bad (back x s))
  exact ⟨i,j,u,v,back _ c⟩

variable [Fact p.Prime] {v : ZMod p → Bool}

/-- The entire six-site reconstruction problem for a reference satisfying
the local rank threshold reduces to its k(p-k) single exchanges. -/
theorem local_iff (hp : Odd p) (h : Local v) :
    (∀ w, parityCounts 6 v = parityCounts 6 w → v ∈ views w) ↔
      ∀ i j, v i = true → v j = false → pairs v ≠ pairs (moved v i j) →
        parityCounts 6 v = parityCounts 6 (moved v i j) → v ∈ views (moved v i j) := by
  refine ⟨fun all _ _ _ _ _ => all _,?_⟩
  intro test w e
  by_contra bad
  obtain ⟨i,j,a,b,m⟩ := aligned_locate hp h e bad
  have ne : v ∉ views (moved v i j) := fun g => bad
    ((cutoff (n := p) (k := orderAt p)).mp le_rfl v w ((view_eq g _).trans (view_eq m _)))
  exact ne (test i j a b (fun g => ne (reflect (is_swap a b) g))
    (e.trans ((one_arity (by decide) (by decide)).mpr (view_eq m _)).symm))

assert_kernel_only is_swap
assert_kernel_only aligned_locate
assert_kernel_only local_iff
#print axioms local_iff

end Anchor
end Spectral

end Law

end
end TetraStereo.Four
