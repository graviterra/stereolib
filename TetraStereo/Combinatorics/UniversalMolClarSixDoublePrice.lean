import TetraStereo.Combinatorics.UniversalMolClarSixDoublePanel

/-! # Sharp moment-line supplement at even dimension with binary weight three
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {S : Finset ℂ} {n : ℕ}

theorem Panel.rank (h : Panel n S) : RankOne (n+1) (2*n+1+S.card) := by
  let J := Fin (2*n+1) ⊕ S
  have p : Fintype.card J = 2*n+1+S.card := by simp [J]
  let e := (Fintype.equivFinOfCardEq p).symm
  let z : J → ℂ := Sum.elim (fun j => base j.val) Subtype.val
  refine ⟨fun i => moment (n+1) (z (e i)),?_⟩
  intro x y t
  refine h.signals (fun j => ?_) (fun q u => ?_)
  · simpa [z] using t (e.symm (.inl j))
  simpa [z] using t (e.symm (.inr ⟨q,u⟩))

theorem erase_one (S : Finset ℂ) : ∃ z, (S.erase z).card = S.card-1 := by
  rcases eq_empty_or_nonempty S with rfl|⟨z,h⟩
  · exact ⟨0,by simp⟩
  exact ⟨z,card_erase_of_mem h⟩

theorem conditional_price (r : ℕ) (u : alpha r = 2) (w : WangXu (2*r+1)) :
    IsLeast {k | ∃ S : Finset ℂ, S.card = k ∧ Panel (2*r+1) S} (4*r-1) := by
  have p : alpha (2*r+1) = 3 := by rw [alpha_odd,u]
  have q := alpha_le r
  obtain ⟨T,g⟩ := robust p.ge
  refine ⟨⟨T,by rw [g.size];omega,of_flexible g.flex⟩,?_⟩
  rintro k ⟨S,e,h⟩
  obtain ⟨z,b⟩ := erase_one S
  have t := w _ (h.reduce z).rank.hermitian
  have o : Odd (2*r+1) := ⟨r,rfl⟩
  have v : bonus (2*r+1) 2 = 1 := by
    rw [bonus,if_neg (fun l => (by decide : (2:ℕ)%4 ≠ 3) l.2),if_pos ⟨o,rfl⟩]
  rw [Nat.add_sub_cancel,alpha_even,u,v,b,e] at t
  omega

theorem conditional_eight (w : WangXu 7) :
    IsLeast {k | ∃ S : Finset ℂ, S.card = k ∧ Panel 7 S} 11 :=
  conditional_price 3 (by decide) w

assert_kernel_only Panel.rank
assert_kernel_only conditional_price
assert_kernel_only conditional_eight
end
end TetraStereo.Clar.Six.Double
