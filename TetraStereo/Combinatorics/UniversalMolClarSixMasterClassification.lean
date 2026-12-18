import TetraStereo.Combinatorics.UniversalMolClarSixMasterExternal

/-! # Conditional classification and exact prices at odd dimensions of weight three
-/
namespace TetraStereo.Clar.Six.Master
open Finset Curve Frame Eight
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {d : ℕ}

theorem conditional_exact (w : WangXu d) (u : Odd d) (v : alpha (d-1) = 3) :
    IsLeast {t | RankOne d t} (4*d-6) ∧ IsLeast {t | Hermitian d t} (4*d-6) := by
  have a := possible v.ge
  have b : bonus d (alpha (d-1)) = 2 := by rw [v,bonus,if_pos ⟨u,rfl⟩]
  have l (t : ℕ) (h : Hermitian d t) : 4*d-6 ≤ t := by
    have e := w t h
    rw [b,v] at e
    omega
  exact ⟨⟨a,fun {_} h => l _ (RankOne.hermitian h)⟩,⟨a.hermitian,fun {_} => l _⟩⟩

theorem odd_criterion (w : WangXu d) (p : 4 < d) (u : Odd d) :
    RankOne d (4*d-6) ↔ 3 ≤ alpha (d-1) := by
  refine ⟨fun h => ?_,possible⟩
  have e := w _ h.hermitian
  by_contra! t
  by_cases v : alpha (d-1) = 2
  · have a : bonus d (alpha (d-1)) = 1 := by
      rw [v,bonus,if_neg (fun q => (by decide : (2:ℕ)%4 ≠ 3) q.2),if_pos ⟨u,rfl⟩]
    omega
  omega

theorem conditional_criterion (w : WangXu d) (s : Spinor d) (p : 4 < d) :
    RankOne d (4*d-6) ↔ 3 ≤ alpha (d-1) := by
  rcases Nat.even_or_odd d with e|o
  · refine ⟨fun h => ?_,possible⟩
    have y := w _ h.hermitian
    by_contra! t
    obtain ⟨k,v,a⟩ := exceptional p e (by omega)
    exact s k v a h
  exact odd_criterion w p o

theorem conditional_eight (w : WangXu 8) :
    RankOne 8 26 ∧ ∀ t, RankOne 8 t → 24 ≤ t := by
  refine ⟨possible (d := 8) (by decide),fun t h => ?_⟩
  have a := w t h.hermitian
  rw [show alpha (8-1) = 3 by decide] at a
  omega

theorem conditional_fifteen (w : WangXu 15) : IsLeast {t | RankOne 15 t} 54 :=
  (conditional_exact w (by decide) (by decide)).1

assert_kernel_only conditional_exact
assert_kernel_only odd_criterion
assert_kernel_only conditional_criterion
assert_kernel_only conditional_eight
assert_kernel_only conditional_fifteen
end
end TetraStereo.Clar.Six.Master
