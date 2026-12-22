import TetraStereo.Combinatorics.FourLawRUCancelTorsion

namespace TetraStereo.Four.Law.Spectral.Binary
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {s t : AddChar G ℂ} {m a : ℕ}


variable {g : G}

/-- A sparse test on the support of a single array, with no conditions
on frequencies outside the listed set except divisibility of their orders. -/
def SparseSupport (x : G → I → ℂ) (g : G) (s : AddChar G ℂ) : Prop :=
  (∀ n, Orders x g n → n ∣ orderOf (s g)) ∧
  (∃ i, coeff x s i ≠ 0) ∧
  (2 ∣ orderOf (s g) → ∃ l, coeff x (2 • s) l ≠ 0) ∧
  (6 ∣ orderOf (s g) → (∃ k, coeff x (3 • s) k ≠ 0) ∨ (∃ k, coeff x (4 • s) k ≠ 0))

theorem sparse_align (hg : Generated g) (hx : Rational x) (hy : Rational y)
    (eq : Deck 3 x y) (h : SparseSupport x g s) :
    ∃ a : G, y = fun u => x (a+u) := by
  obtain ⟨cover,⟨i,ns⟩,dbl,extra⟩ := h
  have hm := root_order s g
  have kill := period hg s
  apply from_powers hg hx hy eq (r := ratio x y s i) _ cover
  by_cases he : 2 ∣ orderOf (s g)
  · obtain ⟨l,n2⟩ := dbl he
    apply even_powers hx hy eq ns n2 hm he kill
    by_cases h3 : 3 ∣ orderOf (s g)
    · rcases extra (by omega) with ⟨k,n3⟩|⟨k,n4⟩
      · exact three_torsion hx eq ns n2 n3 hm kill
      exact four_torsion hx eq ns n2 n4 hm kill
    have n3 := survives hx hm kill ns (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
    exact three_torsion hx eq ns n2 n3 hm kill
  exact powers hx hy eq ns hm (Nat.odd_iff.mpr (by omega)) kill

open Select Closing Multiplier

variable {p : ℕ} [Fact p.Prime]

/-- Six-site ties align the pair profiles. There is no reflection hypothesis here. -/
theorem sparse_pair {x y : ZMod p → Bool} {g : Steps p} {s : AddChar (Steps p) ℂ}
    (tie : Tie6 x y) (hg : Generated g) (test : SparseSupport (profile x) g s) :
    ∃ a : Steps p, profile y = fun u => profile x (a+u) :=
  sparse_align hg (profile_rat x) (profile_rat y) (profile_deck tie) test

theorem sparse_tie {x y : ZMod p → Bool} {g : Steps p} {s : AddChar (Steps p) ℂ}
    (hp : Odd p) (tie : Tie6 x y) (h : Around x (-1)) (hg : Generated g)
    (test : SparseSupport (profile x) g s) : x ∈ views y :=
  aligned hp tie h (sparse_pair tie hg test)

theorem sparse_six {x : ZMod p → Bool} {g : Steps p} {s : AddChar (Steps p) ℂ}
    (hp : Odd p) (h : Around x (-1)) (hg : Generated g)
    (test : SparseSupport (profile x) g s) (y : ZMod p → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun u => view_eq u 6⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with e|e
  · exact sparse_tie hp ⟨e,no_tie hp _,eq⟩ h hg test
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i;simp [flip,step]
  have f := sparse_tie hp (y := flip y) ⟨e,no_tie hp _,eq.trans (view_eq fy 6).symm⟩ h hg test
  exact (cutoff (n := p) (k := orderAt p)).mp le_rfl x y
    ((view_eq f _).trans (view_eq fy _))

assert_kernel_only sparse_pair
assert_kernel_only sparse_six
#print axioms sparse_pair
#print axioms sparse_six

end
end TetraStereo.Four.Law.Spectral.Binary
