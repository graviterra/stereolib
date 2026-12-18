import TetraStereo.Combinatorics.UniversalMolClarSpectralLogical

/-! # The parity-sensitive rank obstruction

For a difference without terms below Y weight d, the minimum
complex rank on either side is at least 2^(d−1). Odd d forces
an extra factor of two in the rank of each real part.
-/
namespace TetraStereo.Clar.Quantum.Spectral
open Finset Inertia Letter Matrix
open scoped Classical ComplexConjugate ComplexOrder Matrix
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {d i j : ℕ} {P N : Operator J}

def realFloor (d : ℕ) := if Even d then 2^(d-1) else 2^d

def Below (d : ℕ) (P N : Operator J) :=
  ∀ w, (yset w).card < d → mom P w = mom N w

theorem Below.symm (e : Below d P N) : Below d N P := fun w l => (e w l).symm

theorem signed_below (p : P.PosSemidef) (n : N.PosSemidef)
    (ne : P ≠ N) (hd : 1 ≤ d) (e : Below d P N) :
    let h := p.isHermitian.sub n.isHermitian
    2^(d-1) ≤ positiveCount h ∧ 2^(d-1) ≤ negativeCount h := by
  intro h
  apply inertia h (sub_ne_zero.mpr ne)
  intro w hw
  rw [mom_sub,Pi.sub_apply,sub_eq_zero]
  exact e w (by omega)

theorem rank_below (p : P.PosSemidef) (n : N.PosSemidef)
    (ne : P ≠ N) (hd : 1 ≤ d) (e : Below d P N) : 2^(d-1) ≤ P.rank :=
  (signed_below p n ne hd e).1.trans (positive_le _ rfl n)

theorem part_below_odd (p : P.PosSemidef) (n : N.PosSemidef)
    (ne : P ≠ N) (odd : Odd d) (e : Below d P N) : 2^d ≤ (reMatrix P).rank := by
  obtain ⟨u,du⟩ := odd
  by_contra! small
  have b : RankBound (Ranks.evenTable (mom P)) (reMatrix P).rank := by
    obtain ⟨A,a⟩ := positive_factor p
    rw [a,mom_density,← Ranks.table_part,← rank_realPart]
    exact (rankBound_iff _ _).mpr ⟨_,density_pos _,le_rfl,mom_density _⟩
  apply ne
  apply (mom_psd_eq_iff p n).mp
  apply Ranks.real_rank_strict (m := d-1)
    ((rankBound_iff _ P.rank).mpr ⟨_,p,le_rfl,rfl⟩)
    ((rankBound_iff _ N.rank).mpr ⟨_,n,le_rfl,rfl⟩) b
  · exact fun w hw => e w (by omega)
  · exact ⟨u,by omega⟩
  rw [show d-1+1 = d by omega]
  exact small

theorem part_below (p : P.PosSemidef) (n : N.PosSemidef)
    (ne : P ≠ N) (hd : 1 ≤ d) (e : Below d P N) :
    realFloor d ≤ (reMatrix P).rank := by
  rw [realFloor]
  split
  · exact (rank_below p n ne hd e).trans (rank_realPart_lower p)
  next a => exact part_below_odd p n ne (Nat.not_even_iff_odd.mp a) e

theorem budget_below (p : P.PosSemidef) (n : N.PosSemidef)
    (ne : P ≠ N) (hd : 1 ≤ d) (e : Below d P N) :
    2^(d-1) ≤ P.rank ∧ 2^(d-1) ≤ N.rank ∧
    realFloor d ≤ (reMatrix P).rank ∧ realFloor d ≤ (reMatrix N).rank :=
  ⟨rank_below p n ne hd e,rank_below n p ne.symm hd e.symm,
    part_below p n ne hd e,part_below n p ne.symm hd e.symm⟩

assert_kernel_only signed_below
assert_kernel_only part_below_odd
assert_kernel_only budget_below
end
end TetraStereo.Clar.Quantum.Spectral
