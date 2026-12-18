import TetraStereo.Combinatorics.UniversalMolClarTorusEndpoint

/-! # Rank-decreasing segments through every nonextreme mixed state

The finite rank induction gives a convex combination of extreme
physical states with the same observed probabilities. Neither a limit
argument nor an assumption of a finite extreme set is needed.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (positive_factor density_rank density_mul amplitude)
open scoped Matrix ComplexOrder

private theorem through {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M Z : V) {t u : ℝ} (p : 0 < t) (q : 0 < u) :
    M ∈ openSegment ℝ (M + t • Z) (M + u • (-Z)) := by
  have v := add_pos p q
  have w : u/(t+u) + t/(t+u) = 1 := by rw [← add_div,add_comm u t,div_self v.ne']
  refine ⟨u/(t+u),t/(t+u),div_pos q v,div_pos p v,w,?_⟩
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,w,one_smul,smul_smul,smul_smul,
    smul_neg,show u/(t+u)*t = t/(t+u)*u by ring,add_neg_cancel,add_zero]

variable {h r : ℕ} {w : Label h → ℂ} {X : Rows h r}

theorem drops (m : X * Xᴴ ∈ body w) (k : X.rank = r)
    (n : X * Xᴴ ∉ (body w).extremePoints ℝ) :
    ∃ A ∈ body w, ∃ B ∈ body w, A.rank < r ∧ B.rank < r ∧ X * Xᴴ ∈ openSegment ℝ A B := by
  obtain ⟨H,a,z,b⟩ : ∃ H : Square r, H.IsHermitian ∧ sample X H = 0 ∧ H ≠ 0 := by
    by_contra! no
    exact n (extreme_of_sample m k (injective_of_hermitian no))
  obtain ⟨t,p,u,x⟩ := reduced m k a z b
  obtain ⟨s,q,v,y⟩ := reduced m k a.neg (by rw [map_neg,z,neg_zero]) (neg_ne_zero.mpr b)
  rw [Matrix.mul_neg,Matrix.neg_mul] at v y
  exact ⟨_,u,_,v,x,y,through _ _ p q⟩

theorem segment_drops {M : Matrix (State h) (State h) ℂ}
    (m : M ∈ mixed w) (n : M ∉ (mixed w).extremePoints ℝ) :
    ∃ A ∈ mixed w, ∃ B ∈ mixed w, A.rank < M.rank ∧ B.rank < M.rank ∧
      M ∈ openSegment ℝ A B := by
  obtain ⟨D,d,rfl⟩ := (embed_onto _).surjOn m
  obtain ⟨F,e⟩ := positive_factor d.1
  have k : (amplitude F).rank = D.rank := (density_rank F).symm.trans (congrArg Matrix.rank e.symm)
  have g : D = amplitude F * (amplitude F)ᴴ := e.trans (density_mul _)
  rw [extreme_iff] at n
  rw [g] at d n
  obtain ⟨A,a,B,b,x,y,t⟩ := drops d k n
  refine ⟨embed h A,(embed_onto _).mapsTo a,embed h B,(embed_onto _).mapsTo b,?_,?_,?_⟩
  · rwa [embed_rank,embed_rank]
  · rwa [embed_rank,embed_rank]
  obtain ⟨u,v,p,q,c,z⟩ := t
  let L := (embed h).restrictScalars ℝ
  refine ⟨u,v,p,q,c,?_⟩
  rw [← g] at z
  have r := congrArg L z
  rw [map_add,map_smul,map_smul] at r
  exact r

theorem extreme_hull (w : Label h → ℂ) :
    convexHull ℝ ((mixed w).extremePoints ℝ) = mixed w := by
  apply Set.Subset.antisymm (convexHull_min extremePoints_subset (mixed_convex w))
  have c := convex_convexHull ℝ ((mixed w).extremePoints ℝ)
  intro M m
  induction k : M.rank using Nat.strong_induction_on generalizing M with
  | h n ih =>
    by_cases e : M ∈ (mixed w).extremePoints ℝ
    · exact subset_convexHull ℝ _ e
    obtain ⟨A,a,B,b,x,y,t⟩ := segment_drops m e
    rw [k] at x y
    exact c.openSegment_subset (ih _ x a rfl) (ih _ y b rfl) t

assert_kernel_only segment_drops
assert_kernel_only extreme_hull
end
end TetraStereo.Clar.Torus
