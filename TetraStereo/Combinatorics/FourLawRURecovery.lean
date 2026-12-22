import TetraStereo.Combinatorics.FourLawRURigid
import TetraStereo.Combinatorics.FourLawRUCancelFull

/-! A single-word order-six test with no reflection hypothesis. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
open Law Law.Spectral Law.Spectral.Select Law.Spectral.Binary
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool}

def G (x : ZMod p → Bool) : Matrix ℕ ℕ (ZMod p) := block (ones x) 1 id id

theorem rank_three (x : ZMod p → Bool) : Factors (Fin 3) (G x) := by
  let A := ones x
  refine ⟨Matrix.of (fun i => ![U A i 2, U A i 0, -2 * U A i 1]),
    Matrix.of (fun j b => ![U A b 0, U A b 2, U A b 1] j), ?_⟩
  ext i j
  change entry A 1 i j = _
  rw [first_entry,Matrix.mul_apply,Fin.sum_univ_three]
  simp
  ring

def Fills (x : ZMod p → Bool) := ∀ i ≤ (p-1)/2, ∀ j ≤ (p-1)/2,
    Known (Fin 3) (G x) (Visible x 1) i j

theorem completed_tie (hp : Odd p) (tie : Tie6 x y)
    (size : M (ones x) 0 ≠ 0) (fill : Fills x)
    (shift : ∃ d, profile y = fun u => profile x (d+u)) : x ∈ views y := by
  obtain ⟨d,e⟩ := shift
  obtain ⟨t,h⟩ := normalize_profile tie (-d) (by intro a; simp [e])
  have v : x ∈ views (step 0 (-d).toMul y) :=
    rigid hp t.same size h (fun i hi j hj =>
      sound (rank_three x) (rank_three _) (fun _ _ vis => recover t h vis) (fill i hi j hj))
  exact Law.cap p x y ((view_eq v _).trans (view_eq (has_view.mpr ⟨0,(-d).toMul,Or.inl rfl⟩) _))

theorem completed_six {g : Steps p} {s : AddChar (Steps p) ℂ}
    (hp : Odd p) (size : M (ones x) 0 ≠ 0) (fill : Fills x)
    (hg : Generated g) (test : WideSupport (profile x) g s) (y : ZMod p → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  have finish {z : ZMod p → Bool} (t : Tie6 x z) : x ∈ views z :=
    completed_tie hp t size fill (wide_pair t hg test)
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun u => view_eq u 6⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with e|e
  · exact finish ⟨e,no_tie hp _,eq⟩
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i
    simp [flip,step]
  have f := finish (z := flip y) ⟨e,no_tie hp _,eq.trans (view_eq fy 6).symm⟩
  exact Law.cap p x y ((view_eq f _).trans (view_eq fy _))

assert_kernel_only rank_three
assert_kernel_only completed_tie
assert_kernel_only completed_six
#print axioms completed_six
end
end TetraStereo.Four.Completion
