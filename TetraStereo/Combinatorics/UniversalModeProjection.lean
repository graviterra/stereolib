import TetraStereo.Combinatorics.UniversalModeProjectionInner

/-! # Finite rational unit directions preserving every requested triple span

One family of unit vectors works for all requested triples at once.
A triple may be linearly dependent, repeated, or contain zero vectors.
The finite alphabet size depends on the number of requests alone.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip
noncomputable section

variable {M J : Type} [Fintype M] [Fintype J]

theorem bounded_projection (x y z : J → M → ℝ) :
    ∃ k : M → ℕ, (∀ m, k m ≤ 4*Fintype.card J) ∧
      ∀ (j : J) (a b c : ℝ),
        a • project (fun i => curve (k i)) (x j) +
        b • project (fun i => curve (k i)) (y j) +
        c • project (fun i => curve (k i)) (z j) = 0 →
        ∀ i, a*x j i + b*y j i + c*z j i = 0 := by
  choose G hg using fun j => inner_inverse (cols (x j) (y j) (z j))
  let F := fun j => test (x j) (y j) (z j) (G j)
  have w : ∀ j, ∃ u, F j u ≠ 0 := fun j => test_nonzero _ _ _ _
  obtain ⟨k,hk,good⟩ := simultaneous_probes F w
    (fun j u m => probe_affine (x j) (y j) (z j) (east-G j (x j)) (north-G j (y j))
      (up-G j (z j)) u m)
  refine ⟨k,hk,fun j a b c e i => ?_⟩
  have h := test_injective (x j) (y j) (z j) (G j) _ (hg j) (good j) !₂[a,b,c]
    (by simpa [cols_apply,project_add,project_smul] using e)
  simpa [cols_apply] using congrFun h i

theorem generic_projection (x y z : J → M → ℝ) :
    ∃ u : M → V, (∀ i, ‖u i‖ = 1) ∧
      ∀ (j : J) (a b c : ℝ),
        a • project u (x j) + b • project u (y j) + c • project u (z j) = 0 →
        ∀ i, a*x j i + b*y j i + c*z j i = 0 := by
  obtain ⟨k,_,h⟩ := bounded_projection x y z
  exact ⟨fun i => curve (k i),fun _ => norm_curve _,h⟩

assert_kernel_only bounded_projection
assert_kernel_only generic_projection
end
end TetraStereo.Combinatorics.Universal.Mode
