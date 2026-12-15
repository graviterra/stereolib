import TetraStereo.Combinatorics.UniversalModeProjectionCurve

/-! # Simultaneous avoidance by fixing successive columns

Each determinant starts with its own witness. After fixing a new column,
keep all unfixed columns equal to their original witness for each test.
One update has rank at most one, making each determinant affine.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip
noncomputable section

variable {M J : Type} [Fintype M]

def probe (x y z : M → ℝ) (A B C : V) (u : M → V) :=
  det (A+project u x) (B+project u y) (C+project u z)

private theorem det_affine (A B C : V) (r s t : ℝ) :
    ∃ a b c d : ℝ, ∀ v : V, det (A+r • v) (B+s • v) (C+t • v) = affine a b c d v := by
  let k (i j : Fin 3) := r*(B i*C j-B j*C i)+s*(C i*A j-C j*A i)+t*(A i*B j-A j*B i)
  refine ⟨det A B C,k 1 2,k 2 0,k 0 1,fun v => ?_⟩
  simp only [affine,k,det,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem probe_affine [DecidableEq M] (x y z : M → ℝ) (A B C : V) (u : M → V) (m : M) :
    ∃ a b c d : ℝ, ∀ v : V,
      probe x y z A B C (Function.update u m v) = affine a b c d v := by
  let w := Function.update u m 0
  have step (f : M → ℝ) (v : V) :
      project (Function.update u m v) f = project w f + f m • v := by
    rw [project_change w _ m (by intro i ne; simp [ne,w]), Function.update_self]
    simp [w]
  obtain ⟨a,b,c,d,h⟩ := det_affine (A+project w x) (B+project w y) (C+project w z)
    (x m) (y m) (z m)
  exact ⟨a,b,c,d,fun v => by simpa only [probe,step,← add_assoc] using h v⟩

variable [Fintype J]

theorem simultaneous_probes (F : J → (M → V) → ℝ)
    (w : ∀ j, ∃ u, F j u ≠ 0)
    (step : ∀ [DecidableEq M] (j : J) (u : M → V) (m : M),
      ∃ a b c d : ℝ, ∀ v : V, F j (Function.update u m v) = affine a b c d v) :
    ∃ k : M → ℕ, (∀ m, k m ≤ 4*Fintype.card J) ∧ ∀ j, F j (fun m => curve (k m)) ≠ 0 := by
  classical
  have partial_result (S : Finset M) :
      ∃ k : M → ℕ, (∀ m, k m ≤ 4*Fintype.card J) ∧
        ∀ j, ∃ u, F j u ≠ 0 ∧ ∀ i ∈ S, u i = curve (k i) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, fun _ => Nat.zero_le _, fun j => ?_⟩
      obtain ⟨u,h⟩ := w j
      exact ⟨u,h,by simp⟩
    | @insert m S hm ih =>
      obtain ⟨k,hk,r⟩ := ih
      choose u hu pu using r
      choose a b c d hd using fun j => step j (u j) m
      have nz (j : J) : affine (a j) (b j) (c j) (d j) (u j m) ≠ 0 := by
        rw [← hd,Function.update_eq_self]
        exact hu j
      obtain ⟨n,hn,g⟩ := avoid a b c d (fun j => u j m) nz
      refine ⟨Function.update k m n,?_,fun j => ⟨Function.update (u j) m (curve n),?_,?_⟩⟩
      · intro i
        by_cases h : i = m
        · subst i; rw [Function.update_self]; exact hn
        rw [Function.update_of_ne h]; exact hk i
      · rw [hd]; exact g j
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|s
      · simp
      have ne : i ≠ m := fun e => hm (e ▸ s)
      simpa [ne] using pu j i s
  obtain ⟨k,hk,h⟩ := partial_result Finset.univ
  refine ⟨k,hk,fun j => ?_⟩
  obtain ⟨u,hu,eq⟩ := h j
  rw [← show u = fun m => curve (k m) from funext fun i => eq i (Finset.mem_univ i)]
  exact hu

assert_kernel_only probe_affine
assert_kernel_only simultaneous_probes
end
end TetraStereo.Combinatorics.Universal.Mode
