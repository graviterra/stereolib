import TetraStereo.Combinatorics.UniversalPathProgram
import TetraStereo.Combinatorics.UniversalPathRings

/-! # From the metered decision to star compatibility with all requests

Observed squared distances may be one-sided or incomplete. On input
with all three-hop distances, any checked charts for those readings may
be used. Other observations and all spatial tests stay on one assembly. -/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
open HexagonStrip Atlas Reach

variable {n : ℕ} {E : Fin n → Fin n → Prop}
  (cs : List (Constraint (Fin n))) (ms : List (Move (Fin n))) (O : Observations (Fin n))

def Accepts (q : Fin n → V) :=
  Realizes cs q ∧ ∀ i j d, O i j = some d → ‖q i - q j‖^2 = (d:ℝ)

theorem solve_spatial : (solveM cs ms O).out = true ↔ ∃ q, Accepts cs O q := by
  rw [solve_iff]
  constructor
  · rintro ⟨D,⟨q,e,h⟩,read⟩
    exact ⟨q,h,fun i j d got => (e i j).trans (read i j d got)⟩
  rintro ⟨q,h,read⟩
  exact ⟨_,⟨q,fun _ _ => rfl,h⟩,read⟩

def Assembly (p : Charts E → Fin n → V) :=
  ∃ (g : Charts E → Charts E → Motion) (T : Charts E → Motion),
    OnStars p g ∧ Integrates Linked g T ∧ Accepts cs O (fun i => T (self E i) (p (self E i) i))

theorem solve_charts (sym : ∀ x y, E x y → E y x) {D : Fin n → Fin n → ℝ}
    {p : Charts E → Fin n → V} (checked : Checked p D)
    (covered : ∀ i j, i ≠ j → Near E 3 i j → ∃ d, (O i j = some d ∨ O j i = some d) ∧ D i j = (d:ℝ)) :
    (solveM cs ms O).out = true ↔ Assembly cs O p := by
  rw [solve_spatial,Assembly,← ring_filter sym checked]
  refine exists_congr fun q => ⟨fun h => ⟨?_,h⟩,And.right⟩
  intro i j near
  by_cases e : i = j
  · subst j
    rw [← checked _ _ _ (home E i) (home E i),sub_self,sub_self]
  obtain ⟨d,r|r,eq⟩ := covered i j e near
  · exact (h.2 i j d r).trans eq.symm
  rw [norm_sub_rev]
  exact (h.2 j i d r).trans eq.symm

/-- With missing local data the charts themselves are variables. A local
request can be imposed in the chart only if invariant under its motions. -/
def Sampled (p : Charts E → Fin n → V) :=
  ∀ a i j d, Member a i → Member a j → O i j = some d → ‖p a i-p a j‖^2 = (d:ℝ)

theorem solve_arbitrary (E : Fin n → Fin n → Prop) :
    (solveM cs ms O).out = true ↔
      ∃ p : Charts E → Fin n → V, Sampled O p ∧ Assembly cs O p := by
  rw [solve_spatial]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨fun _ => q,fun _ i j d _ _ => h.2 i j d,fun _ _ => 1,fun _ => 1,
      fun _ _ _ _ _ _ _ => rfl,fun _ _ _ => (one_mul _).symm,h⟩
  rintro ⟨p,_,g,T,_,_,h⟩
  exact ⟨_,h⟩

assert_kernel_only solve_spatial
assert_kernel_only solve_charts
assert_kernel_only solve_arbitrary
end TetraStereo.Combinatorics.UniversalStereo.Path.Gluing
