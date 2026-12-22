import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Graviterra. Terminal cases for pruning auxiliary inequalities in a linear space.
In dimension at most two, three distinct indispensable inequalities in a
feasible system would yield an invertible matrix with zero diagonal.
-/

noncomputable section
namespace Replication.Prune
open Finset Module

variable {I J E : Type} [AddCommGroup E] [Module ℝ E]
  {A : J → E →ₗ[ℝ] ℝ} {L : I → E →ₗ[ℝ] ℝ} {V : Submodule ℝ E}

def feasible (A : J → E →ₗ[ℝ] ℝ) (V : Submodule ℝ E) : Prop :=
  ∃ x ∈ V, ∀ j, 0 < A j x

/-- Deleting j permits some weak signed label tests while meeting all
other auxiliary tests strictly. Coefficients zero omit label tests. -/
def needed (L : I → E →ₗ[ℝ] ℝ) (A : J → E →ₗ[ℝ] ℝ) (V : Submodule ℝ E) (j : J) : Prop :=
  ∃ (c : I → ℝ) (x : E), x ∈ V ∧ (∀ i, 0 ≤ c i * L i x) ∧
    (∀ l, l ≠ j → 0 < A l x) ∧
    ¬ ∃ y ∈ V, (∀ i, 0 ≤ c i * L i y) ∧ ∀ l, 0 < A l y

open scoped Classical in
def active [Fintype J] (L : I → E →ₗ[ℝ] ℝ) (A : J → E →ₗ[ℝ] ℝ) (V : Submodule ℝ E) :=
  univ.filter (needed L A V)

theorem in_active [Fintype J] {j : J} : j ∈ active L A V ↔ needed L A V j := by
  classical
  simp [active]

private theorem both_signs {R : Type} [Fintype R] (c : R → ℝ)
    (hs : ∑ i, c i = 0) {i : R} (hi : c i ≠ 0) :
    (∃ a, 0 < c a) ∧ (∃ b, c b < 0) := by
  constructor
  · by_contra! hn
    exact hi ((sum_eq_zero_iff_of_nonpos (s := univ) (fun j _ => hn j)).mp hs i (mem_univ i))
  · by_contra! hn
    exact hi ((sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => hn j)).mp hs i (mem_univ i))

private theorem positive_combo {R : Type} [Fintype R] {c : R → ℝ} {f : R → ℝ}
    (hs : ∑ i, c i * f i = 0) (hp : ∃ i, 0 < c i)
    (good : ∀ i, 0 < c i → 0 < f i) : 0 < ∑ i, |c i| * f i := by
  have nonneg (i : R) : 0 ≤ (|c i| + c i) * f i := by
    rcases le_or_gt (c i) 0 with h | h
    · simp [abs_of_nonpos h]
    exact mul_nonneg (add_nonneg (abs_nonneg _) h.le) (good i h).le
  obtain ⟨j,hj⟩ := hp
  have pos := sum_pos' (s := univ) (f := fun i => (|c i| + c i) * f i)
    (fun i _ => nonneg i) ⟨j,mem_univ j, mul_pos (add_pos_of_nonneg_of_pos
      (abs_nonneg _) hj) (good j hj)⟩
  simpa only [add_mul, sum_add_distrib, hs, add_zero] using pos

/-- A Helly bound for strict homogeneous inequalities on V. -/
theorem empty_bound [FiniteDimensional ℝ E] [Fintype J] (L : I → E →ₗ[ℝ] ℝ)
    (hne : ¬feasible A V) : (active L A V).card ≤ finrank ℝ V + 1 := by
  classical
  let R := active L A V
  have raw (j : R) : ∃ v : V, ∀ l, l ≠ j.val → 0 < A l v.val := by
    obtain ⟨_,x,hx,_,ho,_⟩ := in_active.mp j.property
    exact ⟨⟨x,hx⟩,ho⟩
  choose v hv using raw
  have indep : LinearIndependent ℝ (fun j : R => (v j,(1 : ℝ))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hi
    have hs : ∑ j, c j = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hc
    have hzero : ∑ j, c j • v j = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hc
    obtain ⟨hp,hn⟩ := both_signs c hs hi
    let y : V := ∑ j, |c j| • v j
    apply hne
    refine ⟨y.val,y.property,?_⟩
    intro l
    let g := (A l).comp V.subtype
    have hsum : ∑ j, c j * g (v j) = 0 := by
      simpa [map_sum, map_smul] using congrArg g hzero
    change 0 < g y
    simp only [y, map_sum, map_smul, smul_eq_mul]
    by_cases miss : ∃ j : R, l = j.val ∧ 0 < c j
    · have hneg : (∑ j, -c j * g (v j)) = 0 := by
        simp only [neg_mul, sum_neg_distrib, hsum, neg_zero]
      have pos : ∃ j, 0 < -c j := by simpa using hn
      have hh : ∀ j, 0 < -c j → 0 < g (v j) := by
        intro j hj
        apply hv j l
        intro eq
        obtain ⟨r,hr,hpr⟩ := miss
        have he : j = r := Subtype.ext (eq.symm.trans hr)
        rw [he] at hj
        linarith
      simpa using positive_combo hneg pos hh
    · exact positive_combo hsum hp (fun j hj => hv j l (fun he => miss ⟨j,he,hj⟩))
  simpa [R] using indep.fintype_card_le_finrank

#print axioms empty_bound

end Replication.Prune
