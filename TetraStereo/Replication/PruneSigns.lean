import TetraStereo.Replication.PruneFlats

/-!
Graviterra. Extract a single subfamily preserving all signed feasibility
queries on a fixed list of linear forms. The signs may be strict or weak.
-/
noncomputable section
namespace Replication.Prune
open Finset Module

variable {I J E : Type} [AddCommGroup E] [Module ℝ E]
  {A : J → E →ₗ[ℝ] ℝ} {L : I → E →ₗ[ℝ] ℝ}

def answer (L : I → E →ₗ[ℝ] ℝ) (A : J → E →ₗ[ℝ] ℝ) (S : Finset J) (c : I → ℝ) : Prop :=
  ∃ x, (∀ i, 0 ≤ c i * L i x) ∧ ∀ j ∈ S, 0 < A j x

theorem weak_subfamily [Fintype I] [FiniteDimensional ℝ E]
    (L : I → E →ₗ[ℝ] ℝ) (A : J → E →ₗ[ℝ] ℝ) (Q : Finset J) :
    ∃ S ⊆ Q, S.card ≤ budget (Fintype.card I) (finrank ℝ E) ∧
      ∀ c, answer L A S c → answer L A Q c := by
  classical
  let family := Q.powerset.filter fun S => ∀ c, answer L A S c → answer L A Q c
  have hq : Q ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), fun _ h => h⟩
  obtain ⟨S,hs,hm⟩ := exists_min_image family card ⟨Q,hq⟩
  obtain ⟨hsq,good⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hsq
  refine ⟨S,sub,?_,good⟩
  let AS : S → E →ₗ[ℝ] ℝ := fun j => A j.val
  have all : (univ : Finset S) ⊆ active L AS ⊤ := by
    intro j _
    apply in_active.mpr
    have bad : ¬ ∀ c, answer L A (S.erase j.val) c → answer L A Q c := by
      intro er
      have mem : S.erase j.val ∈ family := mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),er⟩
      exact (card_erase_lt_of_mem j.property).not_ge (hm _ mem)
    push Not at bad
    obtain ⟨c,⟨x,hx,ax⟩,no⟩ := bad
    refine ⟨c,x,Submodule.mem_top,hx,fun l hn =>
      ax l.val (mem_erase.mpr ⟨fun he => hn (Subtype.ext he),l.property⟩),?_⟩
    rintro ⟨y,_,hy,ay⟩
    exact no (good c ⟨y,hy,fun l hl => ay ⟨l,hl⟩⟩)
  have cap := active_bound L AS (V := ⊤) (D := finrank ℝ E) (by simp)
  simpa using (card_le_card all).trans cap

/-- Every nonzero label evaluation retains its sign. An evaluation that
was zero is free here. The preceding weak theorem is simultaneous too. -/
theorem sign_subfamily [Fintype I] [FiniteDimensional ℝ E]
    (L : I → E →ₗ[ℝ] ℝ) (A : J → E →ₗ[ℝ] ℝ) (Q : Finset J) :
    ∃ S ⊆ Q, S.card ≤ budget (Fintype.card I) (finrank ℝ E) ∧
      ∀ x, (∀ j ∈ S, 0 < A j x) → ∃ y,
        (∀ i, (0 < L i x → 0 < L i y) ∧ (L i x < 0 → L i y < 0)) ∧
          ∀ j ∈ Q, 0 < A j y := by
  classical
  obtain ⟨S,sub,cap,good⟩ := weak_subfamily L A Q
  refine ⟨S,sub,cap,?_⟩
  intro x hx
  obtain ⟨v,hv,av⟩ := good (fun i => L i x) ⟨x,fun i => mul_self_nonneg _,hx⟩
  let t := 1 + ∑ j ∈ Q, |A j x| / A j v
  have ht : 0 ≤ t :=
    add_nonneg zero_le_one (sum_nonneg fun j hj => div_nonneg (abs_nonneg _) (av j hj).le)
  refine ⟨x + t • v,?_,?_⟩
  · intro i
    rw [map_add,map_smul,smul_eq_mul]
    constructor
    · intro h
      have hvp : 0 ≤ L i v := by
        by_contra! hn
        exact (mul_neg_of_pos_of_neg h hn).not_ge (hv i)
      exact add_pos_of_pos_of_nonneg h (mul_nonneg ht hvp)
    · intro h
      have hvn : L i v ≤ 0 := by
        by_contra! hp
        exact (mul_neg_of_neg_of_pos h hp).not_ge (hv i)
      exact add_neg_of_neg_of_nonpos h (mul_nonpos_of_nonneg_of_nonpos ht hvn)
  · intro j hj
    have le := single_le_sum (f := fun l => |A l x| / A l v)
      (fun l hl => div_nonneg (abs_nonneg _) (av l hl).le) hj
    have pos := (div_lt_iff₀ (av j hj)).mp (show |A j x| / A j v < t by unfold t; linarith)
    rw [map_add,map_smul,smul_eq_mul]
    linarith [neg_le_abs (A j x)]

#print axioms weak_subfamily
#print axioms sign_subfamily

end Replication.Prune
