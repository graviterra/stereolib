import TetraStereo.Combinatorics.UniversalPackingOrder
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Turning independent earlier neighbours into one placement step

An independent family of displacement vectors in three dimensions has at
most three members. Hence the empty output for a longer list is unreachable
on the stated domain. Unconstrained sites contribute no row.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
variable {I : Type}

/-- One row of squared distances, with a separate free case for no earlier pins. -/
def makeStep (ℓ : I → I → ℚ) (i : I) (neighbors : List I) : Option (Step I) :=
  match neighbors with
  | [a] => some ⟨i,.one a (ℓ i a)⟩
  | [a,b] => some ⟨i,.two a b (ℓ i a) (ℓ i b)⟩
  | [a,b,c] => some ⟨i,.three a b c (ℓ i a) (ℓ i b) (ℓ i c)⟩
  | _ => none

private theorem independent_normal {v : I → V} (li : LinearIndependent ℝ v)
    {a b : I} (ne : a ≠ b) : cp (v a) (v b) ≠ 0 := by
  intro h
  obtain ⟨t,ht⟩ := Hinge.parallel_of_normal_zero (li.ne_zero a) h
  apply li.notMem_span b
  rw [ht]
  exact Submodule.smul_mem _ t (Submodule.subset_span ⟨a,ne,rfl⟩)

private theorem independent_volume {v : Fin 3 → V} (li : LinearIndependent ℝ v) :
    det (v 2) (v 0) (v 1) ≠ 0 := by
  intro h
  let n := cp (v 0) (v 1)
  have nz : n ≠ 0 := independent_normal li (by decide : (0 : Fin 3) ≠ 1)
  have ort : ∀ k : Fin 3, ⟪n,v k⟫_ℝ = 0 := by
    intro k
    fin_cases k
    · exact Hinge.normal_left _ _
    · exact Hinge.normal_right _ _
    · exact (Hinge.normal_dot _ _ _).trans h
  have all : ∀ x ∈ Submodule.span ℝ (Set.range v), ⟪n,x⟫_ℝ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,rfl⟩ := hy
      exact ort k
    | zero => exact inner_zero_right _
    | add u w _ _ hu hw => rw [inner_add_right,hu,hw,add_zero]
    | smul r u _ hu => rw [real_inner_smul_right,hu,mul_zero]
  have top := li.span_eq_top_of_card_eq_finrank
    (by simp [V,finrank_euclideanSpace])
  exact nz ((inner_self_eq_zero (𝕜 := ℝ)).mp (all n (by rw [top]; trivial)))

/-- Independence guarantees that all distances are retained, with the original
order of the pins and a regular row at the reference drawing. The equivalence
of distance constraints holds at every drawing, including degenerate ones. -/
theorem makeStep_spec (ℓ : I → I → ℚ) (i : I) (ns : List I) (p : I → V)
    (hn : ns.Nodup)
    (lin : LinearIndependent ℝ (fun j : {j // j ∈ ns} => p j.val - p i)) :
    (∀ t ∈ makeStep ℓ i ns, t.site = i ∧ t.pins.uses = ns ∧ t.pins.Regular p (p i)) ∧
    (∀ q : I → V, (∀ t ∈ makeStep ℓ i ns, t.pins.Fits q (q t.site)) ↔
      ∀ a ∈ ns, ‖q i - q a‖^2 = (ℓ i a : ℝ)) := by
  have li : LinearIndependent ℝ (fun k : Fin ns.length => p (ns.get k) - p i) := by
    let f : Fin ns.length → {j // j ∈ ns} := fun k => ⟨ns.get k,ns.get_mem k⟩
    have inj : Function.Injective f := fun _ _ h => hn.get_inj_iff.mp (congrArg Subtype.val h)
    exact lin.comp f inj
  have bound : ns.length ≤ 3 := by
    simpa [V,finrank_euclideanSpace] using li.fintype_card_le_finrank
  rcases ns with _|⟨a,ns⟩
  · simp [makeStep]
  rcases ns with _|⟨b,ns⟩
  · have ne : p i ≠ p a := (sub_ne_zero.mp (li.ne_zero 0)).symm
    simp [makeStep,Pins.uses,Pins.Regular,Pins.Fits,ne]
  rcases ns with _|⟨c,ns⟩
  · have h : Hinge.Bent (p i) (p a) (p b) :=
      independent_normal li (by decide : (0 : Fin 2) ≠ 1)
    have bent : cp (p b-p a) (p i-p a) ≠ 0 := h.swap.flip
    simp [makeStep,Pins.uses,Pins.Regular,Pins.Fits,bent]
  rcases ns with _|⟨d,ns⟩
  · have vol : det (p c-p i) (p a-p i) (p b-p i) ≠ 0 := independent_volume li
    have reg : det (p i-p a) (p b-p a) (p c-p a) ≠ 0 := by
      rw [show det (p i-p a) (p b-p a) (p c-p a) =
          -det (p c-p i) (p a-p i) (p b-p i) by simp only [det,PiLp.sub_apply]; ring]
      exact neg_ne_zero.mpr vol
    simp [makeStep,Pins.uses,Pins.Regular,Pins.Fits,reg]
  simp only [List.length_cons] at bound
  omega

assert_kernel_only makeStep_spec
end TetraStereo.Combinatorics.Universal.Packing
