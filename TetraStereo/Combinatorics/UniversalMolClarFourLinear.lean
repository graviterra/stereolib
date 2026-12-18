import TetraStereo.Combinatorics.UniversalMolClarFourTomography

/-! # A linear representation of matching operators -/
namespace TetraStereo.Clar.Four
open Finset Quantum Support Matching Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

def extend (E : I → I → Prop) : Obs (Drawing E) →ₗ[ℝ] Obs (Bits I) where
  toFun := push (Product.code E)
  map_add' X Y := by
    funext x y
    simp [push,add_mul,sum_add_distrib]
  map_smul' t X := by
    funext x y
    simp [push,←Complex.coe_smul,mul_sum,mul_assoc]

theorem pair_eq (X : Obs (Drawing E)) (O : Obs (Bits I)) :
    Oblique.pairing (probe E O) (vectorize X) = Quantum.pair (extend E X) O := by
  change _ = Quantum.pair (push (Product.code E) X) O
  rw [push_pull,Quantum.pair]
  change ∑ d : Pair E, X d.2 d.1 * pull (Product.code E) O d.2 d.1 = _
  rw [Fintype.sum_prod_type,sum_comm]

theorem extend_inj (c : Chart E) : Function.Injective (extend E) := by
  intro X Y eq
  apply vectorize_injective
  apply sub_eq_zero.mp
  apply separates c
  intro z
  rw [test,map_sub,pair_eq,pair_eq,eq,sub_self]

theorem small {Z : Type*} (O : Z → Obs (Bits I))
    (sep : ∀ x, (∀ z, Oblique.pairing (probe E (O z)) x = 0) → x = 0) :
    ∃ T : Finset Z, T.card ≤ Fintype.card (Drawing E)^2 - 1 ∧
    ∀ X Y : Obs (Drawing E), Quantum.pair (extend E X) eye = Quantum.pair (extend E Y) eye →
    (∀ z ∈ T, Quantum.pair (extend E X) (O z) =
      Quantum.pair (extend E Y) (O z)) → X = Y := by
  let K := LinearMap.ker (Oblique.pairing (probe E eye))
  obtain ⟨T,k,sep⟩ := Oblique.select (fun z => Oblique.pairing (probe E (O z))) sep K
  have m : Module.finrank ℂ K ≤ Fintype.card (Drawing E) ^ 2 - 1 := by
    have h : Fintype.card (Pair E) = Fintype.card (Drawing E) ^ 2 := by simp [Pair,pow_two]
    by_cases ne : Nonempty (Drawing E)
    · obtain ⟨d⟩ := ne
      have t : K ≠ ⊤ := by
        intro ht
        let q : Pair E → ℂ := fun e => if e = (d,d) then 1 else 0
        have mem : q ∈ K := by rw [ht];exact Submodule.mem_top
        have p : probe E eye (d,d) = 1 := Bonds.bond_norm d.val
        rw [LinearMap.mem_ker] at mem
        simp [q,Oblique.pairing,ite_mul,p] at mem
      have s := Submodule.finrank_lt t
      rw [Module.finrank_pi,h] at s
      omega
    haveI := not_nonempty_iff.mp ne
    have s := Submodule.finrank_le K
    rw [Module.finrank_pi,h] at s
    simpa using s
  refine ⟨T,k.trans m,fun X Y e obs => ?_⟩
  apply vectorize_injective
  apply sub_eq_zero.mp
  apply sep
  · rw [LinearMap.mem_ker,map_sub,pair_eq,pair_eq,e,sub_self]
  intro z hz
  rw [map_sub,pair_eq,pair_eq,obs _ hz,sub_self]

theorem short (c : Chart E) :
    ∃ T : Finset (Bits I), T.card ≤ Fintype.card (Drawing E)^2 - 1 ∧
    ∀ X Y : Obs (Drawing E), Quantum.pair (extend E X) eye = Quantum.pair (extend E Y) eye →
    (∀ z ∈ T, Quantum.pair (extend E X) (projection c z) =
      Quantum.pair (extend E Y) (projection c z)) → X = Y :=
  small (projection c) (separates c)

assert_kernel_only small
assert_kernel_only extend_inj
assert_kernel_only short
end
end TetraStereo.Clar.Four
