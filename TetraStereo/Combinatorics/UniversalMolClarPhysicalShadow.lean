import TetraStereo.Combinatorics.UniversalMolClarPhysicalComplexPairs

/-! # Real representatives with the same complete X/Z data

Averaging with the conjugate preserves the entire matching
span. This lets us test a proposed measurement on real density
matrices even if complex mixtures are allowed in the task.
-/
namespace TetraStereo.Clar.Physical.Probe
open Finset Quantum Product Inertia Ranks
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

omit [DecidableEq I] in
theorem shadow (h : Support.Drawn E A) : Support.Drawn E (Ranks.realPart A) := by
  obtain ⟨a,g⟩ := h
  refine ⟨fun t P => Dimer.d * Sum.elim (fun j => a j P)
    (fun j => conj (a j P)) (finSumFinEquiv.symm t),?_⟩
  intro t
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective t
  · funext x
    have d := congrFun (g j) x
    simp only [Support.synthesize,Quantum.ket] at d
    simp only [Support.synthesize,Quantum.ket,Ranks.realPart,scale,Ranks.joined,
      Equiv.symm_apply_apply,Sum.elim_inl,mul_assoc,←mul_sum,d]
  · funext x
    have d := congrArg conj (congrFun (g j) x)
    simp only [Support.synthesize,Quantum.ket,map_sum,map_mul,Star.bond_real] at d
    simp only [Support.synthesize,Quantum.ket,Ranks.realPart,scale,Ranks.joined,conjugate,
      Equiv.symm_apply_apply,Sum.elim_inr,mul_assoc,←mul_sum,d]

theorem read_shadow (A : Ens (Bits I) r) {M : Obs (Bits I)} (h : ∀ x y, M x y = M y x) :
    Quantum.read (Ranks.realPart A) M = Quantum.read A M := by
  have k : (∑ x, ∑ y, gram A y x * M x y) = Quantum.read A M := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg _ (h y x)
  have d : Quantum.read (Ranks.realPart A) M =
      (Quantum.read A M + (∑ x, ∑ y, gram A y x * M x y)) / 2 := by
    simp only [Quantum.read,Quantum.pair,realPart_pair,gram_conj,div_mul_eq_mul_div,add_mul,
      sum_add_distrib,←sum_div]
  rw [d,k]
  ring

theorem shadow_mass (A : Ens (Bits I) r) : Quantum.read (Ranks.realPart A) eye = Quantum.read A eye :=
  read_shadow A (fun x y => by simp [eye,eq_comm])

theorem shadow_tables (A : Ens (Bits I) r) : Tables (Ranks.realPart A) A := by
  intro a z
  apply read_shadow
  intro x y
  simp only [effect,map_prod,setting_real a z _ _,mul_comm]

omit [DecidableEq I] [Fintype I] in
theorem shadow_same (e : SameZ A B) : SameZ (Ranks.realPart A) (Ranks.realPart B) := by
  intro x
  rw [realPart_gram,realPart_gram,e]

theorem shadow_variation (A : Ens (Bits I) r) (B : Ens (Bits I) s) (a : Bits I) :
    variation (Ranks.realPart A) (Ranks.realPart B) a = variation A B a := by
  simp only [variation,gap,shadow_tables A a _,shadow_tables B a _]

assert_kernel_only shadow
assert_kernel_only shadow_mass
assert_kernel_only shadow_tables
assert_kernel_only shadow_same
assert_kernel_only shadow_variation
end
end TetraStereo.Clar.Physical.Probe
