import TetraStereo.Combinatorics.UniversalMolClarPackedRank

/-! # When a single repeated column explains the whole kernel -/
namespace TetraStereo.Clar
open Equiv Columns Finset Matching
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

def duo (P Q : Drawing E) : Double E :=
  ⟨code P.val Q.val,⟨(P.val,Q.val),P.property,Q.property,rfl⟩⟩

omit [Fintype I] in
theorem duo_comm (P Q : Drawing E) : duo P Q = duo Q P := by
  apply Subtype.ext
  funext i
  exact Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)

structure SingleLoss (d e : Double E) : Prop where
  ne : d ≠ e
  same : entry d = entry e
  only : ∀ a : Double E → ℂ, (∀ z, ∑ i, a i * entry i z = 0) →
    (∀ i, i ≠ d → i ≠ e → a i = 0) ∧ a d + a e = 0

theorem missing {d e : Double E}
    (indep : ∀ a : Double E → ℂ, (∀ z (U : Finset (Double E)), (∀ i, i ∈ U) →
      ∑ i ∈ U, a i * entry i z = 0) → a e = 0 → ∀ i, a i = 0)
    (ne : d ≠ e) (eq : entry d = entry e) : SingleLoss d e := by
  refine ⟨ne,eq,?_⟩
  intro a h
  let v (k : Double E) (i : Double E) := if i = k then a e else 0
  let u (i) := a i + v d i - v e i
  have zero : ∀ i, u i = 0 := by
    apply indep
    · intro z U all
      rw [eq_univ_of_forall all]
      have p (k : Double E) : ∑ i, v k i * entry i z = a e * entry k z := by
        rw [sum_eq_single_of_mem k (mem_univ _)]
        · simp [v]
        intro j _ nj; simp [v,nj]
      simp only [u,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
      rw [h z,p d,p e,eq,zero_add,sub_self]
    · simp [u,v,Ne.symm ne]
  exact ⟨fun i h₁ h₂ => by simpa [u,v,h₁,h₂] using zero i,by simpa [u,v,ne] using zero d⟩

namespace Packed
variable {n : ℕ} {F : Fin n → Fin n → Prop} {w : Tests n} {b : Decoder}
  {d e : Double F}

theorem Sound.loss (ok : Sound F w b) (skip : Masks.key e = b.skip)
    (ne : d ≠ e) (eq : entry d = entry e) : SingleLoss d e := by
  refine missing ?_ ne eq
  intro a h z
  exact ok.eliminate a (fun y => h y univ mem_univ) (fun i hi =>
    (congrArg a (Masks.key_inj (hi.trans skip.symm))).trans z)

assert_kernel_only Sound.loss
end Packed
end
end TetraStereo.Clar
