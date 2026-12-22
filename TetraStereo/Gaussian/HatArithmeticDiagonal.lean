import TetraStereo.Gaussian.HatArithmeticPivot
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max

/-!
# Graviterra — diagonal form of a scalar-linear tuple orbit

Choose a scalar of smallest value among the finitely many cyclic
coordinates. It divides the others, so one elementary change of rows
isolates its orbit. Iteration gives an invertible change commuting with
every scalar-linear endomorphism, and a product of scalar images.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

variable {R V I : Type} [CommRing R] [AddCommGroup V] [Module R V]

structure Split (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] where
  value : R → ℝ
  detects : ∀ a b, value a ≤ value b → a ∣ b
  piece : ∀ v : V, ∃ (a : R) (u : V) (l : V →ₗ[R] R), v = a • u ∧ l v = a

def Natural (E : (I → V) ≃ₗ[R] (I → V)) :=
  ∀ (T : Module.End R V) (x : I → V), E (T ∘ x) = T ∘ (E x)

namespace Split

variable (H : Split R V)
include H

theorem isolate [DecidableEq I] (s : Finset I) (hs : s.Nonempty) (x : I → V) :
    ∃ (j : I) (_ : j ∈ s) (a : R) (c : I → R) (hc : c j = 0),
      (∀ i, i ∉ s → c i = 0) ∧
      ∀ y : I → V, move R s x y ↔ (∃ z : V, a • z = y j) ∧
        move R (s.erase j) (changeRow V j c hc x) (changeRow V j c hc y) := by
  choose a u l h hl using fun i => H.piece (x i)
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (fun i => H.value (a i)) hs
  have hv (i) : ∃ c : R, (i ∉ s → c = 0) ∧ (i = j → c = 0) ∧
      (i ∈ s.erase j → l j (x i) = c * a j) := by
    by_cases hi : i ∈ s.erase j
    · have hm := Finset.mem_erase.mp hi
      obtain ⟨t,ht⟩ := H.detects _ _ (hmin i hm.2)
      refine ⟨t * l j (u i),fun e => (e hm.2).elim,fun e => (hm.1 e).elim,fun _ => ?_⟩
      rw [h i,map_smul,smul_eq_mul,ht,mul_assoc,mul_comm (a j)]
    exact ⟨0,fun _ => rfl,fun _ => rfl,fun e => (hi e).elim⟩
  choose c hlo he ha using hv
  refine ⟨j,hj,a j,c,he j rfl,hlo,fun y =>
    pivot hj x y (a j) (u j) (l j) (h j) (hl j) c _ ?_⟩
  intro i hi
  rw [change_apply,map_sub,map_smul,smul_eq_mul,hl,ha i hi,sub_self]

theorem partial_diagonal (s : Finset I) (x : I → V) :
    ∃ (E : (I → V) ≃ₗ[R] (I → V)) (a : I → R),
      (∀ y i, i ∉ s → E y i = y i) ∧ Natural E ∧
      ∀ y, move R s x y ↔ ∀ i ∈ s, ∃ u : V, a i • u = E y i := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · refine ⟨LinearEquiv.refl R _,fun _ => 1,fun _ _ _ => rfl,fun _ _ => rfl,?_⟩
      intro y
      exact ⟨fun _ i hi => (Finset.notMem_empty i hi).elim,
        fun _ => ⟨0,fun i hi => (Finset.notMem_empty i hi).elim⟩⟩
    obtain ⟨j,hj,a,c,hc,hout,hp⟩ := H.isolate s hs x
    let F := changeRow V j c hc
    obtain ⟨E,b,ho,he,hb⟩ := ih _ (Finset.erase_ssubset hj) (F x)
    refine ⟨F.trans E,Function.update b j a,?_,?_,?_⟩
    · intro y i hi
      change E (F y) i = _
      rw [ho _ _ (fun h => hi (Finset.mem_of_mem_erase h))]
      simp [F,change_apply,hout i hi]
    · intro T y
      change E (F (T ∘ y)) = _
      exact (congrArg E (change_commutes j c hc T y)).trans (he T (F y))
    intro y
    have he' : E (F y) j = y j := by
      rw [ho _ _ (Finset.notMem_erase _ _)]
      simp [F,change_apply,hc]
    rw [hp y,hb (F y)]
    change _ ↔ ∀ i ∈ s, ∃ u : V, Function.update b j a i • u = E (F y) i
    constructor
    · rintro ⟨hval,hrest⟩ i hi
      by_cases e : i = j
      · rw [e,Function.update_self,he']
        exact hval
      rw [Function.update_of_ne e]
      exact hrest i (Finset.mem_erase.mpr ⟨e,hi⟩)
    intro hall
    refine ⟨?_,fun i hi => ?_⟩
    · have ht := hall j hj
      rwa [Function.update_self,he'] at ht
    have ht := hall i (Finset.mem_of_mem_erase hi)
    rwa [Function.update_of_ne (Finset.mem_erase.mp hi).1] at ht

theorem diagonal [Fintype I] (x : I → V) :
    ∃ (E : (I → V) ≃ₗ[R] (I → V)) (a : I → R), Natural E ∧
      ∀ y, (∃ T : Module.End R V, T ∘ x = y) ↔ ∀ i, ∃ u : V, a i • u = E y i := by
  obtain ⟨E,a,_,he,ha⟩ := H.partial_diagonal Finset.univ x
  refine ⟨E,a,he,fun y => ?_⟩
  simpa only [move,Finset.mem_univ,forall_const,funext_iff,Function.comp_apply] using ha y

#print axioms isolate
#print axioms partial_diagonal
#print axioms diagonal

end Split
end Graviterra.Hat.Arithmetic.Extension
