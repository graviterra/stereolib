import TetraStereo.Combinatorics.UniversalContactCriterion

/-!
# A limit criterion without compactness

For each nonempty family of tuples possessing a pointwise supremum,
require a tuple below that supremum attaining it on all coordinates
strictly below four. Coordinates with supremum at least four cannot
be read by any contact valid over the entire family. This exception
is needed when a parameter approaches the degenerate diameter.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
open Set

variable {I : Type} {D A : Set (I → ℝ)} {s : I → ℝ}

def Supremum (A : Set (I → ℝ)) (s : I → ℝ) :=
  ∀ i, IsLUB ((fun x => x i) '' A) (s i)

def Attains (D : Set (I → ℝ)) :=
  ∀ A ⊆ D, A.Nonempty → ∀ s, Supremum A s →
    ∃ z ∈ D, z ≤ s ∧ ∀ i, s i < 4 → z i = s i

theorem Supremum.le (lub : Supremum A s) {x} (hx : x ∈ A) : x ≤ s :=
  fun i => (lub i).1 ⟨x,hx,rfl⟩

theorem Supremum.bound (lub : Supremum A s) (i) {r : ℝ} (h : ∀ x ∈ A, x i ≤ r) :
    s i ≤ r := (lub i).2 (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)

theorem uniform_of_attains (att : Attains D) : Uniform D := by
  rintro w E key C ⟨x,b,hx,cap,ok⟩
  let A := Local D w key C
  have ne : A.Nonempty := ⟨x,hx,cap,fun e => ⟨b e,ok e⟩⟩
  let s := fun i : I => sSup ((fun x : I → ℝ => x i) '' A)
  have lub : Supremum A s := by
    intro i
    apply isLUB_csSup (ne.image _)
    exact ⟨w i,by rintro _ ⟨y,hy,rfl⟩; exact hy.2.1 i⟩
  obtain ⟨z,hz,le,hit⟩ := att A (fun _ h => h.1) ne s lub
  have coord (e : E) : z (key e) = s (key e) ∧ ∃ p, (C e).Fits (s (key e)) p := by
    have range : ∀ y ∈ A, y (key e) ≤ (C e).H := by
      intro y hy
      obtain ⟨_,fit⟩ := hy.2.2 e
      exact fit.1
    refine ⟨hit _ ((lub.bound _ range).trans_lt (C e).ht),?_⟩
    have mem := (lub (key e)).mem_closure (ne.image _)
    have closed := ((C e).closed false).union ((C e).closed true)
    suffices h : (fun y => y (key e)) '' A ⊆
        {t | (C e).Fits t false} ∪ {t | (C e).Fits t true} by
      simpa only [mem_union,mem_setOf,Bool.exists_bool] using closure_minimal h closed mem
    rintro _ ⟨y,hy,rfl⟩
    simpa only [mem_union,mem_setOf,Bool.exists_bool] using hy.2.2 e
  refine ⟨z,fun a => ?_⟩
  rintro ⟨v,hv,cv,good⟩
  have lv := lub.le (show v ∈ A from ⟨hv,cv,fun e => ⟨_,good e⟩⟩)
  refine ⟨hz,le.trans (fun i => lub.bound i (fun _ hy => hy.2.1 i)),fun e => ?_⟩
  obtain ⟨eq,_,fit⟩ := coord e
  rw [eq]
  exact (C e).transfer (lv _) (good e) fit

assert_kernel_only uniform_of_attains
end TetraStereo.Combinatorics.Universal.Flip.Fan.Coupled
