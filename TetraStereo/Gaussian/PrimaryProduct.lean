import TetraStereo.Gaussian.ScalarFibres
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Graviterra — gluing arithmetic block conjugacies

Orthogonal projections on a coset-compact carrier give the unrestricted
product of their ranges when they separate points. No direct-sum assumption
is made. A simultaneous conjugacy on each summand then glues to one on the
whole carrier. This works for any family of old maps, the named operator,
and all finite systems of linear equations in those maps.
-/

noncomputable section
namespace Graviterra.Primary

open LinearMap Finset ScalarFibres Filter Topology
variable {K V W I : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def tails (Q : I → Module.End K V) (s : Finset I) : Set V :=
  {x | ∀ i ∈ s, Q i x = 0}

theorem tails_compact {A : Type} {directions : A → Set V}
    (C : CosetCompact directions) (Q : I → Module.End K V)
    (admissible : ∀ s, ∃ a, directions a = tails Q s) :
    CosetCompact (tails Q) := by
  intro J hn F hne hd hdir
  apply C F hne _ hdir
  intro i
  obtain ⟨s, hs⟩ := hd i
  obtain ⟨a, ha⟩ := admissible s
  exact ⟨a, by rw [ha]; exact hs⟩

/-- Only a rank bound on the simultaneous kernel is needed for injectivity. -/
theorem separates_of_tail (Q : I → Module.End K V) (r : Set V → ℝ)
    (mono : ∀ s t, s ⊆ t → r s ≤ r t)
    (strict : ∀ x ∈ (⋂ s, tails Q s), x ≠ (0:V) → 0 < r (⋂ s, tails Q s))
    (vanish : Tendsto (fun s => r (tails Q s)) atTop (𝓝 0))
    (x : V) (hx : ∀ i, Q i x = 0) : x = 0 := by
  by_contra ne
  have b : r (⋂ s, tails Q s) ≤ 0 :=
    ge_of_tendsto vanish (Eventually.of_forall fun s => mono _ _ (Set.iInter_subset _ s))
  exact (strict x (Set.mem_iInter.mpr fun _ _ _ => hx _) ne).not_ge b

structure Block (K V I : Type) [Field K] [AddCommGroup V] [Module K V] where
  Q : I → Module.End K V
  fix : ∀ i, ∀ x ∈ LinearMap.range (Q i), Q i x = x
  off : ∀ i j, i ≠ j → ∀ x ∈ LinearMap.range (Q j), Q i x = 0
  separates : ∀ x, (∀ i, Q i x = 0) → x = 0
  compact : CosetCompact (tails Q)

namespace Block
variable (A : Block K V I) (B : Block K W I)

abbrev part (i : I) := LinearMap.range (A.Q i)

def split : V →ₗ[K] ((i : I) → A.part i) :=
  LinearMap.pi fun i => (A.Q i).rangeRestrict

theorem split_eq (x : V) (i : I) : (A.split x i : V) = A.Q i x := rfl

theorem injective : Function.Injective A.split := by
  intro x y e
  apply sub_eq_zero.mp
  apply A.separates
  intro i
  rw [map_sub, sub_eq_zero]
  exact congrArg Subtype.val (congrFun e i)

theorem finite_sum (v : (i : I) → A.part i) (s : Finset I) {i : I} (hi : i ∈ s) :
    A.Q i (∑ j ∈ s, (v j : V)) = v i := by
  rw [map_sum, sum_eq_single_of_mem i hi]
  · exact A.fix _ _ (v i).property
  intro j _ hji
  exact A.off i j hji.symm _ (v j).property

theorem surjective : Function.Surjective A.split := by
  classical
  intro v
  let F := fun s : Finset I => {x : V | ∀ i ∈ s, A.Q i x = v i}
  have hne (s) : (F s).Nonempty :=
    ⟨∑ j ∈ s, (v j : V), fun _ h => A.finite_sum v s h⟩
  have hd (s) : ∃ t, ∀ a ∈ F s, ∀ b, b ∈ F s ↔ b - a ∈ tails A.Q t := by
    refine ⟨s, ?_⟩
    intro a ha b
    exact forall_congr' (fun i => forall_congr' (fun h => by rw [map_sub, sub_eq_zero, ha i h]))
  have hdir (s t) : ∃ u, F u ⊆ F s ∩ F t :=
    ⟨s ∪ t, fun _ hv => ⟨fun i hi => hv i (mem_union_left _ hi),
      fun i hi => hv i (mem_union_right _ hi)⟩⟩
  obtain ⟨x, hx⟩ := A.compact F hne hd hdir
  exact ⟨x, funext fun i => Subtype.ext (hx {i} i (mem_singleton_self i))⟩

def product : V ≃ₗ[K] ((i : I) → A.part i) :=
  LinearEquiv.ofBijective A.split ⟨A.injective, A.surjective⟩

variable (f : (i : I) → A.part i ≃ₗ[K] B.part i)

def glue : V ≃ₗ[K] W :=
  (A.product.trans (LinearEquiv.piCongrRight f)).trans B.product.symm

theorem component (x : V) (i : I) :
    B.split (A.glue B f x) i = f i (A.split x i) := by
  have e : B.product (A.glue B f x) = LinearEquiv.piCongrRight f (A.product x) :=
    B.product.apply_symm_apply _
  exact congrFun e i

/-- The restricted map has a value in the block, together with the
intertwining identity there. -/
def Matches (T : Module.End K V) (U : Module.End K W) : Prop :=
  (∀ i x, A.Q i (T x) = T (A.Q i x)) ∧
  (∀ i x, B.Q i (U x) = U (B.Q i x)) ∧
  ∀ i (x : A.part i), ∃ y : A.part i, (y : V) = T x ∧ (f i y : W) = U (f i x)

theorem intertwines {T : Module.End K V} {U : Module.End K W}
    (h : A.Matches B f T U) (x : V) : A.glue B f (T x) = U (A.glue B f x) := by
  apply B.injective
  funext i
  obtain ⟨y, hy, he⟩ := h.2.2 i (A.split x i)
  have ey : A.split (T x) i = y := Subtype.ext ((h.1 i x).trans hy.symm)
  rw [A.component B f, ey]
  apply Subtype.ext
  rw [he, ← A.component B f, B.split_eq, B.split_eq, h.2.1]

theorem equations {J L : Type} [Fintype J]
    (T : L → J → Module.End K V) (U : L → J → Module.End K W)
    (h : ∀ l j, A.Matches B f (T l j) (U l j)) (x : J → V) :
    (∀ l, ∑ j, T l j (x j) = 0) ↔
      ∀ l, ∑ j, U l j (A.glue B f (x j)) = 0 := by
  apply forall_congr'
  intro l
  rw [← map_eq_zero_iff (A.glue B f) (A.glue B f).injective, map_sum]
  simp only [A.intertwines B f (h l _)]

end Block
end Graviterra.Primary

#print axioms Graviterra.Primary.Block.product
#print axioms Graviterra.Primary.Block.intertwines
#print axioms Graviterra.Primary.Block.equations
