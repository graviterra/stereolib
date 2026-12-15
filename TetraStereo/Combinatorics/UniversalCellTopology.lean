import TetraStereo.Combinatorics.UniversalSign
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen

/-!
# Interval fibres over a base set

The lower semicontinuity condition says that a fibre meeting an open
set still meets it over nearby base points. The shape alternative
holds uniformly over the base. A fibre can be unbounded.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Set Filter Topology

variable {X : Type} [TopologicalSpace X]

structure Fibres (B : Set X) (J : X → Set ℝ) : Prop where
  nonempty : ∀ x ∈ B, (J x).Nonempty
  interval : ∀ x ∈ B, (J x).OrdConnected
  shape : (∀ x ∈ B, (J x).Subsingleton) ∨ ∀ x ∈ B, IsOpen (J x)
  lower : ∀ x ∈ B, ∀ t ∈ J x, ∀ U : Set ℝ, IsOpen U → t ∈ U →
    ∀ᶠ y in 𝓝[B] x, ∃ v ∈ J y, v ∈ U

def Behaviour (B : Set X) (J : X → Set ℝ) (f : X → ℝ → ℝ) : Prop :=
  (∀ x ∈ B, ∀ t ∈ J x, ∀ u ∈ J x, f x t = f x u) ∨
    ∀ x ∈ B, StrictMonoOn (f x) (J x) ∨ StrictAntiOn (f x) (J x)

def slice (J : X → Set ℝ) (f : X → ℝ → ℝ) (s : ℤ) (x : X) :=
  {t | t ∈ J x ∧ sign (f x t) = s}

theorem fibres_univ (B : Set X) : Fibres B (fun _ => Set.univ) := by
  refine ⟨fun _ _ => ⟨0,trivial⟩,fun _ _ => ordConnected_univ,
    Or.inr (fun _ _ => isOpen_univ),?_⟩
  exact fun _ _ t _ _ _ ht => Eventually.of_forall fun _ => ⟨t,trivial,ht⟩

theorem Fibres.mono {B C : Set X} {J : X → Set ℝ} (h : Fibres B J) (hsub : C ⊆ B) :
    Fibres C J := by
  refine ⟨fun x hx => h.nonempty x (hsub hx),fun x hx => h.interval x (hsub hx),?_,?_⟩
  · exact h.shape.imp (fun hs x hx => hs x (hsub hx)) (fun ho x hx => ho x (hsub hx))
  exact fun x hx t ht U ho hu =>
    (h.lower x (hsub hx) t ht U ho hu).filter_mono (nhdsWithin_mono x hsub)

assert_kernel_only fibres_univ
assert_kernel_only Fibres.mono

end TetraStereo.Combinatorics.Universal.Cell
