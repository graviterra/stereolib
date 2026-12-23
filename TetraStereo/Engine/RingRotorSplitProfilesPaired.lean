import TetraStereo.Engine.RingRotorSplitBandsTrajectory
import TetraStereo.Engine.RingRotorSplitMarkedSimple

/-! # Certificates using only the observed response on the given window -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block
open Inverse Response.Clock

variable {K : ℕ → Curve} {L r C M : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {f : ℝ → ℝ} {z l h α v a b d : ℝ} {up : Bool}

variable {A : Finset ℝ} {u : ℝ → Bool} {δ ε : ℝ}


def ascending (K : Curve) (x : ℝ) := decide (0 < deriv (slope K) x)

theorem SignedRoot.ascending_eq {K : Curve} {x : ℝ} (hs : SignedRoot K up x) :
    ascending K x = up := by
  have h := hs.2
  cases up <;> simp [ascending] at h ⊢ <;> linarith

/-- Disjoint ordered strips containing the actual roots, with one encounter
of each prescribed level per strip and all intermediate values covered. -/
def Paired (K : Curve) (l h d ε : ℝ) :=
  ∃ m : ℕ, ∃ R X Y U V : Fin m → ℝ, StrictMono R ∧
    roots K l h = Set.range R ∧
    (∀ i, l < U i ∧ V i < h ∧
      Passage K (ascending K (R i)) (U i) (V i) (R i) d ε (X i) (Y i)) ∧
    (∀ i j, i < j → V i < U j) ∧
    (∀ w ∈ Icc l h, slope K w ∈ Icc d (1-d) → ∃ i, w ∈ Ioo (U i) (V i)) ∧
    {w ∈ Icc l h | slope K w = d ∨ slope K w = 1-d} = Set.range X ∪ Set.range Y

theorem Traversal.paired {K : Curve} {L : ℝ} {R : A → ℝ}
    (ht : Traversal K A u L a b δ d ε R) (hs : Spacing A a b δ) (hp : 0 < L)
    (hR : StrictMono R) (he : roots K (a*L) (b*L) = Set.range R)
    (hu : ∀ i : A, SignedRoot K (u i) (R i)) : Paired K (a*L) (b*L) d ε := by
  obtain ⟨hc,X,Y,hxy,_,hq⟩ := ht
  let e := A.orderIsoOfFin rfl
  refine ⟨A.card,R ∘ e,X ∘ e,Y ∘ e,fun i => ((e i:ℝ)-δ)*L,
    fun i => ((e i:ℝ)+δ)*L,hR.comp e.strictMono,?_,?_,?_,?_,?_⟩
  · rw [he,e.surjective.range_comp]
  · intro i
    refine ⟨mul_lt_mul_of_pos_right (hs.inside _).1 hp,
      mul_lt_mul_of_pos_right (hs.inside _).2 hp,?_⟩
    simp only [Function.comp_apply,(hu _).ascending_eq]
    exact hxy _
  · exact fun _ _ h => mul_lt_mul_of_pos_right (hs.separated _ _ (e.strictMono h)) hp
  · intro w hw hd
    obtain ⟨i,hi⟩ := hc w hw hd
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,hi⟩
  rw [hq,e.surjective.range_comp,e.surjective.range_comp]

assert_kernel_only Traversal.paired
end TetraStereo.Engine.RingSaddle.Profile.Block
