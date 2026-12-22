import TetraStereo.Gaussian.PrimaryReduction
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Graviterra — the rank and algebra hypotheses of the primary reduction

A representation by linear operators gives the corner rule from
rank monotonicity under postcomposition and addition on disjoint ranges.
A regular subring and a commuting element give the reduction algebra,
with no requirement that the ambient operator ring be regular.
-/

noncomputable section
namespace Graviterra.Primary
open LinearMap
variable {R K V : Type*} [Ring R] [Field K] [AddCommGroup V] [Module K V]

namespace RankRule

theorem range_factors (x y f : Module.End K V) (hx : x*f = x) (hy : y*f = 0) :
    range (x+y) = range x ⊔ range y := by
  refine le_antisymm (range_add_le x y) (sup_le ?_ ?_)
  · have h : (x+y)*f = x := by rw [add_mul, hx, hy, add_zero]
    have hh : range ((x+y)*f) ≤ range (x+y) := range_comp_le_range f (x+y)
    rwa [h] at hh
  · have h : (x+y)*(1-f) = y := by rw [mul_sub, mul_one, add_mul, hx, hy, add_zero,
      add_sub_cancel_left]
    have hh : range ((x+y)*(1-f)) ≤ range (x+y) := range_comp_le_range _ _
    rwa [h] at hh

theorem range_disjoint (x y e : Module.End K V) (hx : e*x = x) (hy : e*y = 0) :
    Disjoint (range x) (range y) := by
  rw [Submodule.disjoint_def]
  rintro v ⟨a, rfl⟩ ⟨b, hb⟩
  calc
    x a = e (x a) := by rw [← Module.End.mul_apply, hx]
    _ = 0 := by rw [← hb, ← Module.End.mul_apply, hy, zero_apply]

/-- The hypotheses concern only images of represented maps. -/
def ofImage (F : R →+* Module.End K V) (dim : Submodule K V → ℝ)
    (bot : dim ⊥ = 0) (mono : Monotone dim)
    (post : ∀ a b, dim (range (F (a*b))) ≤ dim (range (F b)))
    (add : ∀ a b, Disjoint (range (F a)) (range (F b)) →
      dim (range (F a) ⊔ range (F b)) = dim (range (F a)) + dim (range (F b))) :
    RankRule R where
  val x := dim (range (F x))
  zero := by simp [bot]
  left u x hu := by
    apply le_antisymm (post _ _)
    have h := post (↑hu.unit⁻¹) (u*x)
    rwa [← mul_assoc, hu.val_inv_mul, one_mul] at h
  right x u hu := by
    have pre (a b : R) : dim (range (F (a*b))) ≤ dim (range (F a)) := by
      rw [map_mul]
      exact mono (range_comp_le_range _ _)
    apply le_antisymm (pre _ _)
    have h := pre (x*u) (↑hu.unit⁻¹)
    rwa [mul_assoc, hu.mul_val_inv, mul_one] at h
  split x y e f he₁ he₂ hf₁ hf₂ := by
    rw [map_add, range_factors (F x) (F y) (F f)
      (by rw [← map_mul, hf₁]) (by rw [← map_mul, hf₂, map_zero])]
    exact add _ _ (range_disjoint _ _ (F e)
      (by rw [← map_mul, he₁]) (by rw [← map_mul, he₂, map_zero]))

end RankRule

namespace Thickening

def generatedRing (S : Subring R) (z : R) : Subring R :=
  Subring.closure ((S : Set R) ∪ {z})

variable (S : Subring R) (z : R)

theorem root_mem : z ∈ generatedRing S z := Subring.subset_closure (Or.inr rfl)

theorem base_mem {a : R} (ha : a ∈ S) : a ∈ generatedRing S z :=
  Subring.subset_closure (Or.inl ha)

theorem root_central (hc : ∀ a ∈ S, Commute z a) {x : R}
    (hx : x ∈ generatedRing S z) : Commute z x := by
  have h : generatedRing S z ≤ Subring.centralizer {z} := by
    apply Subring.closure_le.mpr
    intro a ha
    apply Subring.mem_centralizer_iff.mpr
    rintro _ rfl
    rcases ha with ha|ha
    · exact (hc a ha).eq
    · rw [Set.mem_singleton_iff] at ha
      rw [ha]
  exact Subring.mem_centralizer_iff.mp (h hx) z rfl

theorem root_reduce (hc : ∀ a ∈ S, Commute z a) {x : R}
    (hx : x ∈ generatedRing S z) :
    ∃ a ∈ S, ∃ y ∈ generatedRing S z, x = a + z*y := by
  induction hx using Subring.closure_induction with
  | mem a ha =>
    rcases ha with ha | ha
    · exact ⟨a, ha, 0, zero_mem _, by simp⟩
    · rw [Set.mem_singleton_iff] at ha
      exact ⟨0, zero_mem _, 1, one_mem _, by simp [ha]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, u, hu, rfl⟩ := hx
    obtain ⟨b, hb, v, hv, rfl⟩ := hy
    exact ⟨a+b, add_mem ha hb, u+v, add_mem hu hv, by noncomm_ring⟩
  | neg x _ hx =>
    obtain ⟨a, ha, u, hu, rfl⟩ := hx
    exact ⟨-a, neg_mem ha, -u, neg_mem hu, by noncomm_ring⟩
  | mul x y _ hy hx' hy' =>
    obtain ⟨a, ha, u, hu, rfl⟩ := hx'
    obtain ⟨b, hb, v, hv, ey⟩ := hy'
    refine ⟨a*b, mul_mem ha hb, a*v + u*y,
      add_mem (mul_mem (base_mem _ _ ha) hv) (mul_mem hu hy), ?_⟩
    rw [add_mul, mul_assoc z u y, mul_add z, ← mul_assoc z a v, (hc a ha).eq,
      mul_assoc a z v, ← add_assoc, ← mul_add, ← ey]

def generated (hc : ∀ a ∈ S, Commute z a)
    (hr : ∀ a ∈ S, ∃ b ∈ S, a*b*a = a) : Thickening (generatedRing S z) where
  n := ⟨z, root_mem _ _⟩
  constant := {a | a.val ∈ S}
  central x := Subtype.ext (root_central S z hc x.property).eq
  reduce x := by
    obtain ⟨a, ha, y, hy, h⟩ := root_reduce S z hc x.property
    exact ⟨⟨a, base_mem _ _ ha⟩, ha, ⟨y,hy⟩, Subtype.ext h⟩
  regular a ha := by
    obtain ⟨b, hb, h⟩ := hr _ ha
    exact ⟨⟨b, base_mem _ _ hb⟩, Subtype.ext h⟩

theorem generated_nilpotent (hc : ∀ a ∈ S, Commute z a)
    (hr : ∀ a ∈ S, ∃ b ∈ S, a*b*a = a) {m : ℕ} (h : z^m = 0) :
    (generated S z hc hr).n ^ m = 0 := by
  apply Subtype.ext
  rw [Subring.coe_pow]
  exact h

end Thickening
end Graviterra.Primary

#print axioms Graviterra.Primary.RankRule.ofImage
#print axioms Graviterra.Primary.Thickening.generated
#print axioms Graviterra.Primary.Thickening.generated_nilpotent
