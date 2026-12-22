import TetraStereo.Gaussian.HatArithmeticCuts
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Graviterra — spherical completeness and simultaneous scalar equations

For real truncated valuations, countable nested balls suffice. Closed
balls of comparable radii containing a common point are nested. A sequence
of radii tending to the supremum therefore tests any pairwise compatible
family. Each scalar equation is itself a closed ball when it has a solution.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Valued

open Filter Set
open scoped Topology

variable {R : Type} [CommRing R] (w : Valued R)

def Sequential : Prop :=
  ∀ (x : ℕ → R) (r : ℕ → ℝ), (∀ i j, i ≤ j → r i ≤ w.v (x j - x i)) →
    ∃ y, ∀ i, r i ≤ w.v (y - x i)

def Spherical : Prop :=
  ∀ {ι : Type} (x : ι → R) (r : ι → ℝ),
    (∀ i j, min (r i) (r j) ≤ w.v (x j - x i)) → ∃ y, ∀ i, r i ≤ w.v (y - x i)

lemma triangle (x y z : R) :
    min (w.v (z-y)) (w.v (y-x)) ≤ w.v (z-x) := by
  have h := w.add (z-y) (y-x)
  rwa [sub_add_sub_cancel] at h

theorem spherical (h : w.Sequential) : w.Spherical := by
  intro ι x r hc
  rcases isEmpty_or_nonempty ι with hι|hι
  · exact ⟨0,fun i => (hι.false i).elim⟩
  have hb : BddAbove (range r) := by
    refine ⟨1,?_⟩
    rintro _ ⟨i,rfl⟩
    have hi := (hc i i).trans (w.bounds _).2
    rwa [min_self] at hi
  obtain ⟨u,hu,ht,hk⟩ := exists_seq_tendsto_sSup (range_nonempty r) hb
  choose k he using hk
  obtain ⟨z,hz⟩ := h (x ∘ k) u (by
    intro i j hij
    have ha := hc (k i) (k j)
    rw [he,he,min_eq_left (hu hij)] at ha
    exact ha)
  refine ⟨z,fun i => ?_⟩
  have hl := (tendsto_const_nhds (x := r i)).min ht
  rw [min_eq_left (le_csSup hb (mem_range_self i))] at hl
  apply le_of_tendsto' hl
  intro n
  have ha := hc i (k n)
  rw [he] at ha
  exact (le_min ((min_le_right _ _).trans (hz n)) ha).trans (w.triangle _ _ _)

lemma translate (a b t : R) :
    a*t = a*b ↔ 1 - w.v a ≤ w.v (t-b) := by
  rw [← sub_eq_zero,← mul_sub,w.annihilator,sub_le_iff_le_add']
  
theorem simultaneous (h : w.Spherical) {ι : Type} (a b : ι → R)
    (hc : ∀ i j, ∃ y, a i * y = b i ∧ a j * y = b j) :
    ∃ z, ∀ i, a i * z = b i := by
  choose c he using fun i => (hc i i).imp fun _ h => h.1
  let r i := 1 - w.v (a i)
  have hh (i j) : min (r i) (r j) ≤ w.v (c j - c i) := by
    obtain ⟨y,hy,hz⟩ := hc i j
    have hi : r i ≤ w.v (y-c i) := (w.translate _ _ _).mp (hy.trans (he i).symm)
    have hj : r j ≤ w.v (c j-y) := (w.translate _ _ _).mp ((he j).trans hz.symm)
    rw [min_comm]
    exact (min_le_min hj hi).trans (w.triangle _ _ _)
  obtain ⟨z,hz⟩ := h c r hh
  exact ⟨z,fun i => ((w.translate _ _ _).mpr (hz i)).trans (he i)⟩

#print axioms triangle
#print axioms spherical
#print axioms simultaneous

end Graviterra.Hat.Arithmetic.Valued
