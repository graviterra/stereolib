import TetraStereo.Combinatorics.UniversalMolClarGeneric
import TetraStereo.Combinatorics.UniversalMolClarCounts
import TetraStereo.Combinatorics.UniversalMolClarDisks

/-! # The small dimensions and the two numerical panels -/
namespace TetraStereo.Clar
open Finset Comparison Frame MeasureTheory Metric
open scoped Classical ComplexConjugate
noncomputable section

namespace Comparison
variable {D Ω : Type*} [Fintype D] [Fintype Ω] (Q : Rows D Ω) {a b : D → ℂ}

theorem small (n : Fintype.card D ≤ 2) (ha : total Q a = 1) (hb : total Q b = 1)
    (h : ∀ i, Complex.normSq (a i) = Complex.normSq (b i)) : Aligned a b := by
  have live : ∃ i, a i ≠ 0 := by
    by_contra! k
    simp [total,keep,k] at ha
  obtain ⟨r,hr⟩ := live
  refine align hr h (fun i j => ?_)
  by_cases ne : i = j
  · rw [ne,←two_mul,←two_mul,map_mul,map_mul,h]
  have u : (univ : Finset D) = {i,j} := by
    symm
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    simpa [ne] using n
  have t (f : D → ℂ) : leading Q i j f = total Q f := by
    unfold total
    simp only [u,sum_pair ne]
    rfl
  by_contra p
  apply leading_ne Q i j a b h p
  rw [t,t,ha,hb]

theorem single (n : Fintype.card D ≤ 1) (ha : total Q a = 1) (hb : total Q b = 1) :
    Aligned a b := by
  apply small Q (by omega) ha hb
  intro i
  have u : (univ : Finset D) = {i} := by
    symm
    exact eq_of_subset_of_card_le (subset_univ _) (by simpa using n)
  have scale (f : D → ℂ) : total Q f = Complex.normSq (f i) * total Q (fun _ => 1) := by
    have e : f = f i • (fun _ : D => (1:ℂ)) := by
      funext j
      have ji : j = i := mem_singleton.mp (u ▸ mem_univ j)
      simp [ji]
    exact (congrArg (total Q) e).trans (homogeneous ..)
  rw [scale] at ha hb
  have ne : total Q (fun _ => 1) ≠ 0 := by intro k; simp [k] at ha
  exact mul_right_cancel₀ ne (ha.trans hb.symm)
end Comparison

namespace Matching
variable {I : Type*} [Fintype I] {E : I → I → Prop}
def Sufficient (E : I → I → Prop) (m : ℕ) :=
  ∃ A : Finset (Bits I), A.card ≤ m ∧
    ∀ μ : Measure (carrier E), ∀ [μ.IsAddHaarMeasure],
      ∀ᵐ x ∂μ.toSphere, ∀ y : UnitState E, Observed A x y → Aligned (amp x) (amp y)

theorem normed (c : Chart E) (x : UnitState E) :
    Comparison.total (channels E) (coordinates c x.val) = 1 := by
  rw [total_eq,evaluate,unit]

theorem at_most_two (c : Chart E) (n : Fintype.card (Drawing E) ≤ 2) :
    ∃ A : Finset (Bits I), A.card ≤ (if Fintype.card (Drawing E) ≤ 1 then 0 else 2) ∧
      ∀ x y : UnitState E, Observed A x y → Aligned (amp x) (amp y) := by
  split
  · rename_i h
    refine ⟨∅,by simp,fun x y _ => ?_⟩
    have e := aligned_signal (Comparison.single _ h (normed c x) (normed c y))
    rw [evaluate,evaluate] at e
    exact e
  choose z hz using isolate_value c
  refine ⟨univ.image z,card_image_le.trans (by rwa [card_univ]),fun x y obs => ?_⟩
  suffices h : ∀ i, Complex.normSq (coordinates c x.val i) =
      Complex.normSq (coordinates c y.val i) by
    have e := aligned_signal (Comparison.small _ n (normed c x) (normed c y) h)
    rw [evaluate,evaluate] at e
    exact e
  intro i
  rw [←hz i (coordinates c x.val),←hz i (coordinates c y.val),evaluate,evaluate]
  exact obs _ (mem_image_of_mem _ (mem_univ i))

theorem panel_size {B : Finset Point} {c : Chart E} (h : Hex.Solid c B)
    (k : 1 ≤ Fintype.card (Drawing E)) :
    Sufficient E (2 * Fintype.card (Drawing E) - 1) := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp k
  obtain ⟨A,u,g,_⟩ := generic h r
  exact ⟨A,u,g⟩

theorem numbered {B : Finset Point} {c : Chart E} (h : Hex.Solid c B)
    {m : ℕ} (n : Nat.card (Drawing E) = m) (p : 1 ≤ m) : Sufficient E (2*m-1) := by
  rw [Nat.card_eq_fintype_card] at n
  rw [←n]
  exact panel_size h (n.symm ▸ p)
end Matching

theorem Patch28.panel : Matching.Sufficient Patch28.G.edge 67 :=
  Matching.numbered Patch28.disk (m := 34)
    ((@Nat.card_eq_fintype_card _ _).trans Patch28.drawings) (by decide)

theorem Patch50.panel : Matching.Sufficient Patch50.G.edge 1359 :=
  Matching.numbered Patch50.disk (m := 680)
    ((@Nat.card_eq_fintype_card _ _).trans Patch50.drawings) (by decide)

assert_kernel_only Matching.at_most_two
assert_kernel_only Patch28.panel
assert_kernel_only Patch50.panel
end
end TetraStereo.Clar
