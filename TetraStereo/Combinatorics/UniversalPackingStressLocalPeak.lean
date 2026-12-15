import TetraStereo.Combinatorics.UniversalPackingStressLocal

/-!
# A strict peak in a prescribed supporting face

Maximize the given linear functional over a nonempty set of sites.
Break ties by a generic height. A single linear functional realizes
both comparisons against the selected site, by finiteness.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {p : I → V}

theorem strict_peak (hp : Function.Injective p) (s : Finset I) (hs : s.Nonempty) (f : V) :
    ∃ i ∈ s, (∀ j ∈ s, ⟪f,p j⟫_ℝ ≤ ⟪f,p i⟫_ℝ) ∧
      ∃ d : V, ∀ j ∈ s, j ≠ i → ⟪d,p j-p i⟫_ℝ < 0 := by
  classical
  obtain ⟨a,ha,best⟩ := s.exists_max_image (fun i => ⟪f,p i⟫_ℝ) hs
  let t := s.filter fun i => ⟪f,p i⟫_ℝ = ⟪f,p a⟫_ℝ
  obtain ⟨d,hd⟩ := height_injective hp
  obtain ⟨i,hi,top⟩ := t.exists_max_image (fun i => ⟪d,p i⟫_ℝ)
    ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨si,fi⟩ := Finset.mem_filter.mp hi
  have le (j : I) (hj : j ∈ s) : ⟪f,p j⟫_ℝ ≤ ⟪f,p i⟫_ℝ := (best j hj).trans_eq fi.symm
  let tilt (j : I) := ⟪d,p j-p i⟫_ℝ / (⟪f,p i⟫_ℝ-⟪f,p j⟫_ℝ)
  obtain ⟨k,_,maximal⟩ := s.exists_max_image tilt hs
  refine ⟨i,si,le,(tilt k+1) • f+d,?_⟩
  intro j sj ne
  rw [inner_add_left,real_inner_smul_left,inner_sub_right]
  rcases (le j sj).eq_or_lt with e|e
  · have ht : j ∈ t := Finset.mem_filter.mpr ⟨sj,e.trans fi⟩
    have lt := (top j ht).lt_of_ne (fun eq => ne (hd eq))
    rw [e,sub_self,mul_zero,zero_add,inner_sub_right]
    exact sub_neg.mpr lt
  have b : tilt j < tilt k+1 := (maximal j sj).trans_lt (lt_add_one _)
  have u := (div_lt_iff₀ (sub_pos.mpr e)).mp b
  linarith only [u]

namespace Net
variable {G : Net I}

theorem FreeStars.maximum (h : G.FreeStars p) (hp : Function.Injective p)
    (w : I → I → ℝ) (paired : ∀ i j, w i j ≠ 0 → w j i ≠ 0)
    (support : ∀ i j, w i j ≠ 0 → G.edge i j)
    (ex : ∃ i j, w i j ≠ 0) (f : V) :
    ∃ i, (∑ j, w i j • (p j-p i)) ≠ 0 ∧
      ∀ k l, w k l ≠ 0 → ⟪f,p k⟫_ℝ ≤ ⟪f,p i⟫_ℝ := by
  classical
  let s := Finset.univ.filter fun i => ∃ j, w i j ≠ 0
  have mem (i : I) : i ∈ s ↔ ∃ j, w i j ≠ 0 := by simp [s]
  obtain ⟨a,load⟩ := ex
  obtain ⟨i,hi,top,d,tilt⟩ := strict_peak hp s ⟨a,(mem a).mpr load⟩ f
  refine ⟨i,?_,fun k l e => top k ((mem k).mpr ⟨l,e⟩)⟩
  intro bal
  obtain ⟨j,e⟩ := (mem i).mp hi
  refine e (h i d (w i) ?_ bal j)
  intro k g
  have ed := support i k g
  exact ⟨ed,tilt k ((mem k).mpr ⟨i,paired i k g⟩)
    (fun eq => G.loopless i (eq ▸ ed))⟩

end Net

assert_kernel_only strict_peak
assert_kernel_only Net.FreeStars.maximum
end TetraStereo.Combinatorics.Universal.Packing
