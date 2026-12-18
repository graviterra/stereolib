import TetraStereo.Combinatorics.UniversalMolResonancePhaseHigh
import TetraStereo.Combinatorics.UniversalMolResonancePhasePlateaus

/-!
# Two uncoupled identical triangles, for signed intratriangle exchange

At z = 0 every action matrix is diagonal. Each diagonal entry is the sum
of two one-triangle levels. A pair of identical lowest levels occurs in
both spin zero and spin one. The spin-two and spin-three levels needed for
the minimum use one and two copies of the quartet energy, respectively.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
noncomputable section

def quartet (x y : ℝ) := x/2 + y/4

def triangleMin (x y : ℝ) := min (quartet x y) (min (-x + y/4) (-3*y/4))

private def tx : Fin 3 → ℤ := ![18,-36,0]
private def ty : Fin 3 → ℤ := ![9,9,-27]

private def energyT (x y : ℝ) (i : Fin 3) := (x * tx i + y * ty i)/36

private theorem energy_table (x y : ℝ) :
    energyT x y 0 = quartet x y ∧
    energyT x y 1 = -x + y/4 ∧ energyT x y 2 = -3*y/4 := by
  unfold energyT quartet
  rw [show tx 2 = 0 by rfl,show ty 2 = -27 by rfl]
  norm_num [tx,ty]
  refine ⟨?_,?_,?_⟩ <;> ring

private theorem diagonal (x y : ℝ) (b : Block) (i j : Fin (dim b)) (h : i ≠ j) :
    matrices x y 0 b i j = 0 := by
  have off : ∀ k, ∀ r s : Fin (dim k), r ≠ s → cx k r s = 0 ∧ cy k r s = 0 := by
    decide +kernel
  obtain ⟨a,d⟩ := off b i j h
  simp [matrices,a,d]

private theorem diagMode (x y : ℝ) (b : Block) (E : ℝ) :
    Mode (matrices x y 0 b) E ↔ ∃ i, matrices x y 0 b i i = E := by
  have one (v : Fin (dim b) → ℝ) (i : Fin (dim b)) :
      (∑ j, matrices x y 0 b i j * v j) = matrices x y 0 b i i * v i := by
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ h
    rw [diagonal x y b i j h.symm,zero_mul]
  constructor
  · rintro ⟨v,nz,ev⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact ⟨i,mul_right_cancel₀ hi ((one v i).symm.trans (ev i))⟩
  · rintro ⟨j,rfl⟩
    let v : Fin (dim b) → ℝ := fun i => if i = j then 1 else 0
    refine ⟨v,fun h => ?_,fun i => ?_⟩
    · have hj := congrFun h j
      simp [v] at hj
    · rw [one]
      by_cases h : i = j
      · rw [h]
      · simp [v,h]

private theorem lower_pair (x y : ℝ) (s : Fin 4) :
    2 * triangleMin x y ≤ low x y 0 s := by
  have decomp : ∀ b, ∀ i : Fin (dim b), ∃ j k,
      cx b i i = tx j + tx k ∧ cy b i i = ty j + ty k := by decide +kernel
  have lb (i : Fin 3) : triangleMin x y ≤ energyT x y i := by
    obtain ⟨hq,hu,hv⟩ := energy_table x y
    unfold triangleMin
    have all : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
    rcases all i with rfl|rfl|rfl
    · rw [hq]
      exact min_le_left _ _
    · rw [hu]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [hv]
      exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b,_,hm⟩ := (bottom_isLeast (matrices x y 0) s).1
  obtain ⟨i,hi⟩ := (diagMode x y b _).mp hm
  obtain ⟨j,k,hx,hy⟩ := decomp b i
  rw [low,← hi]
  calc
    _ = triangleMin x y + triangleMin x y := two_mul _
    _ ≤ energyT x y j + energyT x y k := add_le_add (lb j) (lb k)
    _ = _ := by
      unfold energyT matrices
      rw [hx,hy]
      push_cast
      ring

private theorem equal_pair (x y : ℝ) (s : Fin 4) (hs : s ≤ 1) :
    low x y 0 s = 2 * triangleMin x y := by
  have rep : ∀ t : Fin 4, t ≤ 1 → ∀ j, ∃ b, ∃ i : Fin (dim b),
      spin b = t ∧ cx b i i = tx j + tx j ∧ cy b i i = ty j + ty j := by
    decide +kernel
  have cap (j : Fin 3) : low x y 0 s / 2 ≤ energyT x y j := by
    obtain ⟨b,i,hb,hx,hy⟩ := rep s hs j
    have h : low x y 0 s ≤ matrices x y 0 b i i :=
      (bottom_isLeast (matrices x y 0) s).2 ⟨b,hb,(diagMode x y b _).mpr ⟨i,rfl⟩⟩
    have e : matrices x y 0 b i i = 2 * energyT x y j := by
      unfold matrices energyT
      rw [hx,hy]
      push_cast
      ring
    linarith only [h,e]
  obtain ⟨hq,hu,hv⟩ := energy_table x y
  have m : low x y 0 s / 2 ≤ triangleMin x y := by
    unfold triangleMin
    rw [← hq,← hu,← hv]
    exact le_min (cap 0) (le_min (cap 1) (cap 2))
  exact le_antisymm (by linarith) (lower_pair x y s)

private theorem spin_two_free (x y : ℝ) :
    low x y 0 2 = quartet x y + triangleMin x y := by
  have dist (a b c : ℝ) : a + min b c = min (a + b) (a + c) := by
    rcases le_total b c with h|h
    · rw [min_eq_left h,min_eq_left (add_le_add_right h a)]
    · rw [min_eq_right h,min_eq_right (add_le_add_right h a)]
  rw [spin_two x y 0 le_rfl,triangleMin,dist,dist,quartet,min_comm,min_comm ((y-x)/2),min_assoc]
  ring_nf

theorem decoupled_intercepts (x y : ℝ) :
    low x y 0 0 = 2 * triangleMin x y ∧ low x y 0 1 = 2 * triangleMin x y ∧
    low x y 0 2 = quartet x y + triangleMin x y ∧ low x y 0 3 = 2 * quartet x y := by
  refine ⟨equal_pair x y 0 (by decide),equal_pair x y 1 le_rfl,spin_two_free x y,?_⟩
  rw [spin_three,quartet]
  ring

theorem decoupled (x y : ℝ) :
    low x y 0 0 = low x y 0 1 ∧ low x y 0 1 + low x y 0 3 = 2 * low x y 0 2 := by
  obtain ⟨h0,h1,h2,h3⟩ := decoupled_intercepts x y
  rw [h0,h1,h2,h3]
  exact ⟨rfl,by ring⟩

/-- The sole nonnegative spin-two crossing field, including the ferromagnetic case. -/
theorem quartet_gap (x y : ℝ) :
    quartet x y - triangleMin x y = max 0 (max (3*x/2) (x/2+y)) := by
  have dist (a b c : ℝ) : a - min b c = max (a-b) (a-c) := by
    rcases le_total b c with h|h
    · rw [min_eq_left h,max_eq_left (sub_le_sub_left h a)]
    · rw [min_eq_right h,max_eq_right (sub_le_sub_left h a)]
  rw [triangleMin,dist,dist,sub_self,quartet]
  ring_nf

/-- The spin-two plateau has zero width. Its point is a triple
crossing, or a fourfold crossing of sectors if the quartet is lowest. -/
theorem decoupled_plateaus (x y B : ℝ) :
    (Wins (low x y 0) B 0 ↔ B = 0) ∧
    (Wins (low x y 0) B 1 ↔ |B| ≤ quartet x y - triangleMin x y) ∧
    (Wins (low x y 0) B 2 ↔ |B| = quartet x y - triangleMin x y) ∧
    (Wins (low x y 0) B 3 ↔ quartet x y - triangleMin x y ≤ |B|) := by
  obtain ⟨h0,h1,h2,h3⟩ := decoupled_intercepts x y
  have nd : triangleMin x y ≤ quartet x y := min_le_left _ _
  have a : low x y 0 1 - low x y 0 0 ≤ low x y 0 2 - low x y 0 1 := by
    linarith only [nd,h0,h1,h2]
  have b : low x y 0 2 - low x y 0 1 ≤ low x y 0 3 - low x y 0 2 := by
    linarith only [h1,h2,h3]
  rw [plateau_zero _ _ a b,plateau_one _ _ a b,plateau_two _ _ a b,plateau_three _ _ a b]
  have g : low x y 0 2 - low x y 0 1 = quartet x y - triangleMin x y := by
    linarith only [h1,h2]
  have k : low x y 0 3 - low x y 0 2 = quartet x y - triangleMin x y := by
    linarith only [h2,h3]
  rw [g,k,h1,h0,sub_self,abs_nonpos_iff,and_iff_right (abs_nonneg B)]
  exact ⟨Iff.rfl,Iff.rfl,⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩,Iff.rfl⟩

assert_kernel_only decoupled_intercepts
assert_kernel_only decoupled
assert_kernel_only quartet_gap
assert_kernel_only decoupled_plateaus
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
