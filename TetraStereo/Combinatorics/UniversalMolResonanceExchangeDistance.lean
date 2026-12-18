import TetraStereo.Combinatorics.UniversalMolResonanceExchangeVariance

/-!
# Exchange variance is squared distance to the nearest stationary Hamiltonian

Coordinates are the twelve unordered edges in model, each counted once.
Weights elsewhere have no physical role. Equality and uniqueness in the
metric are explicitly restricted to those edges.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
open Finset
noncomputable section

def dot (J K : Weight) := ∑ e ∈ model.toFinset, J e * K e
def distSq (J K : Weight) := dot (J - K) (J - K)
def stable (J : Weight) := ∃ E, Eigen J E

theorem stable_iff (J : Weight) : stable J ↔ ∀ i, gap J i = 0 := by
  simp [stable,eigen_iff,gap,sub_eq_zero]

/-- Transpose of the four alternating sums. -/
def transpose (a b c d : ℝ) (e : Edge) : ℝ :=
  match e.1.val,e.2.val with
  | 0,1 => a+b
  | 0,2 => c-b
  | 0,4 => d-c
  | 0,5 => -a-d
  | 1,2 => -a-c
  | 1,3 => c-d
  | 1,5 => d-b
  | 2,3 => a+d
  | 2,4 => b-d
  | 3,4 => -a-b
  | 3,5 => b-c
  | 4,5 => a+c
  | _,_ => 0

def residualJ (J : Weight) : Weight :=
  transpose (gap J 0 / 8) (gap J 1 / 8) (gap J 2 / 8) (gap J 3 / 8)

def nearest (J : Weight) : Weight := J - residualJ J

private theorem g0 (J : Weight) : gap J 0 =
    J (0,1) + J (2,3) + J (4,5) - (J (0,5) + J (1,2) + J (3,4)) := rfl
private theorem g1 (J : Weight) : gap J 1 =
    J (0,1) + J (2,4) + J (3,5) - (J (0,2) + J (1,5) + J (3,4)) := rfl
private theorem g2 (J : Weight) : gap J 2 =
    J (0,2) + J (1,3) + J (4,5) - (J (0,4) + J (1,2) + J (3,5)) := rfl
private theorem g3 (J : Weight) : gap J 3 =
    J (0,4) + J (1,5) + J (2,3) - (J (0,5) + J (1,3) + J (2,4)) := rfl

theorem dual (a b c d : ℝ) (K : Weight) :
    dot (transpose a b c d) K =
      a * gap K 0 + b * gap K 1 + c * gap K 2 + d * gap K 3 := by
  have nd : model.Nodup := by decide +kernel
  unfold dot
  rw [List.sum_toFinset (fun e => transpose a b c d e * K e) nd]
  simp only [model,strong,base,weak,List.cons_append,List.nil_append,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,g0,g1,g2,g3]
  norm_num [transpose]
  ring

theorem balanced (J : Weight) : stable (nearest J) := by
  have a : gap (nearest J) 0 = 0 := by
    rw [g0]
    norm_num [nearest,residualJ,transpose,fourth,g0,g1,g2]
    ring
  have b : gap (nearest J) 1 = 0 := by
    rw [g1]
    norm_num [nearest,residualJ,transpose,fourth,g0,g1,g2]
    ring
  have c : gap (nearest J) 2 = 0 := by
    rw [g2]
    norm_num [nearest,residualJ,transpose,fourth,g0,g1,g2]
    ring
  rw [stable_iff]
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c
  · change gap (nearest J) 3 = 0
    rw [fourth,a,b,c]
    ring

theorem orthogonal (J K : Weight) (h : stable K) : dot (residualJ J) K = 0 := by
  simp [residualJ,dual,(stable_iff K).mp h]

theorem measured (J : Weight) : dot (residualJ J) J = variance J := by
  rw [residualJ,dual,variance_eq]
  ring

private theorem splitRight (F J K : Weight) : dot F (J - K) = dot F J - dot F K := by
  simp [dot,mul_sub,sum_sub_distrib]

theorem pythagoras (J K : Weight) (h : stable K) :
    distSq J K = variance J + distSq (nearest J) K := by
  have t : dot (residualJ J) (J-K) = variance J := by
    rw [splitRight,orthogonal J K h,measured,sub_zero]
  have q : dot (residualJ J) (residualJ J) = variance J := by
    have u := orthogonal J _ (balanced J)
    rw [nearest,splitRight,measured] at u
    exact (sub_eq_zero.mp u).symm
  have eq : distSq J K = 2 * dot (residualJ J) (J-K) -
      dot (residualJ J) (residualJ J) + distSq (nearest J) K := by
    simp only [distSq,nearest,dot,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    simp only [Pi.sub_apply]
    ring
  rw [eq,t,q]
  ring

theorem minimum (J K : Weight) (h : stable K) : variance J ≤ distSq J K := by
  rw [pythagoras J K h]
  apply le_add_of_nonneg_right
  unfold distSq dot
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem unique (J K : Weight) (h : stable K) :
    distSq J K = variance J ↔ ∀ e ∈ model, K e = nearest J e := by
  rw [pythagoras J K h,add_eq_left,distSq,dot,sum_eq_zero_iff_of_nonneg
    (fun _ _ => mul_self_nonneg _)]
  simp only [List.mem_toFinset,Pi.sub_apply,mul_self_eq_zero,sub_eq_zero]
  exact ⟨fun H e h => (H e h).symm,fun H e h => (H e h).symm⟩

theorem closest (J : Weight) : stable (nearest J) ∧ distSq J (nearest J) = variance J :=
  ⟨balanced J,(unique J _ (balanced J)).mpr fun _ _ => rfl⟩

assert_kernel_only stable_iff
assert_kernel_only dual
assert_kernel_only balanced
assert_kernel_only orthogonal
assert_kernel_only measured
assert_kernel_only pythagoras
assert_kernel_only minimum
assert_kernel_only unique
assert_kernel_only closest
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
