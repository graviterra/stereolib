import TetraStereo.Combinatorics.UniversalAtlasBase
import TetraStereo.Combinatorics.UniversalAtlasGram

/-!
# Six-site realization for a complete squared-distance table

The anchor contributes one further label to the five needed for a
three-dimensional Gram matrix. The submitted data need not satisfy
symmetry, strict positivity, or even a zero diagonal in advance.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip
open scoped InnerProductSpace
variable {I : Type} {D : I → I → ℝ} {p : I → V} {xs : List I}

structure MetricData (D : I → I → ℝ) : Prop where
  sym : ∀ i j, D i j = D j i
  diag : ∀ i, D i i = 0
  pos : ∀ i j, i ≠ j → 0 < D i j

def MetricPose (D : I → I → ℝ) := ∃ p : I → V, (∀ i j, ‖p i-p j‖^2 = D i j) ∧
  Function.Injective p

noncomputable def anchored (D : I → I → ℝ) (o i j : I) :=
  (D i o + D j o - D i j)/2

theorem MetricData.sym_anchor (d : MetricData D) (o : I) :
    ∀ i j, anchored D o i j = anchored D o j i := by
  intro i j
  rw [anchored,anchored,d.sym i j,add_comm]

theorem TableOn.gram {o : I} (h : TableOn D p (o::xs)) :
    FitsGram (anchored D o) 3 xs := by
  refine ⟨fun i => p i - p o,fun i hi j hj => ?_⟩
  have a := List.mem_cons_of_mem o hi
  have b := List.mem_cons_of_mem o hj
  rw [anchored,← h _ a _ List.mem_cons_self,← h _ b _ List.mem_cons_self,← h i a j b]
  have e := norm_sub_sq_real (p i-p o) (p j-p o)
  rw [sub_sub_sub_cancel_right] at e
  linarith only [e]

theorem MetricData.restore {o : I} (d : MetricData D) (full : ∀ i, i ∈ xs)
    (g : FitsGram (anchored D o) 3 xs) : MetricPose D := by
  obtain ⟨v,hv⟩ := g
  have ip (i j) := hv i (full i) j (full j)
  have norm (i) : ‖v i‖^2 = D i o := by
    rw [← real_inner_self_eq_norm_sq,ip,anchored,d.diag]
    ring
  have eq (i j) : ‖v i-v j‖^2 = D i j := by
    rw [norm_sub_sq_real,norm,norm,ip,anchored]
    ring
  refine ⟨v,eq,fun i j e => ?_⟩
  by_contra ne
  have h := d.pos i j ne
  rw [← eq,e] at h
  simp at h

theorem metric_iff (o : I) (full : ∀ i, i ∈ xs) :
    MetricPose D ↔ MetricData D ∧ FitsGram (anchored D o) 3 xs := by
  refine ⟨?_,fun h => h.1.restore full h.2⟩
  rintro ⟨v,dist,inj⟩
  have h : TableOn D v (o::xs) := fun i _ j _ => dist i j
  exact ⟨⟨fun i j => by rw [← dist,← dist,norm_sub_rev],
    fun i => by simp [← dist],fun i j ne => by
      rw [← dist]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))⟩,h.gram⟩

variable {cs : List (Constraint I)} {n : ℕ}

theorem AtMost.metricData (h : AtMost D cs n) (bound : 2 ≤ n) : MetricData D := by
  constructor
  · intro i j
    obtain ⟨v,eq,_⟩ := h [i,j] bound
    rw [← eq i (by simp) j (by simp),← eq j (by simp) i (by simp),norm_sub_rev]
  · intro i
    obtain ⟨v,eq,_⟩ := h [i,i] bound
    rw [← eq i (by simp) i (by simp)]
    simp
  intro i j ne
  obtain ⟨v,eq,inj,_⟩ := h [i,j] bound
  rw [← eq i (by simp) j (by simp)]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun e =>
    ne (inj (by simp) (by simp) e)))

theorem menger (full : ∀ i, i ∈ xs) (h : AtMost D cs n) (bound : 6 ≤ n) :
    MetricPose D := by
  cases xs with
  | nil =>
    obtain ⟨v,d,t,_⟩ := h [] (Nat.zero_le _)
    exact ⟨v,fun i j => d i (full i) j (full j),fun i j => t (full i) (full j)⟩
  | cons o tail =>
    have d := h.metricData (by omega)
    apply d.restore (o := o) full
    apply local_gram 3 (d.sym_anchor o)
    intro ys len
    obtain ⟨_,table,_⟩ := h (o::ys) (by simp only [List.length_cons]; omega)
    exact table.gram

assert_kernel_only metric_iff
assert_kernel_only menger
end TetraStereo.Combinatorics.UniversalStereo.Atlas
