import TetraStereo.Combinatorics.UniversalBinaryTetra

/-!
# Ideal tetrahedral bends reach a right angle before reconstruction fails

An ideal incident pair suffices for the strict angle threshold. At a
four-neighbor center the larger order threshold is included, giving a
nonempty interval where angles may cease to be obtuse but every generic
height order remains regular for every allowed perturbation.
-/
namespace TetraStereo.Combinatorics.Universal.Binary.Tetra
open HexagonStrip Packing
open scoped InnerProductSpace
noncomputable section

def angleRadius : ℝ := (3 - 2 * Real.sqrt 2) / Real.sqrt 3

theorem angle_lt_sixth : angleRadius < 1/6 := by
  have a : (7:ℝ)/5 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have b : (5:ℝ)/3 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  rw [angleRadius, div_lt_iff₀ (by positivity : 0 < Real.sqrt 3)]
  linarith only [a,b]

private theorem equal_lengths (u v : V) (a : ‖u‖ = 1) (b : ‖v‖ = 1)
    (d : ⟪u,v⟫_ℝ = -1/3) :
    ‖u+v‖ = 2/Real.sqrt 3 ∧ ‖u-v‖ = 2*Real.sqrt 2/Real.sqrt 3 := by
  have x := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have y := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 2/Real.sqrt 3)).mp
    rw [norm_add_sq_real,a,b,d,div_pow,y]
    norm_num
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 2*Real.sqrt 2/Real.sqrt 3)).mp
  rw [norm_sub_sq_real,a,b,d,div_pow,mul_pow,x,y]
  norm_num

private theorem critical :
    2/Real.sqrt 3 + angleRadius*rate = 2*Real.sqrt 2/Real.sqrt 3 := by
  unfold angleRadius rate
  have p : 0 < Real.sqrt 3 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

variable {I : Type} {G : Net I} {p : I → V} {r : ℝ}

def Fork (G : Net I) := ∃ i j k, G.edge i j ∧ G.edge i k ∧ j ≠ k

theorem Four.fork (f : Four G) : Fork G := by
  obtain ⟨i,k,a,_,_,ek,ea,_,_,ne,_⟩ := f
  exact ⟨i,k,a,ek,ea,ne⟩

theorem Ideal.local_gap (t : Ideal G p) {i j k : I} (a : G.edge i j) (b : G.edge i k)
    (ne : j ≠ k) :
    ‖(p j-p i)+(p k-p i)‖ + r*rate < ‖p j-p k‖ ↔ r < angleRadius := by
  obtain ⟨s,d⟩ := equal_lengths _ _ (t.unit i j a) (t.unit i k b) (t.dot i j k a b ne)
  rw [sub_sub_sub_cancel_right] at d
  rw [s,d,← critical,add_lt_add_iff_left,mul_lt_mul_iff_left₀ rate_pos]

theorem Ideal.angle_iff (t : Ideal G p) (f : Fork G)
    (c : ∀ i j, i ≠ j → 1/3 < ‖p i-p j‖) (hr : 0 ≤ r) :
    Robust G p r ↔ r < angleRadius := by
  have eq : EqualArms G p := fun i j k a b _ => (t.unit _ _ a).trans (t.unit _ _ b).symm
  rw [Binary.robust_iff hr eq]
  constructor
  · obtain ⟨i,j,k,a,b,ne⟩ := f
    exact fun h => (t.local_gap a b ne).mp (h.2 i j k a b ne)
  intro small
  refine ⟨fun i j ne => ?_, fun _ _ _ a b ne => (t.local_gap a b ne).mpr small⟩
  linarith only [c i j ne,small,angle_lt_sixth]

theorem Ideal.window [Fintype I] [DecidableRel G.edge] (t : Ideal G p) (f : Four G)
    (c : ∀ i j, i ≠ j → 1/3 < ‖p i-p j‖) (hr : 0 ≤ r) :
    (¬ Robust G p r ∧ Radius.Preserves G.EveryHeight p r) ↔
      angleRadius ≤ r ∧ r ≤ 1/6 := by
  rw [t.angle_iff f.fork c hr, t.orders_iff f c hr, not_lt]

assert_kernel_only angle_lt_sixth
assert_kernel_only Four.fork
assert_kernel_only Ideal.local_gap
assert_kernel_only Ideal.angle_iff
assert_kernel_only Ideal.window
end
end TetraStereo.Combinatorics.Universal.Binary.Tetra
