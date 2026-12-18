import TetraStereo.Combinatorics.UniversalMolClarTorusDisk

/-! # The full one-block mixed fiber is a closed disk

The off-diagonal entry of the positive coefficient matrix is an exact
disk coordinate. The ordinary unit-weight example has radius one half.
The original circle experiment gives radius sqrt(120)/23.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density)
open scoped Matrix ComplexOrder
variable {p q : ℝ} {A : Ens (Label 1) 1}

def coherence (p q : ℝ) := {z : ℂ | Complex.normSq z ≤ p*q}
def diskMap (p q : ℝ) (z : ℂ) := embed 1 (block p q z)

theorem disk_closed {r : ℝ} (m : 0 ≤ r) (e : r^2 = p*q) :
    coherence p q = Metric.closedBall (0:ℂ) r := by
  ext z
  simp only [coherence,Set.mem_setOf_eq,Metric.mem_closedBall,dist_zero_right,
    ← Complex.sq_norm,← e]
  exact sq_le_sq₀ (norm_nonneg z) m

theorem disk_block (a : 0 < p)
    (d : ∀ s : Label 1, diagonal A s = if s 0 then (q : ℂ) else (p : ℂ)) :
    Set.BijOn (block p q) (coherence p q) (fixedDiag (diagonal A)) := by
  refine ⟨fun z t => ⟨(block_positive a).mpr t,fun s => (block_diag _ _ _ _).trans (d s).symm⟩,
    ?_,?_⟩
  · intro u _ v _ e
    exact Matrix.ext_iff.mpr e (origin 1) last
  rintro M ⟨t,b⟩
  have e := block_of_diagonal t (fun s => (b s).trans (d s))
  exact ⟨_,(block_positive a).mp (e ▸ t),e.symm⟩

theorem disk_bij (a : 0 < p)
    (d : ∀ s : Label 1, diagonal A s = if s 0 then (q : ℂ) else (p : ℂ)) :
    Set.BijOn (diskMap p q) (coherence p q) (mixedSet A) :=
  (embed_onto A).comp (disk_block a d)

theorem disk_continuous (p q : ℝ) : Continuous (diskMap p q) := by
  apply (embed 1).continuous_of_finiteDimensional.comp
  apply continuous_matrix
  intro s t
  simp only [block,Matrix.of_apply]
  cases s 0 <;> cases t 0 <;> simp <;> fun_prop

def diskHomeo (a : 0 < p) {r : ℝ} (m : 0 ≤ r) (e : r^2 = p*q)
    (d : ∀ s : Label 1, diagonal A s = if s 0 then (q : ℂ) else (p : ℂ)) :
    Metric.closedBall (0 : ℂ) r ≃ₜ mixedSet A := by
  have b := disk_bij a d
  rw [disk_closed m e] at b
  let v := Set.BijOn.equiv (diskMap p q) b
  apply Continuous.homeoOfEquivCompactToT2 (f := v)
  exact ((disk_continuous p q).comp continuous_subtype_val).subtype_mk _

def singleDisk :
    Metric.closedBall (0 : ℂ) (Real.sqrt 120 / 23) ≃ₜ mixedSet (vector oneWeight) := by
  apply diskHomeo (p := 8/23) (q := 15/23) (by norm_num) (by positivity)
  · rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  intro s
  rw [single_diagonal]
  split <;> norm_num

def uniformDisk :
    Metric.closedBall (0 : ℂ) (1/2) ≃ₜ mixedSet (vector (flat 1)) := by
  apply diskHomeo (p := 1/2) (q := 1/2) (by norm_num) (by norm_num) (by norm_num)
  intro s
  rw [flat_diagonal]
  norm_num [share]

assert_kernel_only disk_bij
assert_kernel_only diskHomeo
assert_kernel_only singleDisk
assert_kernel_only uniformDisk
end
end TetraStereo.Clar.Torus
