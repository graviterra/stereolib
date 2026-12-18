import TetraStereo.Combinatorics.UniversalMolClarTorusNecessary
import TetraStereo.Combinatorics.UniversalMolClarTorusRows

/-! # The exact extreme-rank spectrum of the physical diagonal fiber

Every positive rank r with r² at most the number of nonzero code
weights occurs. This realizes the classical complex correlation-matrix
rank spectrum inside physical singlet states with a fixed Z table.
The extreme points of rank at least two cannot be mixtures of pure
solutions to this table.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (positive_factor density_apply)
open scoped Matrix ComplexOrder
variable {h r : ℕ} {w : Label h → ℂ}

theorem assign_probes (p : 0 < r) (b : r^2 ≤ count w) :
    ∃ f : Label h → Fin r × Fin r, ∀ i j, ∃ s, w s ≠ 0 ∧ f s = (i,j) := by
  obtain ⟨e⟩ : Nonempty ((Fin r × Fin r) ↪ Active w) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [sq] using b
  let g := fun t => (e t).val
  have i : Function.Injective g := fun _ _ eq => e.injective (Subtype.ext eq)
  letI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp p
  exact ⟨Function.invFun g,fun j k =>
    ⟨g (j,k),(e (j,k)).property,Function.leftInverse_invFun i (j,k)⟩⟩

def probeRows (w : Label h → ℂ) (f : Label h → Fin r × Fin r) : Rows h r :=
  Matrix.of fun s => w s • probe (f s).1 (f s).2

theorem probe_eval (f : Label h → Fin r × Fin r) (M : Square r) (s : Label h) :
    sample (probeRows w f) M s =
      (Complex.normSq (w s) : ℂ) * rowForm (probe (f s).1 (f s).2) M :=
  (sample_row _ _ _).trans (row_scale _ _ _)

theorem probe_body (f : Label h → Fin r × Fin r) :
    probeRows w f * (probeRows w f)ᴴ ∈ body w := by
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose _,fun s => ?_⟩
  have e := probe_eval (w := w) f 1 s
  rwa [sample_apply,Matrix.mul_one,probes_unit,mul_one,← diag_entry] at e

variable {f : Label h → Fin r × Fin r}

theorem probe_rank (all : ∀ i j, ∃ s, w s ≠ 0 ∧ f s = (i,j)) : (probeRows w f).rank = r := by
  have inj : Function.Injective (probeRows w f).mulVecLin := by
    intro a b m
    funext i
    obtain ⟨s,n,e⟩ := all i i
    have k := congrFun m s
    simp [Matrix.mulVec,dotProduct,probeRows,e,probe,
      singleRow,mul_ite,ite_mul] at k
    exact k.resolve_right n
  rw [Matrix.rank,LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]

theorem probe_injective (all : ∀ i j, ∃ s, w s ≠ 0 ∧ f s = (i,j)) :
    Function.Injective (sample (probeRows w f)) := by
  intro A B e
  apply sub_eq_zero.mp
  apply probes_separate
  intro i j
  obtain ⟨s,n,g⟩ := all i j
  have t := congrFun (show sample (probeRows w f) (A-B) = 0 by rw [map_sub,e,sub_self]) s
  rw [probe_eval,g,Pi.zero_apply] at t
  exact (mul_eq_zero.mp t).resolve_left (by simpa [Complex.normSq_eq_zero] using n)

theorem extreme_exists (p : 0 < r) (b : r^2 ≤ count w) :
    ∃ M ∈ (mixed w).extremePoints ℝ, M.rank = r := by
  obtain ⟨g,a⟩ := assign_probes p b
  have k := probe_rank a
  have m := extreme_of_sample (probe_body g) k (probe_injective a)
  exact ⟨_,(extreme_iff _).mpr m,by rw [embed_rank,Matrix.rank_self_mul_conjTranspose,k]⟩

theorem extreme_spectrum (p : 0 < r) :
    (∃ M ∈ (mixed w).extremePoints ℝ, M.rank = r) ↔ r^2 ≤ count w := by
  refine ⟨?_,extreme_exists p⟩
  rintro ⟨M,m,rfl⟩
  exact extreme_rank m

theorem uniform_extreme (h r : ℕ) (p : 0 < r) :
    (∃ M ∈ (mixed (flat h)).extremePoints ℝ, M.rank = r) ↔ r^2 ≤ 2^h := by
  rw [extreme_spectrum p,count_flat]

theorem genuinely_mixed (p : 1 < r) (b : r^2 ≤ count w) :
    ∃ M ∈ (mixed w).extremePoints ℝ, M.rank = r ∧ M ∉ convexHull ℝ (pureSet w) := by
  obtain ⟨M,m,e⟩ := extreme_exists (by omega : 0 < r) b
  exact ⟨M,m,e,rank_gap m (by rwa [e])⟩

theorem uniform_gap (h : ℕ) (b : 2 ≤ h) :
    ∃ M ∈ (mixed (flat h)).extremePoints ℝ, M.rank = 2 ∧
      M ∉ convexHull ℝ (pureSet (flat h)) := by
  apply genuinely_mixed (by decide)
  rw [count_flat]
  exact Nat.pow_le_pow_right (by decide) b

assert_kernel_only extreme_spectrum
assert_kernel_only uniform_extreme
assert_kernel_only genuinely_mixed
assert_kernel_only uniform_gap
end
end TetraStereo.Clar.Torus
