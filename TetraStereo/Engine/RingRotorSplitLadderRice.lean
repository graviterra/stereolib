import TetraStereo.Engine.RingRotorSplitLadderZeros

/-! # Rice identity for the velocity estimator computed from the finite record
The same innovation sequence is used at every amplitude. Zeros are counted
as distinct points in the open interval, with no cap on multiplicity of the set. -/
set_option autoImplicit false
noncomputable section
open Real MeasureTheory ProbabilityTheory
namespace TetraStereo.Engine.RingSaddle.Vary
open Inverse (Pair record record_regular)
open Launch (Bath bath join normal β k z w first second sensitivity gaussian_combine pair_law
  join_meas rest rest_meas)
open Spectral

open Inverse (segment segment_record)
open Profile.Block
open Launch.FiniteShift (standard)
local instance : MeasurableSpace C(ℝ,ℝ) := borel _
local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def fitted (xs : List Pair) (t : ℝ) (y : Launch.Record) :=
  score (noise t) xs y / record xs (noise t)

def deviation (xs : List Pair) (d : ℝ) (ω : Bath) (t : ℝ) :=
  fitted xs t (read (noise t) xs d ω) - d

theorem normalized_eq (xs : List Pair) (h : ∀ t, 0 < record xs (noise t))
    (d : ℝ) (ω : Bath) (t : ℝ) :
    √(record xs (noise t)) * deviation xs d ω t = normalized xs t ω := by
  rw [deviation,fitted,score_read (noise_pos t),normalized]
  have hp := h t
  have he := sqrt_pos.mpr hp
  field_simp
  linear_combination (linear (noise t) xs ω) * sq_sqrt hp.le

theorem hits_eq (xs : List Pair) (h : ∀ t, 0 < record xs (noise t))
    (d : ℝ) (ω : Bath) (l r : ℝ) :
    Mesh.roots (deviation xs d ω) l r = Mesh.roots (processPath xs h ω) l r := by
  have he (t) : processPath xs h ω t = 0 ↔ deviation xs d ω t = 0 := by
    change normalized xs t ω = 0 ↔ _
    rw [← normalized_eq xs h d,mul_eq_zero,or_iff_right (sqrt_pos.mpr (h t)).ne']
  simp only [Mesh.roots,he]

theorem segment_size (P : ℕ → Pair) (i n : ℕ) : (segment P i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [Inverse.segment,List.length_cons,ih]

theorem fitted_rice {a l r : ℝ} {n : ℕ} (ha : 0 < a) (S : ℕ → ℝ) (hn : 0 < n)
    (d : ℝ) (hl : l < r) :
    (∫⁻ ω, Mesh.roots (deviation (segment (clock ha S) 0 n) d ω) l r ∂bath n) =
      ENNReal.ofReal (∫ t in l..r, angular (tail ha S 0 (some n)) t) := by
  let xs := segment (clock ha S) 0 n
  obtain ⟨E,he⟩ := Ladder.spectrum ha S hn
  have hi (t) : E.info t = record xs (noise t) := by
    simp only [xs,segment_record,noise,he,tail,Nat.sub_zero]
  have hp (t) : 0 < record xs (noise t) := (E.info_pos t).trans_eq (hi t)
  let F := fun g : C(ℝ,ℝ) => Mesh.roots g l r
  have H := congrArg (fun μ => ∫⁻ g, F g ∂μ) (common_path E xs hp hi)
  dsimp only at H
  rw [lintegral_map (Mesh.roots_measurable l r) (process_meas ..),
    lintegral_map (Mesh.roots_measurable l r) (spectral_meas E),
    show xs.length = n from segment_size ..] at H
  rw [← Wiener.angular_mean E he hl]
  refine Eq.trans ?_ H
  exact lintegral_congr fun ω => hits_eq xs hp d ω l r

assert_kernel_only fitted_rice
end TetraStereo.Engine.RingSaddle.Vary
