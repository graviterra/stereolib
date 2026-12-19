import TetraStereo.Combinatorics.UniversalRingBoundaryCounter
import TetraStereo.Combinatorics.UniversalFlipMinor
import TetraStereo.Combinatorics.UniversalRingBoundaryRotation

/-!
# All individual frontier tests can pass on a ring with no reversal

The squared edges are 104,102,103,103, with both squared diagonals 180.
The half-turn sum registers at index one and the half-turn difference
at zero. Every Fourier frequency therefore admits an index common to
all channels at that frequency. No single index reverses the whole pose.
-/
noncomputable section
namespace TetraStereo.Combinatorics.RingBoundary.Harmonic.Witness
open Universal Universal.Flip UniversalStereo.Shape Universal.Choice.Orbit
open Scan ZMod

def report : Counter.Report := ![104,102,103,103,180,180]

theorem embedded :
    ∃ p : Pose, Counter.read p = report ∧ orient p ≠ 0 ∧ FlipPlane.Embedded p := by
  have clean : Clean (Counter.table report) := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    intro i
    fin_cases i <;> rfl
  have pd : PD (Counter.table report) := by
    rw [pd_iff clean, pos_iff _ (herm clean)]
    simp [Matrix.det_fin_three, gramOf, Counter.table, report]
    norm_num
  obtain ⟨p,hp⟩ := interior_subset ((Counter.interior_iff _).mpr pd)
  refine ⟨p,hp,?_,Counter.window_embedded ?_⟩
  · rwa [← lengths_pd, ← Counter.table_read, hp]
  · rw [hp]
    simp [Counter.window, report]
    norm_num

abbrev Site := ZMod 4

def sweep : Sweep 4 Site where
  step := Equiv.addLeft
  zero := fun i => zero_add i
  add := fun a b i => add_assoc a b i
  base := Equiv.neg _

theorem act (k i : Site) : candidate sweep k i = k-i := by
  change -(-k+i) = k-i
  abel

def labels : Marking Site where
  kind _ := 1
  bond i j := if i-j = 1 ∨ j-i = 1 then 1 else 0

def D : RingBoundary.Table Site :=
  fun ij => Counter.table report ij.1 ij.2

private def d : Site → Site → ℤ :=
  ![![0,104,180,103],![104,0,102,180],![180,102,0,103],![103,180,103,0]]

private theorem dne (i j : Site) : D (i,j) = (d i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [D,Counter.table,report,d]

theorem no_reversal (k : Site) : ¬ Preserved D (candidate sweep k) := by
  intro h
  have a := h 0 1
  have b := h 1 2
  rw [act, act] at a b
  rw [dne,dne,Int.cast_inj] at a b
  exact (by decide : ∀ u, d (u-0) (u-1) = d 0 1 → d (u-1) (u-2) = d 1 2 → False) k a b

def Part (k : Site) (s : ℝ) : Prop :=
  ∀ c i j, panel labels D c (k-i) (k-j) + s*panel labels D c (k-(2+i)) (k-(2+j)) =
    panel labels D c i j + s*panel labels D c (2+i) (2+j)

private theorem part {k : Site} {s : ℝ}
    (h : ∀ i j : Site, D (k-i,k-j) + s*D (k-(2+i),k-(2+j)) =
      D (i,j) + s*D (2+i,2+j)) : Part k s := by
  have bond (i j : Site) : labels.bond (k-i) (k-j) = labels.bond i j := by
    simp only [labels,show k-i-(k-j) = j-i by abel,show k-j-(k-i) = i-j by abel,or_comm]
  intro c i j
  fin_cases c
  · rfl
  · change (labels.bond (k-i) (k-j) : ℝ) + s * labels.bond (k-(2+i)) (k-(2+j)) =
      (labels.bond i j : ℝ) + s * labels.bond (2+i) (2+j)
    rw [bond,bond]
  · exact h i j

theorem even : Part 1 1 := by
  apply part
  intro i j
  simp only [dne, one_mul, ← Int.cast_add, Int.cast_inj]
  exact (by decide : ∀ i j, d (1-i) (1-j) + d (1-(2+i)) (1-(2+j)) =
    d i j + d (2+i) (2+j)) i j

theorem odd : Part 0 (-1) := by
  apply part
  intro i j
  simp only [dne, neg_one_mul, ← Int.cast_neg, ← Int.cast_add, Int.cast_inj]
  exact (by decide : ∀ i j, d (0-i) (0-j) + -d (0-(2+i)) (0-(2+j)) =
    d i j + -d (2+i) (2+j)) i j

def signal (r : Channel Site) (j : Site) :=
  pack (sample labels D sweep.step r j) (sample labels D (candidate sweep) r j)

private theorem projected {k : Site} {s : ℝ} (h : Part k s) (r : Channel Site) (j : Site) :
    rev k (signal r) j + s * rev k (signal r) (2+j) =
      signal r j + s * signal r (2+j) := by
  obtain ⟨c,i,l⟩ := r
  have first := h c (j+i) (j+l)
  have second := h c (j-i) (j-l)
  simp only [rev, signal, sample, act]
  change star (pack (panel labels D c (k-j+i) (k-j+l)) (panel labels D c (k-j-i) (k-j-l))) +
    (s : ℂ) * star (pack (panel labels D c (k-(2+j)+i) (k-(2+j)+l))
      (panel labels D c (k-(2+j)-i) (k-(2+j)-l))) =
    pack (panel labels D c (j+i) (j+l)) (panel labels D c (j-i) (j-l)) +
      (s : ℂ) * pack (panel labels D c (2+j+i) (2+j+l)) (panel labels D c (2+j-i) (2+j-l))
  simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc] at first second ⊢
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
    Complex.star_def, Complex.conj_re, Complex.conj_im, pack]
  constructor <;> linarith only [first, second]

private theorem project_dft (s : ℝ) (f : Site → ℂ) (l : Site) :
    dft (fun j => f j + (s : ℂ)*f (2+j)) l =
      (1 + (s : ℂ)*stdAddChar (2*l))*dft f l := by
  change dft (f + (s : ℂ) • (fun j : Site => f (2+j))) l = _
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    translated, add_mul, one_mul, mul_assoc]

def amplitude (r : Channel Site) (l : Site) := dft (signal r) l

theorem half_test (k : Fin 4) {s : ℝ} (h : Part (k.val : Site) s)
    (l : Site) (nz : 1 + (s : ℂ)*stdAddChar (2*l) ≠ 0) (r : Channel Site) :
    Fits (freq l) (amplitude r l) k.val := by
  change freq l ^ k.val * star (dft (signal r) l) = dft (signal r) l
  rw [← transform]
  apply mul_left_cancel₀ nz
  rw [← project_dft, ← project_dft, funext (projected h r)]

theorem separate (l : Site) :
    ∃ k : Fin 4, ∀ r, Fits (freq l) (amplitude r l) k.val := by
  by_cases h : 1 + (1 : ℂ)*stdAddChar (2*l) = 0
  · refine ⟨0, half_test 0 odd l ?_⟩
    rw [Complex.ofReal_neg, Complex.ofReal_one]
    rw [one_mul] at h
    have e := eq_neg_of_add_eq_zero_right h
    rw [e]
    norm_num
  exact ⟨1, half_test 1 even l (by rwa [Complex.ofReal_one])⟩

theorem witness :
    ∃ p : Pose, FlipPlane.Embedded p ∧ orient p ≠ 0 ∧
      (∀ r : Channel Site × Site, measure (orderOf (freq r.2))
        (mode (sample labels (RingBoundary.table p) sweep.step)
          (sample labels (RingBoundary.table p) (candidate sweep)) r) ∈
          frontier (Set.range (measure (orderOf (freq r.2))))) ∧
      ∀ P : Powers 4, ¬ passes sweep labels (RingBoundary.table p) P := by
  obtain ⟨p,hp,ho,he⟩ := embedded
  have eq : RingBoundary.table p = D := by
    funext ij
    change lengths p ij.1 ij.2 = Counter.table report ij.1 ij.2
    rw [← Counter.table_read,hp]
  refine ⟨p,he,ho,?_⟩
  rw [eq]
  constructor
  · rintro ⟨r,l⟩
    obtain ⟨k,hk⟩ := separate l
    exact (mode_iff (by decide : 0 < 4) (freq_pow l) _).mpr ⟨k,hk r⟩
  · intro P ok
    obtain ⟨k,_,pr⟩ := (passes_iff _ _ _ _).mp ok
    exact no_reversal k pr

assert_kernel_only half_test
assert_kernel_only separate
assert_kernel_only witness

assert_kernel_only embedded
assert_kernel_only no_reversal
assert_kernel_only even
assert_kernel_only odd

end TetraStereo.Combinatorics.RingBoundary.Harmonic.Witness

