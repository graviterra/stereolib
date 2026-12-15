import TetraStereo.Combinatorics.UniversalNoiseInverseUnique

/-! # One extra measurement stabilizes the angle

The level reconstructed from three opposite squared lengths is monotone,
translation equivariant and nonexpansive for arbitrary real inputs. This
gives sharp angle bounds with a known squared bond length, even exactly
at a constant profile where the free inverse loses identifiability.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
open HexagonStrip Set
noncomputable section
variable {a b c s q t u p : ℝ}

theorem level_mono_first (le : a ≤ p) : level a b c ≤ level p b c := by
  have pos : 0 ≤ spread p b c := Real.sqrt_nonneg _
  have bound : b+c-2*p ≤ 2*spread p b c := by
    by_contra! bad
    have h := mul_pos (sub_pos.mpr bad) (show 0 < b+c-2*p+2*spread p b c by linarith)
    linarith only [h,spread_sq p b c,sq_nonneg (b-c)]
  have e : spread a b c ≤ spread p b c + (p-a) := by
    by_contra! h
    have t := mul_pos (sub_pos.mpr h)
      (show 0 < spread a b c + (spread p b c + (p-a)) by linarith only [h,pos,le])
    linarith only [t,spread_sq a b c,spread_sq p b c,
      mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr bound)]
  unfold level
  linarith only [e]

theorem cycle_level (a b c : ℝ) : level a b c = level b c a := by
  have e : spread a b c = spread b c a := by unfold spread; congr 1; ring
  unfold level
  rw [e]
  ring

def D (v : Reading) := level (v 0) (v 1) (v 2)

theorem translated {v w : Reading} {r : ℝ} (e : ∀ i, v i ≤ w i+r) :
    D v ≤ D w+r := by
  unfold D
  calc
    _ ≤ level (w 0+r) (v 1) (v 2) := level_mono_first (e 0)
    _ = _ := cycle_level _ _ _
    _ ≤ level (w 1+r) (v 2) (w 0+r) := level_mono_first (e 1)
    _ = _ := cycle_level _ _ _
    _ ≤ level (w 2+r) (w 0+r) (w 1+r) := level_mono_first (e 2)
    _ = _ := cycle_level _ _ _
    _ = _ := by simp only [level,spread,add_sub_add_right_eq_sub]; ring

theorem nonexpansive {v w : Reading} {r : ℝ} (e : ∀ i, |v i-w i| ≤ r) :
    |D v-D w| ≤ r := by
  have h := translated (v:=v) (w:=w) (r:=r) (fun i => by linarith only [(abs_le.mp (e i)).2])
  have g := translated (v:=w) (w:=v) (r:=r) (fun i => by linarith only [(abs_le.mp (e i)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def recover (s : ℝ) (v : Reading) := D v/s - 1

theorem stable {v w : Reading} {r : ℝ} (h : FitsRing v s q) (e : ∀ i, |w i-v i| ≤ r) :
    |recover s w-q| ≤ r/s := by
  have g : D v = s*(q+1) := (law h).1
  rw [show recover s w - q = (D w-D v)/s by
    unfold recover; rw [g,sub_div,mul_div_cancel_left₀ _ h.1.ne']; ring,
    abs_div,abs_of_pos h.1]
  exact div_le_div_of_nonneg_right (nonexpansive e) h.1.le

theorem stable_sharp (hs : 0 < s) (lo : 1 < q) (hi : q ≤ 3) {r : ℝ} (hr : 0 ≤ r) :
    ∃ v w, FitsRing v s q ∧ (∀ i, |w i-v i| ≤ r) ∧ |recover s w-q| = r/s := by
  refine ⟨fun _ => s*(q+1),fun _ => s*(q+1)+r,
    (constant_iff _).mpr ⟨hs,lo,hi,rfl⟩,fun i => by simp [abs_of_nonneg hr],?_⟩
  have val (x : ℝ) : D (fun _ => x) = x := by simp [D,level,spread]; ring
  unfold recover
  rw [val,add_div,mul_div_cancel_left₀ _ hs.ne',
    show q+1+r/s-1-q = r/s by ring,abs_of_nonneg (div_nonneg hr hs.le)]

theorem calibrated_unique {v : Reading} (h : FitsRing v s q) (g : FitsRing v s u) : q = u :=
  add_right_cancel (mul_left_cancel₀ h.1.ne' ((law h).1.symm.trans (law g).1))

assert_kernel_only level_mono_first
assert_kernel_only cycle_level
assert_kernel_only translated
assert_kernel_only nonexpansive
assert_kernel_only stable
assert_kernel_only stable_sharp
assert_kernel_only calibrated_unique
end
end TetraStereo.Combinatorics.Universal.Noise.Hex.Inverse
