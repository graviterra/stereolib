import TetraStereo.Combinatorics.UniversalNoiseInverseUnique
import TetraStereo.Combinatorics.UniversalNoiseHexClearance

/-! # The longest observed chord selects a reliable orientation test

Take four consecutive sites between its endpoints. The signed volume
is never zero on a nonconstant profile. Any choice in a tie works
provided the same labelled quartet is used for both realizations.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip Set
noncomputable section

open HexagonCage UniversalStereo
open scoped InnerProductSpace
variable {q : ℝ} {p p' : Fin 6 → V}

theorem quartet (A B C D : V)
    (ab : ‖A-B‖^2 = 1) (bc : ‖B-C‖^2 = 1) (cd : ‖C-D‖^2 = 1)
    (ac : ‖A-C‖^2 = q) (bd : ‖B-D‖^2 = q) :
    4 * det (B-A) (C-A) (D-A) ^ 2 = (‖A-D‖^2-(q-1)^2)*(1+2*q-‖A-D‖^2) := by
  have dot (X Y : V) : ⟪X-A,Y-A⟫_ℝ = (‖A-X‖^2+‖A-Y‖^2-‖X-Y‖^2)/2 := by
    rw [norm_sub_rev A X,norm_sub_rev A Y]
    have h := norm_sub_sq_real (X-A) (Y-A)
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h]
  rw [sq (det _ _ _),HexagonOrbit.mixed_gram]
  simp only [dot,sub_self,norm_zero,norm_sub_rev C B,norm_sub_rev D C,
    norm_sub_rev D B,ab,bc,cd,ac,bd]
  ring

def base (i : Fin 3) : Fin 6 := ⟨i.val,by omega⟩
def turn (p : Fin 6 → V) (i : Fin 3) :=
  volumeAt (base i) p (base i+1) (base i+2) (base i+3)

theorem obs_base (p : Fin 6 → V) (i : Fin 3) :
    ‖p (base i)-p (base i+3)‖^2 = obs p i := by fin_cases i <;> rfl

theorem Cycle.turn_sq (h : Cycle q p) (i : Fin 3) :
    4*turn p i^2 = (obs p i-(q-1)^2)*(1+2*q-obs p i) := by
  rw [← obs_base]
  refine quartet _ _ _ _ (h (base i)).1 ?_ ?_ (h (base i)).2 ?_
  · rw [← show (1 : Fin 6)+1 = 2 by decide,← add_assoc]
    exact (h _).1
  · rw [← show (2 : Fin 6)+1 = 3 by decide,← add_assoc]
    exact (h _).1
  rw [← show (1 : Fin 6)+2 = 3 by decide,← add_assoc]
  exact (h _).2

private theorem cap {a b c : ℝ} (lo : 1 < q) (ab : 0 ≤ a+b) (ca : 0 ≤ c+a)
    (hb : b < 2*q) (hc : c < 2*q) (e : a*b+b*c+c*a = 0) : -q < a := by
  by_contra! bad
  have bp : 0 < b := by linarith
  have cp : 0 < c := by linarith
  linarith only [e,mul_pos bp (sub_pos.mpr hc),mul_pos cp (sub_pos.mpr hb),
    mul_nonpos_of_nonpos_of_nonneg (show a+q ≤ 0 by linarith) (add_pos bp cp).le]

theorem Cycle.chord_upper (h : Cycle q p) (lo : 1 < q) (i : Fin 3) :
    obs p i < 1+2*q := by
  by_cases e : obs p = center q
  · rw [e,center]; linarith
  obtain ⟨ab,bc,ca,line,_⟩ := gap_rules lo (v:=obs p) ⟨e,p,h,rfl⟩
  have lt (j : Fin 3) : deficit q (obs p) j < 2*q := by
    unfold deficit
    rw [← obs_base]
    linarith only [lo,sq_nonneg ‖p (base j)-p (base j+3)‖]
  have g : -q < deficit q (obs p) i := by
    fin_cases i
    · exact cap lo ab ca (lt 1) (lt 2) line
    · exact cap (a:=deficit q (obs p) 1) lo bc ab (lt 2) (lt 0) (by linarith only [line])
    exact cap (a:=deficit q (obs p) 2) lo ca bc (lt 0) (lt 1) (by linarith only [line])
  unfold deficit at g
  linarith only [g]

theorem Cycle.turn_nonzero (h : Cycle q p) (lo : 1 < q) (ne : ¬ ∀ j, obs p j = obs p 0)
    {i : Fin 3} (top : ∀ j, obs p j ≤ obs p i) : turn p i ≠ 0 := by
  have bot (j : Fin 3) : (q-1)^2 ≤ obs p j := by rw [← obs_base]; exact h.chord _
  have low : (q-1)^2 < obs p i := by
    by_contra! bad
    exact ne (fun j => le_antisymm ((top j).trans (bad.trans (bot 0)))
      ((top 0).trans (bad.trans (bot j))))
  have eq := h.turn_sq i
  intro zero
  rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at eq
  exact (mul_pos (sub_pos.mpr low) (sub_pos.mpr (h.chord_upper lo i))).ne eq

theorem Cycle.orientation (h : Cycle q p) (g : Cycle q p') (lo : 1 < q)
    (eq : obs p = obs p') (ne : ¬ ∀ j, obs p j = obs p 0)
    {i : Fin 3} (top : ∀ j, obs p j ≤ obs p i) :
    Proper p p' ↔ decide (0 < turn p i) = decide (0 < turn p' i) :=
  h.proper_iff_sign g eq (h.turn_nonzero lo ne top)

assert_kernel_only quartet
assert_kernel_only obs_base
assert_kernel_only Cycle.turn_sq
assert_kernel_only Cycle.chord_upper
assert_kernel_only Cycle.turn_nonzero
assert_kernel_only Cycle.orientation
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
