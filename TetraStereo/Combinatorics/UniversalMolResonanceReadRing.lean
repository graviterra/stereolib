import Mathlib.Logic.Equiv.Fin.Rotate
import TetraStereo.Combinatorics.UniversalMolResonanceReadSpin

/-!
# Visibility on alternating rings

The local two-partner test always works for genuine real superpositions.
For the equal positive sum, every bounded diagonal observation has an
explicit ceiling against the equal statistical mixture. The indicator
of shared support attains the ceiling.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin

open Equiv Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem local_signal (P Q : Perm I) (i : I) (h : P i ≠ Q i) {x y : ℝ}
    (nz : x ≠ 0 ∨ y ≠ 0) (p : ℝ) :
    let s := overlap P Q
    let f := panel P Q i
    (read s (f false) x y + read s (f true) x y) -
      (mix (f false) p + mix (f true) p) = s*x*y / mass s x y := by
  obtain ⟨pos,le⟩ := overlap_bounds P Q i h
  have hs : |overlap P Q| < 1 := by rw [abs_of_pos pos]; linarith
  have nn := (mass_pos hs nz).ne'
  dsimp only
  rw [(panel_eq P Q i h).1,(panel_eq P Q i h).2]
  dsimp only [read,mix]
  field_simp
  unfold mass
  ring

/-- For n+1 singlet pairs on one alternating ring, there is one
component, with two compatible full spin strings. -/
theorem ring_overlap (n : ℕ) :
    overlap 1 (finRotate (n+1)) = 1 / (2:ℝ)^n := by
  let f := Quot.mk (link (1 : Perm (Fin (n+1))) (finRotate (n+1)))
  have eq (i : Fin (n+1)) : f i = f 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have step : f j.castSucc = f j.succ := by
        apply Quot.sound
        exact ⟨j.castSucc,rfl,(finRotate_of_lt j.isLt).symm⟩
      exact step.symm.trans ih
  have card : Nat.card (Quot (link 1 (finRotate (n+1)))) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    exact ⟨f 0,fun q => Quot.inductionOn q eq⟩
  rw [overlap_components,card,Nat.card_fin,pow_one,pow_succ]
  field_simp

/-- Every even ring of size 2(n+2), at the equal positive sum. -/
theorem ring_signal (n : ℕ) (p : ℝ) :
    let Q := finRotate (n+2)
    let s := overlap 1 Q
    let f := panel 1 Q 0
    (read s (f false) 1 1 + read s (f true) 1 1) -
      (mix (f false) p + mix (f true) p) = 1 / (2*(2^(n+1)+1)) := by
  have h : (1 : Perm (Fin (n+2))) 0 ≠ finRotate (n+2) 0 := by
    change (0 : Fin (n+2)) ≠ _
    rw [finRotate_apply_zero]
    exact zero_ne_one
  dsimp only
  rw [local_signal 1 _ 0 h (Or.inl one_ne_zero),ring_overlap (n+1),mass]
  field_simp
  ring

theorem six_sites :
    let Q := finRotate 3
    let s := overlap 1 Q
    let f := panel 1 Q 0
    s = 1/4 ∧ read s (f false) 1 1 = 4/5 ∧ read s (f true) 1 1 = 4/5 ∧
      ∀ p, mix (f false) p + mix (f true) p = 3/2 := by
  dsimp only
  have h : (1 : Perm (Fin 3)) 0 ≠ finRotate 3 0 := by decide
  rw [(panel_eq _ _ 0 h).1,(panel_eq _ _ 0 h).2,ring_overlap 2]
  norm_num [read,mass,mix]
  intro p
  ring

def diagonal (P Q : Perm I) (g : (I → Bool) → (I → Bool) → ℝ) : Probe ℝ :=
  ⟨entry P P g, entry P Q g, entry Q Q g⟩

private theorem shared (P Q : Perm I) (g : (I → Bool) → (I → Bool) → ℝ)
    (hg : ∀ z w, 0 ≤ g z w) : 0 ≤ entry P Q g ∧ entry P Q g ≤ entry P P g := by
  rw [entry_eq,entry_eq]
  constructor
  · apply div_nonneg _ (by positivity)
    exact sum_nonneg fun z _ => by split <;> simp [hg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum (fun z _ => ?_)
  simp only [if_true]
  split <;> simp [hg]

private theorem shared_upper (P Q : Perm I) (g : (I → Bool) → (I → Bool) → ℝ)
    (hg : ∀ z w, g z w ≤ 1) :
    entry P Q g ≤ overlap P Q ∧ entry P P g ≤ entry P Q g + 1 - overlap P Q := by
  have comp (A B : Perm I) :
      entry A B (fun z w => 1 - g z w) = overlap A B - entry A B g := by
    simp only [entry, overlap, mul_sub,sum_sub_distrib,sub_div]
  have b := shared P Q (fun z w => 1 - g z w) (fun z w => sub_nonneg.mpr (hg z w))
  rw [comp,comp,overlap_self] at b
  constructor <;> linarith [b.1,b.2]

/-- Sharp for all bounded diagonal tests against the equal mixture.
The test may depend on the full spin string. -/
theorem diagonal_ceiling (P Q : Perm I) (g : (I → Bool) → (I → Bool) → ℝ)
    (lo : ∀ z w, 0 ≤ g z w) (hi : ∀ z w, g z w ≤ 1) :
    let s := overlap P Q
    let q := diagonal P Q g
    |read s q 1 1 - mix q (1/2)| ≤ s*(1-s)/(1+s) := by
  have pos : 0 < overlap P Q := by rw [overlap_components]; positivity
  have upper : overlap P Q ≤ 1 := by
    have h := (shared P Q (fun _ _ => 1) (fun _ _ => zero_le_one)).2
    change overlap P Q ≤ overlap P P at h
    rwa [overlap_self] at h
  obtain ⟨b0,ba⟩ := shared P Q g lo
  obtain ⟨bs,ab⟩ := shared_upper P Q g hi
  have bd := (shared Q P g lo).2
  have db := (shared_upper Q P g hi).2
  have e : overlap Q P = overlap P Q := entry_comm Q P _
  rw [entry_comm Q P] at bd
  rw [entry_comm Q P,e] at db
  dsimp only [diagonal,read,mix]
  rw [show mass (overlap P Q) 1 1 = 2*(1+overlap P Q) by unfold mass; ring, abs_le]
  constructor
  · field_simp
    linarith only [mul_le_mul_of_nonneg_left ab pos.le,
      mul_le_mul_of_nonneg_left db pos.le,mul_nonneg b0 (sub_nonneg.mpr upper)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ba pos.le,
    mul_le_mul_of_nonneg_left bd pos.le,mul_le_mul_of_nonneg_right bs (sub_nonneg.mpr upper)]

def both (P Q : Perm I) (z w : I → Bool) : ℝ :=
  if w = z ∘ P ∧ w = z ∘ Q then 1 else 0

theorem diagonal_attained (P Q : Perm I) :
    let s := overlap P Q
    let q := diagonal P Q (both P Q)
    read s q 1 1 - mix q (1/2) = s*(1-s)/(1+s) := by
  have e : diagonal P Q (both P Q) = ⟨overlap P Q,overlap P Q,overlap P Q⟩ := by
    unfold diagonal overlap
    simp only [entry_eq, both, true_and, and_true, if_true]
    congr 2 <;> apply sum_congr rfl <;> intro z _ <;> simp [eq_comm]
  have pos : 0 < overlap P Q := by rw [overlap_components]; positivity
  dsimp only
  rw [e]
  dsimp only [read,mix,mass]
  field_simp
  ring

assert_kernel_only local_signal
assert_kernel_only ring_overlap
assert_kernel_only ring_signal
assert_kernel_only six_sites
assert_kernel_only diagonal_ceiling
assert_kernel_only diagonal_attained
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin
