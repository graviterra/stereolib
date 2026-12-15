import TetraStereo.Combinatorics.HexagonRobust
import TetraStereo.Combinatorics.HexagonPerturbed
import TetraStereo.Combinatorics.HexagonEmbedded

/-!
# The obstruction persists for an open range of local metric data

The tolerance is on squared bond lengths and pairwise scalar products of
outgoing bonds. The two distant sites must approach to at most 3/4, so
even allowing nonbonded distances down to 4/5 cannot repair the word.
The opposite direction uses the exact, unit-separated constructions.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

/-- The actual allowed error of each local metric measurement is the square
of this positive number. -/
def radius (k : ℕ) : ℝ := 1/(12*(lengthFor k : ℝ)^2)

theorem radius_bounds (k : ℕ) : 0 < radius k ∧ radius k ≤ 1/1000 := by
  have hl : (264:ℝ) ≤ lengthFor k := by
    exact_mod_cast (show 264 ≤ lengthFor k by unfold lengthFor; omega)
  have hp : 0 < (lengthFor k : ℝ) := by linarith
  unfold radius
  refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr ?_⟩
  nlinarith only [hl]

/-- The full local measurement model, with a lower bound only for
nonbonded pairs and no imposed global plane or reference pose. -/
def Flexible (L : ℕ) (δ ρ : ℝ) (v : ℕ → Bool) : Prop :=
  ∃ A X B, Perturbed L A X B δ ∧ Embedded L A X B ∧
    (∀ i j : Site L, i ≠ j → ¬ Bond i j → ρ ≤ ‖site A X B i - site A X B j‖) ∧
    Matches L A X v

theorem forced_approach (k : ℕ) {A X B : ℕ → V} {δ : ℝ}
    (hd : 0 ≤ δ) (hr : δ ≤ radius k)
    (h : Perturbed (lengthFor k) A X B δ)
    (hw : Matches (lengthFor k) A X (prescription k)) :
    ‖A (122*(k+2)) - A (10*(k+2))‖ ≤ 3/4 :=
  robust k hd hr hw (h.approx.move hd (hr.trans (radius_bounds k).2))

private theorem bond_gap {L : ℕ} {i j : Site L} (h : Bond i j) :
    i.1.val ≤ j.1.val + 1 ∧ j.1.val ≤ i.1.val + 1 := by
  induction h with
  | ax | bx => exact ⟨by simp,by simp⟩
  | aa i j h | bb i j h =>
    change i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1
    omega
  | rev _ ih => exact ih.symm

theorem robust_obstruction (k : ℕ) {δ ρ : ℝ} (hd : 0 ≤ δ) (hr : δ ≤ radius k)
    (hlo : 3/4 < ρ) (hhi : ρ ≤ 1) :
    Passes (lengthFor k) k (Flexible (lengthFor k) δ ρ) (prescription k) ∧
      ¬ Flexible (lengthFor k) δ ρ (prescription k) := by
  constructor
  · intro S hS hs
    obtain ⟨v,⟨A,X,B,h,sep,hw⟩,he⟩ := passes_with_spacing k S hS hs
    exact ⟨v,⟨A,X,B,h.perturbed δ,h.embedding sep,
      fun _ _ hn _ => hhi.trans (h.all_separated sep hn),hw⟩,he⟩
  · rintro ⟨A,X,B,h,_,hsep,hw⟩
    let i : Site (lengthFor k) := (⟨122*(k+2),by unfold lengthFor; omega⟩,0)
    let j : Site (lengthFor k) := (⟨10*(k+2),by unfold lengthFor; omega⟩,0)
    have gap : j.1.val + 1 < i.1.val := by dsimp [i,j]; omega
    have ne : i ≠ j := by intro hij; rw [hij] at gap; omega
    have hm := hsep i j ne (fun hb => (not_le.mpr gap) (bond_gap hb).1)
    exact (not_le.mpr hlo) (hm.trans (forced_approach k hd hr h hw))

theorem unbounded_perturbed (k : ℕ) :
    Passes (lengthFor k) k (Flexible (lengthFor k) (radius k) (4/5)) (prescription k) ∧
      ¬ Flexible (lengthFor k) (radius k) (4/5) (prescription k) :=
  robust_obstruction k (radius_bounds k).1.le le_rfl (by norm_num) (by norm_num)

assert_kernel_only radius_bounds
assert_kernel_only forced_approach
assert_kernel_only robust_obstruction
assert_kernel_only unbounded_perturbed

end

end TetraStereo.Combinatorics.HexagonStrip
