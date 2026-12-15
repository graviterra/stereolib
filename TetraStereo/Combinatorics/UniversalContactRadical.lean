import TetraStereo.Combinatorics.UniversalContactChart

/-!
# Exact symbolic coordinates for any marked fan

Each Cartesian component is represented by two rational numbers c,d
with value c times the nonnegative square root of d. No extraction of
a real square root is required by the encoder. Its input parameters
are squared distances. The eager rational RAM counts sign lookup and
packing operations with fixed-address inputs, excluding bit costs.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip HexagonCage.Runtime

structure Radical where
  c : ℚ
  d : ℚ
  deriving DecidableEq, Repr

noncomputable def Radical.eval (r : Radical) : ℝ := r.c * Real.sqrt r.d

abbrev RadicalTriple := Radical × Radical × Radical

noncomputable def RadicalTriple.eval (r : RadicalTriple) : V :=
  !₂[r.1.eval,r.2.1.eval,r.2.2.eval]

def originCode : Radical := ⟨0,0⟩

private def anchors (s M : ℚ) : Fin 3 → RadicalTriple :=
  ![(⟨-1/2,s⟩,originCode,originCode),
    (⟨1/2,s⟩,originCode,originCode),
    (originCode,⟨1/2,M⟩,originCode)]

variable {J : Type} (s : ℚ) (k : J → ℚ) (b : J → Bool)

/-- The ratio k/M is shared between the ordinate coefficient and
height radicand. At vanishing height either sign code is allowed. -/
def siteM (r : Fin 3 ⊕ J) : Meter RadicalTriple :=
  (unitOp r).next fun label =>
    match label with
    | .inl i => (unitOp (4-s)).localOp fun M => anchors s M i
    | .inr i =>
      (unitOp (4-s)).next fun M =>
      (unitOp (k i / M)).next fun q =>
        let y := (unitOp (1/2-q)).localOp fun c => Radical.mk c M
        let d := (unitOp (k i * q)).localOp (k i - ·)
        let sign := unitOp (if b i then (1:ℚ) else -1)
        let z := d.both sign fun v c => Radical.mk c v
        y.both z fun u v => (originCode,u,v)

theorem siteM_steps_base (i : Fin 3) : (siteM s k b (.inl i)).steps = 4 := rfl

theorem siteM_steps_tip (j : J) : (siteM s k b (.inr j)).steps = 13 := rfl

theorem siteM_steps (r : Fin 3 ⊕ J) : (siteM s k b r).steps ≤ 13 := by
  cases r with
  | inl i => rw [siteM_steps_base]; decide
  | inr j => rw [siteM_steps_tip]

theorem siteM_out_tip (j : J) :
    (siteM s k b (.inr j)).out =
      (originCode,⟨1/2 - k j/(4-s),4-s⟩,⟨if b j then 1 else -1,k j - k j*(k j/(4-s))⟩) :=
  rfl

noncomputable def radicalPose (r : Fin 3 ⊕ J) : V := (siteM s k b r).out.eval

private theorem ordinate {M u : ℝ} (pos : 0 < M) :
    (1/2-u/M)*Real.sqrt M = Real.sqrt M / 2 - u/Real.sqrt M := by
  apply mul_right_cancel₀ (Real.sqrt_pos.mpr pos).ne'
  rw [mul_assoc,← sq,Real.sq_sqrt pos.le,sub_mul,div_mul_cancel₀ _ pos.ne',sub_mul,div_mul_cancel₀ _ (Real.sqrt_pos.mpr pos).ne']
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sq,Real.sq_sqrt pos.le]
  ring

private theorem radical_layout (ht : (s:ℝ) < 4) :
    radicalPose s k b =
      layout (Real.sqrt s/2) (Real.sqrt (4-s)/2)
        (fun i => (k i:ℝ)/Real.sqrt (4-s))
        (fun i => let z := Real.sqrt ((k i:ℝ)-(k i:ℝ)*((k i:ℝ)/(4-s)))
                  if b i then z else -z) := by
  funext r
  cases r with
  | inl i =>
    fin_cases i <;> apply PiLp.ext <;> intro j <;> fin_cases j <;>
      norm_num [radicalPose,siteM,unitOp,Meter.next,Meter.localOp,anchors,originCode,
        RadicalTriple.eval,Radical.eval,layout] <;>
      ring
  | inr i =>
    simp only [radicalPose,siteM_out_tip,RadicalTriple.eval,Radical.eval,
      originCode,layout,Sum.elim_inr]
    cases h : b i <;> norm_num [ordinate (sub_pos.mpr ht)]

theorem radical_spec (hs : (0:ℝ) < s) (ht : (s:ℝ) < 4)
    (hk : ∀ i, (0:ℝ) < k i) (bound : ∀ i, (s:ℝ) ≤ 4-(k i:ℝ)) :
    AtBase (fun i => (k i:ℝ)) s (radicalPose s k b) ∧ Marks b (radicalPose s k b) := by
  let M := 4 - (s:ℝ)
  let x := Real.sqrt s/2
  let y := Real.sqrt M/2
  let h (i : J) := (k i:ℝ)/Real.sqrt M
  let z (i : J) := let t := Real.sqrt ((k i:ℝ)-(k i:ℝ)*((k i:ℝ)/M))
                   if b i then t else -t
  have pos : 0 < M := sub_pos.mpr ht
  have hx : 4*x^2 = s := by
    unfold x
    rw [div_pow,Real.sq_sqrt hs.le]
    ring
  have hy : x^2 + y^2 = 1 := by
    unfold x y
    rw [div_pow,div_pow,Real.sq_sqrt hs.le,Real.sq_sqrt pos.le]
    unfold M
    ring
  have hh (i : J) : 2*y*h i = k i := by
    unfold y h
    have hp := Real.sqrt_pos.mpr pos
    field_simp
  have hz (i : J) : h i^2 + z i^2 = k i := by
    have nn : 0 ≤ (k i:ℝ)-(k i:ℝ)*((k i:ℝ)/M) := by
      have le : (k i:ℝ) ≤ M := by unfold M; linarith only [bound i]
      exact sub_nonneg.mpr (mul_le_of_le_one_right (hk i).le ((div_le_one pos).mpr le))
    unfold h z
    rw [div_pow,Real.sq_sqrt pos.le]
    cases e : b i <;> simp [Real.sq_sqrt nn] <;> ring
  rw [radical_layout s k b ht]
  refine ⟨fun i => layout_fits (x := x) (y := y) (h := h) (z := z) i hx hy (hh i) (hz i),?_⟩
  intro i
  change Marked (b i) (orient (layout x y h z ∘ cell i))
  rw [layout_orient]
  have hp : 0 ≤ 2*x*y := by unfold x y; positivity
  unfold Marked z
  dsimp only
  split
  · exact mul_nonneg hp (Real.sqrt_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos hp (neg_nonpos.mpr (Real.sqrt_nonneg _))

assert_kernel_only siteM_steps_base
assert_kernel_only siteM_steps_tip
assert_kernel_only siteM_steps
assert_kernel_only radical_spec

end TetraStereo.Combinatorics.Universal.Flip.Fan
