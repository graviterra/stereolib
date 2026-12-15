import TetraStereo.Combinatorics.UniversalFlipFan

/-!
# Simultaneous realization and exact flattening criterion for a fan

A and B lie on the first axis with midpoint at zero. The circle through
C and all tips is in the normal plane of this axis. A tip's squared
distance to C fixes its second coordinate and the absolute value of
its third coordinate. Each tip may independently choose either sign.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip UniversalStereo

variable {J : Type*}

noncomputable section

/-- A common triangle, and signed heights chosen independently. -/
def layout (x y : ℝ) (h z : J → ℝ) : Fin 3 ⊕ J → V :=
  Sum.elim ![!₂[-x,0,0],!₂[x,0,0],!₂[0,y,0]] (fun i => !₂[0,y-h i,z i])

private theorem dist3 (a b c u v w : ℝ) :
    ‖(!₂[a,b,c] : V) - !₂[u,v,w]‖^2 = (a-u)^2 + (b-v)^2 + (c-w)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

theorem layout_fits {s k x y : ℝ} {h z : J → ℝ} (j : J)
    (hx : 4*x^2 = s) (hy : x^2 + y^2 = 1)
    (hh : 2*y*h j = k) (hz : h j^2 + z j^2 = k) :
    Fits s k (layout x y h z ∘ cell j) := by
  let A : V := !₂[-x,0,0]
  let B : V := !₂[x,0,0]
  let C : V := !₂[0,y,0]
  let X : V := !₂[0,y-h j,z j]
  change ‖A-B‖^2 = s ∧ ‖A-C‖^2 = 1 ∧ ‖B-C‖^2 = 1 ∧
    ‖A-X‖^2 = 1 ∧ ‖B-X‖^2 = 1 ∧ ‖C-X‖^2 = k
  unfold A B C X
  simp only [dist3]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [hx,hy,hh,hz]

theorem layout_orient (x y : ℝ) (h z : J → ℝ) (j : J) :
    orient (layout x y h z ∘ cell j) = 2*x*y*z j := by
  let A : V := !₂[-x,0,0]
  let B : V := !₂[x,0,0]
  let C : V := !₂[0,y,0]
  let X : V := !₂[0,y-h j,z j]
  change det (B-A) (C-A) (X-A) = _
  change (x - -x)*((y-0)*(z j-0)-(0-0)*(y-h j-0)) +
    (0-0)*((0-0)*(0- -x)-(0- -x)*(z j-0)) +
    (0-0)*((0- -x)*(y-h j-0)-(y-0)*(0- -x)) = _
  ring

/-- At a fixed allowed AB all weak choices of side can be realized
simultaneously. A flat tip satisfies either weak choice. -/
theorem exists_marked_fan (k : J → ℝ) (s : ℝ) (hs : 0 < s) (hs' : s < 4)
    (hk : ∀ j, 0 < k j) (bound : ∀ j, s ≤ 4-k j) (b : J → Bool) :
    ∃ p, ∀ j, Fits s (k j) (p ∘ cell j) ∧
      (if b j then 0 ≤ orient (p ∘ cell j) else orient (p ∘ cell j) ≤ 0) := by
  let x := Real.sqrt s / 2
  let y := Real.sqrt (4-s) / 2
  let h (j : J) := k j / Real.sqrt (4-s)
  let z (j : J) := if b j then Real.sqrt (k j - h j^2) else -Real.sqrt (k j - h j^2)
  have pos : 0 < 4-s := sub_pos.mpr hs'
  have hx : 4*x^2 = s := by
    unfold x
    rw [div_pow,Real.sq_sqrt hs.le]
    ring
  have hy : x^2 + y^2 = 1 := by
    unfold x y
    rw [div_pow,div_pow,Real.sq_sqrt hs.le,Real.sq_sqrt pos.le]
    ring
  have hh (j : J) : 2*y*h j = k j := by
    unfold y h
    have hp := Real.sqrt_pos.2 pos
    field_simp
  have hz (j : J) : h j^2 + z j^2 = k j := by
    have nn : 0 ≤ k j - h j^2 := by
      unfold h
      rw [div_pow,Real.sq_sqrt pos.le,sub_nonneg,div_le_iff₀ pos]
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith only [bound j]) (hk j).le
    unfold z
    split <;> simp [Real.sq_sqrt nn]
  refine ⟨layout x y h z,fun j => ⟨layout_fits j hx hy (hh j) (hz j),?_⟩⟩
  rw [layout_orient]
  have hp : 0 ≤ 2*x*y := by unfold x y; positivity
  unfold z
  split
  · exact mul_nonneg hp (Real.sqrt_nonneg _)
  exact mul_nonpos_of_nonneg_of_nonpos hp (neg_nonpos.mpr (Real.sqrt_nonneg _))

theorem exists_fan (k : J → ℝ) (s : ℝ) (hs : 0 < s) (hs' : s < 4)
    (hk : ∀ j, 0 < k j) (bound : ∀ j, s ≤ 4-k j) :
    ∃ p, ∀ j, Fits s (k j) (p ∘ cell j) := by
  obtain ⟨p,h⟩ := exists_marked_fan k s hs hs' hk bound (fun _ => true)
  exact ⟨p,fun j => (h j).1⟩

theorem flat_model_iff (l L : ℝ) (k : J → ℝ) (hl : 0 < l) (hk : ∀ j, 0 < k j)
    (j : J) :
    (∃ p, Model l L k p ∧ orient (p ∘ cell j) = 0) ↔
      4-k j ∈ Set.Icc l L ∧ ∀ i, k i ≤ k j := by
  constructor
  · rintro ⟨p,h,flat⟩
    exact h.maximal hl hk j flat
  rintro ⟨mem,mx⟩
  have pos := hl.trans_le mem.1
  obtain ⟨p,h⟩ := exists_fan k (4-k j) pos (sub_lt_self _ (hk j)) hk
    (fun i => sub_le_sub_left (mx i) _)
  exact ⟨p,⟨_,mem,h⟩,((h j).flat_iff pos (hk j)).mpr rfl⟩

assert_kernel_only layout_fits
assert_kernel_only layout_orient
assert_kernel_only exists_marked_fan
assert_kernel_only exists_fan
assert_kernel_only flat_model_iff

end
end TetraStereo.Combinatorics.Universal.Flip.Fan
