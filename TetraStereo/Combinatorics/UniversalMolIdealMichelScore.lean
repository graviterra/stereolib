import TetraStereo.Combinatorics.UniversalMolIdealMichelMotion

/-!
# Exact parity score throughout the triangle of coordinate interpolants

A positive score means that the sum of squared lengths on the even
edges exceeds that on the odd edges. This geometric statistic does not
assign chemical bond order. The triangle is defined using the printed
coordinates in their published frames, without refitting the atoms.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
open HexagonStrip
open scoped InnerProductSpace

def reflected (p : Points) (i : Fin 16) (j : Fin 3) : ℤ :=
  if j = 2 then -p (-i) j else p (-i) j

/-- Spatial mirror combined with reversal of the numbered cycle. -/
theorem mirrors : ∀ i j, product i j = reflected reactant i j ∧
    transition i j = reflected transition i j := by
  decide +kernel

def weight (i : Fin 16) : ℤ := if i.val % 2 = 0 then 1 else -1

private def idot (a b : Fin 3 → ℤ) : ℤ :=
  a 0*b 0 + a 1*b 1 + a 2*b 2

def mixed (p q : Points) : ℤ :=
  ∑ i : Fin 16, weight i * idot (iedge p i) (iedge q i)

set_option maxHeartbeats 1500000 in
theorem mixed_values :
    mixed reactant reactant = -2418243604704 ∧
    mixed reactant transition = -1235157251891 ∧
    mixed reactant product = 0 ∧
    mixed transition transition = 0 ∧
    mixed transition product = 1235157251891 ∧
    mixed product product = 2418243604704 := by
  decide +kernel

noncomputable section

def blend (r t p : ℝ) (i : Fin 16) :=
  r • lift (reactant i) + t • lift (transition i) + p • lift (product i)

def score (f : Fin 16 → V) : ℝ :=
  ∑ i : Fin 16, (weight i : ℝ) * ‖bond f i‖^2

def form (f g : Fin 16 → V) : ℝ :=
  ∑ i : Fin 16, (weight i : ℝ) * ⟪bond f i,bond g i⟫_ℝ

private theorem lift_dot (a b : Fin 3 → ℤ) :
    ⟪lift a,lift b⟫_ℝ = (idot a b : ℝ)/1000000000000 := by
  simp [lift,idot,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

private theorem bond_lift (f : Points) (i : Fin 16) :
    bond (lift ∘ f) i = lift (iedge f i) := by
  ext j
  fin_cases j <;> simp [bond,lift,iedge] <;> ring

theorem form_lift (f g : Points) :
    form (lift ∘ f) (lift ∘ g) = (mixed f g : ℝ)/1000000000000 := by
  simp only [form,bond_lift,lift_dot,mixed,Int.cast_sum,Int.cast_mul,
    Finset.sum_div,mul_div_assoc]

private theorem form_symm (f g : Fin 16 → V) : form f g = form g f := by
  unfold form
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]

private theorem bond_sum (f g h : Fin 16 → V) (r t p : ℝ) (i : Fin 16) :
    bond (r • f + t • g + p • h) i =
      r • bond f i + t • bond g i + p • bond h i := by
  simp only [bond,Pi.add_apply,Pi.smul_apply,smul_sub]
  abel

theorem blend_bond (r t p : ℝ) (i : Fin 16) :
    bond (blend r t p) i = r • lift (iedge reactant i) + t • lift (iedge transition i) +
      p • lift (iedge product i) := by
  rw [← bond_lift,← bond_lift,← bond_lift,← bond_sum]
  rfl

private theorem form_sum (f g h : Fin 16 → V) (r t p : ℝ) (y : Fin 16 → V) :
    form (r • f + t • g + p • h) y =
      r * form f y + t * form g y + p * form h y := by
  unfold form
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [bond_sum,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left]
  ring

theorem score_sum (f g h : Fin 16 → V) (r t p : ℝ) :
    score (r • f + t • g + p • h) =
      r^2 * form f f + t^2 * form g g + p^2 * form h h +
      2*r*t*form f g + 2*r*p*form f h + 2*t*p*form g h := by
  have diag (q : Fin 16 → V) : score q = form q q := by
    simp only [score,form,real_inner_self_eq_norm_sq]
  rw [diag,form_sum,form_symm f,form_symm g,form_symm h,
    form_sum,form_sum,form_sum,form_symm g f,form_symm h f,form_symm h g]
  ring

theorem score_blend (r t p : ℝ) :
    score (blend r t p) =
      (p-r)*(2418243604704*(p+r)+2470314503782*t)/1000000000000 := by
  obtain ⟨a,b,c,d,e,f⟩ := mixed_values
  change score (r • (lift ∘ reactant) + t • (lift ∘ transition) + p • (lift ∘ product)) = _
  simp only [score_sum,form_lift,a,b,c,d,e,f]
  push_cast
  ring

theorem score_slope {r t p : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (sum : r+t+p=1) :
    (2418243604704*(p+r)+2470314503782*t)/1000000000000 ∈
      Set.Icc (2418243604704/1000000000000 : ℝ) (2470314503782/1000000000000) :=
  ⟨by linarith,by linarith⟩

theorem score_sign {r t p : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (sum : r+t+p=1) :
    (score (blend r t p) < 0 ↔ p < r) ∧
    (score (blend r t p) = 0 ↔ p = r) ∧
    (0 < score (blend r t p) ↔ r < p) := by
  let q := (2418243604704*(p+r)+2470314503782*t)/1000000000000
  have pos : 0 < q := by
    unfold q
    exact lt_of_lt_of_le (by norm_num) (score_slope hr ht hp sum).1
  rw [score_blend,mul_div_assoc]
  change ((p-r)*q < 0 ↔ p < r) ∧ ((p-r)*q = 0 ↔ p = r) ∧ (0 < (p-r)*q ↔ r < p)
  refine ⟨?_,?_,?_⟩
  · rw [← zero_mul q,mul_lt_mul_iff_left₀ pos,sub_neg]
  · rw [mul_eq_zero,or_iff_left pos.ne',sub_eq_zero]
  rw [← zero_mul q,mul_lt_mul_iff_left₀ pos,sub_pos]


/-- Reflection across the published xy plane combined with reversal
of the numbered cycle. The carbon at index zero is fixed by reversal. -/
def MirrorSymmetric (f : Fin 16 → V) : Prop :=
  ∀ i j, f i j = if j = 2 then -(f (-i) j) else f (-i) j

private theorem lift_at (a : Fin 3 → ℤ) (j : Fin 3) : lift a j = (a j : ℝ)/1000000 := by
  fin_cases j <;> rfl

theorem blend_mirror (r t p : ℝ) (i : Fin 16) (j : Fin 3) :
    blend r t p i j =
      if j = 2 then -(blend p t r (-i) j) else blend p t r (-i) j := by
  obtain ⟨a,b⟩ := mirrors i j
  have c := (mirrors (-i) j).1
  simp only [reflected,neg_neg] at a b c
  simp only [blend,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,lift_at,a,b,c]
  split <;> push_cast <;> ring

theorem symmetry_iff (r t p : ℝ) : MirrorSymmetric (blend r t p) ↔ p = r := by
  constructor
  · intro h
    have c := h 0 2
    simp only [if_true,neg_zero,blend,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,lift_at] at c
    rw [show reactant 0 2 = 3285 by decide,show transition 0 2 = 0 by decide,
      show product 0 2 = -3285 by decide] at c
    push_cast at c
    linarith
  rintro rfl
  exact blend_mirror _ _ _

/-- The alternating score vanishes precisely on the fixed locus of this
specific mirror and relabeling, within this coordinate family. -/
theorem zero_iff_mirror {r t p : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hp : 0 ≤ p)
    (sum : r+t+p=1) :
    score (blend r t p) = 0 ↔ MirrorSymmetric (blend r t p) :=
  (score_sign hr ht hp sum).2.1.trans (symmetry_iff r t p).symm

assert_kernel_only blend_mirror
assert_kernel_only symmetry_iff
assert_kernel_only zero_iff_mirror

assert_kernel_only mirrors
assert_kernel_only mixed_values
assert_kernel_only form_lift
assert_kernel_only blend_bond
assert_kernel_only score_sum
assert_kernel_only score_blend
assert_kernel_only score_slope
assert_kernel_only score_sign

end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
