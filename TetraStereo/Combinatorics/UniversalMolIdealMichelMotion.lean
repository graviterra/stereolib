import TetraStereo.Combinatorics.UniversalMolIdealMichelData

/-!
# Certified signs throughout a straight coordinate interpolation

The middle edge occurs twice in the inner product of adjacent normals.
Give these occurrences independent interpolation parameters, apply the
multilinear corner bounds and only then identify the parameters. The
proof retains a quantitative lower bound from the integer certificates.
It makes no assumption about the energy of intermediate configurations.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def lift (z : Fin 3 → ℤ) : V :=
  !₂[(z 0 : ℝ)/1000000,(z 1 : ℝ)/1000000,(z 2 : ℝ)/1000000]

def pose (p q : Points) (r : ℝ) (i : Fin 16) : V :=
  (1-r) • lift (p i) + r • lift (q i)

def bond (f : Fin 16 → V) (i : Fin 16) := f (i+1) - f i

@[simp] theorem pose_zero (p q : Points) (i : Fin 16) : pose p q 0 i = lift (p i) := by
  simp [pose]

@[simp] theorem pose_one (p q : Points) (i : Fin 16) : pose p q 1 i = lift (q i) := by
  simp [pose]

theorem pose_continuous (p q : Points) (i : Fin 16) : Continuous (fun r => pose p q r i) := by
  unfold pose
  fun_prop

theorem continuous_pose (p q : Points) : Continuous (pose p q) :=
  continuous_pi (pose_continuous p q)

def mix (a : Bool → V) (r : ℝ) : V := (1-r) • a false + r • a true

theorem bond_mix (p q : Points) (r : ℝ) (i : Fin 16) :
    bond (pose p q r) i = mix (fun b => lift (iedge (pick p q b) i)) r := by
  have h (x : Points) : lift (iedge x i) = lift (x (i+1)) - lift (x i) := by
    ext j
    fin_cases j <;> simp [lift,iedge] <;> ring
  simp only [bond,pose,mix,h,pick,if_true,Bool.false_eq_true,if_false,smul_sub]
  abel

private theorem cp_left (a : Bool → V) (r : ℝ) (b : V) :
    cp (mix a r) b = mix (fun i => cp (a i) b) r := by
  ext j
  fin_cases j <;> simp [cp,mix] <;> ring

private theorem cp_right (a : V) (b : Bool → V) (r : ℝ) :
    cp a (mix b r) = mix (fun i => cp a (b i)) r := by
  ext j
  fin_cases j <;> simp [cp,mix] <;> ring

private theorem det_inner (a b c : V) : det a b c = ⟪a,cp b c⟫_ℝ := by
  simp [det,cp,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

variable {r s t u m k : ℝ}

private theorem convex_bound (hr : 0 ≤ r) (hr' : r ≤ 1) {a b : ℝ}
    (ha : m ≤ k*a) (hb : m ≤ k*b) : m ≤ k*((1-r)*a+r*b) := by
  linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left hb hr]

private theorem inner_right (hr : 0 ≤ r) (hr' : r ≤ 1) (a : V) (b : Bool → V)
    (h : ∀ j, m ≤ k*⟪a,b j⟫_ℝ) : m ≤ k*⟪a,mix b r⟫_ℝ := by
  rw [mix,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  exact convex_bound hr hr' (h false) (h true)

private theorem inner_two (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (a b : Bool → V) (h : ∀ i j, m ≤ k*⟪a i,b j⟫_ℝ) :
    m ≤ k*⟪mix a r,mix b s⟫_ℝ := by
  rw [mix,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact convex_bound hr hr' (inner_right hs hs' _ _ (h false)) (inner_right hs hs' _ _ (h true))

theorem triple_bound (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (a b c : Bool → V)
    (h : ∀ i j l, m ≤ k*det (a i) (b j) (c l)) :
    m ≤ k*det (mix a r) (mix b s) (mix c t) := by
  rw [det_inner,cp_left]
  apply inner_two hr hr' hs hs'
  intro i j
  rw [cp_right]
  apply inner_right ht ht'
  intro l
  rw [← det_inner]
  exact h i j l

theorem normal_bound (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (a b c d : Bool → V)
    (h : ∀ i j l o, m ≤ k*⟪cp (a i) (b j),cp (c l) (d o)⟫_ℝ) :
    m ≤ k*⟪cp (mix a r) (mix b s),cp (mix c t) (mix d u)⟫_ℝ := by
  rw [cp_left,cp_left]
  apply inner_two hr hr' ht ht'
  intro i l
  rw [cp_right,cp_right]
  apply inner_two hs hs' hu hu'
  exact fun j o => h i j l o

theorem lift_det (a b c : Fin 3 → ℤ) :
    det (lift a) (lift b) (lift c) = (idet a b c : ℝ)/1000000^3 := by
  simp [lift,det,idet]
  ring

theorem lift_pair (a b c d : Fin 3 → ℤ) :
    ⟪cp (lift a) (lift b),cp (lift c) (lift d)⟫_ℝ = (pair a b c d : ℝ)/1000000^4 := by
  simp [lift,cp,pair,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

private theorem quantized {x y : ℤ} (h : 0 < x*y) (k : ℕ) :
    (1:ℝ)/1000000^k ≤ (x:ℝ)*((y:ℝ)/1000000^k) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (show 1 ≤ x*y by omega)

/-- The mixed integer tests give uniform positive margins in the
third and fourth powers of the coordinate unit, respectively. -/
theorem margins {p q : Points} {i : Fin 16} {t n : ℤ} (h : Strong p q i t n)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let e := bond (pose p q r)
    (1:ℝ)/1000000^3 ≤ (t:ℝ)*det (e i) (e (i+1)) (e (i+2)) ∧
    (1:ℝ)/1000000^4 ≤ (n:ℝ)*⟪cp (e i) (e (i+1)),cp (e (i+1)) (e (i+2))⟫_ℝ := by
  simp only [bond_mix]
  constructor
  · apply triple_bound hr hr' hr hr' hr hr'
    intro a b c
    rw [lift_det]
    exact quantized (h a b c false).1 3
  apply normal_bound hr hr' hr hr' hr hr' hr hr'
  intro a b c d
  rw [lift_pair]
  exact quantized (h a b c d).2 4

theorem segment {p q : Points} {i : Fin 16} {t n : ℤ} (h : Strong p q i t n)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let e := bond (pose p q r)
    0 < (t:ℝ)*det (e i) (e (i+1)) (e (i+2)) ∧
    0 < (n:ℝ)*⟪cp (e i) (e (i+1)),cp (e (i+1)) (e (i+2))⟫_ℝ := by
  obtain ⟨a,b⟩ := margins h hr hr'
  exact ⟨lt_of_lt_of_le (by positivity) a,lt_of_lt_of_le (by positivity) b⟩

assert_kernel_only pose_zero
assert_kernel_only pose_one
assert_kernel_only pose_continuous
assert_kernel_only continuous_pose
assert_kernel_only bond_mix
assert_kernel_only triple_bound
assert_kernel_only normal_bound
assert_kernel_only lift_det
assert_kernel_only lift_pair
assert_kernel_only margins
assert_kernel_only segment
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Michel
