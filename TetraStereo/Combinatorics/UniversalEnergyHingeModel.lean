import TetraStereo.Combinatorics.UniversalEnergyExact

/-!
# The exact minimax threshold of a constrained four-cycle

In this idealized example the moving site has coordinates (0,y,z).
False indexes y and true indexes z. Its closed feasible set is the
unit semicircle y ≤ 0. Both chosen rational endpoints have energy zero.
A continuous reversal must pass through y = −1, z = 0, of energy four.
A particular motion on the semicircle attains that bound.

This is a mathematical example with a specified polynomial potential.
The number four is dimensionless and carries no empirical calibration.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Hinge

open Set

abbrev State := Bool → ℝ

def hard : Formula Bool :=
  let y : Expr Bool := .var false
  let z : Expr Bool := .var true
  .and (.eq (y*y + z*z) 1) (.le y 0)

def strain : Potential Bool :=
  let w : Expr Bool := 5 * .var false + 3
  .poly (w*w)

def start (k : Bool) : ℚ := if k then -4/5 else -3/5
def finish (k : Bool) : ℚ := if k then 4/5 else -3/5

def vars := [false,true]
theorem full (k : Bool) : k ∈ vars := by cases k <;> decide

theorem strain_eval (p : State) : strain.val p = (5 * p false + 3)^2 := by
  norm_num [strain,Potential.val,sq]

theorem feasible (p : State) :
    p ∈ region hard strain ↔ p false ^ 2 + p true ^ 2 = 1 ∧ p false ≤ 0 := by
  norm_num [region,allowed,hard,strain,Potential.Defined,sq]

theorem sublevel (p : State) (a : ℝ) :
    p ∈ below hard strain a ↔
      (p false ^ 2 + p true ^ 2 = 1 ∧ p false ≤ 0) ∧ (5 * p false + 3)^2 ≤ a := by
  rw [below,mem_setOf,feasible,strain_eval]

theorem compact_region : IsCompact (region hard strain) := by
  have hc : IsCompact (univ.pi (fun _ : Bool => Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have eq : region hard strain = {p : State | p false ^ 2 + p true ^ 2 = 1} ∩
      {p : State | p false ≤ 0} := by ext p; exact feasible p
  rw [eq]
  apply hc.of_isClosed_subset
  · exact (isClosed_eq (((continuous_apply false).pow 2).add
      ((continuous_apply true).pow 2)) continuous_const).inter
      (isClosed_le (continuous_apply false) continuous_const)
  rintro p ⟨h,_⟩ i _
  change p false ^ 2 + p true ^ 2 = 1 at h
  change -1 ≤ p i ∧ p i ≤ 1
  cases i <;> constructor <;> nlinarith [sq_nonneg (p false),sq_nonneg (p true)]

theorem compact (a : ℝ) : IsCompact (below hard strain a) := compact_below _ _ compact_region a

theorem endpoints {a : ℝ} (ha : 0 ≤ a) :
    realPoint start ∈ below hard strain a ∧ realPoint finish ∈ below hard strain a := by
  norm_num [sublevel,realPoint,start,finish,ha]

theorem zero_energy : strain.val (realPoint start) = 0 ∧ strain.val (realPoint finish) = 0 := by
  norm_num [strain_eval,realPoint,start,finish]

noncomputable def flat : State := fun b => if b then 0 else -1

theorem saddle {p : State} (hp : p ∈ region hard strain) (hz : p true = 0) : p = flat := by
  obtain ⟨h,y⟩ := (feasible p).mp hp
  rw [hz] at h
  have eq : p false = -1 := by nlinarith
  funext b
  cases b
  · exact eq
  exact hz

theorem flat_energy : strain.val flat = 4 := by norm_num [strain_eval,flat]

/-- The exact point forced on every feasible continuous path. -/
theorem unavoidable (γ : Path (realPoint start) (realPoint finish))
    (hγ : ∀ t, γ t ∈ region hard strain) : ∃ t, γ t = flat := by
  have hs : realPoint start ∈ range γ := ⟨0,γ.source⟩
  have ht : realPoint finish ∈ range γ := ⟨1,γ.target⟩
  have zero : (0:ℝ) ∈ Icc (realPoint start true) (realPoint finish true) := by
    norm_num [realPoint,start,finish]
  obtain ⟨_,⟨t,rfl⟩,e⟩ := (isPreconnected_range γ.continuous).intermediate_value hs ht
    (continuous_apply true).continuousOn zero
  exact ⟨t,saddle (hγ t) e⟩

noncomputable def liftZ (z : ℝ) : State := fun b => if b then z else -Real.sqrt (1-z^2)

theorem liftZ_mem {z : ℝ} (lo : -4/5 ≤ z) (hi : z ≤ 4/5) :
    liftZ z ∈ below hard strain 4 := by
  have hz : z^2 ≤ 16/25 := by nlinarith
  have hr := Real.sqrt_nonneg (1-z^2)
  have hs := Real.sq_sqrt (show 0 ≤ 1-z^2 by linarith)
  have lower : 3/5 ≤ Real.sqrt (1-z^2) := by nlinarith
  have upper : Real.sqrt (1-z^2) ≤ 1 := by nlinarith [sq_nonneg z]
  rw [sublevel]
  change ((-Real.sqrt (1-z^2))^2 + z^2 = 1 ∧ -Real.sqrt (1-z^2) ≤ 0) ∧
    (5 * -Real.sqrt (1-z^2) + 3)^2 ≤ 4
  rw [neg_sq,hs]
  refine ⟨⟨by ring,by linarith⟩,?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr lower)]

private theorem liftZ_end (z : ℝ) (hz : z^2 = 16/25) :
    liftZ z false = -3/5 := by
  have h := Real.sq_sqrt (show 0 ≤ 1-z^2 by linarith)
  have e : Real.sqrt (1-z^2) = 3/5 := by nlinarith [Real.sqrt_nonneg (1-z^2)]
  change -Real.sqrt (1-z^2) = -3/5
  rw [e]; ring

noncomputable def reversal : Path (realPoint start) (realPoint finish) where
  toFun t := liftZ (8/5 * (t:ℝ) - 4/5)
  continuous_toFun := by
    apply continuous_pi
    intro b
    cases b <;> simp only [liftZ,Bool.false_eq_true,↓reduceIte] <;> fun_prop
  source' := by
    funext b
    cases b
    · norm_num [realPoint,start]
      convert liftZ_end (-4/5) (by norm_num) using 1 <;> norm_num
    norm_num [liftZ,realPoint,start]
  target' := by
    funext b
    cases b
    · norm_num [realPoint,finish]
      convert liftZ_end (4/5) (by norm_num) using 1
      norm_num
    norm_num [liftZ,realPoint,finish]

theorem reversal_bound (t) : reversal t ∈ below hard strain 4 := by
  change liftZ (8/5 * (t:ℝ) - 4/5) ∈ _
  exact liftZ_mem (by linarith [t.property.1]) (by linarith [t.property.2])

theorem barrier (a : ℝ) :
    JoinedIn (below hard strain a) (realPoint start) (realPoint finish) ↔ 4 ≤ a := by
  constructor
  · rintro ⟨γ,hγ⟩
    obtain ⟨t,e⟩ := unavoidable γ (fun t => (hγ t).1)
    have le := (hγ t).2
    rwa [e,flat_energy] at le
  intro high
  exact ⟨reversal,fun t => ⟨(reversal_bound t).1,(reversal_bound t).2.trans high⟩⟩

def decidePath (a : ℚ) :=
  exactPath hard strain a vars full (compact a) start finish

theorem decision (a : ℚ) (ha : 0 ≤ a) : decidePath a = true ↔ 4 ≤ a := by
  have h := endpoints (show 0 ≤ (a:ℝ) by exact_mod_cast ha)
  rw [decidePath,exactPath_iff _ _ _ _ _ _ _ _ h.1 h.2,barrier]
  norm_cast

/-- Below four, a single rational slab on z certifies disconnection.
At equality the forced flat point lies on its uncovered boundary. -/
def slab : Fence Bool := [[⟨true,-2,0⟩]]

theorem slab_iff (a : ℚ) :
    verify hard strain a vars start finish slab = true ↔ a < 4 := by
  rw [verify_iff _ _ _ _ _ _ _ full]
  constructor
  · intro proof
    by_contra! ge
    have eq : flat ∈ below hard strain a := by
      have le : (4:ℝ) ≤ (a:ℝ) := by exact_mod_cast ge
      norm_num [sublevel,flat,le]
    have bad := proof.2.2 flat eq
    norm_num [slab,flat,left,right,inn,extn,Slice.inside,Slice.outside] at bad
  intro lo
  refine ⟨by norm_num [slab,left,inn,Slice.inside,realPoint,start],
    by norm_num [slab,right,extn,Slice.outside,realPoint,finish],?_⟩
  intro p hp
  have nz : p true ≠ 0 := by
    intro hz
    have e := saddle hp.1 hz
    have high := hp.2
    rw [e,flat_energy] at high
    exact lo.not_ge (by exact_mod_cast high)
  have circle := ((feasible p).mp hp.1).1
  have bound : -2 < p true := by nlinarith [sq_nonneg (p false)]
  rcases lt_or_gt_of_ne nz with h|h
  · left; norm_num [slab,left,inn,Slice.inside,bound,h]
  right; norm_num [slab,right,extn,Slice.outside,h]

assert_kernel_only slab_iff
assert_kernel_only compact
assert_kernel_only unavoidable
assert_kernel_only reversal_bound
assert_kernel_only barrier
assert_kernel_only decision

end TetraStereo.Combinatorics.Universal.Energy.Hinge
