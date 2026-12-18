import TetraStereo.Combinatorics.UniversalMolClarParityObstruction

/-! # Straightening a crossing

A map closer to translation than the distance to its center
can be replaced by translation near that point. Interpolation
introduces no extra zero, and leaves all boundary values intact.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter
open scoped Classical Topology
noncomputable section
variable {ι : Type*} [Fintype ι] {a b y : Space ι} {h j : ι} {F : Space ι → Space ι}
  {R : Finset ι} {r : ℝ}

theorem between_open (a b : Space ι) : IsOpen {z | Between a b z} := by
  have e : {z | Between a b z} = ⋂ i, {z | a i < z i ∧ z i < b i} := by
    ext z;simp [Between]
  rw [e]
  exact isOpen_iInter_of_finite fun _ =>
    (isOpen_lt continuous_const (continuous_apply _)).inter
      (isOpen_lt (continuous_apply _) continuous_const)

def ramp (r : ℝ) (y z : Space ι) : ℝ := max 0 (min 1 ((2 * dist z y - r) / r))

theorem ramp_range (r : ℝ) (y z : Space ι) : 0 ≤ ramp r y z ∧ ramp r y z ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem ramp_in (p : 0 < r) {z : Space ι} (m : dist z y < r / 2) : ramp r y z = 0 :=
  max_eq_left (le_trans (min_le_right ..) (div_nonpos_of_nonpos_of_nonneg (by linarith) p.le))

theorem ramp_out (p : 0 < r) {z : Space ι} (m : r ≤ dist z y) : ramp r y z = 1 := by
  unfold ramp
  rw [min_eq_left ((le_div_iff₀ p).mpr (by linarith)),max_eq_right zero_le_one]

def adjust (F : Space ι → Space ι) (r : ℝ) (y z : Space ι) :=
  z - y + ramp r y z • (F z - (z - y))

theorem adjust_cont (c : Continuous F) (r : ℝ) (y : Space ι) : Continuous (adjust F r y) := by
  unfold adjust ramp
  fun_prop

theorem adjust_out (F : Space ι → Space ι) (p : 0 < r) {z : Space ι} (m : r ≤ dist z y) :
    adjust F r y z = F z := by rw [adjust,ramp_out p m,one_smul,add_sub_cancel]

theorem adjust_ne {z : Space ι} (k : ‖F z - (z - y)‖ < dist z y) (r : ℝ) :
    adjust F r y z ≠ 0 := by
  unfold adjust
  intro h
  have e := congrArg norm (neg_eq_of_add_eq_zero_right h)
  obtain ⟨p,q⟩ := ramp_range r y z
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg p] at e
  have low := mul_le_of_le_one_left (norm_nonneg (F z - (z-y))) q
  rw [dist_eq_norm] at k
  linarith

theorem deform (inside : Between a b y) (c : Continuous F)
    (unique : ∀ z ∈ Set.Icc a b, F z = 0 → z = y)
    (t : h ∉ R) (rich : R.Nonempty) (fold : Fold a b h R F)
    (away : ∀ z ∈ Set.Icc a b, Ray j (F z) → Safe a b h z)
    (close : ∀ᶠ z in 𝓝 y, z ≠ y → ‖F z - (z - y)‖ < dist z y) : False := by
  obtain ⟨r,p,fit⟩ := Metric.eventually_nhds_iff.mp
    (close.and ((between_open a b).eventually_mem (show y ∈ {z | Between a b z} from inside)))
  let G := adjust F r y
  have out (z) (m : ¬Between a b z) : G z = F z :=
    adjust_out F p (le_of_not_gt fun u => m (fit u).2)
  have uniq (z) (v : z ∈ Set.Icc a b) (k : G z = 0) : z = y := by
    by_contra n
    by_cases q : dist z y < r
    · exact adjust_ne ((fit q).1 n) r k
    exact n (unique z v ((adjust_out F p (le_of_not_gt q)).symm.trans k))
  have paired : Fold a b h R G := by
    intro z hz e
    have u : ¬Between a b z := fun b => (b h).1.ne e.symm
    have v : ¬Between a b (reflect a b R z) := fun b => (b h).1.ne (by simp [reflect,t,e])
    rw [out _ v,out _ u,fold _ hz e]
  have avoid (z) (m : z ∈ Set.Icc a b) (k : Ray j (G z)) : Safe a b h z := by
    by_cases f : Between a b z
    · exact ⟨fun i => (f i).2,fun i _ => (f i).1⟩
    rw [out _ f] at k
    exact away z m k
  apply obstruction inside (adjust_cont c r y) uniq t rich paired avoid (half_pos p)
  intro z e
  rw [adjust,ramp_in p e,zero_smul,add_zero]

assert_kernel_only deform
end
end TetraStereo.Clar.Parity
