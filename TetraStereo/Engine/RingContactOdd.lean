import TetraStereo.KernelOnly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# An odd test on directions invisible to a block of responses

A path from a vector to its negative avoiding zero gives an elementary
one-dimensional substitute for a topological Radon argument in this model.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingContactOdd
abbrev V (n : ℕ) := Fin n → ℝ
variable {n m : ℕ}

theorem odd_zero (A : V n →ₗ[ℝ] V m) (dim : m + 1 < n)
    (F : V n → ℝ) (cont : Continuous F) (odd : ∀ x, F (-x) = -F x) :
    ∃ x, x ≠ 0 ∧ A x = 0 ∧ F x = 0 := by
  have d : Module.finrank ℝ (V m) < Module.finrank ℝ (V n) := by
    simp only [V,Module.finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A) d)
  change A v = 0 at hv
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact nv (funext h)
  let B := A.prod (LinearMap.proj i)
  have d' : Module.finrank ℝ (V m × ℝ) < Module.finrank ℝ (V n) := by
    simpa only [Module.finrank_prod,Module.finrank_self,V,Module.finrank_pi,
      Fintype.card_fin] using dim
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := B) d')
  change (A w,w i) = (0,0) at hw
  obtain ⟨hw,wi⟩ := Prod.mk.inj hw
  let path : ℝ → V n := fun t => t • v + (1 - t*t) • w
  have along : Continuous (F ∘ path) := cont.comp (by unfold path; fun_prop)
  have h1 : (F ∘ path) 1 = F v := by simp [path]
  have h2 : (F ∘ path) (-1) = -F v := by simp [path,odd]
  have hit : 0 ∈ Set.range (F ∘ path) := by
    rcases le_total (F v) 0 with e|e
    · apply intermediate_value_univ 1 (-1) along
      rw [h1,h2]
      exact ⟨e,neg_nonneg.mpr e⟩
    · apply intermediate_value_univ (-1) 1 along
      rw [h1,h2]
      exact ⟨neg_nonpos.mpr e,e⟩
  obtain ⟨t,ht⟩ := hit
  refine ⟨path t, ?_, by simp [path,hv,hw], ht⟩
  intro he
  have ti := congrFun he i
  simp only [path,Pi.add_apply,Pi.smul_apply,smul_eq_mul,wi,mul_zero,add_zero,
    Pi.zero_apply] at ti
  have : t = 0 := (mul_eq_zero.mp ti).resolve_right hi
  simp [this,path,nw] at he

assert_kernel_only odd_zero

def part (v : V n) : V n := fun i => max (v i) 0

def Mass (v : V n) := (∀ i, 0 ≤ v i) ∧ v ≠ 0
def Prob (v : V n) := (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1
def Small (v : V n) := ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    0 < v i → 0 < v j → 0 < v k → False

def Responsive (A : V n →ₗ[ℝ] V m) := ∀ v, Mass v → A v ≠ 0

def meter (a v : V n) := ∑ i, a i * v i
def first (a b v : V n) := meter a v / meter b v

theorem parts (v : V n) : part v - part (-v) = v := by
  funext i
  simp only [part,Pi.sub_apply,Pi.neg_apply]
  rcases le_total (v i) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

theorem split_mass {A : V n →ₗ[ℝ] V m} (ha : Responsive A) {v : V n} (hv : v ≠ 0)
    (ker : A v = 0) :
    Mass (part v) ∧ Mass (part (-v)) ∧ A (part v) = A (part (-v)) := by
  have eq : A (part v) = A (part (-v)) := by
    rw [← sub_eq_zero, ← map_sub, parts,ker]
  have neq : part v ≠ part (-v) := fun e => hv (by rw [← parts v,e,sub_self])
  have nn (u : V n) (i : Fin n) : 0 ≤ part u i := le_max_right _ _
  refine ⟨⟨nn _,fun h => ?_⟩,⟨nn _,fun h => ?_⟩,eq⟩
  · exact ha _ ⟨nn _,fun t => neq (h.trans t.symm)⟩ (by rw [← eq,h,map_zero])
  · exact ha _ ⟨nn _,fun t => neq (t.trans h.symm)⟩ (by rw [eq,h,map_zero])

theorem meter_pos {a v : V n} (ha : ∀ i, 0 < a i) (hv : Mass v) : 0 < meter a v := by
  obtain ⟨i,h⟩ : ∃ i, 0 < v i := by
    by_contra! h
    exact hv.2 (funext fun i => le_antisymm (h i) (hv.1 i))
  exact Finset.sum_pos' (fun i _ => mul_nonneg (ha i).le (hv.1 i))
    ⟨i,Finset.mem_univ _,mul_pos (ha i) h⟩

theorem disjoint_small {x y : V 5} (hd : ∀ i, 0 < x i → ¬0 < y i) :
    Small x ∨ Small y := by
  by_contra! h
  obtain ⟨u,v⟩ := h
  unfold Small at u v
  push Not at u v
  obtain ⟨a,b,c,ab,ac,bc,pa,pb,pc,_⟩ := u
  obtain ⟨d,e,f,de,df,ef,pd,pe,pf,_⟩ := v
  have ne (i j : Fin 5) (hi : 0 < x i) (hj : 0 < y j) : i ≠ j :=
    fun eq => hd i hi (eq.symm ▸ hj)
  have card : ({a,b,c,d,e,f} : Finset (Fin 5)).card ≤ 5 :=
    (Finset.card_le_univ _).trans (by simp)
  simp [Finset.card_insert_of_notMem,ab,ac,bc,de,df,ef,ne a d pa pd,ne a e pa pe,ne a f pa pf,
    ne b d pb pd,ne b e pb pe,ne b f pb pf,ne c d pc pd,ne c e pc pe,ne c f pc pf] at card


/-- Normalize two nonzero indistinguishable mass vectors. -/
def Failure (a b : V n) (A : V n →ₗ[ℝ] V m) (q : ℝ) : Prop :=
  ∃ p r, Prob p ∧ Prob r ∧ Small p ∧ p ≠ r ∧ first a b p = q ∧ first a b r = q ∧
    ∃ t : ℝ, 0 < t ∧ A p = t • A r

theorem normalize {a b x y : V n} {A : V n →ₗ[ℝ] V m} {q : ℝ}
    (ha : Responsive A) (hx : Mass x) (hy : Mass y) (hs : Small x) (ne : x ≠ y)
    (qx : first a b x = q) (qy : first a b y = q) (eq : A x = A y) :
    Failure a b A q := by
  let c := fun u : V n => (∑ i, u i)⁻¹
  have pos (u : V n) (hu : Mass u) : 0 < c u := by
    apply inv_pos.mpr
    simpa [meter] using meter_pos (a := fun _ => 1) (fun _ => one_pos) hu
  have unit (u : V n) (hu : Mass u) : Prob (c u • u) := by
    refine ⟨fun i => mul_nonneg (pos u hu).le (hu.1 i), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (inv_pos.mp (pos u hu)).ne'
  have same (u : V n) (hu : Mass u) : first a b (c u • u) = first a b u := by
    have t (f : V n) : meter f (c u • u) = c u * meter f u := by
      simp only [meter,Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (c u)]
    rw [first,t,t,mul_div_mul_left _ _ (pos u hu).ne']
    rfl
  have small (i : Fin n) (h : 0 < (c x • x) i) : 0 < x i :=
    pos_of_mul_pos_right h (pos x hx).le
  refine ⟨_,_,unit x hx,unit y hy,fun i j k u v w h l r =>
    hs i j k u v w (small i h) (small j l) (small k r),?_,(same x hx).trans qx,
    (same y hy).trans qy, c x / c y, div_pos (pos x hx) (pos y hy), ?_⟩
  · intro h
    have t := congrArg A h
    rw [map_smul,map_smul,eq] at t
    have e : c x = c y := (smul_left_injective ℝ (ha y hy)) t
    rw [e] at h
    exact ne ((smul_right_injective _ (pos y hy).ne') h)
  · rw [map_smul,map_smul,eq, smul_smul,div_mul_cancel₀ _ (pos y hy).ne']

/-- For five candidates no fixed triple after a fixed first ratio
can certify every sparse target. The competitor may be dense. -/
theorem fixed (a b : V 5) (hb : ∀ i, 0 < b i) (A : V 5 →ₗ[ℝ] V 3)
    (ha : Responsive A) : ∃ q, Failure a b A q := by
  let F := fun v => meter a (part v) * meter b (part (-v)) -
    meter a (part (-v)) * meter b (part v)
  have cont : Continuous F := by unfold F meter part; fun_prop
  have odd (v) : F (-v) = -F v := by simp [F]
  obtain ⟨v,nv,kv,hv⟩ := odd_zero A (by decide) F cont odd
  obtain ⟨x,y,eq⟩ := split_mass ha nv kv
  have r : first a b (part v) = first a b (part (-v)) :=
    (div_eq_div_iff (meter_pos hb x).ne' (meter_pos hb y).ne').mpr (sub_eq_zero.mp hv)
  have ne : part v ≠ part (-v) := fun e => nv (by rw [← parts v,e,sub_self])
  have hd (i) : 0 < part v i → ¬0 < part (-v) i := by
    simp [part]
    exact fun h => h.le
  rcases disjoint_small hd with h|h
  · exact ⟨_, normalize ha x y h ne r rfl eq⟩
  · exact ⟨_, normalize ha y x h ne.symm rfl r eq.symm⟩

assert_kernel_only split_mass
assert_kernel_only disjoint_small
assert_kernel_only normalize
assert_kernel_only fixed
end TetraStereo.Engine.RingContactOdd
end
