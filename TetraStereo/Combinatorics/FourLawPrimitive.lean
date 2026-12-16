import TetraStereo.Combinatorics.FourLawRepeat

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 245000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

variable {m : ℕ} [NeZero m]

def Repeats (h : m ∣ n) (w : ZMod n → Bool) :=
  ∃ x : ZMod m → Bool, w = x ∘ ZMod.castHom h (ZMod m)

def Primitive (w : ZMod n → Bool) :=
  ∀ m : ℕ, [NeZero m] → ∀ h : m ∣ n, m < n → ¬ Repeats h w

theorem same_block (eq : scans 2 w = scans 2 v) (h : m ∣ n)
    (rp : Repeats h w) : Repeats h v := by
  obtain ⟨x,rfl⟩ := rp
  let π := ZMod.castHom h (ZMod m)
  choose g hg using onto h
  refine ⟨v ∘ g,?_⟩
  funext i
  let j := g (π i)
  have same : π j = π i := hg _
  let f := fun y : ZMod n → Bool => (raw i y - raw j y) * (raw i y - raw j y)
  have a : Order raw 1 (fun y => raw i y - raw j y) := (Order.point i).sub (Order.point j)
  have z := unit_pool eq (show Order raw 2 f from a.mul a)
  rw [← views_sum,← views_sum] at z
  have no : ∑ r ∈ frames n, f (view (x ∘ π) r) = 0 := by
    refine sum_eq_zero ?_
    rintro ⟨d,b,c⟩ _
    cases c <;> simp [f,view,raw,flip,step,map_add,map_mul,same]
  rw [no] at z
  have t := (sum_eq_zero_iff_of_nonneg (s := frames n)
    (f := fun r => f (view v r)) (fun _ _ => mul_self_nonneg _)).mp z.symm
  have zero := t (1,0,false)
    (mem_product.mpr ⟨(mem_generators _).mpr ⟨1,rfl⟩,by simp⟩)
  change v i = v j
  have idv : view v (1,0,false) = v := by funext j; simp [view,step]
  rw [idv] at zero
  unfold f at zero
  by_contra bad
  have hne : raw i v ≠ raw j v := by
    unfold raw
    revert bad
    cases v i <;> cases v j <;> norm_num
  exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne) zero

theorem same_primitive (eq : scans 2 w = scans 2 v) (h : Primitive w) : Primitive v :=
  fun m _ d l t => h m d l (same_block eq.symm d t)

/-- Testing just primitive pairs at every divisor suffices, for k ≥ 2. -/
def PrimitiveTest (n k : ℕ) : Prop :=
  ∀ m : ℕ, [NeZero m] → m ∣ n → ∀ x y : ZMod m → Bool,
    Primitive x → Primitive y → scans k x = scans k y → x ∈ views y

theorem primitive_cutoff (two : 2 ≤ k) : orderAt n ≤ k ↔ PrimitiveTest n k := by
  constructor
  · exact fun h m _ d x y _ _ => cutoff.mp ((divides d).trans h) x y
  suffices aux : ∀ r : ℕ, [NeZero r] → PrimitiveTest r k → Resolves r k from
    fun h => cutoff.mpr (aux n h)
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro instR test x y eq
    have a := project_scans two eq
    by_cases pr : Primitive x
    · exact test r dvd_rfl x y pr (same_primitive a pr) eq
    unfold Primitive at pr
    push Not at pr
    obtain ⟨m,inst,d,l,b⟩ := pr
    letI : NeZero m := inst
    obtain ⟨u,rfl⟩ := b
    obtain ⟨v,rfl⟩ := same_block a d ⟨u,rfl⟩
    have smaller := ih m l (fun t _ dt => test t (dt.trans d))
    have z := smaller u v ((repeat_iff d).mp eq)
    exact cap r _ _ ((repeat_iff d).mpr (view_eq z _))

assert_kernel_only same_block
assert_kernel_only primitive_cutoff

end Law

end
end TetraStereo.Four
