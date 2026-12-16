import TetraStereo.Combinatorics.FourReconstruct

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

theorem spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> norm_num [spin]

theorem signed {S : Type} (xs : List S) (u : S → Bool) :
    product xs u = 1 ∨ product xs u = -1 := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons i xs ih =>
    rw [cons_prod]
    rcases ih with h|h <;> cases t : u i <;> simp [spin,h]

/-- Count starts and steps for which the product of k signs is negative.
    Every offset shares one start and one step, including zero steps. -/
def negative (xs : List (ZMod n)) (u : ZMod n → Bool) : ℕ :=
  ∑ d, ∑ a, if product xs (step a d u) = -1 then 1 else 0

theorem count_scan (xs : List (ZMod n)) (u : ZMod n → Bool) :
    scan xs u = (n:ℝ)*n - 2 * negative xs u := by
  have a : (n:ℝ)*n = ∑ _d : ZMod n, ∑ _a : ZMod n, (1:ℝ) := by simp [ZMod.card]
  rw [a,negative,scan]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases signed xs (step b d u) with h|h <;> norm_num [h]

theorem shift (i : ZMod n) (xs : List (ZMod n)) (u : ZMod n → Bool) :
    scan (i::xs) u = scan (0::xs.map (·-i)) u := by
  unfold scan
  apply sum_congr rfl
  intro d _
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight (i*d))]
  refine sum_congr rfl fun a _ => ?_
  have e : step (a+i*d) d u ∘ (·-i) = step a d u := by
    funext j
    change u (a+i*d+(j-i)*d) = u (a+j*d)
    ring_nf
  rw [cons_prod,cons_prod,prod_map]
  simp only [Equiv.coe_addRight,e,step,zero_mul,add_zero]

theorem pad (xs : List (ZMod n)) (t : ℕ) :
    ∃ ys : List (ZMod n), ys.length = xs.length + (t+t) ∧ scan ys = scan xs := by
  induction t with
  | zero => exact ⟨xs,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨ys,hy,eq⟩ := ih
    refine ⟨0::0::ys,by simp only [List.length_cons];omega,?_⟩
    rw [← eq]
    funext u
    simp only [scan,cons_prod,← mul_assoc,spin_sq,one_mul]

/-- The first offset is always zero and the arity is exactly k. -/
def parityCounts (k : ℕ) (u : ZMod n → Bool)
    (xs : {x : List (ZMod n) // x.length + 1 = k}) : ℕ := negative (0::xs.val) u

theorem one_arity (hk : Even k) (pos : 0 < k) :
    parityCounts k w = parityCounts k v ↔ scans k w = scans k v := by
  constructor
  · intro e
    funext t
    obtain ⟨xs,l,b⟩ := t
    obtain ⟨i,hi⟩ := hk
    obtain ⟨j,hj⟩ := b
    obtain ⟨ys,len,eq⟩ := pad xs (i-j)
    change scan xs w = scan xs v
    rw [← eq]
    cases ys with
    | nil => simp only [List.length_nil] at len; omega
    | cons y ys =>
      have a : (ys.map (·-y)).length + 1 = k := by
        rw [List.length_map]; simp only [List.length_cons] at len; omega
      have h : negative (0::ys.map (·-y)) w = negative (0::ys.map (·-y)) v :=
        congrFun e ⟨_,a⟩
      rw [shift,shift y ys v,count_scan,count_scan,h]
  intro e
  funext t
  have a : (0::t.val).length = k := t.property
  have b : scan (0::t.val) w = scan (0::t.val) v :=
    congrFun e (⟨_,a.le,a.symm ▸ hk⟩ : Offsets n k)
  rw [count_scan,count_scan] at b
  change negative (0::t.val) w = negative (0::t.val) v
  exact_mod_cast (show (negative (0::t.val) w : ℝ) = negative (0::t.val) v by linarith)

theorem parity_sharp {P : ℕ → Prop} (s : System n P) (e : ℕ) :
    Reads P e (parityCounts (n := n) 4) ↔ Safe n P e :=
  ⟨required s,fun h => transfer (fun _ _ => (one_arity (by decide) (by decide)).mp)
    ((sharp_scans s e).mpr h)⟩

assert_kernel_only one_arity
assert_kernel_only parity_sharp

end
end TetraStereo.Four
