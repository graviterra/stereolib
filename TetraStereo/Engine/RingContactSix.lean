import TetraStereo.Engine.RingContactOdd

/-!
# Six records defeat even a fully adaptive second triple

Choose the first ratio in the open middle gap, splitting six records 3+3.
At that reading the second acquisition is fixed. In the joint kernel choose
a direction whose two triples of coordinates have the same median. One
orientation then has at most one positive entry on each side. A shared
addition places both parts exactly on the requested first-ratio slice.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingContactSix
open RingContactOdd
abbrev I := Fin 6
abbrev W := V 6

def mid (a b c : ℝ) := max (min a b) (min (max a b) c)
def midL (v : W) := mid (v 0) (v 1) (v 2)
def midR (v : W) := mid (v 3) (v 4) (v 5)
def side (i : I) := decide (i.val < 3)

theorem mid_odd (a b c : ℝ) : mid (-a) (-b) (-c) = -mid a b c := by
  unfold mid
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem mid_small {a b c : ℝ} (h : mid a b c ≤ 0) :
    (a ≤ 0 ∨ b ≤ 0) ∧ (a ≤ 0 ∨ c ≤ 0) ∧ (b ≤ 0 ∨ c ≤ 0) := by
  simp only [mid,max_le_iff,min_le_iff] at h
  exact ⟨h.1,h.2.imp_left And.left,h.2.imp_left And.right⟩

def Thin (x : W) : Prop := ∀ i j, 0 < x i → 0 < x j → side i = side j → i = j

theorem thin {v : W} (l : midL v ≤ 0) (r : midR v ≤ 0) : Thin (part v) := by
  obtain ⟨a,b,c⟩ := mid_small l
  obtain ⟨d,e,f⟩ := mid_small r
  intro i j hi hj eq
  simp [part] at hi hj
  fin_cases i <;> fin_cases j <;> first | rfl | exact (absurd eq (by decide)) |
    (norm_num at hi hj; grind)

theorem balanced (A : W →ₗ[ℝ] V 4) :
    ∃ v, v ≠ 0 ∧ A v = 0 ∧ Thin (part v) := by
  let F (v : W) := midL v - midR v
  have cont : Continuous F := by unfold F midL midR mid; fun_prop
  have odd (v) : F (-v) = -F v := by simp [F,midL,midR,mid_odd]; ring
  obtain ⟨v,nv,kv,t⟩ := odd_zero A (by decide) F cont odd
  have h := sub_eq_zero.mp t
  rcases le_total (midL v) 0 with l|l
  · exact ⟨v,nv,kv,thin l (h ▸ l)⟩
  · refine ⟨-v,neg_ne_zero.mpr nv,by rw [map_neg,kv,neg_zero],thin ?_ ?_⟩
    · simpa [midL,mid_odd] using (show -midL v ≤ 0 from neg_nonpos.mpr l)
    · simpa [midR,mid_odd] using (show -midR v ≤ 0 from neg_nonpos.mpr (h ▸ l))

theorem small {x : W} (t : Thin x) : Small x := by
  intro i j k ij ik jk pi pj pk
  have u := mt (t i j pi pj) ij
  have v := mt (t i k pi pk) ik
  have w := mt (t j k pj pk) jk
  cases hi : side i <;> cases hj : side j <;> cases hk : side k <;>
    simp_all only [not_true_eq_false]


/-- The occupied slot on a side, or any slot there when the side is empty. -/
theorem slot {x : W} (t : Thin x) (b : Bool) :
    ∃ i, side i = b ∧ ∀ j, side j = b → 0 < x j → j = i := by
  by_cases h : ∃ i, side i = b ∧ 0 < x i
  · obtain ⟨i,hb,hi⟩ := h
    exact ⟨i,hb,fun j e p => t j i p hi (e.trans hb.symm)⟩
  · have ex : ∃ i, side i = b := by
      cases b
      · exact ⟨4,rfl⟩
      · exact ⟨0,rfl⟩
    obtain ⟨i,hi⟩ := ex
    exact ⟨i,hi,fun j e p => (h ⟨j,e,p⟩).elim⟩

def addAt (i : I) (c : ℝ) : W := fun j => if j = i then c else 0

theorem preserve {x : W} (t : Thin x) {i : I}
    (occ : ∀ j, side j = side i → 0 < x j → j = i) (c : ℝ) : Thin (x + addAt i c) := by
  intro j k hj hk e
  by_cases a : j = i
  · subst j
    by_contra h
    exact h ((occ k e.symm (by simpa [addAt,Ne.symm h] using hk)).symm)
  · have jpos : 0 < x j := by simpa [addAt,a] using hj
    by_cases b : k = i
    · subst k
      exact occ j e jpos
    exact t j k jpos (by simpa [addAt,b] using hk) e

theorem pad (h x : W) (split : ∀ i, if side i then h i < 0 else 0 < h i) (t : Thin x) :
    ∃ u : W, (∀ i, 0 ≤ u i) ∧ Thin (x + u) ∧ meter h u = -meter h x := by
  obtain ⟨i,hi,occ⟩ := slot t (decide (0 ≤ meter h x))
  have s := split i
  rw [hi] at s
  simp only [decide_eq_true_eq] at s
  have pos : 0 ≤ -meter h x / h i ∧ h i ≠ 0 := by
    split at s
    · rename_i p
      exact ⟨div_nonneg_of_nonpos (neg_nonpos.mpr p) s.le,s.ne⟩
    · rename_i p
      exact ⟨div_nonneg (neg_nonneg.mpr (le_of_not_ge p)) s.le,s.ne'⟩
  refine ⟨addAt i (-meter h x / h i),fun j => ?_,preserve t (by rw [hi]; exact occ) _,?_⟩
  · unfold addAt
    split
    · exact pos.1
    · exact le_rfl
  · simp [meter,addAt,Finset.sum_ite_eq',mul_div_cancel₀ _ pos.2]

theorem add_mass {x u : W} (hx : Mass x) (hu : ∀ i, 0 ≤ u i) : Mass (x + u) := by
  refine ⟨fun i => add_nonneg (hx.1 i) (hu i),fun he => hx.2 ?_⟩
  funext i
  have eq : x i + u i = 0 := congrFun he i
  change x i = 0
  exact le_antisymm (by linarith only [eq,hu i]) (hx.1 i)

def joint (A : W →ₗ[ℝ] V 3) (h : W) : W →ₗ[ℝ] V 4 where
  toFun v := Fin.cons (meter h v) (A v)
  map_add' v w := by
    funext i
    cases i using Fin.cases <;> simp [meter,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    cases i using Fin.cases <;> simp [meter,Finset.mul_sum,mul_left_comm c]

theorem joint_eq {A : W →ₗ[ℝ] V 3} {v h : W} (e : joint A h v = 0) :
    meter h v = 0 ∧ A v = 0 := by
  refine ⟨congrFun e 0,?_⟩
  funext i
  simpa [joint] using congrFun e i.succ


/-- Even an arbitrary discontinuous policy for selecting the triple
must fail at each first reading with three strict signs on either side. -/
theorem ceiling (a b : W) (hb : ∀ i, 0 < b i)
    (policy : ℝ → W →ₗ[ℝ] V 3) (q : ℝ) (ha : Responsive (policy q))
    (split : ∀ i, if side i then a i < q * b i else q * b i < a i) :
    Failure a b (policy q) q := by
  let h : W := fun i => a i - q * b i
  have signs : ∀ i, if side i then h i < 0 else 0 < h i := by
    intro i
    simpa only [h,sub_neg,sub_pos] using split i
  obtain ⟨v,nv,kv,t⟩ := balanced (joint (policy q) h)
  obtain ⟨e,k⟩ := joint_eq kv
  obtain ⟨mx,my,same⟩ := split_mass ha nv k
  have equal : meter h (part v) = meter h (part (-v)) := by
    rw [← sub_eq_zero]
    calc
      _ = meter h (part v - part (-v)) := by
        simp only [meter,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      _ = 0 := by rw [parts,e]
  obtain ⟨u,nn,ht,hu⟩ := pad h (part v) signs t
  have left := add_mass mx nn
  have right := add_mass my nn
  have after (z : W) (m : Mass (z + u)) (eq : meter h z = meter h (part v)) :
      first a b (z + u) = q := by
    apply (div_eq_iff (meter_pos hb m).ne').mpr
    rw [← sub_eq_zero]
    calc
      _ = meter h (z + u) := by
        simp only [meter,h,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]
      _ = meter h z + meter h u := by
        simp only [meter,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      _ = 0 := by rw [eq,hu,add_neg_cancel]
  refine normalize ha left right (small ht) ?_ (after _ left rfl) (after _ right equal.symm) ?_
  · exact fun he => nv (by rw [← parts v,add_right_cancel he,sub_self])
  · rw [map_add,map_add,same]

assert_kernel_only mid_odd
assert_kernel_only thin
assert_kernel_only balanced
assert_kernel_only pad
assert_kernel_only ceiling
end TetraStereo.Engine.RingContactSix
end
