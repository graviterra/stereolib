import FusedVacancyWeights

/-! Two odd carbon circuits share the edge 0--2k on a perimeter of length
2(k+l). A written dianion has two distinct vacancies and otherwise paired
atoms. No mixture of these drawings has the additive uniform CIP marginals. -/
namespace FusedDianionMarginals
open FusedVacancyWeights
open scoped BigOperators

def graph (k l : Nat) := perimeter (2*(k+l)) ++ [(0,2*k)]

def ends (bonds : List Edge) := bonds.flatMap (fun (a,b) => [a,b])

structure Drawing (k l : Nat) (vac : List Nat) (bonds : List Edge) : Prop where
  partition : (List.range (2*(k+l))).Perm (vac ++ ends bonds)
  size : bonds.length + 1 = k+l
  edges : ∀ e ∈ bonds, e ∈ graph k l ∨ e.swap ∈ graph k l

private def oddSite (x : Nat) := decide (x%2 = 1)

private theorem half_odd (n : Nat) : (List.range (2*n)).countP oddSite = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega,List.range_succ,List.range_succ]
    simp [List.countP_append,oddSite] at ih ⊢
    omega

private theorem edge_bound {k l} (e : Edge) (h : e ∈ graph k l) :
    ¬ (e.1%2 = 1 ∧ e.2%2 = 1) := by
  rcases List.mem_append.mp h with hp | hc
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have bound := List.mem_range.mp hi
    change ¬ (i%2 = 1 ∧ ((i+1)%(2*(k+l)))%2 = 1)
    by_cases eq : i+1 = 2*(k+l)
    · simp [eq]
    · rw [Nat.mod_eq_of_lt (show i+1 < 2*(k+l) by omega)]
      omega
  · simp only [List.mem_singleton] at hc
    simp [hc]

private theorem endpoint_bound {k l} (es : List Edge)
    (edges : ∀ e ∈ es, e ∈ graph k l ∨ e.swap ∈ graph k l) :
    (ends es).countP oddSite ≤ es.length := by
  induction es with
  | nil => simp [ends]
  | cons e es ih =>
    have rem := ih fun x hx => edges x (by simp [hx])
    have h : ¬ (e.1%2 = 1 ∧ e.2%2 = 1) := by
      rcases edges e (by simp) with direct | rev
      · exact edge_bound e direct
      · exact fun h => edge_bound _ rev ⟨h.2,h.1⟩
    change (e.1 :: e.2 :: ends es).countP oddSite ≤ es.length + 1
    by_cases a : e.1%2 = 1 <;> by_cases b : e.2%2 = 1 <;> simp [oddSite,a,b] at * <;> omega

theorem odd_vacancy {k l vac es} (d : Drawing k l vac es) :
    ∃ i < k+l, 2*i+1 ∈ vac := by
  have eq := d.partition.countP_eq oddSite
  rw [half_odd,List.countP_append] at eq
  have bound := endpoint_bound es d.edges
  have size := d.size
  have pos : 0 < vac.countP oddSite := by omega
  obtain ⟨v,mem,h⟩ := List.countP_pos_iff.mp pos
  have hv := List.mem_range.mp (d.partition.mem_iff.mpr (List.mem_append_left _ mem))
  have par : v%2 = 1 := of_decide_eq_true h
  exact ⟨v/2,by omega,by rwa [show 2*(v/2)+1 = v by omega]⟩

/-- Marginals prescribed by adding one uniform vacancy on each incident
ring. Junctions 0 and 2k belong to both rings. -/
def share (k l x : Nat) : ℚ :=
  if x ≥ 2*(k+l) then 0 else
  (if x ≤ 2*k then 1/(2*(k : ℚ)+1) else 0) +
  (if x = 0 ∨ 2*k ≤ x then 1/(2*(l : ℚ)+1) else 0)

theorem source_total (k l : Nat) :
    ∑ i ∈ Finset.range (k+l), share k l (2*i+1) =
      (k : ℚ)/(2*k+1) + (l : ℚ)/(2*l+1) := by
  rw [Finset.sum_range_add]
  have left : ∀ i ∈ Finset.range k, share k l (2*i+1) = 1/(2*(k : ℚ)+1) := by
    intro i hi
    have := Finset.mem_range.mp hi
    simp [share,show ¬2*i+1 ≥ 2*(k+l) by omega,show 2*i+1 ≤ 2*k by omega,show ¬2*k ≤ 2*i+1 by omega]
  have right : ∀ i ∈ Finset.range l, share k l (2*(k+i)+1) = 1/(2*(l : ℚ)+1) := by
    intro i hi
    have := Finset.mem_range.mp hi
    simp [share,show ¬2*(k+i)+1 ≥ 2*(k+l) by omega,show ¬2*(k+i)+1 ≤ 2*k by omega,show 2*k ≤ 2*(k+i)+1 by omega]
  rw [Finset.sum_congr rfl left,Finset.sum_congr rfl right]
  simp [div_eq_mul_inv]

theorem source_below_one (k l : Nat) :
    ∑ i ∈ Finset.range (k+l), share k l (2*i+1) < 1 := by
  rw [source_total]
  have below (n : Nat) : (n : ℚ)/(2*n+1) < 1/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith [below k,below l]

/-- Every distribution assigns at least its total mass in expected
vacancies to the odd perimeter sites. This holds with arbitrary real weights. -/
theorem odd_mass {K ι : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k l : Nat) (ds : Finset ι) (w : ι → K) (vac : ι → List Nat) (bonds : ι → List Edge)
    (draw : ∀ d ∈ ds, Drawing k l (vac d) (bonds d)) (nonneg : ∀ d ∈ ds, 0 ≤ w d) :
    ∑ d ∈ ds, w d ≤ ∑ i ∈ Finset.range (k+l), ∑ d ∈ ds, if 2*i+1 ∈ vac d then w d else 0 := by
  have covers (d) (hd : d ∈ ds) :
      w d ≤ ∑ i ∈ Finset.range (k+l), if 2*i+1 ∈ vac d then w d else 0 := by
    obtain ⟨i,hi,hv⟩ := odd_vacancy (draw d hd)
    have lb := Finset.single_le_sum (f := fun j => if 2*j+1 ∈ vac d then w d else 0)
      (fun j (_ : j ∈ Finset.range (k+l)) => by by_cases h : 2*j+1 ∈ vac d <;> simp [h,nonneg d hd]) (Finset.mem_range.mpr hi)
    simpa [hv] using lb
  simpa only [Finset.sum_comm (s := ds)] using Finset.sum_le_sum covers

/-- Even a correlated distribution on ordinary drawings cannot produce the
additive shares. The ring-specific naming convention lies outside this
convex hull even when the weights may be arbitrary real numbers. -/
theorem no_mixture {ι : Type} (k l : Nat) (ds : Finset ι) (w : ι → ℝ)
    (vac : ι → List Nat) (bonds : ι → List Edge)
    (draw : ∀ d ∈ ds, Drawing k l (vac d) (bonds d))
    (nonneg : ∀ d ∈ ds, 0 ≤ w d) (total : ∑ d ∈ ds, w d = 1) :
    ¬ ∀ x < 2*(k+l), (∑ d ∈ ds, if x ∈ vac d then w d else 0) = (share k l x : ℝ) := by
  intro same
  have lb := odd_mass k l ds w vac bonds draw nonneg
  have eq := Finset.sum_congr (s₁ := Finset.range (k+l)) rfl (fun i h =>
    same (2*i+1) (by have := Finset.mem_range.mp h; omega))
  rw [total,eq] at lb
  have lt : (∑ i ∈ Finset.range (k+l), (share k l (2*i+1) : ℝ)) < 1 := by
    exact_mod_cast source_below_one k l
  exact (not_lt_of_ge lb) lt

/-- For lengths m and n the missing vacancy mass is 1/(2m) + 1/(2n). -/
theorem deficit (k l : Nat) :
    1 - ∑ i ∈ Finset.range (k+l), share k l (2*i+1) =
      1/(2*(2*(k : ℚ)+1)) + 1/(2*(2*(l : ℚ)+1)) := by
  rw [source_total]
  have split (a : Nat) : (1/2 : ℚ) - a/(2*a+1) = 1/(2*(2*a+1)) := by
    field_simp
    ring
  linarith [split k,split l]

/-- A coupling that selects endpoints from the two rings can fail arbitrarily
on forbidden pairs. The weight of even/even pairs is at least the deficit
when the two individual selections have the prescribed uniform marginals. -/
theorem forbidden_mass {ι : Type} (k l : Nat) (ds : Finset ι) (w : ι → ℚ) (a b : ι → Nat)
    (nonneg : ∀ d ∈ ds, 0 ≤ w d) (total : ∑ d ∈ ds, w d = 1)
    (left : (∑ d ∈ ds, if (a d)%2 = 1 then w d else 0) = (k : ℚ)/(2*k+1))
    (right : (∑ d ∈ ds, if (b d)%2 = 1 then w d else 0) = (l : ℚ)/(2*l+1)) :
    1/(2*(2*(k : ℚ)+1)) + 1/(2*(2*(l : ℚ)+1)) ≤
      ∑ d ∈ ds, if (a d)%2 ≠ 1 ∧ (b d)%2 ≠ 1 then w d else 0 := by
  have point (d) (hd : d ∈ ds) : w d ≤
      (if (a d)%2 = 1 then w d else 0) + (if (b d)%2 = 1 then w d else 0) +
      (if (a d)%2 ≠ 1 ∧ (b d)%2 ≠ 1 then w d else 0) := by
    by_cases ha : (a d)%2 = 1 <;> by_cases hb : (b d)%2 = 1 <;> simp [ha,hb,nonneg d hd]
  have lb := Finset.sum_le_sum point
  rw [total,Finset.sum_add_distrib,Finset.sum_add_distrib,left,right] at lb
  rw [← deficit,source_total]
  linarith

theorem even_pair_impossible {k l a b es} (ha : a%2 ≠ 1) (hb : b%2 ≠ 1) :
    ¬ Drawing k l [a,b] es := by
  intro d
  obtain ⟨i,_,hi⟩ := odd_vacancy d
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

end FusedDianionMarginals
assert_kernel_only FusedDianionMarginals.odd_vacancy
assert_kernel_only FusedDianionMarginals.source_total
assert_kernel_only FusedDianionMarginals.no_mixture
assert_kernel_only FusedDianionMarginals.deficit
assert_kernel_only FusedDianionMarginals.forbidden_mass
assert_kernel_only FusedDianionMarginals.even_pair_impossible
assert_kernel_only FusedDianionMarginals.odd_mass
