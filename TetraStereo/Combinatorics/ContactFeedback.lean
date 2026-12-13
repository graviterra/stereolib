import TetraStereo.Combinatorics.ContactPerturb
import TetraStereo.Combinatorics.ContactSlack

/-! # Feedback through the free half-sums of a signed pair

The same sites carry prescribed half-differences and supply the slack
for parity gates. For a fixed word the number of available half-sums
in each group can depend on the word. Its parity perturbs that gate.
Independent perturbed checks spanning the original check space suffice
for soundness. Disjointness lets all gates choose signs at once.
-/

namespace TetraStereo.Combinatorics.ContactFeedback

open Finset ContactXor ContactSlack ContactPerturb

variable {I J : Type*} {s t d : I → ℤ} {g : ℤ}

def Signs (s t : I → ℤ) := ∀ i, Sign (s i) ∧ Sign (t i)

def Equations (F : J → Finset I) (r : J → ℤ) (g : ℤ) (s t : I → ℤ) :=
  ∀ j, r j = g + ∑ i ∈ F j, U s t i

/-- The free sites are precisely those with zero difference. -/
theorem free_sum (F : Finset I) (ok : Signs s t) (hd : D s t = d) :
    ∑ i ∈ F, U s t i = ∑ i ∈ zeros F d, s i := by
  rw [zeros,sum_filter]
  apply sum_congr rfl
  intro i _
  rw [← hd,D,U]
  obtain ⟨hs,ht⟩ := ok i
  rcases hs with hs | hs <;> rcases ht with ht | ht <;> norm_num [hs,ht]

/-- No bound on the integer potentials is needed in this direction. -/
theorem sound (F : Finset I) (ok : Signs s t) (hd : D s t = d) (hg : Sign g)
    {r : ℤ} (eq : r = g + ∑ i ∈ F, U s t i) :
    r % 2 = 0 ↔ ((zeros F d).card : ℤ) % 2 = 1 := by
  rw [free_sum F ok hd] at eq
  have par := parity (F := zeros F d) (c := fun _ => 1) (s := s)
    (fun _ _ => Or.inl rfl) (fun i _ => (ok i).1)
  simp only [total,one_mul] at par
  rcases hg with rfl | rfl <;> omega

/-- For up to three input bits and one output bit the integer residual
lies in [-1,3]. Zero padding allows fewer inputs. -/
theorem gate_range {x y z w : ℤ} (a : x = 0 ∨ x = 1) (b : y = 0 ∨ y = 1)
    (c : z = 0 ∨ z = 1) (e : w = 0 ∨ w = 1) :
    -1 ≤ x + y + z - w ∧ x + y + z - w ≤ 3 := by omega

/-- An even residual in the bit range is zero or two. Balance each
odd group of free signs to minus or plus one, respectively. Sites not
used as free signs may supply the anchor if their difference permits. -/
theorem simultaneous (F : J → Finset I) (r : J → ℤ)
    (apart : ∀ j k, j ≠ k → Disjoint (F j) (F k))
    (hd : ∀ i, d i = 0 ∨ Sign (d i))
    (bounds : ∀ j, -1 ≤ r j ∧ r j ≤ 3)
    (even : ∀ j, r j % 2 = 0)
    (odd : ∀ j, ((zeros (F j) d).card : ℤ) % 2 = 1) :
    ∃ s t, Signs s t ∧ D s t = d ∧ Equations F r 1 s t ∧
      ∀ i, (∀ j, i ∉ zeros (F j) d) → d i ≠ -1 → s i = 1 := by
  let Z := fun j => zeros (F j) d
  have splitZ (j k) (ne : j ≠ k) : Disjoint (Z j) (Z k) :=
    (apart j k ne).mono (filter_subset _ _) (filter_subset _ _)
  have room (j) : Slack (Z j) (fun _ => 1) d := by
    have zero : zeros (Z j) d = Z j := filter_true_of_mem (fun _ hi => (mem_filter.mp hi).2)
    have sum : total (Z j) (fun _ => 1) d = 0 := by
      refine sum_eq_zero (fun i hi => ?_)
      rw [(mem_filter.mp hi).2,mul_zero]
    refine ⟨odd j, ?_⟩
    rw [sum,zero,abs_zero]
    have h : ((Z j).card : ℤ) % 2 = 1 := odd j
    omega
  let x := fun j => decide (r j = 2)
  obtain ⟨s,t,pairs,eq,anchor⟩ := ContactSlack.simultaneous Z splitZ
    (c := fun _ => 1) (fun _ => Or.inl rfl) hd room x x
  have signs : Signs s t := fun i => ⟨(pairs i).1,(pairs i).2.1⟩
  have diff : D s t = d := funext (fun i => (pairs i).2.2)
  refine ⟨s,t,signs,diff,fun j => ?_,anchor⟩
  rw [free_sum _ signs diff]
  have res := eq j
  have h := bounds j
  have p := even j
  have cases' : r j = 0 ∨ r j = 2 := by omega
  rcases cases' with h | h <;> norm_num [h,x,digit,total,Z] at res ⊢ <;> omega

section Linear

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  [Fintype J] {L B : J → E}

/-- A full-rank perturbation inside the original span has the same span. -/
theorem same_span (inside : ∀ j, B j ∈ space K L)
    (full : LinearIndependent K (fun j => L j + B j)) :
    space K (fun j => L j + B j) = space K L := by
  haveI : FiniteDimensional K (space K L) := Module.Finite.span_of_finite K (Set.finite_range _)
  apply Submodule.eq_of_le_of_finrank_le
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact (space K L).add_mem (Submodule.subset_span ⟨j,rfl⟩) (inside j)
  · exact (finrank_range_le_card L).trans (linearIndependent_iff_card_le_finrank_span.mp full)

/-- Evaluate the checks at a fixed assignment. The unperturbed check is
the parity of the integer residual, and the perturbation is the parity
of one plus the number of free sites. -/
def Models (v : E →ₗ[K] K) (L B : J → E) (F : J → Finset I) (r : J → ℤ) (d : I → ℤ) :=
  (∀ j, v (L j) = if r j % 2 = 0 then 0 else 1) ∧
  (∀ j, v (B j) = if ((zeros (F j) d).card : ℤ) % 2 = 1 then 0 else 1)

variable {v : E →ₗ[K] K} {F : J → Finset I} {r : J → ℤ}

private theorem odd_cast (binary : (1 : K) + 1 = 0) (n : ℕ) :
    (n : K) = if (n : ℤ) % 2 = 1 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,ih]
    split <;> split <;> first | omega | exact binary | exact zero_add _

omit [Fintype J] in
/-- When the indicator of a free site is a linear form plus an offset,
one odd offset sum per group cancels the constant from the anchor. -/
theorem of_offsets (binary : (1 : K) + 1 = 0) (X : I → E) (offset : I → K)
    (row : ∀ j, v (L j) = if r j % 2 = 0 then 0 else 1)
    (site : ∀ j, ∀ i ∈ F j, v (X i) + offset i = if d i = 0 then 1 else 0)
    (flips : ∀ j, ∑ i ∈ F j, offset i = 1) :
    Models v L (fun j => ∑ i ∈ F j, X i) F r d := by
  refine ⟨row,fun j => ?_⟩
  have h := sum_congr (s₁ := F j) rfl (fun i hi => site j i hi)
  rw [sum_add_distrib,flips,sum_boole,odd_cast binary] at h
  rw [map_sum]
  apply add_right_cancel (b := (1 : K))
  rw [h,zeros]
  split
  · exact (zero_add _).symm
  · exact binary.symm

/-- Every integral solution satisfies the original binary checks, for
either sign of the anchor. The check space can be larger than the span
of the gates. -/
theorem recover (binary : (1 : K) + 1 = 0) (inside : ∀ j, B j ∈ space K L)
    (full : LinearIndependent K (fun j => L j + B j))
    (model : Models v L B F r d) (ok : Signs s t) (hd : D s t = d)
    (hg : Sign g) (eq : Equations F r g s t) : ∀ j, v (L j) = 0 := by
  have vanishes : space K L ≤ LinearMap.ker v := by
    rw [← same_span inside full]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    change v (L j + B j) = 0
    simp only [map_add,model.1,model.2,sound (F j) ok hd hg (eq j)]
    split
    · exact zero_add _
    · exact binary
  exact fun j => LinearMap.mem_ker.mp (vanishes (Submodule.subset_span ⟨j,rfl⟩))

/-- Exact signed feedback equations at a bounded assignment with a
designated physical anchor. The evaluation hypotheses include any
fixed bit flips needed to make the perturbations linear. -/
theorem anchored_iff (binary : (1 : K) + 1 = 0) (inside : ∀ j, B j ∈ space K L)
    (full : LinearIndependent K (fun j => L j + B j))
    (model : Models v L B F r d) (apart : ∀ j k, j ≠ k → Disjoint (F j) (F k))
    (hd : ∀ i, d i = 0 ∨ Sign (d i)) (bounds : ∀ j, -1 ≤ r j ∧ r j ≤ 3)
    (k : I) (free : ∀ j, k ∉ zeros (F j) d) (pos : d k ≠ -1) :
    (∀ j, v (L j) = 0) ↔ ∃ s t, Signs s t ∧ D s t = d ∧ Equations F r (s k) s t := by
  constructor
  · intro good
    have vanishes : space K L ≤ LinearMap.ker v :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact LinearMap.mem_ker.mpr (good j))
    have even (j) : r j % 2 = 0 := by
      have h := good j
      rw [model.1] at h
      split at h
      · assumption
      · exact (one_ne_zero h).elim
    have odd (j) : ((zeros (F j) d).card : ℤ) % 2 = 1 := by
      have h := LinearMap.mem_ker.mp (vanishes (inside j))
      rw [model.2] at h
      split at h
      · assumption
      · exact (one_ne_zero h).elim
    obtain ⟨s,t,ok,diff,eq,h⟩ := simultaneous F r apart hd bounds even odd
    exact ⟨s,t,ok,diff,by rw [h k free pos]; exact eq⟩
  · rintro ⟨s,t,ok,diff,eq⟩
    exact recover binary inside full model ok diff (ok k).1 eq

/-- Given one more disjoint dependency than gates, select the physical
groups and fixed offsets before any potentials are evaluated. Each
group uses only supplied sites and has one offset equal to one. -/
theorem design (ind : LinearIndependent K L) (X : I → E) (C : Option J → Finset I)
    (nonempty : ∀ u, (C u).Nonempty)
    (separate : ∀ u w, u ≠ w → Disjoint (C u) (C w))
    (inside : ∀ u, (∑ i ∈ C u, X i) ∈ space K L) :
    ∃ (F : J → Finset I) (offset : I → K),
      (∀ j k, j ≠ k → Disjoint (F j) (F k)) ∧
      (∀ j, ∀ i ∈ F j, ∃ u, i ∈ C u) ∧
      (∀ i, offset i = 0 ∨ offset i = 1) ∧
      (∀ j, ∑ i ∈ F j, offset i = 1) ∧
      (∀ j, (∑ i ∈ F j, X i) ∈ space K L) ∧
      LinearIndependent K (fun j => L j + ∑ i ∈ F j, X i) := by
  classical
  let B := fun u => ∑ i ∈ C u, X i
  obtain ⟨A,size,disj,_,full⟩ := groups ind B
  let F := fun j => (A j).biUnion C
  have apart (j k) (ne : j ≠ k) : Disjoint (F j) (F k) := by
    rw [show F j = (A j).biUnion C from rfl,disjoint_biUnion_left]
    intro u hu
    rw [show F k = (A k).biUnion C from rfl,disjoint_biUnion_right]
    intro w hw
    apply separate
    rintro rfl
    exact disjoint_left.mp (disj _ _ ne) hu hw
  have inhabited (j) : (F j).Nonempty := by
    obtain ⟨u,hu⟩ := card_pos.mp (size j).1
    exact biUnion_nonempty.mpr ⟨u,hu,nonempty u⟩
  choose a ha using inhabited
  let offset := fun i => if ∃ j, a j = i then (1 : K) else 0
  have sum (j) : (∑ i ∈ F j, X i) = ∑ u ∈ A j, B u :=
    sum_biUnion (fun u _ w _ ne => separate u w ne)
  refine ⟨F,offset,apart,?_,?_,?_,?_,?_⟩
  · intro j i hi
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hi
    exact ⟨u,hu⟩
  · intro i
    unfold offset
    split <;> simp
  · intro j
    rw [sum_eq_single_of_mem (a j) (ha j)]
    · exact if_pos ⟨j,rfl⟩
    · intro i hi ne
      apply if_neg
      rintro ⟨k,rfl⟩
      exact disjoint_left.mp (apart k j (fun eq => ne (congrArg a eq))) (ha k) hi
  · intro j
    rw [sum]
    exact (space K L).sum_mem (fun u _ => inside u)
  · simp_rw [sum]
    exact full

/-- One choice of groups and site flips for every assignment, with an
anchor outside the supplied dependencies. Soundness allows arbitrary
integer residuals. Completeness uses only the bit-gate range. -/
theorem all_assignments (binary : (1 : K) + 1 = 0)
    (ind : LinearIndependent K L) (X : I → E) (C : Option J → Finset I)
    (nonempty : ∀ u, (C u).Nonempty)
    (separate : ∀ u w, u ≠ w → Disjoint (C u) (C w))
    (inside : ∀ u, (∑ i ∈ C u, X i) ∈ space K L)
    (k : I) (unused : ∀ u, k ∉ C u) :
    ∃ (F : J → Finset I) (offset : I → K),
      (∀ j l, j ≠ l → Disjoint (F j) (F l)) ∧
      (∀ j, ∀ i ∈ F j, ∃ u, i ∈ C u) ∧
      (∀ i, offset i = 0 ∨ offset i = 1) ∧
      ∀ (v : E →ₗ[K] K) (r : J → ℤ) (d : I → ℤ),
        (∀ j, v (L j) = if r j % 2 = 0 then 0 else 1) →
        (∀ j, ∀ i ∈ F j, v (X i) + offset i = if d i = 0 then 1 else 0) →
        (∀ s t, Signs s t → D s t = d → Equations F r (s k) s t → ∀ j, v (L j) = 0) ∧
        ((∀ j, v (L j) = 0) → (∀ i, d i = 0 ∨ Sign (d i)) → d k ≠ -1 →
          (∀ j, -1 ≤ r j ∧ r j ≤ 3) →
          ∃ s t, Signs s t ∧ D s t = d ∧ Equations F r (s k) s t) := by
  obtain ⟨F,offset,apart,used,bits,flips,inSpan,full⟩ := design ind X C nonempty separate inside
  refine ⟨F,offset,apart,used,bits,fun v r d row site => ?_⟩
  have model := of_offsets binary X offset row site flips
  refine ⟨fun s t ok diff eq => recover binary inSpan full model ok diff (ok k).1 eq, ?_⟩
  intro good hd pos bounds
  have free (j) : k ∉ zeros (F j) d := by
    intro hk
    obtain ⟨u,hu⟩ := used j k (mem_filter.mp hk).1
    exact unused u hu
  exact (anchored_iff binary inSpan full model apart hd bounds k free pos).mp good

end Linear

assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.free_sum
assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.sound
assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.gate_range
assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.simultaneous
assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.same_span
assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.of_offsets
assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.recover
assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.anchored_iff
assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.design
assert_kernel_only TetraStereo.Combinatorics.ContactFeedback.all_assignments

end TetraStereo.Combinatorics.ContactFeedback
