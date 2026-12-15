import TetraStereo.Combinatorics.UniversalPathReachOrder

/-!
# Choosing the sparse order inside four graph steps

Start each new neighborhood with the current site. If it has at most
four earlier bonded neighbors, include them all. A connected prefix
always has an edge across the boundary of any nonempty proper subset,
so we can fill the remaining slots one edge at a time. There are no
assumptions about the graph beyond the symmetric edges and prefix.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

variable {I : Type} {E : I → I → Prop} {v : ℕ → I} {n i : ℕ}

private def Along (E : I → I → Prop) (k : ℕ) (x y : I) :=
  ∃ m : ℕ, m ≤ k ∧ ∃ w : ℕ → I, Walk E w m ∧ w 0 = x ∧ w m = y

private theorem extend_one {k : ℕ} {x y z : I} (h : Along E k x y) (e : E y z) :
    Along E (k+1) x z := by
  obtain ⟨m,le,w,walk,rfl,rfl⟩ := h
  refine ⟨m+1,by omega,fun t => if t ≤ m then w t else z,?_,by simp,by simp⟩
  intro t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with a | rfl
  · simp only [if_pos a.le,if_pos (show t+1 ≤ m from a)]
    exact walk t a
  simpa using e

theorem crossing (sym : ∀ x y, E x y → E y x) (ord : Prefix E v n) (hi : i < n)
    (t : Finset ℕ) (has : ∃ j ∈ t, j ≤ i) (small : t.card ≤ i) :
    ∃ a ∈ t, ∃ b ≤ i, b ∉ t ∧ E (v a) (v b) := by
  by_contra! closed
  have same (a b : ℕ) (ha : a ≤ i) (hb : b ≤ i) (e : E (v a) (v b)) : a ∈ t ↔ b ∈ t :=
    ⟨fun h => by_contra fun bad => closed a h b hb bad e,
     fun h => by_contra fun bad => closed b h a ha bad (sym _ _ e)⟩
  have all (a : ℕ) (ha : a ≤ i) : a ∈ t ↔ 0 ∈ t := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      rcases Nat.eq_zero_or_pos a with rfl | pos
      · rfl
      obtain ⟨b,lt,e⟩ := ord a (by omega) pos
      exact (same a b ha (by omega) e).trans (ih b lt (by omega))
  obtain ⟨z,hz,le⟩ := has
  have full : Finset.range (i+1) ⊆ t :=
    fun a h => (all a (Nat.le_of_lt_succ (Finset.mem_range.mp h))).mpr ((all z le).mp hz)
  have bound := Finset.card_le_card full
  rw [Finset.card_range] at bound
  omega

private theorem grow (sym : ∀ x y, E x y → E y x) (ord : Prefix E v n) (hi : i < n)
    (s : Finset ℕ) (sub : s ⊆ Finset.range i)
    (edges : ∀ a ∈ s, E (v i) (v a)) (k : ℕ) (large : s.card ≤ k) (small : k ≤ i) :
    ∃ t : Finset ℕ, i ∈ t ∧ s ⊆ t ∧ t ⊆ Finset.range (i+1) ∧
      t.card = k+1 ∧ ∀ j ∈ t, Along E k (v i) (v j) := by
  induction k, large using Nat.le_induction with
  | base =>
    have fresh : i ∉ s := fun h => Nat.lt_irrefl i (Finset.mem_range.mp (sub h))
    refine ⟨insert i s,Finset.mem_insert_self ..,Finset.subset_insert ..,?_,
      Finset.card_insert_of_notMem fresh,?_⟩
    · intro j h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (sub h)))
    intro j h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨0,Nat.zero_le _,fun _ => v j,fun _ h => (Nat.not_lt_zero _ h).elim,rfl,rfl⟩
    refine ⟨1,Finset.card_pos.mpr ⟨j,h⟩,fun t => if t = 0 then v i else v j,?_,rfl,rfl⟩
    intro t ht
    have zero : t = 0 := by omega
    subst t
    exact edges j h
  | succ k _ ih =>
    obtain ⟨t,has,seed,within,count,near⟩ := ih (by omega)
    obtain ⟨a,ha,b,hb,fresh,e⟩ := crossing sym ord hi t ⟨i,has,le_rfl⟩ (by omega)
    refine ⟨insert b t,Finset.mem_insert_of_mem has,seed.trans (Finset.subset_insert ..),?_,
      by rw [Finset.card_insert_of_notMem fresh,count],?_⟩
    · intro c hc
      rcases Finset.mem_insert.mp hc with rfl | h
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hb)
      exact within h
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | h
    · exact extend_one (near a ha) e
    obtain ⟨m,le,other⟩ := near c h
    exact ⟨m,by omega,other⟩

noncomputable def previous (E : I → I → Prop) (v : ℕ → I) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range i).filter (fun j => E (v i) (v j))

theorem previous_iff {j : ℕ} : j ∈ previous E v i ↔ j < i ∧ E (v i) (v j) := by
  classical
  simp [previous]

def KeepsBonds (E : I → I → Prop) (v : ℕ → I) (n : ℕ) (q : ℕ → Finset ℕ) :=
  ∀ i < n, (previous E v i).card ≤ 4 → previous E v i ⊆ q i

theorem local_plan (sym : ∀ x y, E x y → E y x) (ord : Prefix E v n) :
    ∃ q, Plan n q ∧ ReadPlan (Near E 4) v n q ∧ KeepsBonds E v n q := by
  have choose (i : ℕ) : ∃ a : Finset ℕ, i < n →
      (a ⊆ Finset.range i ∧ a.card = min i 4) ∧ (∀ j ∈ a, Near E 4 (v i) (v j)) ∧
      ((previous E v i).card ≤ 4 → previous E v i ⊆ a) := by
    by_cases hi : i < n
    · let s := if (previous E v i).card ≤ 4 then previous E v i else ∅
      have edge (j) (h : j ∈ s) : j < i ∧ E (v i) (v j) := by
        unfold s at h
        split at h
        · exact previous_iff.mp h
        simp at h
      have sub : s ⊆ Finset.range i := fun j h => Finset.mem_range.mpr (edge j h).1
      have small : s.card ≤ 4 := by
        unfold s
        split
        · assumption
        simp
      have lim : s.card ≤ i := by simpa using Finset.card_le_card sub
      obtain ⟨t,has,seed,within,count,near⟩ := grow sym ord hi s sub
        (fun j h => (edge j h).2) (min i 4) (le_min lim small) (min_le_left ..)
      refine ⟨t.erase i,fun _ => ⟨⟨?_,by rw [Finset.card_erase_of_mem has,count,Nat.add_sub_cancel]⟩,
        ?_,?_⟩⟩
      · intro j hj
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        have lt := Finset.mem_range.mp (within mem)
        exact Finset.mem_range.mpr (by omega)
      · intro j hj
        obtain ⟨m,le,w,walk,x,y⟩ := near j (Finset.mem_of_mem_erase hj)
        exact ⟨m,le.trans (min_le_right ..),w,walk,.inl ⟨x,y⟩⟩
      intro allowed j hj
      refine Finset.mem_erase.mpr ⟨(previous_iff.mp hj).1.ne,seed ?_⟩
      simpa only [s,if_pos allowed] using hj
    exact ⟨∅,fun h => (hi h).elim⟩
  choose q h using choose
  exact ⟨q,fun i hi => (h i hi).1,fun i hi => (h i hi).2.1,fun i hi => (h i hi).2.2⟩

assert_kernel_only crossing
assert_kernel_only previous_iff
assert_kernel_only local_plan
variable {B : I → I → I → I → Prop} {R : I → I → Prop} {q : ℕ → Finset ℕ}

theorem plan_bases (plan : Plan n q) (uniq : Unique v n)
    (free : ∀ a b c d, Distinct4 a b c d → B a b c d) : PlanBases B v n q := by
  intro i hi big
  obtain ⟨sub,card⟩ := plan i hi
  rw [min_eq_right big] at card
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,h⟩ := Finset.card_eq_four.mp card
  have diff {x y : ℕ} (hx : x ∈ q i) (hy : y ∈ q i) (ne : x ≠ y) :
      v x ≠ v y :=
    fun e => ne (uniq x y ((Finset.mem_range.mp (sub hx)).trans hi)
      ((Finset.mem_range.mp (sub hy)).trans hi) e)
  have ha : a ∈ q i := by simp [h]
  have hb : b ∈ q i := by simp [h]
  have hc : c ∈ q i := by simp [h]
  have hd : d ∈ q i := by simp [h]
  exact ⟨a,ha,b,hb,c,hc,d,hd,free _ _ _ _ ⟨diff ha hb ab,diff ha hc ac,
    diff ha hd ad,diff hb hc bc,diff hb hd bd,diff hc hd cd⟩⟩

/-- For a unique connected-prefix enumeration, every pair is forced by
the selected readings. A preceding bond is selected whenever there are
at most four such bonds at its later endpoint. -/
theorem connected_order (symE : ∀ x y, E x y → E y x) (ord : Prefix E v n)
    (lists : Lists v n) (uniq : Unique v n) (size : 4 ≤ n)
    (free : ∀ a b c d, Distinct4 a b c d → B a b c d) :
    ∃ q, Plan n q ∧ ReadPlan (Near E 4) v n q ∧ KeepsBonds E v n q ∧
      (selected n q).card = 4*n-10 ∧ PlanBases B v n q ∧
      ∀ R : I → I → Prop, (∀ x, R x x) → (∀ x y, R x y → R y x) →
        Rule R B → ReadPlan R v n q → ∀ i j, R i j := by
  obtain ⟨q,plan,near,keep⟩ := local_plan symE ord
  have bases := plan_bases plan uniq free
  exact ⟨q,plan,near,keep,selected_count plan size,bases,fun _ refl sym step read =>
    by_order refl sym step lists plan bases read⟩

theorem bonded_selected (keep : KeepsBonds E v n q)
    (degree : ∀ k < n, (previous E v k).card ≤ 4)
    {j : ℕ} (hi : i < n) (hj : j < i) (edge : E (v i) (v j)) :
    (i,j) ∈ selected n q :=
  selected_iff.mpr ⟨hi,keep i hi (degree i hi) (previous_iff.mpr ⟨hj,edge⟩)⟩

assert_kernel_only plan_bases
assert_kernel_only connected_order
assert_kernel_only bonded_selected
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
