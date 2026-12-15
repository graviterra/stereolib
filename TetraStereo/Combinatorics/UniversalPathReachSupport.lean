import TetraStereo.Combinatorics.UniversalPathReachSigned

/-!
# Radius-three support for both tetrahedra in each comparison

Start at an earlier neighbor of the current site. Grow a connected set
of four in the *earlier* prefix. Its first three and the current site
also form a connected set of four. Thus each of the compared tetrahedra
separately has graph diameter at most three. The two tips may be four
edges apart, which is precisely the missing entry supplied by the sign.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

variable {I : Type} {E : I → I → Prop} {v : ℕ → I} {n i k : ℕ}

private theorem reverse {x y : I} (h : Near E k x y) : Near E k y x := by
  obtain ⟨m,le,w,walk,endpoints⟩ := h
  exact ⟨m,le,w,walk,endpoints.symm⟩

private theorem raise {x y : I} {j : ℕ} (h : Near E j x y) (le : j ≤ k) : Near E k x y := by
  obtain ⟨m,l,other⟩ := h
  exact ⟨m,l.trans le,other⟩

private theorem here (E : I → I → Prop) (k : ℕ) (x : I) : Near E k x x :=
  ⟨0,Nat.zero_le _,fun _ => x,fun _ h => (Nat.not_lt_zero _ h).elim,.inl ⟨rfl,rfl⟩⟩

private theorem follow (sym : ∀ x y, E x y → E y x) {x y z : I}
    (h : Near E k x y) (e : E y z) : Near E (k+1) x z := by
  obtain ⟨m,le,w,walk,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
  · refine ⟨m+1,by omega,fun t => if t ≤ m then w t else z,?_,.inl ⟨by simp,by simp⟩⟩
    intro t ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with a | rfl
    · simp only [if_pos a.le,if_pos (show t+1 ≤ m from a)]
      exact walk t a
    simpa using e
  refine ⟨m+1,by omega,fun t => Nat.casesOn t z w,?_,.inr ⟨rfl,rfl⟩⟩
  intro t ht
  cases t with
  | zero => exact sym _ _ e
  | succ a => exact walk a (by omega)

private theorem within (sym : ∀ x y, E x y → E y x) (ord : Prefix E v n)
    (hi : i < n) : ∀ j ≤ i, Near E i (v i) (v j) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with lt | rfl
    · obtain ⟨a,ha,edge⟩ := ord i hi (by omega)
      have close : Near E (i-1) (v j) (v a) := by
        rcases le_total a j with l | l
        · exact raise (ih j lt (by omega) a l) (by omega)
        exact raise (reverse (ih a ha (by omega) j l)) (by omega)
      exact raise (reverse (follow sym close (sym _ _ edge))) (by omega)
    exact here _ _ _

def Cluster (E : I → I → Prop) (v : ℕ → I) (k : ℕ) (s : Finset ℕ) :=
  ∀ a ∈ s, ∀ b ∈ s, Near E k (v a) (v b)

private theorem extend_cluster (sym : ∀ x y, E x y → E y x)
    {s : Finset ℕ} {a b : ℕ} (cl : Cluster E v k s) (anchor : a ∈ s)
    (edge : E (v a) (v b)) : Cluster E v (k+1) (insert b s) := by
  intro x hx y hy
  rcases Finset.mem_insert.mp hx with rfl | h <;>
    rcases Finset.mem_insert.mp hy with rfl | g
  · exact here _ _ _
  · exact reverse (follow sym (cl y g a anchor) edge)
  · exact follow sym (cl x h a anchor) edge
  exact raise (cl x h y g) (by omega)

/-- Each brace contributes a current tetrahedron and a reference tetrahedron. -/
def LocalBrace (E : I → I → Prop) (v : ℕ → I) (i : ℕ) (u : Brace) :=
  Cluster E v 3 (insert i u.tips) ∧ Cluster E v 3 (insert u.d u.tips)

def LocalComparisons (E : I → I → Prop) (v : ℕ → I) (n : ℕ) (f : ℕ → Brace) :=
  ∀ i < n, 4 ≤ i → LocalBrace E v i (f i)

private theorem extension (sym : ∀ x y, E x y → E y x) (ord : Prefix E v n)
    (hi : i < n) (big : 4 ≤ i) :
    ∃ u : Brace, u.tips ⊆ Finset.range i ∧ u.tips.card = 3 ∧
      u.d < i ∧ u.d ∉ u.tips ∧ LocalBrace E v i u := by
  obtain ⟨a,ha,e⟩ := ord i hi (by omega)
  have cl : Cluster E v 0 {a} := by
    intro x hx y hy
    simp at hx hy
    subst x y
    exact here _ _ _
  have extend (s : Finset ℕ) (mem : a ∈ s) (small : s.card ≤ 3) :
      ∃ x ∈ s, ∃ y < i, y ∉ s ∧ E (v x) (v y) := by
    obtain ⟨x,hx,y,hy,miss,edge⟩ := crossing sym ord
      (show i-1 < n by omega) s ⟨a,mem,by omega⟩ (by omega)
    exact ⟨x,hx,y,by omega,miss,edge⟩
  obtain ⟨x,hx,b,hb,nb,eb⟩ := extend {a} (by simp) (by simp)
  have ab := extend_cluster sym cl hx eb
  have two : (insert b {a} : Finset ℕ).card = 2 := by
    rw [Finset.card_insert_of_notMem nb,Finset.card_singleton]
  obtain ⟨y,hy,c,hc,nc,ec⟩ := extend {b,a} (by simp) (by omega)
  have abc := extend_cluster sym ab hy ec
  have three : ({c,b,a} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem nc,two]
  obtain ⟨z,hz,d,hd,nd,ed⟩ := extend {c,b,a} (by simp) three.le
  refine ⟨⟨c,b,a,d⟩,?_,three,hd,nd,extend_cluster sym abc (show a ∈ ({c,b,a} : Finset ℕ) by simp)
    (sym _ _ e),extend_cluster sym abc hz ed⟩
  intro t ht
  simp only [Brace.tips,Finset.mem_insert,Finset.mem_singleton] at ht
  exact Finset.mem_range.mpr (by omega)

theorem signed_plan (sym : ∀ x y, E x y → E y x) (ord : Prefix E v n) :
    ∃ q f, Plan3 n q f ∧ ReadPlan (Near E 3) v n q ∧ LocalComparisons E v n f := by
  have pick (i : ℕ) : ∃ (s : Finset ℕ) (u : Brace), i < n →
      (s ⊆ Finset.range i ∧ s.card = min i 3) ∧
      (∀ j ∈ s, Near E 3 (v i) (v j)) ∧
      (4 ≤ i → (s = u.tips ∧ u.d < i ∧ u.d ∉ s) ∧ LocalBrace E v i u) := by
    by_cases hi : i < n
    · by_cases big : 4 ≤ i
      · obtain ⟨u,sub,card,lt,ne,locality⟩ := extension sym ord hi big
        exact ⟨u.tips,u,fun _ => ⟨⟨sub,card.trans (by omega)⟩,
          fun j hj => locality.1 i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj),
          fun _ => ⟨⟨rfl,lt,ne⟩,locality⟩⟩⟩
      refine ⟨Finset.range i,⟨0,0,0,0⟩,fun _ => ⟨⟨Finset.Subset.refl _,
        by rw [Finset.card_range]; omega⟩,?_,fun h => (big h).elim⟩⟩
      intro j hj
      exact raise (within sym ord hi j (Finset.mem_range.mp hj).le) (by omega)
    exact ⟨∅,⟨0,0,0,0⟩,fun h => (hi h).elim⟩
  choose q f h using pick
  exact ⟨q,f,⟨fun i hi => (h i hi).1,fun i hi big => ((h i hi).2.2 big).1⟩,
    fun i hi => (h i hi).2.1,fun i hi big => ((h i hi).2.2 big).2⟩

assert_kernel_only signed_plan
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
