import TetraStereo.Combinatorics.UniversalMolPortSplit

/-!
# One closed walk for a family of return tests under fixed shifts

A relation may block a move but cannot change its assigned displacement.
A successful word returning anywhere therefore acts as the identity
wherever defined. Concatenate these partial identities until reaching
a word whose net displacement rules out every return. The construction
depends on the shifts alone, never on a search for starting states.
The state group need not be finite or commutative.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {E I G : Type}

section Group
variable [AddGroup I] (R : E → I → I → Prop) (label : E → I)

private noncomputable def addStep : E × Bool → I → Option I := by
  classical
  exact fun a i =>
    if a.2 then
      let j := -label a.1 + i
      if R a.1 j i then some j else none
    else
      let j := label a.1 + i
      if R a.1 i j then some j else none

private theorem addForward (e : E) (i j : I) :
    addStep R label (e,false) i = some j ↔ R e i j ∧ label e = j - i := by
  rw [eq_sub_iff_add_eq]
  by_cases h : label e + i = j <;> simp [addStep,h]

private theorem addBackward (e : E) (i j : I) :
    addStep R label (e,true) j = some i ↔ R e i j ∧ label e = j - i := by
  have eq : -label e + j = i ↔ label e = j - i := by
    rw [neg_add_eq_iff_eq_add,eq_sub_iff_add_eq]
    exact eq_comm
  rw [← eq]
  by_cases h : -label e + j = i <;> simp [addStep,h]

private noncomputable def additive : System E I where
  step := addStep R label
  back := by
    rintro ⟨e,_|_⟩ i j
    · exact (addForward R label e i j).trans (addBackward R label e i j).symm
    exact (addBackward R label e j i).trans (addForward R label e j i).symm

/-- Use left translations as labels, including on infinite state spaces. -/
noncomputable def splitAdd : Split R I where
  choice := additive R
  covers l e i j h := ((addForward R l e i j).mp h).1
  exact_choice x y h := by
    refine ⟨fun e => y e - x e,fun e => ?_,?_⟩
    · exact (addForward R (fun t => y t - x t) e (x e) (y e)).mpr ⟨h e,rfl⟩
    exact fun l hl => funext fun e => ((addForward R l e _ _).mp (hl e)).2

theorem splitAdd_iff (e : E) (i j : I) :
    ((splitAdd R).choice label).step (e,false) i = some j ↔
      R e i j ∧ label e = j - i :=
  addForward R label e i j

end Group

/-- If a word fixes one site, it fixes every site where it succeeds. -/
def RigidReturns (p : System E I) : Prop :=
  ∀ (w : Word E) (i j k : I), run p w i = some i → run p w j = some k → j = k

section Shift
variable [AddGroup G] (label : E → G)

/-- Words act from the left, so the first move is the rightmost summand. -/
def net : Word E → G
  | [] => 0
  | a :: w => net w + (if a.2 then -label a.1 else label a.1)

/-- Only successful steps need to respect the prescribed shifts. -/
def Shifts (code : I ≃ G) (p : System E I) : Prop :=
  ∀ e i j, p.step (e,false) i = some j → label e = code j - code i

variable {label} {code : I ≃ G} {p : System E I}

theorem Shifts.endpoint (s : Shifts label code p) {w : Word E} {i j : I}
    (h : run p w i = some j) : net label w + code i = code j := by
  induction w generalizing i with
  | nil => simpa [net,run] using h
  | cons a w ih =>
    rw [run,Option.bind_eq_some_iff] at h
    obtain ⟨k,e,t⟩ := h
    have step : (if a.2 then -label a.1 else label a.1) + code i = code k := by
      rcases a with ⟨a,_|_⟩
      · exact eq_sub_iff_add_eq.mp (s a i k e)
      change -label a + code i = code k
      have d := s a k i ((p.back (a,true) i k).mp e)
      exact neg_add_eq_iff_eq_add.mpr (eq_sub_iff_add_eq.mp d).symm
    rw [net,add_assoc,step]
    exact ih t

theorem Shifts.fixed (s : Shifts label code p) {w : Word E} {i : I}
    (h : run p w i = some i) : net label w = 0 :=
  add_right_cancel ((s.endpoint h).trans (zero_add (code i)).symm)

theorem Shifts.rigid (s : Shifts label code p) : RigidReturns p := by
  intro w i j k h e
  have d := s.endpoint e
  rw [s.fixed h,zero_add] at d
  exact code.injective d

variable (label) [DecidableEq G]

/-- Stop after the first nonzero displacement, if one occurs. -/
def combine : List (Word E) → Word E
  | [] => []
  | w :: ws => if net label w = 0 then w ++ combine ws else w

theorem combine_length (xs : List (Word E)) :
    (combine label xs).length ≤ (xs.map List.length).sum := by
  induction xs with
  | nil => simp [combine]
  | cons w ws ih =>
    by_cases e : net label w = 0
    · simpa [combine,e] using Nat.add_le_add_left ih w.length
    simp [combine,e]

variable {label}

theorem Shifts.combine_iff (s : Shifts label code p) (xs : List (Word E)) (i : I) :
    run p (combine label xs) i = some i ↔ ∀ w ∈ xs, run p w i = some i := by
  induction xs with
  | nil => simp [combine,run]
  | cons w ws ih =>
    rw [List.forall_mem_cons,combine]
    split
    · rename_i z
      rw [run_append,Option.bind_eq_some_iff]
      constructor
      · rintro ⟨j,h,t⟩
        have e := s.endpoint h
        rw [z,zero_add] at e
        obtain rfl := code.injective e
        exact ⟨h,ih.mp t⟩
      exact fun h => ⟨i,h.1,ih.mpr h.2⟩
    rename_i nz
    exact iff_of_false (fun h => nz (s.fixed h)) (fun h => nz (s.fixed h.1))

end Shift

section Add
variable [AddGroup I] (R : E → I → I → Prop) (label : E → I)

private theorem add_shifts : Shifts label (Equiv.refl _) ((splitAdd R).choice label) :=
  fun e i j h => ((splitAdd_iff R label e i j).mp h).2

theorem rigid_add : RigidReturns ((splitAdd R).choice label) :=
  (add_shifts R label).rigid

theorem combine_add_iff [DecidableEq I] (xs : List (Word E)) (i : I) :
    run ((splitAdd R).choice label) (combine label xs) i = some i ↔
      ∀ w ∈ xs, run ((splitAdd R).choice label) w i = some i :=
  (add_shifts R label).combine_iff xs i

theorem single_add (xs : List (Word E)) :
    ∃ w : Word E, w.length ≤ (xs.map List.length).sum ∧
      ∀ i, run ((splitAdd R).choice label) w i = some i ↔
        ∀ u ∈ xs, run ((splitAdd R).choice label) u i = some i := by
  classical
  exact ⟨combine label xs,combine_length label xs,combine_add_iff R label xs⟩

end Add

section Cyclic
variable {n : ℕ} (r : E → Fin n → Fin n → Bool) (label : E → Fin n)

private theorem fin_shifts [NeZero n] :
    Shifts label (Equiv.refl _) ((splitFin r).choice label) :=
  fun e i j h => ((splitFin_iff r label e i j).mp h).2

theorem rigid_fin : RigidReturns ((splitFin r).choice label) := by
  cases n with
  | zero => exact fun _ i => i.elim0
  | succ n => exact (fin_shifts r label).rigid

theorem combine_fin_iff [NeZero n] (xs : List (Word E)) (i : Fin n) :
    run ((splitFin r).choice label) (combine label xs) i = some i ↔
      ∀ w ∈ xs, run ((splitFin r).choice label) w i = some i :=
  (fin_shifts r label).combine_iff xs i

theorem single_fin (xs : List (Word E)) :
    ∃ w : Word E, w.length ≤ (xs.map List.length).sum ∧
      ∀ i, run ((splitFin r).choice label) w i = some i ↔
        ∀ u ∈ xs, run ((splitFin r).choice label) u i = some i := by
  cases n with
  | zero => exact ⟨[],Nat.zero_le _,fun i => i.elim0⟩
  | succ n => exact ⟨combine label xs,combine_length label xs,combine_fin_iff r label xs⟩

end Cyclic

theorem rigid_split [Fintype I] (R : E → I → I → Prop) (label : E → Fin (Fintype.card I)) :
    RigidReturns ((split R).choice label) := by
  classical
  intro w i
  letI : Nonempty I := ⟨i⟩
  letI : NeZero (Fintype.card I) := ⟨Fintype.card_ne_zero⟩
  have s : Shifts label (Fintype.equivFin I) ((split R).choice label) := by
    intro e a b h
    exact ((splitEquiv_iff (Fintype.equivFin I)
      (fun e i j => decide (R e i j)) label e a b).mp h).2
  exact s.rigid w i

section Compare

variable {p q : System E I}

/-- If each constituent has a return somewhere, concatenation tests
all of them on the same start, with no need to inspect a displacement. -/
theorem RigidReturns.flatten_iff (hp : RigidReturns p) (xs : List (Word E))
    (live : ∀ w ∈ xs, ∃ i, run p w i = some i) (i : I) :
    run p xs.flatten i = some i ↔ ∀ w ∈ xs, run p w i = some i := by
  induction xs with
  | nil => simp [run]
  | cons w ws ih =>
    rw [List.forall_mem_cons] at live ⊢
    rw [List.flatten_cons,run_append,Option.bind_eq_some_iff]
    obtain ⟨j,e⟩ := live.1
    constructor
    · rintro ⟨k,h,t⟩
      obtain rfl := hp w j i k e h
      exact ⟨h,(ih live.2).mp t⟩
    exact fun h => ⟨i,h.1,(ih live.2).mpr h.2⟩

variable [Fintype I] [DecidableEq I]

private theorem trace_zero (p : System E I) (xs : List (Word E)) :
    trace p xs = 0 ↔ ∀ i, ¬ (∀ w ∈ xs, run p w i = some i) := by
  simp only [trace,Joint.hits,Finset.card_eq_zero,Finset.filter_eq_empty_iff,Finset.mem_univ,
    true_implies,List.all_eq_true,decide_eq_true_eq]

private theorem live_iff (p : System E I) (w : Word E) :
    (∃ i, run p w i = some i) ↔ trace p [w] ≠ 0 := by
  simp [Ne,trace_zero]

private theorem trace_flatten (hp : RigidReturns p) (xs : List (Word E))
    (live : ∀ w ∈ xs, ∃ i, run p w i = some i) : trace p xs = trace p [xs.flatten] := by
  unfold trace Joint.hits
  apply congrArg Finset.card
  ext i
  simp [hp.flatten_iff xs live]

/-- Only the separate words and their concatenation need to be compared.
The two systems need not use the same shifts, or even admit shift coordinates. -/
theorem RigidReturns.compare_list (hp : RigidReturns p) (hq : RigidReturns q)
    (xs : List (Word E)) (each : ∀ w ∈ xs, trace p [w] = trace q [w])
    (together : trace p [xs.flatten] = trace q [xs.flatten]) : trace p xs = trace q xs := by
  by_cases all : ∀ w ∈ xs, trace p [w] ≠ 0
  · have a (w) (hw : w ∈ xs) := (live_iff p w).mpr (all w hw)
    have b (w) (hw : w ∈ xs) := (live_iff q w).mpr ((each w hw) ▸ all w hw)
    exact (trace_flatten hp xs a).trans (together.trans (trace_flatten hq xs b).symm)
  obtain ⟨w,hw⟩ := not_forall.mp all
  have mem : w ∈ xs := by
    by_contra no
    exact hw fun h => (no h).elim
  have z : trace p [w] = 0 := by
    by_contra ne
    exact hw fun _ => ne
  have zero (s : System E I) (e : trace s [w] = 0) : trace s xs = 0 :=
    (trace_zero s xs).mpr fun i h => (live_iff s w).mp ⟨i,h w mem⟩ e
  exact (zero p z).trans (zero q ((each w mem).symm.trans z)).symm

theorem RigidReturns.compare (hp : RigidReturns p) (hq : RigidReturns q)
    (h : ∀ w : Word E, trace p [w] = trace q [w]) (xs : List (Word E)) :
    trace p xs = trace q xs :=
  hp.compare_list hq xs (fun w _ => h w) (h xs.flatten)

end Compare

assert_kernel_only RigidReturns.flatten_iff
assert_kernel_only RigidReturns.compare_list
assert_kernel_only RigidReturns.compare

assert_kernel_only splitAdd_iff
assert_kernel_only Shifts.endpoint
assert_kernel_only Shifts.fixed
assert_kernel_only Shifts.rigid
assert_kernel_only combine_length
assert_kernel_only Shifts.combine_iff
assert_kernel_only rigid_add
assert_kernel_only combine_add_iff
assert_kernel_only single_add
assert_kernel_only rigid_fin
assert_kernel_only combine_fin_iff
assert_kernel_only single_fin
assert_kernel_only rigid_split

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
