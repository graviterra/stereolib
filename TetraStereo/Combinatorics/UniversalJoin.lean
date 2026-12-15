import TetraStereo.Combinatorics.UniversalDecide

/-!
# Exact elimination along arbitrary overlaps

A local relation is a formula on a finite list of scalar names. A common
realization satisfies all relations with one assignment. To remove a name,
join precisely the factors mentioning it and project that conjunction.
The message is supported on the remaining names of those factors. The
other factors are unchanged. This applies equally to cyclic overlaps,
high-arity constraints, partial elimination and repeated names.
-/

namespace TetraStereo.Combinatorics.Universal.Join

variable {α : Type}

def varsE : Expr α → List α
  | .var i => [i]
  | .rat _ => []
  | .add a b | .sub a b | .mul a b => varsE a ++ varsE b

def vars : Formula α → List α
  | .top | .bot => []
  | .eq a b | .lt a b | .le a b => varsE a ++ varsE b
  | .and f g | .or f g => vars f ++ vars g
  | .not f => vars f

def scope (fs : List (Formula α)) := fs.flatMap vars

def together (fs : List (Formula α)) : Formula α := Formula.all fs id

theorem together_iff (fs : List (Formula α)) (ρ : α → ℝ) :
    (together fs).Holds ρ ↔ ∀ f ∈ fs, f.Holds ρ := Formula.holds_all _ _ _

theorem vars_together (fs : List (Formula α)) : vars (together fs) = scope fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change vars f ++ vars (together fs) = vars f ++ scope fs
    rw [ih]

private theorem agree_left {ρ τ : α → ℝ} {s t : List α}
    (h : ∀ i ∈ s ++ t, ρ i = τ i) : ∀ i ∈ s, ρ i = τ i :=
  fun i hi => h i (List.mem_append_left _ hi)

private theorem agree_right {ρ τ : α → ℝ} {s t : List α}
    (h : ∀ i ∈ s ++ t, ρ i = τ i) : ∀ i ∈ t, ρ i = τ i :=
  fun i hi => h i (List.mem_append_right _ hi)

theorem eval_agree {ρ τ : α → ℝ} (e : Expr α) (h : ∀ i ∈ varsE e, ρ i = τ i) :
    e.eval ρ = e.eval τ := by
  induction e with
  | var i => exact h i (by simp [varsE])
  | rat _ => rfl
  | add a b l r | sub a b l r | mul a b l r =>
    simp only [Expr.eval,l (agree_left h),r (agree_right h)]

theorem holds_agree {ρ τ : α → ℝ} (f : Formula α) (h : ∀ i ∈ vars f, ρ i = τ i) :
    f.Holds ρ ↔ f.Holds τ := by
  induction f with
  | top | bot => rfl
  | eq a b | le a b | lt a b =>
    simp only [Formula.Holds,eval_agree a (agree_left h),eval_agree b (agree_right h)]
  | and _ _ l r | or _ _ l r =>
    simp only [Formula.Holds,l (agree_left h),r (agree_right h)]
  | not _ ih => exact not_congr (ih h)

/-- Substitute expressions for scalar variables. -/
def substE (a : α → Expr α) : Expr α → Expr α
  | .var i => a i
  | .rat q => .rat q
  | .add l r => .add (substE a l) (substE a r)
  | .sub l r => .sub (substE a l) (substE a r)
  | .mul l r => .mul (substE a l) (substE a r)

def substF (a : α → Expr α) : Formula α → Formula α
  | .top => .top
  | .bot => .bot
  | .eq l r => .eq (substE a l) (substE a r)
  | .lt l r => .lt (substE a l) (substE a r)
  | .le l r => .le (substE a l) (substE a r)
  | .and l r => .and (substF a l) (substF a r)
  | .or l r => .or (substF a l) (substF a r)
  | .not l => .not (substF a l)

theorem eval_substE (ρ : α → ℝ) (a : α → Expr α) (e : Expr α) :
    (substE a e).eval ρ = e.eval (fun i => (a i).eval ρ) := by
  induction e <;> simp_all [substE]

theorem holds_substF (ρ : α → ℝ) (a : α → Expr α) (f : Formula α) :
    (substF a f).Holds ρ ↔ f.Holds (fun i => (a i).eval ρ) := by
  induction f <;> simp_all [substF,eval_substE]

private theorem append_sub {s t u : List α} (h : s ⊆ u) (k : t ⊆ u) : s ++ t ⊆ u :=
  fun _ hx => (List.mem_append.mp hx).elim (fun e => h e) (fun e => k e)

private theorem vars_substE (a : α → Expr α) (e : Expr α) {s : List α}
    (h : ∀ i, varsE (a i) ⊆ s) : varsE (substE a e) ⊆ s := by
  induction e with
  | var i => exact h i
  | rat _ => exact List.nil_subset _
  | add _ _ l r | sub _ _ l r | mul _ _ l r => exact append_sub l r

theorem vars_substF (a : α → Expr α) (f : Formula α) {s : List α}
    (h : ∀ i, varsE (a i) ⊆ s) : vars (substF a f) ⊆ s := by
  induction f with
  | top | bot => exact List.nil_subset _
  | eq l r | lt l r | le l r => exact append_sub (vars_substE a l h) (vars_substE a r h)
  | and _ _ l r | or _ _ l r => exact append_sub l r
  | not _ ih => exact ih

variable [DecidableEq α]

/-- Solve a direct assignment exactly when its right side does not use
the name being eliminated. Other equations go to the general solver. -/
def pivot (i : α) : Formula α → Option (Expr α)
  | .eq (.var j) e => if i = j ∧ i ∉ varsE e then some e else none
  | _ => none

private theorem pivot_spec {i : α} {f : Formula α} {e : Expr α} (h : pivot i f = some e) :
    f = .eq (.var i) e ∧ i ∉ varsE e := by
  unfold pivot at h
  split at h
  · split at h
    · next he => cases h; rw [he.1]; exact ⟨rfl,he.1 ▸ he.2⟩
    · contradiction
  contradiction

def choosePivot (i : α) : List (Formula α) → Option (Expr α)
  | [] => none
  | f :: fs => match pivot i f with
    | some e => some e
    | none => choosePivot i fs

private theorem choosePivot_spec {i : α} {fs : List (Formula α)} {e : Expr α}
    (h : choosePivot i fs = some e) : Formula.eq (.var i) e ∈ fs ∧ i ∉ varsE e := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    rw [choosePivot] at h
    cases hp : pivot i f with
    | none =>
      rw [hp] at h
      have z := ih h
      exact ⟨List.mem_cons_of_mem _ z.1,z.2⟩
    | some a =>
      rw [hp] at h
      cases h
      obtain ⟨rfl,hn⟩ := pivot_spec hp
      exact ⟨List.mem_cons_self,hn⟩

def projectBucket (i : α) (fs : List (Formula α)) : Formula α :=
  match choosePivot i fs with
  | none => eliminate i (together fs)
  | some e => substF (Function.update Expr.var i e) (together fs)

private theorem projectBucket_iff (ρ : α → ℝ) (i : α) (fs : List (Formula α)) :
    (projectBucket i fs).Holds ρ ↔ ∃ x, (together fs).Holds (Function.update ρ i x) := by
  unfold projectBucket
  cases h : choosePivot i fs with
  | none => exact eliminate_iff _ _ _
  | some e =>
    obtain ⟨he,hn⟩ := choosePivot_spec h
    have a : (fun j => (Function.update Expr.var i e j).eval ρ) =
        Function.update ρ i (e.eval ρ) := by
      funext j
      by_cases hj : j = i
      · rw [hj,Function.update_self,Function.update_self]
      rw [Function.update_of_ne hj,Function.update_of_ne hj]
      rfl
    simp only [holds_substF,a]
    refine ⟨fun z => ⟨_,z⟩,?_⟩
    rintro ⟨x,hx⟩
    have k := (together_iff _ _).mp hx _ he
    have u : e.eval (Function.update ρ i x) = e.eval ρ :=
      eval_agree e (fun j hj => Function.update_of_ne (by rintro rfl; exact hn hj) _ _)
    simp only [Formula.Holds,Expr.eval,Function.update_self,u] at k
    rwa [k] at hx

def active (i : α) (fs : List (Formula α)) := fs.filter fun f => decide (i ∈ vars f)
def untouched (i : α) (fs : List (Formula α)) := fs.filter fun f => decide (i ∉ vars f)

def separator (i : α) (fs : List (Formula α)) :=
  (scope (active i fs)).filter fun j => decide (j ≠ i)

def mask (s : List α) (i : α) : Expr α :=
  if i ∈ s then .var i else .rat 0

/-- Project the join of all incident relations. Syntactically zeroing
every other variable removes unused references from the message. -/
def message (i : α) (fs : List (Formula α)) : Formula α :=
  substF (mask (separator i fs)) (projectBucket i (active i fs))

theorem message_scope (i : α) (fs : List (Formula α)) :
    vars (message i fs) ⊆ separator i fs := by
  apply vars_substF
  intro j
  unfold mask
  split
  · next h =>
      intro k hk
      have e : k = j := List.mem_singleton.mp hk
      exact e.symm ▸ h
  exact List.nil_subset _

theorem separator_iff (i j : α) (fs : List (Formula α)) :
    j ∈ separator i fs ↔ j ≠ i ∧ ∃ f ∈ fs, i ∈ vars f ∧ j ∈ vars f := by
  simp only [separator,scope,active,List.mem_filter,decide_eq_true_eq,List.mem_flatMap]
  simp only [and_assoc,and_comm]

theorem message_iff (ρ : α → ℝ) (i : α) (fs : List (Formula α)) :
    (message i fs).Holds ρ ↔ ∃ x, (together (active i fs)).Holds (Function.update ρ i x) := by
  rw [message,holds_substF,projectBucket_iff]
  refine exists_congr (fun x => holds_agree _ ?_)
  rw [vars_together]
  intro j hj
  by_cases e : j = i
  · rw [e,Function.update_self,Function.update_self]
  have h : j ∈ separator i fs := List.mem_filter.mpr ⟨hj,decide_eq_true e⟩
  rw [Function.update_of_ne e,Function.update_of_ne e,mask,if_pos h]
  rfl

private theorem partition (ρ : α → ℝ) (i : α) (fs : List (Formula α)) :
    (together fs).Holds ρ ↔
      (together (active i fs)).Holds ρ ∧ (together (untouched i fs)).Holds ρ := by
  simp only [together_iff,active,untouched,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨fun f hf => h f hf.1,fun f hf => h f hf.1⟩
  rintro ⟨a,b⟩ f hf
  by_cases h : i ∈ vars f
  · exact a f ⟨hf,h⟩
  exact b f ⟨hf,h⟩

private theorem independent (ρ : α → ℝ) (i : α) (fs : List (Formula α)) (x : ℝ) :
    (together (untouched i fs)).Holds (Function.update ρ i x) ↔
    (together (untouched i fs)).Holds ρ := by
  refine holds_agree _ ?_
  rw [vars_together]
  intro j hj
  obtain ⟨f,hf,hvar⟩ := List.mem_flatMap.mp hj
  have hn := of_decide_eq_true (List.mem_filter.mp hf).2
  have hne : j ≠ i := fun e => hn (e ▸ hvar)
  exact Function.update_of_ne hne _ _

/-- Skip an empty bucket. All nonincident factors are passed through. -/
def step (i : α) (fs : List (Formula α)) : List (Formula α) :=
  if (active i fs).isEmpty then fs else message i fs :: untouched i fs

theorem step_iff (ρ : α → ℝ) (i : α) (fs : List (Formula α)) :
    (together (step i fs)).Holds ρ ↔ ∃ x, (together fs).Holds (Function.update ρ i x) := by
  unfold step
  split
  · next h =>
      have he := List.isEmpty_iff.mp h
      simp only [partition ρ i fs,partition (Function.update ρ i _) i fs,
        independent,he]
      have top (σ : α → ℝ) : (together []).Holds σ := trivial
      simp [top]
  change ((message i fs).Holds ρ ∧ (together (untouched i fs)).Holds ρ) ↔ _
  simp only [message_iff,partition (Function.update ρ i _) i fs,independent,exists_and_right]

theorem step_scope (i : α) (fs : List (Formula α)) {j : α}
    (h : j ∈ scope (step i fs)) : j ∈ scope fs ∧ j ≠ i := by
  unfold step at h
  split at h
  · next he =>
      refine ⟨h,?_⟩
      obtain ⟨f,hf,hj⟩ := List.mem_flatMap.mp h
      intro hj'
      have hmem : f ∈ active i fs := List.mem_filter.mpr ⟨hf,decide_eq_true (hj' ▸ hj)⟩
      rw [List.isEmpty_iff.mp he] at hmem
      contradiction
  obtain ⟨f,hf,hj⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp hf with rfl|hf
  · obtain ⟨ne,g,hg,_,hgj⟩ := (separator_iff i j fs).mp (message_scope i fs hj)
    exact ⟨List.mem_flatMap.mpr ⟨g,hg,hgj⟩,ne⟩
  obtain ⟨hg,hn⟩ := List.mem_filter.mp hf
  exact ⟨List.mem_flatMap.mpr ⟨f,hg,hj⟩,fun e => of_decide_eq_true hn (e ▸ hj)⟩

/-- Elimination order runs from left to right. -/
def residual (order : List α) (fs : List (Formula α)) : List (Formula α) :=
  order.foldl (fun rows i => step i rows) fs

theorem residual_scope (order : List α) (fs : List (Formula α)) {j : α}
    (h : j ∈ scope (residual order fs)) : j ∈ scope fs ∧ j ∉ order := by
  induction order generalizing fs with
  | nil => exact ⟨h,by simp⟩
  | cons i order ih =>
    have z := ih (step i fs) h
    have y := step_scope _ _ z.1
    exact ⟨y.1,by simp [y.2,z.2]⟩

/-- Partial elimination preserves the whole relation on uneliminated
coordinates, not just whether that relation is inhabited. -/
theorem residual_iff (ρ : α → ℝ) (order : List α) (fs : List (Formula α)) :
    (together (residual order fs)).Holds ρ ↔
      ∃ σ, (∀ j, j ∉ order → σ j = ρ j) ∧ (together fs).Holds σ := by
  induction order generalizing fs with
  | nil =>
    simp only [List.not_mem_nil,not_false_eq_true,true_implies]
    exact ⟨fun h => ⟨ρ,fun _ => rfl,h⟩,fun ⟨σ,h,k⟩ => funext h ▸ k⟩
  | cons i order ih =>
    change (together (residual order (step i fs))).Holds ρ ↔ _
    simp only [ih,step_iff,List.mem_cons,not_or]
    constructor
    · rintro ⟨σ,h,x,hx⟩
      exact ⟨_,fun j hj => (Function.update_of_ne hj.1 _ _).trans (h j hj.2),hx⟩
    rintro ⟨σ,h,hσ⟩
    refine ⟨Function.update σ i (ρ i),?_,σ i,?_⟩
    · intro j hj
      by_cases he : j = i
      · rw [he,Function.update_self]
      rw [Function.update_of_ne he,h j ⟨he,hj⟩]
    simpa using hσ

theorem residual_project (ρ : α → ℝ) (order : List α) (fs : List (Formula α)) :
    (together (residual order fs)).Holds ρ ↔ (project order (together fs)).Holds ρ := by
  rw [residual_iff,project_iff]

def solve (order : List α) (fs : List (Formula α)) : Bool :=
  (together (residual order fs)).check (fun _ => 0)

/-- It suffices to cover the occurring names, even when the ambient
variable type is infinite. -/
theorem solve_iff (order : List α) (fs : List (Formula α)) (full : scope fs ⊆ order) :
    solve order fs = true ↔ ∃ σ, ∀ f ∈ fs, f.Holds σ := by
  rw [solve,Formula.check_iff,residual_iff]
  constructor
  · exact fun ⟨σ,_,h⟩ => ⟨σ,(together_iff _ _).mp h⟩
  rintro ⟨σ,h⟩
  let τ := fun i => if i ∈ order then σ i else (0:ℝ)
  refine ⟨τ,fun j hj => by simp [τ,hj],?_⟩
  refine (holds_agree (ρ := τ) (τ := σ) _ ?_).mpr ((together_iff _ _).mpr h)
  rw [vars_together]
  exact fun j hj => if_pos (full hj)

/-- Even partial results are independent of elimination order and of
the number of times a name is requested. -/
theorem residual_order (ρ : α → ℝ) (xs ys : List α) (fs : List (Formula α))
    (h : ∀ i, i ∈ xs ↔ i ∈ ys) :
    (together (residual xs fs)).Holds ρ ↔ (together (residual ys fs)).Holds ρ := by
  simp only [residual_iff,h]

theorem solve_order (xs ys : List α) (fs : List (Formula α))
    (hx : scope fs ⊆ xs) (hy : scope fs ⊆ ys) : solve xs fs = solve ys fs := by
  rw [Bool.eq_iff_iff,solve_iff _ _ hx,solve_iff _ _ hy]

def decideJoin (fs : List (Formula α)) : Bool := solve (scope fs).dedup fs

theorem decideJoin_iff (fs : List (Formula α)) :
    decideJoin fs = true ↔ ∃ σ, ∀ f ∈ fs, f.Holds σ :=
  solve_iff _ _ (fun _ h => List.mem_dedup.mpr h)

/-- An executable joint-feasibility check. The factors x=y, y=0, x=1
have explicit rational witnesses in pairs. Two different orders reject
their conjunction. Changing x=1 to x=0 restores a common assignment. -/
theorem three_relations :
    let a : Formula ℕ := .eq (.var 0) (.var 1)
    let b : Formula ℕ := .eq (.var 1) 0
    let c : Formula ℕ := .eq (.var 0) 1
    let d : Formula ℕ := .eq (.var 0) 0
    (together [a,b]).check (fun _ => 0) = true ∧
    (together [a,c]).check (fun _ => 1) = true ∧
    (together [b,c]).check (fun j => if j = 0 then 1 else 0) = true ∧
    solve [0,1] [a,b,c] = false ∧ solve [1,0] [a,b,c] = false ∧
    solve [0,1] [a,b,d] = true ∧ solve [1,0] [a,b,d] = true := by
  decide +kernel

assert_kernel_only residual_order
assert_kernel_only solve_order
assert_kernel_only decideJoin_iff
assert_kernel_only three_relations
assert_kernel_only projectBucket_iff
assert_kernel_only message_scope
assert_kernel_only message_iff
assert_kernel_only step_iff
assert_kernel_only residual_scope
assert_kernel_only residual_iff
assert_kernel_only residual_project
assert_kernel_only solve_iff

end TetraStereo.Combinatorics.Universal.Join
