import TetraStereo.Combinatorics.UniversalOrbitTensorCost

/-!
# Exact arithmetic RAM cost of emitting the continuation table

The program shares the leader formula and its census with the residual
decision. Only a finite answer triggers table assembly. That branch
builds one comparison formula for all left tests and charges both
projections per record, including the empty target case. The output
consists of rational polynomial tests. Cost ends at their construction.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
open HexagonCage.Runtime Work Energy.Scale Cardinal Set
variable {α β : Type}

def pinLeftM (r : Record α) (g : Formula (α ⊕ β)) :=
  ((bindingsM r).next (renameFM Sum.inl)).localOp (fun h => h.and g)

def pinLeftCost (r : Record α) := bindingsCost r + formulaNodes (bindings r) + 1 + 1

@[simp] theorem pinLeftM_out (r : Record α) (g : Formula (α ⊕ β)) :
    (pinLeftM r g).out = pinLeft r g := by
  simp only [pinLeftM,Meter.localOp,Meter.next,bindingsM_out,renameFM_out,pinLeft]

theorem pinLeftM_steps (r : Record α) (g : Formula (α ⊕ β)) :
    (pinLeftM r g).steps = pinLeftCost r := by
  simp only [pinLeftM,Meter.localOp,Meter.next,bindingsM_out,bindingsM_steps,
    renameFM_steps,pinLeftCost]

variable [DecidableEq α] [DecidableEq β] (xs : List α) (ys : List β)
  (R : Formula (α ⊕ β)) (f : Formula α)

/-- With no target labels, the joint name list is just the mapped source list. -/
def projectLeftM : Meter (Formula β) :=
  (unitOp ys.head?).next fun
    | none => ((emit xs fun i => unitOp (Sum.inl i)).next fun zs => decideSatM zs R).localOp
        fun hit => if hit then .top else .bot
    | some j => someFM xs j R

def projectLeftCost :=
  1 + (match ys with
    | [] => loop xs.length 1 + work (names xs ([] : List β)) R + 1 + 1
    | _::_ => someCost xs R) + 1

@[simp] theorem projectLeftM_out : (projectLeftM xs ys R).out = projectLeft xs ys R := by
  cases ys <;> simp [projectLeftM,unitOp,Meter.next,Meter.localOp,emit,projectLeft,names]

theorem projectLeftM_steps : (projectLeftM xs ys R).steps = projectLeftCost xs ys R := by
  cases ys <;> simp [projectLeftM,unitOp,Meter.next,Meter.localOp,emit,decideSatM_steps,
    someFM_steps,projectLeftCost,names]

def sendM (E : Formula (α ⊕ α)) (r : Record α) :=
  ((pinLeftM r E).next (projectLeftM xs xs)).localOp f.and

def sendCost (E : Formula (α ⊕ α)) (r : Record α) :=
  pinLeftCost r + projectLeftCost xs xs (pinLeft r E) + 1 + 1

@[simp] theorem sendM_out (r : Record α) :
    (sendM xs f (equivalent xs ys R) r).out = send xs ys R f r := by
  simp only [sendM,Meter.localOp,Meter.next,pinLeftM_out,projectLeftM_out,send]

theorem sendM_steps (E : Formula (α ⊕ α)) (r : Record α) :
    (sendM xs f E r).steps = sendCost xs E r := by
  simp only [sendM,Meter.localOp,Meter.next,pinLeftM_out,pinLeftM_steps,
    projectLeftM_steps,sendCost]

def readM (r : Record α) := (pinLeftM r R).next (projectLeftM xs ys)

def readCost (r : Record α) := pinLeftCost r + projectLeftCost xs ys (pinLeft r R) + 1

@[simp] theorem readM_out (r : Record α) :
    (readM xs ys R r).out = read xs ys R r := by
  simp only [readM,Meter.next,pinLeftM_out,projectLeftM_out,read]

theorem readM_steps (r : Record α) :
    (readM xs ys R r).steps = readCost xs ys R r := by
  simp only [readM,Meter.next,pinLeftM_out,pinLeftM_steps,projectLeftM_steps,readCost]

def boxesM (rs : List (Record α)) :=
  (equivalentM xs ys R).next fun E =>
    emit rs fun r => (sendM xs f E r).both (readM xs ys R r) Prod.mk

def boxesCost (rs : List (Record α)) :=
  equivalentCost xs ys R +
    cells rs (fun r => sendCost xs (equivalent xs ys R) r + readCost xs ys R r + 1) + 1

@[simp] theorem boxesM_out (rs : List (Record α)) :
    (boxesM xs ys R f rs).out = rs.map fun r => (send xs ys R f r,read xs ys R r) := by
  simp only [boxesM,Meter.next,equivalentM_out,emit,Meter.both,sendM_out,readM_out]

theorem boxesM_steps (rs : List (Record α)) :
    (boxesM xs ys R f rs).steps = boxesCost xs ys R rs := by
  simp only [boxesM,Meter.next,equivalentM_out,equivalentM_steps,emit,Meter.both,
    sendM_steps,readM_steps,boxesCost]

def programM :=
  (leadersM xs ys R f).next fun g =>
    (censusM xs g).next fun rs =>
      ((residualM g rs).next (decideSatM xs)).next fun hit =>
        if hit then unitOp none else (boxesM xs ys R f rs).localOp some

def programCost :=
  let g := leaders xs ys R f
  let rs := census xs g
  let test := residual g rs
  let output := if decideSat xs test then 1 else boxesCost xs ys R rs + 1
  leadersCost xs ys R f + (censusCost xs g +
    (residualCost rs + work xs test + 1 + output + 1) + 1) + 1

theorem programM_out : (programM xs ys R f).out =
    (messages xs ys R f).map (fun _ => rectangles xs ys R f) := by
  simp only [programM,Meter.next,leadersM_out,censusM_out,residualM_out,decideSatM_out,
    messages,size,rectangles,records]
  split <;> simp only [unitOp,Meter.localOp,boxesM_out,Option.map]

theorem programM_steps : (programM xs ys R f).steps = programCost xs ys R f := by
  simp only [programM,Meter.next,leadersM_out,leadersM_steps,censusM_out,censusM_steps,
    residualM_out,residualM_steps,decideSatM_out,decideSatM_steps,programCost]
  split <;> simp only [unitOp,Meter.localOp,boxesM_steps]

theorem programM_count : (programM xs ys R f).out.map List.length = messages xs ys R f := by
  rw [programM_out]
  simp only [messages,size,rectangles,records]
  split <;> simp only [Option.map,List.length_map]

/-- Even an admitted prefix with no extension selects exactly one test pair. -/
theorem programM_partition [Fintype α] (full : ∀ i, i ∈ xs) (right : ∀ j, j ∈ ys)
    {bs} (h : (programM xs ys R f).out = some bs) (x : α → ℝ) :
    (f.Holds x ↔ ∃! p, p ∈ bs ∧ p.1.Holds x) ∧
    ∀ p ∈ bs, p.1.Holds x → ∀ y, p.2.Holds y ↔ R.Holds (Sum.elim x y) := by
  rw [programM_out] at h
  obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro hx
    obtain ⟨r,⟨hr,a⟩,u⟩ := (partition R f full right hn x).mp hx
    refine ⟨(send xs ys R f r,read xs ys R r),⟨List.mem_map.mpr ⟨r,hr,rfl⟩,a⟩,?_⟩
    rintro p ⟨hp,b⟩
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    rw [u s ⟨hs,b⟩]
  · rintro ⟨p,⟨hp,a⟩,_⟩
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact ((send_iff R f full right r x).mp a).1
  intro p hp a
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  exact decode_state R f full right hr x a

theorem programM_spec [Fintype α] (full : ∀ i, i ∈ xs) (right : ∀ j, j ∈ ys) :
    (programM xs ys R f).steps = programCost xs ys R f ∧
    match (programM xs ys R f).out with
    | none => #(future R '' domain f) = 𝔠 ∧
        ∀ {T : Type} [Fintype T] (A : T → Set (α → ℝ)) (B : T → Set (β → ℝ)),
          ¬ ∀ x, f.Holds x → ∀ y, (∃ t, x ∈ A t ∧ y ∈ B t) ↔ R.Holds (Sum.elim x y)
    | some bs => #(future R '' domain f) = (bs.length : Cardinal) ∧
        ∀ x y, (∃ p ∈ bs, p.1.Holds x ∧ p.2.Holds y) ↔
          f.Holds x ∧ R.Holds (Sum.elim x y) := by
  refine ⟨programM_steps ..,?_⟩
  have card := messages_spec R f full right
  have count := programM_count xs ys R f
  rw [programM_out] at count ⊢
  cases h : messages xs ys R f with
  | none =>
    rw [h] at card
    exact ⟨card,fun A B => no_rectangles R f full right h A B⟩
  | some n =>
    rw [h] at count card
    simp only [Option.map,Option.some.injEq] at count
    exact ⟨by rw [count]; exact card,rectangles_iff R f full right h⟩

assert_kernel_only pinLeftM_out
assert_kernel_only pinLeftM_steps
assert_kernel_only projectLeftM_out
assert_kernel_only projectLeftM_steps
assert_kernel_only sendM_out
assert_kernel_only sendM_steps
assert_kernel_only readM_out
assert_kernel_only readM_steps
assert_kernel_only boxesM_out
assert_kernel_only boxesM_steps
assert_kernel_only programM_out
assert_kernel_only programM_steps
assert_kernel_only programM_count
assert_kernel_only programM_partition
assert_kernel_only programM_spec
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut
