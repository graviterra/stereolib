import TetraStereo.Combinatorics.UniversalTwistPlanar

/-!
# The image of a cyclic string of directional marks

A mark is oriented along the traversal of a fully alternating cycle.
Each double bond reads the incoming mark in reverse and the outgoing
mark directly. This is a representation question about these carriers.
The presence or absence of such a spelling does not settle feasibility
of the corresponding spatial constraints.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDirection.Cycle
open Universal.Twist

def tag (x y : Bool) : Geometry := if x = y then .E else .Z

def step : Geometry → Bool → Bool
  | .E, x => x
  | .Z, x => !x

theorem tag_iff (x y : Bool) (g : Geometry) : tag x y = g ↔ y = step g x := by
  cases g <;> cases x <;> cases y <;> decide

/-- Read consecutive pairs, appending the supplied mark to close the last pair. -/
def readFrom (last : Bool) : List Bool → List Geometry
  | [] => []
  | x :: xs => tag x (xs.headD last) :: readFrom last xs

def Spells (gs : List Geometry) (ms : List Bool) : Prop :=
  readFrom (ms.headD false) ms = gs

def emit : List Geometry → Bool → List Bool
  | [], _ => []
  | g :: gs, x => x :: emit gs (step g x)

theorem length_emit (gs : List Geometry) (x : Bool) : (emit gs x).length = gs.length := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp only [emit,List.length_cons,ih]

theorem complement (gs : List Geometry) (x : Bool) :
    emit gs (!x) = (emit gs x).map (!·) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have u : step g (!x) = !(step g x) := by cases g <;> rfl
    simp only [emit,List.map_cons,u,ih]

private def terminal (gs : List Geometry) (x : Bool) : Bool :=
  if gs.count .Z % 2 = 0 then x else !x

private theorem terminal_cons (g : Geometry) (gs : List Geometry) (x : Bool) :
    terminal (g :: gs) x = terminal gs (step g x) := by
  cases g
  · simp only [terminal,List.count_cons_self,step,Bool.not_not]
    split_ifs <;> first | rfl | omega
  · rw [terminal, List.count_cons_of_ne (by decide : Geometry.E ≠ Geometry.Z)]
    rfl

private theorem path (gs : List Geometry) (ms : List Bool) (x y : Bool) :
    ms.headD y = x ∧ readFrom y ms = gs ↔
      ms = emit gs x ∧ terminal gs x = y := by
  induction gs generalizing ms x with
  | nil =>
    cases ms with
    | nil => simp [readFrom,emit,terminal]; exact eq_comm
    | cons => simp [readFrom,emit]
  | cons g gs ih =>
    cases ms with
    | nil => simp [emit,readFrom]
    | cons m ms =>
      simp only [List.headD_cons,readFrom,List.cons.injEq,tag_iff,emit,terminal_cons]
      constructor
      · rintro ⟨rfl,a,b⟩
        obtain ⟨u,v⟩ := (ih ms (step g m)).mp ⟨a,b⟩
        exact ⟨⟨rfl,u⟩,v⟩
      rintro ⟨⟨rfl,u⟩,v⟩
      exact ⟨rfl,(ih ms (step g m)).mpr ⟨u,v⟩⟩

theorem spells_iff (gs : List Geometry) (ms : List Bool) :
    Spells gs ms ↔ gs.count .Z % 2 = 0 ∧
      (ms = emit gs false ∨ ms = (emit gs false).map (!·)) := by
  have cycle : Spells gs ms ↔ ∃ x, ms.headD x = x ∧ readFrom x ms = gs := by
    cases ms <;> simp [Spells,readFrom]
  have atSeed (x : Bool) : terminal gs x = x ↔ gs.count .Z % 2 = 0 := by
    cases x <;> simp [terminal]
  simp only [cycle,path,atSeed,Bool.exists_bool]
  rw [← complement]
  tauto

theorem exists_iff (gs : List Geometry) :
    (∃ ms, Spells gs ms) ↔ gs.count .Z % 2 = 0 :=
  ⟨fun ⟨_,h⟩ => ((spells_iff ..).mp h).1,
    fun h => ⟨_,(spells_iff ..).mpr ⟨h,.inl rfl⟩⟩⟩

theorem distinct {gs : List Geometry} (h : gs ≠ []) :
    emit gs false ≠ (emit gs false).map (!·) := by
  cases gs with
  | nil => contradiction
  | cons => simp [emit]

/- A cut gives a shared single bond independent copies of the mark at its
two ends, both expressed along the traversal. Charge one only when they
actually differ. This extended model keeps every local reading unchanged.
It is a way to measure the obstruction, not an extra parser convention. -/

def corrected (w : Geometry × Bool) : Geometry :=
  if w.2 then opposite w.1 else w.1

theorem cut_local (x y c : Bool) (g : Geometry) :
    tag x (if c then !y else y) = g ↔ tag x y = corrected (g,c) := by
  cases x <;> cases y <;> cases c <;> cases g <;> decide

private theorem cut_parity (ws : List (Geometry × Bool)) :
    ((ws.map corrected).count .Z + (ws.map Prod.snd).count true) % 2 =
      (ws.map Prod.fst).count .Z % 2 := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    rcases p with ⟨g,c⟩
    cases g <;> cases c <;> simp [corrected,opposite] <;> omega

/-- With a prescribed pattern of mismatches even their locations are free.
Only the parity of their count matters. -/
theorem cut_iff (ws : List (Geometry × Bool)) :
    (∃ ms, Spells (ws.map corrected) ms) ↔
      (ws.map Prod.snd).count true % 2 = (ws.map Prod.fst).count .Z % 2 := by
  rw [exists_iff]
  have h := cut_parity ws
  omega

def Cost (gs : List Geometry) (k : ℕ) : Prop :=
  ∃ ws : List (Geometry × Bool), ws.map Prod.fst = gs ∧
    (ws.map Prod.snd).count true = k ∧ ∃ ms, Spells (ws.map corrected) ms

theorem cost_iff (gs : List Geometry) (k : ℕ) :
    Cost gs k ↔ k ≤ gs.length ∧ k % 2 = gs.count .Z % 2 := by
  constructor
  · rintro ⟨ws,rfl,rfl,h⟩
    exact ⟨by simpa using (List.count_le_length (a := true) (l := ws.map Prod.snd)),
      (cut_iff ws).mp h⟩
  rintro ⟨le,h⟩
  let ws := ((gs.take k).map fun g => (g,true)) ++ ((gs.drop k).map fun g => (g,false))
  have tags : ws.map Prod.fst = gs := by simp [ws,Function.comp_def]
  have count : (ws.map Prod.snd).count true = k := by
    simp [ws,Function.comp_def,List.map_const',List.count_replicate,min_eq_left le]
  refine ⟨ws,tags,count,(cut_iff ws).mpr ?_⟩
  rw [tags,count,h]

theorem min_cost (gs : List Geometry) :
    IsLeast {k | Cost gs k} (gs.count .Z % 2) := by
  constructor
  · apply (cost_iff ..).mpr
    exact ⟨(Nat.mod_le ..).trans List.count_le_length,Nat.mod_mod ..⟩
  intro k h
  rw [← ((cost_iff gs k).mp h).2]
  exact Nat.mod_le ..

assert_kernel_only tag_iff
assert_kernel_only length_emit
assert_kernel_only complement
assert_kernel_only spells_iff
assert_kernel_only exists_iff
assert_kernel_only distinct
assert_kernel_only cut_local
assert_kernel_only cut_iff
assert_kernel_only cost_iff
assert_kernel_only min_cost
end TetraStereo.Combinatorics.UniversalStereo.MolDirection.Cycle
