import TetraStereo.Combinatorics.UniversalPlaneNAE

/-!
# Ordinary three-literal disjunctions on a three-row frame

Introduce one common reference F and one fresh bit u per clause.
The disjunction x ∨ y ∨ z is represented by not-all-equal constraints
on (x,y,u) and (¬u,z,F). Set F to false and u to ¬(x ∨ y) in the
forward direction. In the reverse direction compare every original bit
with F. Thus no absolute choice of an orientation is needed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.NAE.Three
variable {n m : ℕ} (C : Fin m → Clause n)

def OrClause (s : Fin n → Bool) (c : Clause n) :=
  eval s c.1 = true ∨ eval s c.2.1 = true ∨ eval s c.2.2 = true

def Sat := ∃ s : Fin n → Bool, ∀ j, OrClause s (C j)

def old (m : ℕ) (l : Literal n) : Literal (n+m+1) :=
  ⟨(l.1.castAdd m).castSucc,l.2⟩

def aux (n : ℕ) (j : Fin m) : Literal (n+m+1) := ⟨(j.natAdd n).castSucc,false⟩

def ref (k : ℕ) : Literal (k+1) := ⟨Fin.last k,false⟩

def left (j : Fin m) : Clause (n+m+1) :=
  (old m (C j).1,old m (C j).2.1,aux n j)

def right (j : Fin m) : Clause (n+m+1) :=
  (mate (aux n j),old m (C j).2.2,ref (n+m))

def expand := (List.finRange m).flatMap fun j => [left C j,right C j]

theorem size : (expand C).length = 2*m := by
  have count (js : List (Fin m)) :
      (js.flatMap fun j => [left C j,right C j]).length = 2 * js.length := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  rw [expand,count,List.length_finRange]

theorem spatial_size :
    Fintype.card (Label (n+m+1)) = 3 + 2*(n+m+1) ∧
    ((expand C).map request).length = 2*m :=
  ⟨(NAE.size (expand C)).1,(NAE.size (expand C)).2.trans (size C)⟩

private theorem all_iff (s : Fin (n+m+1) → Bool) :
    Satisfies (expand C) s ↔ ∀ j, Accepts s (left C j) ∧ Accepts s (right C j) := by
  simp only [Satisfies,expand,List.forall_mem_flatMap,List.mem_finRange,forall_const,
    List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,and_true]

def extend (s : Fin n → Bool) : Fin (n+m+1) → Bool :=
  Fin.snoc (α := fun _ => Bool) (Fin.append s
    (fun j => !(eval s (C j).1 || eval s (C j).2.1))) false

def decode (s : Fin (n+m+1) → Bool) (i : Fin n) : Bool :=
  decide (s (i.castAdd m).castSucc ≠ s (Fin.last (n+m)))

private theorem forward (a b c : Bool) (good : a = true ∨ b = true ∨ c = true) :
    let u := !(a || b)
    ¬ (a = b ∧ b = u) ∧ ¬ ((!u) = c ∧ c = false) := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem extended (s : Fin n → Bool) (good : ∀ j, OrClause s (C j)) :
    Satisfies (expand C) (extend C s) := by
  apply (all_iff C _).mpr
  intro j
  have e (l : Literal n) : eval (extend C s) (old m l) = eval s l := by
    simp [eval,extend,old]
  have f : eval (extend C s) (ref (n+m)) = false := by simp [eval,extend,ref]
  have u : eval (extend C s) (aux n j) = !(eval s (C j).1 || eval s (C j).2.1) := by
    change extend C s (j.natAdd n).castSucc = _
    rw [extend,Fin.snoc_castSucc,Fin.append_right]
  simp only [Accepts,left,right,e,eval_mate,f,u]
  exact forward _ _ _ (good j)

private theorem backward (a b c u f : Bool)
    (l : ¬ (a = b ∧ b = u)) (r : ¬ ((!u) = c ∧ c = f)) :
    a ≠ f ∨ b ≠ f ∨ c ≠ f := by
  by_contra bad
  push Not at bad
  obtain ⟨rfl,rfl,rfl⟩ := bad
  cases c <;> cases u <;> simp_all

theorem decoded (s : Fin (n+m+1) → Bool) (h : Satisfies (expand C) s) :
    ∀ j, OrClause (decode (n := n) (m := m) s) (C j) := by
  have e (l : Literal n) : eval (decode (m := m) s) l = true ↔
      eval s (old m l) ≠ eval s (ref (n+m)) := by
    obtain ⟨i,b⟩ := l
    cases b <;> cases x : s (i.castAdd m).castSucc <;> cases y : s (Fin.last (n+m)) <;>
      simp [eval,decode,old,ref,x,y]
  intro j
  obtain ⟨l,r⟩ := (all_iff C s).mp h j
  simp only [Accepts,left,right,eval_mate] at l r
  simp only [OrClause,e]
  exact backward _ _ _ _ _ l r

theorem iff_nae : Sat C ↔ NAE.Sat (expand C) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,extended C s h⟩
  rintro ⟨s,h⟩
  exact ⟨_,decoded C s h⟩

theorem reduction : Sat C ↔
    ∃ p, (frame (n+m+1)).Reads p ∧ Realizes ((expand C).map request) p :=
  (iff_nae C).trans (NAE.reduction (expand C))

assert_kernel_only size
assert_kernel_only spatial_size
assert_kernel_only extended
assert_kernel_only decoded
assert_kernel_only iff_nae
assert_kernel_only reduction

end TetraStereo.Combinatorics.UniversalStereo.Plane.NAE.Three
