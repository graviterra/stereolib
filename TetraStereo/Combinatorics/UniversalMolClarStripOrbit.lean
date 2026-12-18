import TetraStereo.Combinatorics.UniversalMolClarSolid

/-! # A change in a maximum packing has only one orbit

Contract the reference matching. A nonconstant invariant on the
moved right vertices would split this change into two disjoint
ones without affecting any other member of the packing.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {n : ℕ}

def step (P Q : Perm I) : Perm I := Q.trans P.symm
@[simp] theorem follow (P Q : Perm I) (r : I) : P (step P Q r) = Q r := P.apply_symm_apply _

def Moves (P Q : Perm I) (r : I) := Q r ≠ P r

theorem step_fixed (P Q : Perm I) (r : I) : step P Q r = r ↔ Q r = P r := by
  rw [← P.apply_eq_iff_eq,follow]

@[simp] theorem step_moves (P Q : Perm I) (r : I) :
    Moves P Q (step P Q r) ↔ Moves P Q r := by
  simp only [Moves,follow,Ne,Q.apply_eq_iff_eq,step_fixed]

structure Single (P Q : Perm I) : Prop where
  active : ∃ r, Moves P Q r
  sync : ∀ p : I → Prop, (∀ r, Moves P Q r → (p (step P Q r) ↔ p r)) →
    ∀ r s, Moves P Q r → Moves P Q s → (p r ↔ p s)

theorem Single.constant (one : Single P Q) {V : Type*} (p : I → V)
    (h : ∀ r, Moves P Q r → p (step P Q r) = p r) (r s)
    (hr : Moves P Q r) (hs : Moves P Q s) : p r = p s :=
  (one.sync (fun t => p t = p s) (fun u hu => by dsimp;rw [h u hu]) r s hr hs).mpr rfl

def Can (E : I → I → Prop) (P : Perm I) (S : Finset (Sites I)) :=
  internal P S ∧ ∃ Q, Allowed E Q ∧ internal Q S ∧ ∃ r, Sum.inr r ∈ S ∧ Moves P Q r

theorem more (hp : Allowed E P) (S : Fin n → Finset (Sites I))
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (ok : ∀ j, Can E P (S j))
    (T : Finset (Sites I)) (away : ∀ j, Disjoint T (S j)) (extra : Can E P T) :
    Pack E (n+1) := by
  refine ⟨P,Fin.cons T S,hp,?_,?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ,ne_eq,Fin.succ_inj]
    · exact fun h => (h trivial).elim
    · exact fun _ => away _
    · exact fun _ => (away _).symm
    · exact sep _ _
  · intro i
    cases i using Fin.cases with
    | zero => exact extra
    | succ j => exact ok j

variable [Fintype I]

def block (P : Perm I) (D : I → Prop) : Finset (Sites I) :=
  univ.filter (Sum.elim (D ∘ P.symm) D)

@[simp] theorem in_block (P : Perm I) (D : I → Prop) (r : I) :
    Sum.inr r ∈ block P D ↔ D r := by simp [block]
@[simp] theorem in_left (P : Perm I) (D : I → Prop) (l : I) :
    Sum.inl l ∈ block P D ↔ D (P.symm l) := by simp [block]

theorem separate {A D : I → Prop} (h : ∀ r, A r → D r → False) :
    Disjoint (block P A) (block P D) := by
  apply disjoint_left.mpr
  rintro (l|r)
  · simpa only [in_left] using h (P.symm l)
  · simpa only [in_block] using h r

theorem can_block (allowed : Allowed E Q) (p : I → Prop)
    (active : ∃ r, Moves P Q r ∧ p r)
    (sync : ∀ r, Moves P Q r → (p (step P Q r) ↔ p r)) :
    Can E P (block P fun r => Moves P Q r ∧ p r) := by
  obtain ⟨r,m,f⟩ := active
  refine ⟨fun i => by simp,Q,allowed,fun i => ?_,r,(in_block _ _ _).mpr ⟨m,f⟩,m⟩
  rw [in_left,in_block]
  change (Moves P Q (step P Q i) ∧ p (step P Q i)) ↔ _
  rw [step_moves]
  exact and_congr_right (sync i)

theorem single (G : Solid a B) (cl : ClarNumber E n) {q : Fin n → Perm I}
    (W : Switches E P q) (i : Fin n) : Single P (q i) := by
  refine ⟨W.active i,?_⟩
  suffices h : ∀ p : I → Prop,
      (∀ r, Moves P (q i) r → (p (step P (q i) r) ↔ p r)) →
      ∀ r s, Moves P (q i) r → Moves P (q i) s → p r → p s from
    fun p sync r s m k => ⟨h p sync r s m k,h p sync s r k m⟩
  intro p sync r s m k hr
  by_contra hs
  let D (j : Fin n) (t : I) := Moves P (q j) t ∧ (j = i → p t)
  let S (j : Fin n) := block P (D j)
  let T := block P (fun t => Moves P (q i) t ∧ ¬p t)
  have dis (j l) (ne : j ≠ l) : Disjoint (S j) (S l) :=
    separate fun t u v => v.1 (W.sep _ _ ne t u.1)
  have ok (j) : Can E P (S j) := by
    apply can_block (W.alt j) (fun t => j = i → p t)
    · by_cases e : j = i
      · subst j; exact ⟨r,m,fun _ => hr⟩
      obtain ⟨t,ht⟩ := W.active j
      exact ⟨t,ht,fun a => (e a).elim⟩
    · intro t ht
      by_cases e : j = i
      · subst j;simpa using sync t ht
      simp [e]
  have away (j) : Disjoint T (S j) := by
    apply separate
    intro t ht kt
    by_cases e : j = i
    · exact ht.2 (kt.2 e)
    exact ht.1 (W.sep _ _ e t kt.1)
  have add : Can E P T := can_block (W.alt i) (fun t => ¬p t)
    ⟨s,k,hs⟩ (fun t ht => not_congr (sync t ht))
  have := ((packing_iff G).mp cl).2 _ (more W.base S dis ok T away add)
  omega

assert_kernel_only single
end
end TetraStereo.Clar.Hex.Strip
