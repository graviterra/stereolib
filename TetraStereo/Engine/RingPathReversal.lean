import TetraStereo.Engine.RingGraphPaths

/-! Changing the construction root exchanges the endpoints of simple paths.
Real occurrences at the two ends correspond even when their ligand orders differ. -/
namespace TetraStereo.Engine.RingPathReversal
open scoped Sym2
open OneCenter CertifiedLocalizedCIPInput RingGraphPaths
open LocalizedChemicalRing (Input)
open RingActivePairs (Site)

private theorem extend_start {i : Input} {r h a} (p : Path i r h a)
    {x} (bond : i.certified.moleculeGraph.Adj x r) (fresh : x ∉ h) :
    Path i x (h ++ [x]) a := by
  induction p with
  | origin =>
    apply Path.step Path.origin bond
    simpa [ne_comm] using fresh
  | @step h c n prior edge new ih =>
    apply Path.step (ih (fun mem => fresh (List.mem_cons_of_mem _ mem))) edge
    simp only [List.mem_append,List.mem_singleton,not_or]
    exact ⟨new,fun eqn => fresh (eqn ▸ List.mem_cons_self)⟩

theorem reverse_path {i : Input} {r h a} (path : Path i r h a) :
    Path i a h.reverse r := by
  induction path with
  | origin => exact .origin
  | step prior edge fresh ih =>
    rw [List.reverse_cons]
    exact extend_start ih (i.certified.moleculeGraph.adj_symm.mp edge) (by simpa using fresh)

/-- A real occurrence with specified construction root and physical endpoint. -/
abbrev Fiber (i : Input) (r a : i.certified.Atom) :=
  {q : Site i // q.val.root = r ∧ q.val.node.provenance = .realAtom ∧ q.val.node.current? = some a}

private theorem path {i : Input} {r a} (q : Fiber i r a) :
    Path i r q.val.val.node.history a := by
  obtain ⟨b,atB,p⟩ := site_path q.val q.property.2.1
  have eqn := Option.some.inj (atB.symm.trans q.property.2.2)
  simpa only [q.property.1,eqn] using p

def reverseSite {i : Input} {r a} (q : Fiber i r a) : Fiber i a r :=
  let p := reverse_path (path q)
  let rep := represents_site p
  ⟨site p,rep.1,rep.2.2⟩

theorem reverse_history {i : Input} {r a} (q : Fiber i r a) :
    (reverseSite q).val.val.node.history = q.val.val.node.history.reverse :=
  (represents_site (reverse_path (path q))).2.1

theorem reverse_twice {i : Input} {r a} (q : Fiber i r a) : reverseSite (reverseSite q) = q := by
  apply Subtype.ext
  apply unique_site (r := r) (a := a) (h := q.val.val.node.history)
  · exact ⟨(reverseSite (reverseSite q)).property.1,by rw [reverse_history,reverse_history,List.reverse_reverse],
      (reverseSite (reverseSite q)).property.2⟩
  · exact ⟨q.property.1,rfl,q.property.2⟩

/-- A bijection between actual real occurrences in the two independently
constructed official digraphs. No equality of their branch keys is assumed. -/
def occurrences (i : Input) (r a : i.certified.Atom) : Fiber i r a ≃ Fiber i a r :=
  ⟨reverseSite,reverseSite,reverse_twice,reverse_twice⟩

private theorem root_mem {i : Input} {r h a} (p : Path i r h a) : r ∈ h := by
  induction p with
  | origin => simp
  | step _ _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem self_history {i : Input} {r h} (p : Path i r h r) : h = [r] := by
  cases p with
  | origin => rfl
  | step prior _ fresh => exact False.elim (fresh (root_mem prior))

/-- Rebuilding at an atom makes its own real occurrence unique. Two
distinct visits to it on the original tree cannot both survive an injective
correspondence that retains their physical label and real-node status. -/
theorem no_rebuild_injection {i : Input} {r a} {q t : Fiber i r a} (distinct : q ≠ t) :
    ¬ ∃ f : Fiber i r a → Fiber i a a, Function.Injective f := by
  rintro ⟨f,inj⟩
  apply distinct
  apply inj
  apply Subtype.ext
  exact unique_site (r := a) (a := a) (h := [a])
    ⟨(f q).property.1,self_history (path (f q)),(f q).property.2⟩
    ⟨(f t).property.1,self_history (path (f t)),(f t).property.2⟩

private abbrev graph (i : Input) := i.certified.moleculeGraph.underlyingSimpleGraph

private theorem to_walk {i : Input} {r h a} (p : Path i r h a) :
    ∃ w : (graph i).Walk a r, w.IsPath ∧ w.support = h := by
  induction p with
  | origin => exact ⟨.nil,.nil,rfl⟩
  | step prior edge fresh ih =>
    obtain ⟨w,ok,hist⟩ := ih
    exact ⟨.cons (i.certified.moleculeGraph.adj_symm.mp edge) w,
      ok.cons (hist ▸ fresh),congrArg (_ :: ·) hist⟩

private theorem from_walk {i : Input} {a r} (w : (graph i).Walk a r) (ok : w.IsPath) :
    Path i r w.support a := by
  induction w with
  | nil => exact .origin
  | cons edge w ih =>
    obtain ⟨tail,fresh⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp ok
    exact .step (ih tail) (i.certified.moleculeGraph.adj_symm.mp edge) fresh

private def at_path {i : Input} {a r h} (p : Path i r h a) : Fiber i r a :=
  ⟨site p,(represents_site p).1,(represents_site p).2.2⟩

private theorem direct_of_mem {V : Type*} {G : SimpleGraph V} {a r : V} (edge : G.Adj a r)
    (w : G.Walk a r) (simple : w.IsPath) (uses : s(a,r) ∈ w.edges) :
    w.support = [a,r] := by
  cases w with
  | nil => exact (edge.ne rfl).elim
  | @cons _ n _ e rest =>
    have eqn := simple.eq_snd_of_mem_edges uses
    simp only [SimpleGraph.Walk.snd_cons] at eqn
    subst n
    have nil := (SimpleGraph.Walk.isPath_iff_eq_nil rest).mp simple.of_cons
    subst rest
    rfl

/-- Across a bonded pair, a unique real occurrence of the second atom in
the first atom's digraph is equivalent to the physical bond being a bridge. -/
theorem bridge_iff {i : Input} {r a} (edge : i.certified.moleculeGraph.Adj a r) :
    i.certified.moleculeGraph.underlyingSimpleGraph.IsBridge s(a,r) ↔ Subsingleton (Fiber i r a) := by
  classical
  have e : (graph i).Adj a r := edge
  rw [SimpleGraph.isBridge_iff_adj_and_forall_walk_mem_edges]
  constructor
  · rintro ⟨_,all⟩
    have history (q : Fiber i r a) : q.val.val.node.history = [a,r] := by
      obtain ⟨w,ok,h⟩ := to_walk (path q)
      exact h.symm.trans (direct_of_mem e w ok (all w))
    constructor
    intro q t
    apply Subtype.ext
    exact unique_site ⟨q.property.1,history q,q.property.2⟩ ⟨t.property.1,history t,t.property.2⟩
  · intro unique
    refine ⟨e,?_⟩
    intro w
    let v := w.toPath
    have same := unique.allEq (at_path (from_walk v.val v.property))
      (at_path (from_walk e.toWalk (SimpleGraph.Walk.IsPath.of_adj e)))
    have h := congrArg (fun q : Fiber i r a => q.val.val.node.history) same
    have histories : v.val.support = e.toWalk.support :=
      (represents_site (from_walk v.val v.property)).2.1.symm.trans
        (h.trans (represents_site (from_walk e.toWalk (SimpleGraph.Walk.IsPath.of_adj e))).2.1)
    have eq_walk := SimpleGraph.Walk.ext_support histories
    apply SimpleGraph.Walk.edges_toPath_subset w
    change s(a,r) ∈ v.val.edges
    rw [eq_walk]
    simp

end TetraStereo.Engine.RingPathReversal
assert_kernel_only TetraStereo.Engine.RingPathReversal.reverse_history
assert_kernel_only TetraStereo.Engine.RingPathReversal.reverse_twice
assert_kernel_only TetraStereo.Engine.RingPathReversal.occurrences
assert_kernel_only TetraStereo.Engine.RingPathReversal.no_rebuild_injection
assert_kernel_only TetraStereo.Engine.RingPathReversal.bridge_iff
