import TetraStereo.Combinatorics.UniversalMolPortBasic

/-!
# Reconstruct a global assignment from returns at one root

Edges may be parallel or loops. A true direction flag traverses an edge
backwards. A chosen path to every vertex supplies the only connectivity
assumption. No spanning tree or prefix consistency is required.

A partial move can fail even on a path followed by its reverse. The
edge checks below already certify success of both endpoint paths. This
lets us remove all separate vertex checks, even for partial moves.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
variable {E V I : Type}

inductive Path (src dst : E → V) : V → Word E → V → Prop
  | nil (u : V) : Path src dst u [] u
  | cons (e : E) (back : Bool) {w : Word E} {v : V} :
      Path src dst (if back then src e else dst e) w v →
      Path src dst (if back then dst e else src e) ((e,back) :: w) v

structure Network (E V : Type) where
  src : E → V
  dst : E → V
  root : V
  path : V → Word E
  empty : path root = []
  valid : ∀ v, Path src dst root (path v) v

def Section (N : Network E V) (p : System E I) (x : V → I) : Prop :=
  ∀ e, p.step (e,false) (x (N.src e)) = some (x (N.dst e))

theorem Section.propagates {N : Network E V} {p : System E I} {x : V → I}
    (s : Section N p x) {u v : V} {w : Word E} (h : Path N.src N.dst u w v) :
    run p w (x u) = some (x v) := by
  induction h with
  | nil => rfl
  | cons e back h ih =>
    have step : p.step (e,back) (x (if back then N.dst e else N.src e)) =
        some (x (if back then N.src e else N.dst e)) := by
      cases back
      · exact s e
      · exact (p.back (e,false) _ _).mp (s e)
    rw [run,step]
    exact ih

private theorem Path.terminal {src dst : E → V} {u v : V} {w : Word E}
    (h : Path src dst u w v) : u = v ∨ ∃ e, src e = v ∨ dst e = v := by
  induction h with
  | nil => exact Or.inl rfl
  | cons e back h ih =>
    rcases ih with eq | found
    · right
      use e
      cases back
      · exact Or.inr eq
      · exact Or.inl eq
    · exact Or.inr found

variable (N : Network E V) (p : System E I)

def visit (v : V) := N.path v ++ undo (N.path v)

def circuit (e : E) := N.path (N.src e) ++ [(e,false)] ++ undo (N.path (N.dst e))

def Loops (i : I) : Prop :=
  (∀ v, run p (visit N v) i = some i) ∧ ∀ e, run p (circuit N e) i = some i

theorem return_iff (w z : Word E) (i : I) :
    run p (w ++ undo z) i = some i ↔ ∃ j, run p w i = some j ∧ run p z i = some j := by
  rw [run_append]
  simp only [Option.bind_eq_some_iff, run_undo]

theorem visit_iff (v : V) (i : I) :
    run p (visit N v) i = some i ↔ ∃ j, run p (N.path v) i = some j := by
  simp [visit, return_iff]

theorem circuit_iff (e : E) (i : I) :
    run p (circuit N e) i = some i ↔
      ∃ a b, run p (N.path (N.src e)) i = some a ∧
        p.step (e,false) a = some b ∧ run p (N.path (N.dst e)) i = some b := by
  have single (a : I) : run p [(e,false)] a = p.step (e,false) a := by simp [run]
  rw [circuit,return_iff,run_append]
  simp only [Option.bind_eq_some_iff,single]
  constructor
  · rintro ⟨b,⟨a,h,s⟩,k⟩
    exact ⟨a,b,h,s,k⟩
  · rintro ⟨a,b,h,s,k⟩
    exact ⟨b,⟨a,h,s⟩,k⟩

theorem loops_iff (i : I) :
    Loops N p i ↔ ∀ e, run p (circuit N e) i = some i := by
  refine ⟨And.right,fun tests => ⟨fun v => ?_,tests⟩⟩
  rw [visit_iff]
  rcases (N.valid v).terminal with eq | ⟨e,h⟩
  · rw [← eq,N.empty]
    exact ⟨i,rfl⟩
  obtain ⟨a,b,ha,_,hb⟩ := (circuit_iff N p e i).mp (tests e)
  rcases h with h|h
  · rw [← h]
    exact ⟨a,ha⟩
  · rw [← h]
    exact ⟨b,hb⟩

theorem determined {x y : V → I} (a : Section N p x) (b : Section N p y)
    (eq : x N.root = y N.root) : x = y := by
  funext v
  have h := a.propagates (N.valid v)
  rw [eq,b.propagates (N.valid v)] at h
  exact Option.some.inj h.symm

theorem section_iff (i : I) :
    (∃ x, Section N p x ∧ x N.root = i) ↔ Loops N p i := by
  constructor
  · rintro ⟨x,s,rfl⟩
    exact (loops_iff N p _).mpr fun e => (circuit_iff N p _ _).mpr
      ⟨_,_,s.propagates (N.valid _),s e,s.propagates (N.valid _)⟩
  · intro tests
    choose x hx using fun v => (visit_iff N p v i).mp (tests.1 v)
    refine ⟨x,fun e => ?_,?_⟩
    · obtain ⟨a,b,left,step,right⟩ := (circuit_iff N p e i).mp (tests.2 e)
      rw [hx] at left right
      rwa [Option.some.inj left,Option.some.inj right]
    · have h := hx N.root
      rw [N.empty,run] at h
      exact Option.some.inj h.symm

theorem section_unique (i : I) :
    (∃! x, Section N p x ∧ x N.root = i) ↔ Loops N p i := by
  rw [← section_iff]
  refine ⟨ExistsUnique.exists, ?_⟩
  rintro ⟨x,h,e⟩
  exact ⟨x,⟨h,e⟩,fun y k => determined N p k.1 h (k.2.trans e.symm)⟩

noncomputable def sectionEquiv : {x // Section N p x} ≃ {i // Loops N p i} :=
  Equiv.ofBijective (fun x => ⟨x.val N.root, (section_iff N p _).mp ⟨_,x.property,rfl⟩⟩) (by
    constructor
    · exact fun a b eq => Subtype.ext (determined N p a.property b.property (congrArg Subtype.val eq))
    · intro i
      obtain ⟨x,h,e⟩ := (section_iff N p _).mpr i.property
      exact ⟨⟨x,h⟩,Subtype.ext e⟩)

theorem section_count_le [Fintype I] :
    Nat.card {x // Section N p x} ≤ Fintype.card I := by
  classical
  rw [Nat.card_congr (sectionEquiv N p), Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

variable [Fintype E]

noncomputable def edgeChecks := Finset.univ.toList.map (circuit N)
noncomputable def checks [Fintype V] := Finset.univ.toList.map (visit N) ++ edgeChecks N

theorem edgeChecks_length : (edgeChecks N).length = Fintype.card E := by simp [edgeChecks]

theorem checks_length [Fintype V] :
    (checks N).length = Fintype.card V + Fintype.card E := by simp [checks,edgeChecks_length]

variable [Fintype I] [DecidableEq I]

omit [Fintype E] in
private theorem trace_card (ws : List (Word E)) :
    trace p ws = Nat.card {i : I // ∀ w ∈ ws, run p w i = some i} := by
  classical
  simp [trace,Joint.hits,List.all_eq_true,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem section_count_edges :
    Nat.card {x // Section N p x} = trace p (edgeChecks N) := by
  rw [Nat.card_congr (sectionEquiv N p),trace_card]
  simp only [edgeChecks,List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,true_implies,
    loops_iff]

theorem section_count [Fintype V] :
    Nat.card {x // Section N p x} = trace p (checks N) := by
  rw [Nat.card_congr (sectionEquiv N p),trace_card]
  simp only [checks,edgeChecks,List.forall_mem_append,List.forall_mem_map,Finset.mem_toList,
    Finset.mem_univ,true_implies,Loops]

assert_kernel_only Section.propagates
assert_kernel_only return_iff
assert_kernel_only visit_iff
assert_kernel_only circuit_iff
assert_kernel_only loops_iff
assert_kernel_only determined
assert_kernel_only section_iff
assert_kernel_only section_unique
assert_kernel_only sectionEquiv
assert_kernel_only section_count_le
assert_kernel_only edgeChecks_length
assert_kernel_only checks_length
assert_kernel_only section_count_edges
assert_kernel_only section_count
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
