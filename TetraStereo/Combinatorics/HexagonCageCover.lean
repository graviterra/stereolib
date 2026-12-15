import TetraStereo.Combinatorics.HexagonCageWrite

/-!
# A complete propagation order

The input is a spanning traversal, with each link oriented independently.
It suffices that the source sites are already known. No agreement with
a previous ordering of those labels is assumed. This also admits a new
link when the six source sites have been learned from several rings.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip

variable {I : Type}

structure Plan (I : Type) where
  first : Link I
  rest : List (Link I)

def Plan.links (t : Plan I) := t.first :: t.rest

def Plan.rings (t : Plan I) := t.first.src :: t.links.map Link.dst

/-- The set of known atom labels before and after a list of placements. -/
def extend (S : List I) (ls : List (Link I)) :=
  ls.foldl (fun s l => l.dst.sites ++ s) S

def Ready (G : I → I → Prop) : List I → List (Link I) → Prop
  | _, [] => True
  | S, l::ls => Legal G l ∧ l.src.sites ⊆ S ∧ Ready G (l.dst.sites ++ S) ls

structure Cover (G : I → I → Prop) (t : Plan I) : Prop where
  symm : ∀ {i j}, G i j → G j i
  ready : Ready G t.first.src.sites t.links
  full : ∀ i, i ∈ extend t.first.src.sites t.links

variable {G : I → I → Prop} {t : Plan I} {p : I → V} {hands : List (Hand I)}
  {S : List I} {ls : List (Link I)}

theorem Ready.legal (h : Ready G S ls) : ∀ l ∈ ls, Legal G l := by
  induction ls generalizing S with
  | nil => simp
  | cons l ls ih =>
    rw [Ready] at h
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact h.1
    exact ih h.2.2 _ hk

theorem Cover.local_form (c : Cover G t) (m : Model G hands p)
    (r : Ring I) (hr : r ∈ t.rings) : ∃ a b d, Form p r a b d (boat p r) := by
  rcases List.mem_cons.mp hr with rfl|hr
  · obtain ⟨a,b,d,h,_⟩ := m.local_form c.symm (c.ready.legal t.first (by simp [Plan.links]))
    exact ⟨_,_,_,h⟩
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  obtain ⟨a,b,d,_,h⟩ := m.local_form c.symm (c.ready.legal l hl)
  exact ⟨_,_,_,h⟩

variable [DecidableEq I]

def place (t : Plan I) (bits : Ring I → Bool) : I → P :=
  let r := t.first.src
  let seed := write (fun _ => 0) r 0 qa qb qc (bits r)
  t.links.foldl (advance bits) seed

theorem Aligned.fold {q : I → P} {o : V} {f : Axes} (h : Aligned p f o q S)
    (s : ∀ {i j}, G i j → G j i) (m : Model G hands p) (hr : Ready G S ls)
    {bits : Ring I → Bool} (hb : ∀ l ∈ ls, bits l.dst = boat p l.dst) :
    Aligned p f o (ls.foldl (HexagonCage.advance bits) q) (extend S ls) := by
  induction ls generalizing q S with
  | nil => exact h
  | cons l ls ih =>
    rw [Ready] at hr
    exact ih (h.advance s m hr.1 hr.2.1 (hb l (by simp))) hr.2.2
      (fun k hk => hb k (List.mem_cons_of_mem _ hk))

/-- Each model occurs in the spatial orbit of the rational placement
obtained from its local boat choices. -/
theorem Cover.replay (c : Cover G t) (m : Model G hands p)
    {bits : Ring I → Bool} (hb : ∀ r ∈ t.rings, bits r = boat p r) :
    ∃ f : Axes, ∃ o : V, p = pose f o (place t bits) := by
  let r := t.first.src
  obtain ⟨a,b,d,k⟩ := c.local_form m r (by simp [Plan.rings,r])
  obtain ⟨f,ha,hb',hd⟩ := initial k.tetra
  have hh : Aligned p f (p r.x) (fun _ => 0) [] := by intro i hi; simp at hi
  have start := hh.write (r := r) (X := 0) (a := qa) (b := qb) (c := qc)
    (i := bits r) (by simp) (by rw [ha,hb',hd,hb r (by simp [Plan.rings,r])]; exact k)
  rw [List.append_nil] at start
  have final := start.fold c.symm m c.ready (bits := bits)
    (fun l hl => hb l.dst (List.mem_cons_of_mem _ (List.mem_map_of_mem hl)))
  exact ⟨f,p r.x,funext fun i => (final i (c.full i)).symm⟩

/-- No two different distance matrices can have the same recorded
choices, even if the input contains further bonds and sign requests. -/
theorem Cover.unique (c : Cover G t) (m : Model G hands p)
    {p' : I → V} {hands' : List (Hand I)} (m' : Model G hands' p')
    (hb : ∀ r ∈ t.rings, boat p r = boat p' r) (i j : I) :
    ‖p i - p j‖^2 = ‖p' i - p' j‖^2 := by
  obtain ⟨f,o,h⟩ := c.replay m (bits := boat p) (fun _ _ => rfl)
  obtain ⟨g,o',h'⟩ := c.replay m' hb
  rw [h,h',pose_sq,pose_sq]

assert_kernel_only Cover.local_form
assert_kernel_only Cover.replay
assert_kernel_only Cover.unique
end TetraStereo.Combinatorics.HexagonCage
