import TetraStereo.Combinatorics.HexagonFrameFind
import TetraStereo.Combinatorics.HexagonFrameLinks
import Mathlib.Logic.Relation

/-!
# The graph-theoretic cover condition implies success of the search

The input condition is stated using unordered membership of the three
shared sites and the two graph edges, without a supplied traversal or
relative cyclic order. Girth makes each six-ring induced, so we can
rotate and reverse the two orders into a legal link. Closure along the
component then supplies every label.
-/

namespace TetraStereo.Combinatorics.HexagonCage
variable {I : Type}
variable {G : I → I → Prop} {r s : Ring I}

/-- Distinct sets of six sites sharing the two-edge path a-x-b. -/
def Touch (G : I → I → Prop) (r s : Ring I) : Prop :=
  Cycle G r ∧ Cycle G s ∧ ¬ r.sites.Perm s.sites ∧
  ∃ x a b, a ≠ b ∧ G x a ∧ G x b ∧
    x ∈ r.sites ∧ a ∈ r.sites ∧ b ∈ r.sites ∧
    x ∈ s.sites ∧ a ∈ s.sites ∧ b ∈ s.sites

/-- Some nonsingleton connected component of the overlap graph covers
every vertex. Edges outside the component are permitted. -/
def Component (G : I → I → Prop) : Prop :=
  ∃ r s, Touch G r s ∧ ∀ i, ∃ t, Relation.ReflTransGen (Touch G) r t ∧ i ∈ t.sites

private def forward (r : Ring I) : Ring I := ⟨r.a,r.u,r.c,r.z,r.b,r.x⟩
private def backward (r : Ring I) : Ring I := ⟨r.x,r.b,r.z,r.c,r.u,r.a⟩

private theorem rotate_sites (r : Ring I) : (forward r).sites.Perm r.sites :=
  List.perm_append_comm (l₁ := [r.a,r.u,r.c,r.z,r.b]) (l₂ := [r.x])

private theorem reverse_sites (r : Ring I) : (backward r).sites.Perm r.sites :=
  List.Perm.cons r.x (List.reverse_perm [r.a,r.u,r.c,r.z,r.b])

private theorem rotate_ring (h : Cycle G r) : Cycle G (forward r) :=
  ⟨h.au,h.uc,h.cz,h.zb,h.bx,h.xa,h.nodup.perm (rotate_sites r).symm⟩

private theorem reverse_ring (hs : ∀ {i j}, G i j → G j i) (h : Cycle G r) :
    Cycle G (backward r) :=
  ⟨hs h.bx,hs h.zb,hs h.cz,hs h.uc,hs h.au,hs h.xa,h.nodup.perm (reverse_sites r).symm⟩

private theorem center (hr : Cycle G r) {x : I} (hx : x ∈ r.sites) :
    ∃ t, Cycle G t ∧ t.sites.Perm r.sites ∧ t.x = x := by
  have h₁ := rotate_ring hr
  have h₂ := rotate_ring h₁
  have h₃ := rotate_ring h₂
  have h₄ := rotate_ring h₃
  have h₅ := rotate_ring h₄
  have e₁ := rotate_sites r
  have e₂ := (rotate_sites _).trans e₁
  have e₃ := (rotate_sites _).trans e₂
  have e₄ := (rotate_sites _).trans e₃
  have e₅ := (rotate_sites _).trans e₄
  simp [Ring.sites] at hx
  rcases hx with h|h|h|h|h|h
  · exact ⟨_,hr,List.Perm.refl _,h.symm⟩
  · exact ⟨_,h₁,e₁,h.symm⟩
  · exact ⟨_,h₂,e₂,h.symm⟩
  · exact ⟨_,h₃,e₃,h.symm⟩
  · exact ⟨_,h₄,e₄,h.symm⟩
  · exact ⟨_,h₅,e₅,h.symm⟩

theorem Girth.induced (g : Girth G) (hs : ∀ {i j}, G i j → G j i)
    (hr : Cycle G r) {a : I} (ha : a ∈ r.sites) (hxa : G r.x a) :
    a = r.a ∨ a = r.b := by
  have n := hr.nodup
  simp [Ring.sites] at n ha
  have hxu : ¬ G r.x r.u := by
    intro he
    exact (g.path hr.xa hr.au (hs he) (by grind) (by grind)).1 rfl
  have hxz : ¬ G r.x r.z := by
    intro he
    exact (g.path (hs hr.bx) (hs hr.zb) (hs he) (by grind) (by grind)).1 rfl
  have hxc := (g.path hr.xa hr.au hr.uc (by grind) (by grind)).2.1
  have hxx := g.loop r.x
  grind

theorem Girth.orient (g : Girth G) (hs : ∀ {i j}, G i j → G j i) (hr : Cycle G r)
    {x a b : I} (hab : a ≠ b) (hxa : G x a) (hxb : G x b)
    (hx : x ∈ r.sites) (ha : a ∈ r.sites) (hb : b ∈ r.sites) :
    ∃ t, Cycle G t ∧ t.sites.Perm r.sites ∧ t.x = x ∧ t.a = a ∧ t.b = b := by
  obtain ⟨t,ht,perm,e⟩ := center hr hx
  subst x
  have la := g.induced hs ht (perm.symm.subset ha) hxa
  have lb := g.induced hs ht (perm.symm.subset hb) hxb
  rcases la with la|la
  · exact ⟨t,ht,perm,rfl,la.symm,by grind⟩
  · exact ⟨_,reverse_ring hs ht,(reverse_sites _).trans perm,rfl,la.symm,
      show t.a = b by grind⟩

theorem Touch.legal (h : Touch G r s) (hs : ∀ {i j}, G i j → G j i) (g : Girth G) :
    ∃ l, Legal G l ∧ l.src.sites.Perm r.sites ∧ l.dst.sites.Perm s.sites := by
  obtain ⟨hr,ht,hne,x,a,b,hab,hxa,hxb,hx,ha,hb,hx',ha',hb'⟩ := h
  obtain ⟨u,hu,pr,ex,ea,eb⟩ := g.orient hs hr hab hxa hxb hx ha hb
  obtain ⟨v,hv,ps,dx,da,db⟩ := g.orient hs ht hab hxa hxb hx' ha' hb'
  have hn : u ≠ v := by
    intro h
    subst v
    exact hne (pr.symm.trans ps)
  obtain ⟨l,hl,p,q⟩ := g.link hs hu hv (ex.trans dx.symm) (ea.trans da.symm)
    (eb.trans db.symm) hn
  exact ⟨l,hl,p.trans pr,q.trans ps⟩

variable [Fintype I] [DecidableEq I] [DecidableRel G] {atoms : List I}

omit [Fintype I] in
theorem ClosedAt.reaches {T : List I} (h : ClosedAt (legalLinks G atoms) T)
    (hs : ∀ {i j}, G i j → G j i) (all : ∀ i, i ∈ atoms) (g : Girth G)
    (path : Relation.ReflTransGen (Touch G) r s) (sub : r.sites ⊆ T) : s.sites ⊆ T := by
  induction path with
  | refl => exact sub
  | tail _ e ih =>
    obtain ⟨l,hl,a,b⟩ := e.legal hs g
    exact b.symm.subset.trans (h l (legalLinks_complete all hl) (a.subset.trans ih))

theorem findCover_component (hs : ∀ {i j}, G i j → G j i)
    (all : ∀ i, i ∈ atoms) (g : Girth G) (c : Component G) :
    ∃ u, findCover G atoms = some u := by
  obtain ⟨r,s,h,full⟩ := c
  obtain ⟨l,hl,pr,_⟩ := h.legal hs g
  let pool := legalLinks G atoms
  let S := l.dst.sites ++ l.src.sites
  have hl' : l ∈ pool := legalLinks_complete all hl
  have hready : Ready G l.src.sites (fromRoot pool l).links :=
    ⟨hl,List.Subset.refl _,
      grow_ready (fun _ h => legalLinks_sound h) _ _⟩
  have closed := grow_closed (pool := pool) (S := S) (k := Fintype.card I)
    (Nat.le_add_left _ _)
  have hc : Cover G (fromRoot pool l) := by
    refine ⟨hs,hready,?_⟩
    intro i
    obtain ⟨t,path,hi⟩ := full i
    have hr := pr.symm.subset.trans (List.subset_append_right l.dst.sites _)
    exact closed.reaches hs all g path (hr.trans (subset_extend S _)) hi
  exact findCover_complete all hc

assert_kernel_only Girth.induced
assert_kernel_only Girth.orient
assert_kernel_only Touch.legal
assert_kernel_only ClosedAt.reaches
assert_kernel_only findCover_component

end TetraStereo.Combinatorics.HexagonCage
