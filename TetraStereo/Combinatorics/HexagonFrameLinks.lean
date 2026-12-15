import TetraStereo.Combinatorics.HexagonFrameGirth
import TetraStereo.Combinatorics.HexagonCageLink

/-!
# The graph test really supplies the two local overlap types

Two simple six-cycles presented in a common order A-X-B either extend
differently at both ends or have one more edge in common. Girth excludes
an additional return. A third three-edge arm gives a legal link as well.
-/

namespace TetraStereo.Combinatorics.HexagonCage

variable {I : Type} {G : I → I → Prop} {r s : Ring I}

private def roll (r : Ring I) : Ring I := ⟨r.b,r.x,r.a,r.u,r.c,r.z⟩
private def flip (r : Ring I) : Ring I := ⟨r.x,r.b,r.z,r.c,r.u,r.a⟩

private theorem roll_perm (r : Ring I) : (roll r).sites.Perm r.sites :=
  List.perm_append_comm (l₁ := [r.b]) (l₂ := [r.x,r.a,r.u,r.c,r.z])

private theorem flip_perm (r : Ring I) : (flip r).sites.Perm r.sites :=
  List.Perm.cons r.x (List.reverse_perm [r.a,r.u,r.c,r.z,r.b])

private theorem roll_cycle (h : Cycle G r) : Cycle G (roll r) :=
  ⟨h.bx,h.xa,h.au,h.uc,h.cz,h.zb,h.nodup.perm (roll_perm r).symm⟩

private theorem flip_cycle (hs : ∀ {i j}, G i j → G j i) (h : Cycle G r) :
    Cycle G (flip r) :=
  ⟨hs h.bx,hs h.zb,hs h.cz,hs h.uc,hs h.au,hs h.xa,h.nodup.perm (flip_perm r).symm⟩

private theorem no_square (g : Girth G) {x a u c : I} (hxa : G x a) (hau : G a u)
    (huc : G u c) (hxc : G x c) (hxu : x ≠ u) : a = c := by
  by_contra hac
  exact (g.path hxa hau huc hxu hac).2.1 hxc

private theorem share_u (g : Girth G) (hs : ∀ {i j}, G i j → G j i)
    {x a u c z b d y : I} (hr : Cycle G ⟨x,a,u,c,z,b⟩) (ht : Cycle G ⟨x,a,u,d,y,b⟩)
    (hzy : z ≠ y) :
    Legal G (.three (roll ⟨x,a,u,c,z,b⟩) y d) := by
  refine ⟨roll_cycle hr, roll_cycle ht, hzy, ?_⟩
  change c ≠ d
  intro he
  subst d
  have hn : c ≠ b := by
    have he := hr.nodup
    simp [Ring.sites] at he
    tauto
  exact hzy (no_square g hr.cz hr.zb (hs ht.zb) ht.cz hn)

theorem Girth.link (g : Girth G) (hs : ∀ {i j}, G i j → G j i)
    (hr : Cycle G r) (ht : Cycle G s) (hx : r.x = s.x) (ha : r.a = s.a)
    (hb : r.b = s.b) (hne : r ≠ s) :
    ∃ l, Legal G l ∧ l.src.sites.Perm r.sites ∧ l.dst.sites.Perm s.sites := by
  rcases r with ⟨x,a,u,c,z,b⟩
  rcases s with ⟨x',a',w,d,y,b'⟩
  dsimp only at hx ha hb
  subst x' a' b'
  by_cases hu : u = w
  · subst w
    by_cases hz : z = y
    · subst y
      have hn : u ≠ z := by
        have he := hr.nodup
        simp [Ring.sites] at he
        tauto
      have hc : c = d := no_square g hr.uc hr.cz (hs ht.cz) ht.uc hn
      subst d
      exact (hne rfl).elim
    exact ⟨.three (roll ⟨x,a,u,c,z,b⟩) y d, share_u g hs hr ht hz,
      roll_perm _, roll_perm ⟨x,a,u,d,y,b⟩⟩
  by_cases hz : z = y
  · subst y
    let r : Ring I := ⟨x,a,u,c,z,b⟩
    let s : Ring I := ⟨x,a,w,d,z,b⟩
    exact ⟨.three (roll (flip r)) w d,
      share_u g hs (flip_cycle hs hr) (flip_cycle hs ht) hu,
      (roll_perm (flip r)).trans (flip_perm r), (roll_perm (flip s)).trans (flip_perm s)⟩
  exact ⟨.two ⟨x,a,u,c,z,b⟩ w d y, ⟨hr,ht,hu,hz⟩, List.Perm.refl _,List.Perm.refl _⟩

theorem Girth.edge_ne (g : Girth G) {i j : I} (h : G i j) : i ≠ j := by
  intro he
  subst j
  exact g.loop i h

theorem Girth.third (g : Girth G) (hs : ∀ {i j}, G i j → G j i)
    (hr : Cycle G r) (ht : Third G r) : ∃ w y, Legal G (.three r w y) := by
  obtain ⟨w,y,hxw,hwy,hcy,haw,hbw,huy,hzy,hyx,hcw⟩ := ht
  refine ⟨w,y,hr,⟨hr.xa,hr.au,hr.uc,hcy,hs hwy,hs hxw,?_⟩,hbw,hzy⟩
  have hn := hr.nodup
  simp [Ring.sites] at hn
  have hxu : r.x ≠ r.u := by tauto
  have hac : r.a ≠ r.c := by tauto
  have hxy := Ne.symm hyx
  have huw : r.u ≠ w := by
    intro h
    subst w
    exact (g.path hr.xa hr.au (hs hxw) hxu (g.edge_ne (hs hr.xa))).1 rfl
  have hay : r.a ≠ y := by
    intro h
    subst y
    exact (g.path hr.au hr.uc hcy hac (g.edge_ne (hs hr.au))).1 rfl
  have hxw' := g.edge_ne hxw
  have hcy' := g.edge_ne hcy
  have hyw := g.edge_ne (hs hwy)
  simp [Link.dst, Ring.sites, hxy,hcw,huw,hay,hxw',hcy',hyw,haw,huy]
  tauto

assert_kernel_only Girth.link
assert_kernel_only Girth.third

end TetraStereo.Combinatorics.HexagonCage
