import TetraStereo.Combinatorics.HexagonHydrogenGraph
import TetraStereo.Combinatorics.HexagonCageBoat

/-!
# Completions containing the specified overlap

The induced cage contains the nine original positions. If the boat
was on the second side, exchange the two arms of the chart without
changing that set of positions. For a labelled carbon model, lift the
induced map through the placement and retain all nine original labels.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

private theorem anchor_core {g : Template} {i j : Bool} {tail : List Code}
    (h : g.sites = coreSites i j ++ tail) (O a b c : V) :
    ∀ v ∈ [O,O+a,O+b,O+(a-c),O+distal a b c i,O+(b-c),O+(a-fourth a b c),
      O+distal a b (fourth a b c) j,O+(b-fourth a b c)],
      ∃ x ∈ g.sites, point O a b c x = v := by
  intro v hv
  have hv' : v ∈ (coreSites i j).map (point O a b c) := by
    simpa only [coreSites,List.map_cons,List.map_nil,ptX,ptA,ptB,ptU,ptFirst,ptI,
      ptW,ptSecond,ptY] using hv
  obtain ⟨x,hx,he⟩ := List.mem_map.mp hv'
  exact ⟨x,h ▸ List.mem_append.mpr (.inl hx),he⟩

theorem forced_completion_anchored {C : V → Prop} {H : V → V → Prop}
    {X A B U F Z W D Y : V} (G : Strong C H)
    (localData : Two X A B U F Z W D Y) (hX : C X) (hA : C A) (hB : C B)
    (hU : C U) (hF : C F) (hZ : C Z) (hW : C W) (hD : C D) (hY : C Y) :
    ∃ g f, (g = adamantane ∨ g = bridged) ∧ Induced C g f ∧
      ∀ v ∈ [X,A,B,U,F,Z,W,D,Y], ∃ x ∈ g.sites, f x = v := by
  obtain ⟨a,b,c,i,j,ht,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := localData.normal
  have p : Pair C X a b c i j := ⟨hX,hA,hB,hU,hF,hZ,hW,hD,hY⟩
  cases i <;> cases j
  · exact ⟨adamantane,_,.inl rfl,chair_chair (strong_base G) ht p,
      anchor_core (g:=adamantane) (i:=false) (j:=false) (tail:=[K.R]) rfl X a b c⟩
  · refine ⟨bridged,_,.inr rfl,boat_chair G ht.fourth p.flip,?_⟩
    intro v hv
    apply anchor_core (g:=bridged) (i:=true) (j:=false)
      (tail:=[K.M,K.N,K.R,K.P,K.Q,K.K₁,K.L,K.S,K.T]) rfl X a b (fourth a b c) v
    simp only [fourth_involutive,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    tauto
  · exact ⟨bridged,_,.inr rfl,boat_chair G ht p,
      anchor_core (g:=bridged) (i:=true) (j:=false)
        (tail:=[K.M,K.N,K.R,K.P,K.Q,K.K₁,K.L,K.S,K.T]) rfl X a b c⟩
  · exact (double_excluded G ht p.core).elim

open HexagonCage

variable {I : Type} {G : I → I → Prop} {p : I → V} {hands : List (Hand I)}

def LabelInduced (G : I → I → Prop) (g : Template) (f : Code → I) : Prop :=
  (∀ x ∈ g.sites, ∀ y ∈ g.sites, f x = f y → x = y) ∧
  (∀ x ∈ g.sites, ∀ y ∈ g.sites, G (f x) (f y) ↔ Linked g x y)

theorem forced_completion_labels {H : V → V → Prop}
    {r : HexagonCage.Ring I} {w d y : I}
    (m : Model G hands p) (s : ∀ {i j}, G i j → G j i)
    (graph : ContactGraph G p) (h : Strong (Set.range p) H)
    (l : Legal G (.two r w d y)) :
    ∃ g f, (g = adamantane ∨ g = bridged) ∧ LabelInduced G g f ∧
      Induced (Set.range p) g (p ∘ f) ∧
      ∀ i ∈ [r.x,r.a,r.b,r.u,r.c,r.z,w,d,y], ∃ x ∈ g.sites, f x = i := by
  obtain ⟨g,u,hg,hu,ho⟩ := forced_completion_anchored h (m.two s l)
    ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩
  let f : Code → I := fun x => if hx : x ∈ g.sites then Classical.choose (hu.1 x hx) else r.x
  have pf : ∀ x ∈ g.sites, p (f x) = u x := by
    intro x hx
    dsimp only [f]
    rw [dif_pos hx]
    exact Classical.choose_spec (hu.1 x hx)
  have em : Induced (Set.range p) g (p ∘ f) := by
    refine ⟨fun x _ => ⟨f x,rfl⟩,?_,?_⟩
    · intro x hx z hz he
      apply hu.2.1 x hx z hz
      simpa only [Function.comp_apply,pf x hx,pf z hz] using he
    · intro x hx z hz
      simp only [Function.comp_apply,pf x hx,pf z hz]
      exact hu.2.2 x hx z hz
  refine ⟨g,f,hg,⟨?_,?_⟩,em,?_⟩
  · intro x hx z hz he
    exact em.2.1 x hx z hz (congrArg p he)
  · intro x hx z hz
    exact (Iff.intro (m.bond _ _) (graph _ _)).trans (em.2.2 x hx z hz)
  · intro i hi
    have hv : p i ∈ [r.x,r.a,r.b,r.u,r.c,r.z,w,d,y].map p :=
      List.mem_map.mpr ⟨i,hi,rfl⟩
    obtain ⟨x,hx,he⟩ := ho (p i) hv
    exact ⟨x,hx,m.inj ((pf x hx).trans he)⟩

assert_kernel_only forced_completion_anchored
assert_kernel_only forced_completion_labels

end
end TetraStereo.Combinatorics.HexagonHydrogen
