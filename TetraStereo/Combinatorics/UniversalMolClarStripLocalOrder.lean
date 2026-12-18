import TetraStereo.Combinatorics.UniversalMolClarStripActive

/-! # The order of the cells of a straight component

All directed internal edges advance one step along the axis.
Every cell also has a departure to the exterior and an arrival
from the exterior of this component.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {a : Chart E} {B : Finset Point}
  {S : Finset (Face B)} {d : Direction} {f g : Face B}

def axis (d : Direction) (f : Face B) := lengthwise d (pos f)

structure Aligned (d : Direction) (S : Finset (Face B)) : Prop where
  out : none ∉ S
  flat : ∀ f ∈ S, ∀ g ∈ S, across d (pos f) = across d (pos g)

theorem Segment.aligned (L : Segment S) : ∃ d, Aligned d S := by
  obtain ⟨d,p,n,e⟩ := L.shape
  have h (f) (m : f ∈ S) : across d (pos f) = across d p := by
    have k := mem_image_of_mem pos m
    rw [e] at k
    obtain ⟨i,_,eq⟩ := mem_image.mp k
    rw [← eq]
    exact parallel _ _ _
  exact ⟨d,L.out,fun f m g v => (h f m).trans (h g v).symm⟩

theorem bond_unique {r l s t : Point} (v : Neighbor l r) (z : Neighbor t s)
    (p : start r l = start s t) (q : finish r l = finish s t) : r = s ∧ l = t := by
  rcases around v with rfl|rfl|rfl <;> rcases around z with rfl|rfl|rfl <;>
    simp only [start₀,start₁,start₂,finish₀,finish₁,finish₂] at p q <;>
    simp [Prod.ext_iff,west,south,north,east] at p q ⊢ <;> omega

theorem unique_edge (out : none ∉ S) {e b : Edge E} (h : PairIn (net a B) S e)
    (s : (net a B).s b = (net a B).s e) (t : (net a B).t b = (net a B).t e) : b = e := by
  obtain ⟨r,l⟩ := bond_unique (a.near _ _ b.property) (a.near _ _ e.property)
    (inj_face s (fun k => out (k ▸ h.1))) (inj_face t (fun k => out (k ▸ h.2)))
  exact ext_edge (a.ri r) (a.li l)

theorem pass {p q : Point} (h : across d p = across d q) (k : Arrow p q) :
    lengthwise d q = lengthwise d p + 1 := by
  obtain ⟨b,rfl⟩ := k
  cases d <;> cases b <;> simp [across,lengthwise,forward,along] at h ⊢ <;> omega

theorem approach (d : Direction) (p : Point) :
    ∃ q, Arrow q p ∧ across d q < across d p := by
  cases d
  · exact ⟨south p,⟨.vertical,by simp [south,forward,along]⟩,by simp [across,south]⟩
  · exact ⟨north (west p),⟨.diagonal,by simp [west,north,forward,along]⟩,
      by simp [across,west,north]⟩
  exact ⟨south p,⟨.vertical,by simp [south,forward,along]⟩,by simp [across,south]⟩

variable (L : Aligned d S)
include L

theorem Aligned.advance {e : Edge E} (h : PairIn (net a B) S e) :
    axis d ((net a B).t e) = axis d ((net a B).s e) + 1 :=
  pass (L.flat _ h.1 _ h.2) (Arrow.of_edge L.out h)

theorem Aligned.equal (m : f ∈ S) (n : g ∈ S) (e : axis d f = axis d g) : f = g := by
  have k := recover (L.flat _ m _ n)
  unfold axis at e
  rw [e,sub_self,zero_along] at k
  exact (read_pos L.out m).symm.trans ((congrArg (face B) k).trans (read_pos L.out n))

variable [Fintype I] (G : Solid a B)
include G

theorem Aligned.next (m : f ∈ S) (n : g ∈ S) (e : axis d g = axis d f + 1) :
    ∃ b : Edge E, (net a B).s b = f ∧ (net a B).t b = g := by
  have k := recover (L.flat _ n _ m)
  unfold axis at e
  rw [e,add_sub_cancel_left] at k
  obtain ⟨b,x,y⟩ := Arrow.edge G L.out m (show Arrow (pos f) (pos g) from ⟨d,k⟩)
  exact ⟨b,x,y.trans (read_pos L.out n)⟩

theorem Aligned.leave (m : f ∈ S) :
    ∃ e : Edge E, Out (net a B) S e ∧ (net a B).s e = f := by
  obtain ⟨p,h,k⟩ := skew d (pos f)
  obtain ⟨e,s,t⟩ := h.edge G L.out m
  refine ⟨e,⟨s.symm ▸ m,?_⟩,s⟩
  rw [t]
  intro n
  have eq := L.flat f m _ n
  rw [at_pos L.out n] at eq
  exact (ne_of_lt k) eq

theorem Aligned.enter (m : f ∈ S) :
    ∃ e : Edge E, Into (net a B) S e ∧ (net a B).t e = f := by
  obtain ⟨p,h,k⟩ := approach d (pos f)
  obtain ⟨r,l,n,s,t⟩ := h.sites
  have hf := read_pos L.out m
  have b : finish r l ∈ B := t.symm ▸ actual L.out (hf.symm ▸ m)
  obtain ⟨e,u,v⟩ := (G.cells r l n).mp (.inr b)
  have te : (net a B).t e = f := by simp only [net,u,v,t,hf]
  refine ⟨e,⟨?_,te.symm ▸ m⟩,te⟩
  simp only [net,u,v,s]
  intro q
  have eq := L.flat _ q _ m
  rw [at_pos L.out q] at eq
  exact (ne_of_lt k) eq

assert_kernel_only unique_edge
assert_kernel_only Aligned.enter
assert_kernel_only Aligned.leave
end
end TetraStereo.Clar.Hex.Strip
