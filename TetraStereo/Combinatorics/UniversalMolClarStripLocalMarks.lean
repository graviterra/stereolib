import TetraStereo.Combinatorics.UniversalMolClarStripLocalHeight

/-! # Distinguishing bonds on a chain

Choose an incoming bond at the first cell and an outgoing bond
at the last cell. Together with the internal bonds these are
ordered by the gaps between cells, including the two end gaps.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {A : Finset (Perm I)} {a : Chart E}
  {B : Finset Point} {S : Finset (Face B)} {d : Direction} {b o e j : Edge E}

structure Gates (a : Chart E) (S : Finset (Face B)) (d : Direction) (b o : Edge E) : Prop where
  low : Into (net a B) S b
  high : Out (net a B) S o
  least : ∀ f ∈ S, axis d ((net a B).t b) ≤ axis d f
  most : ∀ f ∈ S, axis d f ≤ axis d ((net a B).s o)

def Place (a : Chart E) (S : Finset (Face B)) (b o e : Edge E) :=
  e = b ∨ e = o ∨ PairIn (net a B) S e

def gap (a : Chart E) (B : Finset Point) (d : Direction) (b e : Edge E) :=
  if e = b then axis d ((net a B).t b) - 1 else axis d ((net a B).s e)

theorem Aligned.gates [Fintype I] (L : Aligned d S) (G : Solid a B) (m : S.Nonempty) :
    ∃ b o, Gates a S d b o := by
  obtain ⟨f,hf,t⟩ := S.exists_min_image (axis d) m
  obtain ⟨g,hg,u⟩ := S.exists_max_image (axis d) m
  obtain ⟨b,ent,r⟩ := L.enter G hf
  obtain ⟨o,out,s⟩ := L.leave G hg
  exact ⟨b,o,ent,out,by rw [r];exact t,by rw [s];exact u⟩

variable (F : Gates a S d b o)
include F

theorem Gates.distinct : b ≠ o := fun k => F.low.1 (k.symm ▸ F.high.1)

theorem Gates.source (m : Place a S b o e) (n : e ≠ b) :
    (net a B).s e ∈ S ∧ gap a B d b e = axis d ((net a B).s e) := by
  refine ⟨?_,if_neg n⟩
  rcases m.resolve_left n with rfl|h
  · exact F.high.1
  exact h.1

theorem Gates.before (m : Place a S b o e) (n : e ≠ b) :
    gap a B d b b < gap a B d b e := by
  obtain ⟨h,eq⟩ := F.source m n
  have t := F.least _ h
  rw [eq,gap,if_pos rfl];omega

theorem Gates.after (L : Aligned d S) (h : PairIn (net a B) S e) :
    gap a B d b e < gap a B d b o := by
  have ne : e ≠ b := fun k => F.low.1 (k ▸ h.1)
  have v := F.most _ h.2
  have u := L.advance h
  rw [gap,gap,if_neg ne,if_neg F.distinct.symm];omega

theorem Gates.unique (L : Aligned d S) (m : Place a S b o e) (n : Place a S b o j)
    (k : gap a B d b e = gap a B d b j) : e = j := by
  by_cases r : e = b
  · subst e
    exact by_contra fun h => (F.before n (Ne.symm h)).ne k
  by_cases t : j = b
  · subst j
    exact ((F.before m r).ne k.symm).elim
  rcases m.resolve_left r with rfl|u <;> rcases n.resolve_left t with rfl|v
  · rfl
  · exact ((F.after L v).ne k.symm).elim
  · exact ((F.after L u).ne k).elim
  rw [gap,gap,if_neg r,if_neg t] at k
  exact unique_edge L.out v (L.equal u.1 v.1 k)
    (L.equal u.2 v.2 (by rw [L.advance u,L.advance v,k]))

theorem Gates.larger (m : Place a S b o e) (n : Place a S b o j)
    (k : gap a B d b e < gap a B d b j) : ∃ f ∈ S, gap a B d b j = axis d f := by
  by_cases t : j = b
  · subst j
    by_cases r : e = b
    · subst e;omega
    exact ((F.before m r).not_ge k.le).elim
  exact ⟨_,F.source n t⟩

variable [Fintype I]

def internalBonds (a : Chart E) (A : Finset (Perm I)) (S : Finset (Face B)) :=
  univ.filter fun e => PairIn (net a B) S e ∧ Used A e

def marks (a : Chart E) (A : Finset (Perm I)) (S : Finset (Face B)) (b o : Edge E) :=
  insert b (insert o (internalBonds a A S))

theorem Gates.card (A : Finset (Perm I)) :
    (marks a A S b o).card = (internalBonds a A S).card + 2 := by
  have x : b ∉ internalBonds a A S := fun m => F.low.1 (mem_filter.mp m).2.1.1
  have y : o ∉ internalBonds a A S := fun m => F.high.2 (mem_filter.mp m).2.1.2
  have z : b ∉ insert o (internalBonds a A S) := by simp [x,F.distinct]
  rw [marks,card_insert_of_notMem z,card_insert_of_notMem y]

theorem Gates.marked (C : Chain a A S) (m : e ∈ marks a A S b o) :
    Place a S b o e ∧ Used A e ∧ Sum.inr (R e) ∈ sites a S := by
  simp only [marks,internalBonds,mem_insert,mem_filter,mem_univ,true_and] at m
  rcases m with rfl|rfl|⟨h,g⟩
  · exact ⟨.inl rfl,C.wall _ (.inr F.low),at_right (e := e) (.inr F.low.2)⟩
  · exact ⟨.inr (.inl rfl),C.wall _ (.inl F.high),at_right (e := e) (.inl F.high.1)⟩
  exact ⟨.inr (.inr h),g,at_right (e := e) (.inl h.1)⟩

assert_kernel_only Gates.unique
assert_kernel_only Gates.card
end
end TetraStereo.Clar.Hex.Strip
