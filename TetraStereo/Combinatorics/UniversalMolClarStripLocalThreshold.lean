import TetraStereo.Combinatorics.UniversalMolClarStripLocalMarks

/-! # A local matching selects a unique gap

The selected bond between two cells forces profile value zero
before the bond and one after it. The two end markers correspond
to the two constant profiles. Every choice selects exactly one
marker, and its position determines the local matching.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {A : Finset (Perm I)}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)} {Z W T V : Perm I}
  {x y : Face B → ℤ} {d : Direction} {b o e j : Edge E}
  (H : Region a Z W S) (G : Solid a B) (C : Chain a A S) (axisLine : Aligned d S)
  (F : Gates a S d b o) (p : Profile a S Z T x)
include H G C F p

theorem Profile.select (t : LocalChoice a A S T) :
    ∃ e ∈ marks a A S b o, T (R e) = L e := by
  by_contra! no
  have vanish (e : Edge E) (h : PairIn (net a B) S e) :
      x ((net a B).s e) = x ((net a B).t e) := by
    have n : T (R e) ≠ L e := by
      intro k
      obtain ⟨V,v,eq⟩ := t.2 (R e) (at_right (e := e) (.inl h.1))
      have u : Used A e := ⟨V,v,eq.trans k⟩
      exact no e (by simp [marks,internalBonds,h,u]) k
    rw [p.internal H G C h,price,if_neg n,add_zero]
  have low := p.incoming H F.low
  have high := p.outgoing H F.high
  rw [price,if_neg (no b (by simp [marks]))] at low
  rw [price,if_neg (no o (by simp [marks]))] at high
  have := H.connected G x vanish F.low.2 F.high.1
  omega

include axisLine

theorem Profile.threshold (m : Place a S b o e) (h : T (R e) = L e)
    {f : Face B} (k : f ∈ S) :
    x f = if gap a B d b e < axis d f then 1 else 0 := by
  have lim := p.bounds H G axisLine k
  have u : price T e = 1 := if_pos h
  rcases m with rfl|rfl|t
  · have z := p.incoming H F.low
    have q := F.least _ k
    have w := p.monotone H G C axisLine F.low.2 k q
    rw [gap,if_pos rfl];split <;> omega
  · have z := p.outgoing H F.high
    have q := F.most _ k
    have w := p.monotone H G C axisLine k F.high.1 q
    rw [gap,if_neg F.distinct.symm];split <;> omega
  have z := p.internal H G C t
  have r := p.bounds H G axisLine t.1
  have s := p.bounds H G axisLine t.2
  have a1 := axisLine.advance t
  have ne : e ≠ b := fun eq => F.low.1 (eq ▸ t.1)
  rw [gap,if_neg ne]
  split
  · next hlt =>
    have w := p.monotone H G C axisLine t.2 k (by omega)
    omega
  · next hle =>
    have w := p.monotone H G C axisLine k t.1 (by omega)
    omega

theorem Profile.common (q : Profile a S Z V y) (m : Place a S b o e)
    (h : T (R e) = L e) (v : V (R e) = L e) : traceOn a S T = traceOn a S V := by
  apply p.same q
  intro f k
  exact (p.threshold H G C axisLine F m h k).trans (q.threshold H G C axisLine F m v k).symm

theorem Profile.unique (m : Place a S b o e) (n : Place a S b o j)
    (h : T (R e) = L e) (v : T (R j) = L j) : e = j := by
  apply F.unique axisLine m n
  have no {i k} (u : Place a S b o i) (w : Place a S b o k)
      (s : T (R i) = L i) (t : T (R k) = L k) :
      ¬ gap a B d b i < gap a B d b k := by
    intro lt
    obtain ⟨f,hf,eq⟩ := F.larger u w lt
    have a1 := p.threshold H G C axisLine F u s hf
    have a2 := p.threshold H G C axisLine F w t hf
    rw [if_pos (lt.trans_eq eq)] at a1
    rw [eq,if_neg (lt_irrefl _)] at a2
    omega
  exact le_antisymm (not_lt.mp (no n m v h)) (not_lt.mp (no m n h v))

assert_kernel_only Profile.select
assert_kernel_only Profile.common
assert_kernel_only Profile.unique
end
end TetraStereo.Clar.Hex.Strip
