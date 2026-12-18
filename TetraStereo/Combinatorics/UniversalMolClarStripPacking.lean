import TetraStereo.Combinatorics.UniversalMolClarStripOrientation

/-! # Maximum simultaneous alternating cycles bound disjoint straight strips

Apply the active-union theorem just to the reference matching
and the original switches. Each cut is the support of one switch.
The two-choice argument recovers the orientation of that switch,
so the perimeter is precisely its original symmetric difference.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {n : ℕ} {q : Fin n → Perm I}
  {S : Fin n → Finset (Face B)}

def alternatives (P : Perm I) (q : Fin n → Perm I) := insert P (univ.image q)
def supports (P : Perm I) (q : Fin n → Perm I) (i : Fin n) := block P (Moves P (q i))

theorem member (Q : Perm I) : Q ∈ alternatives P q ↔ Q = P ∨ ∃ i, q i = Q := by
  simp [alternatives]

theorem choice (W : Switches E P q) {i} {r : I} (m : Moves P (q i) r)
    {Q} (u : Q ∈ alternatives P q) : Q r = P r ∨ Q r = q i r := by
  rcases (member Q).mp u with rfl|⟨j,rfl⟩
  · exact .inl rfl
  by_cases h : i = j
  · subst j;exact .inr rfl
  exact .inl (W.sep _ _ h _ m)

theorem support_cuts (W : Switches E P q) :
    Cuts E (alternatives P q) P (supports P q) := by
  refine ⟨(member P).mpr (.inl rfl),?_,?_,?_,?_⟩
  · intro Q m
    rcases (member Q).mp m with rfl|⟨j,rfl⟩
    · exact W.base
    exact W.alt j
  · intro i j ne
    exact separate fun r u v => v (W.sep _ _ ne r u)
  · intro Q m i
    have z : internal P (supports P q i) := by intro r;simp [supports]
    refine forward_internal z fun r hr => ?_
    rw [supports,in_block] at hr
    rcases choice W hr m with e|e
    · simp [supports,e,hr]
    rw [supports,in_left,e]
    exact (step_moves ..).mpr hr
  intro i
  obtain ⟨r,h⟩ := W.active i
  exact ⟨q i,(member _).mpr (.inr ⟨i,rfl⟩),r,(in_block ..).mpr h,h⟩

structure Packing (a : Chart E) (P : Perm I) (q : Fin n → Perm I)
    (S : Fin n → Finset (Face B)) : Prop where
  segment : ∀ i, Segment (S i)
  oriented : ∀ i, Region a P (q i) (S i) ∨ Region a (q i) P (S i)
  perimeter : ∀ i e, Wall (net a B) (S i) e ↔ price P e ≠ price (q i) e
  vertices : ∀ i, sites a (S i) = block P (Moves P (q i))
  apart : ∀ i j, i ≠ j → Disjoint (sites a (S i)) (sites a (S j))
  disjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j)

theorem packing (G : Solid a B) (cl : ClarNumber E n) (W : Switches E P q) :
    ∃ S : Fin n → Finset (Face B), Packing a P q S := by
  obtain ⟨S,D⟩ := (support_cuts W).active G cl
  obtain ⟨Z,w,F⟩ := D.simultaneous
  have eq (i) : sites a (S i) = block P (Moves P (q i)) := by
    rw [D.identify]
    apply inter_eq_left.mpr
    have mobile (r) (m : Moves P (q i) r) : Mobile (alternatives P q) P r :=
      ⟨q i,(member _).mpr (.inr ⟨i,rfl⟩),m⟩
    rintro (l|r)
    · simp only [supports,in_left];exact mobile _
    simp only [supports,in_block];exact mobile _
  have orient (i) : Region a P (q i) (S i) ∨ Region a (q i) P (S i) := by
    let H := F.reg i
    have h := (H.sites_eq G (D.chain i).segment).symm.trans (eq i)
    have u (r) : Moves Z (w i) r ↔ Moves P (q i) r := by
      rw [← in_block Z (Moves Z (w i)) r,h,in_block]
    apply H.orient W.base (W.alt i) (single G cl W i) u
    intro r m
    obtain ⟨x,hx,c⟩ := (D.chain i).wall _ (.inl (H.start m))
    obtain ⟨y,hy,b⟩ := (D.chain i).wall _ (.inr (H.stop m))
    change x r = Z r at c
    change y r = w i r at b
    rw [← c,← b]
    exact ⟨choice W ((u _).mp m) hx,choice W ((u _).mp m) hy⟩
  refine ⟨S,fun i => (D.chain i).segment,orient,?_,eq,D.apart,D.disjoint⟩
  intro i e
  rcases orient i with h|h
  · exact h.wall_iff e
  exact (h.wall_iff e).trans ne_comm

assert_kernel_only packing
end
end TetraStereo.Clar.Hex.Strip
