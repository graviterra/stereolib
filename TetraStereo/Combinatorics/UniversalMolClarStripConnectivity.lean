import TetraStereo.Combinatorics.UniversalMolClarStripRegion

/-! # Connectivity on both sides of a single change

There is no Jordan curve hypothesis. Constancy on a side of
the boundary is first propagated along the changed orbit.
Extending by that constant on the other side reduces the rest
to the escape property of the dual.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P Q : Perm I}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)} {V : Type*}

theorem network (G : Solid a B) (h : Face B → V)
    (k : ∀ e, h ((net a B).s e) = h ((net a B).t e)) (p q) : h p = h q := by
  have root (f) : h f = h none := by
    by_contra n
    obtain ⟨e,m,d⟩ := escape G (fun f => h f ≠ h none) (fun ne => ne rfl) ⟨f,n⟩
    exact d ((k e).symm.trans_ne m)
  exact (root p).trans (root q).symm

theorem on_side (G : Solid a B) (S : Finset (Face B)) (h : Face B → V)
    (eq : ∀ e, PairIn (net a B) S e → h ((net a B).s e) = h ((net a B).t e))
    {v : V} (leaves : ∀ e, Out (net a B) S e → h ((net a B).s e) = v)
    (enters : ∀ e, Into (net a B) S e → h ((net a B).t e) = v)
    {p q : Face B} (hp : p ∈ S) (hq : q ∈ S) : h p = h q := by
  let y (f : Face B) := if f ∈ S then h f else v
  have step (e) : y ((net a B).s e) = y ((net a B).t e) := by
    unfold y
    split_ifs with m n n
    · exact eq e ⟨m,n⟩
    · exact leaves e ⟨m,n⟩
    · exact (enters e ⟨m,n⟩).symm
    · rfl
  simpa only [y,if_pos hp,if_pos hq] using network G y step p q

theorem join (G : Solid a B) (h : Face B → V)
    (eq : ∀ e, PairIn (net a B) S e → h ((net a B).s e) = h ((net a B).t e))
    {e d : Edge E} (share : R d = R e ∨ L d = L e)
    (u : Out (net a B) S e) (v : Into (net a B) S d) :
    h ((net a B).s e) = h ((net a B).t d) := by
  by_cases same : (net a B).s e = (net a B).t d
  · exact congrArg h same
  have ne : e ≠ d := fun t => v.1 (t ▸ u.1)
  obtain ⟨side,hs,ed⟩ : ∃ side : Edge E → I, (side = R ∨ side = L) ∧ side d = side e := by
    rcases share with g|g
    · exact ⟨R,.inl rfl,g⟩
    · exact ⟨L,.inr rfl,g⟩
  obtain ⟨b,_,_,_,s,t⟩ := third G hs ed ne same
  rw [← s,← t]
  exact (eq _ ⟨s.symm ▸ v.2,t.symm ▸ u.1⟩).symm

variable (H : Region a P Q S)
include H

theorem Region.connected (G : Solid a B) (h : Face B → V)
    (eq : ∀ e, PairIn (net a B) S e → h ((net a B).s e) = h ((net a B).t e))
    {p q : Face B} (hp : p ∈ S) (hq : q ∈ S) : h p = h q := by
  let v (r : I) := h (H.first r)
  have one (r) (hr : Moves P Q r) : v r = h (H.last r) :=
    join G h eq (.inl rfl) (H.start hr) (H.stop hr)
  have same (r) (hr : Moves P Q r) : v (step P Q r) = v r :=
    (join G h eq (.inr (by exact (follow P Q r).symm))
      (H.start ((step_moves ..).mpr hr)) (H.stop hr)).trans (one r hr).symm
  obtain ⟨i,hi⟩ := H.one.active
  apply on_side G S h eq (v := v i) _ _ hp hq
  · intro e he
    obtain ⟨u,w⟩ := (H.leaves _).mp he
    have b : chosen H.hp (R e) = e := ext_edge rfl w
    exact (congrArg (fun d => h ((net a B).s d)) b.symm).trans
      (H.one.constant v same _ _ u hi)
  · intro e he
    obtain ⟨u,w⟩ := (H.enters _).mp he
    have b : chosen H.hq (R e) = e := ext_edge rfl w
    exact (congrArg (fun d => h ((net a B).t d)) b.symm).trans
      ((one _ u).symm.trans (H.one.constant v same _ _ u hi))

theorem Region.exterior (G : Solid a B) (h : Face B → V)
    (eq : ∀ e, ¬Touching (net a B) S e → h ((net a B).s e) = h ((net a B).t e))
    {p : Face B} (hp : p ∉ S) : h p = h none := by
  let D := net a B
  have ok (e) (t : PairIn D Sᶜ e) : h (D.s e) = h (D.t e) :=
    eq e fun v => v.elim (mem_compl.mp t.1) (mem_compl.mp t.2)
  have start (r) (hr : Moves P Q r) : Out D Sᶜ (chosen H.hq r) :=
    ⟨mem_compl.mpr (H.stop hr).1,fun d => mem_compl.mp d (H.stop hr).2⟩
  have back (r) (hr : Moves P Q r) : Into D Sᶜ (chosen H.hp r) :=
    ⟨fun d => mem_compl.mp d (H.start hr).1,mem_compl.mpr (H.start hr).2⟩
  let v (r : I) := h (D.t (chosen H.hp r))
  have one (r) (hr : Moves P Q r) : h (D.s (chosen H.hq r)) = v r :=
    join G h ok (.inl rfl) (start r hr) (back r hr)
  have same (r) (hr : Moves P Q r) : v (step P Q r) = v r :=
    (join G h ok (.inr (by exact follow P Q r))
      (start r hr) (back _ ((step_moves ..).mpr hr))).symm.trans (one _ hr)
  obtain ⟨i,hi⟩ := H.one.active
  apply on_side G Sᶜ h ok (v := v i) _ _ (mem_compl.mpr hp) (mem_compl.mpr H.out)
  · intro e he
    obtain ⟨u,w⟩ := (H.enters e).mp ⟨mem_compl.mp he.1,by_contra (fun n => he.2 (mem_compl.mpr n))⟩
    have b : chosen H.hq (R e) = e := ext_edge rfl w
    exact (congrArg (fun d => h (D.s d)) b.symm).trans
      ((one _ u).trans (H.one.constant v same _ _ u hi))
  · intro e he
    obtain ⟨u,w⟩ := (H.leaves e).mp ⟨by_contra (fun n => he.1 (mem_compl.mpr n)),mem_compl.mp he.2⟩
    have b : chosen H.hp (R e) = e := ext_edge rfl w
    exact (congrArg (fun d => h (D.t d)) b.symm).trans
      (H.one.constant v same _ _ u hi)

assert_kernel_only Region.connected
assert_kernel_only Region.exterior
end
end TetraStereo.Clar.Hex.Strip
