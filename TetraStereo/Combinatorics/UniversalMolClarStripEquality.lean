import TetraStereo.Combinatorics.UniversalMolClarStripBoundary

/-! # Every optimal region has a collinear boundary

The flow estimate and the incidence estimate bound the gain in
opposite directions. Equality simultaneously makes the boundary
walk monotone on each side and excludes a priced chord between
boundary faces. A turn would require exactly such a chord.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] {E : I → I → Prop} {P : Perm I}
  {q : K → Perm I} {a : Chart E} {B : Finset Point} {S : K → Finset (Face B)}
  {m : Edge E → ℕ} {u : Face B → ℤ}

theorem optimum (G : Solid a B) (hp : Allowed E P) {n : ℕ} (cl : ClarNumber E n) :
    ∃ m, Optimal a B P (Fin n) m := by
  obtain ⟨k,h,_,m,b,c,v⟩ := minimax G hp
  have eq := Nat.le_antisymm (cl.2 k h.1) (h.2 n cl.1)
  exact ⟨m,b,c,by rw [v _ hp,Fintype.card_fin,eq]⟩

variable (W : Family a P q S) (G : Solid a B)
include W G

theorem Family.track (c : Scale a P u) (i : K)
    (tight : (core a (S i)).card = 3 * (children a S i).card) :
    Track (turn P (q i)) (u ∘ (W.reg i).label) (pos ∘ (W.reg i).label) := by
  let H := W.reg i
  constructor
  · intro x
    rcases H.steps G c x with ⟨h,k⟩|r
    · exact .inl ⟨h,congrArg pos k⟩
    exact .inr r
  intro x y z h k t
  simp only [Function.comp_apply] at t
  obtain ⟨e,s,r⟩ := Arrow.edge G H.out (H.inward z).1 t
  rw [read_pos H.out (H.inward x).1] at r
  have pair : PairIn (net a B) (S i) e :=
    ⟨s.symm ▸ (H.inward z).1,r.symm ▸ (H.inward x).1⟩
  have border : Border (net a B) (S i) ((net a B).s e) := by rw [s];exact (H.inward z).2
  have g := c e (fun v => H.out (v ▸ pair.1)) (fun v => H.out (v ▸ pair.2))
  rw [W.no_chord G tight pair border,drop,s,r] at g
  simp only [Function.comp_apply] at h k
  unfold H at *
  omega

theorem Family.collinear (M : Optimal a B P K m) (i : K) :
    ∃ d, ∀ f g, Border (net a B) (S i) f → Border (net a B) (S i) g →
      across d (pos f) = across d (pos g) := by
  obtain ⟨u,c⟩ := calibrated G W.sw.base
  let H := W.reg i
  obtain ⟨r,s,hr,hs,flow⟩ := W.gain G M c i
  let x : Node P (q i) := (false,⟨_,(mem_moved _).mpr hs⟩)
  let y : Node P (q i) := (true,⟨_,(mem_moved _).mpr hr⟩)
  let v := u ∘ H.label
  have one := loop H.one
  obtain ⟨Y,w⟩ := one.route x y
  have ascent : ∑ t, rise (turn P (q i)) v t = (H.bends.card : ℤ) := H.climbs G c
  have limit := w.bound v
  have incidence := H.euler G
  have sites := (W.tally G i).1
  change ((S i).card : ℤ) ≤ 3 * ((children a S i).card : ℤ) + 1 + v y - v x at flow
  have tight : (core a (S i)).card = 3 * (children a S i).card := by omega
  have sharp : ∑ t, rise (turn P (q i)) v t ≤ v y - v x := by omega
  obtain ⟨d,h⟩ := (W.track G c i tight).straight one w sharp
  refine ⟨d,?_⟩
  intro f g a b
  obtain ⟨l,rfl⟩ := H.labels a
  obtain ⟨k,rfl⟩ := H.labels b
  exact h l k

assert_kernel_only optimum
assert_kernel_only Family.collinear
end
end TetraStereo.Clar.Hex.Strip
