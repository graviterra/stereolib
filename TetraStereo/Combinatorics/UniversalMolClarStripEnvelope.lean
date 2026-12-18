import TetraStereo.Combinatorics.UniversalMolClarStripCuts

/-! # Enclosing all variation on one cut

Integrate the restricted price differences and take the pointwise
minimum of their potentials. The cells where at least one potential
exceeds the minimum enclose all the variation. On any edge of their
boundary the minimum and a higher potential witness different
prices. Thus each such edge occurs in the original active union.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P : Perm I} {A : Finset (Perm I)}
  {T : Finset (Sites I)} {a : Chart E} {B : Finset Point}

def Wall (D : Net (Edge E) (Face B)) (S : Finset (Face B)) (e : Edge E) :=
  Out D S e ∨ Into D S e

structure Envelope (a : Chart E) (A : Finset (Perm I)) (P : Perm I) (T : Finset (Sites I))
    (S : Finset (Face B)) (h : Face B → ℤ) : Prop where
  out : none ∉ S
  live : S.Nonempty
  quiet : ∀ e, Sum.inr (R e) ∉ T → drop (net a B) h e = 0
  cap : ∀ e, drop (net a B) h e ≤ price P e
  strict : ∀ e, Out (net a B) S e → drop (net a B) h e < price P e
  wall : ∀ e, Wall (net a B) S e → Sum.inr (R e) ∈ T ∧ Used A e
  covers : ∀ e, Sum.inr (R e) ∈ T → Mobile A P (R e) → Used A e →
    Touching (net a B) S e

theorem local_cap (P Q : Perm I) (T : Finset (Sites I)) (e : Edge E) :
    localDrop T P Q e ≤ price P e := by
  unfold localDrop
  split
  · exact sub_le_self _ (nonneg _ _)
  exact nonneg _ _

theorem Pool.lower (C : Pool E A P T) {x : Perm I → Face B → ℤ}
    (root : ∀ Q ∈ A, x Q none = 0)
    (diff : ∀ Q ∈ A, ∀ e, drop (net a B) (x Q) e = localDrop T P Q e) :
    ∃ S h, Envelope (B := B) a A P T S h := by
  let D := net a B
  choose witness mem least using fun f => A.exists_min_image (fun Q => x Q f) ⟨P,C.base⟩
  let h (f) := x (witness f) f
  let S := univ.filter fun f => ∃ Q ∈ A, h f < x Q f
  have peak {f} (m : f ∈ S) : ∃ Q ∈ A, h f < x Q f := (mem_filter.mp m).2
  have flat {f} (n : f ∉ S) (Q) (m : Q ∈ A) : x Q f = h f :=
    le_antisymm (not_lt.mp fun k => n (mem_filter.mpr ⟨mem_univ _,Q,m,k⟩)) (least f Q m)
  have le (e : Edge E) : localDrop T P (witness (D.s e)) e ≤ drop D h e := by
    rw [← diff _ (mem _)]
    exact sub_le_sub_left (least _ _ (mem _)) _
  have ge (e : Edge E) : drop D h e ≤ localDrop T P (witness (D.t e)) e := by
    rw [← diff _ (mem _)]
    exact sub_le_sub_right (least _ _ (mem _)) _
  have rise (e : Edge E) (u : Out D S e) :
      ∃ Q ∈ A, drop D h e < localDrop T P Q e := by
    obtain ⟨Q,m,k⟩ := peak u.1
    refine ⟨Q,m,?_⟩
    rw [← diff _ m]
    change h (D.s e) - h (D.t e) < x Q (D.s e) - x Q (D.t e)
    rw [flat u.2 Q m];omega
  have fall (e : Edge E) (u : Into D S e) :
      ∃ Q ∈ A, localDrop T P Q e < drop D h e := by
    obtain ⟨Q,m,k⟩ := peak u.2
    refine ⟨Q,m,?_⟩
    rw [← diff _ m]
    change x Q (D.s e) - x Q (D.t e) < h (D.s e) - h (D.t e)
    rw [flat u.1 Q m];omega
  have covers (e : Edge E) (m : Sum.inr (R e) ∈ T) (v : Mobile A P (R e)) (b : Used A e) :
      Touching D S e := by
    obtain ⟨Q,hq,W,hw,n⟩ := to_variation C.base m v b
    by_contra miss
    obtain ⟨s,t⟩ := not_or.mp miss
    apply n
    rw [← diff _ hq,← diff _ hw]
    exact congrArg₂ (· - ·) ((flat s _ hq).trans (flat s _ hw).symm)
      ((flat t _ hq).trans (flat t _ hw).symm)
  refine ⟨S,h,?_,?_,?_,fun e => (ge e).trans (local_cap _ _ _ _),?_,?_,covers⟩
  · intro m
    obtain ⟨Q,hq,k⟩ := peak m
    exact (ne_of_lt k) ((root _ (mem _)).trans (root _ hq).symm)
  · obtain ⟨Q,hq,r,m,n⟩ := C.rich
    rcases covers (chosen (C.allowed _ C.base) r) m ⟨Q,hq,n⟩ ⟨P,C.base,rfl⟩ with u|u
    · exact ⟨_,u⟩
    exact ⟨_,u⟩
  · intro e n
    have x := le e
    have y := ge e
    simp only [localDrop,if_neg n] at x y
    exact le_antisymm y x
  · intro e u
    obtain ⟨Q,_,k⟩ := rise e u
    exact k.trans_le (local_cap _ _ _ _)
  · intro e u
    apply from_variation
    rcases u with out|ent
    · obtain ⟨Q,m,k⟩ := rise e out
      exact ⟨_,mem _,Q,m,ne_of_lt ((le e).trans_lt k)⟩
    obtain ⟨Q,m,k⟩ := fall e ent
    exact ⟨Q,m,_,mem _,ne_of_lt (k.trans_le (ge e))⟩

theorem Pool.envelope [Fintype I] (C : Pool E A P T) (G : Solid a B) :
    ∃ S h, Envelope (B := B) a A P T S h := by
  have potential (Q : Perm I) : ∃ x : Face B → ℤ, Q ∈ A → x none = 0 ∧
      ∀ e, drop (net a B) x e = localDrop T P Q e := by
    by_cases m : Q ∈ A
    · obtain ⟨x,hx⟩ := integrate G (local_regular (C.allowed _ C.base) (C.allowed _ m)
        (C.closed _ C.base) (C.closed _ m))
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun h => (m h).elim⟩
  choose x ok using potential
  exact C.lower (x := x) (fun Q m => (ok Q m).1) (fun Q m => (ok Q m).2)

assert_kernel_only Pool.envelope
end
end TetraStereo.Clar.Hex.Strip
