import TetraStereo.Gaussian.CentralPartitionWorst
import TetraStereo.Gaussian.CentralPartitionAxes

/-!
# Graviterra — simultaneous interpolation on the good summand

Every independent scalar column in an invariant old relation gives
every coordinate axis at inputs from the good summand. Only the
preservation of that relation by the individual entries of the
column is needed. No scalar agreement is assumed on the other summand.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
open scoped Classical
variable {V E I J : Type} [AddCommGroup V] [Field E] {D : Old V} {K U : V →+ V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {A : Set V}
  {q : B → V →+ V} {x : V} {a : I → E} {P : Set (I → V)}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

theorem Best.fixed (h : Best D f B A K U q) : Fixed D A := by
  intro T t x hx
  have e : K (T x) = T x := (h.mask.comm _ t x).trans (congrArg T (h.good.fixes _ hx))
  exact e ▸ h.good.into _

variable (split : Events D) (named : ∀ b : B, Central D (f b.val))
include split named

theorem Best.joint (h : Best D f B A K U q) (M : J → V →+ V)
    (m : ∀ i, Central D (M i)) (hx : x ∈ A) (nx : x ≠ 0) (s : Finset J) :
    ∃ p : V →+ V, Central D p ∧ p x ≠ 0 ∧
      ∀ i ∈ s, ∃ b : B, ∀ y, M i (p y) = f b.val (p y) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,(Mask.id D).1,nx,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨p,t,n,e⟩ := ih
    obtain ⟨r,z,_⟩ := resolution split named (m i)
    have ne : p x ∉ residual r := by
      intro hr
      have a := h.greatest _ (m i) r z hr
      rw [h.bad] at a
      exact n ((h.good.fixes _ (h.fixed _ t.old _ hx)).symm.trans a)
    obtain ⟨b,k⟩ := not_forall.mp (show ¬ ∀ b, r b (p x) = 0 from ne)
    refine ⟨_,(z.central b).comp t,k,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨b,fun y => (z.project b).into _⟩
    obtain ⟨d,hd⟩ := e j hj
    refine ⟨d,fun y => ?_⟩
    change M j (r b (p y)) = f d.val (r b (p y))
    rw [(z.central b).comm _ t.old,hd]

variable (comm : ∀ i, ∀ T : V →+ V, D.has (ScalarTerms.graph T) → Function.Commute T (f (a i)))
  (ind : LinearIndependent B a)
include comm ind

theorem Best.row (h : Best D f B A K U q) (hx : x ∈ A)
    (i : I) (s : Finset I) (hi : i ∉ s)
    {T : V →+ V} (t : Central D T) (M : s → V →+ V) (m : ∀ j, Central D (M j))
    (eq : T (f (a i) x) = ∑ j : s, M j (f (a j.val) x)) :
    T x = 0 := by
  by_contra ne
  let L : Option s → V →+ V := fun j => Option.elim j T M
  have c (j) : Central D (L j) := by cases j with
    | none => exact t
    | some j => exact m j
  obtain ⟨p,w,n,k⟩ := h.joint split named L c (h.fixed _ t.old _ hx) ne Finset.univ
  obtain ⟨d,u⟩ := k none (Finset.mem_univ _)
  change ∀ y, T (p y) = f d.val (p y) at u
  choose b e using fun j => k (some j) (Finset.mem_univ _)
  change ∀ j y, M j (p y) = f (b j).val (p y) at e
  have z : f d.val (f (a i) (p x)) = ∑ j : s, f (b j).val (f (a j.val) (p x)) := by
    have y := congrArg p eq
    rw [w.comm _ t.old,u,comm i p w.old,map_sum] at y
    refine y.trans (Finset.sum_congr rfl ?_)
    intro j _
    rw [w.comm _ (m j).old,e,comm _ p w.old]
  rw [w.comm _ t.old,u] at n
  exact n (scalar_sum f ind i (Subtype.val : s → I) (fun j e => hi (e ▸ j.property)) _ _ _ z)

variable [Fintype I] [Module ℚ V] (lin : WithLinear D ℚ) (hd : InAmbient H D)
  (keep : ∀ i, ∀ y ∈ P, f (a i) ∘ y ∈ P) (hp : D.has P) (inv : ColumnInvariant.Invariant D P)
include lin hd keep hp inv

theorem Best.axes (h : Best D f B A K U q) (hx : x ∈ A)
    (v : (fun i => f (a i) x) ∈ P) (l : I) : ColumnInvariant.axis l x ∈ P := by
  suffices ∀ s : Finset I, ∀ i, i ∉ s → x ∈ output P s i from
    output_all (this _ l (Finset.notMem_erase _ _))
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro i hi
    obtain ⟨Y,k,c⟩ := split _ (output_old hp s i) (output_inv inv s i)
    have lifts (j : s) : f (a j.val) x ∈ output P (s.erase j.val) j.val :=
      output_map (keep j.val) (ih _ (Finset.erase_ssubset j.property) _ (Finset.notMem_erase _ _))
    obtain ⟨M,m,e⟩ := central_row hd split hp inv k c v lifts
    have a : x = Y x := sub_eq_zero.mp (h.row split named comm ind hx i s hi (c.minus lin) M m e)
    exact a.symm ▸ k.into x

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Best.joint
#print axioms Graviterra.CentralPartition.Best.row
#print axioms Graviterra.CentralPartition.Best.axes
