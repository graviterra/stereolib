import TetraStereo.Gaussian.CentralPartitionApprox

/-!
# Graviterra — exact error for a prescribed finite alphabet of scalars

For a central operator T, assign to b the rank of the graph intersection
with the visible scalar b. For every finite alphabet containing zero,
the minimum graph distance to a step operator on that alphabet is twice
the mass missing from this finite sum. No totality hypothesis is needed.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V E : Type} [AddCommGroup V] [Field E] {D : Old V} {T U : V →+ V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {p : B → V →+ V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S} {s : Finset B}

def mass (S : ScalarMeets.Space V κ) (f : E →+* AddMonoid.End V)
    (T : V →+ V) (b : B) :=
  S.G.d (ScalarTerms.graph T ∩ ScalarTerms.graph (f b.val))

variable (R : Ranks H) (hd : InAmbient H D)
include R hd

theorem Resolution.drop [DecidableEq B] (sp : Resolution D f B T p)
    {b : B} (hb : b ∉ s) :
    S.G.r (tail p s) =
      S.G.r {x | T x = f b.val x} + S.G.r (tail p (insert b s)) := by
  have img : act (p b) Unit '' node (tail p s) =
      node {x | T x = f b.val x} := by
    ext v
    constructor
    · rintro ⟨w,_,rfl⟩
      exact (sp.project b).into (w ())
    intro hv
    have fix : p b (v ()) = v () := (sp.project b).fixes _ hv
    refine ⟨v,?_,funext fun _ => fix⟩
    intro a ha
    have ne : a ≠ b := fun e => hb (e ▸ ha)
    exact (congrArg (p a) fix.symm).trans (sp.orthogonal ne _)
  have ker : part (act (p b) Unit) (node (tail p s)) =
      node (tail p (insert b s)) := by
    ext v
    constructor
    · intro h a ha
      rcases Finset.mem_insert.mp ha with rfl|ha
      · exact congrFun h.2 ()
      exact h.1 _ ha
    intro h
    exact ⟨fun a ha => h a (Finset.mem_insert_of_mem ha),
      funext fun _ => h b (Finset.mem_insert_self _ _)⟩
  have a : H.alg.has (node (tail p s)) := hd (sp.tail_unary s)
  have k := nullity R (act_has (J := Unit) (hd (sp.central b).old)) a
  rw [img,ker,node_rank R (show Unary H.alg (tail p s) from a),
    node_rank R (show Unary H.alg {x | T x = f b.val x} from hd (sp.project b).unary),
    node_rank R (show Unary H.alg (tail p (insert b s)) from hd (sp.tail_unary _))] at k
  exact k

variable (named : ∀ b : B, Central D (f b.val))
include named

theorem Resolution.balance (sp : Resolution D f B T p) (t : Central D T) (s : Finset B) :
    ∑ b ∈ s, mass S f T b + S.G.r (tail p s) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : tail p ∅ = univ := by ext; simp [tail]
    rw [Finset.sum_empty,zero_add,e,whole_rank R]
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb,mass,graph_agreement R (hd t.old) (hd (named b).old)]
    rw [sp.drop R hd hb] at ih
    linarith only [ih]

theorem Resolution.lower (sp : Resolution D f B T p) (t : Central D T)
    (z : 0 ∈ s) (u : Central D U) (step : StepOn D f B U s) :
    2 * S.G.r (tail p s) ≤ ScalarTable.dist S (ScalarTerms.graph T) (ScalarTerms.graph U) := by
  by_contra! bad
  obtain ⟨x,hx,nx,e⟩ := meets_agreement R
    (show Unary H.alg (tail p s) from hd (sp.tail_unary s)) (hd t.old) (hd u.old) bad
  obtain ⟨b,hb,y,hy,ny,k⟩ := step.agrees named (sp.tail_fixed s) t hx nx e
  have h : b ∈ s := hb.elim id (fun eq => eq.symm ▸ z)
  exact ny (((sp.project b).fixes _ k).symm.trans (hy b h))

variable [Module ℚ V] (lin : WithLinear D ℚ) (split : Events D)
include lin split

theorem best (t : Central D T) (z : 0 ∈ s) :
    IsLeast {r : ℝ | ∃ U, Central D U ∧ StepOn D f B U s ∧
      ScalarTable.dist S (ScalarTerms.graph T) (ScalarTerms.graph U) = r}
      (2 * (1 - ∑ b ∈ s, mass S f T b)) := by
  obtain ⟨p,sp,_⟩ := resolution split named t
  have e := sp.balance R hd named t s
  have k : 1 - ∑ b ∈ s, mass S f T b = S.G.r (tail p s) := by linarith only [e]
  rw [k]
  constructor
  · obtain ⟨U,u,h,le⟩ := sp.truncate R hd lin split t s
    exact ⟨U,u,h,le.antisymm (sp.lower R hd named t z u h)⟩
  rintro _ ⟨U,u,h,rfl⟩
  exact sp.lower R hd named t z u h

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Resolution.drop
#print axioms Graviterra.CentralPartition.Resolution.balance
#print axioms Graviterra.CentralPartition.best
