import TetraStereo.Combinatorics.UniversalMolClarStripLocalOrder

/-! # A local matching gives a binary nondecreasing profile

Only the choices at sites in the component matter. A matching
using active edges there has a relative height equal to zero in
the exterior, either zero or one in every cell, and nondecreasing
in the order of the cells. Its entire restriction is determined
by this profile.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {A : Finset (Perm I)}
  {a : Chart E} {B : Finset Point} {S : Finset (Face B)}
  {Z W T V : Perm I} {x y : Face B → ℤ} {d : Direction}

/-- The restriction to the right sites of the chain. -/
def traceOn (a : Chart E) (S : Finset (Face B)) (T : Perm I) (r : I) :=
  if Sum.inr r ∈ sites a S then some (T r) else none

/-- A matching may be new, but each of its local bonds occurs in the active union. -/
def LocalChoice (a : Chart E) (A : Finset (Perm I)) (S : Finset (Face B)) (T : Perm I) :=
  Allowed E T ∧ ∀ r, Sum.inr r ∈ sites a S → ∃ V ∈ A, V r = T r

structure Profile (a : Chart E) (S : Finset (Face B)) (Z T : Perm I)
    (x : Face B → ℤ) : Prop where
  ok : Allowed E T
  exterior : ∀ f ∉ S, x f = 0
  delta : ∀ e, drop (net a B) x e = localDrop (sites a S) Z T e

theorem Profile.same (p : Profile a S Z T x) (q : Profile a S Z V y) (h : ∀ f ∈ S, x f = y f) :
    traceOn a S T = traceOn a S V := by
  have eq : x = y := by
    funext f
    by_cases m : f ∈ S
    · exact h _ m
    rw [p.exterior _ m,q.exterior _ m]
  subst y
  funext r
  by_cases m : Sum.inr r ∈ sites a S
  · let e := chosen p.ok r
    have d := (p.delta e).symm.trans (q.delta e)
    simp only [e,localDrop,chosen_R,m,if_pos,sub_right_inj,price,chosen_L] at d
    by_cases k : V r = T r
    · simp [traceOn,k]
    simp [k] at d
  simp [traceOn,m]

variable (H : Region a Z W S) (G : Solid a B) (C : Chain a A S)
include H G C

theorem Region.profile (t : LocalChoice a A S T) :
    ∃ x, Profile a S Z T x := by
  have z : internal Z (sites a S) := by rw [H.sites_eq G C.segment];intro r;simp
  have closed : internal T (sites a S) := by
    apply forward_internal z
    intro r m
    obtain ⟨V,v,e⟩ := t.2 r m
    rw [← e]
    exact (C.closed V v _).mpr m
  obtain ⟨x,hx,d⟩ := integrate G (local_regular H.hp t.1 z closed)
  refine ⟨x,t.1,?_,d⟩
  have flat (e : Edge E) (n : ¬Touching (net a B) S e) :
      x ((net a B).s e) = x ((net a B).t e) := by
    apply sub_eq_zero.mp
    rw [show x ((net a B).s e) - x ((net a B).t e) = _ from d e]
    by_cases m : Sum.inr (R e) ∈ sites a S
    · have u : Z (R e) ≠ L e := fun k => n (.inl ((H.leaves e).mpr
        ⟨(in_block ..).mp ((H.sites_eq G C.segment) ▸ m),k⟩).1)
      obtain ⟨V,v,b⟩ := t.2 _ m
      have w : T (R e) ≠ L e := fun k => n (C.confined e m ⟨V,v,b.trans k⟩)
      simp [localDrop,price,u,w]
    simp [localDrop,m]
  exact fun _ m => (H.exterior G x flat m).trans hx

omit G C
variable (p : Profile a S Z T x)
include p

theorem Profile.outgoing {e} (m : Out (net a B) S e) :
    x ((net a B).s e) = 1 - price T e := by
  have d := p.delta e
  rw [drop,p.exterior _ m.2,sub_zero,localDrop,if_pos (at_right (e := e) (.inl m.1)),
    show price Z e = 1 from if_pos ((H.leaves e).mp m).2] at d
  exact d

theorem Profile.incoming {e} (m : Into (net a B) S e) :
    x ((net a B).t e) = price T e := by
  obtain ⟨n,h⟩ := (H.enters e).mp m
  have z : price Z e = 0 := if_neg (fun u => n (h.trans u.symm))
  have k := p.delta e
  rw [drop,p.exterior _ m.1,localDrop,if_pos (at_right (e := e) (.inr m.2)),z] at k
  omega

include G
variable (L : Aligned d S)
include L

theorem Profile.bounds {f : Face B} (m : f ∈ S) : 0 ≤ x f ∧ x f ≤ 1 := by
  obtain ⟨e,h,u⟩ := L.leave G m
  rw [← u,p.outgoing H h]
  unfold price
  split <;> omega

omit L
include C

theorem Profile.internal {e} (m : PairIn (net a B) S e) :
    x ((net a B).t e) = x ((net a B).s e) + price T e := by
  have r := at_right (a := a) (S := S) (e := e) (.inl m.1)
  have n : Moves Z W (R e) := (in_block ..).mp ((H.sites_eq G C.segment) ▸ r)
  have zero : price Z e = 0 := if_neg fun h => ((H.leaves e).mpr ⟨n,h⟩).2 m.2
  have k := p.delta e
  rw [drop,localDrop,if_pos r,zero] at k
  omega

include L

theorem Profile.monotone {f g : Face B} (m : f ∈ S) (n : g ∈ S)
    (u : axis d f ≤ axis d g) : x f ≤ x g := by
  let vals := S.filter (fun z => axis d f ≤ axis d z ∧ axis d z ≤ axis d g ∧ x f ≤ x z)
  obtain ⟨z,hz,top⟩ := vals.exists_max_image (axis d)
    ⟨f,mem_filter.mpr ⟨m,le_rfl,u,le_rfl⟩⟩
  obtain ⟨k,l,v,w⟩ := mem_filter.mp hz
  rcases v.eq_or_lt with e|e
  · rwa [← L.equal k n e]
  obtain ⟨y,hy,ry⟩ := H.between G d k n (axis d z + 1) (by unfold axis;omega) e
  change axis d y = axis d z + 1 at ry
  obtain ⟨b,s,t⟩ := L.next G k hy ry
  have step := p.internal H G C (e := b) ⟨s.symm ▸ k,t.symm ▸ hy⟩
  rw [s,t] at step
  have a := nonneg T b
  have := top y (mem_filter.mpr ⟨hy,by omega,by omega,by omega⟩)
  omega

assert_kernel_only Region.profile
assert_kernel_only Profile.same
assert_kernel_only Profile.monotone
end
end TetraStereo.Clar.Hex.Strip
