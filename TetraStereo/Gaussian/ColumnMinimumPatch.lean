import TetraStereo.Gaussian.ColumnMinimumFitting
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.Torsion.Free

/-!
# Graviterra — patching injective summands on a rank Fitting split

On the transient part use 1 and t−1. On the permanent part use 2t
and −t. The formulas are additive and injective on the whole space.
They will be realized as old graphs separately.
-/

noncomputable section
namespace Graviterra.ColumnMinimum.Iteration
open Hat Set Function
variable {S : Hat.System} {I : Type} [Fintype I] {A : Arity S I}
  {t : (I → Space S) →+ (I → Space S)} (H : Iteration A t)

theorem decompose (v : I → Space S) :
    ∃ x ∈ H.transient.val, ∃ y ∈ H.permanent.val, x+y = v :=
  H.cover.symm.subset (mem_univ v)

theorem unique {x x' y y'} (hx : x ∈ H.transient.val) (hx' : x' ∈ H.transient.val)
    (hy : y ∈ H.permanent.val) (hy' : y' ∈ H.permanent.val) (e : x+y = x'+y') :
    x = x' ∧ y = y' := by
  have z : x-x' = y'-y := by
    calc
      _ = (x+y) - x' - y := by abel
      _ = _ := by rw [e]; abel
  have a : x = x' := sub_eq_zero.mp (H.disjoint.subset
    ⟨sub H.transient.named hx hx',z.symm ▸ sub H.permanent.named hy' hy⟩)
  exact ⟨a,add_left_cancel (a ▸ e : x'+y = x'+y')⟩

theorem patch (f g : (I → Space S) →+ (I → Space S))
    (sf : MapsTo f H.transient.val H.transient.val)
    (sg : MapsTo g H.permanent.val H.permanent.val)
    (if' : ∀ x ∈ H.transient.val, f x = 0 → x = 0)
    (ig : ∀ y ∈ H.permanent.val, g y = 0 → y = 0) :
    ∃ u : (I → Space S) →+ (I → Space S), Injective u ∧
      ∀ x ∈ H.transient.val, ∀ y ∈ H.permanent.val, u (x+y) = f x + g y := by
  choose a ha b hb he using H.decompose
  let F := fun v => f (a v) + g (b v)
  have p (x) (hx : x ∈ H.transient.val) (y) (hy : y ∈ H.permanent.val) :
      F (x+y) = f x + g y := by
    obtain ⟨l,r⟩ := H.unique (ha _) hx (hb _) hy (he (x+y))
    unfold F
    rw [l,r]
  have ma (x y) : F (x+y) = F x + F y := by
    have h : a x + a y + (b x+b y) = x+y := by
      rw [add_add_add_comm,he,he]
    have k := p _ (add H.transient.named (ha x) (ha y)) _
      (add H.permanent.named (hb x) (hb y))
    rw [h,map_add,map_add,add_add_add_comm] at k
    exact k
  have mz : F 0 = 0 := by
    simpa using p 0 (zero H.transient.named) 0 (zero H.permanent.named)
  let U : (I → Space S) →+ (I → Space S) := { toFun := F, map_zero' := mz, map_add' := ma }
  refine ⟨U,?_,p⟩
  intro x y h
  have e : f (a (x-y)) + g (b (x-y)) = 0+0 :=
    ((map_sub U x y).trans (sub_eq_zero.mpr h)).trans (zero_add _).symm
  obtain ⟨l,r⟩ := H.unique (sf (ha _)) (zero H.transient.named) (sg (hb _))
    (zero H.permanent.named) e
  have z := he (x-y)
  rw [if' _ (ha _) l,ig _ (hb _) r,zero_add] at z
  exact sub_eq_zero.mp z.symm

theorem pieces [Module ℚ (Space S)] :
    ∃ u v : (I → Space S) →+ (I → Space S), Injective u ∧ Injective v ∧
      (∀ x ∈ H.transient.val, ∀ y ∈ H.permanent.val, u (x+y) = x + (t y + t y)) ∧
      (∀ x ∈ H.transient.val, ∀ y ∈ H.permanent.val, v (x+y) = (t x - x) + (-t y)) ∧
      u + v = t := by
  obtain ⟨u,iu,hu⟩ := H.patch (AddMonoidHom.id _) (t+t) (fun _ hx => hx)
    (fun _ hy => add H.permanent.named (H.permanent_stable hy) (H.permanent_stable hy))
    (fun _ _ h => h) (by
      intro y hy ey
      apply H.no_zero hy
      apply (smul_eq_zero_iff_right (show (2:ℚ) ≠ 0 by norm_num)).mp
      rw [two_smul]
      exact ey)
  obtain ⟨v,iv,hv⟩ := H.patch (t - AddMonoidHom.id _) (-t)
    (fun _ hx => sub H.transient.named (H.transient_stable hx) hx)
    (fun _ hy => by
      have h := sub H.permanent.named (zero H.permanent.named) (H.permanent_stable hy)
      rw [zero_sub] at h
      exact h)
    (fun _ hx h => H.no_fixed hx (sub_eq_zero.mp h))
    (fun _ hy h => H.no_zero hy (neg_eq_zero.mp h))
  refine ⟨u,v,iu,iv,hu,hv,?_⟩
  apply AddMonoidHom.ext
  intro w
  obtain ⟨x,hx,y,hy,rfl⟩ := H.decompose w
  rw [AddMonoidHom.add_apply,hu x hx y hy,hv x hx y hy,map_add t]
  change (x + (t y+t y)) + ((t x - x) + -t y) = t x + t y
  abel

end Graviterra.ColumnMinimum.Iteration

#print axioms Graviterra.ColumnMinimum.Iteration.unique
#print axioms Graviterra.ColumnMinimum.Iteration.patch
#print axioms Graviterra.ColumnMinimum.Iteration.pieces
