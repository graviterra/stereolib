import TetraStereo.Gaussian.ShearGrade
import TetraStereo.Gaussian.ShearStage

/-!
# Graviterra — the integral grading of the tensor shear

On a plane, replacing (x,y) by (Ax,y) turns its new off-diagonal block 2A
into 2 times the identity. Extend the grading on the first coordinate and
shift it by one on the second. This recursive construction uses neither a
field nor a diagonal-form theorem.
-/

noncomputable section
namespace Graviterra.Shear.Grading
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] {h : ℕ}

def base (V : Type*) [AddCommGroup V] : Grading V 1 where
  pr i := if i = 0 then 1 else 0
  high i hi _ := by simp [Nat.ne_of_gt hi]
  joint _ _ eq := by simpa using eq 0
  fill f := ⟨f 0,fun i => by cases i <;> simp⟩

def pad (G : Grading V h) : Grading V (h+1) where
  pr := G.pr
  high i hi := G.high i (le_trans (Nat.le_succ h) hi)
  joint := G.joint
  fill := G.fill

def next (G : Grading V h) : Grading V (h+1) where
  pr
    | 0 => 0
    | i+1 => G.pr i
  high i hi := by
    cases i with
    | zero => omega
    | succ i => exact G.high i (Nat.le_of_succ_le_succ hi)
  joint x y e := G.joint x y (fun i => e (i+1))
  fill f := by
    obtain ⟨x,hx⟩ := G.fill (fun i => f (i+1))
    exact ⟨x,fun i => by cases i with | zero => rfl | succ i => exact hx i⟩

def prod (G : Grading V h) (H : Grading W h) : Grading (V × W) h where
  pr i := diag (G.pr i) (H.pr i)
  high i hi x := Prod.ext (G.high i hi x.1) (H.high i hi x.2)
  joint x y he := Prod.ext
    (G.joint x.1 y.1 (fun i => congrArg Prod.fst (he i)))
    (H.joint x.2 y.2 (fun i => congrArg Prod.snd (he i)))
  fill f := by
    obtain ⟨x,hx⟩ := G.fill (fun i => (f i).1)
    obtain ⟨y,hy⟩ := H.fill (fun i => (f i).2)
    exact ⟨(x,y),fun i => Prod.ext (hx i) (hy i)⟩

def pull (G : Grading W h) (e : V ≃+ W) : Grading V h where
  pr i := e.symm.toAddMonoidHom.comp ((G.pr i).comp e.toAddMonoidHom)
  high i hi x := by
    change e.symm (G.pr i (e x)) = _
    rw [G.high i hi, map_zero]
  joint x y he := e.injective (G.joint (e x) (e y) (fun i => e.symm.injective (he i)))
  fill f := by
    obtain ⟨y,hy⟩ := G.fill (fun i => e (f i))
    refine ⟨e.symm y,fun i => ?_⟩
    change e.symm (G.pr i (e (e.symm y))) = e.symm (G.pr i (e (f i)))
    rw [e.apply_symm_apply,hy]

variable {G : Grading V h} {H : Grading W h}
  {A : AddMonoid.End V} {B : AddMonoid.End W}

theorem Homogeneous.pull (hb : H.Homogeneous B 1) (e : V ≃+ W)
    (he : ∀ x, e (A x) = B (e x)) : (H.pull e).Homogeneous A 1 where
  up i x := by
    change e.symm (H.pr _ (e (A x))) = A (e.symm (H.pr _ (e x)))
    apply e.injective
    rw [e.apply_symm_apply, he, he, e.apply_symm_apply, hb.up]
  low i hi x := by
    change e.symm (H.pr i (e (A x))) = 0
    rw [he,hb.low _ hi,map_zero]

theorem Homogeneous.diagonal (ha : G.Homogeneous (A-1) 1)
    (hb : H.Homogeneous (B-1) 1) : (G.prod H).Homogeneous (diag A B - 1) 1 where
  up i x := Prod.ext (ha.up i x.1) (hb.up i x.2)
  low i hi x := Prod.ext (ha.low i hi x.1) (hb.low i hi x.2)

theorem Homogeneous.raised (ha : G.Homogeneous A 1) :
    (G.pad.prod G.next).Homogeneous (pair A 2) 1 where
  up i z := by
    refine Prod.ext (ha.up i z.1) ?_
    change G.pr i (A z.2 + 2 • z.1) = A (G.next.pr i z.2) + 2 • G.pr i z.1
    rw [map_add, map_nsmul]
    cases i with
    | zero =>
      change G.pr 0 (A z.2) + _ = A 0 + _
      rw [ha.low _ (by decide), map_zero]
    | succ i => rw [ha.up]; rfl
  low i hi x := by
    have h0 : i = 0 := by omega
    subst i
    exact Prod.ext (ha.low _ hi x.1) rfl

theorem Homogeneous.plane_shift (ha : G.Homogeneous (A-1) 1)
    (hi : Function.Bijective A) :
    ∃ H : Grading (V × V) (h+1), H.Homogeneous (plane A - 1) 1 := by
  let e := (AddEquiv.ofBijective A hi).prodCongr (AddEquiv.refl V)
  refine ⟨_,ha.raised.pull e ?_⟩
  intro x
  apply Prod.ext
  · change A (A x.1 - x.1) = A (A x.1) - A x.1
    rw [map_sub]
  change A x.2 + 2 • A x.1 - x.2 = A x.2 - x.2 + 2 • A x.1
  rw [sub_add_eq_add_sub]

theorem Homogeneous.slot_shift (ha : G.Homogeneous (A-1) 1)
    (hi : Function.Bijective A) :
    ∃ H : Grading (Oct V) (h+1), H.Homogeneous (slot A - 1) 1 := by
  obtain ⟨H,hh⟩ := ha.plane_shift hi
  have hb : G.pad.Homogeneous (A-1) 1 := ⟨ha.up,ha.low⟩
  have hc := (hb.diagonal hb).diagonal hh
  exact ⟨_,hc.diagonal hc⟩

theorem graded_stage (N m : ℕ) :
    ∃ G : Grading (Stage N m) (m+1), G.Homogeneous (U N m - 1) 1 := by
  induction m with
  | zero =>
    change ∃ G : Grading (Stage N 0) 1, G.Homogeneous (1-1) 1
    rw [sub_self]
    exact ⟨base _,fun _ _ => by simp,fun _ _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨G,hg⟩ := ih
    exact hg.slot_shift (U_bij N m)

#print axioms Homogeneous.plane_shift
#print axioms graded_stage

end Graviterra.Shear.Grading
end
