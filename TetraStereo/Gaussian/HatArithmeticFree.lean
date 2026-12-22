import TetraStereo.Gaussian.HatArithmeticPeel
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Prod

/-!
# Graviterra — free dyadic alphabets and literal additive lifts

A basis is needed only at a single finite stage. We keep the lifting
statement in additive groups, so no compatibility of extra module instances
is needed in applications.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A B X Y : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup X] [AddCommGroup Y] {N : ℕ}

abbrev RingAt (N : ℕ) := ZMod (2^N)

def Free (N : ℕ) (A : Type) [AddCommGroup A] : Prop :=
  ∃ (I : Type) (_ : Fintype I), Nonempty (A ≃+ (I → RingAt N))

theorem Free.cyclic (N : ℕ) : Free N (RingAt N) :=
  ⟨Unit,inferInstance,⟨(AddEquiv.funUnique Unit (RingAt N)).symm⟩⟩

theorem Free.prod (h : Free N A) (g : Free N B) : Free N (A × B) := by
  obtain ⟨I,fi,⟨e⟩⟩ := h
  obtain ⟨J,fj,⟨f⟩⟩ := g
  let b : (I ⊕ J → RingAt N) ≃+ (I → RingAt N) × (J → RingAt N) :=
    { Equiv.sumArrowEquivProdArrow I J (RingAt N) with map_add' := by intros; rfl }
  exact ⟨I ⊕ J,inferInstance,⟨(e.prodCongr f).trans b.symm⟩⟩

theorem Free.power (h : Free N A) (J : Type) [Fintype J] : Free N (J → A) := by
  obtain ⟨I,fi,⟨e⟩⟩ := h
  let b : (J × I → RingAt N) ≃+ (J → I → RingAt N) :=
    { Equiv.curry J I (RingAt N) with map_add' := by intros; rfl }
  exact ⟨J × I,inferInstance,⟨(AddEquiv.arrowCongr (Equiv.refl J) e).trans b.symm⟩⟩

theorem Free.killed (h : Free N A) : Killed N A := by
  obtain ⟨I,_,⟨e⟩⟩ := h
  intro a
  apply e.injective
  rw [map_nsmul,map_zero]
  funext i
  change (2^N : ℕ) • e a i = 0
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

def multiple (hk : Killed N X) (x : X) : RingAt N →+ X :=
  ZMod.lift (2^N) ⟨{ toFun := fun k : ℤ => k • x
                     map_zero' := zero_smul _ _
                     map_add' := fun k l => add_smul k l x },
    by change ((↑((2:ℕ)^N)) : ℤ) • x = 0; rw [natCast_zsmul,hk]⟩

lemma multiple_apply (hk : Killed N X) (x : X) (k : ℤ) :
    multiple hk x (k : RingAt N) = k • x := ZMod.lift_coe ..

lemma multiple_nat (hk : Killed N X) (x : X) (k : ℕ) :
    multiple hk x (k : RingAt N) = k • x := by
  simpa only [Int.cast_natCast,natCast_zsmul] using multiple_apply hk x (k : ℤ)

theorem Free.lift (h : Free N A) (hk : Killed N X) (p : X →+ Y) (f : A →+ Y)
    (hf : ∀ a, ∃ x, p x = f a) : ∃ g : A →+ X, ∀ a, p (g a) = f a := by
  classical
  obtain ⟨I,fi,⟨e⟩⟩ := h
  let v : I → A := fun i => e.symm (Pi.single i 1)
  choose u hu using fun i => hf (v i)
  let b (i : I) := (Pi.evalAddMonoidHom (fun _ : I => RingAt N) i).comp e.toAddMonoidHom
  let g : A →+ X := ∑ i, (multiple hk (u i)).comp (b i)
  refine ⟨g,fun a => ?_⟩
  have he (i : I) :
      p (multiple hk (u i) (e a i)) = f (e.symm (Pi.single i (e a i))) := by
    obtain ⟨k,hk'⟩ := ZMod.intCast_surjective (e a i)
    rw [← hk',multiple_apply,map_zsmul,hu,← map_zsmul]
    unfold v
    have eq : (Pi.single i (k : RingAt N) : I → RingAt N) =
        k • (Pi.single i 1 : I → RingAt N) := by
      simpa only [zsmul_one] using
        (map_zsmul (AddMonoidHom.single (fun _ : I => RingAt N) i) k 1)
    rw [← map_zsmul,eq]
  unfold g
  rw [AddMonoidHom.finset_sum_apply,map_sum]
  change (∑ i, p (multiple hk (u i) (e a i))) = f a
  simp_rw [he]
  rw [← map_sum,← map_sum,Finset.univ_sum_single,e.symm_apply_apply]

#print axioms Free.prod
#print axioms Free.power
#print axioms Free.killed
#print axioms Free.lift

end Graviterra.Hat.Arithmetic
