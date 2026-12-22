import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Graviterra — presenting finite stage subgroups by square matrices

Over a product of copies of the same finite cyclic group, every subgroup is
the image of an endomorphism. Work with a stronger statement stable under
products. First cover the first projection of the image, then its kernel.
There is no assumption that the subgroup is a direct summand.
-/

noncomputable section
namespace Graviterra.Hat

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

structure Presents (n : ℕ) (A : Type) [AddCommGroup A] : Prop where
  killed : ∀ a : A, n • a = 0
  covers : ∀ {X : Type} [AddCommGroup X], (∀ x : X, n • x = 0) →
    ∀ f : X →+ A, ∃ g : A →+ X, ∀ x : X, ∃ a : A, f (g a) = f x

theorem Presents.cyclic (n : ℕ) : Presents n (ZMod n) where
  killed := by intro a; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  covers := by
    intro X _ hk f
    obtain ⟨c,hc⟩ := IsAddCyclic.exists_generator (α := f.range)
    obtain ⟨b,hb⟩ := c.property
    let z : ℤ →+ X := { toFun := fun k => k • b
                        map_zero' := zero_smul _ _
                        map_add' := fun k l => add_smul k l b }
    have hz : z n = 0 := by
      change (n : ℤ) • b = 0
      rw [natCast_zsmul, hk]
    refine ⟨ZMod.lift n ⟨z,hz⟩,fun x => ?_⟩
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hc ⟨f x,⟨x,rfl⟩⟩)
    refine ⟨(k : ZMod n),?_⟩
    rw [ZMod.lift_coe]
    change f (k • b) = f x
    rw [map_zsmul,hb]
    exact congrArg Subtype.val hk

theorem Presents.prod (ha : Presents n A) (hb : Presents n B) : Presents n (A × B) where
  killed u := Prod.ext (ha.killed u.1) (hb.killed u.2)
  covers := by
    intro X _ hk f
    let p := (AddMonoidHom.fst A B).comp f
    let q := (AddMonoidHom.snd A B).comp f
    obtain ⟨u,hu⟩ := ha.covers hk p
    have hk' : ∀ t : p.ker, n • t = 0 := fun t => Subtype.ext (hk t.val)
    obtain ⟨v,hv⟩ := hb.covers hk' (q.comp p.ker.subtype)
    let g : A × B →+ X :=
      u.comp (AddMonoidHom.fst A B) + (p.ker.subtype.comp v).comp (AddMonoidHom.snd A B)
    refine ⟨g,fun x => ?_⟩
    obtain ⟨a,ha⟩ := hu x
    let t : p.ker := ⟨x-u a,by rw [AddMonoidHom.mem_ker,map_sub,ha,sub_self]⟩
    obtain ⟨b,hb⟩ := hv t
    refine ⟨(a,b),Prod.ext ?_ ?_⟩
    · change p (u a + (v b).val) = p x
      rw [map_add,ha,show p (v b).val = 0 from (v b).property,add_zero]
    change q (u a + (v b).val) = q x
    change q (v b).val = q (x-u a) at hb
    rw [map_add,hb,map_sub,add_sub_cancel]

theorem Presents.equiv (ha : Presents n A) (e : A ≃+ B) : Presents n B where
  killed b := by
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [← map_nsmul,ha.killed,map_zero]
  covers := by
    intro X _ hk f
    obtain ⟨g,hg⟩ := ha.covers hk (e.symm.toAddMonoidHom.comp f)
    refine ⟨g.comp e.symm.toAddMonoidHom,fun x => ?_⟩
    obtain ⟨a,ha⟩ := hg x
    refine ⟨e a,?_⟩
    change f (g (e.symm (e a))) = _
    rw [e.symm_apply_apply]
    exact e.symm.injective ha

theorem Presents.power (ha : Presents n A) (I : Type) [Finite I] : Presents n (I → A) := by
  refine Finite.induction_empty_option (P := fun J => Presents n (J → A)) ?_ ?_ ?_ I
  · exact fun e h => h.equiv (AddEquiv.arrowCongr e (AddEquiv.refl _))
  · refine ⟨fun a => Subsingleton.elim _ _,?_⟩
    intro X _ _ f
    exact ⟨0,fun x => ⟨0,Subsingleton.elim _ _⟩⟩
  intro J _ h
  let e : (Option J → A) ≃+ A × (J → A) := {
    toFun := fun x => (x none,x ∘ some)
    invFun := fun x j => Option.elim j x.1 x.2
    left_inv := by intro x; funext j; cases j <;> rfl
    right_inv := by intro x; rfl
    map_add' := by intros; rfl }
  exact (ha.prod h).equiv e.symm

theorem Presents.image (ha : Presents n A) (P : AddSubgroup A) :
    ∃ f : A →+ A, f.range = P := by
  obtain ⟨g,hg⟩ := ha.covers (X := P) (fun x => Subtype.ext (ha.killed x.val)) P.subtype
  refine ⟨P.subtype.comp g,?_⟩
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact (g a).property
  intro hx
  exact hg ⟨x,hx⟩

#print axioms Presents.cyclic
#print axioms Presents.prod
#print axioms Presents.power
#print axioms Presents.image

end Graviterra.Hat
