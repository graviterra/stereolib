import TetraStereo.Gaussian.HatArithmeticTransport

/-!
# Graviterra — lifting automorphisms from a direct complement

After aligning the pivot, decompose the module into a free line and
the kernel of its coordinate. A map fixing a multiple of the free
generator need not fix the generator. On inputs whose coordinates are
divisible by that multiple, its missing first row can nonetheless be
restored by one upper triangular automorphism.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

variable {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

def Split.retract (H : Split R V) (i : W →ₗ[R] V) (p : V →ₗ[R] W) (h : ∀ x, p (i x) = x) :
    Split R W where
  value := H.value
  detects := H.detects
  piece x := by
    obtain ⟨a,u,l,hu,hl⟩ := H.piece (i x)
    exact ⟨a,p u,l.comp i,by rw [← map_smul,← hu,h],hl⟩

def triangle (G : W ≃ₗ[R] W) (k : W →ₗ[R] R) : (R × W) ≃ₗ[R] (R × W) where
  toFun x := (x.1 + k x.2,G x.2)
  invFun y := (y.1 - k (G.symm y.2),G.symm y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp [add_add_add_comm]
  map_smul' a x := by simp [mul_add]

variable (p : V →ₗ[R] R) (u : V) (hu : p u = 1)

def perpendicular (hu : p u = 1) : V →ₗ[R] LinearMap.ker p :=
  (LinearMap.id - p.smulRight u).codRestrict (LinearMap.ker p) (by
    intro x
    change p (x - p x • u) = 0
    rw [map_sub,map_smul,smul_eq_mul,hu,mul_one,sub_self])

lemma perp_apply (x : V) :
    (perpendicular p u hu x).val = x - p x • u := rfl

lemma perp_id (x : LinearMap.ker p) : perpendicular p u hu x = x := by
  apply Subtype.ext
  rw [perp_apply,LinearMap.mem_ker.mp x.property,zero_smul,sub_zero]

lemma perp_line (a : R) : perpendicular p u hu (a • u) = 0 := by
  apply Subtype.ext
  change (perpendicular p u hu (a • u)).val = (0 : V)
  rw [perp_apply,map_smul,smul_eq_mul,hu,mul_one,sub_self]

def coordinates (hu : p u = 1) : V ≃ₗ[R] R × LinearMap.ker p where
  toFun x := (p x,perpendicular p u hu x)
  invFun y := y.1 • u + y.2.val
  left_inv x := by dsimp only; rw [perp_apply,add_comm,sub_add_cancel]
  right_inv y := by
    dsimp only
    rw [map_add,map_smul,smul_eq_mul,hu,mul_one,LinearMap.mem_ker.mp y.2.property,add_zero,
      map_add,perp_line,perp_id,zero_add]
  map_add' _ _ := by rw [map_add,map_add]; rfl
  map_smul' _ _ := by rw [map_smul,map_smul]; rfl

def lower (hu : p u = 1) (f : Module.End R V) : Module.End R (LinearMap.ker p) :=
  (perpendicular p u hu).comp (f.comp (LinearMap.ker p).subtype)

lemma drop_row (f : Module.End R V) {a : R} (hf : f (a • u) = a • u)
    (x : V) (hx : a ∣ p x) : f (p x • u) = p x • u := by
  obtain ⟨t,ht⟩ := hx
  rw [ht,mul_comm,mul_smul,map_smul,hf]

lemma lower_apply (f : Module.End R V) {a : R} (hf : f (a • u) = a • u)
    (x : V) (hx : a ∣ p x) :
    lower p u hu f (perpendicular p u hu x) = perpendicular p u hu (f x) := by
  change perpendicular p u hu (f (perpendicular p u hu x).val) = _
  rw [perp_apply,map_sub,drop_row p u f hf x hx,map_sub,perp_line,sub_zero]

def restore (hu : p u = 1) (f : Module.End R V) (G : LinearMap.ker p ≃ₗ[R] LinearMap.ker p) :
    V ≃ₗ[R] V :=
  let E := coordinates p u hu
  E.trans ((triangle G (p.comp (f.comp (LinearMap.ker p).subtype))).trans E.symm)

theorem restore_apply (f : Module.End R V) {a : R} (hf : f (a • u) = a • u)
    (G : LinearMap.ker p ≃ₗ[R] LinearMap.ker p) (x : V) (hx : a ∣ p x)
    (he : G (perpendicular p u hu x) = perpendicular p u hu (f x)) :
    restore p u hu f G x = f x := by
  let E := coordinates p u hu
  apply E.injective
  change E (E.symm _) = _
  rw [E.apply_symm_apply]
  apply Prod.ext
  · change p x + p (f (perpendicular p u hu x).val) = p (f x)
    rw [perp_apply,map_sub,drop_row p u f hf x hx,map_sub,map_smul,smul_eq_mul,hu,mul_one]
    abel
  exact he

#print axioms Split.retract
#print axioms triangle
#print axioms coordinates
#print axioms lower_apply
#print axioms restore_apply

end Graviterra.Hat.Arithmetic.Extension
