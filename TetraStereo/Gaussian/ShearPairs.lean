import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.End
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Finite.Prod

/-!
# Graviterra — a two-coordinate recursion for integral tensor shears

We count the kernels of powers of the shift by an arbitrary integer scalar.
The first estimate needs only triangularity. For the second, the two coordinates
are coupled and the kernel is controlled by the adjacent powers. All maps act on
actual finite additive groups and the cardinalities are ordinary natural numbers.
-/

noncomputable section
namespace Graviterra.Shear
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Size of the actual kernel, with all torsion retained. -/
def null (A : AddMonoid.End V) : ℕ := Nat.card A.ker

theorem null_pos [Finite V] (A : AddMonoid.End V) : 0 < null A :=
  Nat.card_pos

theorem null_le [Finite V] (A : AddMonoid.End V) : null A ≤ Nat.card V :=
  Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x => x ∈ A.ker))

theorem null_inj (A : AddMonoid.End V) (h : Function.Injective A) : null A = 1 := by
  haveI : Subsingleton A.ker := ⟨fun x y => Subtype.ext (h
    ((AddMonoidHom.mem_ker.mp x.property).trans (AddMonoidHom.mem_ker.mp y.property).symm))⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

@[simp] theorem null_id : null (1 : AddMonoid.End V) = 1 :=
  null_inj _ (fun _ _ h => h)

/-- On a fibre of the first readout, the second readout is determined modulo
the kernel of B. Choose an origin in each nonempty fibre to inject the whole
family into the product of the first readouts and that kernel. -/
theorem count {α β : Type*} [Finite β] [Finite V] (p : α → β) (x : α → V) (B : AddMonoid.End V)
    (inj : ∀ i j, p i = p j → x i = x j → i = j)
    (same : ∀ i j, p i = p j → B (x i) = B (x j)) :
    Nat.card α ≤ Nat.card β * null B := by
  classical
  let q : β → V := fun b => if h : ∃ i, p i = b then x h.choose else 0
  have hq (i : α) : x i - q (p i) ∈ B.ker := by
    have h : ∃ j, p j = p i := ⟨i, rfl⟩
    simp only [q, dif_pos h, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact same _ _ h.choose_spec.symm
  let f : α → β × B.ker := fun i => (p i, ⟨_, hq i⟩)
  have hf : Function.Injective f := by
    intro i j hij
    have hp : p i = p j := congrArg Prod.fst hij
    have hx : x i - q (p i) = x j - q (p j) := congrArg (fun b => b.2.val) hij
    rw [hp] at hx
    exact inj _ _ hp (sub_left_inj.mp hx)
  simpa only [Nat.card_prod, null] using Nat.card_le_card_of_injective f hf

theorem null_mul_le [Finite V] (A B : AddMonoid.End V) :
    null (A * B) ≤ null A * null B := by
  let p : (A * B).ker → A.ker := fun i => ⟨B i, i.property⟩
  exact count p Subtype.val B (fun _ _ _ => Subtype.ext) (fun _ _ h => congrArg Subtype.val h)

theorem null_pow_le [Finite V] (A : AddMonoid.End V) (k : ℕ) :
    null (A ^ k) ≤ null A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (null_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

/-- The direct sum of two endomorphisms, in product coordinates. -/
def diag (A : AddMonoid.End V) (B : AddMonoid.End W) : AddMonoid.End (V × W) where
  toFun z := (A z.1, B z.2)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

@[simp] theorem diag_apply (A : AddMonoid.End V) (B : AddMonoid.End W) (z : V × W) :
    diag A B z = (A z.1, B z.2) := rfl

theorem null_diag (A : AddMonoid.End V) (B : AddMonoid.End W) :
    null (diag A B) = null A * null B := by
  let e : (diag A B).ker ≃ A.ker × B.ker :=
    { toFun := fun z => (⟨z.val.1, congrArg Prod.fst (AddMonoidHom.mem_ker.mp z.property)⟩,
                         ⟨z.val.2, congrArg Prod.snd (AddMonoidHom.mem_ker.mp z.property)⟩)
      invFun := fun z => ⟨(z.1, z.2), Prod.ext (AddMonoidHom.mem_ker.mp z.1.property)
        (AddMonoidHom.mem_ker.mp z.2.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [null, Nat.card_congr e, Nat.card_prod]
  rfl

theorem diag_pow (A : AddMonoid.End V) (B : AddMonoid.End W) (k : ℕ) :
    (diag A B)^k = diag (A^k) (B^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih]; rfl

/-- Lower triangular block with repeated diagonal. -/
def pair (A C : AddMonoid.End V) : AddMonoid.End (V × V) where
  toFun z := (A z.1, A z.2 + C z.1)
  map_zero' := by simp
  map_add' u v := by simp [add_add_add_comm]

@[simp] theorem pair_apply (A C : AddMonoid.End V) (z : V × V) :
    pair A C z = (A z.1, A z.2 + C z.1) := rfl

theorem null_pair_le [Finite V] (A C : AddMonoid.End V) :
    null (pair A C) ≤ null A ^ 2 := by
  rw [sq]
  let p : (pair A C).ker → A.ker :=
    fun i => ⟨i.val.1, congrArg Prod.fst (AddMonoidHom.mem_ker.mp i.property)⟩
  refine count p (fun i => i.val.2) A ?_ ?_
  · intro i j hp h
    exact Subtype.ext (Prod.ext (congrArg Subtype.val hp) h)
  intro i j hp
  have e : i.val.1 = j.val.1 := congrArg Subtype.val hp
  have eq (i : (pair A C).ker) : A i.val.2 + C i.val.1 = 0 :=
    congrArg Prod.snd (AddMonoidHom.mem_ker.mp i.property)
  exact add_right_cancel (show A i.val.2 + C j.val.1 = A j.val.2 + C j.val.1 by
    rw [← e, eq, e, eq])

/-- An explicit adjacent-power formula for a coupled block, valid in all
characteristics. -/
theorem pair_pow (A C : AddMonoid.End V) (comm : ∀ x, A (C x) = C (A x)) (k : ℕ) :
    (pair A C)^(k+1) = pair (A^(k+1)) ((k+1) • (C * A^k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' _ (k + 1), ih, pow_succ' A (k + 1)]
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change A ((A^(k+1)) z.2 + (k+1) • C ((A^k) z.1)) + C ((A^(k+1)) z.1) =
      A ((A^(k+1)) z.2) + (k + 1 + 1) • C ((A^(k+1)) z.1)
    rw [map_add, map_nsmul, comm, add_assoc, succ_nsmul _ (k + 1)]
    rw [pow_succ' A k]
    rfl

/-- The y-coordinate of a vector in the kernel lies in the next power
kernel. Fixing y determines the preceding-power image of x modulo ker(c).
Here c can be multiplication by any scalar composed with a commuting
automorphism. -/
theorem adjacent [Finite V] (A c : AddMonoid.End V)
    (comm : ∀ x, A (c x) = c (A x)) (k : ℕ) :
    null (pair (A^(k+1)) (c * A^k)) ≤
      null (A^(k+2)) * (null c * null (A^k)) := by
  let F := pair (A^(k+1)) (c * A^k)
  have left (z : F.ker) : (A^(k+1)) z.val.1 = 0 :=
    congrArg Prod.fst (AddMonoidHom.mem_ker.mp z.property)
  have right (z : F.ker) : (A^(k+1)) z.val.2 + c ((A^k) z.val.1) = 0 :=
    congrArg Prod.snd (AddMonoidHom.mem_ker.mp z.property)
  have van (z : F.ker) : (A^(k+2)) z.val.2 = 0 := by
    have h := congrArg A (right z)
    rw [map_add, comm, map_zero] at h
    rw [pow_succ' A (k+1)]
    have h0 : A ((A^k) z.val.1) = 0 := by
      change (A * A^k) _ = _
      rw [← pow_succ']
      exact left z
    rwa [h0, map_zero, add_zero] at h
  let p : F.ker → (A^(k+2)).ker := fun z => ⟨z.val.2, van z⟩
  refine le_trans (count p (fun z => z.val.1) (c * A^k) ?_ ?_)
    (Nat.mul_le_mul_left _ (null_mul_le c _))
  · intro i j hp h
    exact Subtype.ext (Prod.ext h (congrArg Subtype.val hp))
  intro i j hp
  have e : i.val.2 = j.val.2 := congrArg Subtype.val hp
  apply add_left_cancel (a := (A^(k+1)) i.val.2)
  exact (right i).trans ((e ▸ right j).symm)

/-- The shear of the two-dimensional plane on tensoring with A. -/
def plane (A : AddMonoid.End V) := pair A (2 • A)

theorem plane_shift_pow (A : AddMonoid.End V) (a : ℤ) (k : ℕ) :
    (plane A - (a : AddMonoid.End (V × V)))^(k+1) =
      pair ((A - (a : AddMonoid.End V))^(k+1)) (((↑((k+1) * 2) : AddMonoid.End V) * A) * (A - (a : AddMonoid.End V))^k) := by
  have h : plane A - (a : AddMonoid.End (V × V)) = pair (A - (a : AddMonoid.End V)) (2 • A) := by
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change A z.2 + 2 • A z.1 - a • z.2 = A z.2 - a • z.2 + 2 • A z.1
    rw [sub_add_eq_add_sub]
  have c (x : V) : (A - (a : AddMonoid.End V) : AddMonoid.End V) ((2 • A) x) = (2 • A) ((A - (a : AddMonoid.End V)) x) := by
    change A (2 • A x) - a • (2 • A x) = 2 • A (A x - a • x)
    rw [map_nsmul, map_sub, map_zsmul, smul_sub, smul_comm (2 : ℕ) a]
  rw [h, pair_pow _ _ c]
  congr 1
  refine AddMonoidHom.ext fun x => ?_
  change (k+1) • (2 • A (((A - (a : AddMonoid.End V))^k) x)) = ((k+1) * 2) • A (((A - (a : AddMonoid.End V))^k) x)
  rw [mul_smul]

theorem plane_adjacent [Finite V] (A : AddMonoid.End V) (hA : Function.Injective A)
    (a : ℤ) (k : ℕ) :
    null ((plane A - (a : AddMonoid.End (V × V)))^(k+1)) ≤
      null ((A - (a : AddMonoid.End V))^(k+2)) * (null (↑((k+1) * 2) : AddMonoid.End V) * null ((A - (a : AddMonoid.End V))^k)) := by
  rw [plane_shift_pow]
  set m := (k+1)*2
  have h (x : V) : (A - (a : AddMonoid.End V) : AddMonoid.End V) (((m : AddMonoid.End V) * A) x) =
      ((m : AddMonoid.End V) * A) ((A - (a : AddMonoid.End V)) x) := by
    change A (m • A x) - a • (m • A x) = m • A (A x - a • x)
    rw [map_nsmul, map_sub, map_zsmul, smul_sub, smul_comm m a]
  refine (adjacent _ _ h k).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ?_))
  simpa only [null_inj A hA, mul_one] using null_mul_le (m : AddMonoid.End V) A

theorem plane_mono [Finite V] (A : AddMonoid.End V) (a : ℤ) (k : ℕ) :
    null ((plane A - (a : AddMonoid.End (V × V)))^k) ≤ null ((A - (a : AddMonoid.End V))^k)^2 := by
  cases k with
  | zero => simp
  | succ k => rw [plane_shift_pow]; exact null_pair_le _ _

#print axioms null_mul_le
#print axioms adjacent
#print axioms plane_adjacent
#print axioms plane_mono

end Graviterra.Shear
end
