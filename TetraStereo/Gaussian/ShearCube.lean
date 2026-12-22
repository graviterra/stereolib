import TetraStereo.Gaussian.ShearStage

/-!
# Graviterra — inverse, reflection and cubing in the exact exterior tensor model

The slot maps v ↦ v + b f and f ↦ a f generate the affine semidirect product.
Their tensor action is calculated before taking limits. In particular scaling f
by 3 is an actual automorphism at every depth.
-/

noncomputable section
namespace Graviterra.Shear

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

def step (A : AddMonoid.End V) (a b : ℤ) : AddMonoid.End (V × V) where
  toFun z := (A z.1, a • A z.2 + b • A z.1)
  map_zero' := by simp
  map_add' u v := by simp [smul_add, add_add_add_comm]

theorem step_mul (A B : AddMonoid.End V) (a b c d : ℤ) :
    step A a b * step B c d = step (A * B) (a*c) (b + a*d) := by
  refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
  change a • A (c • B z.2 + d • B z.1) + b • A (B z.1) =
    (a*c) • A (B z.2) + (b+a*d) • A (B z.1)
  rw [map_add, map_zsmul, map_zsmul, smul_add, add_smul, mul_smul, mul_smul]
  rw [add_assoc, add_comm (b • _)]

theorem step_inj {A : AddMonoid.End V} {a : ℤ} (hA : Function.Injective A)
    (ha : Function.Injective (fun x : V => a • x)) (b : ℤ) :
    Function.Injective (step A a b) := by
  intro x y h
  have h1 : x.1 = y.1 := hA (congrArg Prod.fst h)
  have h2 : a • A x.2 + b • A x.1 = a • A y.2 + b • A y.1 := congrArg Prod.snd h
  rw [h1] at h2
  exact Prod.ext h1 (hA (ha (add_right_cancel h2)))

def affineHalf (A : AddMonoid.End V) (a b : ℤ) : AddMonoid.End (Half V) :=
  diag (step A a 0) (step A a b)

def affineSlot (A : AddMonoid.End V) (a b : ℤ) : AddMonoid.End (Oct V) :=
  diag (affineHalf A a b) (affineHalf A a b)

theorem diag_mul (A C : AddMonoid.End V) (B D : AddMonoid.End W) :
    diag A B * diag C D = diag (A * C) (B * D) := rfl

theorem affineSlot_mul (A B : AddMonoid.End V) (a b c d : ℤ) :
    affineSlot A a b * affineSlot B c d = affineSlot (A * B) (a*c) (b+a*d) := by
  simp only [affineSlot, affineHalf, diag_mul, step_mul, mul_zero, add_zero]

theorem affineSlot_inj {A : AddMonoid.End V} {a : ℤ} (hA : Function.Injective A)
    (ha : Function.Injective (fun x : V => a • x)) (b : ℤ) :
    Function.Injective (affineSlot A a b) := by
  have h := diag_inj (step_inj hA ha 0) (step_inj hA ha b)
  exact diag_inj h h

theorem affineSlot_one : affineSlot (1 : AddMonoid.End V) 1 0 = 1 := by
  have h : step (1 : AddMonoid.End V) 1 0 = 1 := by
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change (1:ℤ) • z.2 + (0:ℤ) • z.1 = z.2
    rw [one_smul, zero_smul, add_zero]
  simp only [affineSlot, affineHalf, h]
  rfl

theorem affineSlot_shear (A : AddMonoid.End V) : affineSlot A 1 2 = slot A := by
  have h₀ : step A 1 0 = diag A A := by
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change (1:ℤ) • A z.2 + (0:ℤ) • A z.1 = A z.2
    rw [one_smul, zero_smul, add_zero]
  have h : step A 1 2 = plane A := by
    refine AddMonoidHom.ext fun z => Prod.ext rfl ?_
    change (1:ℤ) • A z.2 + (2:ℤ) • A z.1 = A z.2 + (2:ℕ) • A z.1
    rw [one_smul, ← natCast_zsmul]
    norm_num
  simp only [affineSlot, affineHalf, h₀, h, slot, half]

/-- Tensor action on the same recursive coordinate groups as U. -/
def T (N : ℕ) (a b : ℤ) : (m : ℕ) → AddMonoid.End (Stage N m)
  | 0 => 1
  | m+1 => affineSlot (T N a b m) a b

theorem T_mul (N m : ℕ) (a b c d : ℤ) :
    T N a b m * T N c d m = T N (a*c) (b+a*d) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change affineSlot (T N a b m) a b * affineSlot (T N c d m) c d = _
    rw [affineSlot_mul, ih]
    rfl

theorem T_one (N m : ℕ) : T N 1 0 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change affineSlot (T N 1 0 m) 1 0 = _
    rw [ih, affineSlot_one]

theorem T_U (N m : ℕ) : T N 1 2 m = U N m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change affineSlot (T N 1 2 m) 1 2 = _
    rw [ih, affineSlot_shear]
    rfl

theorem T_power (N m k : ℕ) (b : ℤ) :
    (T N 1 b m)^k = T N 1 (k * b) m := by
  induction k with
  | zero => simp [T_one]
  | succ k ih => rw [pow_succ, ih, T_mul, one_mul, one_mul, Nat.cast_succ, add_mul, one_mul]

def L (N m : ℕ) := T N 3 0 m
def reflect (N m : ℕ) := T N (-1) 0 m
def reverse (N m : ℕ) := T N 1 (-2) m

theorem L_bij (N m : ℕ) : Function.Bijective (L N m) := by
  suffices inj : Function.Injective (L N m) from
    ⟨inj, Finite.surjective_of_injective inj⟩
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih =>
    have h3 : (Nat.card (Stage N m)).Coprime 3 := by
      rw [card_stage]
      exact Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)
    have inj : Function.Injective (fun x : Stage N m => (3:ℤ) • x) :=
      by
        intro x y e
        apply h3.nsmul_right_bijective.1
        change (3:ℕ) • x = (3:ℕ) • y
        rw [← natCast_zsmul, ← natCast_zsmul y]
        norm_num
        exact e
    exact affineSlot_inj ih inj 0

theorem cube (N m : ℕ) : L N m * U N m = U N m ^ 3 * L N m := by
  rw [← T_U, T_power]
  unfold L
  rw [T_mul, T_mul]
  norm_num

theorem orbit (N m j : ℕ) :
    L N m * U N m ^ (3^j) = U N m ^ (3^(j+1)) * L N m := by
  have h (k : ℕ) : L N m * U N m ^ k = (U N m ^ 3)^k * L N m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ _ k, ← mul_assoc, ih, mul_assoc, cube, ← mul_assoc, ← pow_succ]
  rw [h, ← pow_mul, pow_succ' 3 j]

theorem reverse_left (N m : ℕ) : reverse N m * U N m = 1 := by
  unfold reverse
  rw [← T_U, T_mul]
  norm_num [T_one]

theorem reverse_right (N m : ℕ) : U N m * reverse N m = 1 := by
  unfold reverse
  rw [← T_U, T_mul]
  norm_num [T_one]

theorem reflect_involutive (N m : ℕ) : reflect N m * reflect N m = 1 := by
  unfold reflect
  rw [T_mul]
  norm_num [T_one]

theorem reflect_shear (N m : ℕ) :
    reflect N m * U N m = reverse N m * reflect N m := by
  unfold reflect reverse
  rw [← T_U, T_mul, T_mul]
  norm_num

#print axioms T_mul
#print axioms T_U
#print axioms L_bij
#print axioms cube
#print axioms orbit
#print axioms reverse_left
#print axioms reverse_right
#print axioms reflect_shear

end Graviterra.Shear
end
