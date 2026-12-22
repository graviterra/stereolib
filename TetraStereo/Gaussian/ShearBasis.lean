import TetraStereo.Gaussian.ShearCube
import TetraStereo.Gaussian.ShearWords

/-!
# Graviterra — a common coordinate map for the rank and filtration arguments

Both calculations concern the very same additive operator. The binary tree in
the rank recursion is identified with functions on words. Its successive pairs
of coordinates encode the choices of r, active plane and f in the ordered
exterior monomial basis of ShearStage.
-/

noncomputable section
namespace Graviterra.Shear
open Matrix Finset
variable {N m : ℕ} {V : Type*} [AddCommGroup V]

/-- Coordinate of an exterior slot in its paired order. -/
def pick (i : Site) (x : Oct V) : V :=
  let h := if i.1 then x.2 else x.1
  let p := if i.2.1 then h.2 else h.1
  if i.2.2 then p.2 else p.1

@[simp] theorem pick_zero (i : Site) : pick i (0 : Oct V) = 0 := by
  rcases i with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> rfl

@[simp] theorem pick_add (i : Site) (x y : Oct V) :
    pick i (x+y) = pick i x + pick i y := by
  rcases i with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> rfl

omit [AddCommGroup V] in
theorem pick_ext {x y : Oct V} (h : ∀ i, pick i x = pick i y) : x = y := by
  exact Prod.ext
    (Prod.ext
      (Prod.ext (h (false,false,false)) (h (false,false,true)))
      (Prod.ext (h (false,true,false)) (h (false,true,true))))
    (Prod.ext
      (Prod.ext (h (true,false,false)) (h (true,false,true)))
      (Prod.ext (h (true,true,false)) (h (true,true,true))))

def liftRead (g : V →+ Coords N m) : Oct V →+ Coords N (m+1) where
  toFun x := fun w => g (pick (w 0) x) (Fin.tail w)
  map_zero' := by funext w; simp
  map_add' x y := by funext w; simp

def read (N : ℕ) : (m : ℕ) → Stage N m →+ Coords N m
  | 0 => { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  | m+1 => liftRead (read N m)

theorem read_cons (x : Stage N (m+1)) (i : Site) (w : Word m) :
    read N (m+1) x (Fin.cons i w) = read N m (pick (V := Stage N m) i x) w := by
  change read N m (pick ((Fin.cons i w : Word (m+1)) 0) x) (Fin.tail (α := fun _ : Fin (m+1) => Site) (Fin.cons i w)) = _
  rw [Fin.cons_zero, Fin.tail_cons]

theorem read_injective (N m : ℕ) : Function.Injective (read N m) := by
  induction m with
  | zero => exact fun _ _ h => congrFun h (Fin.elim0)
  | succ m ih =>
    intro x y h
    refine pick_ext (V := Stage N m) fun i => ih ?_
    funext w
    rw [← read_cons, ← read_cons, h]

theorem read_bijective (N m : ℕ) : Function.Bijective (read N m) := by
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨read_injective N m, ?_⟩
  rw [card_stage, Nat.card_fun, Nat.card_eq_fintype_card (α := Word m), card_word,
    Nat.card_zmod, pow_mul]

/-- The source of a shear entry in an active plane. -/
def low (i : Site) : Site := (i.1, i.2.1, false)

/-- The correction matrix with the factor 2 removed. -/
def increment (N : ℕ) (c d : ℤ) : Mat N :=
  Matrix.of fun i j =>
    if i.2.2 then
      (if i = j then (c : R N) else 0) +
        (if i.2.1 then if low i = j then (d : R N) else 0 else 0)
    else 0

theorem close_row (c d : ℤ) (i : Site) (f : Site → R N) :
    (∑ j, close (increment N c d) i j * f j) =
      if i.2.2 then (1 + 2*c) • f i +
        (if i.2.1 then (2*d) • f (low i) else 0) else f i := by
  by_cases hf : i.2.2
  · by_cases hp : i.2.1 <;>
      simp [close, increment, Matrix.one_apply, hf, hp, mul_add, add_mul, ite_mul,
        Finset.sum_add_distrib, mul_ite, zsmul_eq_mul]
    all_goals ring
  simp [close, increment, Matrix.one_apply, hf, ite_mul]

theorem pick_affine (A : AddMonoid.End V) (a b : ℤ) (x : Oct V) (i : Site) :
    pick i (affineSlot A a b x) =
      if i.2.2 then a • A (pick i x) +
        (if i.2.1 then b • A (pick (low i) x) else 0)
      else A (pick i x) := by
  rcases i with ⟨(_ | _), (_ | _), (_ | _)⟩ <;>
    simp [pick, low, affineSlot, affineHalf, step] <;> rfl

/-- The coordinate formula for all congruence transports at once. -/
theorem read_T (N m : ℕ) (c d : ℤ) (x : Stage N m) :
    read N m (T N (1+2*c) (2*d) m x) =
      run m (close (increment N c d)) (read N m x) := by
  induction m with
  | zero => rw [run_zero_slots]; rfl
  | succ m ih =>
    funext w
    obtain ⟨i,w,rfl⟩ := Fin.exists_cons w
    · rw [read_cons, run_succ, close_row]
      have h (j : Site) :
          run m (close (increment N c d))
            (fun u => read N (m+1) x (Fin.cons j u)) w =
          read N m (T N (1+2*c) (2*d) m (pick (V := Stage N m) j x)) w := by
        simp only [read_cons]
        exact (congrFun (ih _) _).symm
      change read N m (pick i (affineSlot (T N (1+2*c) (2*d) m) (1+2*c) (2*d) x)) w = _
      rw [pick_affine]
      by_cases hf : i.2.2 <;> by_cases hp : i.2.1 <;>
        simp [hf, hp, h, map_zsmul]

theorem read_U (N m : ℕ) (x : Stage N m) :
    read N m (U N m x) = run m (close (increment N 0 1)) (read N m x) := by
  simpa only [mul_zero, add_zero, mul_one, T_U] using read_T N m 0 1 x

theorem read_L (N m : ℕ) (x : Stage N m) :
    read N m (L N m x) = run m (close (increment N 1 0)) (read N m x) := by
  simpa only [show (1:ℤ)+2*1 = 3 by rfl, mul_zero, L] using read_T N m 1 0 x

#print axioms read_bijective
#print axioms read_T
#print axioms read_U
#print axioms read_L

end Graviterra.Shear
end
