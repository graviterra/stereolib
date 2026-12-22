import TetraStereo.Gaussian.ShearPairs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Graviterra — the finite exterior shear in coordinates

Order the eight monomials as
  ((1, v∧f), (v, f)), ((r, v∧f∧r), (v∧r, f∧r)).
The first pair in each half is fixed. The second carries the shear v ↦ v + 2 f.
Each additional tensor slot is therefore two copies of the same four-block map.
The stage is built from the actual cyclic group ℤ/(2^N), without a hypothesis on
the ranks or elementary divisors.
-/

noncomputable section
namespace Graviterra.Shear

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

theorem diag_inj {A : AddMonoid.End V} {B : AddMonoid.End W}
    (hA : Function.Injective A) (hB : Function.Injective B) :
    Function.Injective (diag A B) :=
  fun _ _ h => Prod.ext (hA (congrArg Prod.fst h)) (hB (congrArg Prod.snd h))

theorem pair_inj {A C : AddMonoid.End V} (hA : Function.Injective A) :
    Function.Injective (pair A C) := by
  intro i j e
  have h : i.1 = j.1 := hA (congrArg Prod.fst e)
  have t : A i.2 + C i.1 = A j.2 + C j.1 := congrArg Prod.snd e
  rw [h] at t
  exact Prod.ext h (hA (add_right_cancel t))

abbrev Half (V : Type*) := (V × V) × (V × V)
abbrev Oct (V : Type*) := Half V × Half V

def half (A : AddMonoid.End V) : AddMonoid.End (Half V) :=
  diag (diag A A) (plane A)

def slot (A : AddMonoid.End V) : AddMonoid.End (Oct V) :=
  diag (half A) (half A)

theorem slot_inj {A : AddMonoid.End V} (hA : Function.Injective A) :
    Function.Injective (slot A) := by
  have hh : Function.Injective (half A) := diag_inj (diag_inj hA hA) (pair_inj hA)
  exact diag_inj hh hh

/-- Count the kernel of the shifted power after adding one tensor slot. -/
def K (A : AddMonoid.End V) (a : ℤ) (k : ℕ) : ℕ :=
  null ((A - (a : AddMonoid.End V)) ^ k)

theorem K_diag (A : AddMonoid.End V) (B : AddMonoid.End W) (a : ℤ) (k : ℕ) :
    K (diag A B) a k = K A a k * K B a k := by
  have h : diag A B - (a : AddMonoid.End (V × W)) =
      diag (A - (a : AddMonoid.End V)) (B - (a : AddMonoid.End W)) := rfl
  unfold K
  rw [h, diag_pow, null_diag]

theorem K_slot (A : AddMonoid.End V) (a : ℤ) (k : ℕ) :
    K (slot A) a k = (K A a k)^4 * (K (plane A) a k)^2 := by
  simp only [slot, half, K_diag]
  ring

theorem K_slot_mono [Finite V] (A : AddMonoid.End V) (a : ℤ) (k : ℕ) :
    K (slot A) a k ≤ (K A a k)^8 := by
  rw [K_slot]
  calc
    _ ≤ (K A a k)^4 * ((K A a k)^2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (plane_mono A a k) 2)
    _ = _ := by ring

/-- A bundled finite additive group with endomorphism lets the tensor dimension
change at each recursion. -/
structure Block where
  Space : Type
  [additive : AddCommGroup Space]
  [finite : Finite Space]
  act : AddMonoid.End Space

attribute [instance] Block.additive Block.finite

def start (N : ℕ) : Block where
  Space := ZMod (2^N)
  act := 1

def extend (S : Block) : Block where
  Space := Oct S.Space
  act := slot S.act

def tensor (N : ℕ) : ℕ → Block
  | 0 => start N
  | m+1 => extend (tensor N m)

/-- One frame component at arbitrary depth and slot count. -/
abbrev Stage (N m : ℕ) := (tensor N m).Space

/-- Concrete tensor power of the exterior shear. -/
def U (N m : ℕ) : AddMonoid.End (Stage N m) := (tensor N m).act

theorem U_inj (N m : ℕ) : Function.Injective (U N m) := by
  induction m with
  | zero => exact fun _ _ h => h
  | succ m ih => exact slot_inj ih

theorem U_bij (N m : ℕ) : Function.Bijective (U N m) :=
  ⟨U_inj N m, Finite.surjective_of_injective (U_inj N m)⟩

theorem card_oct (V : Type*) : Nat.card (Oct V) = Nat.card V ^ 8 := by
  simp only [Oct, Half, Nat.card_prod]
  ring

theorem card_stage (N m : ℕ) : Nat.card (Stage N m) = 2 ^ (N * 8^m) := by
  induction m with
  | zero =>
    change Nat.card (ZMod (2^N)) = _
    rw [Nat.card_eq_fintype_card, ZMod.card, pow_zero, mul_one]
  | succ m ih =>
    change Nat.card (Oct (Stage N m)) = _
    rw [card_oct, ih, ← pow_mul, pow_succ 8 m, mul_assoc]

theorem null_nsmul_prod (k : ℕ) :
    null (k : AddMonoid.End (V × W)) =
      null (k : AddMonoid.End V) * null (k : AddMonoid.End W) :=
  null_diag (k : AddMonoid.End V) (k : AddMonoid.End W)

theorem null_nsmul_oct (k : ℕ) :
    null (k : AddMonoid.End (Oct V)) = null (k : AddMonoid.End V)^8 := by
  simp only [Oct, Half, null_nsmul_prod]
  ring

theorem cyclic_torsion [Finite V] [IsAddCyclic V] {k : ℕ} (hk : 0 < k) :
    null (k : AddMonoid.End V) ≤ k := by
  classical
  letI := Fintype.ofFinite V
  let s : Finset V := Finset.univ.filter fun x => k • x = 0
  have h : s.card ≤ k := IsAddCyclic.card_nsmul_eq_zero_le hk
  let f : (k : AddMonoid.End V).ker → s :=
    fun x => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
  refine le_trans (Nat.card_le_card_of_injective f ?_) ?_
  · exact fun _ _ e => Subtype.ext (congrArg (fun z : s => z.val) e)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using h

theorem stage_torsion (N m : ℕ) {k : ℕ} (hk : 0 < k) :
    null (k : AddMonoid.End (Stage N m)) ≤ k ^ (8 ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, pow_one]
    exact cyclic_torsion (V := ZMod (2 ^ N)) hk
  | succ m ih =>
    change null (k : AddMonoid.End (Oct (Stage N m))) ≤ _
    rw [null_nsmul_oct, pow_succ 8 m, pow_mul]
    exact Nat.pow_le_pow_left ih 8

theorem U_recurrence (N m : ℕ) (a : ℤ) (k : ℕ) :
    K (U N (m+1)) a (k+1) ≤
      K (U N m) a (k+1)^4 *
        (K (U N m) a (k+2) * (((k+1) * 2)^(8^m) * K (U N m) a k))^2 := by
  change K (slot (U N m)) _ _ ≤ _
  rw [K_slot]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)
  refine (plane_adjacent _ (U_inj N m) a k).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (stage_torsion N m (by positivity)))

#print axioms K_slot_mono
#print axioms U_bij
#print axioms card_stage
#print axioms stage_torsion
#print axioms U_recurrence

end Graviterra.Shear
end
