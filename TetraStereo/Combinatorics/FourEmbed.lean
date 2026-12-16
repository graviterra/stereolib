import TetraStereo.Combinatorics.FourSix
import Mathlib.Data.ZMod.Units

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Spacing
variable {n m : ℕ} [NeZero n] [NeZero m]

def embed (m : ℕ) (i : ZMod n) : ZMod (m*n) := (m : ZMod (m*n)) * i.val

theorem embed_val (m : ℕ) [NeZero m] (i : ZMod n) :
    (embed m i).val = m*i.val := by
  rw [embed,← Nat.cast_mul,ZMod.val_natCast,Nat.mod_eq_of_lt
    (Nat.mul_lt_mul_of_pos_left i.val_lt (NeZero.pos m))]

theorem inject (m : ℕ) [NeZero m] : Function.Injective (embed (n := n) m) := by
  intro i j eq
  apply ZMod.val_injective n
  apply Nat.eq_of_mul_eq_mul_left (NeZero.pos m)
  rw [← embed_val,← embed_val,eq]

def proj (m n : ℕ) : ZMod (m*n) →+* ZMod n :=
  ZMod.castHom (dvd_mul_left n m) (ZMod n)

theorem lift (x : ZMod (m*n)) : embed m (proj m n x) = m*x := by
  simp only [embed,proj,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  apply ZMod.val_injective (m*n)
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.val_natCast,ZMod.val_natCast,
    Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]

theorem reduce (d : (ZMod (m*n))ˣ) (a i : ZMod n) :
    embed m (a+i*(ZMod.unitsMap (dvd_mul_left n m) d).val) =
      embed m a + embed m i * d.val := by
  let b := (a.val : ZMod (m*n))
  let j := (i.val : ZMod (m*n))
  have l : proj m n b = a := by simp [b]
  have r : proj m n j = i := by simp [j]
  have e := lift (b+j*d.val)
  rw [map_add,map_mul,l,r] at e
  change embed m (a+i*(proj m n d.val)) = _
  rw [e,mul_add,← mul_assoc]
  rfl

def sparse (m : ℕ) (x : ZMod n → Bool) (i : ZMod (m*n)) : Bool :=
  if h : ∃ j : ZMod n, embed m j = i then x h.choose else false

theorem inside (x : ZMod n → Bool) (i : ZMod n) :
    sparse m x (embed m i) = x i := by
  have h : ∃ j : ZMod n, embed m j = embed m i := ⟨i,rfl⟩
  rw [sparse,dif_pos h,(inject m) h.choose_spec]

omit [NeZero m] in
theorem positive {x : ZMod n → Bool} {s : ZMod (m*n)} (h : sparse m x s = true) :
    ∃ j : ZMod n, embed m j = s := by
  by_contra ne
  rw [sparse,dif_neg ne] at h
  contradiction

theorem same_size (x : ZMod n → Bool) :
    (ones (sparse m x)).card = (ones x).card := by
  have eq : ones (sparse m x) = (ones x).image (embed m) := by
    ext i
    rw [ones,mem_filter, and_iff_right (mem_univ _),mem_image]
    constructor
    · intro hi
      obtain ⟨j,rfl⟩ := positive hi
      rw [inside] at hi
      exact ⟨_,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    rintro ⟨j,hj,rfl⟩
    rw [inside]
    exact (mem_filter.mp hj).2
  rw [eq,card_image_of_injective _ (inject m)]

theorem restricted {k : ℕ} {f : Scalar (m*n)} (hf : Order raw k f) :
    Order raw k (fun x : ZMod n → Bool => f (sparse m x)) := by
  induction hf with
  | const => exact .const _
  | point i =>
    by_cases h : ∃ j : ZMod n, embed m j = i
    · obtain ⟨j,rfl⟩ := h
      have a : (fun x : ZMod n → Bool => raw (embed m j) (sparse m x)) = raw j := by
        funext x; rw [raw,raw,inside]
      rw [a];exact .point _
    have a : (fun x : ZMod n → Bool => raw i (sparse m x)) = fun _ => 0 := by
      funext x; simp only [raw,sparse,dif_neg h];rfl
    rw [a];exact (Order.const _).raise (by decide)
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | raise _ t a => exact a.raise t

end Spacing

end
end TetraStereo.Four
