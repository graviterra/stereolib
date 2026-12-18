import TetraStereo.Combinatorics.UniversalMolClarSixCharacter

/-! # Exact character sums on component partitions

Each Boolean assignment constant on components corresponds to
one free bit per representative. When the reduced spectator list
is nonempty, flipping its first component reverses the character.
-/
namespace TetraStereo.Clar.Six
open Finset
open scoped Classical
noncomputable section
variable {J : Type*} {R : J → J}

def Stable (R : J → J) := ∀ i, R (R i) = R i

def Along (R : J → J) (z : J → Bool) := ∀ i, z i = z (R i)

def expand (h : Stable R) :
    ({i : J // R i = i} → Bool) ≃ {z : J → Bool // Along R z} where
  toFun a := ⟨fun i => a ⟨R i,h i⟩,fun i => congrArg a (Subtype.ext (h i).symm)⟩
  invFun z i := z.val i.val
  left_inv a := funext fun i => congrArg a (Subtype.ext i.property)
  right_inv z := Subtype.ext (funext fun i => (z.property i).symm)

variable [DecidableEq J]

def complementClass (R : J → J) (k : J) (z : J → Bool) : J → Bool :=
  fun i => if R i = k then !(z i) else z i

theorem change_twice (R : J → J) (k : J) (z : J → Bool) :
    complementClass R k (complementClass R k z) = z := by
  funext i
  by_cases e : R i = k <;> simp [complementClass,e]

theorem change_along (h : Stable R) (k : J) {z : J → Bool} (p : Along R z) :
    Along R (complementClass R k z) := by
  intro i
  simp only [complementClass,h i,p i]

theorem change_iff (h : Stable R) (k : J) (z : J → Bool) :
    Along R (complementClass R k z) ↔ Along R z := by
  refine ⟨fun p => ?_,change_along h k⟩
  simpa only [change_twice] using change_along h k p

theorem follows {z : J → Bool} (p : Along R z) (T : List J) :
    character (oddLabels (T.map R)) z = character T z := by
  rw [char_odd,char_map]
  exact char_congr (fun i _ => (p i).symm)

theorem change_char (h : Stable R) {T : List J} {k : J} {s : List J}
    (e : oddLabels (T.map R) = k::s) {z : J → Bool} (p : Along R z) :
    character T (complementClass R k z) = -character T z := by
  have fixed (i) (m : i ∈ k::s) : R i = i := by
    rw [←e] at m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (odd_mem m)
    exact h _
  have no : k ∉ s := (List.nodup_cons.mp (e ▸ odd_nodup (T.map R))).1
  have tail : character s (complementClass R k z) = character s z := by
    refine char_congr fun i m => ?_
    rw [complementClass,fixed _ (List.mem_cons_of_mem _ m),if_neg]
    exact fun a => no (a ▸ m)
  rw [←follows (change_along h k p),←follows p,e,char_cons,char_cons,tail]
  rw [complementClass,fixed k (List.mem_cons_self ..),if_pos rfl,polarity_not,neg_mul]

variable [Fintype J]

def blocks (R : J → J) := (univ.filter fun i => R i = i).card

theorem along_count (h : Stable R) :
    (∑ z : J → Bool, if Along R z then (1:ℂ) else 0) = 2 ^ blocks R := by
  rw [sum_boole,←Fintype.card_subtype,←Fintype.card_congr (expand h),
    Fintype.card_fun,Fintype.card_bool,Fintype.card_subtype]
  simp [blocks]

theorem partition_sum (h : Stable R) (T : List J) :
    (∑ z : J → Bool, if Along R z then character T z else 0) =
      if (oddLabels (T.map R)).isEmpty then (2:ℂ)^blocks R else 0 := by
  cases e : oddLabels (T.map R) with
  | nil =>
    change _ = (2:ℂ) ^ blocks R
    rw [←along_count h]
    apply sum_congr rfl
    intro z _
    split
    next p => rw [←follows p,e,char_nil]
    rfl
  | cons k s =>
    change _ = (0:ℂ)
    let perm : Equiv.Perm (J → Bool) :=
      ⟨complementClass R k,complementClass R k,change_twice _ _,change_twice _ _⟩
    let f (z : J → Bool) := if Along R z then character T z else 0
    have flip (z) : f (perm z) = -f z := by
      change f (complementClass R k z) = _
      unfold f
      rw [change_iff h]
      split
      next p => exact change_char h e p
      simp
    have eq := Equiv.sum_comp perm f
    simp only [flip,sum_neg_distrib] at eq
    change ∑ z, f z = 0
    linear_combination -eq / 2

assert_kernel_only partition_sum
end
end TetraStereo.Clar.Six
