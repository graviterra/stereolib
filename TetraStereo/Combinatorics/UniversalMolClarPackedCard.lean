import TetraStereo.Combinatorics.UniversalMolClarPackedRank

/-! # Checking that every slot of a packed certificate is used -/
namespace TetraStereo.Clar.Packed
open Columns Finset
open scoped Classical
section

def unionMask {α : Type*} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a::A => f a ||| unionMask f A

theorem union_spec {α : Type*} (f : α → ℕ) (A : List α) (k : ℕ) :
    (unionMask f A).testBit k = true ↔ ∃ a ∈ A, (f a).testBit k = true := by
  induction A with
  | nil => simp [unionMask]
  | cons a l ih => simp [unionMask,Nat.testBit_or,ih]

theorem union_append {α : Type*} (f : α → ℕ) (A B : List α) :
    unionMask f (A ++ B) = unionMask f A ||| unionMask f B := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or,Bool.or_eq_true,union_spec,List.mem_append]
  grind

def cover (b : Decoder) (A B : List Token) :=
  unionMask (fun p => unionMask (fun q => 2 ^ slot b (merge p q)) B) A

theorem add {b : Decoder} {A B C : List Token} {a d : ℕ}
    (h : cover b A C = a) (k : cover b B C = d) : cover b (A ++ B) C = (a ||| d) := by
  rw [←h,←k,cover,union_append]
  rfl

variable {n : ℕ} {g : Patch (Fin n)} {w : Tests n} {b : Decoder}

theorem all_slots (i : ℕ) :
    (cover b (tokens g w) (tokens g w)).testBit i = true ↔
    ∃ d : Double g.edge, slot b (double w d) = i := by
  simp only [cover,union_spec,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,q,hq,e⟩
    obtain ⟨d,t⟩ := generate hp hq
    exact ⟨d,by rw [t];exact e⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨p,hp,q,hq,e⟩ := generated w d
    exact ⟨p,hp,q,hq,by rw [e]⟩

theorem cardinal {m : ℕ} (ok : Sound g.edge w b)
    (all : cover b (tokens g w) (tokens g w) = 2 ^ m - 1) :
    Fintype.card (Double g.edge) = m := by
  have eq : univ.image (fun d : Double g.edge => slot b (double w d)) = range m := by
    ext i
    simp only [mem_image,mem_univ,true_and,←all_slots,all,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq,mem_range]
  have inj : Function.Injective (fun d : Double g.edge => slot b (double w d)) :=
    fun _ _ => ok.unique
  have k := congrArg Finset.card eq
  rwa [card_image_of_injective _ inj,card_univ,card_range] at k

assert_kernel_only cardinal
end
end TetraStereo.Clar.Packed
