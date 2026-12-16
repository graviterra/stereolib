import TetraStereo.Combinatorics.UniversalMolFluxDepthRingWords
import Mathlib.Data.Fintype.Powerset

/-!
# Counting the pairs of sign words with equal total displacement

Keep the common interior sign. Among the four free left edges, mark
those agreeing with it. On the right, mark the edges disagreeing with
it. Equal total displacement is exactly the requirement of four marks.
Thus a choice of the common sign and four marked edges specifies the
whole pair of labelled words.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring

abbrev PackedSigns (n : ℕ) := FiveSigns × RailWord n

variable {n : ℕ}

def Balanced (w : PackedSigns n) : Prop :=
  (∑ i, if w.1 i then (1:ℝ) else -1) +
      (↑(2*n+1 : ℕ) - (5:ℝ)) * (if w.1 2 then (1:ℝ) else -1) =
    (∑ j, if w.2 j then (1:ℝ) else -1)

namespace Counting

abbrev Slot (n : ℕ) := Fin 4 ⊕ Fin (top n)

def other : Fin 4 → Fin 5 := ![0,1,3,4]

def symbol (w : PackedSigns n) : Slot n → Bool
  | .inl i => w.1 (other i)
  | .inr j => !(w.2 j)

def marks (w : PackedSigns n) : Finset (Slot n) :=
  Finset.univ.filter fun i => symbol w i = w.1 2

private noncomputable def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem indicator (c v : Bool) :
    2 * (if v = c then (1:ℝ) else 0) = sign c * sign v + 1 := by
  cases c <;> cases v <;> norm_num [sign]

private theorem flipped (b : Bool) : sign (!b) = -sign b := by
  cases b <;> norm_num [sign]

private theorem five (w : FiveSigns) :
    (∑ i, sign (w (other i))) = (∑ i, sign (w i)) - sign (w 2) := by
  simp [Fin.sum_univ_succ,other]
  ring

private theorem sum_symbols (w : PackedSigns n) :
    (∑ i, sign (symbol w i)) =
      (∑ i, sign (w.1 i)) - sign (w.1 2) - (∑ j, sign (w.2 j)) := by
  rw [Fintype.sum_sum_type]
  simp only [symbol,flipped,Finset.sum_neg_distrib,five,sub_eq_add_neg]

private theorem twice (w : PackedSigns n) :
    2 * ((marks w).card : ℝ) =
      sign (w.1 2) * ((∑ i, sign (w.1 i)) - sign (w.1 2) - (∑ j, sign (w.2 j))) +
      (4 + ↑(2*n+1 : ℕ)) := by
  rw [marks,Finset.natCast_card_filter,Finset.mul_sum]
  simp only [indicator,Finset.sum_add_distrib,← Finset.mul_sum,sum_symbols,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  simp [Slot,Fintype.card_sum,top]

theorem balanced_iff (w : PackedSigns n) : Balanced w ↔ (marks w).card = 4 := by
  have h := twice w
  have cast : (marks w).card = 4 ↔ ((marks w).card : ℝ) = 4 := by norm_cast
  rw [cast]
  change (∑ i, sign (w.1 i)) + (↑(2*n+1 : ℕ) - (5:ℝ)) * sign (w.1 2) =
    (∑ j, sign (w.2 j)) ↔ _
  have casesign : sign (w.1 2) = 1 ∨ sign (w.1 2) = -1 := by
    unfold sign; split <;> simp
  rcases casesign with e|e <;> rw [e] at h ⊢ <;> constructor <;> intro <;> linarith

def restore (c : Bool) (s : Finset (Slot n)) : PackedSigns n :=
  let f (j : Slot n) := if j ∈ s then c else !c
  (![f (.inl 0),f (.inl 1),c,f (.inl 2),f (.inl 3)],fun j => !(f (.inr j)))

private theorem marks_restore (c : Bool) (s : Finset (Slot n)) :
    marks (restore c s) = s := by
  ext j
  rw [marks,Finset.mem_filter]
  have center : (restore c s).1 2 = c := rfl
  have val : symbol (restore c s) j = if j ∈ s then c else !c := by
    cases j with
    | inl i => fin_cases i <;> rfl
    | inr i => simp [symbol,restore]
  rw [center,val]
  by_cases h : j ∈ s <;> simp [h]

private theorem read (w : PackedSigns n) (i : Slot n) :
    (if i ∈ marks w then w.1 2 else !(w.1 2)) = symbol w i := by
  simp only [marks,Finset.mem_filter,Finset.mem_univ,true_and]
  cases symbol w i <;> cases w.1 2 <;> rfl

private theorem restore_marks (w : PackedSigns n) : restore (w.1 2) (marks w) = w := by
  apply Prod.ext
  · funext i
    simp only [restore,read]
    fin_cases i <;> rfl
  funext j
  simp only [restore,read,symbol,Bool.not_not]

def equiv (n : ℕ) :
    {w : PackedSigns n // Balanced w} ≃ Bool × {s : Finset (Slot n) // s.card = 4} where
  toFun w := (w.val.1 2,⟨marks w.val,(balanced_iff _).mp w.property⟩)
  invFun t := ⟨restore t.1 t.2.val,(balanced_iff _).mpr
    ((congrArg Finset.card (marks_restore t.1 t.2.val)).trans t.2.property)⟩
  left_inv w := Subtype.ext (restore_marks w.val)
  right_inv t := Prod.ext rfl (Subtype.ext (marks_restore t.1 t.2.val))

end Counting

theorem packed_count (n : ℕ) :
    Nat.card {w : PackedSigns n //
      (∑ i, if w.1 i then (1:ℝ) else -1) +
        (↑(2*n+1 : ℕ) - (5:ℝ)) * (if w.1 2 then (1:ℝ) else -1) =
        (∑ j, if w.2 j then (1:ℝ) else -1)} =
      2 * Nat.choose (2*n+5) 4 := by
  change Nat.card {w : PackedSigns n // Balanced w} = _
  rw [Nat.card_congr (Counting.equiv n),Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_finset_len]
  have h : Fintype.card (Counting.Slot n) = 2*n+5 := by
    simp only [Counting.Slot,Fintype.card_sum,Fintype.card_fin,top]
    omega
  rw [h]

assert_kernel_only Counting.balanced_iff
assert_kernel_only Counting.equiv
assert_kernel_only packed_count

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
