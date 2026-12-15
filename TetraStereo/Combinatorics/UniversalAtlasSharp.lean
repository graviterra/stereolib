import TetraStereo.Combinatorics.UniversalAtlasBase
import TetraStereo.Combinatorics.UniversalAtlasSharpMoment

/-!
# Eight labels are necessary with absolute hands

Two disjoint ordered quadruples have positive volume in the reference
placement, but the requests prescribe opposite signs. The complete
distance table forces the product of the two volumes to be 144. On
every proper restriction, at most one hand remains. The reference
placement or its central inversion then supplies all eight positions,
including those of the omitted labels, with every distance intact.

The data are integral and every quadruple of distinct reference points
is affinely independent. No assumption about molecular bond angles or
stability is used.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas.Sharp

open HexagonStrip

def first : Constraint Label := .hand 0 1 2 3 .positive
def last : Constraint Label := .hand 4 5 6 7 .negative
def cs : List (Constraint Label) := [first,last]

private theorem cover {xs : List Label} (a : support first ⊆ xs) (b : support last ⊆ xs) :
    ∀ i, i ∈ xs := by
  intro i
  fin_cases i <;> first | exact a (by decide) | exact b (by decide)

theorem proper_extension (xs : List Label) (missing : ¬ ∀ i, i ∈ xs) :
    ∃ q : Label → V, (∀ i j, ‖q i-q j‖^2 = D i j) ∧ Function.Injective q ∧
      ∀ c ∈ cs, support c ⊆ xs → c.Holds q := by
  by_cases h : support first ⊆ xs
  · refine ⟨p,p_table,p_injective,?_⟩
    intro c hc incl
    simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl
    · change 0 < vol p 0 1 2 3
      rw [first_vol]
      norm_num
    exact (missing (cover h incl)).elim
  refine ⟨-p,neg_table,fun _ _ eq => p_injective (neg_injective eq),?_⟩
  intro c hc incl
  simp only [cs,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact (h incl).elim
  change vol (-p) 4 5 6 7 < 0
  rw [reflected,last_vol]
  norm_num

theorem on_iff (xs : List Label) : On D cs xs ↔ ¬ ∀ i, i ∈ xs := by
  constructor
  · rintro ⟨q,hq,_,ok⟩ full
    have pos : 0 < vol q 0 1 2 3 := ok first (by simp [cs]) (fun i _ => full i)
    have neg : vol q 4 5 6 7 < 0 := ok last (by simp [cs]) (fun i _ => full i)
    have bad := mul_neg_of_pos_of_neg pos neg
    rw [volume_product (q := q) (fun i j => hq i (full i) j (full j))] at bad
    norm_num at bad
  intro missing
  obtain ⟨q,d,inj,ok⟩ := proper_extension xs missing
  exact ⟨q,fun i _ j _ => d i j,inj.injOn,ok⟩

theorem seven (xs : List (Fin 8)) (h : xs.length ≤ 7) : On D cs xs := by
  apply (on_iff xs).mpr
  intro full
  have all : xs.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun i => List.mem_toFinset.mpr (full i))
  have bad := (List.toFinset_card_le xs).trans h
  rw [all] at bad
  norm_num at bad

theorem eight : ¬ On D cs (List.finRange 8) :=
  fun h => (on_iff _).mp h (fun i => List.mem_finRange i)

theorem sharp : AtMost D cs 7 ∧ ¬ Global D cs :=
  ⟨seven,fun g => eight (g.on _)⟩

assert_kernel_only proper_extension
assert_kernel_only on_iff
assert_kernel_only seven
assert_kernel_only eight
assert_kernel_only sharp

end TetraStereo.Combinatorics.UniversalStereo.Atlas.Sharp
