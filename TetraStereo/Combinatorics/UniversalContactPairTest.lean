import TetraStereo.Combinatorics.UniversalContactPairs

/-!
# A single injective sign test at a candidate value

Real tip contacts contribute two rational radical comparisons.
All ordered pairs of tips supply the extra test for repeated
parameters. A forbidden tie at a flat tip admits neither parity.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open HexagonCage.Runtime Set

variable {J E : Type} [DecidableEq J] (D : Data J E)

def trialM (pairs : List (E ⊕ J × J)) (H s : ℚ) :=
  let band := (unitOp (decide (D.l ≤ s))).and (unitOp (decide (s ≤ H)))
  let graph := (unitOp (4-s)).next fun u =>
    parityWithM D.xs pairs D.leftLabel D.rightLabel (D.pairM s u)
  band.and graph

def trialCost (n m : ℕ) := 2*n+9+n*n*(10*n+44)+m*(10*n+90)

private theorem pair_cost (s u : ℚ) :
    (D.pairsM.out.map fun e => (D.pairM s u e true).steps +
      (D.pairM s u e false).steps).sum = D.xs.length*D.xs.length*18+D.es.length*64 := by
  have old (l : List E) : ((l.map (Sum.inl : E → E ⊕ J × J)).map
      fun e => (D.pairM s u e true).steps + (D.pairM s u e false).steps).sum = l.length*64 := by
    induction l with
    | nil => rfl
    | cons x _ ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons]
      have c (P : Bool) : (D.pairM s u (.inl x) P).steps = 32 := rfl
      rw [c,c]
      omega
  have pairs (l : List (J × J)) : ((l.map (Sum.inr : J × J → E ⊕ J × J)).map
      fun e => (D.pairM s u e true).steps + (D.pairM s u e false).steps).sum = l.length*18 := by
    induction l with
    | nil => rfl
    | cons x _ ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons]
      have c (P : Bool) : (D.pairM s u (.inr x) P).steps = 9 := rfl
      rw [c,c]
      omega
  rw [D.pairsM_out,List.map_append,List.sum_append,old,pairs,List.length_product]

theorem trialM_steps (H s : ℚ) : (D.trialM D.pairsM.out H s).steps =
    trialCost D.xs.length D.es.length := by
  have len : D.pairsM.out.length = D.xs.length*D.xs.length+D.es.length := by
    rw [D.pairsM_out,List.length_append,List.length_map,List.length_map,List.length_product]
  simp only [trialM,Meter.and,Meter.both,Meter.next,unitOp,parityWithM_steps,pair_cost,
    len,trialCost]
  ring

variable {D} {H s : ℚ}

theorem trialM_iff (h : D.Listed) (v : D.Valid) (cap : (H:ℝ) ≤ D.top) :
    (D.trialM D.pairsM.out H s).out = true ↔
      (s:ℝ) ∈ Icc (D.l:ℝ) H ∧ ∃ b, D.accepts b s ∧
        ∀ x y, x ≠ y → D.K x = D.K y → (s:ℝ) < 4-D.K x ∧ b x ≠ b y := by
  simp only [trialM,Meter.and,Meter.both,unitOp,Meter.next,Bool.and_eq_true,decide_eq_true_eq,
    parityWithM_iff _ _ _ _ _ h.2,mem_Icc,Rat.cast_le]
  refine and_congr_right fun band => exists_congr fun b => ?_
  rw [D.pairsM_out,← flags_iff h v ((Rat.cast_le.mpr band.2).trans cap) b]
  constructor
  · intro ok
    constructor
    · intro e he
      exact ok (.inl e) (List.mem_append_right _ (List.mem_map_of_mem he))
    intro x y ne eq
    have mem : (x,y) ∈ D.xs ×ˢ D.xs := List.mem_product.mpr ⟨h.2 x,h.2 y⟩
    have o := ok (.inr (x,y)) (List.mem_append_left _ (List.mem_map_of_mem mem))
    have hit := (D.pairM_test s (4-s) x y (b x == b y)).mp o ne eq
    simpa using hit
  rintro ⟨edges,ties⟩ e he
  rcases List.mem_append.mp he with a|a
  · obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp a
    apply (D.pairM_test s (4-s) x y (b x == b y)).mpr
    intro ne eq
    simpa using ties x y ne eq
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp a
  exact edges u hu

assert_kernel_only trialM_steps
assert_kernel_only trialM_iff
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
