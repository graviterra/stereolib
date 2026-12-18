import TetraStereo.Combinatorics.UniversalMolClarSixTriples

/-! # Six independent directions invisible to all five-spin tests

One nonzero four-site calibration fixes the relative multipliers
of the three trades in each embedded copy. The proportionality
itself holds for arbitrary Pauli letters, including Y.
-/
namespace TetraStereo.Clar.Patch50.Triples
open Six Extension Quantum
open scoped Classical
noncomputable section

theorem calibration (k : Fin 3) :
    weight (extraWord (pick k)) ≤ 5 ∧
    (trade (ab k)).delta (extraWord (pick k)) ≠ 0 ∧
    (trade (bb k)).delta (extraWord (pick k)) ≠ 0 ∧
    (trade (aa k)).delta (extraWord (pick k)) = 4 * (trade (ab k)).delta (extraWord (pick k)) ∧
    (trade (aa k)).delta (extraWord (pick k)) = 1 * (trade (bb k)).delta (extraWord (pick k)) := by
  obtain ⟨short,p,q,r,nz,e,f⟩ := rows k
  have sign : spectatorSign (spectators (pick k)) ≠ 0 := by
    rw [←sign_z (spectator_spec _).1]
    exact gaugeSign_ne _
  have good (i : Fin 39)
      (d : difference (witnesses (aa k)) (pick k).val = difference (witnesses i) (pick k).val) :
      (trade i).delta (extraWord (pick k)) ≠ 0 := by
    apply right_ne_zero_of_mul (a := spectatorSign (spectators (pick k)))
    rw [trade_delta,←d]
    exact mul_ne_zero (multiplier_ne _) (Int.cast_ne_zero.mpr nz)
  refine ⟨by rw [extra_weight,if_pos short];decide,good _ e,good _ f,?_,?_⟩
  · apply mul_left_cancel₀ sign
    rw [trade_delta,mul_left_comm _ 4,trade_delta,multiplier,multiplier,gain,gain,p,q,e]
    ring
  apply mul_left_cancel₀ sign
  rw [one_mul,trade_delta,trade_delta,multiplier,multiplier,gain,gain,p,r,f]

theorem low (k : Fin 3) (w : Quantum.Word (Sites Idx)) (l : weight w ≤ 5) :
    (trade (aa k)).delta w = 4 * (trade (ab k)).delta w ∧
    (trade (aa k)).delta w = (trade (bb k)).delta w := by
  obtain ⟨short,x,y,p,q⟩ := calibration k
  obtain ⟨a,b,c⟩ := placements k
  simp only [a,b,c] at x y p q ⊢
  exact ⟨(embedding k).proportional overlap short p x l,
    by simpa only [one_mul] using (embedding k).proportional overlap short q y l⟩

assert_kernel_only calibration
assert_kernel_only low
end
end TetraStereo.Clar.Patch50.Triples
