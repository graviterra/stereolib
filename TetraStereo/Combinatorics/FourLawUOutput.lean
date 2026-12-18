import TetraStereo.Combinatorics.FourLawURun

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

variable [Fact p.Prime] {v : Word p}

theorem switched (v : Word p) : flip v ∈ views v := by
  refine has_view.mpr ⟨0,1,Or.inr ?_⟩
  funext i;simp [flip,step]

theorem opposite (v : Word p) : parityCounts 6 (flip v) = parityCounts 6 v :=
  (one_arity (by decide) (by decide)).mpr (view_eq (switched v) _)

theorem orientations (v : Word p) :
    decode (parityCounts 6 v) =
      run (parityCounts 6 v) (ones v).card ∪
      run (parityCounts 6 (flip v)) (ones (flip v)).card := by
  have e : weights (parityCounts 6 v) = {(ones v).card,(ones (flip v)).card} := by
    ext i;simp [weight_eq]
  rw [decode,e,opposite]
  ext b
  simp

theorem exact_success (hp : Odd p) (v : Word p) :
    (decode (parityCounts 6 v)).Nonempty ↔ Wins v ∨ Wins (flip v) := by
  rw [orientations,union_nonempty, yields hp,yields hp]

theorem exact_output (hp : Odd p) (v : Word p) :
    decode (parityCounts 6 v) ⊆ views v := by
  rw [orientations]
  intro b hb
  rcases mem_union.mp hb with m|m
  · exact block_view (truth hp v m)
  have f := block_view (truth hp (flip v) m)
  exact (cutoff (n := p) (k := orderAt p)).mp le_rfl b v
    ((view_eq f _).trans (view_eq (switched v) _))

def work (D : Data n) := ∑ k ∈ weights D, calls (check D k) (positions n)

theorem poly_calls (hp : Odd p) (v : Word p) :
    work (parityCounts 6 v) ≤ 2 * (1 + p * (p*p*(p+1)*2)) := by
  have a (w : Word p) : calls (check (parityCounts 6 w) (ones w).card) (positions p)
      ≤ 1 + p * (p*p*(p+1)*2) := by
    simpa [positions] using budget (correct hp w) (positions p)
  have b := a (flip v)
  rw [opposite] at b
  have sz : (weights (parityCounts 6 v)).card ≤ 2 := by
    have e : weights (parityCounts 6 v) = {(ones v).card,(ones (flip v)).card} := by
      ext i;simp [weight_eq]
    rw [e]
    exact card_le_two
  exact (sum_le_card_nsmul _ _ _ (fun i hi => by
    rcases (weight_eq v i).mp hi with rfl|rfl
    · exact a v
    exact b)).trans (Nat.mul_le_mul_right _ sz)

assert_kernel_only exact_success
assert_kernel_only exact_output
assert_kernel_only poly_calls
#print axioms exact_success
#print axioms exact_output
#print axioms poly_calls

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
