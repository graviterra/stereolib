import TetraStereo.Combinatorics.FourLawUObserved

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

def observedLoss (D : Data n) (k : ℕ) (V : Fin r → Vector n) :=
  ∑ s : ZMod n, ((∑ i, bilinear D k [s] (V i) (V i)) -
    ∑ i, ∑ j, bilinear D k [s] (V i) (V j) ^ 2)

def Certified (D : Data n) := ∃ k ∈ weights D, ∃ r : ℕ, ∃ V : Fin r → Vector n,
  (∀ i j, bilinear D k [] (V i) (V j) = if i = j then 1 else 0) ∧
  observedLoss D k V < (r:ℝ)

variable [Fact p.Prime] {v : Word p}

theorem from_data (hp : Odd p) (V : Fin r → Vector p)
    (o : ∀ i j, bilinear (parityCounts 6 v) (ones v).card [] (V i) (V j) =
      if i = j then 1 else 0)
    (e : observedLoss (parityCounts 6 v) (ones v).card V < (r:ℝ)) :
    Wins v := by
  let F := fun i => normalize v (V i)
  have a : Ortho v F := by
    intro i j
    have u := o i j
    rw [normalized hp _ _ (by simp)] at u
    simpa only [mono,List.map_nil,List.prod_nil,one_mul] using u
  have eq (s) (i j) :
      bilinear (parityCounts 6 v) (ones v).card [s] (V i) (V j) = effect v F s i j := by
    rw [normalized hp _ _ (by simp)]
    simp only [mono,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rfl
  apply win (fun i => normalized_cost v (V i)) a
  simpa only [observedLoss,eq] using e

theorem certified_output (hp : Odd p) (c : Certified (parityCounts 6 v)) :
    (program (parityCounts 6 v)).Nonempty := by
  apply (exact_success hp v).mpr
  obtain ⟨k,g,r,V,o,l⟩ := c
  rcases (weight_eq v k).mp g with rfl|rfl
  · exact Or.inl (from_data hp V o l)
  right
  apply from_data hp V <;> rw [opposite] <;> assumption

theorem certified_six (hp : Odd p) (c : Certified (parityCounts 6 v)) (w : Word p) :
    parityCounts 6 v = parityCounts 6 w ↔ v ∈ views w := by
  obtain ⟨b,hb⟩ := certified_output hp c
  refine ⟨fun e => common (program_sound hp v hb) (program_sound hp w ?_),
    fun h => (one_arity (by decide) (by decide)).mpr (view_eq h _)⟩
  rwa [← e]

assert_kernel_only from_data
assert_kernel_only certified_output
assert_kernel_only certified_six
#print axioms certified_six

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
