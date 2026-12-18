import TetraStereo.Combinatorics.FourLawUBasis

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
variable {S : Finset (ZMod n)} {b : Word n} {A : Table (Index n)} {c : ℝ}

theorem bridge (h : Models x S b A c) (v : Index n → ℝ) :
    form A v = c * ∑ z ∈ blocks x, reward S b (eval v) z := by
  unfold Models at h
  let g := fun i z => v i * mono (letters i) z
  let w := fun z => 2 - ((diff S b z).card : ℝ)
  have e (i) : v i * row A i v =
      ∑ z ∈ blocks x, c * (g i z * eval v z * w z) := by
    simp only [row,h,mul_sum,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => by
      simp only [eval,mul_sum,sum_mul]
      exact sum_congr rfl fun j _ => by unfold g w;ring
  unfold form
  simp_rw [e]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun z _ => by simp only [← mul_sum,← sum_mul,reward,sq];rfl

theorem decision (h : Models x S b A c) (pos : 0 < c) :
    hasPositive A ↔ pass x S b := by
  constructor
  · rintro ⟨v,hv⟩
    rw [bridge h] at hv
    exact ⟨_,eval_cost v,pos_of_mul_pos_right hv pos.le⟩
  rintro ⟨f,o,a⟩
  obtain ⟨v,rfl⟩ := coeffs o
  exact ⟨v,by rw [bridge h];exact mul_pos pos a⟩

variable {I V : Type} [DecidableEq I]

def cache (L : List I) (f : I → V) : I → V :=
  L.foldr (fun i g => let a := f i; fun j => if j = i then a else g j) f

theorem cached (L : List I) (f : I → V) : cache L f = f := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    funext j
    change (if j = i then f i else cache L f j) = f j
    rw [ih]
    split <;> simp_all

def store (L : List I) (A : Table I) : Table I :=
  cache L fun i => cache L (A i)

theorem stored (L : List I) (A : Table I) : store L A = A := by
  simp [store,cached]

def decidePass (L : List (Index n)) (A : Table (Index n)) :=
  sweep (store L) L (store L A)

theorem tested (L : List (Index n)) (all : ∀ i, i ∈ L)
    (h : Models x S b A c) (pos : 0 < c) :
    decidePass L A = true ↔ pass x S b := by
  rw [decidePass,stored,sweep_iff _ (stored L) _ (models_symm h)
    (fun i g => (g (all i)).elim),decision h pos]

assert_kernel_only tested

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
