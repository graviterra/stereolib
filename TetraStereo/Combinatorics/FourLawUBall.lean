import TetraStereo.Combinatorics.FourLawUPrefix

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

variable {S : Finset (ZMod n)} {b z : Word n}

def toggle (S : Finset (ZMod n)) (p : Word n × Option (ZMod n)) : Word n :=
  clip S (fun i => if p.2 = some i then !(p.1 i) else p.1 i)

omit [NeZero n] in
theorem ball (h : clip S b = b) (e : (diff S b z).card ≤ 1) :
    ∃ j, toggle S (z,j) = b := by
  by_cases a : diff S b z = ∅
  · refine ⟨none,?_⟩
    have c : clip S z = clip S b := by
      funext i
      by_cases g : i ∈ S
      · have eq : b i = z i := by
          by_contra ne
          have m : i ∈ diff S b z := mem_filter.mpr ⟨g,ne⟩
          simp [a] at m
        simp [clip,eq]
      simp [clip,g]
    simpa [toggle] using c.trans h
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr a)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (diff S b z).card = 1 by omega)
  refine ⟨some j,?_⟩
  funext i
  conv_rhs => rw [← h]
  by_cases u : i ∈ S
  · have iff : b i ≠ z i ↔ i = j := by
      simpa [diff,u] using (show i ∈ diff S b z ↔ i ∈ ({j} : Finset _) by rw [hj])
    by_cases v : i = j
    · have w := iff.mpr v
      simp only [toggle,clip,if_pos u,Option.some.injEq,if_pos v.symm]
      revert w
      cases b i <;> cases z i <;> decide
    have w := not_not.mp (mt iff.mp v)
    simp [toggle,clip,u,Ne.symm v,w]
  simp [toggle,clip,u]

def cloud (x : Word n) (S : Finset (ZMod n)) :=
  ((blocks x) ×ˢ (univ : Finset (Option (ZMod n)))).image (toggle S)

theorem covered (h : clip S b = b) (a : pass x S b) : b ∈ cloud x S := by
  obtain ⟨z,hz,e⟩ := close a
  obtain ⟨j,hj⟩ := ball h e
  exact mem_image.mpr ⟨(z,j),mem_product.mpr ⟨hz,mem_univ _⟩,hj⟩

theorem cloud_bound (x : Word n) (S : Finset (ZMod n)) :
    (cloud x S).card ≤ (blocks x).card * (n+1) := by
  apply card_image_le.trans
  simp [ZMod.card]

assert_kernel_only covered

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
