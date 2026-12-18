import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteSecond

/-! # A diametral prefix determines each real intermediate axis -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem Aligned.pin31 (e : Aligned s₃ B u) (t : s₁ ∈ B) :
    Pinned (u s₁) 1 2 := by
  have h := e.enters t (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,inner,vx,vy] at h
  apply e.pinning _ (by norm_num)
  rw [s₁]
  linarith only [h]

theorem Aligned.pin32 (e : Aligned s₃ B u) (t : s₂ ∈ B) :
    Pinned (u s₂) 2 1 := by
  have h := e.enters t (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,inner,vx,vy] at h
  apply e.pinning _ (by norm_num)
  rw [s₂]
  linarith only [h]

theorem Aligned.pin34 (e : Aligned s₃ B u) (t : s₄ ∈ B) :
    Pinned (u s₄) 2 1 := by
  have h := e.enters t (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,inner,vx,vy] at h
  apply e.pinning _ (by norm_num)
  rw [s₄]
  linarith only [h]

theorem Aligned.pin35 (e : Aligned s₃ B u) (t : s₅ ∈ B) :
    Pinned (u s₅) 1 2 := by
  have h := e.enters t (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,inner,vx,vy] at h
  apply e.pinning _ (by norm_num)
  rw [s₅]
  linarith only [h]

assert_kernel_only Aligned.pin35

end
end TetraStereo.Clar.Affinity.Route
