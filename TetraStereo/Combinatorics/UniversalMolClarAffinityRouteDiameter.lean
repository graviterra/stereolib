import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteParallel

/-! # No middle pair after opposite first sites -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem Aligned.exclude312 (e : Aligned s₃ B u)
    (a : s₁ ∈ B) (b : s₂ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin31 a
  obtain ⟨y,dy,vy'⟩ := e.pin32 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude314 (e : Aligned s₃ B u)
    (a : s₁ ∈ B) (b : s₄ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin31 a
  obtain ⟨y,dy,vy'⟩ := e.pin34 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude315 (e : Aligned s₃ B u)
    (a : s₁ ∈ B) (b : s₅ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin31 a
  obtain ⟨y,dy,vy'⟩ := e.pin35 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude324 (e : Aligned s₃ B u)
    (a : s₂ ∈ B) (b : s₄ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin32 a
  obtain ⟨y,dy,vy'⟩ := e.pin34 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude325 (e : Aligned s₃ B u)
    (a : s₂ ∈ B) (b : s₅ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin32 a
  obtain ⟨y,dy,vy'⟩ := e.pin35 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude345 (e : Aligned s₃ B u)
    (a : s₄ ∈ B) (b : s₅ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin34 a
  obtain ⟨y,dy,vy'⟩ := e.pin35 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

assert_kernel_only Aligned.exclude345

end
end TetraStereo.Clar.Affinity.Route
