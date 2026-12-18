import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteOpposite

/-! # No middle pair after adjacent first sites -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem Aligned.exclude123 (e : Aligned s₁ B u)
    (a : s₂ ∈ B) (b : s₃ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin12 a
  obtain ⟨y,dy,vy'⟩ := e.pin13 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude124 (e : Aligned s₁ B u)
    (a : s₂ ∈ B) (b : s₄ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin12 a
  obtain ⟨y,dy,vy'⟩ := e.pin14 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude125 (e : Aligned s₁ B u)
    (a : s₂ ∈ B) (b : s₅ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin12 a
  obtain ⟨y,dy,vy'⟩ := e.pin15 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude134 (e : Aligned s₁ B u)
    (a : s₃ ∈ B) (b : s₄ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin13 a
  obtain ⟨y,dy,vy'⟩ := e.pin14 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude135 (e : Aligned s₁ B u)
    (a : s₃ ∈ B) (b : s₅ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin13 a
  obtain ⟨y,dy,vy'⟩ := e.pin15 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude145 (e : Aligned s₁ B u)
    (a : s₄ ∈ B) (b : s₅ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin14 a
  obtain ⟨y,dy,vy'⟩ := e.pin15 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

assert_kernel_only Aligned.exclude145

end
end TetraStereo.Clar.Affinity.Route
