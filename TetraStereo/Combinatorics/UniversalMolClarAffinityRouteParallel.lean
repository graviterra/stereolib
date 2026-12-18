import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteNeighbors

/-! # A unique possible middle pair after second-neighbor sites -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem Aligned.exclude213 (e : Aligned s₂ B u)
    (a : s₁ ∈ B) (b : s₃ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin21 a
  obtain ⟨y,dy,vy'⟩ := e.pin23 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude215 (e : Aligned s₂ B u)
    (a : s₁ ∈ B) (b : s₅ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin21 a
  obtain ⟨y,dy,vy'⟩ := e.pin25 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude234 (e : Aligned s₂ B u)
    (a : s₃ ∈ B) (b : s₄ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin23 a
  obtain ⟨y,dy,vy'⟩ := e.pin24 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude235 (e : Aligned s₂ B u)
    (a : s₃ ∈ B) (b : s₅ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin23 a
  obtain ⟨y,dy,vy'⟩ := e.pin25 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

theorem Aligned.exclude245 (e : Aligned s₂ B u)
    (a : s₄ ∈ B) (b : s₅ ∈ B) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin24 a
  obtain ⟨y,dy,vy'⟩ := e.pin25 b
  have h := e.together a b (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at h
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,quartic,inner,vx,vy,pin] at h
  exact (mul_ne_zero (no_zero dx) (no_zero dy)) (by linarith only [h])

assert_kernel_only Aligned.exclude245

end
end TetraStereo.Clar.Affinity.Route
