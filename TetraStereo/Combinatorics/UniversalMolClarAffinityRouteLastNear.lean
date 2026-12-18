import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteDiameter

/-! # Final axes after an adjacent pair and one more spin -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem Aligned.last12 (e : Aligned s₁ {s₀,s₁,s₂} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin12 (by decide)
  have p := e.eqs.last (T := {s₃}) (by decide)
  have q := e.eqs.last (T := {s₄}) (by decide)
  have t := e.eqs.last (T := {s₃,s₄}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₃) (e.live s₄)
    (a := 3*x + 2) (b := 4*x + 2) (c := 2*x + 2) (d := 6*x + 2)
    (k := 1) (l := -6*x - 2) (m := 6*x + 2) (n := 1)
    (by rw [s₃]; linarith only [p])
    (by rw [s₄]; linarith only [q])
    (by rw [s₃,s₄]; linarith only [t])
  apply impossible_linear (b := 14/5) (c := 6) dx _ (by norm_num)
  linear_combination z - (-12*x - 26/5) * dx

theorem Aligned.last13 (e : Aligned s₁ {s₀,s₁,s₃} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin13 (by decide)
  have p := e.eqs.last (T := {s₂}) (by decide)
  have q := e.eqs.last (T := {s₄}) (by decide)
  have t := e.eqs.last (T := {s₂,s₄}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₂) (e.live s₄)
    (a := 2 - 6*x) (b := 1 - 2*x) (c := 2*x + 2) (d := 6*x + 2)
    (k := 2 - 8*x) (l := -2) (m := 2*x + 2) (n := 6*x + 2)
    (by rw [s₂]; linarith only [p])
    (by rw [s₄]; linarith only [q])
    (by rw [s₂,s₄]; linarith only [t])
  apply impossible_linear (b := 2) (c := -4) dx _ (by norm_num)
  linear_combination z - (12*x - 6) * dx

theorem Aligned.last14 (e : Aligned s₁ {s₀,s₁,s₄} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin14 (by decide)
  have p := e.eqs.last (T := {s₂}) (by decide)
  have q := e.eqs.last (T := {s₃}) (by decide)
  have t := e.eqs.last (T := {s₂,s₃}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₂) (e.live s₃)
    (a := 2 - 8*x) (b := 1) (c := 2 - 6*x) (d := 2 - 2*x)
    (k := 1) (l := 8*x - 2) (m := 2 - 6*x) (n := 1 - 2*x)
    (by rw [s₂]; linarith only [p])
    (by rw [s₃]; linarith only [q])
    (by rw [s₂,s₃]; linarith only [t])
  apply impossible_linear (b := 2) (c := -2) dx _ (by norm_num)
  linear_combination z

theorem Aligned.last15 (e : Aligned s₁ {s₀,s₁,s₅} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin15 (by decide)
  have p := e.eqs.last (T := {s₂}) (by decide)
  have q := e.eqs.last (T := {s₃}) (by decide)
  have t := e.eqs.last (T := {s₂,s₃}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₂) (e.live s₃)
    (a := 2 - 6*x) (b := 1) (c := 2 - 6*x) (d := 2 - 2*x)
    (k := 1 - 2*x) (l := 6*x - 2) (m := 2 - 6*x) (n := 1 - 2*x)
    (by rw [s₂]; linarith only [p])
    (by rw [s₃]; linarith only [q])
    (by rw [s₂,s₃]; linarith only [t])
  apply impossible_linear (b := 14/5) (c := -6) dx _ (by norm_num)
  linear_combination z - (4/5) * dx

assert_kernel_only Aligned.last15

end
end TetraStereo.Clar.Affinity.Route
