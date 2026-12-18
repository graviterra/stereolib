import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteLastNear

/-! # Final axes after a second-neighbor pair and one middle spin -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem Aligned.last21 (e : Aligned s₂ {s₀,s₂,s₁} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin21 (by decide)
  have p := e.eqs.last (T := {s₃}) (by decide)
  have q := e.eqs.last (T := {s₄}) (by decide)
  have t := e.eqs.last (T := {s₃,s₄}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₃) (e.live s₄)
    (a := 2) (b := x + 1) (c := 2) (d := 2)
    (k := 1 - x) (l := -2) (m := 2) (n := 1 - x)
    (by rw [s₃]; linarith only [p])
    (by rw [s₄]; linarith only [q])
    (by rw [s₃,s₄]; linarith only [t])
  apply impossible_linear (b := 1) (c := 0) dx _ (by norm_num)
  linear_combination z - (-1) * dx

theorem Aligned.last23 (e : Aligned s₂ {s₀,s₂,s₃} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin23 (by decide)
  have p := e.eqs.last (T := {s₁}) (by decide)
  have q := e.eqs.last (T := {s₄}) (by decide)
  have t := e.eqs.last (T := {s₁,s₄}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₁) (e.live s₄)
    (a := 1) (b := 2*x + 1) (c := 3*x + 2) (d := 4*x + 2)
    (k := 2*x + 2) (l := 6*x + 2) (m := 3*x + 2) (n := 4*x + 2)
    (by rw [s₁]; linarith only [p])
    (by rw [s₄]; linarith only [q])
    (by rw [s₁,s₄]; linarith only [t])
  apply impossible_linear (b := -22/5) (c := -10) dx _ (by norm_num)
  linear_combination z - (-4*x - 22/5) * dx

theorem Aligned.last24 (e : Aligned s₂ {s₀,s₂,s₄} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin24 (by decide)
  have p := e.eqs.last (T := {s₁}) (by decide)
  have q := e.eqs.last (T := {s₃}) (by decide)
  have t := e.eqs.last (T := {s₁,s₃}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₁) (e.live s₃)
    (a := 1) (b := 1) (c := 2 - 6*x) (d := 1 - 2*x)
    (k := 2 - 8*x) (l := 1) (m := 2 - 6*x) (n := 2 - 2*x)
    (by rw [s₁]; linarith only [p])
    (by rw [s₃]; linarith only [q])
    (by rw [s₁,s₃]; linarith only [t])
  apply impossible_linear (b := 4) (c := -12) dx _ (by norm_num)
  linear_combination z - (2) * dx

theorem Aligned.last25 (e : Aligned s₂ {s₀,s₂,s₅} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin25 (by decide)
  have p := e.eqs.last (T := {s₁}) (by decide)
  have q := e.eqs.last (T := {s₃}) (by decide)
  have t := e.eqs.last (T := {s₁,s₃}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₁) (e.live s₃)
    (a := 1 - 2*x) (b := 1) (c := 2 - 6*x) (d := 1 - 2*x)
    (k := 2 - 6*x) (l := 1 - 2*x) (m := 2 - 6*x) (n := 2 - 2*x)
    (by rw [s₁]; linarith only [p])
    (by rw [s₃]; linarith only [q])
    (by rw [s₁,s₃]; linarith only [t])
  apply impossible_linear (b := 22/5) (c := -10) dx _ (by norm_num)
  linear_combination z - (12/5) * dx

assert_kernel_only Aligned.last25

end
end TetraStereo.Clar.Affinity.Route
