import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteLastSecond

/-! # Final axes after a diametral pair and one middle spin -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

theorem Aligned.last31 (e : Aligned s₃ {s₀,s₃,s₁} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin31 (by decide)
  have p := e.eqs.last (T := {s₂}) (by decide)
  have q := e.eqs.last (T := {s₄}) (by decide)
  have t := e.eqs.last (T := {s₂,s₄}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₂) (e.live s₄)
    (a := 2 - 4*x) (b := 1 - x) (c := 2 - 2*x) (d := 1 - 2*x)
    (k := 2 - 6*x) (l := 2 - 4*x) (m := 2 - 2*x) (n := 2 - 3*x)
    (by rw [s₂]; linarith only [p])
    (by rw [s₄]; linarith only [q])
    (by rw [s₂,s₄]; linarith only [t])
  apply impossible_linear (b := 32/5) (c := -72/5) dx _ (by norm_num)
  linear_combination z - (22/5 - 12*x/5) * dx

theorem Aligned.last32 (e : Aligned s₃ {s₀,s₃,s₂} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin32 (by decide)
  have p := e.eqs.last (T := {s₁}) (by decide)
  have q := e.eqs.last (T := {s₄}) (by decide)
  have t := e.eqs.last (T := {s₁,s₄}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₁) (e.live s₄)
    (a := x + 1) (b := 4*x + 2) (c := 2*x + 2) (d := 2*x + 1)
    (k := 2*x + 2) (l := 3*x + 2) (m := 6*x + 2) (n := 4*x + 2)
    (by rw [s₁]; linarith only [p])
    (by rw [s₄]; linarith only [q])
    (by rw [s₁,s₄]; linarith only [t])
  apply impossible_linear (b := -32/5) (c := -72/5) dx _ (by norm_num)
  linear_combination z - (-12*x/5 - 22/5) * dx

theorem Aligned.last34 (e : Aligned s₃ {s₀,s₃,s₄} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin34 (by decide)
  have p := e.eqs.last (T := {s₁}) (by decide)
  have q := e.eqs.last (T := {s₂}) (by decide)
  have t := e.eqs.last (T := {s₁,s₂}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₁) (e.live s₂)
    (a := 2*x + 1) (b := 2*x + 2) (c := 2*x + 2) (d := 2*x + 1)
    (k := 1) (l := 2*x + 1) (m := -2*x - 2) (n := 1)
    (by rw [s₁]; linarith only [p])
    (by rw [s₂]; linarith only [q])
    (by rw [s₁,s₂]; linarith only [t])
  apply impossible_linear (b := 14/5) (c := 6) dx _ (by norm_num)
  linear_combination z - (4/5) * dx

theorem Aligned.last35 (e : Aligned s₃ {s₀,s₃,s₅} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin35 (by decide)
  have p := e.eqs.last (T := {s₁}) (by decide)
  have q := e.eqs.last (T := {s₂}) (by decide)
  have t := e.eqs.last (T := {s₁,s₂}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₁) (e.live s₂)
    (a := 1 - 2*x) (b := 2 - 2*x) (c := 2 - 2*x) (d := 1 - 2*x)
    (k := 1) (l := 1 - 2*x) (m := 2*x - 2) (n := 1)
    (by rw [s₁]; linarith only [p])
    (by rw [s₂]; linarith only [q])
    (by rw [s₁,s₂]; linarith only [t])
  apply impossible_linear (b := 14/5) (c := -6) dx _ (by norm_num)
  linear_combination z - (4/5) * dx

assert_kernel_only Aligned.last35

end
end TetraStereo.Clar.Affinity.Route
