import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteLastOpposite

/-! # The unique admissible real middle pair still fails at the final two spins -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : Rays} {A B T : Mask} {i j : Site}

set_option maxHeartbeats 600000 in
theorem Aligned.last214 (e : Aligned s₂ {s₀,s₂,s₁,s₄} u) : False := by
  obtain ⟨x,dx,vx'⟩ := e.pin21 (by decide)
  obtain ⟨y,dy,vy'⟩ := e.pin24 (by decide)
  have p := e.eqs.last (T := {s₃}) (by decide)
  have q := e.eqs.last (T := {s₅}) (by decide)
  have t := e.eqs.last (T := {s₃,s₅}) (by decide)
  simp only [Batch.pure,D,value,slots,e.first,e.second,vx',vy'] at p q t
  simp [s₀,s₁,s₂,s₃,s₄,s₅,mark,add_mul,mul_add,half_add,half_one,half_single,
    half_pair,half_triple,half_four,half_five,half_six,sextic,quartic,inner,vx,vy,pin,e.plane] at p q t
  have z := residual (e.live s₃) (e.live s₅)
    (a := 2*x*y - 6*y + 2) (b := -2*x*y + x - 2*y + 1) (c := -2*x*y - x + 2*y + 1) (d := 2*x*y + 6*y + 2)
    (k := 2*x*y - 6*y + 2) (l := -2) (m := -4*x*y + 2) (n := 2*x*y + 6*y + 2)
    (by rw [s₃]; linarith only [p])
    (by rw [s₅]; linarith only [q])
    (by rw [s₃,s₅]; linarith only [t])
  apply impossible_linear (b := 1/2) (c := 0) dx _ (by norm_num)
  linear_combination z - (4*y^2 - 1) * dx - (-1/2) * dy

assert_kernel_only Aligned.last214

end
end TetraStereo.Clar.Affinity.Route
