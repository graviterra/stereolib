import TetraStereo.Combinatorics.UniversalOrbit

/-! # All twelve starting pairs in the fourteen-step computation -/
namespace TetraStereo.Combinatorics.Universal.Diamond

set_option maxHeartbeats 8000000
private theorem part02 : Valid 0 2 := by decide +kernel
private theorem part03 : Valid 0 3 := by decide +kernel
private theorem part10 : Valid 1 0 := by decide +kernel
private theorem part12 : Valid 1 2 := by decide +kernel
private theorem part13 : Valid 1 3 := by decide +kernel
private theorem part20 : Valid 2 0 := by decide +kernel
private theorem part21 : Valid 2 1 := by decide +kernel
private theorem part23 : Valid 2 3 := by decide +kernel
private theorem part30 : Valid 3 0 := by decide +kernel
private theorem part31 : Valid 3 1 := by decide +kernel
private theorem part32 : Valid 3 2 := by decide +kernel

theorem certificate (i j : Fin 4) (ne : i ≠ j) : Valid i j := by
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact part01
  · exact part02
  · exact part03
  · exact part10
  · exact (ne rfl).elim
  · exact part12
  · exact part13
  · exact part20
  · exact part21
  · exact (ne rfl).elim
  · exact part23
  · exact part30
  · exact part31
  · exact part32
  · exact (ne rfl).elim

assert_kernel_only certificate
end TetraStereo.Combinatorics.Universal.Diamond
