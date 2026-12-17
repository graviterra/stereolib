import TetraStereo.Combinatorics.UniversalMolResonanceTriple

/-!
# Equal pair overlaps, different common support

Right and left labels are 0,1,2,3. Both experiments keep the same
first contributor and the same reference event. Only the second
contributor changes. The graph here is a formal pairing system.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Triple
open Equiv

abbrev Four := Perm (Fin 4)
def base : Four := 1
def ref : Four := (swap 0 1).trans (swap 0 2)
def back : Four := ref.symm
def across : Four := (swap 0 1).trans (swap 0 3)

set_option maxHeartbeats 3000000 in
theorem control : panelCounts base ref back = (4,4,4,4) := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem shifted : panelCounts base ref across = (4,4,4,2) := by decide +kernel

def PairTable (R : Four) :=
  overlap base ref = 1/4 ∧ overlap base R = 1/4 ∧ overlap ref R = 1/4

theorem profile (R : Four) (n : ℕ) (h : panelCounts base ref R = (4,4,4,n)) :
    PairTable R ∧ joint base ref R = (n:ℝ)/16 := by
  simp only [panelCounts,Prod.mk.injEq] at h
  unfold PairTable
  rw [pair_entry,pair_entry,pair_entry]
  norm_num [joint,h.1,h.2.1,h.2.2.1,h.2.2.2,Fintype.card_fun]

theorem distinct :
    PairTable back ∧ PairTable across ∧
    probe base ref back = 2/5 ∧ probe base ref across = 3/10 := by
  obtain ⟨a,b⟩ := profile _ _ control
  obtain ⟨u,v⟩ := profile _ _ shifted
  refine ⟨a,u,?_⟩
  rw [probe_eq,probe_eq,b,v,a.1,a.2.1,u.2.1]
  norm_num

assert_kernel_only control
assert_kernel_only shifted
assert_kernel_only profile
assert_kernel_only distinct
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Triple
