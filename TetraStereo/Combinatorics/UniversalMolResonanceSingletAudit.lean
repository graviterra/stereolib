import TetraStereo.Combinatorics.UniversalMolResonanceExchange

/-!
# A local test of a displayed six-spin ket

J. Torrico and J. A. Plascak, arXiv:2011.12266v1, page 4, equations
(22) and (23). The ordering is 1A 2A 3A 1B 2B 3B. Here true means +.
The common scalar 1/(2√3) is omitted. Only the support is needed,
independently of bracket placement. The transcription is a human input.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron

def flip (s : Config) (i : Site) : Config :=
  fun j => if j = i then !(s j) else s j

/-- Coefficient of the total raising (up=true) or lowering operator. -/
def ladder {R : Type*} [AddCommMonoid R] (up : Bool) (v : Config → R) (s : Config) : R :=
  ((List.finRange 6).map fun i => if s i = up then v (flip s i) else 0).sum

def twiceMz (s : Config) : ℤ := 2 * (n s 0 3 + n s 1 4 + n s 2 5) - 6

set_option maxHeartbeats 3500000 in
theorem singlet : ∀ s, ladder true D s = 0 ∧ ladder false D s = 0 ∧ twiceMz s * D s = 0 := by
  decide +kernel

/-- The twelve strings, two per line in the order of the preprint. -/
def display23 : List Config :=
  [![true,true,false,true,false,false], ![true,false,true,true,false,false],
   ![true,false,false,true,true,false], ![false,true,true,true,false,false],
   ![false,true,false,true,true,false], ![false,false,true,true,true,false],
   ![true,true,false,false,true,false], ![true,false,true,false,true,false],
   ![true,false,false,true,false,true], ![false,true,true,false,true,false],
   ![false,true,false,true,false,true], ![false,false,true,false,true,true]]

def row : Config := ![true,true,false,false,true,true]

theorem transcript : display23.Nodup ∧
    (∀ i : Site, flip row i ∈ display23 ↔ i = 5) := by decide +kernel

/-- Only ++−;−+− can raise to ++−;−++. This rules out any signs,
phases or magnitudes keeping exactly that support, even over ℂ. -/
theorem display_not_singlet {R : Type*} [AddCommMonoid R]
    (v : Config → R) (h : ∀ s, v s ≠ 0 ↔ s ∈ display23) :
    ladder true v row ≠ 0 := by
  have only (i : Site) : v (flip row i) ≠ 0 ↔ i = 5 :=
    (h _).trans (transcript.2 i)
  have zero (i : Site) (ne : i ≠ 5) : v (flip row i) = 0 :=
    not_not.mp (mt (only i).mp ne)
  change v (flip row 0) + (v (flip row 1) + (0 + (0 +
    (v (flip row 4) + (v (flip row 5) + 0))))) ≠ 0
  rw [zero 0 (by decide),zero 1 (by decide),zero 4 (by decide)]
  simpa only [zero_add,add_zero] using (only 5).mpr rfl

noncomputable section

/-- Uniform field along z, in energy units. -/
def field (J : Weight) (B : ℝ) (v : Config → ℤ) (s : Config) :=
  exchange J v s - B * (twiceMz s * v s : ℤ) / 2

theorem energy22 (x y z B : ℝ) (s : Config) :
    field (couplings x y z) B D s = (-x - y/2 - 3*z/2) * D s := by
  rw [field,(singlet s).2.2,molecular x y z s]
  simp

theorem exampleEnergy (B : ℝ) (s : Config) :
    field (couplings 65 7 (3/10)) B D s = (-1379 / 20) * D s := by
  rw [energy22]
  ring

assert_kernel_only singlet
assert_kernel_only transcript
assert_kernel_only display_not_singlet
assert_kernel_only energy22
assert_kernel_only exampleEnergy
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
