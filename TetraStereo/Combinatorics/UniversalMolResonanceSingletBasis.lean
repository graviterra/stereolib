import TetraStereo.Combinatorics.UniversalMolResonanceSingletAudit

/-!
# Five amplitudes determine the zero-magnetization part of a six-spin singlet

The words with three up spins are numbered in lexicographic order.
Each word with four up spins gives one equation for the raising operator.
Reducing these fifteen equations leaves the amplitudes numbered
14, 15, 17, 18 and 19 free. No assumptions on the Hamiltonian are used.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.SingletBasis

def s0 : Config := ![false,false,false,true,true,true]
def s1 : Config := ![false,false,true,false,true,true]
def s2 : Config := ![false,false,true,true,false,true]
def s3 : Config := ![false,false,true,true,true,false]
def s4 : Config := ![false,true,false,false,true,true]
def s5 : Config := ![false,true,false,true,false,true]
def s6 : Config := ![false,true,false,true,true,false]
def s7 : Config := ![false,true,true,false,false,true]
def s8 : Config := ![false,true,true,false,true,false]
def s9 : Config := ![false,true,true,true,false,false]
def s10 : Config := ![true,false,false,false,true,true]
def s11 : Config := ![true,false,false,true,false,true]
def s12 : Config := ![true,false,false,true,true,false]
def s13 : Config := ![true,false,true,false,false,true]
def s14 : Config := ![true,false,true,false,true,false]
def s15 : Config := ![true,false,true,true,false,false]
def s16 : Config := ![true,true,false,false,false,true]
def s17 : Config := ![true,true,false,false,true,false]
def s18 : Config := ![true,true,false,true,false,false]
def s19 : Config := ![true,true,true,false,false,false]

set_option maxHeartbeats 3500000 in
theorem exhaustive : ∀ s : Config, twiceMz s = 0 →
    s = s0 ∨ s = s1 ∨ s = s2 ∨ s = s3 ∨ s = s4 ∨
    s = s5 ∨ s = s6 ∨ s = s7 ∨ s = s8 ∨ s = s9 ∨
    s = s10 ∨ s = s11 ∨ s = s12 ∨ s = s13 ∨ s = s14 ∨
    s = s15 ∨ s = s16 ∨ s = s17 ∨ s = s18 ∨ s = s19 := by
  decide +kernel

private def inputs (s : Config) : List Config :=
  ((List.finRange 6).filter (fun i => s i)).map (flip s)

private theorem rows :
    inputs ![false,false,true,true,true,true] = [s0,s1,s2,s3] ∧
    inputs ![false,true,false,true,true,true] = [s0,s4,s5,s6] ∧
    inputs ![false,true,true,false,true,true] = [s1,s4,s7,s8] ∧
    inputs ![false,true,true,true,false,true] = [s2,s5,s7,s9] ∧
    inputs ![false,true,true,true,true,false] = [s3,s6,s8,s9] ∧
    inputs ![true,false,false,true,true,true] = [s0,s10,s11,s12] ∧
    inputs ![true,false,true,false,true,true] = [s1,s10,s13,s14] ∧
    inputs ![true,false,true,true,false,true] = [s2,s11,s13,s15] ∧
    inputs ![true,false,true,true,true,false] = [s3,s12,s14,s15] ∧
    inputs ![true,true,false,false,true,true] = [s4,s10,s16,s17] ∧
    inputs ![true,true,false,true,false,true] = [s5,s11,s16,s18] ∧
    inputs ![true,true,false,true,true,false] = [s6,s12,s17,s18] ∧
    inputs ![true,true,true,false,false,true] = [s7,s13,s16,s19] ∧
    inputs ![true,true,true,false,true,false] = [s8,s14,s17,s19] ∧
    inputs ![true,true,true,true,false,false] = [s9,s15,s18,s19] := by
  decide +kernel

private theorem raised (v : Config → ℝ) (s : Config) :
    ((inputs s).map v).sum = ladder true v s := by
  unfold inputs ladder
  induction List.finRange 6 with
  | nil => rfl
  | cons i l ih => cases h : s i <;> simp [h] at ih ⊢ <;> exact ih

set_option maxHeartbeats 4000000 in
theorem coordinates (v : Config → ℝ) (up : ∀ s, ladder true v s = 0) :
    v s0 = -v s19 ∧
    v s1 = -v s18 ∧
    v s2 = -v s17 ∧
    v s3 = v s17 + v s18 + v s19 ∧
    v s4 = -v s15 ∧
    v s5 = -v s14 ∧
    v s6 = v s14 + v s15 + v s19 ∧
    v s7 = v s14 + v s15 + v s17 + v s18 + v s19 ∧
    v s8 = -v s14 - v s17 - v s19 ∧
    v s9 = -v s15 - v s18 - v s19 ∧
    v s10 = v s15 + v s18 + v s19 ∧
    v s11 = v s14 + v s17 + v s19 ∧
    v s12 = -v s14 - v s15 - v s17 - v s18 - v s19 ∧
    v s13 = -v s14 - v s15 - v s19 ∧
    v s16 = -v s17 - v s18 - v s19 := by
  have test {s : Config} {l : List Config} (h : inputs s = l) : (l.map v).sum = 0 := by
    rw [← h,raised,up]
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14⟩ := rows
  have h0 := test r0
  have h1 := test r1
  have h2 := test r2
  have h3 := test r3
  have h4 := test r4
  have h5 := test r5
  have h6 := test r6
  have h7 := test r7
  have h8 := test r8
  have h9 := test r9
  have h10 := test r10
  have h11 := test r11
  have h12 := test r12
  have h13 := test r13
  have h14 := test r14
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

assert_kernel_only exhaustive
assert_kernel_only coordinates

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.SingletBasis
