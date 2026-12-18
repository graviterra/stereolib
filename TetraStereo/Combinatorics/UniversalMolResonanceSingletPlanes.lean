import TetraStereo.Combinatorics.UniversalMolResonanceSingletBasis
import TetraStereo.Combinatorics.UniversalMolResonanceSingletWitness

/-!
# When can the energy in equation (24) belong to a singlet?

Use the Hamiltonian (1) of arXiv:2011.12266v1 with S = σ/2. No printed
eigenvector is assumed. Restrict the eigenvalue equation to five free
coordinates of a singlet. Two constant changes of coordinates turn
these five residuals into products of linear forms. The four resulting
planes are exact, including intersections, for arbitrary uniform field.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron

open SingletBasis

private theorem expand24 (x y z B : ℝ) (v : Config → ℝ) (s : Config) :
    actionR x y z B v s =
    (([x,x,x,x,y,y,z,z,z,z,z,z].zip (model.map (swapAt s))).map
      (fun p => p.1 * (2 * v p.2 - v s))).sum / 4 - B * (twiceMz s : ℝ) * v s / 2 := by
  rfl

set_option maxHeartbeats 5500000 in
/-- The rows of the inverse output transformation isolate the five factors.
The input amplitudes are in the order 101010, 101100, 110010, 110100, 111000.
Denominators in each coordinate have been cleared. -/
theorem factors24 (x y z B : ℝ) (v : Config → ℝ) (up : ∀ s, ladder true v s = 0)
    (eig : ∀ s, actionR x y z B v s = (-3*y/2 - z/2) * v s) :
    z * (-v s14 + v s15 + v s17 + 2*v s18 + 3*v s19) = 0 ∧
    (x-y) * (-3*v s15 - 3*v s18 - 2*v s19) = 0 ∧
    (x-y) * (v s14 + v s17 + v s18 + v s19) = 0 ∧
    (x-y+z) * (-v s14 - v s15 - v s17 - v s19) = 0 ∧
    (x+2*y-3*z) * v s19 = 0 := by
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r16⟩ := SingletBasis.coordinates v up
  have h0 := eig s14
  rw [expand24, show twiceMz s14 = 0 by decide +kernel,
    show model.map (swapAt s14) = [s8,s14,s15,s14,s17,s13,s14,s1,s14,s14,s12,s14] by decide +kernel] at h0
  have h1 := eig s15
  rw [expand24, show twiceMz s15 = 0 by decide +kernel,
    show model.map (swapAt s15) = [s9,s15,s14,s13,s18,s15,s3,s2,s19,s15,s15,s12] by decide +kernel] at h1
  have h2 := eig s17
  rw [expand24, show twiceMz s17 = 0 by decide +kernel,
    show model.map (swapAt s17) = [s17,s8,s18,s17,s14,s16,s17,s4,s12,s10,s17,s19] by decide +kernel] at h2
  have h3 := eig s18
  rw [expand24, show twiceMz s18 = 0 by decide +kernel,
    show model.map (swapAt s18) = [s18,s9,s17,s16,s15,s18,s6,s5,s18,s11,s19,s18] by decide +kernel] at h3
  have h4 := eig s19
  rw [expand24, show twiceMz s19 = 0 by decide +kernel,
    show model.map (swapAt s19) = [s19,s19,s19,s19,s19,s19,s8,s7,s15,s13,s18,s17] by decide +kernel] at h4
  simp only [List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Int.cast_zero,mul_zero,zero_mul,zero_div,sub_zero,add_zero,
    r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r16] at h0 h1 h2 h3 h4
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination -2*h0 - h1 + 2*h2 + h3
  · linear_combination h0 + 2*h1 - h2 + h3 + h4
  · linear_combination -h0 - h2 - h3 - h4
  · linear_combination h0 + h1 + h2 + h4
  · linear_combination h0 + (1/2)*h1 - h2 - (1/2)*h3 + h4

/-- An energy-only test independent of any proposed ket and of B. -/
theorem energy24_iff (x y z B : ℝ) :
    At24 x y z B ↔ z = 0 ∨ x = y ∨ x - y + z = 0 ∨ x + 2*y - 3*z = 0 := by
  refine ⟨?_, witness24 x y z B⟩
  rintro ⟨v,nz,off,up,_,eig⟩
  by_contra! bad
  obtain ⟨hz,hxy,hd,he⟩ := bad
  obtain ⟨a,b,c,d,e⟩ := factors24 x y z B v up eig
  have f := (mul_eq_zero.mp a).resolve_left hz
  have g := (mul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr hxy)
  have h := (mul_eq_zero.mp c).resolve_left (sub_ne_zero.mpr hxy)
  have i := (mul_eq_zero.mp d).resolve_left hd
  have j := (mul_eq_zero.mp e).resolve_left he
  have a14 : v s14 = 0 := by linarith only [f,g,h,i,j]
  have a15 : v s15 = 0 := by linarith only [f,g,h,i,j]
  have a17 : v s17 = 0 := by linarith only [f,g,h,i,j]
  have a18 : v s18 = 0 := by linarith only [f,g,h,i,j]
  apply nz
  funext s
  by_cases m : twiceMz s = 0
  · obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r16⟩ := SingletBasis.coordinates v up
    rcases SingletBasis.exhaustive s m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r16,
      a14,a15,a17,a18,j,zero_add,sub_zero,neg_zero,Pi.zero_apply]
  exact off s m

/-- The parameter ratios in Figure 2(b) and (d), with J₁ taken as the unit. -/
theorem figure2 (B : ℝ) :
    ¬ At24 1 (1/2) (3/10) B ∧ ¬ At24 1 (1/2) 2 B := by
  norm_num [energy24_iff]

/-- At Figure 2(d) the known singlet already has strictly lower energy. -/
theorem lower22 (B : ℝ) :
    (∀ s, field (couplings 1 (1/2) 2) B D s = (-17/4 : ℝ) * D s) ∧
    (-17/4 : ℝ) < -3*(1/2)/2 - 2/2 := by
  constructor
  · intro s
    rw [energy22]
    ring
  norm_num

assert_kernel_only factors24
assert_kernel_only energy24_iff
assert_kernel_only figure2
assert_kernel_only lower22

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
