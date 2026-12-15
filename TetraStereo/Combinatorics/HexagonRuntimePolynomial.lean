import TetraStereo.Combinatorics.HexagonRuntimeRun

/-!
# Explicit polynomials for the metered decision bounds

These identities disclose the degree and coefficients in the arithmetic
RAM model. The unrestricted setup bound includes dense input graphs.
The label-list length m need not equal the vertex count n.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime

theorem setup_polynomial (n m : ℕ) :
    setupCost n m =
      let L := m^9 + m^8
      (10*m^9 + 16*m^8 + 16*m^7 + 23*m^6 + 8*m^5 + 8*m^4 + 8*m^3 + 8*m^2 + 6*m + 9) +
      (144*L^2*n^2 + 316*L^2*n + 12*L*n^2 + 30*L*n + 8*L + 3) +
      (2*n^5 + 6*n^4 + 2*n^3 + 2*n^2 + 4*n + 3) + 3 := by
  have hw : (walkBudget m).work =
      10*m^9 + 16*m^8 + 16*m^7 + 23*m^6 + 8*m^5 + 8*m^4 + 8*m^3 + 8*m^2 + 6*m + 9 := by
    simp only [walkBudget,start,Budget.scan,Budget.branch,Budget.plus,loop]
    ring
  have hs (L : ℕ) : searchCost n L =
      144*L^2*n^2 + 316*L^2*n + 12*L*n^2 + 30*L*n + 8*L + 3 := by
    unfold searchCost growthCost spanCost queryCost indexSize loop
    ring
  have hg : girthCost n = 2*n^5 + 6*n^4 + 2*n^3 + 2*n^2 + 4*n + 3 := by
    unfold girthCost loop
    ring
  rw [setupCost,discovery,hw,walk_size,hs,hg]
  ring

theorem overhead_polynomial (n h : ℕ) :
    overhead n h = 8*n^4 + 34*n^3 + 54*n^2 + 70*n + 74 := by
  simp only [overhead,bareWork,ringCost,wordCost,branchCost,pinCost,candidateCost,
    thirdCost,loop,zero_mul]
  ring

theorem perWord_polynomial (n h : ℕ) :
    perWord n h = 4*h + 4*n^4 + 8*n^3 + 22*n^2 + 50*n + 68 := by
  simp only [perWord,checkCost,placeCost,lookupCost,acceptCost,validCost,loop]
  ring

theorem cap_polynomial (n h : ℕ) :
    capCost n h = 4*h + 8*n^7 + 24*n^6 + 20*n^4 + 34*n^3 + 26*n^2 + 34*n + 35 := by
  simp only [capCost,capWork,placeCost,thirdCost,acceptCost,validCost,contactCost,
    openCost,loop]
  ring

assert_kernel_only setup_polynomial
assert_kernel_only overhead_polynomial
assert_kernel_only perWord_polynomial
assert_kernel_only cap_polynomial

end TetraStereo.Combinatorics.HexagonCage.Runtime
