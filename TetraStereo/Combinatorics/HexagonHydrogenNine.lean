import TetraStereo.Combinatorics.HexagonHydrogenWitness

/-!
# Nine carbons at the first threshold

Each row gives a carbon and four endpoints of unit rays. The caps
put hydrogens on the rays that have no carbon endpoint. Both lists
are checked, including all hydrogen contacts and one attaining pair.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

def singleMixed : Template := ⟨coreSites true false, coreBonds true false⟩

theorem singleMixed_exact :
    Exact singleMixed ∧ singleMixed.sites.length = 9 ∧ singleMixed.bonds.length = 10 :=
  ⟨check_spec _ (by decide +kernel), by decide +kernel⟩

def singleMixedRows : Rows :=
  [(K.X,![K.A,K.B,K.M,K.E]),
   (K.A,![K.X,K.U,K.W,(3,-3,0)]),
   (K.B,![K.X,K.I,K.Y,(-3,3,0)]),
   (K.U,![K.A,K.Ct,(3,-3,-5),K.P]),
   (K.Ct,![K.U,K.I,K.N,(0,0,-8)]),
   (K.I,![K.B,K.Ct,(-3,3,-5),K.Q]),
   (K.W,![K.A,K.Df,(6,3,6),K.K₁]),
   (K.Df,![K.W,K.Y,K.R,(9,9,6)]),
   (K.Y,![K.B,K.Df,(3,6,6),K.S])]

def singleMixedCaps : Caps :=
  [(K.X,K.M),(K.X,K.E),(K.A,(3,-3,0)),
   (K.B,(-3,3,0)),(K.U,(3,-3,-5)),(K.U,K.P),
   (K.Ct,K.N),(K.Ct,(0,0,-8)),(K.I,(-3,3,-5)),
   (K.I,K.Q),(K.W,(6,3,6)),(K.W,K.K₁),
   (K.Df,K.R),(K.Df,(9,9,6)),(K.Y,(3,6,6)),
   (K.Y,K.S)]

set_option maxHeartbeats 4000000 in
theorem singleMixed_certificate :
    singleMixedCaps.length = 16 ∧
    checkRows singleMixed singleMixedCaps singleMixedRows = true ∧
    checkCC singleMixed = true ∧ checkCH singleMixed singleMixedCaps = true ∧
    checkHH singleMixedCaps 914112 = true ∧ checkHit singleMixedCaps 914112 = true := by
  decide +kernel

theorem singleMixed_witness {a b c : V} (T : Tetra a b c) (O : V) :
    Witness (carbons O a b c singleMixed) (hydrogens O a b c singleMixedCaps)
      (914112/27) := by
  obtain ⟨hr,hc,hx,hy,hz⟩ := singleMixed_certificate.2
  simpa only [Int.cast_ofNat] using checked_witness T O singleMixed_exact.1 hr hc hx hy hz

assert_kernel_only singleMixed_certificate
assert_kernel_only singleMixed_witness

def singleReverse : Template := ⟨coreSites false true, coreBonds false true⟩

theorem singleReverse_exact :
    Exact singleReverse ∧ singleReverse.sites.length = 9 ∧ singleReverse.bonds.length = 10 :=
  ⟨check_spec _ (by decide +kernel), by decide +kernel⟩

def singleReverseRows : Rows :=
  [(K.X,![K.A,K.B,K.M,K.E]),
   (K.A,![K.X,K.U,K.W,(3,-3,0)]),
   (K.B,![K.X,K.I,K.Y,(-3,3,0)]),
   (K.U,![K.A,K.Cf,(0,-3,-6),(6,0,-3)]),
   (K.Cf,![K.U,K.I,(3,3,-6),K.R]),
   (K.I,![K.B,K.Cf,(-3,0,-6),(0,6,-3)]),
   (K.W,![K.A,K.Dt,(8,2,5),K.J]),
   (K.Dt,![K.W,K.Y,K.F,(8,8,8)]),
   (K.Y,![K.B,K.Dt,(2,8,5),(5,8,2)])]

def singleReverseCaps : Caps :=
  [(K.X,K.M),(K.X,K.E),(K.A,(3,-3,0)),
   (K.B,(-3,3,0)),(K.U,(0,-3,-6)),(K.U,(6,0,-3)),
   (K.Cf,(3,3,-6)),(K.Cf,K.R),(K.I,(-3,0,-6)),
   (K.I,(0,6,-3)),(K.W,(8,2,5)),(K.W,K.J),
   (K.Dt,K.F),(K.Dt,(8,8,8)),(K.Y,(2,8,5)),
   (K.Y,(5,8,2))]

set_option maxHeartbeats 4000000 in
theorem singleReverse_certificate :
    singleReverseCaps.length = 16 ∧
    checkRows singleReverse singleReverseCaps singleReverseRows = true ∧
    checkCC singleReverse = true ∧ checkCH singleReverse singleReverseCaps = true ∧
    checkHH singleReverseCaps 914112 = true ∧ checkHit singleReverseCaps 914112 = true := by
  decide +kernel

theorem singleReverse_witness {a b c : V} (T : Tetra a b c) (O : V) :
    Witness (carbons O a b c singleReverse) (hydrogens O a b c singleReverseCaps)
      (914112/27) := by
  obtain ⟨hr,hc,hx,hy,hz⟩ := singleReverse_certificate.2
  simpa only [Int.cast_ofNat] using checked_witness T O singleReverse_exact.1 hr hc hx hy hz

assert_kernel_only singleReverse_certificate
assert_kernel_only singleReverse_witness

def singleDouble : Template := ⟨coreSites true true, coreBonds true true⟩

theorem singleDouble_exact :
    Exact singleDouble ∧ singleDouble.sites.length = 9 ∧ singleDouble.bonds.length = 10 :=
  ⟨check_spec _ (by decide +kernel), by decide +kernel⟩

def singleDoubleRows : Rows :=
  [(K.X,![K.A,K.B,K.M,K.E]),
   (K.A,![K.X,K.U,K.W,(3,-3,0)]),
   (K.B,![K.X,K.I,K.Y,(-3,3,0)]),
   (K.U,![K.A,K.Ct,(3,-3,-5),K.P]),
   (K.Ct,![K.U,K.I,K.N,(0,0,-8)]),
   (K.I,![K.B,K.Ct,(-3,3,-5),K.Q]),
   (K.W,![K.A,K.Dt,(8,2,5),K.J]),
   (K.Dt,![K.W,K.Y,K.F,(8,8,8)]),
   (K.Y,![K.B,K.Dt,(2,8,5),(5,8,2)])]

def singleDoubleCaps : Caps :=
  [(K.X,K.M),(K.X,K.E),(K.A,(3,-3,0)),
   (K.B,(-3,3,0)),(K.U,(3,-3,-5)),(K.U,K.P),
   (K.Ct,K.N),(K.Ct,(0,0,-8)),(K.I,(-3,3,-5)),
   (K.I,K.Q),(K.W,(8,2,5)),(K.W,K.J),
   (K.Dt,K.F),(K.Dt,(8,8,8)),(K.Y,(2,8,5)),
   (K.Y,(5,8,2))]

set_option maxHeartbeats 4000000 in
theorem singleDouble_certificate :
    singleDoubleCaps.length = 16 ∧
    checkRows singleDouble singleDoubleCaps singleDoubleRows = true ∧
    checkCC singleDouble = true ∧ checkCH singleDouble singleDoubleCaps = true ∧
    checkHH singleDoubleCaps 914112 = true ∧ checkHit singleDoubleCaps 914112 = true := by
  decide +kernel

theorem singleDouble_witness {a b c : V} (T : Tetra a b c) (O : V) :
    Witness (carbons O a b c singleDouble) (hydrogens O a b c singleDoubleCaps)
      (914112/27) := by
  obtain ⟨hr,hc,hx,hy,hz⟩ := singleDouble_certificate.2
  simpa only [Int.cast_ofNat] using checked_witness T O singleDouble_exact.1 hr hc hx hy hz

assert_kernel_only singleDouble_certificate
assert_kernel_only singleDouble_witness

end
end TetraStereo.Combinatorics.HexagonHydrogen
