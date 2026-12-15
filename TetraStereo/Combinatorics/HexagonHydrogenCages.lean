import TetraStereo.Combinatorics.HexagonHydrogenWitness

/-!
# Carbon cages with complete hydrogen shells

Each row gives a carbon and four endpoints of unit rays. The caps
put hydrogens on the rays that have no carbon endpoint. Both lists
are checked, including all hydrogen contacts and one attaining pair.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

def adamantaneRows : Rows :=
  [(K.X,![K.A,K.B,K.M,K.E]),
   (K.A,![K.X,K.U,K.W,(3,-3,0)]),
   (K.B,![K.X,K.I,K.Y,(-3,3,0)]),
   (K.U,![K.A,K.Cf,(0,-3,-6),(6,0,-3)]),
   (K.Cf,![K.U,K.I,K.R,(3,3,-6)]),
   (K.I,![K.B,K.Cf,(-3,0,-6),(0,6,-3)]),
   (K.W,![K.A,K.Df,(6,3,6),K.K₁]),
   (K.Df,![K.W,K.Y,K.R,(9,9,6)]),
   (K.Y,![K.B,K.Df,(3,6,6),K.S]),
   (K.R,![K.Cf,K.Df,(6,9,0),(9,6,0)])]

def adamantaneCaps : Caps :=
  [(K.X,K.M),(K.X,K.E),(K.A,(3,-3,0)),
   (K.B,(-3,3,0)),(K.U,(0,-3,-6)),(K.U,(6,0,-3)),
   (K.Cf,(3,3,-6)),(K.I,(-3,0,-6)),(K.I,(0,6,-3)),
   (K.W,(6,3,6)),(K.W,K.K₁),(K.Df,(9,9,6)),
   (K.Y,(3,6,6)),(K.Y,K.S),(K.R,(6,9,0)),
   (K.R,(9,6,0))]

set_option maxHeartbeats 4000000 in
theorem adamantane_certificate :
    adamantaneCaps.length = 16 ∧
    checkRows adamantane adamantaneCaps adamantaneRows = true ∧
    checkCC adamantane = true ∧ checkCH adamantane adamantaneCaps = true ∧
    checkHH adamantaneCaps 1672344 = true ∧ checkHit adamantaneCaps 1672344 = true := by
  decide +kernel

theorem adamantane_witness {a b c : V} (T : Tetra a b c) (O : V) :
    Witness (carbons O a b c adamantane) (hydrogens O a b c adamantaneCaps)
      (1672344/27) := by
  obtain ⟨hr,hc,hx,hy,hz⟩ := adamantane_certificate.2
  simpa only [Int.cast_ofNat] using checked_witness T O adamantane_exact.1 hr hc hx hy hz

assert_kernel_only adamantane_certificate
assert_kernel_only adamantane_witness

def bridgedRows : Rows :=
  [(K.X,![K.A,K.B,K.M,K.E]),
   (K.A,![K.X,K.U,K.W,(3,-3,0)]),
   (K.B,![K.X,K.I,K.Y,(-3,3,0)]),
   (K.U,![K.A,K.Ct,K.P,(3,-3,-5)]),
   (K.Ct,![K.U,K.I,K.N,(0,0,-8)]),
   (K.I,![K.B,K.Ct,K.Q,(-3,3,-5)]),
   (K.W,![K.A,K.Df,K.K₁,(6,3,6)]),
   (K.Df,![K.W,K.Y,K.R,(9,9,6)]),
   (K.Y,![K.B,K.Df,K.S,(3,6,6)]),
   (K.M,![K.X,K.N,(-6,-3,-3),(-3,-6,-3)]),
   (K.N,![K.Ct,K.M,(-6,-3,-8),(-3,-6,-8)]),
   (K.R,![K.Df,K.P,K.Q,(9,9,1)]),
   (K.P,![K.U,K.R,K.L,(6,3,-5)]),
   (K.Q,![K.I,K.R,K.T,(3,6,-5)]),
   (K.K₁,![K.W,K.L,(9,0,3),(12,6,6)]),
   (K.L,![K.P,K.K₁,(9,0,-2),(12,6,1)]),
   (K.S,![K.Y,K.T,(0,9,3),(6,12,6)]),
   (K.T,![K.Q,K.S,(0,9,-2),(6,12,1)])]

def bridgedCaps : Caps :=
  [(K.X,K.E),(K.A,(3,-3,0)),(K.B,(-3,3,0)),
   (K.U,(3,-3,-5)),(K.Ct,(0,0,-8)),(K.I,(-3,3,-5)),
   (K.W,(6,3,6)),(K.Df,(9,9,6)),(K.Y,(3,6,6)),
   (K.M,(-6,-3,-3)),(K.M,(-3,-6,-3)),(K.N,(-6,-3,-8)),
   (K.N,(-3,-6,-8)),(K.R,(9,9,1)),(K.P,(6,3,-5)),
   (K.Q,(3,6,-5)),(K.K₁,(9,0,3)),(K.K₁,(12,6,6)),
   (K.L,(9,0,-2)),(K.L,(12,6,1)),(K.S,(0,9,3)),
   (K.S,(6,12,6)),(K.T,(0,9,-2)),(K.T,(6,12,1))]

set_option maxHeartbeats 4000000 in
theorem bridged_certificate :
    bridgedCaps.length = 24 ∧
    checkRows bridged bridgedCaps bridgedRows = true ∧
    checkCC bridged = true ∧ checkCH bridged bridgedCaps = true ∧
    checkHH bridgedCaps 1387200 = true ∧ checkHit bridgedCaps 1387200 = true := by
  decide +kernel

theorem bridged_witness {a b c : V} (T : Tetra a b c) (O : V) :
    Witness (carbons O a b c bridged) (hydrogens O a b c bridgedCaps)
      (1387200/27) := by
  obtain ⟨hr,hc,hx,hy,hz⟩ := bridged_certificate.2
  simpa only [Int.cast_ofNat] using checked_witness T O bridged_exact.1 hr hc hx hy hz

assert_kernel_only bridged_certificate
assert_kernel_only bridged_witness

def dibarrelaneRows : Rows :=
  [(K.X,![K.A,K.B,K.M,K.E]),
   (K.A,![K.X,K.U,K.W,(3,-3,0)]),
   (K.B,![K.X,K.I,K.Y,(-3,3,0)]),
   (K.U,![K.A,K.Ct,(3,-3,-5),K.P]),
   (K.Ct,![K.U,K.I,K.N,(0,0,-8)]),
   (K.I,![K.B,K.Ct,(-3,3,-5),K.Q]),
   (K.W,![K.A,K.Dt,(8,2,5),K.J]),
   (K.Dt,![K.W,K.Y,K.F,(8,8,8)]),
   (K.Y,![K.B,K.Dt,(2,8,5),(5,8,2)]),
   (K.M,![K.X,K.N,(-6,-3,-3),(-3,-6,-3)]),
   (K.N,![K.Ct,K.M,(-6,-3,-8),(-3,-6,-8)]),
   (K.E,![K.X,K.F,(-3,0,3),(0,-3,3)]),
   (K.F,![K.Dt,K.E,(2,5,8),(5,2,8)])]

def dibarrelaneCaps : Caps :=
  [(K.A,(3,-3,0)),(K.B,(-3,3,0)),(K.U,(3,-3,-5)),
   (K.U,K.P),(K.Ct,(0,0,-8)),(K.I,(-3,3,-5)),
   (K.I,K.Q),(K.W,(8,2,5)),(K.W,K.J),
   (K.Dt,(8,8,8)),(K.Y,(2,8,5)),(K.Y,(5,8,2)),
   (K.M,(-6,-3,-3)),(K.M,(-3,-6,-3)),(K.N,(-6,-3,-8)),
   (K.N,(-3,-6,-8)),(K.E,(-3,0,3)),(K.E,(0,-3,3)),
   (K.F,(2,5,8)),(K.F,(5,2,8))]

set_option maxHeartbeats 4000000 in
theorem dibarrelane_certificate :
    dibarrelaneCaps.length = 20 ∧
    checkRows dibarrelane dibarrelaneCaps dibarrelaneRows = true ∧
    checkCC dibarrelane = true ∧ checkCH dibarrelane dibarrelaneCaps = true ∧
    checkHH dibarrelaneCaps 996872 = true ∧ checkHit dibarrelaneCaps 996872 = true := by
  decide +kernel

theorem dibarrelane_witness {a b c : V} (T : Tetra a b c) (O : V) :
    Witness (carbons O a b c dibarrelane) (hydrogens O a b c dibarrelaneCaps)
      (996872/27) := by
  obtain ⟨hr,hc,hx,hy,hz⟩ := dibarrelane_certificate.2
  simpa only [Int.cast_ofNat] using checked_witness T O dibarrelane_exact.1 hr hc hx hy hz

assert_kernel_only dibarrelane_certificate
assert_kernel_only dibarrelane_witness

end
end TetraStereo.Combinatorics.HexagonHydrogen
