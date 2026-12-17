import TetraStereo.Combinatorics.UniversalMolResonanceBenzoClasses

/-!
# Transition classes in benzo[a]coronene

Each equality chain below is a path along generating edges from the
given vertex to its class representative. Class sizes are counted on
the left after contraction of the right vertices.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
open Equiv Triple
private theorem allSites (p : Site → Prop)
    (p0 : p 0) (p1 : p 1) (p2 : p 2) (p3 : p 3) (p4 : p 4) (p5 : p 5) (p6 : p 6) (p7 : p 7) (p8 : p 8) (p9 : p 9) (p10 : p 10) (p11 : p 11) (p12 : p 12) (p13 : p 13) :
    ∀ i, p i := by
  intro i
  fin_cases i
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13

set_option maxHeartbeats 850000

def pq : Components P Q Q 10 where
  label := ![2,0,1,3,4,5,6,7,0,0,8,1,1,9]
  rep := ![1,2,0,3,4,5,6,7,10,13]
  onto := by decide +kernel
  edge := by decide +kernel
  spans := by
    intro z hr _
    apply allSites
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact rfl
    · exact (congrFun hr 0).symm
    · exact (congrFun hr 9)
    · exact rfl
    · exact (congrFun hr 1)
    · exact (congrFun hr 12).symm
    · exact rfl

theorem sizes_pq : sizes pq = [3,3,1,1,1,1,1,1,1,1] := by
  decide +kernel

assert_kernel_only pq
assert_kernel_only sizes_pq

def pr : Components P R R 4 where
  label := ![0,0,0,0,0,0,0,0,0,0,1,2,3,0]
  rep := ![0,10,11,12]
  onto := by decide +kernel
  edge := by decide +kernel
  spans := by
    intro z hr _
    apply allSites
    · exact rfl
    · exact (congrFun hr 0)
    · exact (congrFun hr 2).symm
    · exact (congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 2).symm))
    · exact (congrFun hr 3).symm.trans ((congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 2).symm)))
    · exact (congrFun hr 4).symm.trans ((congrFun hr 3).symm.trans ((congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 2).symm))))
    · exact (congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hr 8).trans ((congrFun hr 9).trans ((congrFun hr 0)))))
    · exact (congrFun hr 7).trans ((congrFun hr 8).trans ((congrFun hr 9).trans ((congrFun hr 0))))
    · exact (congrFun hr 8).trans ((congrFun hr 9).trans ((congrFun hr 0)))
    · exact (congrFun hr 9).trans ((congrFun hr 0))
    · exact rfl
    · exact rfl
    · exact rfl
    · exact (congrFun hr 12).symm.trans ((congrFun hr 2).symm)

theorem sizes_pr : sizes pr = [11,1,1,1] := by
  decide +kernel

assert_kernel_only pr
assert_kernel_only sizes_pr

def ps : Components P S S 4 where
  label := ![0,0,0,0,1,2,0,0,0,0,0,0,3,0]
  rep := ![0,4,5,12]
  onto := by decide +kernel
  edge := by decide +kernel
  spans := by
    intro z hr _
    apply allSites
    · exact rfl
    · exact (congrFun hr 0)
    · exact (congrFun hr 2).symm
    · exact (congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 2).symm))
    · exact rfl
    · exact rfl
    · exact (congrFun hr 3).symm.trans ((congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 2).symm)))
    · exact (congrFun hr 6).symm.trans ((congrFun hr 3).symm.trans ((congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 2).symm))))
    · exact (congrFun hr 8).trans ((congrFun hr 9).trans ((congrFun hr 10).trans ((congrFun hr 1).trans ((congrFun hr 0)))))
    · exact (congrFun hr 9).trans ((congrFun hr 10).trans ((congrFun hr 1).trans ((congrFun hr 0))))
    · exact (congrFun hr 10).trans ((congrFun hr 1).trans ((congrFun hr 0)))
    · exact (congrFun hr 1).trans ((congrFun hr 0))
    · exact rfl
    · exact (congrFun hr 12).symm.trans ((congrFun hr 2).symm)

theorem sizes_ps : sizes ps = [11,1,1,1] := by
  decide +kernel

assert_kernel_only ps
assert_kernel_only sizes_ps

def qr : Components Q R R 4 where
  label := ![0,1,0,0,0,0,0,0,0,2,3,0,0,0]
  rep := ![0,1,9,10]
  onto := by decide +kernel
  edge := by decide +kernel
  spans := by
    intro z hr _
    apply allSites
    · exact rfl
    · exact rfl
    · exact (congrFun hr 2).symm
    · exact (congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 11).symm.trans ((congrFun hr 1).symm.trans ((congrFun hr 2).symm))))
    · exact (congrFun hr 4).trans ((congrFun hr 5).trans ((congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hr 0)))))
    · exact (congrFun hr 5).trans ((congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hr 0))))
    · exact (congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hr 0)))
    · exact (congrFun hr 7).trans ((congrFun hr 0))
    · exact (congrFun hr 0)
    · exact rfl
    · exact rfl
    · exact (congrFun hr 1).symm.trans ((congrFun hr 2).symm)
    · exact (congrFun hr 11).symm.trans ((congrFun hr 1).symm.trans ((congrFun hr 2).symm))
    · exact (congrFun hr 12).symm.trans ((congrFun hr 11).symm.trans ((congrFun hr 1).symm.trans ((congrFun hr 2).symm)))

theorem sizes_qr : sizes qr = [11,1,1,1] := by
  decide +kernel

assert_kernel_only qr
assert_kernel_only sizes_qr

def qs : Components Q S S 4 where
  label := ![0,0,0,0,1,2,0,0,0,3,0,0,0,0]
  rep := ![0,4,5,9]
  onto := by decide +kernel
  edge := by decide +kernel
  spans := by
    intro z hr _
    apply allSites
    · exact rfl
    · exact (congrFun hr 1).symm.trans ((congrFun hr 2).symm)
    · exact (congrFun hr 2).symm
    · exact (congrFun hr 3).trans ((congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hr 0))))
    · exact rfl
    · exact rfl
    · exact (congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hr 0)))
    · exact (congrFun hr 7).trans ((congrFun hr 0))
    · exact (congrFun hr 0)
    · exact rfl
    · exact (congrFun hr 9).symm.trans ((congrFun hr 1).symm.trans ((congrFun hr 2).symm))
    · exact (congrFun hr 10).symm.trans ((congrFun hr 9).symm.trans ((congrFun hr 1).symm.trans ((congrFun hr 2).symm)))
    · exact (congrFun hr 11).symm.trans ((congrFun hr 10).symm.trans ((congrFun hr 9).symm.trans ((congrFun hr 1).symm.trans ((congrFun hr 2).symm))))
    · exact (congrFun hr 13).trans ((congrFun hr 3).trans ((congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hr 0)))))

theorem sizes_qs : sizes qs = [11,1,1,1] := by
  decide +kernel

assert_kernel_only qs
assert_kernel_only sizes_qs

def pqr : Components P Q R 2 where
  label := ![0,0,0,0,0,0,0,0,0,0,1,0,0,0]
  rep := ![0,10]
  onto := by decide +kernel
  edge := by decide +kernel
  spans := by
    intro z hr hq
    apply allSites
    · exact rfl
    · exact (congrFun hr 0)
    · exact (congrFun hr 2).symm
    · exact (congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 2).symm))
    · exact (congrFun hr 3).symm.trans ((congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 2).symm)))
    · exact (congrFun hr 5).trans ((congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hq 0).symm.trans ((congrFun hr 0)))))
    · exact (congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hq 0).symm.trans ((congrFun hr 0))))
    · exact (congrFun hr 7).trans ((congrFun hq 0).symm.trans ((congrFun hr 0)))
    · exact (congrFun hq 0).symm.trans ((congrFun hr 0))
    · exact (congrFun hr 9).trans ((congrFun hr 0))
    · exact rfl
    · exact (congrFun hq 1).trans ((congrFun hr 2).symm)
    · exact (congrFun hq 12).symm.trans ((congrFun hr 2).symm)
    · exact (congrFun hr 12).symm.trans ((congrFun hr 2).symm)

theorem sizes_pqr : sizes pqr = [13,1] := by
  decide +kernel

assert_kernel_only pqr
assert_kernel_only sizes_pqr

def pqs : Components P Q S 3 where
  label := ![0,0,0,0,1,2,0,0,0,0,0,0,0,0]
  rep := ![0,4,5]
  onto := by decide +kernel
  edge := by decide +kernel
  spans := by
    intro z hr hq
    apply allSites
    · exact rfl
    · exact (congrFun hr 0)
    · exact (congrFun hr 2).symm
    · exact (congrFun hr 13).symm.trans ((congrFun hr 12).symm.trans ((congrFun hr 2).symm))
    · exact rfl
    · exact rfl
    · exact (congrFun hr 6).trans ((congrFun hr 7).trans ((congrFun hq 0).symm.trans ((congrFun hr 0))))
    · exact (congrFun hr 7).trans ((congrFun hq 0).symm.trans ((congrFun hr 0)))
    · exact (congrFun hq 0).symm.trans ((congrFun hr 0))
    · exact (congrFun hq 9).trans ((congrFun hr 0))
    · exact (congrFun hr 10).trans ((congrFun hr 1).trans ((congrFun hr 0)))
    · exact (congrFun hr 1).trans ((congrFun hr 0))
    · exact (congrFun hq 12).symm.trans ((congrFun hr 2).symm)
    · exact (congrFun hr 12).symm.trans ((congrFun hr 2).symm)

theorem sizes_pqs : sizes pqs = [12,1,1] := by
  decide +kernel

assert_kernel_only pqs
assert_kernel_only sizes_pqs

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
