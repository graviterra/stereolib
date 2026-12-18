import TetraStereo.Combinatorics.UniversalMolClarOptions
import TetraStereo.Combinatorics.UniversalMolClarLoss38

/-! # The exact pair constraints in the 38-site patch -/
namespace TetraStereo.Clar.Patch38
open Matching Packed
open scoped Classical
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 3000000
variable {a b : Coeff G.edge}

theorem switch : duo q r = duo u v := pair_eq.mpr (by decide +kernel)

theorem pair_pq (a : Coeff G.edge) :
    coupling a (duo p q) = dot (a p) (a q) := by
  have h : Options p q [p,q] := tested packed (by decide +kernel)
  have ne : p ≠ q := fun e => (by decide +kernel : fingerprint p ≠ fingerprint q) (congrArg _ e)
  exact h.single ne a

theorem pair_rs (a : Coeff G.edge) :
    coupling a (duo r s) = dot (a r) (a s) := by
  have h : Options r s [r,s] := tested packed (by decide +kernel)
  have ne : r ≠ s := fun e => (by decide +kernel : fingerprint r ≠ fingerprint s) (congrArg _ e)
  exact h.single ne a

theorem pair_pu (a : Coeff G.edge) :
    coupling a (duo p u) = dot (a p) (a u) := by
  have h : Options p u [p,u] := tested packed (by decide +kernel)
  have ne : p ≠ u := fun e => (by decide +kernel : fingerprint p ≠ fingerprint u) (congrArg _ e)
  exact h.single ne a

theorem data_pu (h : EqualZ a b) :
    dot (a p) (a u) = dot (b p) (b u) := by
  rw [←pair_pu a,←pair_pu b]
  apply h.same loss <;> rw [Ne,pair_eq] <;> decide +kernel

theorem pair_qu (a : Coeff G.edge) :
    coupling a (duo q u) = dot (a q) (a u) := by
  have h : Options q u [q,u] := tested packed (by decide +kernel)
  have ne : q ≠ u := fun e => (by decide +kernel : fingerprint q ≠ fingerprint u) (congrArg _ e)
  exact h.single ne a

theorem data_qu (h : EqualZ a b) :
    dot (a q) (a u) = dot (b q) (b u) := by
  rw [←pair_qu a,←pair_qu b]
  apply h.same loss <;> rw [Ne,pair_eq] <;> decide +kernel

theorem pair_pr (a : Coeff G.edge) :
    coupling a (duo p r) = dot (a p) (a r) := by
  have h : Options p r [p,r] := tested packed (by decide +kernel)
  have ne : p ≠ r := fun e => (by decide +kernel : fingerprint p ≠ fingerprint r) (congrArg _ e)
  exact h.single ne a

theorem data_pr (h : EqualZ a b) :
    dot (a p) (a r) = dot (b p) (b r) := by
  rw [←pair_pr a,←pair_pr b]
  apply h.same loss <;> rw [Ne,pair_eq] <;> decide +kernel

theorem pair_qr (a : Coeff G.edge) (z : a u = 0) :
    coupling a (duo q r) = dot (a q) (a r) := by
  have h : Options q r [q,r,u,v] := tested packed (by decide +kernel)
  have ne : q ≠ r := fun e => (by decide +kernel : fingerprint q ≠ fingerprint r) (congrArg _ e)
  exact h.vanish ne switch z

theorem data_qr (h : EqualZ a b) (z : a u = 0) (z' : b u = 0) :
    dot (a q) (a r) = dot (b q) (b r) := by
  rw [←pair_qr a z,←pair_qr b z']
  apply h.same loss <;> rw [Ne,pair_eq] <;> decide +kernel

assert_kernel_only data_qr
assert_kernel_only data_pu
end
end TetraStereo.Clar.Patch38
