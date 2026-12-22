import TetraStereo.Engine.RingRotorSplitGapsConcat

/-! # Pathwise transfer from the two strict record tables to both count statistics

No finite cover, ordered list, disjointness or estimates on clock sums
are inputs. Every point outside the finite switch set needs just the
two-block record table, with witness times allowed to vary freely.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile.Block

open Inverse
open Response.Clock
variable {K : ℕ → Curve} {L : ℕ → ℝ} {S : ℕ → ℕ → ℝ} {N : ℕ → Option ℕ}
  {α l h z v : ℝ} {j k : ℕ} {f : ℝ → ℝ}

def TurnAt (f : ℝ → ℝ) (z : ℝ) :=
  ∃ (up : Bool) (U W T a b c p q r : ℝ), 0 < U ∧ U < W ∧ W < T ∧
    Records f 0 U a p ∧ Records f U W b q ∧ Records f W T c r ∧
    SwitchTable up a b c p q r z

def SteadyAt (f : ℝ → ℝ) (z : ℝ) :=
  ∃ (high : Bool) (U T a b p q : ℝ), 0 < U ∧ U < T ∧
    Records f 0 U a p ∧ Records f U T b q ∧ SteadyTable high a b p q z

theorem TurnAt.near (hr : TurnAt f z) (ha : 0 < α)
    (ht : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) :
    TurnNear (response ha S N) L z := by
  obtain ⟨up,U,W,T,a,b,c,p,q,r,hu,hw,hk,hx,hy,hz,hs⟩ := hr
  obtain ⟨j,k,hj,hk',d,hd,hh⟩ := hs.path ht hf hN ha.le hu hw hk hx hy hz
  have h₁ := hx.rates ht hf le_rfl hu ha.le
  rw [cut_zero] at h₁
  have hc := hs.center h₁ (hy.rates ht hf hu.le hw ha.le) (cut L v T) j k
  exact turn_near ha ht hN hj hk' hd ((hh 1 one_pos).mono fun _ hn => hn.1) hc

theorem SteadyAt.near (hr : SteadyAt f z) (ha : 0 < α)
    (ht : Tracks f S L v) (hf : Continuous f) (hN : Long N L v) :
    QuietNear (response ha S N) L z := by
  obtain ⟨high,U,T,a,b,p,q,hu,hk,hx,hy,hs⟩ := hr
  obtain ⟨j,k,hj,hk',hh⟩ := hs.path ht hf hN ha.le hu hk hx hy
  exact quiet_near ha ht hN hj hk' hh

theorem global_counts (ha : 0 < α) (ht : Tracks f S L v) (hf : Continuous f) (hN : Long N L v)
    (A : Finset ℝ) (hl : l ≤ h) (ha' : ∀ z ∈ A, z ∈ Ioo l h ∧ TurnAt f z)
    (hq : ∀ z ∈ Icc l h, z ∉ A → SteadyAt f z) :
    Window (response ha S N) L l h A.card := by
  exact concatenate ht.scale ((first_covered hN).mono fun n hn => (regular ha (S n) hn).2)
    A hl (fun z hz => ⟨(ha' z hz).1,(ha' z hz).2.near ha ht hf hN⟩)
    (fun z hz hn => (hq z hz hn).near ha ht hf hN)

assert_kernel_only global_counts

end TetraStereo.Engine.RingSaddle.Profile.Block
