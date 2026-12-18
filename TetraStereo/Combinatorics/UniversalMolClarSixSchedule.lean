import TetraStereo.Combinatorics.UniversalMolClarSixFixedNine

/-! # Adaptive supplementation with a choice of free data

Full Z is always given. Other free data can range from nothing
to all t-site reductions. We also treat the fixed-X setting and
the XXZZ table therein. The first decision tree itself can be
selected as an arbitrary function of the free data.
-/
namespace TetraStereo.Clar.Patch50
open Six Quantum Cell Parity Inertia
open scoped Classical
noncomputable section

inductive Baseline
  | zOnly
  | reductions (t : ℕ)
  | pair
  | setting

namespace Baseline
variable {r s : ℕ} {A : Ens Space r} {B : Ens Space s}

def data : Baseline → Ens Space r → Ens Space s → Prop
  | zOnly => fun _ _ => True
  | reductions t => UpTo t
  | pair => FixedPair.Calibrated
  | setting => FixedPair.Known

def cost : Baseline → ℕ
  | zOnly => 39
  | reductions t => supplementCost t
  | pair | setting => 9

def legal (A : Ens Space r) := Support.Drawn G.edge A ∧ energy A = 1

def scans (A : Ens Space r) (f : Reading) := f (gram A)

theorem lower_at (b : Baseline) (P : Plan Reading)
    (ok : Distinguishes (b.data center) P) :
    b.cost ≤ (Plan.visited (answers center) P).card := by
  cases b with
  | zOnly =>
    exact Cell.adaptive_at (t := 3) (fun A h _ hit => ok A h trivial hit)
  | reductions t => exact Cell.adaptive_at (t := t) ok
  | pair => exact FixedPair.adaptive_at fun A h g hit => ok A h g.2.calibrated hit
  | setting => exact FixedPair.adaptive_at ok

theorem panel (b : Baseline) :
    ∃ w : Fin b.cost → Word50, (∀ i, RealWord (w i) ∧ weight (w i) ≤ 6) ∧
      ∀ {r s : ℕ} (A : Ens Space r) (B : Ens Space s), legal A → legal B →
        SameZ A B → b.data A B → (∀ i, scans A (probe (matrix (w i))) =
          scans B (probe (matrix (w i)))) → Products A B := by
  cases b with
  | zOnly =>
    refine ⟨extraWord,fun i => ⟨extra_real _,?_⟩,?_⟩
    · rw [extra_weight];split <;> decide
    exact fun _ _ ha hb z _ hit => (extra_iff ha.1 hb.1).mpr ⟨z,fun i => probe_eq (hit i)⟩
  | reductions t =>
    obtain ⟨w,h,k⟩ := scalar_panel t
    exact ⟨w,h,fun A B a b => k A B a.1 b.1 a.2 b.2⟩
  | pair =>
    exact ⟨FixedPair.lastNine,fun i => ⟨extra_real _,(FixedPair.nine_weight i).le⟩,
      fun _ _ ha hb z g hit => FixedPair.adequate ha.1 hb.1 z g (fun i => probe_eq (hit i))⟩
  | setting =>
    exact ⟨FixedPair.lastNine,fun i => ⟨extra_real _,(FixedPair.nine_weight i).le⟩,
      fun _ _ ha hb z g hit => FixedPair.adequate ha.1 hb.1 z g.2.calibrated (fun i => probe_eq (hit i))⟩

assert_kernel_only lower_at
assert_kernel_only panel
end Baseline
end
end TetraStereo.Clar.Patch50
