import TetraStereo.Combinatorics.UniversalMolClarSixDirections
import TetraStereo.Combinatorics.UniversalMolClarSixHybrid

/-! # Exact scalar cost after Z and all reductions through a given order

Three-site and smaller reductions leave 39 additional readings
necessary. Four- or five-site reductions reduce this number to
six. With six-site reductions no further scalar is needed. The
center witnesses all lower bounds, even for adaptive linear tests.
-/
namespace TetraStereo.Clar.Patch50
open Six Quantum Parity Cell
open scoped Classical
noncomputable section

def supplementCost (t : ℕ) := if t ≤ 3 then 39 else if t ≤ 5 then 6 else 0

namespace Cell
variable {t : ℕ}

theorem small (h : t ≤ 3) : Preserves (UpTo t center) (LinearMap.id (M := Param) (R := ℝ)) :=
  fun _ x S m => x.three S (m.trans h)

theorem medium (h : t ≤ 5) : Preserves (UpTo t center) (combine move) :=
  fun v x S m => keep_five v x S (m.trans h)

theorem lower_at {T : Type*} [Fintype T] {f : T → Reading}
    (ok : Resolves (UpTo t center) f) : supplementCost t ≤ Fintype.card T := by
  unfold supplementCost
  split
  next h => simpa using lower (fun _ _ h => h) (small h) ok
  split
  next h => simpa [Branch] using lower move_inj (medium h) ok
  exact Nat.zero_le _

theorem adaptive_at {P : Plan Reading} (ok : Distinguishes (UpTo t center) P) :
    supplementCost t ≤ (Plan.visited (answers center) P).card := by
  unfold supplementCost
  split
  next h => simpa using adaptive (fun _ _ h => h) (small h) ok
  split
  next h => simpa [Branch] using adaptive move_inj (medium h) ok
  exact Nat.zero_le _

end Cell

variable {t : ℕ} {T : Type*}

def Supplements (t : ℕ) (f : T → Reading) :=
  ∀ {r s : ℕ} (A : Ens Space r) (B : Ens Space s),
    Support.Drawn G.edge A → Support.Drawn G.edge B → energy A = 1 → energy B = 1 →
    SameZ A B → UpTo t A B → (∀ i, f i (Inertia.gram A) = f i (Inertia.gram B)) → Products A B

theorem scalar_lower [Fintype T] {f : T → Reading} (h : Supplements t f) :
    supplementCost t ≤ Fintype.card T := by
  apply Cell.lower_at (f := f)
  rintro A ⟨_,b,n,z⟩ g e
  exact h _ A (drawn _) b inside_zero.energy n z g e

theorem probe_eq {r s : ℕ} {A : Ens Space r} {B : Ens Space s} {w : Word50}
    (e : probe (matrix w) (Inertia.gram A) = probe (matrix w) (Inertia.gram B)) :
    read A (matrix w) = read B (matrix w) := by
  rw [←apply_probe,←apply_probe,e]

theorem scalar_panel (t : ℕ) :
    ∃ w : Fin (supplementCost t) → Word50,
      (∀ i, RealWord (w i) ∧ weight (w i) ≤ 6) ∧
      Supplements t (fun i => probe (matrix (w i))) := by
  unfold supplementCost
  by_cases h : t ≤ 3
  · rw [if_pos h]
    refine ⟨extraWord,fun i => ⟨extra_real i,?_⟩,?_⟩
    · rw [extra_weight];split <;> decide
    exact fun _ _ ha hb _ _ z _ e => (extra_iff ha hb).mpr ⟨z,fun i => probe_eq (e i)⟩
  · rw [if_neg h]
    by_cases k : t ≤ 5
    · rw [if_pos k]
      refine ⟨Hybrid.lastSix,fun i => ⟨Hybrid.panel_real _,(Hybrid.six_weight i).le⟩,?_⟩
      intro _ _ _ _ ha hb _ _ z m e
      exact Hybrid.after_four ha hb z (fun S k => m S (by omega)) (fun i => probe_eq (e i))
    rw [if_neg k]
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_⟩
    intro _ _ _ _ ha hb _ _ z m _
    exact six_suffice ha hb z (fun S k => m S (by omega))

theorem scalar_profile (t n : ℕ) :
    (∃ f : Fin n → Reading, Supplements t f) ↔ supplementCost t ≤ n := by
  constructor
  · rintro ⟨_,h⟩
    simpa using scalar_lower h
  intro h
  obtain ⟨w,_,ok⟩ := scalar_panel t
  let f : Fin n → Reading := fun i =>
    if q : i.val < supplementCost t then probe (matrix (w ⟨i.val,q⟩)) else 0
  refine ⟨f,?_⟩
  intro _ _ A B ha hb a b z m hit
  apply ok A B ha hb a b z m
  intro i
  simpa only [f,dif_pos i.isLt] using hit ⟨i.val,i.isLt.trans_le h⟩

assert_kernel_only Cell.adaptive_at
assert_kernel_only scalar_panel
assert_kernel_only scalar_profile
end
end TetraStereo.Clar.Patch50
