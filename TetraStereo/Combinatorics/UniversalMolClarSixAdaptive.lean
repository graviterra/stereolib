import TetraStereo.Combinatorics.UniversalMolClarSixSchedule

/-! # Exact scalar budgets with deterministic feedback -/
namespace TetraStereo.Clar.Patch50.Baseline
open Six Quantum Cell Parity
open scoped Classical
noncomputable section

abbrev Strategy := ∀ {r : ℕ}, Ens Space r → Plan Reading

def Feasible (b : Baseline) (S : Strategy) :=
  ∀ {r s : ℕ} (A : Ens Space r) (B : Ens Space s), legal A → legal B → SameZ A B → b.data A B →
    S A = S B ∧
      (Plan.record (scans A) (S A) = Plan.record (scans B) (S B) → Products A B)

def Affordable (n : ℕ) (S : Strategy) :=
  ∀ {r : ℕ} (A : Ens Space r), legal A → (Plan.record (scans A) (S A)).length ≤ n

theorem necessary {b : Baseline} {S : Strategy} (ok : b.Feasible S) :
    b.cost ≤ (Plan.visited (scans center) (S center)).card := by
  apply lower_at
  rintro A ⟨_,a,n,z⟩ g hit
  have k := ok center A ⟨drawn _,inside_zero.energy⟩ ⟨a,n⟩ z g
  apply k.2
  rw [←k.1]
  exact hit

theorem adaptive_profile (b : Baseline) (n : ℕ) :
    (∃ S : Strategy, b.Feasible S ∧ Affordable n S) ↔ b.cost ≤ n := by
  constructor
  · rintro ⟨S,ok,pay⟩
    exact (necessary ok).trans ((Plan.visited_card _ _).trans
      (pay center ⟨drawn _,inside_zero.energy⟩))
  intro h
  obtain ⟨w,_,complete⟩ := b.panel
  let f (i) := probe (matrix (w i))
  let l := (List.finRange b.cost).map f
  refine ⟨fun _ => Plan.fixed l,?_,?_⟩
  · intro _ _ A B ha hb z g
    refine ⟨rfl,fun hit => complete A B ha hb z g fun i => ?_⟩
    apply (Plan.record_iff _ _ _).mp hit (f i)
    rw [Plan.fixed_visited,List.mem_toFinset]
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  intro _ A _
  rw [Plan.fixed_length,List.length_map,List.length_finRange]
  exact h

assert_kernel_only necessary
assert_kernel_only adaptive_profile
end
end TetraStereo.Clar.Patch50.Baseline
