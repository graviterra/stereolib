import TetraStereo.Combinatorics.UniversalRingNetworkSensorLower

/-!
# One population forces all subgroup queries, even under adaptivity

Each query counts records on which every symmetry on a list survives.
The tree can branch on any natural-valued answer. The same population
is difficult for every correct tree, including those given the total
population size in advance. The model allows arbitrary subgroup counts.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint.Adaptive
open scoped Classical
noncomputable section

abbrev Population (M : Type) [Group M] := Subgroup M → ℕ

/-- A well-founded decision tree. The subtrees may have different depths. -/
inductive Tree (M : Type) [Group M] where
  | answer (value : Population M)
  | ask (test : Finset M) (next : ℕ → Tree M)

variable {M : Type} [Group M] [Fintype (Subgroup M)]

def score (f : Population M) (U : Finset M) :=
  ∑ K : Subgroup M, if (U : Set M) ⊆ (K : Set M) then f K else 0

def size (f : Population M) := ∑ K, f K

theorem total (f : Population M) : score f ∅ = size f := by
  simp [score,size]

theorem score_add (f g : Population M) (U : Finset M) :
    score (fun K => f K + g K) U = score f U + score g U := by
  unfold score
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro K _
  split <;> simp

/-- The common population is a sum of the positive sides of all the
exclusive pairs. Replacing just the H summand leaves every other
generated subgroup's reading intact. -/
theorem common_baseline (M : Type) [Group M] [Fintype (Subgroup M)] :
    ∃ f : Population M, ∀ H : Subgroup M, ∃ g : Population M,
      f H = g H + 1 ∧ (H ≠ ⊥ → size f = size g) ∧
      ∀ U, score f U = score g U + if Subgroup.closure (U : Set M) = H then 1 else 0 := by
  choose a b ha hb diff using (fun H : Subgroup M => exclusive_group H)
  let f : Population M := fun K => ∑ J, a J K
  refine ⟨f, fun H => ?_⟩
  let rest : Population M := fun K => ∑ J ∈ Finset.univ.erase H, a J K
  let g : Population M := fun K => b H K + rest K
  have split : f = fun K => a H K + rest K :=
    funext fun K => (Finset.add_sum_erase Finset.univ (fun J => a J K)
      (Finset.mem_univ H)).symm
  have gap (U : Finset M) : score f U = score g U +
      if Subgroup.closure (U : Set M) = H then 1 else 0 := by
    have eq : score (a H) U = score (b H) U +
        if Subgroup.closure (U : Set M) = H then 1 else 0 := diff H U
    rw [split,score_add,eq]
    unfold g
    rw [score_add,add_right_comm]
  refine ⟨g,?_,?_,gap⟩
  · rw [split]
    simp [g,ha H,hb H,add_comm]
  · intro ne
    simpa only [total,Finset.coe_empty,Subgroup.closure_empty,if_neg ne.symm,add_zero]
      using gap ∅

/-- The actual query transcript and the decoded population. -/
def run (f : Population M) : Tree M → List (Finset M) × Population M
  | .answer v => ([],v)
  | .ask U next =>
    let r := run f (next (score f U))
    (U :: r.1,r.2)

/-- Agreement is required only on the queries selected on the first run. -/
theorem matching (f g : Population M) (T : Tree M)
    (agree : ∀ U ∈ (run f T).1, score f U = score g U) :
    run f T = run g T := by
  induction T with
  | answer => rfl
  | ask U next ih =>
    have first : score f U = score g U := agree U (by simp [run])
    have suffix := ih (score f U) (fun V h => agree V (by simp [run,h]))
    simp only [run,← first,suffix]

/-- Without a supplied total even the trivial subgroup must be queried.
The witness is chosen before the strategy. -/
theorem worst_case_unknown (M : Type) [Group M] [Fintype (Subgroup M)] :
    ∃ f : Population M, ∀ T : Tree M, (∀ g, (run g T).2 = g) →
      (∀ H : Subgroup M, ∃ U ∈ (run f T).1, Subgroup.closure (U : Set M) = H) ∧
      Fintype.card (Subgroup M) ≤ (run f T).1.length := by
  obtain ⟨f,rival⟩ := common_baseline M
  refine ⟨f,fun T ok => ?_⟩
  have hit (H : Subgroup M) :
      ∃ U ∈ (run f T).1, Subgroup.closure (U : Set M) = H := by
    by_contra miss
    obtain ⟨g,diff,_,gap⟩ := rival H
    have eq := matching f g T fun U m => by
      have ne : Subgroup.closure (U : Set M) ≠ H := fun e => miss ⟨U,m,e⟩
      rw [gap U,if_neg ne,add_zero]
    have same : f = g := (ok f).symm.trans ((congrArg Prod.snd eq).trans (ok g))
    rw [same] at diff
    omega
  let R := (run f T).1.toFinset
  let gen : Finset M → Subgroup M := fun U => Subgroup.closure (U : Set M)
  have all : Finset.univ ⊆ R.image gen := by
    intro H _
    obtain ⟨U,m,e⟩ := hit H
    exact Finset.mem_image.mpr ⟨U,List.mem_toFinset.mpr m,e⟩
  exact ⟨hit,(Finset.card_univ (α := Subgroup M)) ▸
    (Finset.card_le_card all).trans (Finset.card_image_le.trans (List.toFinset_card_le _))⟩

/-- A strategy that is told the total in advance can branch on it for
free. It must still query every nontrivial subgroup on a common input. -/
theorem worst_case (M : Type) [Group M] [Fintype (Subgroup M)] :
    ∃ f : Population M, ∀ T : ℕ → Tree M, (∀ g, (run g (T (size g))).2 = g) →
      (∀ H : Subgroup M, H ≠ ⊥ →
        ∃ U ∈ (run f (T (size f))).1, Subgroup.closure (U : Set M) = H) ∧
      Fintype.card (Subgroup M) ≤ (run f (T (size f))).1.length + 1 := by
  obtain ⟨f,hard⟩ := worst_case_unknown M
  refine ⟨f,fun T ok => ?_⟩
  obtain ⟨hit,cost⟩ := hard (.ask ∅ T) (fun g => by simpa only [run,total] using ok g)
  refine ⟨?_,by simpa only [run,total,List.length_cons] using cost⟩
  intro H ne
  obtain ⟨U,m,e⟩ := hit H
  simp only [run,total,List.mem_cons] at m
  rcases m with rfl|m
  · rw [Finset.coe_empty,Subgroup.closure_empty] at e
    exact (ne e.symm).elim
  exact ⟨U,m,e⟩

assert_kernel_only total
assert_kernel_only score_add
assert_kernel_only common_baseline
assert_kernel_only matching
assert_kernel_only worst_case_unknown
assert_kernel_only worst_case
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint.Adaptive
