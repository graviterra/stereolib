import TetraStereo.Combinatorics.UniversalRingNetworkSensorJoint

/-!
# An exact obstruction to reconstructing populations from short tests

Each row of a population has a symmetry subgroup. A positive test for a
finite set of symmetries counts the rows containing all of them. One
unmeasured generated subgroup suffices to hide its own exact count, even
when every other generated subgroup is measured.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint
open scoped Classical
noncomputable section

variable {X : Type} [PartialOrder X] [Fintype X]

def upperCount (J : X) (f : X → ℕ) :=
  ∑ K ∈ Finset.univ.filter (fun K => J ≤ K), f K

/-- Integral inversion on a finite poset, keeping both populations
nonnegative at each step. Only entries below the target are used. -/
theorem exclusive_populations (H : X) :
    ∃ f g : X → ℕ, (f H = 1 ∧ g H = 0) ∧
      (∀ K, ¬ K ≤ H → f K = 0 ∧ g K = 0) ∧
      ∀ J, upperCount J f = upperCount J g + if J = H then 1 else 0 := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    choose! f g a using ih
    let P := Finset.univ.filter (fun L => L < H)
    have lt {L : X} (m : L ∈ P) : L < H := (Finset.mem_filter.mp m).2
    have off (K : X) (h : ¬ K < H) :
        (∑ L ∈ P, f L K) = 0 ∧ (∑ L ∈ P, g L K) = 0 := by
      have zero (L : X) (m : L ∈ P) :=
        (a L (lt m)).2.1 K (fun v => h (lt_of_le_of_lt v (lt m)))
      exact ⟨Finset.sum_eq_zero fun L m => (zero L m).1,
        Finset.sum_eq_zero fun L m => (zero L m).2⟩
    refine ⟨fun K => (if K = H then 1 else 0) + ∑ L ∈ P, g L K,
      fun K => ∑ L ∈ P, f L K, ?_, ?_, ?_⟩
    · obtain ⟨u,v⟩ := off H (lt_irrefl H)
      simp only [u,v,if_true,add_zero,and_self]
    · intro K h
      obtain ⟨u,v⟩ := off K (fun z => h z.le)
      simp only [if_neg (show K ≠ H from fun e => h e.le),v,u,add_zero,and_self]
    intro J
    have c : (∑ L ∈ P, upperCount J (f L)) =
        (∑ L ∈ P, upperCount J (g L)) + if J < H then 1 else 0 := by
      calc
        _ = ∑ L ∈ P, (upperCount J (g L) + if J = L then 1 else 0) :=
          Finset.sum_congr rfl fun L m => (a L (lt m)).2.2 J
        _ = _ := by
          rw [Finset.sum_add_distrib,Finset.sum_ite_eq]
          simp only [P,Finset.mem_filter,Finset.mem_univ,true_and]
    have split : (if J ≤ H then 1 else 0 : ℕ) =
        (if J < H then 1 else 0) + (if J = H then 1 else 0) := by
      by_cases e : J = H
      · simp [e]
      simp [lt_iff_le_and_ne,e]
    unfold upperCount at c ⊢
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_comm (s := _) (t := P)]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at c ⊢
    rw [Finset.sum_comm (t := P),c,split]
    omega

variable {M : Type} [Group M] [Fintype (Subgroup M)]

/-- Any exact subgroup can be singled out by two populations whose
containment counts agree on every test not generating that subgroup. -/
theorem exclusive_group (H : Subgroup M) :
    ∃ f g : Subgroup M → ℕ, f H = 1 ∧ g H = 0 ∧
      ∀ U : Finset M,
        (∑ K : Subgroup M, if (U : Set M) ⊆ (K : Set M) then f K else 0) =
        (∑ K : Subgroup M, if (U : Set M) ⊆ (K : Set M) then g K else 0) +
          if Subgroup.closure (U : Set M) = H then 1 else 0 := by
  obtain ⟨f,g,⟨a,b⟩,_,t⟩ := exclusive_populations H
  refine ⟨f,g,a,b,fun U => ?_⟩
  simpa only [upperCount,Finset.sum_filter,Subgroup.closure_le] using
    t (Subgroup.closure (U : Set M))

/-- If H has no generating list this short, even all tests this short
together with total size cannot determine its exact population. -/
theorem hidden_group (d : ℕ) (H : Subgroup M)
    (h : ¬ ∃ S : Finset M, S.card ≤ d ∧ Subgroup.closure (S : Set M) = H) :
    ∃ f g : Subgroup M → ℕ, (∑ K, f K) = (∑ K, g K) ∧ f H = 1 ∧ g H = 0 ∧
      ∀ U : Finset M, U.card ≤ d →
        (∑ K : Subgroup M, if (U : Set M) ⊆ (K : Set M) then f K else 0) =
        (∑ K : Subgroup M, if (U : Set M) ⊆ (K : Set M) then g K else 0) := by
  obtain ⟨f,g,a,b,t⟩ := exclusive_group H
  have same (U : Finset M) (s : U.card ≤ d) :
      (∑ K : Subgroup M, if (U : Set M) ⊆ (K : Set M) then f K else 0) =
      (∑ K : Subgroup M, if (U : Set M) ⊆ (K : Set M) then g K else 0) := by
    rw [t U,if_neg (fun e => h ⟨U,s,e⟩),add_zero]
  exact ⟨f,g,by simpa using same ∅ (Nat.zero_le _),a,b,same⟩

assert_kernel_only exclusive_populations
assert_kernel_only exclusive_group
assert_kernel_only hidden_group
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint
