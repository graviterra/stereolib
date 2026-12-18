import TetraStereo.Combinatorics.UniversalMolClarSixSelectTranscript

/-! # Exact table-by-table price against adaptive real-linear readings
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

open Parity Support

variable {μ : State → ℝ} {b : Bool} {T : Plan Reading}

theorem initial (D : Obs State) (L : Reading) (N : ℝ → Plan Reading) :
    L ∈ Plan.visited (observe D) (.ask L N) := by
  simp [Plan.visited,Plan.record]

theorem necessary (a : admissible μ) (h : resolves μ b T) :
    ∃ D, consistentWith μ D ∧ pureCost μ b ≤ (Plan.visited (observe D) T).card := by
  obtain ⟨v,k,rfl⟩ := a
  have m : consistentWith (data v) (gram (vector v)) := ⟨v,k.singlet,rfl,rfl⟩
  unfold pureCost
  split
  · exact ⟨_,m,Nat.zero_le _⟩
  next n =>
    cases T with
    | halt => exact (n (fun D E d e => h D E d e rfl)).elim
    | ask L N =>
      split
      next t =>
        obtain ⟨rfl,u⟩ := t
        rw [show {D | consistentWith (data v) D} = rays v from
          Set.ext fun _ => consistentWith_iff] at u
        obtain ⟨D,d,E,e,s,w⟩ := scalar_collision ((infinite_iff k).mp u) L
        refine ⟨D,consistentWith_iff.mpr d,?_⟩
        by_contra! p
        apply s
        apply h D E (consistentWith_iff.mpr d) (consistentWith_iff.mpr e)
        apply (Plan.record_iff _ _ _).mpr
        intro F j
        rw [card_le_one.mp (Nat.le_of_lt_succ p) F j L (initial D L N)]
        exact w
      exact ⟨_,m,card_pos.mpr ⟨_,initial _ _ _⟩⟩

theorem optimal_panel (a : admissible μ) (b : Bool) :
    ∃ (w : Detector) (l : List State), Product.Basis (setting w) ∧
      (b = false → ∀ z, Product.IsReal (setting w z)) ∧
      (∀ z ∈ l, z ∈ pairLabels) ∧ l.length = pureCost μ b ∧ resolves μ b (collect w l) := by
  obtain ⟨v,k,rfl⟩ := a
  obtain ⟨⟨t,r⟩,w,_,d,f⟩ := conditioned k
  unfold pureCost
  split
  next h =>
    exact ⟨ratios false t,[],basis _,fun _ => real_ratios _,by simp,rfl,
      fun D E p q _ => h D E p q⟩
  cases b
  · refine ⟨ratios false t,[first Idx],basis _,fun _ => real_ratios _,?_,?_,resolves_real r⟩
    · simp [pairLabels]
    simp
  split
  · exact ⟨w,[first Idx,second pivot],basis _,by simp,by simp [pairLabels],rfl,
      resolves_full d _ (by simp [pairLabels])⟩
  next e =>
    have n : ¬Exceptional v := fun g =>
      e ⟨rfl,(infinite g).mono fun _ h => consistentWith_iff.mpr h⟩
    exact ⟨w,[first Idx],basis _,by simp,by simp [pairLabels],rfl,resolves_full (f n) _ (by simp)⟩

theorem optimum (a : admissible μ) (b : Bool) (n : ℕ) :
    (∃ P, resolves μ b P ∧ ∀ D, consistentWith μ D →
      (Plan.record (observe D) P).length ≤ n) ↔ pureCost μ b ≤ n := by
  constructor
  · rintro ⟨_,h,p⟩
    obtain ⟨D,d,k⟩ := necessary a h
    exact k.trans ((Plan.visited_card _ _).trans (p D d))
  intro h
  obtain ⟨w,l,_,_,_,e,p⟩ := optimal_panel a b
  exact ⟨_,p,fun D _ => by rw [collect_length,e];exact h⟩

assert_kernel_only necessary
assert_kernel_only optimal_panel
assert_kernel_only optimum
end
end TetraStereo.Clar.Patch50.Rigidity
