import TetraStereo.Combinatorics.UniversalModeGram
import TetraStereo.Combinatorics.UniversalAtlasResidual

/-! # Minimum ambient dimension of a valid Gram table

Every positive pivot uses exactly one direction. A zero pivot of
a valid table removes a zero vector, without costing a direction.
This distinguishes a bound on the embedding dimension of the table
itself from a bound for data obtained by averaging over its entries.
-/
namespace TetraStereo.Combinatorics.Universal.Mode

open UniversalStereo.Atlas
open scoped InnerProductSpace

variable {n k : ℕ}

def positivePivots : {m : ℕ} → QGram m → ℕ
  | 0,_ => 0
  | _+1,G => positivePivots (gramTail G) + if 0 < G 0 0 then 1 else 0

def GramIn (G : QGram n) (d : ℕ) : Prop :=
  ∃ x : Fin n → EuclideanSpace ℝ (Fin d), ∀ i j, ⟪x i,x j⟫_ℝ = (G i j : ℝ)

private theorem gramIn_valid (G : QGram n) (h : GramIn G k) : gramValid G = true := by
  obtain ⟨x,hx⟩ := h
  exact gramValid_of_inner G x hx

private theorem gramIn_zero {G : QGram (n+1)} (h : gramValid G = true)
    (neg : ¬ 0 < G 0 0) : GramIn G k ↔ GramIn (gramTail G) k := by
  have test := ((gramValid_succ G).mp h).1
  have row (j : Fin (n+1)) : G 0 j = 0 := (test j).2.resolve_left neg
  have col (i : Fin (n+1)) : G i 0 = 0 := (test i).1.trans (row i)
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨fun i => x i.succ,fun i j => by simp [hx,gramTail,row]⟩
  rintro ⟨p,hp⟩
  refine ⟨Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin k)) 0 p,?_⟩
  intro i j
  cases i using Fin.cases with
  | zero => simp [row]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [col]
    | succ j => simp [hp,gramTail,row]

private theorem gramIn_pos {G : QGram (n+1)} (h : gramValid G = true)
    (pos : 0 < G 0 0) : GramIn G (k+1) ↔ GramIn (gramTail G) k := by
  let A : Fin (n+1) → Fin (n+1) → ℝ := fun i j => G i j
  have ha : 0 < A 0 0 := by unfold A; exact_mod_cast pos
  let xs := List.finRange (n+1)
  have all (j : Fin (n+1)) : j ∈ xs := by simp [xs]
  constructor
  · rintro ⟨x,hx⟩
    have fit : FitsGram A (k+1) (0::xs) := ⟨x,fun i _ j _ => hx i j⟩
    obtain ⟨p,hp⟩ := step_down fit ha
    refine ⟨fun i => p i.succ,fun i j => ?_⟩
    rw [hp _ (all _) _ (all _)]
    simp [UniversalStereo.Atlas.residual,A,gramTail]
  rintro ⟨p,hp⟩
  obtain ⟨x,hx⟩ := (gramValid_iff G).mp h
  have sym (i j) : A i j = A j i := by unfold A; rw [← hx,← hx,real_inner_comm]
  have top (j) : A 0 0 * A 0 j / A 0 0 = A 0 j := mul_div_cancel_left₀ _ ha.ne'
  have fit : FitsGram (UniversalStereo.Atlas.residual A 0) k xs := by
    refine ⟨Fin.cons (α := fun _ => EuclideanSpace ℝ (Fin k)) 0 p,?_⟩
    intro i _ j _
    unfold UniversalStereo.Atlas.residual
    cases i using Fin.cases with
    | zero => simp [top]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [sym i.succ 0,mul_comm,top]
        simp
      | succ j => simp [hp,A,gramTail]
  obtain ⟨y,hy⟩ := step_up sym ha fit
  exact ⟨y,fun i j => hy i (all i) j (all j)⟩

theorem positivePivots_iff (G : QGram n) (d : ℕ) :
    gramValid G = true ∧ positivePivots G ≤ d ↔ GramIn G d := by
  induction n generalizing d with
  | zero =>
    exact ⟨fun _ => ⟨fun _ => 0,fun i => Fin.elim0 i⟩,fun _ => ⟨rfl,Nat.zero_le _⟩⟩
  | succ n ih =>
    by_cases h : gramValid G = true
    · rw [and_iff_right h,positivePivots]
      have tail := ((gramValid_succ G).mp h).2
      by_cases pos : 0 < G 0 0
      · rw [if_pos pos]
        cases d with
        | zero =>
          refine ⟨by omega,?_⟩
          rintro ⟨x,hx⟩
          have z : x 0 = 0 := by ext i; exact Fin.elim0 i
          have eq := hx 0 0
          rw [z,inner_zero_left] at eq
          exact (pos.ne (by exact_mod_cast eq)).elim
        | succ d =>
          rw [Nat.succ_le_succ_iff,gramIn_pos h pos,← ih,and_iff_right tail]
      rw [if_neg pos,Nat.add_zero,gramIn_zero h pos,← ih,and_iff_right tail]
    exact ⟨fun e => (h e.1).elim,fun e => (h (gramIn_valid G e)).elim⟩

assert_kernel_only positivePivots_iff
end TetraStereo.Combinatorics.Universal.Mode
