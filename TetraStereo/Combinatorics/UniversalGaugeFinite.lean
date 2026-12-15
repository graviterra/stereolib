import TetraStereo.Combinatorics.UniversalGaugePalette

/-! # Exact finite-state minimax with comparison accounting

The output either contains an optimal assignment on all sites or reports
that some site has no state. The meter covers the scalar comparison work
of the binary subproblems and the final choice among them.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge
open Relation
variable {I A W : Type}

namespace Palette
variable {n : ℕ} {o : Ops W} {val : W → ℝ} {ε : ℝ}

abbrev Candidate (n : ℕ) (A W : Type) := W × (Fin n → A)
abbrev Result (n : ℕ) (A W : Type) := Option (Candidate n A W) × ℕ

def keep (o : Ops W) (b : Candidate n A W) : Option (Candidate n A W) → Candidate n A W
  | none => b
  | some d => if o.le b.1 d.1 then b else d

def Under (val : W → ℝ) (ε : ℝ) (r : Option (Candidate n A W)) :=
  ∃ z, r = some z ∧ val z.1 ≤ ε

theorem keep_le (h : Interprets o val) (b : Candidate n A W) (r : Option (Candidate n A W)) :
    val (keep o b r).1 ≤ ε ↔ val b.1 ≤ ε ∨ Under val ε r := by
  cases r with
  | none => simp [keep,Under]
  | some d =>
    simp only [keep,Under,Option.some.injEq,exists_eq_left',h.le]
    split
    · exact ⟨Or.inl,fun e => e.elim id (le_trans ‹_›)⟩
    exact ⟨Or.inr,fun e => e.elim (le_trans (le_of_not_ge ‹_›)) id⟩

def search (o : Ops W) (rs : List (PairCost n A W)) : List (Box n A) → Result n A W
  | [] => (none,0)
  | b::bs =>
    let tail := search o rs bs
    let now := solveMeter o (rs.map (restrict b))
    let pick := (now.1.1,assign b (bits now.1.2))
    (some (keep o pick tail.1),tail.2 + now.2 + (if tail.1.isSome then 1 else 0))

def optimize (o : Ops W) (rs : List (PairCost n A W)) (P : Fin n → List A) :=
  search o rs (boxes P)

variable {rs : List (PairCost n A W)} {z : Candidate n A W} {P : Fin n → List A}

theorem search_iff (h : Interprets o val) (bs : List (Box n A)) :
    Under val ε (search o rs bs).1 ↔
      0 ≤ ε ∧ ∃ b ∈ bs, ∃ x, All val rs ε (assign b x) := by
  induction bs with
  | nil => simp [search,Under]
  | cons b bs ih =>
    have head : val (solveMeter o (rs.map (restrict b))).1.1 ≤ ε ↔
        0 ≤ ε ∧ ∃ x, All val rs ε (assign b x) := by
      rw [solveMeter_eq,solve_iff h]
      simp only [restrict_iff]
    have some_iff (z : Candidate n A W) : Under val ε (some z) ↔ val z.1 ≤ ε := by simp [Under]
    rw [search]
    simp only [some_iff,keep_le h,ih,head,List.mem_cons,or_and_right,
      exists_or,exists_eq_left,and_or_left]

theorem search_sound (h : Interprets o val) (bs : List (Box n A))
    (out : (search o rs bs).1 = some z) :
    0 ≤ val z.1 ∧ All val rs (val z.1) z.2 ∧ ∃ b ∈ bs, ∃ x, assign b x = z.2 := by
  induction bs with
  | nil => simp [search] at out
  | cons b bs ih =>
    have step := solve_fits h (rs.map (restrict b))
    rw [search] at out
    simp only [solveMeter_eq,Option.some.injEq] at out
    have head (e : ( (solve o (rs.map (restrict b))).1,
        assign b (bits (solve o (rs.map (restrict b))).2)) = z) :
        0 ≤ val z.1 ∧ All val rs (val z.1) z.2 ∧ ∃ a ∈ b::bs, ∃ x, assign a x = z.2 := by
      rw [← e]
      exact ⟨step.1,(restrict_iff _ _ _ _ _).mp step.2,_,List.mem_cons_self,_,rfl⟩
    cases t : (search o rs bs).1 with
    | none => rw [t,keep] at out; exact head out
    | some d =>
      rw [t,keep] at out
      split at out
      · exact head out
      subst d
      obtain ⟨p,q,a,m,x,e⟩ := ih t
      exact ⟨p,q,a,List.mem_cons_of_mem _ m,x,e⟩

theorem optimize_iff (h : Interprets o val) :
    Under val ε (optimize o rs P).1 ↔
      0 ≤ ε ∧ ∃ g, (∀ i, g i ∈ P i) ∧ All val rs ε g := by
  rw [optimize,search_iff h]
  refine and_congr_right' ⟨?_,?_⟩
  · rintro ⟨b,m,x,e⟩
    exact ⟨_,(assemble P _).mpr ⟨b,m,x,rfl⟩,e⟩
  rintro ⟨g,hg,e⟩
  obtain ⟨b,m,x,rfl⟩ := (assemble P g).mp hg
  exact ⟨b,m,x,e⟩

theorem optimize_sound (h : Interprets o val) (out : (optimize o rs P).1 = some z) :
    (∀ i, z.2 i ∈ P i) ∧ All val rs (val z.1) z.2 ∧ 0 ≤ val z.1 := by
  obtain ⟨p,q,t⟩ := search_sound h _ out
  exact ⟨(assemble P _).mpr t,q,p⟩

theorem optimize_none (o : Ops W) (rs : List (PairCost n A W)) (P : Fin n → List A) :
    (optimize o rs P).1 = none ↔ ¬ ∃ g : Fin n → A, ∀ i, g i ∈ P i := by
  have e : (optimize o rs P).1 = none ↔ boxes P = [] := by
    unfold optimize
    cases boxes P <;> simp [search]
  rw [e]
  constructor
  · rintro eq ⟨g,mg⟩
    obtain ⟨b,mb,_⟩ := (assemble P g).mp mg
    simp [eq] at mb
  intro missing
  exact List.eq_nil_iff_forall_not_mem.mpr fun b m =>
    missing ⟨_,(assemble P _).mpr ⟨b,m,fun _ => false,rfl⟩⟩

theorem optimize_bound (o : Ops W) (rs : List (PairCost n A W)) (P : Fin n → List A) :
    (optimize o rs P).2 ≤ ((List.finRange n).map fun i => ((P i).length+1)/2).prod *
      (8*rs.length + 2*(2*n)^3 + 2*(2*n) + 2*n*(2*n) + 1) := by
  rw [optimize,← count_boxes]
  generalize boxes P = bs
  induction bs with
  | nil => simp [search]
  | cons b bs ih =>
    have head := solveMeter_bound o (rs.map (restrict b))
    rw [List.length_map] at head
    rw [search,List.length_cons,Nat.succ_mul]
    simp only
    split <;> omega

assert_kernel_only search_iff
assert_kernel_only search_sound
assert_kernel_only optimize_iff
assert_kernel_only optimize_sound
assert_kernel_only optimize_none
assert_kernel_only optimize_bound
end Palette

end TetraStereo.Combinatorics.UniversalStereo.Gauge
