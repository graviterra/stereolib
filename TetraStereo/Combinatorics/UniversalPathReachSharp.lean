import TetraStereo.Combinatorics.UniversalPathReach

/-!
# Sharp synchronous propagation on a finite path

Start with all pairs at most k steps apart. Allow every quadruple of
distinct interior or exterior witnesses, even if geometric degeneracy
would actually disqualify it. For k ≥ 3 the exact radius after t passes
is 3 + (k−3) 2^t. In particular the unsigned radius-three problem stalls
and radius four gives the sharp logarithmic schedule for this rule.

This lower bound is specific to the simultaneous four-witness update.
It does not constrain an algorithm that uses another inference rule.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

variable {I : Type}

def Distinct4 (a b c d : I) :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- A maximal pass retains all known entries and accepts every admissible bridge. -/
def Full (R : I → I → Prop) (x y : I) :=
  R x y ∨ ∃ a b c d, Distinct4 a b c d ∧
    (∀ i ∈ [a,b,c,d], ∀ j ∈ [a,b,c,d], R i j) ∧
    (∀ i ∈ [a,b,c,d], R x i) ∧ (∀ i ∈ [a,b,c,d], R y i)

theorem full_parallel (R : I → I → Prop) : Parallel R (Full R) Distinct4 :=
  ⟨fun _ _ h => .inl h,fun _ _ a b c d h p q r => .inr ⟨a,b,c,d,h,p,q,r⟩⟩

theorem full_mono {R T : I → I → Prop} (sub : ∀ i j, R i j → T i j) :
    ∀ i j, Full R i j → Full T i j := by
  rintro i j (known | ⟨a,b,c,d,good,inside,left,right⟩)
  · exact .inl (sub _ _ known)
  exact .inr ⟨a,b,c,d,good,fun x hx y hy => sub _ _ (inside x hx y hy),
    fun x hx => sub _ _ (left x hx),fun x hx => sub _ _ (right x hx)⟩

/-- The path has n edges and the n+1 labels 0 through n. -/
def Line (n k i j : ℕ) :=
  i ≤ n ∧ j ≤ n ∧ i ≤ j+k ∧ j ≤ i+k

private theorem span4 {i j k a b c d : ℕ} (good : Distinct4 a b c d)
    (left : ∀ x ∈ [a,b,c,d], x ≤ i+k) (right : ∀ x ∈ [a,b,c,d], j ≤ x+k) :
    j+3 ≤ i+2*k := by
  unfold Distinct4 at good
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    at left right
  omega

theorem full_line (n k : ℕ) (large : 3 ≤ k) :
    Full (Line n k) = Line n (2*k-3) := by
  funext i j
  apply propext
  constructor
  · rintro (known | ⟨a,b,c,d,good,_,left,right⟩)
    · unfold Line at *
      omega
    have lo := span4 good (fun x h => (left x h).2.2.2) (fun x h => (right x h).2.2.1)
    have hi := span4 good (fun x h => (right x h).2.2.2) (fun x h => (left x h).2.2.1)
    exact ⟨(left a List.mem_cons_self).1,(right a List.mem_cons_self).1,by omega,by omega⟩
  rintro ⟨hi,hj,p,q⟩
  rcases eq_or_lt_of_le large with eq | gt
  · exact .inl ⟨hi,hj,by omega,by omega⟩
  have bases : Bases Distinct4 id n := by
    intro t _
    simp only [id,Distinct4]
    omega
  have old : Window (Line n k) k id n := fun _ _ h g l r => ⟨h,g,l,r⟩
  exact expand (full_parallel _) old bases gt i j hi hj p q

def linePasses (n k : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0 => Line n k
  | t+1 => Full (linePasses n k t)

theorem line_radius (n k t : ℕ) (large : 3 ≤ k) :
    linePasses n k t = Line n (3+(k-3)*2^t) := by
  induction t with
  | zero => rw [linePasses,pow_zero,mul_one,Nat.add_sub_of_le large]
  | succ t ih =>
    rw [linePasses,ih,full_line _ _ (by omega),pow_succ,← mul_assoc]
    congr 1
    omega

/-- Every step using a subset of the four-witness rule obeys the same upper bound. -/
theorem no_faster {P : ℕ → ℕ → ℕ → Prop} {n k : ℕ} (large : 3 ≤ k)
    (start : ∀ x y, P 0 x y → Line n k x y)
    (step : ∀ t x y, P (t+1) x y → Full (P t) x y) (t i j : ℕ) (h : P t i j) :
    Line n (3+(k-3)*2^t) i j := by
  rw [← line_radius n k t large]
  induction t generalizing i j with
  | zero => exact start i j h
  | succ t ih => exact full_mono ih i j (step t i j h)

theorem radius_three (n t : ℕ) : linePasses n 3 t = Line n 3 := by
  simp [line_radius n 3 t le_rfl]

theorem exact_rounds (n t : ℕ) :
    linePasses n 4 t 0 n ↔ n ≤ 3+2^t := by
  simp [line_radius n 4 t (by decide),Line]

assert_kernel_only full_parallel
assert_kernel_only full_mono
assert_kernel_only full_line
assert_kernel_only line_radius
assert_kernel_only no_faster
assert_kernel_only radius_three
assert_kernel_only exact_rounds
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
