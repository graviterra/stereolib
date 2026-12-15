import TetraStereo.Combinatorics.UniversalPlaneData

/-!
# Propagation of local information along a chain of sites

Each witness walk only needs usable consecutive interior quadruples. It
need not be a shortest walk and different endpoint pairs may use unrelated
walks. A simultaneous pass expands radius r to 2r−3. Four consecutive
common neighbors fit in the overlap even at this extreme separation.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

variable {I : Type} {E R T : I → I → Prop} {B : I → I → I → I → Prop}
  {S : I → I → I → I → I → Prop} {v : ℕ → I} {n k : ℕ}

/-- Indices 0 through n are used. Values beyond n may be arbitrary. -/
def Walk (E : I → I → Prop) (v : ℕ → I) (n : ℕ) :=
  ∀ i : ℕ, i < n → E (v i) (v (i+1))

def Window (R : I → I → Prop) (k : ℕ) (v : ℕ → I) (n : ℕ) :=
  ∀ i j : ℕ, i ≤ n → j ≤ n → i ≤ j+k → j ≤ i+k → R (v i) (v j)

def Bases (B : I → I → I → I → Prop) (v : ℕ → I) (n : ℕ) :=
  ∀ i : ℕ, i+5 ≤ n → B (v (i+1)) (v (i+2)) (v (i+3)) (v (i+4))

def Seams (S : I → I → I → I → I → Prop) (v : ℕ → I) (n : ℕ) :=
  ∀ i : ℕ, i+4 ≤ n → S (v i) (v (i+1)) (v (i+2)) (v (i+3)) (v (i+4))

/-- The bridge rule reads only old pairs. It may write into a new relation. -/
def Bridge (R T : I → I → Prop) (B : I → I → I → I → Prop) :=
  ∀ x y a b c d, B a b c d →
    (∀ i ∈ [a,b,c,d], ∀ j ∈ [a,b,c,d], R i j) →
    (∀ i ∈ [a,b,c,d], R x i) → (∀ i ∈ [a,b,c,d], R y i) → T x y

abbrev Rule (R : I → I → Prop) (B : I → I → I → I → Prop) := Bridge R R B

def Rule3 (R : I → I → Prop) (S : I → I → I → I → I → Prop) :=
  ∀ x y a b c, S x a b c y →
    (∀ i ∈ [a,b,c], ∀ j ∈ [a,b,c], R i j) →
    (∀ i ∈ [a,b,c], R x i) → (∀ i ∈ [a,b,c], R y i) → R x y

/-- An oriented five-site condition supplies the missing fourth step. -/
theorem upgrade (sym : ∀ x y, R x y → R y x) (step : Rule3 R S) (short : Window R 3 v n)
    (good : Seams S v n) : Window R 4 v n := by
  have up (i : ℕ) (hi : i+4 ≤ n) : R (v i) (v (i+4)) := by
    apply step _ _ _ _ _ (good i hi)
    all_goals
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      repeat' first | constructor | apply short <;> omega
  intro i j hi hj ij ji
  rcases show j = i+4 ∨ i = j+4 ∨ i ≤ j+3 ∧ j ≤ i+3 by omega with e | e | ⟨h,g⟩
  · subst j
    exact up i hj
  · subst i
    exact sym _ _ (up j hi)
  exact short _ _ hi hj h g

def Parallel (R T : I → I → Prop) (B : I → I → I → I → Prop) :=
  (∀ i j, R i j → T i j) ∧ Bridge R T B

private theorem internal (short : Window R k v n) (large : 4 ≤ k)
    {i j : ℕ} (hj : j ≤ n) (gap : i+k < j) (stop : j ≤ i+(2*k-3))
    (good : Bases B v n) :
    ∃ a b c d, B a b c d ∧
      (∀ x ∈ [a,b,c,d], ∀ y ∈ [a,b,c,d], R x y) ∧
      (∀ x ∈ [a,b,c,d], R (v i) x) ∧ (∀ x ∈ [a,b,c,d], R (v j) x) := by
  let t := j-k-1
  refine ⟨_,_,_,_,good t (by unfold t; omega),?_,?_,?_⟩
  all_goals
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    unfold t
    repeat' first | constructor | apply short <;> omega

theorem expand (step : Parallel R T B) (short : Window R k v n)
    (good : Bases B v n) (large : 4 ≤ k) : Window T (2*k-3) v n := by
  intro i j hi hj ij ji
  rcases show i+k < j ∨ j+k < i ∨ i ≤ j+k ∧ j ≤ i+k by omega with h | h | ⟨h,g⟩
  · obtain ⟨a,b,c,d,basis,inner,left,right⟩ := internal short large hj h ji good
    exact step.2 _ _ a b c d basis inner left right
  · obtain ⟨a,b,c,d,basis,inner,left,right⟩ := internal short large hi h ij good
    exact step.2 _ _ a b c d basis inner right left
  exact step.1 _ _ (short i j hi hj h g)

theorem rounds {P : ℕ → I → I → Prop} (step : ∀ t, Parallel (P t) (P (t+1)) B)
    (short : Window (P 0) 4 v n) (good : Bases B v n) (t : ℕ) :
    Window (P t) (3+2^t) v n := by
  induction t with
  | zero => exact short
  | succ t ih =>
    have pos : 0 < (2:ℕ)^t := by positivity
    rw [show 3+2^(t+1) = 2*(3+2^t)-3 by rw [pow_succ]; omega]
    exact expand (step t) ih good (by omega)

theorem close (step : Rule R B) (short : Window R 4 v n) (good : Bases B v n) :
    R (v 0) (v n) := by
  have h := rounds (P := fun _ => R) (B := B) (fun _ => ⟨fun _ _ h => h,step⟩) short good n
  have lt := n.lt_two_pow_self
  exact h 0 n (Nat.zero_le _) le_rfl (by omega) (by omega)

/-- Local readings use unordered pairs even on an oriented walk. -/
def Near (E : I → I → Prop) (k : ℕ) (x y : I) :=
  ∃ m : ℕ, m ≤ k ∧ ∃ w : ℕ → I, Walk E w m ∧
    ((w 0 = x ∧ w m = y) ∨ (w 0 = y ∧ w m = x))

def Cover (E : I → I → Prop) (B : I → I → I → I → Prop) :=
  ∀ x y : I, ∃ (n : ℕ) (v : ℕ → I), Walk E v n ∧ Bases B v n ∧ v 0 = x ∧ v n = y

def SignedCover (E : I → I → Prop) (B : I → I → I → I → Prop)
    (S : I → I → I → I → I → Prop) :=
  ∀ x y : I, ∃ (n : ℕ) (v : ℕ → I), Walk E v n ∧ Bases B v n ∧ Seams S v n ∧
    v 0 = x ∧ v n = y

private theorem subwalk (walk : Walk E v n) (i j : ℕ) (ij : i ≤ j) (hj : j ≤ n) :
    ∃ w : ℕ → I, Walk E w (j-i) ∧ w 0 = v i ∧ w (j-i) = v j := by
  refine ⟨fun t => v (i+t),?_,rfl,?_⟩
  · intro t ht
    exact walk (i+t) (by omega)
  exact congrArg v (Nat.add_sub_of_le ij)

theorem near_window (walk : Walk E v n) : Window (Near E k) k v n := by
  intro i j hi hj a b
  rcases le_total i j with h | h
  · obtain ⟨w,p,x,y⟩ := subwalk walk i j h hj
    exact ⟨j-i,by omega,w,p,.inl ⟨x,y⟩⟩
  obtain ⟨w,p,x,y⟩ := subwalk walk j i h hi
  exact ⟨i-j,by omega,w,p,.inr ⟨x,y⟩⟩

theorem read_window (read : ∀ i j, Near E k i j → R i j)
    (walk : Walk E v n) : Window R k v n :=
  fun i j hi hj h g => read _ _ (near_window walk i j hi hj h g)

theorem all_pairs (step : Rule R B) (read : ∀ i j, Near E 4 i j → R i j)
    (cover : Cover E B) : ∀ i j, R i j := by
  intro i j
  obtain ⟨n,v,walk,good,rfl,rfl⟩ := cover i j
  exact close step (read_window read walk) good

theorem signed_pairs (sym : ∀ x y, R x y → R y x) (step : Rule R B) (step3 : Rule3 R S)
    (read : ∀ i j, Near E 3 i j → R i j) (cover : SignedCover E B S) : ∀ i j, R i j := by
  intro i j
  obtain ⟨n,v,walk,good,seams,rfl,rfl⟩ := cover i j
  exact close step (upgrade sym step3 (read_window read walk) seams) good

assert_kernel_only upgrade
assert_kernel_only expand
assert_kernel_only rounds
assert_kernel_only close
assert_kernel_only near_window
assert_kernel_only read_window
assert_kernel_only all_pairs
assert_kernel_only signed_pairs
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
