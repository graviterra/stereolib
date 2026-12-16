import TetraStereo.Combinatorics.UniversalMolPortFinite

/-!
# A finite schedule of every permitted return observation

The input is a complete alphabet of signed moves. Order and repeats
are allowed. This reference enumeration prioritizes coverage and has
no practical large-instance complexity guarantee.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

variable {A X : Type}

def upto (letters : List X) : ℕ → List (List X)
  | 0 => [[]]
  | k+1 => [] :: letters.flatMap (fun a => (upto letters k).map (a :: ·))

theorem mem_upto (letters : List X) (k : ℕ) (w : List X) :
    w ∈ upto letters k ↔ w.length ≤ k ∧ ∀ a ∈ w, a ∈ letters := by
  induction k generalizing w with
  | zero => cases w <;> simp [upto]
  | succ k ih =>
    cases w with
    | nil => simp [upto]
    | cons x w =>
      rw [List.forall_mem_cons]
      simp only [upto,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map,
        List.cons.injEq,ih,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨_,m,_,⟨l,h⟩,rfl,rfl⟩
        exact ⟨l,m,h⟩
      · rintro ⟨l,m,h⟩
        exact ⟨x,m,w,⟨l,h⟩,rfl,rfl⟩

def volume (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1 + a * volume a k

theorem length_upto (letters : List X) (k : ℕ) :
    (upto letters k).length = volume letters.length k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [upto,List.length_cons,volume,add_comm]
    congr 1
    have count (xs : List X) :
        (xs.flatMap (fun a => (upto letters k).map (a :: ·))).length =
          xs.length * volume letters.length k := by
      induction xs with
      | nil => simp
      | cons a xs tail =>
        rw [List.flatMap_cons,List.length_append,List.length_map,ih,tail,List.length_cons,
          Nat.succ_mul,add_comm]
    exact count letters

def schedule (letters : List (A × Bool)) (n k : ℕ) :=
  if n = 0 then [[]] else upto (upto letters (2*n^2-1)) k

theorem schedule_length (letters : List (A × Bool)) (n k : ℕ) :
    (schedule letters n k).length =
      if n = 0 then 1 else volume (volume letters.length (2*n^2-1)) k := by
  unfold schedule
  split <;> simp [length_upto]

theorem scheduled (letters : List (A × Bool)) (full : ∀ a, a ∈ letters)
    (n k : ℕ) (ws : List (Word A)) : ws ∈ schedule letters n k ↔ Joint.Short n k ws := by
  by_cases e : n = 0
  · cases ws with
    | nil => simp [schedule,e,Joint.Short]
    | cons w ws =>
      simp [schedule,e,Joint.Short]
      exact fun _ => ⟨w,fun h => (h rfl).elim⟩
  have h : 0 < 2*n^2 := Nat.mul_pos (by decide) (pow_pos (Nat.pos_of_ne_zero e) 2)
  simp only [schedule,if_neg e,mem_upto,full,implies_true,and_true,Joint.Short]
  exact and_congr_right' (forall_congr' fun _ => forall_congr' fun _ => by omega)

assert_kernel_only mem_upto
assert_kernel_only length_upto
assert_kernel_only scheduled
assert_kernel_only schedule_length
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

