import TetraStereo.Combinatorics.UniversalPathDenominator

/-!
# Sound simultaneous elimination over intersecting cycle lists

Each round filters every cycle using the same previously fixed bits.
A bit forced off by just one cycle can be removed in every cycle in
the next round. The arguments apply after any number of rounds and
do not require a basis or disjointness. An unremoved bit need not be
realizable.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Denominator

variable {I G : Type} [Group G] {d : G → ℕ} {F : I → G}
  {L : List I} {u fixed : I → Bool} {a : I → ℕ} {basis : List (List I)}

def Sound (fixed u : I → Bool) := ∀ i, fixed i = true → u i = false

def free (fixed : I → Bool) (L : List I) := L.filter fun i => !(fixed i)

theorem keep_product (ok : Sound fixed u) (F : I → G) (L : List I) :
    word F (free fixed L) u = word F L u := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    cases eq : fixed i
    · have cons : free fixed (i::L) = i :: free fixed L := by simp [free,eq]
      rw [cons]
      exact congrArg (fun z => (if u i then F i else 1) * z) ih
    have drop : free fixed (i::L) = free fixed L := by simp [free,eq]
    rw [drop,ih]
    simp [word,ok i eq]

variable [DecidableEq I]

def exclude (a : I → ℕ) (L : List I) (i : I) :=
  weight a L % (a i * a i) != 0

theorem exclude_sound {i : I} (mem : i ∈ L) (pass : exclude a L i = true) :
    ¬ a i ∣ weight a (L.erase i) := by
  intro dvd
  have sq : a i * a i ∣ weight a L := by
    unfold weight
    rw [← List.prod_map_erase a mem]
    exact Nat.mul_dvd_mul (dvd_refl _) dvd
  simp [exclude,Nat.mod_eq_zero_of_dvd sq] at pass

def step (a : I → ℕ) (basis : List (List I)) (fixed : I → Bool) (i : I) : Bool :=
  fixed i || basis.any fun L =>
    let R := free fixed L
    decide (i ∈ R) && exclude a R i

def rounds (a : I → ℕ) (basis : List (List I)) : ℕ → I → Bool
  | 0 => fun _ => false
  | t+1 => step a basis (rounds a basis t)

theorem step_sound (h : Law d) (closed : ∀ L ∈ basis, word F L u = 1) (ok : Sound fixed u) :
    Sound (step (d ∘ F) basis fixed) u := by
  intro i hit
  simp only [step,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hit
  rcases hit with old | ⟨L,mem,inside,pass⟩
  · exact ok i old
  cases on : u i
  · rfl
  have still := (keep_product ok F L).trans (closed L mem)
  exact (exclude_sound inside pass (closure h inside on still)).elim

theorem rounds_sound (h : Law d) (closed : ∀ L ∈ basis, word F L u = 1) (t : ℕ) :
    Sound (rounds (d ∘ F) basis t) u := by
  induction t with
  | zero => simp [Sound,rounds]
  | succ t ih => exact step_sound h closed ih

theorem reduced_iff (h : Law d) (t : ℕ) :
    (∀ L ∈ basis, word F L u = 1) ↔
      Sound (rounds (d ∘ F) basis t) u ∧
        ∀ L ∈ basis, word F (free (rounds (d ∘ F) basis t) L) u = 1 := by
  constructor
  · intro closed
    have ok := rounds_sound h closed t
    exact ⟨ok,fun L mem => (keep_product ok F L).trans (closed L mem)⟩
  rintro ⟨ok,closed⟩ L mem
  exact (keep_product ok F L).symm.trans (closed L mem)

/-- Check both exclusion from identity products and full product separation.
The positive-denominator check licenses exact division by the pivot. -/
def check (a : I → ℕ) (L : List I) :=
  L.all fun i => decide (0 < a i) && exclude a L i &&
    ((weight a L / a i)^2 % a i != 0)

theorem check_sound (pass : check a L = true) : Excludes a L ∧ Separates a L := by
  simp only [check,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at pass
  refine ⟨fun i mem => exclude_sound mem (pass i mem).1.2,?_⟩
  intro i mem dvd
  have off := (pass i mem).2
  have divide : weight a L / a i = weight a (L.erase i) := by
    unfold weight
    rw [← List.prod_map_erase a mem,Nat.mul_div_cancel_left _ (pass i mem).1.1]
  simp [divide,Nat.mod_eq_zero_of_dvd dvd] at off

assert_kernel_only keep_product
assert_kernel_only exclude_sound
assert_kernel_only step_sound
assert_kernel_only rounds_sound
assert_kernel_only reduced_iff
assert_kernel_only check_sound
end TetraStereo.Combinatorics.UniversalStereo.Path.Denominator
