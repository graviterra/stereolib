import TetraStereo.Combinatorics.UniversalNoiseThreshold

/-!
# Reachability of languages whose reports can overlap

A list of allowed intermediate vertices gives a finite transitive
closure circuit. The same construction works before the noise radius
is fixed, on formulas with one free real variable.
-/
namespace TetraStereo.Combinatorics.Universal.Design
open Cell
variable {A : Type}

def via (E : A → A → Prop) : List A → A → A → Prop
  | [], a, b => E a b
  | k :: ks, a, b => via E ks a b ∨ (via E ks a k ∧ via E ks k b)

variable {E G : A → A → Prop} {a b c : A}

theorem via_mono (h : ∀ i j, E i j → G i j) (ks : List A) :
    via E ks a b → via G ks a b := by
  induction ks generalizing a b with
  | nil => exact h _ _
  | cons k ks ih =>
    rintro (e | ⟨x,y⟩)
    · exact Or.inl (ih e)
    · exact Or.inr ⟨ih x,ih y⟩

theorem via_edge (ks : List A) (h : E a b) : via E ks a b := by
  induction ks with
  | nil => exact h
  | cons k ks ih => exact Or.inl ih

theorem via_symm (h : ∀ i j, E i j → E j i) (ks : List A) :
    via E ks a b → via E ks b a := by
  induction ks generalizing a b with
  | nil => exact h _ _
  | cons k ks ih =>
    rintro (e | ⟨x,y⟩)
    · exact Or.inl (ih e)
    · exact Or.inr ⟨ih y,ih x⟩

theorem via_join {ks : List A} (mem : b ∈ ks) :
    via E ks a b → via E ks b c → via E ks a c := by
  induction ks generalizing a c with
  | nil => simp at mem
  | cons k ks ih =>
    simp only [via]
    rcases List.mem_cons.mp mem with rfl|hb
    · tauto
    rintro (ab | ⟨ak,kb⟩) (bc | ⟨bk,kc⟩)
    · exact Or.inl (ih hb ab bc)
    · exact Or.inr ⟨ih hb ab bk,kc⟩
    · exact Or.inr ⟨ak,ih hb kb bc⟩
    · exact Or.inr ⟨ak,kc⟩

theorem via_constant {Y : Type} (q : A → Y) (h : ∀ i j, E i j → q i = q j) (ks : List A) :
    via E ks a b → q a = q b := by
  induction ks generalizing a b with
  | nil => exact h _ _
  | cons k ks ih =>
    rintro (e | ⟨x,y⟩)
    · exact ih e
    · exact (ih x).trans (ih y)

def paths (edges : A → A → Formula Unit) : List A → A → A → Formula Unit
  | [], a, b => edges a b
  | k :: ks, a, b =>
    .or (paths edges ks a b) (.and (paths edges ks a k) (paths edges ks k b))

theorem paths_iff (edges : A → A → Formula Unit) (ks : List A) (a b : A) (r : ℝ) :
    r ∈ ray (paths edges ks a b) ↔ via (fun i j => r ∈ ray (edges i j)) ks a b := by
  induction ks generalizing a b with
  | nil => rfl
  | cons k ks ih =>
    rw [paths,via,← ih,← ih,← ih]
    rfl

theorem paths_up (edges : A → A → Formula Unit)
    (h : ∀ i j, Upward (edges i j)) (ks : List A) (a b : A) :
    Upward (paths edges ks a b) := by
  intro r s le
  rw [paths_iff,paths_iff]
  exact via_mono (fun i j => h i j r s le) _

theorem paths_bottom (edges : A → A → Formula Unit)
    (h : ∀ i j, ∀ r ∈ ray (edges i j), 0 ≤ r) (ks : List A) (a b : A) :
    BddBelow (ray (paths edges ks a b)) := by
  refine ⟨0,?_⟩
  induction ks generalizing a b with
  | nil => exact fun {r} hr => h a b r hr
  | cons k ks ih =>
    intro r hr
    rcases (show r ∈ ray (paths edges ks a b) ∨
      (r ∈ ray (paths edges ks a k) ∧ r ∈ ray (paths edges ks k b)) from hr) with e|e
    · exact ih a b e
    · exact ih a k e.1

theorem threshold_of (g : Formula Unit) (up : Upward g) (hb : BddBelow (ray g)) :
    Choice.Rate.Answer (ray g) (classify g) (rootCode g) := by
  cases h : classify g with
  | unreachable => exact (classify_unreachable_iff _).mp h
  | attained =>
    have m := (classify_attained_iff_mem g up hb).mp h
    exact ⟨_,rootCode_spec g up ⟨_,m⟩ hb,(classify_attained_iff g up hb).mp h⟩
  | unattained =>
    have m := (classify_unattained_iff_notMem g up hb).mp h
    exact ⟨_,rootCode_spec g up m.1 hb,(classify_unattained_iff g up hb).mp h⟩

assert_kernel_only via_mono
assert_kernel_only via_join
assert_kernel_only via_constant
assert_kernel_only paths_iff
assert_kernel_only paths_up
assert_kernel_only paths_bottom
assert_kernel_only threshold_of
end TetraStereo.Combinatorics.Universal.Design
