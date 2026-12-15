import TetraStereo.Combinatorics.HexagonCageRays
import TetraStereo.Combinatorics.HexagonCageSearch

/-!
# The saturated decision procedure on a covering traversal

All three tests are strict and use squared picometres. The search uses
one carbon placement. Its two global senses have the same contacts.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonHydrogen
variable {I : Type}

def tipQ (q : I → P) (i : I) (k : Index I) := q i + (109/154:ℚ) • direction q i k

def gapQ (x y : P) : ℚ := 23716 * dot (x-y) (x-y)

def CapValid (G : I → I → Prop) (q : I → P) : Prop :=
  (∀ i j, i ≠ j → ¬ G i j → 23716 < gapQ (q i) (q j)) ∧
  (∀ i k, OpenRay q i k → ∀ j, i ≠ j → 30361 < gapQ (tipQ q i k) (q j)) ∧
  (∀ i k, OpenRay q i k → ∀ j l, OpenRay q j l → i ≠ j →
    33856 < gapQ (tipQ q i k) (tipQ q j l))

theorem gapQ_eq (x y : P) (f : Axes) (o : V) :
    gap (o + f.act x) (o + f.act y) = (gapQ x y : ℝ) := by
  rw [gap_eq,add_sub_add_left_eq_sub,← f.act_sub,f.act_sq]
  simp [gapQ]

theorem tipQ_eq (q : I → P) (i : I) (k : Index I) (f : Axes) (o : V) :
    tip (pose f o q i) (f.act (direction q i k)) = o + f.act (tipQ q i k) := by
  simp [pose,tip,tipQ,f.act_add,f.act_smul,add_assoc]

variable {G : I → I → Prop} {hands : List (Hand I)} {t : Plan I}

theorem cap_iff (q : I → P) (f : Axes) (o : V) :
    CapValid G q ↔ Capped G (pose f o q) := by
  have openRay (i : I) (k : Index I) (h : OpenRay q i k) :
      Missing (pose f o q) i (f.act (direction q i k)) :=
    (open_iff q f o i _).mpr ⟨k,h,rfl⟩
  constructor
  · rintro ⟨cc,ch,hh⟩
    constructor
    · intro i j hn he
      unfold pose
      rw [gapQ_eq]
      exact_mod_cast cc i j hn he
    · intro i r hi j hn
      obtain ⟨k,hk,rfl⟩ := (open_iff q f o i r).mp hi
      rw [tipQ_eq,pose,gapQ_eq]
      exact_mod_cast ch i k hk j hn
    intro i r hi j s hj hn
    obtain ⟨k,hk,rfl⟩ := (open_iff q f o i r).mp hi
    obtain ⟨l,hl,rfl⟩ := (open_iff q f o j s).mp hj
    rw [tipQ_eq,tipQ_eq,gapQ_eq]
    exact_mod_cast hh i k hk j l hl hn
  intro h
  refine ⟨?_,?_,?_⟩
  · intro i j hn he
    have u := h.cc i j hn he
    unfold pose at u
    rw [gapQ_eq] at u
    exact_mod_cast u
  · intro i k hk j hn
    have u := h.ch i _ (openRay i k hk) j hn
    rw [tipQ_eq,pose,gapQ_eq] at u
    exact_mod_cast u
  intro i k hk j l hl hn
  have u := h.hh i _ (openRay i k hk) j _ (openRay j l hl) hn
  rw [tipQ_eq,tipQ_eq,gapQ_eq] at u
  exact_mod_cast u

variable [Fintype I] [DecidableEq I] [DecidableRel G]

instance capValidDecidable (q : I → P) : Decidable (CapValid G q) := by
  unfold CapValid
  refine @instDecidableAnd _ _ (by infer_instance) (@instDecidableAnd _ _ ?_ ?_)
  · exact each fun _ => each fun _ => guarded fun _ => each fun _ => guarded fun _ => by infer_instance
  exact each fun _ => each fun _ => guarded fun _ => each fun _ => each fun _ =>
    guarded fun _ => guarded fun _ => by infer_instance

def solveCapped (G : I → I → Prop) [DecidableRel G] (t : Plan I)
    (hands : List (Hand I)) : Bool :=
  let q := place t (forced G)
  accepts G hands q && decide (CapValid G q)

theorem solveCapped_iff (c : Cover G t) :
    solveCapped G t hands = true ↔ ∃ p, Model G hands p ∧ Capped G p := by
  simp only [solveCapped,Bool.and_eq_true,decide_eq_true_eq,accepts_iff]
  constructor
  · rintro ⟨⟨f,o,m⟩,h⟩
    exact ⟨_,m,(cap_iff _ f o).mp h⟩
  rintro ⟨p,m,h⟩
  obtain ⟨f,o,rfl⟩ := h.one_branch m c
  exact ⟨⟨f,o,m⟩,(cap_iff _ f o).mpr h⟩

assert_kernel_only cap_iff
assert_kernel_only solveCapped_iff

end TetraStereo.Combinatorics.HexagonCage
