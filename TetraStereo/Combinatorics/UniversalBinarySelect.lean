import TetraStereo.Combinatorics.UniversalBinaryCompact

namespace TetraStereo.Combinatorics.Universal.Binary

namespace Select
open Energy.ComponentCount
variable {X P : Type}

open Filter Topology
/-!
# Uniform real choice for each single parameter assignment

Maximize the margin, then each coordinate. A leading margin handles
unbounded fibers and strict constraints at once. The variable order
and syntax affect which point is chosen.
-/

theorem eventual_box (xs : List X) (x : X → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ xs,
      -1 ≤ 1 / ((n:ℝ)+1) * x i ∧ 1 / ((n:ℝ)+1) * x i ≤ 1 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have t : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1) * x i) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (x i))
    filter_upwards [ih,t.eventually (Icc_mem_nhds (by norm_num : (-1:ℝ)<0)
      (by norm_num : (0:ℝ)<1))] with n tail now
    intro j m
    rcases List.mem_cons.mp m with rfl|h
    · exact now
    exact tail j h

theorem room_nonempty (xs : List X) (full : ∀ i, i ∈ xs)
    (f : Formula (X ⊕ P)) (p : P → ℝ) :
    (fiber (room xs f) p).Nonempty ↔ (fiber f p).Nonempty := by
  constructor
  · rintro ⟨x,h⟩
    have data := (room_iff xs full f p x).mp h
    have ok := Positive.safe_implies _ _ data.1.1 data.2.2
    rw [Positive.positive_iff,if_pos rfl] at ok
    exact ⟨fun i => x (some i),ok⟩
  rintro ⟨x,hx⟩
  have m : (positive f true).Holds (Sum.elim x p) :=
    (Positive.positive_iff _ _ _).mpr hx
  obtain ⟨n,hs,box⟩ := ((Positive.eventually_safe _ _ m).and (eventual_box xs x)).exists
  refine ⟨fun o => o.elim (1/((n:ℝ)+1)) x, (room_iff xs full f p _).mpr ?_⟩
  exact ⟨⟨show 0 < 1/((n:ℝ)+1) by positivity,
    (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)⟩,
    fun i => box i (full i),hs⟩

def order (xs : List X) := none :: xs.map some

theorem order_full (xs : List X) (full : ∀ i, i ∈ xs) : ∀ i, i ∈ order xs := by
  rintro (_|i) <;> simp [order,full]

variable [DecidableEq X] [DecidableEq P]

def select (xs : List X) (f : Formula (X ⊕ P)) :=
  best (order xs) (room xs f)

theorem selected {xs : List X} (full : ∀ i, i ∈ xs) {f : Formula (X ⊕ P)} {p : P → ℝ}
    {x : Option X → ℝ} (h : x ∈ fiber (select xs f) p) :
    (fun i => x (some i)) ∈ fiber f p := by
  have ok := ((best_iff _ (order_full _ full) _ _ _).mp h).1
  have g := (room_iff xs full f p x).mp ok
  have a := Positive.safe_implies _ _ g.1.1 g.2.2
  rw [Positive.positive_iff,if_pos rfl] at a
  exact a

theorem select_iff (xs : List X) (full : ∀ i, i ∈ xs)
    (f : Formula (X ⊕ P)) (p : P → ℝ) :
    (fiber f p).Nonempty ↔ ∃! x, x ∈ fiber (select xs f) p := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (room_nonempty xs full f p).mpr h
    obtain ⟨pos,small⟩ := ((room_iff xs full f p x).mp hx).1
    obtain ⟨y,⟨hy,low⟩,top⟩ := compact_first (order xs)
      (room_compact xs full f p pos small) ⟨x,hx,le_refl (x none)⟩
    have bestY : first (fiber (room xs f) p) (order xs) y := by
      refine ⟨hy,fun z hz aheadZ => top z ⟨hz,?_⟩ aheadZ⟩
      change x none ≤ y none at low
      change x none ≤ z none
      rcases aheadZ with l|⟨e,_⟩
      · exact low.trans l.le
      exact low.trans e.le
    have allY := order_full xs full
    exact ⟨y,(best_iff _ allY _ _ _).mpr bestY,
      fun _ h => unique allY ((best_iff _ allY _ _ _).mp h) bestY⟩
  rintro ⟨z,h,_⟩
  exact ⟨_,selected full h⟩

assert_kernel_only selected
assert_kernel_only select_iff
end Select
end TetraStereo.Combinatorics.Universal.Binary
