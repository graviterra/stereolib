import TetraStereo.Combinatorics.UniversalGaugeChain
import TetraStereo.Combinatorics.UniversalGaugeOrdinary

/-! # One named arm per methyl in two fixed placements

The reference length on every edge is measured on one common frame.
Both metrics recover exactly the colorings of the input graph. Even the
cyclic-shift witnesses are in bijection with those colorings. The pairs
are deliberately long range. The ordinary tolerance scales as 1/n.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {ρ ε : ℝ} {x y : Node (Fin n)}

def refAtom (ρ : ℝ) (x : Node (Fin n)) := start ρ (place x) x.2
def movAtom (ρ : ℝ) (x : Node (Fin n)) (c : Color) := tip 2 ρ (place x) c

def gap (square : Bool) (ρ : ℝ) (x y : Node (Fin n)) (c d : Color) :=
  let u := ‖refAtom ρ x - refAtom ρ y‖
  let v := ‖movAtom ρ x c - movAtom ρ y d‖
  if square then |u^2 - v^2| else |u - v|

def Window (square : Bool) (n : ℕ) (ρ ε : ℝ) : Prop :=
  if square then (8/3)*ρ^2 ≤ ε ∧ ε < (16/3)*ρ^2
  else ρ^2/(9*↑(20*n)) ≤ ε ∧ ε < ρ^2/(6*↑(20*n))

def limit (square : Bool) (n : ℕ) (ρ : ℝ) :=
  if square then 4*ρ^2 else ρ^2/(7*↑(20*n))

theorem limit_mem (hn : 0 < n) (h : ρ ∈ Set.Ioc (0:ℝ) 1) (square : Bool) :
    Window square n ρ (limit square n ρ) := by
  cases square
  · exact ordinary_threshold (by omega : 1 ≤ 20*n) h
  change (8/3)*ρ^2 ≤ 4*ρ^2 ∧ 4*ρ^2 < (16/3)*ρ^2
  constructor <;> linarith [sq_pos_of_pos h.1]

theorem gap_iff {square : Bool} (h : ρ ∈ Set.Ioc (0:ℝ) 1)
    (w : Window square n ρ ε) (a : Allowed x.2 y.2) (c d : Color) :
    gap square ρ x y c d ≤ ε ↔ Correct x.2 y.2 c d := by
  have sep := phase_gap a c d
  have good : |weight x.2 y.2 - delta c d| ≤ 8/3 ↔ Correct x.2 y.2 c d := by
    rcases sep with ⟨p,q⟩|⟨p,q⟩
    · exact iff_of_true q p
    exact iff_of_false (by linarith) p
  cases square
  · have space := place_spacing (x := x) (y := y) a
    have ha : weight x.2 y.2 ∈ Set.Icc (0:ℝ) 8 := by
      rcases a with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> norm_num [weight]
    have hb : delta c d ∈ Set.Icc (0:ℝ) 8 := by unfold delta; split <;> norm_num
    have size : 1 ≤ 20*n := by have := x.1.isLt; omega
    change ρ^2/(9*↑(20*n)) ≤ ε ∧ ε < ρ^2/(6*↑(20*n)) at w
    have e := (ordinary_band_iff size h space.1 space.2 ha hb
      (sep.imp And.right And.right) w.1 w.2).trans good
    rw [← start_sq ρ (place x) (place y) a,← tip_sq,Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] at e
    exact e
  change (8/3)*ρ^2 ≤ ε ∧ ε < (16/3)*ρ^2 at w
  simp only [gap,if_true,refAtom,movAtom,start_sq ρ _ _ a,tip_sq,
    add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ρ)]
  rcases sep with ⟨p,q⟩|⟨p,q⟩
  · exact iff_of_true ((mul_le_mul_of_nonneg_right q (sq_nonneg ρ)).trans w.1) p
  exact iff_of_false (not_le.mpr (w.2.trans_le (mul_le_mul_of_nonneg_right q (sq_nonneg ρ)))) p

def Compare (E : Fin n → Fin n → Prop) (square : Bool) (ρ ε : ℝ)
    (c : Node (Fin n) → Color) :=
  ∀ x y, wire E x y → gap square ρ x y (c x) (c y) ≤ ε

variable {square : Bool} {E : Fin n → Fin n → Prop}

theorem compare_iff (h : ρ ∈ Set.Ioc (0:ℝ) 1) (w : Window square n ρ ε)
    (c : Node (Fin n) → Color) :
    Compare E square ρ ε c ↔ Copies E c := by
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun edge =>
    gap_iff h w (wire_allowed edge) _ _

theorem two_frames (h : ρ ∈ Set.Ioc (0:ℝ) 1) (w : Window square n ρ ε) (E : Fin n → Fin n → Prop) :
    (∃ c, Compare E square ρ ε c) ↔ Colorable E := by
  simp only [compare_iff h w,copies_exists]

def coloringEquiv (h : ρ ∈ Set.Ioc (0:ℝ) 1) (w : Window square n ρ ε)
    (E : Fin n → Fin n → Prop) :
    {g // Coloring E g} ≃ {c // Compare E square ρ ε c} where
  toFun g := ⟨g.val ∘ Prod.fst,(compare_iff h w _).mpr
    ((copies_iff _ _).mpr ⟨g.val,g.property,rfl⟩)⟩
  invFun c := ⟨fun i => c.val (i,0),by
    obtain ⟨c,t⟩ := c
    obtain ⟨g,hg,rfl⟩ := (copies_iff E c).mp ((compare_iff h w _).mp t)
    exact hg⟩
  left_inv g := rfl
  right_inv c := by
    obtain ⟨c,t⟩ := c
    obtain ⟨g,_,rfl⟩ := (copies_iff E c).mp ((compare_iff h w _).mp t)
    rfl

theorem permutation_iff (h : ρ ∈ Set.Ioc (0:ℝ) 1) (w : Window square n ρ ε)
    (E : Fin n → Fin n → Prop) :
    (∃ σ, Compare E square ρ ε (chosen σ)) ↔ Colorable E := by
  rw [← two_frames h w]
  exact ⟨fun ⟨σ,t⟩ => ⟨chosen σ,t⟩,fun ⟨c,t⟩ => ⟨cyclic ∘ c,by rwa [chosen_cyclic]⟩⟩

theorem list_iff (hn : 0 < n) (h : ρ ∈ Set.Ioc (0:ℝ) 1) (sq : Bool)
    (es : List (Fin n × Fin n)) :
    (∃ c : Node (Fin n) → Color,
      ∀ p ∈ wires es, gap sq ρ p.1 p.2 (c p.1) (c p.2) ≤ limit sq n ρ) ↔
      Colorable (relation es) := by
  rw [← two_frames h (limit_mem hn h sq)]
  unfold Compare
  rw [← wires_relation]
  exact exists_congr fun _ =>
    ⟨fun h x y e => h (x,y) e,fun h p e => h p.1 p.2 e⟩

assert_kernel_only limit_mem
assert_kernel_only gap_iff
assert_kernel_only compare_iff
assert_kernel_only two_frames
assert_kernel_only coloringEquiv
assert_kernel_only permutation_iff
assert_kernel_only list_iff
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
