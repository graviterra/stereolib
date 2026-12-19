import TetraStereo.Combinatorics.UniversalRingNetworkSensorJoint
import Mathlib.Tactic.DeriveFintype
import Mathlib.Order.Interval.Set.Infinite

/-!
# Every subgroup occurs in one contact experiment

A and B anchor a book of triangles. Two tips C and D are interchanged
by a reflection in the reference plane. The remaining tips are indexed
by a finite group. All their squared distances to C and D are exactly
the contact cutoff 5 at the reference. Tilting the tips to either side
can therefore encode any subgroup in the same contact map.

The observed group is restricted to left translations on the indexed
tips, fixing the four anchors. Geometric loss tests all permutations.
This is a bar framework with unbounded hub valence.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint.Regular
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open scoped Classical

inductive Node (M : Type)
  | a | b | c | d | tip (i : M)
  deriving DecidableEq, Fintype

open Node
variable {M : Type} [Group M]

def Bond (i j : Node M) :=
  i ≠ j ∧ (i = a ∨ i = b ∨ j = a ∨ j = b)

def read (q : Node M → V) (x : Node M × Node M) : Prop := table q x < 5

private def shift (g : M) : Node M → Node M
  | tip i => tip (g * i)
  | z => z

def action : M →* Perm (Node M) where
  toFun g := ⟨shift g,shift g⁻¹,by intro z; cases z <;> simp [shift],
      by intro z; cases z <;> simp [shift]⟩
  map_one' := by ext z; change shift 1 z = z; cases z <;> simp [shift]
  map_mul' g h := by ext z; change shift (g*h) z = shift g (shift h z)
                     cases z <;> simp [shift,mul_assoc]

theorem faithful : Function.Injective (action (M := M)) := by
  intro g h e
  have t : tip (g * 1) = tip (h * 1) := DFunLike.congr_fun e (tip 1)
  simpa using t

theorem compatible (g : M) : action g ∈ support Bond := by
  intro i j
  simp only [Bond,ne_eq,(action g).injective.eq_iff]
  change (_ ∧ (shift g i = a ∨ shift g i = b ∨ shift g j = a ∨ shift g j = b)) ↔ _
  cases i <;> cases j <;> simp [shift]

def seen (q : Node M → V) : Subgroup M where
  carrier := {g | action g ∈ observed read q}
  one_mem' := by change action (1 : M) ∈ observed read q; rw [map_one]; exact fun _ _ => rfl
  mul_mem' := by
    intro g h u v
    change action (g*h) ∈ observed read q
    rw [map_mul]
    exact fun i j => (u (action h i) (action h j)).trans (v i j)
  inv_mem' := by
    intro g u
    change action g⁻¹ ∈ observed read q
    rw [map_inv]
    exact fun i j => by simpa using (u ((action g)⁻¹ i) ((action g)⁻¹ j)).symm

theorem seen_iff (q : Node M → V) (g : M) : g ∈ seen q ↔ action g ∈ observed read q :=
  Iff.rfl

abbrev Axes (M : Type) := M ↪ Set.Ioo (0 : ℝ) (1/8)

variable (X : Axes M) (H : Subgroup M) {t : ℝ}

def side (H : Subgroup M) (t : ℝ) (i : M) := if i ∈ H then t else -t

def pose (t : ℝ) : Node M → V
  | a => !₂[0,0,0]
  | b => !₂[3,0,0]
  | c => !₂[0,2,0]
  | d => !₂[0,-2,0]
  | tip i => !₂[(X i : ℝ),side H t i,√(1-(X i : ℝ)^2-t^2)]

private def distRow (t : ℝ) : Node M → Node M → ℝ
  | a,a | b,b | c,c | d,d => 0
  | a,b | b,a => 9
  | a,c | c,a | a,d | d,a => 4
  | b,c | c,b | b,d | d,b => 13
  | c,d | d,c => 16
  | a,tip _ | tip _,a => 1
  | b,tip i | tip i,b => 10 - 6 * (X i : ℝ)
  | c,tip i | tip i,c => 5 - 4 * side H t i
  | d,tip i | tip i,d => 5 + 4 * side H t i
  | tip i,tip j => table (pose X H t) (tip i,tip j)

private theorem sq3 (x y : V) :
    ‖x-y‖^2 = (x 0-y 0)^2 + (x 1-y 1)^2 + (x 2-y 2)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs,add_assoc]

private theorem coords (ht : 0 ≤ t) (u : t < 1/4) (i j : Node M) :
    table (pose X H t) (i,j) = distRow X H t i j := by
  have k (i : M) : (√(1-(X i : ℝ)^2-t^2))^2 = 1-(X i : ℝ)^2-t^2 := by
    apply Real.sq_sqrt
    obtain ⟨l,r⟩ := (X i).property
    nlinarith
  have s (i : M) : (side H t i)^2 = t^2 := by unfold side; split <;> ring
  cases i <;> cases j
  all_goals first | rfl | (simp only [distRow,table,sq3,pose]; norm_num [Matrix.cons_val_two])
  all_goals first | ring1 | (rename_i i; nlinarith only [s i,k i])


private theorem close (ht : 0 ≤ t) (u : t < 1/4) (i j : M) :
    table (pose X H t) (tip i,tip j) < 5 := by
  let q := pose X H t
  have rad (i : M) : ‖q (tip i) - q a‖ = 1 := by
    have h : ‖q (tip i) - q a‖ ^ 2 = 1 := coords X H ht u (tip i) a
    nlinarith [norm_nonneg (q (tip i) - q a)]
  have le := norm_sub_le (q (tip i)-q a) (q (tip j)-q a)
  rw [sub_sub_sub_cancel_right,rad,rad] at le
  change ‖q (tip i) - q (tip j)‖^2 < 5
  nlinarith [norm_nonneg (q (tip i)-q (tip j))]

omit [Group M] in
private theorem rangeB (i : M) :
    9 < 10 - 6 * (X i : ℝ) ∧ 10 - 6 * (X i : ℝ) < 10 := by
  obtain ⟨l,r⟩ := (X i).property
  constructor <;> linarith

private theorem lock (ht : 0 ≤ t) (u : t < 1/4) :
    Locked Bond (pose X H 0) (pose X H t) := by
  intro i j e
  rw [coords X H ht u,coords X H le_rfl (by norm_num)]
  rcases e.2 with rfl | rfl | rfl | rfl
  · cases j <;> rfl
  · cases j <;> rfl
  · cases i <;> rfl
  · cases i <;> rfl

private theorem collision (ht : 0 ≤ t) (u : t < 1/4) (i j : Node M)
    (e : table (pose X H t) (b,i) = table (pose X H t) (b,j)) :
    i = j ∨ (i = c ∧ j = d) ∨ (i = d ∧ j = c) := by
  rw [coords X H ht u,coords X H ht u] at e
  cases i <;> cases j <;> simp [distRow] at e ⊢
  case tip.tip i j => exact X.injective (Subtype.ext (by linarith only [e]))
  all_goals
    rename_i i
    linarith only [e,(rangeB X i).1,(rangeB X i).2]

private theorem inj (ht : 0 ≤ t) (u : t < 1/4) :
    Function.Injective (pose X H t) := by
  intro i j e
  have h : table (pose X H t) (b,i) = table (pose X H t) (b,j) := by simp [table,e]
  rcases collision X H ht u i j h with eq|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact eq
  all_goals have k := congrArg (fun v : V => v 1) e; norm_num [pose] at k


private theorem marker (ht : 0 ≤ t) (u : t < 1/4) (i j : Node M)
    (e : table (pose X H t) (i,j) = 13) : i = b ∨ j = b := by
  rw [coords X H ht u] at e
  cases i <;> cases j <;> simp [distRow] at e ⊢
  all_goals first
    | (rename_i i j; linarith only [close X H ht u i j,e])
    | (unfold side at e; split at e <;> linarith)

private theorem trivial_metric (ht : 0 < t) (u : t < 1/4) :
    free (table (pose X H t)) := by
  intro g h
  have bc := marker X H ht.le u (g b) (g c) ((h b c).trans
    (coords X H ht.le u b c))
  have bd := marker X H ht.le u (g b) (g d) ((h b d).trans
    (coords X H ht.le u b d))
  have gb : g b = b := by
    by_contra n
    have := g.injective ((bc.resolve_left n).trans (bd.resolve_left n).symm)
    contradiction
  have p (i : Node M) : g i = i ∨ (g i = c ∧ i = d) ∨ (g i = d ∧ i = c) :=
    collision X H ht.le u (g i) i (by simpa only [gb] using h b i)
  have m : g (tip 1) = tip 1 := by simpa using p (tip 1)
  ext i
  change g i = i
  have l := h i (tip 1)
  rcases p i with eq|⟨k,rfl⟩|⟨k,rfl⟩
  · exact eq
  all_goals
    rw [k,m,coords X H ht.le u,coords X H ht.le u] at l
    simp [distRow,side] at l
    linarith


private theorem visible (ht : 0 ≤ t) (u : t < 1/4) (g : M)
    (e : ∀ i, side H t (g*i) = side H t i) :
    g ∈ seen (pose X H t) := by
  rw [seen_iff]
  intro i j
  change (table (pose X H t) (shift g i, shift g j) < 5) = (table (pose X H t) (i,j) < 5)
  rw [coords X H ht u,coords X H ht u]
  cases i <;> cases j <;> simp [shift,distRow,e,close X H ht u]
  all_goals
    rename_i i
    have s := (rangeB X i).1
    have r := (rangeB X (g*i)).1
    constructor <;> intro <;> linarith

private theorem measured (ht : 0 < t) (u : t < 1/4) :
    seen (pose X H t) = H := by
  ext g
  constructor
  · intro v
    have e := (seen_iff (pose X H t) g).mp v c (tip 1)
    change (table (pose X H t) (c,tip (g*1)) < 5) = (table (pose X H t) (c,tip 1) < 5) at e
    rw [coords X H ht.le u,coords X H ht.le u] at e
    by_contra n
    simp [distRow,side,n] at e
    linarith [e.mpr ht]
  intro w
  apply visible X H ht.le u
  intro i
  have h : g*i ∈ H ↔ i ∈ H :=
    ⟨fun v => by simpa using H.mul_mem (H.inv_mem w) v,fun v => H.mul_mem w v⟩
  simp [side,h]


private theorem fixed : pose X H 0 = pose X ⊤ 0 := by
  funext i
  cases i <;> simp [pose,side]

private theorem mirror :
    ∃ g ∈ support Bond, g ≠ 1 ∧ Preserved (table (pose X ⊤ 0)) g := by
  refine ⟨swap c d,?_,?_,?_⟩
  · intro i j
    simp only [Bond,ne_eq,(swap (c : Node M) d).injective.eq_iff]
    cases i <;> cases j <;> simp [swap_apply_def]
  · intro e
    have h := DFunLike.congr_fun e c
    simp at h
  intro i j
  rw [coords X ⊤ le_rfl (by norm_num),coords X ⊤ le_rfl (by norm_num)]
  cases i <;> cases j <;> simp [swap_apply_def,distRow,side]

private theorem approach :
    Tendsto (pose X H) (𝓝[>] 0) (𝓝 (pose X ⊤ 0)) := by
  have h : Continuous (pose X H) := by
    apply continuous_pi
    intro i
    cases i with
    | tip j =>
      simp only [pose]
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi
      intro k
      by_cases e : j ∈ H
      · fin_cases k <;> simp [Matrix.cons_val_two,side,e] <;> fun_prop
      · fin_cases k <;> simp [Matrix.cons_val_two,side,e] <;> fun_prop
    | _ => exact continuous_const
  simpa only [fixed X H] using
    (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

/-- One set of locked bars, one uniform contact cutoff and a common
symmetric reference. Every subgroup occurs arbitrarily close to that
reference under the *same* left action, with trivial metric symmetry. -/
theorem universal (M : Type) [Group M] [Finite M] :
    ∃ p : Node M → V, Function.Injective p ∧
      (∃ g ∈ support Bond, g ≠ 1 ∧ Preserved (table p) g) ∧ seen p = ⊤ ∧
      ∀ H : Subgroup M, ∃ᶠ q in 𝓝 p, legal Bond p (fun _ => True) q ∧
        free (table q) ∧ seen q = H := by
  letI := Fintype.ofFinite M
  letI : Infinite (Ioo (0:ℝ) (1/8)) := Set.Ioo.infinite (by norm_num)
  let X : Axes M := (Fintype.equivFin M).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding _))
  refine ⟨pose X ⊤ 0,inj X ⊤ le_rfl (by norm_num),mirror X,?_,?_⟩
  · apply top_unique
    exact fun g _ => visible X ⊤ le_rfl (by norm_num) g (by simp [side])
  intro H
  apply (approach X H).frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))]
    with t ht u
  exact ⟨⟨by rw [← fixed X H]; exact lock X H (le_of_lt ht) u,
      inj X H (le_of_lt ht) u,trivial⟩,trivial_metric X H ht u,measured X H ht u⟩

assert_kernel_only universal

assert_kernel_only faithful
assert_kernel_only compatible
assert_kernel_only seen_iff
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint.Regular
