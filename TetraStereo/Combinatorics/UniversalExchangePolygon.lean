import TetraStereo.Combinatorics.UniversalExchangeAction
import Mathlib.Data.ZMod.Basic

/-!
# A unique longest edge is a motion invariant

We allow arbitrary three-dimensional motions with distinct labelled
vertices and a unique strictly longest cyclic edge. The conditions have
a finite rational polynomial formula. The graph marking is the ordinary
undirected uncolored cycle. No edge lengths are prescribed.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Polygon

open Set UniversalStereo

section Maximum

variable {I α : Type} (score : I → Expr α)

/-- A strict maximum among labelled polynomial readings. -/
def Peak (x : α → ℝ) (i : I) := ∀ j, j ≠ i → (score j).eval x < (score i).eval x

theorem peak_unique {x : α → ℝ} {i j : I} (a : Peak score x i) (b : Peak score x j) : i = j := by
  by_contra ne
  exact lt_asymm (a j (Ne.symm ne)) (b i ne)

theorem peak_open [Finite I] (i : I) : IsOpen {x | Peak score x i} := by
  have e : {x | Peak score x i} =
      ⋂ j : I, ⋂ _ : j ≠ i, {x | (score j).eval x < (score i).eval x} := by
    ext x
    simp only [mem_iInter,mem_setOf_eq,Peak]
  rw [e]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (Energy.continuous_eval _) (Energy.continuous_eval _)

/-- The index is constant on each path component, including in any
more restrictive domain still admitting a unique maximum at every point. -/
theorem peak_constant [Finite I] {D : Set (α → ℝ)}
    (cover : ∀ x ∈ D, ∃ i, Peak score x i) {x y : α → ℝ} (p : JoinedIn D x y)
    {i j : I} (a : Peak score x i) (b : Peak score y j) : i = j := by
  by_contra ne
  let U := {z | Peak score z i}
  let V := ⋃ k : {k : I // k ≠ i}, {z | Peak score z k.val}
  have ov : IsOpen V := isOpen_iUnion fun k => peak_open score k.val
  have all : pathComponentIn D x ⊆ U ∪ V := by
    intro z hz
    obtain ⟨k,hk⟩ := cover z (pathComponentIn_subset hz)
    by_cases e : k = i
    · subst k; exact .inl hk
    exact .inr (mem_iUnion.mpr ⟨⟨k,e⟩,hk⟩)
  have conn := (isPathConnected_pathComponentIn p.source_mem).isConnected.isPreconnected
  obtain ⟨z,_,l,r⟩ := conn U V (peak_open score i) ov all
    ⟨x,mem_pathComponentIn_self p.source_mem,a⟩ ⟨y,p,mem_iUnion.mpr ⟨⟨j,Ne.symm ne⟩,b⟩⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp r
  exact k.property (peak_unique score hk l)

def peakTest [DecidableEq I] (xs : List I) : Formula α :=
  .any xs fun i => .all (xs.filter fun j => decide (j ≠ i)) fun j => .lt (score j) (score i)

theorem peakTest_iff [DecidableEq I] {xs : List I} (full : ∀ i, i ∈ xs) (x : α → ℝ) :
    (peakTest score xs).Holds x ↔ ∃ i, Peak score x i := by
  simp [peakTest,full,Peak]

end Maximum

abbrev Site (d : ℕ) := ZMod (3*d)

variable (d : ℕ)

def sites : List (Site d) := (List.range (3*d)).map fun i : ℕ => (i : Site d)

def marking : Marking (Site d) :=
  ⟨fun _ => 0,fun i j => if i + 1 = j ∨ j + 1 = i then 1 else 0⟩

theorem undirected (i j : Site d) : (marking d).bond i j = (marking d).bond j i := by
  simp only [marking,or_comm]

def edge (i : Site d) : Expr (XYZ (Site d)) := pairSquare i (i+1)

def formula : Formula (XYZ (Site d)) :=
  .and (compile (sites d) []) (peakTest (edge d) (sites d))

def space := domain (formula d)

def shift (t : Site d) : Op (Site d) := ⟨Equiv.addRight t,false⟩

def step : Op (Site d) := shift d 3

theorem shift_zero : shift d 0 = 1 := by
  refine Op.ext (Equiv.ext fun i => ?_) rfl
  exact add_zero i

theorem shift_pow (k : ℕ) : step d ^ k = shift d ((3*k : ℕ) : Site d) := by
  induction k with
  | zero => simp [shift_zero]
  | succ k ih =>
    rw [pow_succ',ih]
    refine Op.ext (Equiv.ext fun i => ?_) rfl
    change i + ((3*k : ℕ) : Site d) + 3 = i + ((3*(k+1) : ℕ) : Site d)
    rw [Nat.mul_succ,Nat.cast_add,Nat.cast_ofNat,add_assoc]

theorem step_order (k : ℕ) : step d ^ k = 1 ↔ d ∣ k := by
  rw [shift_pow]
  have e : ((3*k : ℕ) : Site d) = 0 ↔ d ∣ k :=
    (ZMod.natCast_eq_zero_iff _ _).trans (mul_dvd_mul_iff_left (by decide : (3:ℕ) ≠ 0))
  refine ⟨fun h => e.mp ?_,fun h => by rw [e.mpr h,shift_zero]⟩
  have p := congrArg (fun g : Op (Site d) => g.perm 0) h
  change 0 + ((3*k : ℕ) : Site d) = 0 at p
  rwa [zero_add] at p

theorem decode_shift (t : Site d) (x : XYZ (Site d) → ℝ) (i : Site d) :
    decode (act (shift d t) x) (i+t) = decode x i := by
  ext k
  change act (shift d t) x ((shift d t).perm i,k) = x (i,k)
  simp only [act,Equiv.symm_apply_apply]
  rfl

theorem edge_shift (t : Site d) (x : XYZ (Site d) → ℝ) (i : Site d) :
    (edge d (i+t)).eval (act (shift d t) x) = (edge d i).eval x := by
  rw [edge,edge,eval_pairSquare,eval_pairSquare,add_right_comm i t 1,decode_shift,decode_shift]

theorem peak_shift (t : Site d) (x : XYZ (Site d) → ℝ) (i : Site d) :
    Peak (edge d) (act (shift d t) x) (i+t) ↔ Peak (edge d) x i := by
  constructor
  · intro h j ne
    have e := h (j+t) (fun eq => ne (add_right_cancel eq))
    rwa [edge_shift,edge_shift] at e
  intro h j ne
  obtain ⟨k,rfl⟩ := (Equiv.addRight t).surjective j
  change k + t ≠ i + t at ne
  change (edge d (k+t)).eval _ < _
  rw [edge_shift,edge_shift]
  exact h k (fun e => ne (by rw [e]))

variable [NeZero d]

theorem full (i : Site d) : i ∈ sites d :=
  List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.val_lt,ZMod.natCast_zmod_val i⟩

theorem mem_iff (x : XYZ (Site d) → ℝ) :
    x ∈ space d ↔ Function.Injective (decode x) ∧ ∃ i, Peak (edge d) x i := by
  change (formula d).Holds x ↔ _
  rw [formula,Formula.Holds,compile_iff _ _ _ (full d),peakTest_iff _ (full d)]
  simp [Realizes]

theorem shift_symmetry (t : Site d) : Symmetry (marking d) (space d) (shift d t) := by
  refine ⟨⟨fun _ => rfl,fun i j => ?_⟩,fun x => ?_⟩
  · change (marking d).bond (i+t) (j+t) = _
    simp only [marking,add_right_comm i t 1,add_right_comm j t 1,add_left_inj]
  rw [mem_iff,mem_iff]
  constructor
  · rintro ⟨h,i,p⟩
    refine ⟨?_,i+t,(peak_shift d t x i).mpr p⟩
    intro a b
    obtain ⟨u,rfl⟩ := (Equiv.addRight t).surjective a
    obtain ⟨v,rfl⟩ := (Equiv.addRight t).surjective b
    change decode _ (u+t) = decode _ (v+t) → u+t = v+t
    rw [decode_shift,decode_shift]
    exact fun e => by rw [h e]
  rintro ⟨h,i,p⟩
  obtain ⟨j,rfl⟩ := (Equiv.addRight t).surjective i
  refine ⟨?_,j,(peak_shift d t x j).mp p⟩
  intro a b e
  rw [← decode_shift d t x a,← decode_shift d t x b] at e
  exact add_right_cancel (h e)

theorem step_symmetry : Symmetry (marking d) (space d) (step d) := shift_symmetry d 3

theorem power_symmetry (k : ℕ) : Symmetry (marking d) (space d) (step d ^ k) := by
  rw [shift_pow]
  exact shift_symmetry d _

/-- The period holds for *every* admissible starting point and
persists if the domain is restricted further. -/
theorem period_of_subset {D : Set (XYZ (Site d) → ℝ)} (sub : D ⊆ space d)
    {x : XYZ (Site d) → ℝ} (hx : x ∈ D) (k : ℕ) :
    Moves (marking d) D x (step d ^ k) ↔ d ∣ k := by
  refine ⟨fun h => ?_,fun h => by rw [(step_order d k).mpr h]; exact Moves.one _ hx⟩
  obtain ⟨i,p⟩ := ((mem_iff d _).mp (sub hx)).2
  have path := h.2
  rw [shift_pow] at path
  have e := peak_constant (edge d) (fun z hz => ((mem_iff d z).mp (sub hz)).2)
    path p ((peak_shift d _ x i).mpr p)
  have zero : ((3*k : ℕ) : Site d) = 0 := add_left_cancel (by rw [add_zero]; exact e.symm)
  exact (step_order d k).mp (by rw [shift_pow,zero,shift_zero])

assert_kernel_only peak_constant
assert_kernel_only peakTest_iff
assert_kernel_only mem_iff
assert_kernel_only step_order
assert_kernel_only power_symmetry
assert_kernel_only period_of_subset

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Polygon
