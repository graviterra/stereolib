import TetraStereo.Combinatorics.UniversalMolJointSheetsShadow
import Mathlib.Data.Fintype.Pi

/-!
# A single integer-weighted reading for a finite joint observation image

Let f be any rational polynomial formula with finitely many real variables.
The set of realizations can have continuous parameters. For polynomial
observations u, assume only that the joint tuples observed on f form a
finite set. The code computes one nonnegative integer linear combination
of the readings and rational polynomials recovering each component from
that scalar. They are shared by the entire observation image. No list of
solutions or observed values is supplied.

Each step projects the original formula with the previous scalar and the
next observation. Keeping their joint image preserves all correlations.
The input lists may contain repetitions and may be empty.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal

structure Packet (I J : Type) where
  terms : List (J × ℕ)
  probe : Expr I
  decode : J → Scalar

variable {I J : Type} [DecidableEq I] [DecidableEq J]
    (xs : List I) (f : Formula I) (u : J → Expr I) (js : List J)

def observations : Set (J → ℝ) :=
  {v | ∃ ρ, f.Holds ρ ∧ v = (fun j => (u j).eval ρ)}

/-- Nonnegative integer weights, one per occurrence in the order supplied. -/
noncomputable def weighted (ts : List (J × ℕ)) (v : J → ℝ) : ℝ :=
  (ts.map fun z => (z.2 : ℝ) * v z.1).sum

def pack : List J → Packet I J
  | [] => ⟨[],0,fun _ => 0⟩
  | j::rest =>
    let a := pack rest
    let g := shadow xs f a.probe (u j)
    let k := index g
    let x := intercept g k
    let y := slope g k
    ⟨(j,k)::a.terms, a.probe + .rat k * u j,
      fun i => if i = j then y else Join.substE (fun _ => x) (a.decode i)⟩

theorem pack_labels : (pack xs f u js).terms.map Prod.fst = js := by
  induction js with
  | nil => rfl
  | cons j rest ih => simp only [pack,List.map_cons,ih]

theorem pack_weighted (ρ : I → ℝ) :
    (pack xs f u js).probe.eval ρ =
      weighted (pack xs f u js).terms (fun j => (u j).eval ρ) := by
  induction js with
  | nil => simp [pack,weighted]
  | cons j rest ih =>
    rw [pack]
    simp only [Expr.eval_add,Expr.eval_mul,ih,weighted,List.map_cons,List.sum_cons]
    simp [Expr.eval,add_comm]

theorem partial_finite (h : (observations f u).Finite) (j : J) :
    (pairs f (pack xs f u js).probe (u j)).Finite := by
  refine (h.image (fun v => (weighted (pack xs f u js).terms v,v j))).subset ?_
  rintro p ⟨ρ,ok,rfl⟩
  refine ⟨_,⟨ρ,ok,rfl⟩,?_⟩
  rw [pack_weighted]

theorem pack_mem (full : ∀ i, i ∈ xs) (h : (observations f u).Finite)
    {ρ : I → ℝ} (ok : f.Holds ρ) (j : J) (mem : j ∈ js) :
    ((pack xs f u js).decode j).eval (fun _ => (pack xs f u js).probe.eval ρ) =
      (u j).eval ρ := by
  induction js with
  | nil => simp at mem
  | cons i rest ih =>
    have both := mix_spec xs f _ _ full (partial_finite xs f u rest h i) ok
    by_cases e : j = i
    · subst j
      simp only [pack]
      exact both.2
    simp only [pack,if_neg e,Join.eval_substE]
    change ((pack xs f u rest).decode j).eval (fun _ =>
      (first xs f (pack xs f u rest).probe (u i)).eval
        (fun _ => (mix xs f (pack xs f u rest).probe (u i)).eval ρ)) = _
    rw [both.1]
    exact ih ((List.mem_cons.mp mem).resolve_left e)

theorem pack_spec (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js)
    (h : (observations f u).Finite) {ρ : I → ℝ} (ok : f.Holds ρ) (j : J) :
    ((pack xs f u js).decode j).eval (fun _ => (pack xs f u js).probe.eval ρ) =
      (u j).eval ρ :=
  pack_mem xs f u js full h ok j (all j)

def support : Formula Unit :=
  atIndex (shadow xs f (pack xs f u js).probe 0) 0

theorem support_iff (full : ∀ i, i ∈ xs) (t : ℝ) :
    (support xs f u js).Holds (fun _ => t) ↔
      ∃ v ∈ observations f u, weighted (pack xs f u js).terms v = t := by
  rw [support,atIndex_iff,shadow_iff _ _ _ _ full]
  constructor
  · rintro ⟨p,⟨ρ,ok,rfl⟩,ht⟩
    refine ⟨_,⟨ρ,ok,rfl⟩,?_⟩
    rw [← pack_weighted]
    simpa [reading] using ht.symm
  rintro ⟨v,⟨ρ,ok,rfl⟩,rfl⟩
  refine ⟨_,⟨ρ,ok,rfl⟩,?_⟩
  simp [reading,pack_weighted]

theorem unpack (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js)
    (h : (observations f u).Finite) {v : J → ℝ} (hv : v ∈ observations f u) :
    (fun j => ((pack xs f u js).decode j).eval
      (fun _ => weighted (pack xs f u js).terms v)) = v := by
  obtain ⟨ρ,ok,rfl⟩ := hv
  rw [← pack_weighted]
  exact funext (pack_spec xs f u js full all h ok)

theorem pack_bijection (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js)
    (h : (observations f u).Finite) :
    Set.BijOn (weighted (pack xs f u js).terms) (observations f u)
      {t : ℝ | (support xs f u js).Holds (fun _ => t)} := by
  refine ⟨fun v hv => (support_iff xs f u js full _).mpr ⟨v,hv,rfl⟩,?_,
    fun _ ht => (support_iff xs f u js full _).mp ht⟩
  intro v hv w hw eq
  have left := unpack xs f u js full all h hv
  rw [eq] at left
  exact left.symm.trans (unpack xs f u js full all h hw)

/-- Equality of the single readings detects exactly equality of the
joint observations on valid configurations. -/
theorem same_probe_iff (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js)
    (h : (observations f u).Finite) {ρ σ : I → ℝ} (a : f.Holds ρ) (b : f.Holds σ) :
    (pack xs f u js).probe.eval ρ = (pack xs f u js).probe.eval σ ↔
      ∀ j, (u j).eval ρ = (u j).eval σ := by
  constructor
  · intro e j
    rw [← pack_spec xs f u js full all h a j,← pack_spec xs f u js full all h b j,e]
  intro e
  rw [pack_weighted,pack_weighted,funext e]

theorem observations_iff (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js)
    (h : (observations f u).Finite) (v : J → ℝ) :
    v ∈ observations f u ↔ ∃ t : ℝ, (support xs f u js).Holds (fun _ => t) ∧
      (fun j => ((pack xs f u js).decode j).eval (fun _ => t)) = v := by
  constructor
  · intro hv
    exact ⟨_,(support_iff xs f u js full _).mpr ⟨v,hv,rfl⟩,unpack xs f u js full all h hv⟩
  rintro ⟨t,ht,rfl⟩
  obtain ⟨w,hw,rfl⟩ := (support_iff xs f u js full t).mp ht
  rw [unpack xs f u js full all h hw]
  exact hw

/-- Decide the finiteness hypothesis without any model enumeration. -/
def finiteCheck : Bool := js.all fun j => recognize (shadow xs f (u j) 0)

theorem finiteCheck_iff (full : ∀ i, i ∈ xs) (all : ∀ j, j ∈ js) :
    finiteCheck xs f u js = true ↔ (observations f u).Finite := by
  rw [finiteCheck,List.all_eq_true]
  simp_rw [recognizes_pair xs f _ _ full]
  constructor
  · intro passed
    letI : Fintype J := ⟨js.toFinset,fun j => List.mem_toFinset.mpr (all j)⟩
    have small (j : J) := (passed j (all j)).image Prod.fst
    refine (Set.Finite.pi' small).subset ?_
    rintro v ⟨ρ,ok,rfl⟩ j
    exact ⟨_,⟨ρ,ok,rfl⟩,rfl⟩
  intro h j _
  refine (h.image (fun v => (v j,(0:ℝ)))).subset ?_
  rintro p ⟨ρ,ok,rfl⟩
  exact ⟨_,⟨ρ,ok,rfl⟩,by simp⟩

assert_kernel_only pack_labels
assert_kernel_only pack_weighted
assert_kernel_only partial_finite
assert_kernel_only pack_mem
assert_kernel_only pack_spec
assert_kernel_only support_iff
assert_kernel_only unpack
assert_kernel_only pack_bijection
assert_kernel_only same_probe_iff
assert_kernel_only observations_iff
assert_kernel_only finiteCheck_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
