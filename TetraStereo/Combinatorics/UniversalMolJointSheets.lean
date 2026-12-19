import TetraStereo.Combinatorics.UniversalMolJointJets

/-!
# One simultaneous probe for every line of a finite Boolean graph

Write the lines as t = x + b y. The input formula can use arbitrary
Boolean connectives, repeated factors and redundant comparisons. For
each atom take all vertical derivatives through its formal degree.
Exclude a finite list of probes where a restriction vanishes without
vanishing identically on its line. At every remaining probe each line
has an available derivative ratio, and all available ratios at that
point agree. Thus the probe also separates the lines.

The finite set S is a semantic hypothesis. The final probe bound is
computed entirely from syntax, without knowing S or its cardinality.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Polynomial
open private bad bad_bound mem_bad missing atom_of_cut from
  TetraStereo.Combinatorics.UniversalMolJointEnvelope

abbrev Graph := Formula (Fin 2)
abbrev Family := Finset (ℝ × ℝ)

def reading (b : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + b*p.2

def Covers (f : Graph) (S : Family) : Prop :=
  ∀ b t : ℝ, f.Holds ![b,t] ↔ ∃ p ∈ S, t = reading b p

def jets (f : Graph) := (candidates f).flatMap fun e => tower e.degree e

def tested (f : Graph) := candidates f ++ (jets f ++ (jets f).map (diffAt 1))

def cost (f : Graph) := ((tested f).map Expr.degree).sum

def bound (f : Graph) := Energy.cutBound 1 f * cost f

def Regular (f : Graph) (b t y : ℝ) : Prop :=
  (∀ e ∈ jets f, e.eval ![b,t] = 0 →
    (diffAt 0 e).eval ![b,t] + (diffAt 1 e).eval ![b,t]*y = 0) ∧
  ∃ e ∈ jets f, e.eval ![b,t] = 0 ∧ (diffAt 1 e).eval ![b,t] ≠ 0

def Shared (f : Graph) (S : Family) (b : ℝ) :=
  ∀ p ∈ S, Regular f b (reading b p) p.2

variable {f : Graph} {S : Family} {b t y z : ℝ}

theorem Regular.unique (h : Regular f b t y) (g : Regular f b t z) : y = z := by
  obtain ⟨e,mem,zero,live⟩ := h.2
  exact mul_left_cancel₀ live (by linarith only [h.1 _ mem zero,g.1 _ mem zero])

theorem Shared.separates (h : Shared f S b) :
    Set.InjOn (reading b) (S : Set (ℝ × ℝ)) := by
  intro p hp q hq same
  have left := h p hp
  rw [same] at left
  have slope := left.unique (h q hq)
  rw [reading,reading,slope] at same
  exact Prod.ext (add_right_cancel same) slope

theorem Covers.cut (h : Covers f S) (b : ℝ) {p : ℝ × ℝ} (hp : p ∈ S) :
    reading b p ∈ Energy.cuts 1 ![b,0] f := by
  let T := reading b '' (S : Set (ℝ × ℝ))
  have small : T.Countable := (S.finite_toSet.image (reading b)).countable
  have eq (t : ℝ) (_ : t ∈ Set.univ) :
      t ∈ T ↔ f.Holds (Function.update ![b,0] 1 t) := by
    rw [show Function.update ![b,0] 1 t = ![b,t] by
      funext i; fin_cases i <;> simp,h]
    exact exists_congr (fun q => and_congr_right fun _ => eq_comm)
  exact Energy.countable_slice_subset 1 _ small isOpen_univ f eq
    ⟨⟨p,hp,rfl⟩,Set.mem_univ _⟩

theorem Covers.vertical (h : Covers f S) (b : ℝ) {p : ℝ × ℝ} (hp : p ∈ S) :
    ∃ e ∈ candidates f, (∃ t : ℝ, e.eval ![b,t] ≠ 0) ∧ e.eval ![b,reading b p] = 0 := by
  obtain ⟨e,he,root⟩ := atom_of_cut _ _ _ (h.cut b hp)
  obtain ⟨nz,zero⟩ := mem_roots'.mp root
  have ev (t : ℝ) : (UP.spec ![b,0] (expand 1 e)).eval t = e.eval ![b,t] := by
    rw [eval_expand,show Function.update ![b,0] 1 t = ![b,t] by
      funext i; fin_cases i <;> simp]
  refine ⟨e,he,?_,(ev _).symm.trans zero⟩
  by_contra! vanish
  exact nz (Polynomial.zero_of_eval_zero _ (fun t => (ev t).trans (vanish t)))

/-- A derivative exists even when all original gradients vanish along
the entire line. -/
theorem Covers.regular (h : Covers f S) (b : ℝ) {p : ℝ × ℝ} (hp : p ∈ S)
    (generic : ∀ e ∈ tested f, e.eval ![b,reading b p] = 0 →
      ∀ a : ℝ, e.eval ![a,reading a p] = 0) :
    Regular f b (reading b p) p.2 := by
  constructor
  · intro e he zero
    exact tangent e p.1 p.2 (generic e (by simp [tested,he]) zero) b
  obtain ⟨e,mem,⟨v,nz⟩,zero⟩ := h.vertical b hp
  have all := generic e (by simp [tested,mem]) zero
  obtain ⟨a,ha,vanish,w,live⟩ :=
    Line.regular p.1 p.2 e.degree e le_rfl ⟨b,v,nz⟩ all
  have member : a ∈ jets f := List.mem_flatMap.mpr ⟨e,mem,ha⟩
  refine ⟨a,member,vanish b,?_⟩
  intro fail
  exact live (generic (diffAt 1 a)
    (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map_of_mem member)))))
    fail w)

theorem finite_exceptions (h : Covers f S) :
    ∃ A : Multiset ℝ, A.card ≤ S.card * cost f ∧ ∀ b : ℝ, b ∉ A → Shared f S b := by
  classical
  let A := ∑ p ∈ S, bad p.1 p.2 (tested f)
  refine ⟨A,?_,?_⟩
  · unfold A
    rw [Multiset.card_sum]
    calc
      _ ≤ ∑ _ ∈ S, cost f := Finset.sum_le_sum (fun p _ => bad_bound _ _ _)
      _ = _ := by simp
  intro b ok p hp
  apply h.regular b hp
  intro e mem zero a
  have ident : along e p.1 p.2 = 0 := by
    by_contra nz
    have root := (mem_roots nz).mpr ((along_eval e p.1 p.2 b).trans zero)
    apply ok
    exact Multiset.mem_sum.mpr ⟨p,hp,mem_bad _ _ _ _ e mem root⟩
  rw [reading,← along_eval,ident,eval_zero]

theorem shared_probe (h : Covers f S) :
    ∃ k : ℕ, k ≤ S.card * cost f ∧ Shared f S k := by
  obtain ⟨A,le,good⟩ := finite_exceptions h
  obtain ⟨k,hk,miss⟩ := missing A _ le
  exact ⟨k,hk,good k miss⟩

theorem Covers.size (h : Covers f S) : S.card ≤ Energy.cutBound 1 f := by
  classical
  obtain ⟨k,_,good⟩ := shared_probe h
  have sub : S.image (reading k) ⊆ (Energy.cuts 1 ![(k:ℝ),0] f).toFinset := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact Multiset.mem_toFinset.mpr (h.cut k hp)
  rw [← Finset.card_image_iff.mpr good.separates]
  exact (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans (Energy.cuts_card _ _ _))

theorem simultaneous (h : Covers f S) : ∃ k : ℕ, k ≤ bound f ∧ Shared f S k := by
  obtain ⟨k,le,ok⟩ := shared_probe h
  exact ⟨k,le.trans (Nat.mul_le_mul_right _ h.size),ok⟩

assert_kernel_only Regular.unique
assert_kernel_only Shared.separates
assert_kernel_only Covers.cut
assert_kernel_only Covers.vertical
assert_kernel_only Covers.regular
assert_kernel_only finite_exceptions
assert_kernel_only shared_probe
assert_kernel_only Covers.size
assert_kernel_only simultaneous

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
