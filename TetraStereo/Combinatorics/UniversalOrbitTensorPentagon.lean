import TetraStereo.Combinatorics.UniversalOrbitTensorMessages
import TetraStereo.Combinatorics.UniversalOrbitTensorPentagonChart

/-!
# A five-edge ring needs continuum many exact continuation messages

The example remains true with a nonzero tolerance on the closing
squared length. In each case the right side can also be restricted to
the open negative interval (−1,0). Every permitted prefix extends.
The obstruction concerns exact classification of every continuation,
not the number of spatial path components or the cost of approximation.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
open Set Cardinal

abbrev Scalar := Unit → ℝ

def atValue (u : ℝ) : Scalar := fun _ => u

def left : Formula Unit :=
  (Formula.le 0 (.var ())).and (.le (.var ()) (.rat (1/2)))

def polynomial (k : ℚ) : Expr (Unit ⊕ Unit) :=
  let u := Expr.var (α := Unit ⊕ Unit) (.inl ())
  let v := Expr.var (α := Unit ⊕ Unit) (.inr ())
  (8 - Expr.rat k)*(u*u)*(v*v) + (4 - Expr.rat k)*(u*u+v*v) - 8*u*v - Expr.rat k

def R (lo hi : ℚ) (neg : Bool) : Formula (Unit ⊕ Unit) :=
  let v := Expr.var (α := Unit ⊕ Unit) (.inr ())
  let gate := if neg then (Formula.lt (-1) v).and (.lt v 0) else Formula.top
  gate.and ((Formula.le 0 (polynomial lo)).and (.le (polynomial hi) 0))

variable {x y z : Scalar} {lo hi : ℚ} {neg : Bool}

theorem left_iff (x : Scalar) : left.Holds x ↔ x () ∈ Icc (0:ℝ) (1/2) := by
  simp [left]

theorem eval_polynomial (k : ℚ) (x y : Scalar) :
    (polynomial k).eval (Sum.elim x y) = residual k (x ()) (y ()) := by
  simp [polynomial,residual,pow_two]

theorem future_iff (lo hi : ℚ) (neg : Bool) (x y : Scalar) :
    y ∈ future (R lo hi neg) x ↔
      (neg = true → y () ∈ Ioo (-1:ℝ) 0) ∧ sep (x ()) (y ()) ∈ Icc (lo:ℝ) hi := by
  cases neg <;> simp [future,R,eval_polynomial,(signs _ _ _).1,(signs _ _ _).2]

theorem ring_iff (neg : Bool) (x y : Scalar) :
    y ∈ future (R 1 1 neg) x ↔ (neg = true → y () ∈ Ioo (-1:ℝ) 0) ∧
      UniversalStereo.Realizes Hinge.constraints (placement (x ()) (y ())) := by
  rw [future_iff,← exact_ring,exact_sep]
  simp

theorem unique_negative (hx : left.Holds x) :
    ∃! y, y ∈ future (R 1 1 true) x := by
  obtain ⟨v,⟨hv,r⟩,unique⟩ :=
    root_unique (k := 1) le_rfl (by norm_num) ((left_iff _).mp hx)
  refine ⟨atValue v,(ring_iff ..).mpr ⟨fun _ => hv,(exact_ring ..).mp r⟩,?_⟩
  intro y hy
  obtain ⟨s,g⟩ := (ring_iff ..).mp hy
  have h := unique (y ()) ⟨s rfl,(exact_ring ..).mpr g⟩
  funext i
  cases i
  exact h

structure Window (lo hi : ℚ) : Prop where
  ordered : lo ≤ hi
  above : 1 ≤ hi
  below : hi < 2

theorem Window.witness (h : Window lo hi) (hx : left.Holds x) :
    ∃ y : Scalar, y () ∈ Ioo (-1:ℝ) 0 ∧ residual hi (x ()) (y ()) = 0 ∧
      ∀ neg, y ∈ future (R lo hi neg) x := by
  obtain ⟨v,hv,r⟩ := root (k := hi) (by exact_mod_cast h.above)
    (by exact_mod_cast h.below) ((left_iff _).mp hx)
  refine ⟨atValue v,hv,r,fun neg => (future_iff ..).mpr ⟨fun _ => hv,?_⟩⟩
  change sep (x ()) v ∈ Icc (lo:ℝ) hi
  rw [(exact_sep ..).mp r]
  exact ⟨by exact_mod_cast h.ordered,le_rfl⟩

theorem Window.excludes (h : Window lo hi) (hx : left.Holds x) (lt : x () < z ())
    (hy : y () < 0) (r : residual hi (x ()) (y ()) = 0) :
    y ∉ future (R lo hi neg) z := by
  intro m
  have upper := (signs ..).1.mpr ((future_iff ..).mp m).2.2
  have g := increasing (k := hi) (by exact_mod_cast h.below)
    ((left_iff _).mp hx).1 lt hy
  exact g.not_ge (upper.trans_eq r.symm)

theorem Window.injective (h : Window lo hi) (neg : Bool) :
    Set.InjOn (future (R lo hi neg)) (domain left) := by
  intro x hx z hz eq
  rcases lt_trichotomy (x ()) (z ()) with lt|e|gt
  · obtain ⟨y,hy,r,m⟩ := h.witness hx
    exact (h.excludes hx lt hy.2 r (eq ▸ m neg)).elim
  · funext i
    cases i
    exact e
  obtain ⟨y,hy,r,m⟩ := h.witness hz
  exact (h.excludes hz gt hy.2 r (eq.symm ▸ m neg)).elim

theorem Window.card (h : Window lo hi) (neg : Bool) :
    #(future (R lo hi neg) '' domain left) = 𝔠 := by
  apply le_antisymm (coordinate_bound _ _)
  let J := Icc (0:ℝ) (1/2)
  have good (u : J) : left.Holds (atValue u.val) := (left_iff _).mpr u.property
  let f : J → future (R lo hi neg) '' domain left :=
    fun u => ⟨_,atValue u.val,good u,rfl⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same := h.injective neg (good i) (good j) (congrArg Subtype.val eq)
    exact Subtype.ext (congrFun same ())
  have size : #J = 𝔠 := mk_Icc_real (by norm_num : (0:ℝ) < 1/2)
  exact size ▸ Cardinal.mk_le_of_injective inj

theorem Window.messages_none (h : Window lo hi) (neg : Bool) :
    messages [()] [()] (R lo hi neg) left = none := by
  have m := messages_spec (R lo hi neg) left
    (xs := [()]) (ys := [()]) (by simp) (by simp)
  rw [h.card] at m
  cases e : messages [()] [()] (R lo hi neg) left with
  | none => rfl
  | some n =>
    rw [e] at m
    exact (not_le_of_gt (natCast_lt_aleph0.trans aleph0_lt_continuum) m.le).elim

theorem Window.send_bound (h : Window lo hi) (neg : Bool) {T : Type}
    (send : Scalar → T) (read : T → Scalar → Prop)
    (correct : ∀ x, left.Holds x → ∀ y, read (send x) y ↔ (R lo hi neg).Holds (Sum.elim x y)) :
    #(send '' domain left) = 𝔠 := by
  refine le_antisymm (coordinate_bound _ _) ?_
  rw [← h.card neg]
  apply image_bound
  intro u hu v hv eq
  ext w
  simp only [future,mem_setOf,← correct u hu,← correct v hv,eq]

theorem Window.no_countable (h : Window lo hi) (neg : Bool) {T : Type} [Countable T]
    (send : Scalar → T) (read : T → Scalar → Prop) :
    ¬ ∀ x, left.Holds x → ∀ y, read (send x) y ↔ (R lo hi neg).Holds (Sum.elim x y) := by
  intro correct
  have le : #(send '' domain left) ≤ ℵ₀ := mk_le_aleph0
  rw [h.send_bound neg send read correct] at le
  exact aleph0_lt_continuum.not_ge le

theorem exact_messages (neg : Bool) : messages [()] [()] (R 1 1 neg) left = none :=
  Window.messages_none ⟨le_rfl,le_rfl,by norm_num⟩ neg

assert_kernel_only left_iff
assert_kernel_only eval_polynomial
assert_kernel_only future_iff
assert_kernel_only ring_iff
assert_kernel_only unique_negative
assert_kernel_only Window.witness
assert_kernel_only Window.excludes
assert_kernel_only Window.injective
assert_kernel_only Window.card
assert_kernel_only Window.messages_none
assert_kernel_only Window.send_bound
assert_kernel_only Window.no_countable
assert_kernel_only exact_messages
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Cut.Pentagon
