import TetraStereo.Combinatorics.UniversalContactParityCycle
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting visible sign patterns of a consistent contact graph

Relative to one legal assignment, every other one flips a constant
bit on each component of the forced relations. Restricting assignments
to the visible vertices forgets just those components that contain
none of them. Connectivity is taken in the full graph, so paths through
hidden vertices still constrain the visible signs.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Parity

variable {J E : Type}
variable (es : List E) (i j : E → J) (A : E → Bool → Bool)

def Legal (b : J → Bool) : Prop := ∀ e ∈ es, A e (b (i e) == b (j e)) = true

abbrev Assignment := {b : J → Bool // Legal es i j A b}

def Connected (x y : J) : Prop := ∃ t, ParityWalk es i j A x y t

def classes : Setoid J where
  r := Connected es i j A
  iseqv := by
    refine ⟨fun x => ⟨false,.refl x⟩,?_,?_⟩
    · rintro x y ⟨t,p⟩
      exact ⟨t,p.symm⟩
    rintro x y z ⟨a,p⟩ ⟨b,q⟩
    exact ⟨_,p.trans q⟩

abbrev Component := Quotient (classes es i j A)

def component (x : J) : Component es i j A := Quotient.mk _ x

theorem component_eq (x y : J) :
    component es i j A x = component es i j A y ↔ Connected es i j A x y :=
  ⟨Quotient.exact,Quotient.sound (s := classes es i j A) (a := x) (b := y)⟩

def restrict {es : List E} {i j : E → J} {A : E → Bool → Bool}
    (Live : J → Prop) (b : Assignment es i j A) : Subtype Live → Bool :=
  fun x => b.val x.val

abbrev Patterns (Live : J → Prop) : Type :=
  ↥(Set.range (restrict (es := es) (i := i) (j := j) (A := A) Live))

abbrev Visible (Live : J → Prop) : Type :=
  ↥(Set.range (fun x : Subtype Live => component es i j A x.val))

def visible (Live : J → Prop) (x : Subtype Live) : Visible es i j A Live :=
  ⟨_,x,rfl⟩

variable {es i j A} {b₀ : J → Bool}

def shift (b₀ : J → Bool) (g : Component es i j A → Bool) (x : J) :=
  b₀ x ^^ g (component es i j A x)

private theorem same_bit (a b t : Bool) : ((a ^^ t) == (b ^^ t)) = (a == b) := by
  decide +revert

private theorem same_shift (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) := by decide +revert

private theorem undo (a b : Bool) : (a ^^ (a ^^ b)) = b := by decide +revert

private theorem cancel (a b c : Bool) (h : (a ^^ b) = (a ^^ c)) : b = c := by
  decide +revert

theorem Legal.shifted (sat : Legal es i j A b₀) (g : Component es i j A → Bool) :
    Legal es i j A (shift b₀ g) := by
  intro e he
  by_contra bad
  have denied := Bool.eq_false_iff.mpr bad
  have eq := (component_eq es i j A (i e) (j e)).mpr ⟨_,.edge e he _ denied⟩
  simp only [shift,eq,same_bit,sat e he] at denied
  contradiction

/-- Each legal assignment has a unique componentwise difference from
the base assignment. Free edges do not couple components. -/
theorem legal_iff (sat : Legal es i j A b₀) (b : J → Bool) :
    Legal es i j A b ↔ ∃! g : Component es i j A → Bool, shift b₀ g = b := by
  constructor
  · intro sol
    have agree : ∀ x y, Connected es i j A x y → (b₀ x ^^ b x) = (b₀ y ^^ b y) := by
      rintro x y ⟨t,w⟩
      exact same_shift _ _ _ _ ((w.required sat).trans (w.required sol).symm)
    let f := Quotient.lift (s := classes es i j A) (fun x => b₀ x ^^ b x) agree
    have hit : shift b₀ f = b := funext fun x => undo (b₀ x) (b x)
    refine ⟨f,hit,?_⟩
    intro g hg
    funext c
    refine Quotient.inductionOn c fun x => ?_
    exact cancel (b₀ x) _ _ (congrFun (hg.trans hit.symm) x)
  rintro ⟨g,rfl,_⟩
  exact sat.shifted g

variable (Live : J → Prop)

/-- A visible colouring always extends to all components. Fill unseen
components with zero, leaving their base signs unchanged. -/
def pattern (sat : Legal es i j A b₀) (g : Visible es i j A Live → Bool) :
    Patterns es i j A Live := by
  refine ⟨fun x => b₀ x.val ^^ g (visible es i j A Live x),?_⟩
  let f := Function.extend (Subtype.val : Visible es i j A Live → Component es i j A)
    g (fun _ => false)
  refine ⟨⟨_,sat.shifted f⟩,?_⟩
  funext x
  exact congrArg (b₀ x.val ^^ ·)
    (Subtype.val_injective.extend_apply g (fun _ => false) (visible es i j A Live x))

theorem pattern_bijective (sat : Legal es i j A b₀) :
    Function.Bijective (pattern Live sat) := by
  constructor
  · intro f g eq
    funext c
    obtain ⟨_,x,rfl⟩ := c
    exact cancel (b₀ x.val) _ _ (congrFun (congrArg Subtype.val eq) x)
  rintro ⟨_,⟨b,sol⟩,rfl⟩
  obtain ⟨f,rfl,_⟩ := (legal_iff sat b).mp sol
  exact ⟨fun c => f c.val,Subtype.ext rfl⟩

noncomputable def visibleEquiv (sat : Legal es i j A b₀) :
    Patterns es i j A Live ≃ (Visible es i j A Live → Bool) :=
  (Equiv.ofBijective _ (pattern_bijective Live sat)).symm

theorem count [Finite J] (sat : Legal es i j A b₀) :
    Nat.card (Patterns es i j A Live) = 2 ^ Nat.card (Visible es i j A Live) := by
  haveI : Finite (Visible es i j A Live) := by
    apply Finite.of_surjective (visible es i j A Live)
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  rw [Nat.card_congr (visibleEquiv Live sat),Nat.card_fun]
  simp

theorem count_of_no_odd [Finite J] (no : ∀ x, ¬ ParityWalk es i j A x x true) :
    Nat.card (Patterns es i j A Live) = 2 ^ Nat.card (Visible es i j A Live) := by
  obtain ⟨_,sat⟩ := (parity_walk_iff es i j A).mpr no
  exact count Live (es := es) (i := i) (j := j) (A := A) sat

theorem count_of_odd {x : J} (odd : ParityWalk es i j A x x true) :
    Nat.card (Patterns es i j A Live) = 0 := by
  haveI : IsEmpty (Patterns es i j A Live) := by
    constructor
    rintro ⟨_,⟨b,sol⟩,_⟩
    exact (parity_walk_iff es i j A).mp ⟨b,sol⟩ x odd
  exact Nat.card_of_isEmpty

assert_kernel_only component_eq
assert_kernel_only Legal.shifted
assert_kernel_only legal_iff
assert_kernel_only pattern_bijective
assert_kernel_only visibleEquiv
assert_kernel_only count
assert_kernel_only count_of_no_odd
assert_kernel_only count_of_odd

end TetraStereo.Combinatorics.Universal.Flip.Fan.Parity
