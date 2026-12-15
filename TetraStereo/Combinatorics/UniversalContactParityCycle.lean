import TetraStereo.Combinatorics.UniversalContactParity

/-!
# The exact obstruction is a closed walk of odd parity

The walk bit is the required XOR along the walk. Forbidding equality
contributes a true bit. Forbidding inequality contributes a false bit.
A free edge contributes neither step. An impossible edge contributes
both, and therefore gives a contradictory walk even on two vertices.

The graph theorem works without a finite vertex type or decidable
equality. The executable version uses an exhaustive list of vertices.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

variable {J E : Type}

inductive ParityWalk (es : List E) (i j : E → J) (allow : E → Bool → Bool) :
    J → J → Bool → Prop where
  | refl (x : J) : ParityWalk es i j allow x x false
  | edge (e : E) (mem : e ∈ es) (k : Bool) (denied : allow e k = false) :
      ParityWalk es i j allow (i e) (j e) k
  | symm {x y k} (path : ParityWalk es i j allow x y k) :
      ParityWalk es i j allow y x k
  | trans {x y z a b} (left : ParityWalk es i j allow x y a)
      (right : ParityWalk es i j allow y z b) :
      ParityWalk es i j allow x z (a ^^ b)

variable {es : List E} {i j : E → J} {allow : E → Bool → Bool}

private theorem xor_of_denied (a b k : Bool) (ne : (a == b) ≠ k) : (a ^^ b) = k := by
  decide +revert

theorem ParityWalk.required {b : J → Bool}
    (sat : ∀ e ∈ es, allow e (b (i e) == b (j e)) = true) {x y k}
    (path : ParityWalk es i j allow x y k) : (b x ^^ b y) = k := by
  induction path with
  | refl x => cases b x <;> rfl
  | edge e mem k denied =>
    apply xor_of_denied
    intro eq
    have good := sat e mem
    rw [eq,denied] at good
    contradiction
  | symm _ ih => rw [Bool.xor_comm,ih]
  | @trans x y z a c _ _ ih₁ ih₂ =>
    rw [← ih₁,← ih₂]
    cases b x <;> cases b y <;> cases b z <;> rfl

private theorem ParityWalk.same_class {x y k} (path : ParityWalk es i j allow x y k) :
    (fun z => ∃ a, ParityWalk es i j allow x z a) =
      (fun z => ∃ a, ParityWalk es i j allow y z a) := by
  funext z
  apply propext
  constructor
  · rintro ⟨a,p⟩
    exact ⟨_,path.symm.trans p⟩
  rintro ⟨a,p⟩
  exact ⟨_,path.trans p⟩

private theorem choose_eq {P Q : J → Prop} (p : ∃ x, P x) (q : ∃ x, Q x) (eq : P = Q) :
    Classical.choose p = Classical.choose q := by
  subst Q
  rfl

private theorem conflict_bit (a b : Bool) : (a ^^ ((a == b) ^^ b)) = true := by
  decide +revert

/-- Solve by choosing one root in each connected component of the
forced relations. Every vertex receives the parity of a path back
to that root. A failed permission would close a walk of odd parity. -/
theorem parity_walk_iff (es : List E) (i j : E → J) (allow : E → Bool → Bool) :
    (∃ b : J → Bool, ∀ e ∈ es, allow e (b (i e) == b (j e)) = true) ↔
    ∀ x, ¬ ParityWalk es i j allow x x true := by
  constructor
  · rintro ⟨b,sat⟩ x odd
    have h := odd.required sat
    cases h' : b x <;> simp [h'] at h
  intro no
  have exists_root (x : J) : ∃ y, ∃ a, ParityWalk es i j allow x y a := ⟨x,false,.refl x⟩
  let root (x : J) := Classical.choose (exists_root x)
  have reach (x : J) : ∃ a, ParityWalk es i j allow x (root x) a :=
    Classical.choose_spec (exists_root x)
  let b (x : J) := Classical.choose (reach x)
  have back (x : J) : ParityWalk es i j allow x (root x) (b x) :=
    Classical.choose_spec (reach x)
  refine ⟨b,fun e mem => ?_⟩
  by_contra bad
  have edge : ParityWalk es i j allow (i e) (j e) (b (i e) == b (j e)) :=
    .edge e mem _ (Bool.eq_false_iff.mpr bad)
  have eq : root (i e) = root (j e) :=
    choose_eq (exists_root _) (exists_root _) edge.same_class
  have path := (back (i e)).symm.trans (edge.trans (back (j e)))
  rw [eq,conflict_bit] at path
  exact no _ path

theorem parityM_walk_iff [DecidableEq J] (xs : List J) (es : List E)
    (i j : E → J) (allow : E → Bool → Bool) (full : ∀ x, x ∈ xs) :
    (parityM xs es i j allow).out = true ↔ ∀ x, ¬ ParityWalk es i j allow x x true :=
  (parityM_iff xs es i j allow full).trans (parity_walk_iff es i j allow)

assert_kernel_only ParityWalk.required
assert_kernel_only parity_walk_iff
assert_kernel_only parityM_walk_iff

end TetraStereo.Combinatorics.Universal.Flip.Fan
