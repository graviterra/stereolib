import TetraStereo.Combinatorics.UniversalMolPortBasic

/-!
# Keeping every intermediate state on a path of reversible moves

A wire specifies the set of assignments for each pair of endpoint
states. Joining two wires in series retains the joint state, even
when that state is determined by the first endpoint. A parallel pair
uses common endpoints and separate interior assignments.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

namespace Wire
variable {A I : Type}

abbrev Cable (I : Type) := I → I → Type

def series (X Y : Cable I) : Cable I := fun i j => Σ k, X i k × Y k j

def parallel (X Y : Cable I) : Cable I := fun i j => X i j × Y i j

def direct (f : I → Option I) : Cable I := fun i j => PLift (f i = some j)

structure Models (X : Cable I) (f : I → Option I) : Prop where
  exactAt : ∀ i j, Nonempty (X i j) ↔ f i = some j
  unique : ∀ i j, Subsingleton (X i j)

theorem direct_models (f : I → Option I) : Models (direct f) f :=
  ⟨fun _ _ => ⟨fun ⟨x⟩ => x.down,fun h => ⟨⟨h⟩⟩⟩,fun _ _ => inferInstanceAs (Subsingleton (PLift _))⟩

variable {X Y : Cable I} {f g : I → Option I}

theorem Models.series_of (u : Models X f) (v : Models Y g) {h : I → Option I}
    (spec : ∀ i j, (∃ k, f i = some k ∧ g k = some j) ↔ h i = some j) :
    Models (series X Y) h := by
  constructor
  · intro i j
    rw [← spec]
    constructor
    · rintro ⟨⟨k,x,y⟩⟩
      exact ⟨k,(u.exactAt i k).mp ⟨x⟩,(v.exactAt k j).mp ⟨y⟩⟩
    · rintro ⟨k,l,r⟩
      obtain ⟨x⟩ := (u.exactAt i k).mpr l
      obtain ⟨y⟩ := (v.exactAt k j).mpr r
      exact ⟨⟨k,x,y⟩⟩
  · intro i j
    constructor
    rintro ⟨k,x,y⟩ ⟨l,z,t⟩
    have e := Option.some.inj (((u.exactAt i k).mp ⟨x⟩).symm.trans ((u.exactAt i l).mp ⟨z⟩))
    subst l
    rw [(u.unique i k).elim x z,(v.unique k j).elim y t]

theorem Models.parallel_of (u : Models X f) (v : Models Y g) {h : I → Option I}
    (spec : ∀ i j, (f i = some j ∧ g i = some j) ↔ h i = some j) :
    Models (parallel X Y) h := by
  constructor
  · intro i j
    rw [← spec,← u.exactAt,← v.exactAt]
    exact ⟨fun ⟨x,y⟩ => ⟨⟨x⟩,⟨y⟩⟩,fun ⟨⟨x⟩,⟨y⟩⟩ => ⟨x,y⟩⟩
  · intro i j
    letI := u.unique i j
    letI := v.unique i j
    exact inferInstanceAs (Subsingleton (X i j × Y i j))

def path (p : System A I) : Word A → Cable I
  | [] => direct some
  | a::w => series (direct (p.step a)) (path p w)

theorem path_models (p : System A I) (w : Word A) : Models (path p w) (run p w) := by
  induction w with
  | nil => exact direct_models some
  | cons a w ih =>
    exact (direct_models (p.step a)).series_of ih fun i j => by
      rw [run,Option.bind_eq_some_iff]

assert_kernel_only Models.series_of
assert_kernel_only Models.parallel_of
assert_kernel_only path_models
end Wire
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

