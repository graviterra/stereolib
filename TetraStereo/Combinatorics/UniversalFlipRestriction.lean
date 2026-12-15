import TetraStereo.Combinatorics.UniversalFlipRuntime
import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.UniversalFlipCompletion

/-!
# A safe rejection test for arbitrary larger stereochemical systems

Any path restricts to any choice of labels. Six named distance bands
suffice even if they are embedded among arbitrary other constraints.
The signed square converts the compiler's length units to squared
distances. Positive lengths use the ordinary square.
-/

namespace TetraStereo.Combinatorics.Universal.Flip
open HexagonStrip UniversalStereo Set

variable {A : Type}

theorem restrict_path {R : Set (A → V)} {S : Set Pose} (e : Fin 4 → A)
    (inside : ∀ z ∈ R, z ∘ e ∈ S) {p q : A → V} (path : JoinedIn R p q) :
    JoinedIn S (p ∘ e) (q ∘ e) := by
  have cont : Continuous (fun z : A → V => z ∘ e) :=
    continuous_pi fun i => continuous_apply (e i)
  exact (path.map cont).mono (by rintro _ ⟨z,hz,rfl⟩; exact inside z hz)

def Six.get (x : Six) : Fin 4 → Fin 4 → ℚ :=
  ![![0,x.ab,x.ac,x.ad],![x.ab,0,x.bc,x.bd],![x.ac,x.bc,0,x.cd],![x.ad,x.bd,x.cd,0]]

def Six.squared (x : Six) : Six :=
  ⟨x.ab * |x.ab|,x.ac * |x.ac|,x.ad * |x.ad|,x.bc * |x.bc|,x.bd * |x.bd|,x.cd * |x.cd|⟩

theorem Six.get_squared (x : Six) (i j : Fin 4) :
    x.squared.table i j = (x.get i j:ℝ) * |(x.get i j:ℝ)| := by
  fin_cases i <;> fin_cases j <;> simp [Six.squared,Six.table,Six.get]

def Covers (cs : List (Constraint A)) (e : Fin 4 → A) (l h : Six) : Prop :=
  ∀ i j, i < j →
    let b := Band.closed (l.get i j) (h.get i j)
    Constraint.bond (e i) (e j) b ∈ cs ∨ Constraint.nonbond (e i) (e j) b ∈ cs

theorem Covers.inside {cs : List (Constraint A)} {e : Fin 4 → A} {l h : Six}
    (cover : Covers cs e l h) {z : A → V} (hz : Realizes cs z) :
    z ∘ e ∈ region l.squared.table h.squared.table := by
  have pair (i j : Fin 4) (lt : i < j) :
      l.squared.table i j ≤ lengths (z ∘ e) i j ∧
        lengths (z ∘ e) i j ≤ h.squared.table i j := by
    have inband : (Band.closed (l.get i j) (h.get i j)).contains ‖z (e i)-z (e j)‖ := by
      rcases cover i j lt with hb|hn
      · exact hz.2 _ hb
      exact hz.2 _ hn
    have signed := (Band.signed_iff _ _).mpr inband
    rw [abs_of_nonneg (norm_nonneg _)] at signed
    rw [Six.get_squared,Six.get_squared,lengths,pow_two]
    simpa [Band.contains,Band.signed,Band.closed] using signed
  intro i j
  rcases lt_trichotomy i j with lt|eq|gt
  · exact pair _ _ lt
  · subst j
    simp [l.squared.clean.2,h.squared.clean.2,(lengths_clean (z ∘ e)).2]
  rw [l.squared.clean.1 i j,h.squared.clean.1 i j,(lengths_clean (z ∘ e)).1 i j]
  exact pair _ _ gt

theorem reject {cs : List (Constraint A)} {e : Fin 4 → A} {l h : Six}
    (cover : Covers cs e l h) {p q : A → V} {x y : QPose}
    (start : p ∘ e = cart x) (finish : q ∘ e = cart y)
    (fail : (motionM l.squared h.squared x y).out ≠ some true) :
    ¬ JoinedIn {z | Realizes cs z} p q := by
  intro path
  have localPath := restrict_path e (fun _ h => cover.inside h) path
  rw [start,finish] at localPath
  exact fail ((motionM_true _ _ _ _).mpr localPath)

assert_kernel_only restrict_path
assert_kernel_only Six.get_squared
assert_kernel_only Covers.inside
assert_kernel_only reject

end TetraStereo.Combinatorics.Universal.Flip
