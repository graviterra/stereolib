import TetraStereo.Engine.RingContactSimplex
import TetraStereo.Engine.RingContactExample

/-!
# One contact swap trades an entire family of recoverable distributions

These are comparisons of calculated calibrated moments on fixed libraries.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactSwap
open RingContactAffine RingContactLaw RingContactLine RingContactSingle
open RingContactSimplex RingContactTriangle RingContactExample RingProtonSignal
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- For any library with a third label, on an occupied pair the single
readings are automatically ambiguous. -/
theorem edge_iff {X : Type*} {F H : X → ℝ} {μ : Law X} {a b c : X}
    (ha : Positive μ a) (hb : Positive μ b) (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (supp : Supported μ (fun x => x=a ∨ x=b)) :
    Synergy F H μ ↔ Separated F H a b ∧ OneSide F H a b :=
  ⟨fun h => (pair_iff ha hb ab supp).mp h.2.2,fun e =>
    ⟨ambiguous ha hb ab ca cb,ambiguous ha hb ab ca cb,(pair_iff ha hb ab supp).mpr e⟩⟩

section Alkaloid
open RingContactReplay.Alkaloid

theorem new_family {μ : Law Row} (p : Supported μ (fun x => x = .c ∨ x = .d)) :
    Synergy L R μ := by
  obtain ⟨x,hx⟩ := occupied μ
  have h : Positive μ Row.c ∨ Positive μ Row.d := by
    rcases p x hx with e|e
    · exact Or.inl (e ▸ hx)
    · exact Or.inr (e ▸ hx)
  obtain ⟨f,k⟩ := individually h
  exact ⟨f,k,sufficient p (Or.inl straddle.1.2.1.ne) new_side⟩

theorem traded {μ ν : Law Row} (pa : Positive μ .a) (pd : Positive μ .d)
    (old : Supported μ (fun x => x = .a ∨ x = .d))
    (qc : Positive ν .c) (new : Supported ν (fun x => x = .c ∨ x = .d)) :
    (Synergy L S μ ∧ ¬ Determines L R μ) ∧
    (¬ Determines L S ν ∧ Synergy L R ν) := by
  have ad := straddle.1.1.trans straddle.1.2.1
  have ne := ne_of_apply_ne L ad.ne
  exact ⟨⟨(edge_iff pa pd ne (ne_of_apply_ne L straddle.1.1.ne')
    (ne_of_apply_ne L straddle.1.2.1.ne) old).mpr ⟨Or.inl ad.ne,old_side⟩,
    fun h => new_miss (necessary h pa pd ne)⟩,
    old_hides_major qc,new_family new⟩

/-- The trade is forced for ANY second scalar, not just the chosen two. -/
theorem impossible {μ ν : Law Row} (pa : Positive μ .a) (pd : Positive μ .d)
    (qc : Positive ν .c) (qd : Positive ν .d) (H : Row → ℝ) :
    ¬ (Determines L H μ ∧ Determines L H ν) := by
  have ad := straddle.1.1.trans straddle.1.2.1
  exact fun ⟨h,k⟩ => no_both H ⟨necessary h pa pd (ne_of_apply_ne L ad.ne),
    necessary k qc qd (ne_of_apply_ne L straddle.1.2.1.ne)⟩

end Alkaloid

namespace Chair
open RingContactReplay.Chair

/-- Individual reporters at C4 against the same C3 proton. -/
def A (x : Row) : ℝ := ↑(signal (geom x) 15 14)
def B (x : Row) : ℝ := ↑(signal (geom x) 16 14)

theorem three : Triangle A B .a .b .c := by
  constructor
  · unfold det A B
    norm_cast
    decide +kernel
  · intro x
    cases x <;> simp

theorem chair_library :
    (∃ μ : Law Row, ¬ Single A μ) ∧ (∃ μ : Law Row, ¬ Single B μ) ∧
    ∀ μ : Law Row, Determines A B μ :=
  global_iff.mpr ⟨.a,.b,.c,three⟩

/-- If the two arms are not resolved, summing before averaging still works
on these three geometries. -/
theorem grouped : ∀ μ : Law Row, Determines L S μ := by
  apply all_laws (a := .a) (b := .b) (c := .c)
  refine ⟨?_,three.2⟩
  unfold det L S
  norm_cast
  decide +kernel

assert_kernel_only three
assert_kernel_only chair_library
assert_kernel_only grouped
end Chair

assert_kernel_only edge_iff
assert_kernel_only new_family
assert_kernel_only traded
assert_kernel_only impossible
end
end TetraStereo.Engine.RingContactSwap
