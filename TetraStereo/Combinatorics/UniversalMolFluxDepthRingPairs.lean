import TetraStereo.Combinatorics.UniversalMolFluxDepthRingJoint
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingSum

/-!
# Counting both labelled paths

Giving the central sign and the four exceptions determines the
entire left word. There is only one remaining test on the right
word, equality of the two endpoint changes.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


namespace Ring
open HexagonStrip
variable {n i j : ℕ} {s t : ℝ} {z : Profile}

def Compact (n : ℕ) (w : FiveSigns × RailWord n) : Prop :=
  (∑ i, if w.1 i then (1:ℝ) else -1) +
    (↑(2*n+1 : ℕ) - (5:ℝ)) * (if w.1 2 then (1:ℝ) else -1) = total w.2

theorem left_sum (hn : 3 ≤ n) (a : FiveSigns) :
    total (fiveWord n a) = (∑ i, if a i then (1:ℝ) else -1) +
    (↑(2*n+1 : ℕ) - (5:ℝ)) * (if a 2 then (1:ℝ) else -1) :=
  sum_block hn (fun i => if a i then 1 else -1)

noncomputable def pairEquiv (hn : 3 ≤ n) :
    {w // Compact n w} ≃ {u // Joint n u} :=
  Equiv.ofBijective (fun w => ⟨(fiveWord n w.val.1,w.val.2),
    (joint_iff hn _).mpr ⟨⟨_,rfl⟩,(left_sum hn w.val.1).trans w.property⟩⟩) (by
    constructor
    · intro w v e
      have h : (fiveWord n w.val.1,w.val.2) = (fiveWord n v.val.1,v.val.2) :=
        congrArg Subtype.val e
      rw [Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (fiveWord_injective hn h.1) h.2)
    rintro ⟨⟨l,r⟩,h⟩
    obtain ⟨⟨a,ha⟩,eq⟩ := (joint_iff hn _).mp h
    change fiveWord n a = l at ha
    subst l
    exact ⟨⟨(a,r),(left_sum hn a).symm.trans eq⟩,rfl⟩)

assert_kernel_only left_sum
assert_kernel_only pairEquiv
end Ring
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

