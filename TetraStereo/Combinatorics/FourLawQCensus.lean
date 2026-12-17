import TetraStereo.Combinatorics.FourLawQPatterns

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Fold
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {k : ℕ}

theorem six_colors : Fintype.card Varied = 6 := by
  letI : DecidablePred (fun b : Paint => ¬ Uniform b) := fun b => by unfold Uniform;infer_instance
  letI : Fintype Varied := Subtype.fintype _
  convert (show Fintype.card Varied = 6 by decide +kernel) using 1
  congr 1
  exact Subsingleton.elim _ _

/-- Exact number of labelled binary words which cannot synthesize their
own two-step selector, including both constant words. -/
theorem failure_count (hq : ((p-1)/2).Prime) (large : 7 ≤ p) :
    Fintype.card {x : ZMod p → Bool // ¬ Selectable x} = 6*p+2 := by
  let f : Code p → {x : ZMod p → Bool // ¬ Selectable x} :=
    fun w => ⟨realize p w,(parametrization hq large _).mpr ⟨w,rfl⟩⟩
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => injective hq large (congrArg Subtype.val h),?_⟩
    rintro ⟨x,h⟩
    obtain ⟨w,e⟩ := (parametrization hq large x).mp h
    exact ⟨w,Subtype.ext e⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f bij)]
  unfold Code
  rw [Fintype.card_sum,Fintype.card_prod,ZMod.card,Fintype.card_bool,six_colors]
  omega

assert_kernel_only failure_count
#print axioms failure_count

end Fold
end Spectral

end Law

end
end TetraStereo.Four
