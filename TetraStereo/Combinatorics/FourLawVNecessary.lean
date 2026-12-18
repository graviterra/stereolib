import TetraStereo.Combinatorics.FourLawVImproved

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Closing
open Select
open scoped Classical
variable [Fact p.Prime] {x y : ZMod p → Bool} {u : (ZMod p)ˣ}

theorem share (hp : Odd p) (t : Tie6 x y) (hx : Around x u) : Around y u := by
  obtain ⟨c,hc⟩ := hx
  exact inherited (x := step c 1 x) ⟨(wt_step x c 1).trans t.same,no_tie hp _,
    (shift x c 6).trans t.eq⟩ hc

theorem same_symmetries (hp : Odd p) (t : Tie6 x y) (u : (ZMod p)ˣ) :
    Around x u ↔ Around y u :=
  ⟨share hp t,share hp ⟨t.same.symm,no_tie hp _,t.eq.symm⟩⟩

open Anchor

/-- A possible counterexample has to satisfy these conditions for
every presentation, including both color orientations. -/
structure Hard (x : ZMod p → Bool) : Prop where
  blind : ¬ Selectable x
  small : ∀ u : (ZMod p)ˣ, Around x u → ¬ Closes u
  size : ∀ u : (ZMod p)ˣ, Around x u → (orderOf u)^5 ≤ (p - orderOf u)^3
  failed : ¬ Wins x
  rank : ∀ t : ℝ, (capacity x : ℝ) ≤ spread x t * ((blocks x).card - (capacity x : ℝ))
  quarter : 4 * (capacity x : ℝ) ≤ ((p:ℝ) - 1)*((blocks x).card - (capacity x : ℝ))

theorem hard (hp : Odd p) (eq : scans 6 x = scans 6 y) (bad : x ∉ views y) : Hard x := by
  have tie := (one_arity (by decide : Even 6) (by decide : 0 < 6)).mpr eq
  have f : ¬ Wins x := fun h => bad ((six hp h y).mp tie)
  have s : ∀ u : (ZMod p)ˣ, Around x u → ¬ Closes u :=
    fun _ h cl => bad ((symmetry_six hp h cl y).mp tie)
  exact ⟨fun h => bad ((prime_six hp x y h).mp tie),s,
    fun u h => le_of_not_gt (fun g => s u h (large_closes g)),f,defect f,
    le_of_not_gt (fun h => bad ((quarter_six hp h y).mp tie))⟩

theorem whole (hp : Odd p) (eq : scans 6 x = scans 6 y) (bad : x ∉ views y)
    (z : ZMod p → Bool) (hz : z ∈ views x ∨ z ∈ views y) : Hard z := by
  have diff : scans (orderAt p) x ≠ scans (orderAt p) y :=
    fun h => bad (cutoff.mp le_rfl x y h)
  rcases hz with h|h
  · exact hard hp ((view_eq h _).trans eq)
      (fun e => diff ((view_eq h _).symm.trans (view_eq e _)))
  exact hard hp ((view_eq h _).trans eq.symm)
    (fun e => diff ((view_eq e _).symm.trans (view_eq h _)))

assert_kernel_only whole
assert_kernel_only same_symmetries

end Closing
end Spectral

end Law

end
end TetraStereo.Four
