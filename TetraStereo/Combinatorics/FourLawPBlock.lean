import TetraStereo.Combinatorics.FourLawPSplit

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

namespace Witness
variable {H : Type} [AddCommGroup H] [Fintype H]

def spike (i : ZMod n) : ℤ := (if i = 0 then (n : ℤ) else 0) - 1

theorem spike_zero : ∑ i : ZMod n, spike i = 0 := by
  simp [spike,sum_sub_distrib,ZMod.card]

omit [NeZero n] in
theorem spike_asym (hn : 3 ≤ n) (a : ZMod n) : spike a ≠ -spike (0 : ZMod n) := by
  simp only [spike,↓reduceIte]
  split <;> omega

def Obstruction (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :=
  ∃ x y : G → Bool → ℂ, Rational x ∧ Rational y ∧ Deck k x y ∧
    ¬ ∃ a : G, y = fun u => x (a+u)

theorem conflict (F B : G → ℤ) (hn : 3 ≤ n)
    (char : ∀ u v, B (u+v) = B u * B v) (sq : ∀ u, B u ^ 2 = 1)
    (b0 : B 0 = 1) (pin : ∀ u, F u = F 0 → B u = 1)
    (vanish : ∀ M : List G, M.length + 3 ≤ k → ∑ u, block F M u * B u = 0) :
    Obstruction (G × ZMod n) k := by
  have rat (e : ℤ) : Rational (imagePair F B (spike (n := n)) e) := by
    intro a i
    exact ⟨pair F B spike e a i,by simp [imagePair]⟩
  refine ⟨_,_,rat 1,rat (-1),split_deck F B spike char sq spike_zero vanish,?_⟩
  rintro ⟨⟨u,v⟩,e⟩
  have h (i : Bool) : pair F B (spike (n := n)) (-1) (0,0) i =
      pair F B spike 1 (u,v) i := by
    apply Int.cast_injective (α := ℂ)
    simpa only [show (u,v) + (0,0) = (u,v) by simp] using congrFun (congrFun e (0,0)) i
  have hu : B u = 1 := pin u (h false).symm
  apply spike_asym hn v
  simpa [pair,b0,hu] using (h true).symm

/-- Two periodic signals with incompatible alignment over the common
two-part. The long factor must appear at least three times and the
four-cycle at least twice. -/
theorem four_times (hn : 3 ≤ n) : Obstruction (ZMod 4 × ZMod n) 4 := by
  let F : ZMod 4 → ℤ := fun i => ![1,0,-1,0] i
  let B : ZMod 4 → ℤ := fun i => ![1,-1,1,-1] i
  refine conflict F B hn (by decide +kernel) (by decide +kernel) rfl
    (by decide +kernel) ?_
  rintro (_|⟨i,_|⟨j,L⟩⟩) h
  · decide +kernel
  · exact (show ∀ t, ∑ u, block F [t] u * B u = 0 by decide +kernel) i
  simp at h

assert_kernel_only four_times

end Witness

end Spectral

end Law

end
end TetraStereo.Four
