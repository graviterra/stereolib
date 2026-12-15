import TetraStereo.Combinatorics.UniversalNoiseHexFrame

/-!
# Ring coordinates and the exact measurement image

Use cyclic order P₀,M₁,P₂,M₀,P₁,M₂ where Pᵢ = mᵢ+uᵢ and Mᵢ = mᵢ−uᵢ.
The measured vector contains the opposite squared distances in order
03, 14, 25. For unit bonds the inner product of the two directions out
of any vertex is 1−q/2, giving the tetrahedral value −1/3 at q = 8/3.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Cycle (q : ℝ) (p : Fin 6 → V) : Prop :=
  ∀ i : Fin 6, ‖p i-p (i+1)‖^2 = 1 ∧ ‖p i-p (i+2)‖^2 = q

def obs (p : Fin 6 → V) : Fin 3 → ℝ :=
  ![‖p 0-p 3‖^2,‖p 1-p 4‖^2,‖p 2-p 5‖^2]

def ring (m u : Fin 3 → V) : Fin 6 → V :=
  ![m 0+u 0,m 1-u 1,m 2+u 2,m 0-u 0,m 1+u 1,m 2-u 2]

def even (p : Fin 6 → V) : Fin 3 → V := ![p 0,p 4,p 2]
def odd (p : Fin 6 → V) : Fin 3 → V := ![p 3,p 1,p 5]
def centers (p : Fin 6 → V) (i : Fin 3) := (1/2:ℝ) • (even p i + odd p i)
def halves (p : Fin 6 → V) (i : Fin 3) := (1/2:ℝ) • (even p i - odd p i)

variable {q : ℝ} {m u : Fin 3 → V} {p : Fin 6 → V}

theorem Cycle.dot (h : Cycle q p) (i : Fin 6) :
    ⟪p i - p (i+1), p (i+2)-p (i+1)⟫_ℝ = 1-q/2 := by
  have b := (h (i+1)).1
  rw [add_assoc,show (1:Fin 6)+1 = 2 by decide,norm_sub_rev] at b
  have e := norm_sub_sq_real (p i - p (i+1)) (p (i+2)-p (i+1))
  rw [sub_sub_sub_cancel_right,(h i).2,(h i).1,b] at e
  linarith

private theorem rev {v w : V} {s : ℝ} (h : ‖v-w‖^2 = s) : ‖w-v‖^2 = s :=
  by rwa [norm_sub_rev]

theorem Frame.cycle (h : Frame q m u) : Cycle q (ring m u) := by
  intro i
  fin_cases i
  · exact ⟨(h 0 1 (by decide)).2.2,(h 0 2 (by decide)).1⟩
  · exact ⟨rev (h 2 1 (by decide)).2.2,(h 1 0 (by decide)).2.1⟩
  · exact ⟨(h 2 0 (by decide)).2.2,(h 2 1 (by decide)).1⟩
  · exact ⟨rev (h 1 0 (by decide)).2.2,(h 0 2 (by decide)).2.1⟩
  · exact ⟨(h 1 2 (by decide)).2.2,(h 1 0 (by decide)).1⟩
  · exact ⟨rev (h 0 2 (by decide)).2.2,(h 2 1 (by decide)).2.1⟩

theorem cycle_iff : Cycle q (ring m u) ↔ Frame q m u := by
  refine ⟨fun h i j ne => ?_,Frame.cycle⟩
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact ⟨rev (h 4).2,rev (h 1).2,(h 0).1⟩
  · exact ⟨(h 0).2,(h 3).2,rev (h 5).1⟩
  · exact ⟨(h 4).2,(h 1).2,rev (h 3).1⟩
  · exact ⟨rev (h 2).2,rev (h 5).2,(h 4).1⟩
  · exact ⟨rev (h 0).2,rev (h 3).2,(h 2).1⟩
  · exact ⟨(h 2).2,(h 5).2,rev (h 1).1⟩

theorem obs_ring (m u : Fin 3 → V) : obs (ring m u) = d u := by
  funext i
  fin_cases i
  · exact opposite m u 0
  · exact rev (opposite m u 1)
  · exact opposite m u 2

theorem restore (p : Fin 6 → V) : ring (centers p) (halves p) = p := by
  have e (i : Fin 3) : centers p i + halves p i = even p i := by unfold centers halves; module
  have o (i : Fin 3) : centers p i - halves p i = odd p i := by unfold centers halves; module
  funext j
  fin_cases j
  · exact e 0
  · exact o 1
  · exact e 2
  · exact o 0
  · exact e 1
  · exact o 2

theorem Cycle.frame (h : Cycle q p) : Frame q (centers p) (halves p) :=
  cycle_iff.mp (by rwa [restore])

theorem obs_halves (p : Fin 6 → V) : d (halves p) = obs p := by
  rw [← obs_ring (centers p),restore]

theorem image_iff (q : ℝ) (v : Fin 3 → ℝ) :
    (∃ p, Cycle q p ∧ obs p = v) ↔ ∃ m u, Frame q m u ∧ d u = v := by
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨_,_,h.frame,obs_halves p⟩
  rintro ⟨m,u,h,rfl⟩
  exact ⟨_,h.cycle,obs_ring m u⟩

theorem Frame.positive (h : Frame q m u) (lo : 1 < q) (i : Fin 3) :
    0 < d u i := by
  have ex : ∃ j : Fin 3, i ≠ j := by
    by_cases e : i = 0
    · exact ⟨1,by rw [e]; decide⟩
    exact ⟨0,e⟩
  obtain ⟨j,n⟩ := ex
  have pos : u i ≠ 0 := by
    intro f
    have a := h.dot i j n
    rw [f,inner_zero_left] at a
    linarith only [a,lo]
  exact mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr pos) 2)

theorem Cycle.injective (h : Cycle q p) (lo : 1 < q) : Function.Injective p := by
  have one (i : Fin 6) : p i ≠ p (i+1) := by
    intro e
    have g := (h i).1
    rw [e,sub_self,norm_zero] at g
    norm_num at g
  have two (i : Fin 6) : p i ≠ p (i+2) := by
    intro e
    have g := (h i).2
    rw [e,sub_self,norm_zero] at g
    linarith only [g,lo]
  have opp (i : Fin 3) : 0 < obs p i := by
    rw [← obs_halves]
    exact h.frame.positive lo i
  have three (i : Fin 6) : p i ≠ p (i+3) := by
    have pos : 0 < ‖p i - p (i+3)‖^2 := by
      fin_cases i
      · exact opp 0
      · exact opp 1
      · exact opp 2
      · rw [norm_sub_rev]; exact opp 0
      · rw [norm_sub_rev]; exact opp 1
      · rw [norm_sub_rev]; exact opp 2
    intro e
    rw [e,sub_self,norm_zero] at pos
    norm_num at pos
  have all : ∀ i j : Fin 6,
      i=j ∨ j=i+1 ∨ i=j+1 ∨ j=i+2 ∨ i=j+2 ∨ j=i+3 := by decide
  intro i j e
  rcases all i j with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact (one i e).elim
  · exact (one j e.symm).elim
  · exact (two i e).elim
  · exact (two j e.symm).elim
  exact (three i e).elim

assert_kernel_only Cycle.dot
assert_kernel_only Frame.cycle
assert_kernel_only cycle_iff
assert_kernel_only obs_ring
assert_kernel_only restore
assert_kernel_only Cycle.frame
assert_kernel_only obs_halves
assert_kernel_only image_iff
assert_kernel_only Frame.positive
assert_kernel_only Cycle.injective

end
end TetraStereo.Combinatorics.Universal.Noise.Hex
