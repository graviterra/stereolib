import TetraStereo.Combinatorics.UniversalFlipComponents

/-!
# Replacing path queries by compatible small matrix completions

The data consist solely of local distance tables. Agreement on shared
pairs, one PSD matrix per block and a positive two-by-two principal
minor on every attachment suffice. For each reversing block separately,
add a single zero determinant constraint.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Tree

open Set UniversalStereo.Shape
noncomputable section

variable {A : Type} {B : List (Block A)} {lo hi : Block A → Table}

def faceMinor (s : Table) : ℝ :=
  s 0 1 * s 0 2 - ((s 0 1 + s 0 2 - s 1 2) / 2)^2

theorem faceMinor_eq (p : Pose) : faceMinor (lengths p) = area p := by
  have eq := norm_sub_sq_real (p 1-p 0) (p 2-p 0)
  rw [sub_sub_sub_cancel_right] at eq
  unfold faceMinor lengths area
  rw [norm_sub_rev (p 0) (p 1),norm_sub_rev (p 0) (p 2),eq]
  ring

def domain (B : List (Block A)) (lo hi : Block A → Table) : Set (State A) :=
  {z | z ∈ bands B lo hi ∧ Regular B z}

structure Completion (B : List (Block A)) (lo hi d : Block A → Table) : Prop where
  agree : Consistent B d
  inside : ∀ e ∈ B, Box (lo e) (hi e) (d e)
  clean : ∀ e ∈ B, Clean (d e)
  psd : ∀ e ∈ B, (gramOf (d e)).PosSemidef
  face : ∀ e ∈ B.dropLast, 0 < faceMinor (d e)

theorem from_pose {p : State A} (hp : p ∈ domain B lo hi) :
    Completion B lo hi (read p) := by
  refine ⟨physical _ _,hp.1,fun e _ => lengths_clean _,fun e _ => gramOf_psd _,?_⟩
  intro e h
  rw [read,faceMinor_eq]
  exact hp.2 _ h

theorem Completion.realize {d : Block A → Table} (h : Completion B lo hi d)
    (tree : Built B) :
    ∃ p ∈ domain B lo hi, ∀ e ∈ B, read p e = d e := by
  let r := fun e => canonical (d e)
  have data (e) (he : e ∈ B) : lengths (r e) = d e :=
    funext fun i => funext (canonical_dist _ (h.clean e he).1 (h.clean e he).2 (h.psd e he) i)
  have good (e) (he : e ∈ B.dropLast) : 0 < area (r e) := by
    rw [← faceMinor_eq,data e (List.dropLast_subset _ he)]
    exact h.face _ he
  obtain ⟨p,hp⟩ := tree.assemble _ h.agree _ data good
  refine ⟨p,⟨?_,?_⟩,fun e he => (hp _ he).1⟩
  · intro e he
    rw [(hp e he).1]
    exact h.inside _ he
  intro e he
  rw [← faceMinor_eq,show lengths (p ∘ e) = _ from (hp e (List.dropLast_subset _ he)).1]
  exact h.face _ he

theorem feasible (tree : Built B) :
    (domain B lo hi).Nonempty ↔ ∃ d, Completion B lo hi d := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨read p,from_pose hp⟩
  rintro ⟨d,h⟩
  obtain ⟨p,hp,_⟩ := h.realize tree
  exact ⟨p,hp⟩

theorem flat_completion (tree : Built B) {e : Block A} (he : e ∈ B) :
    (∃ w ∈ domain B lo hi, volume w e = 0) ↔
      ∃ d, Completion B lo hi d ∧ (gramOf (d e)).det = 0 := by
  have det (p : State A) : (gramOf (read p e)).det = volume p e^2 := gramOf_det _
  constructor
  · rintro ⟨p,hp,z⟩
    exact ⟨_,from_pose hp,by rw [det,z]; norm_num⟩
  rintro ⟨d,h,z⟩
  obtain ⟨p,hp,eq⟩ := h.realize tree
  exact ⟨p,hp,sq_eq_zero_iff.mp (by rw [← det,eq _ he,z])⟩

theorem completion_motion (tree : Built B) {p q : State A}
    (hp : p ∈ domain B lo hi) (hq : q ∈ domain B lo hi) :
    JoinedIn (domain B lo hi) p q ↔ ∀ e ∈ B, volume p e * volume q e < 0 →
      ∃ d, Completion B lo hi d ∧ (gramOf (d e)).det = 0 := by
  have conv : Along B (domain B lo hi) := (along_bands _ _ _).regular
  rw [network tree conv (fun _ hz => hz.2) hp hq]
  exact forall_congr' fun _ => forall_congr' fun he => imp_congr_right fun _ =>
    flat_completion tree he

assert_kernel_only faceMinor_eq
assert_kernel_only Completion.realize
assert_kernel_only feasible
assert_kernel_only flat_completion
assert_kernel_only completion_motion

end
end TetraStereo.Combinatorics.Universal.Flip.Tree
