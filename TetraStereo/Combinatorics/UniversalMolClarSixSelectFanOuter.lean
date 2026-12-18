import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanHemi

/-! # Hemisphere chains are supported on the outer grid boundary
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

open Function
variable {J : Type*} {j : J} {L : List J} {N k : ℕ} {C : Ch J}

def Outer (N : ℕ) (S : Finset J) (p : Node J) : Prop :=
  InGrid (2*N) S p ∧ ∃ i, i ∉ S ∧ (p i = 0 ∨ p i = 2*N)

theorem stripe_grid {S : Finset J} {p : Node J} (h : InGrid (2*N) S p)
    (j : J) (t : k < 2*N) :
    InGrid (2*N) (insert j S) (update p j k) := by
  intro i
  by_cases e : i = j
  · subst i; simpa using t
  simp only [update_of_ne e,mem_insert,e,false_or]
  exact h i

theorem box_grid (N : ℕ) (L : List J) : On (box N L) (InGrid (2*N)) := by
  induction L with
  | nil =>
    intro u v eq
    exact eq ∅ (fun _ => N) (fun i => by simp; omega)
  | cons j L ih =>
    intro u v eq
    apply ih
    intro S p m
    exact sum_congr rfl fun _ g => eq _ _ (stripe_grid m j (mem_Ico.mp g).2)

theorem cap_outer (h : j ∉ L) (t : k = 0 ∨ k = 2*N) :
    On (endPt j k (box N L)) (Outer N) := by
  intro u v eq
  apply (box_grid N L).and (box_flat N h)
  rintro S p ⟨g,b,_⟩
  apply eq
  refine ⟨?_,j,b,by simpa using t⟩
  intro i
  by_cases e : i = j
  · subst i
    simp [b]
    omega
  rw [update_of_ne e]
  exact g i

theorem side_outer (h : Flat C j N) (e : On C (Outer N))
    (m : 0 < N) (a : ℕ) {b : ℕ} (t : b ≤ 2*N) :
    On (stripe j a b C) (Outer N) := by
  intro u v eq
  apply e.and h
  rintro S p ⟨⟨g,i,d,z⟩,_,f⟩
  have ne : i ≠ j := by rintro rfl; omega
  refine sum_congr rfl fun k r => eq _ _ ⟨stripe_grid g j ((mem_Ico.mp r).2.trans_le t),i,
    by simp [ne,d],?_⟩
  simpa only [update_of_ne ne] using z

theorem hemi_outer (m : 0 < N) (h : L.Nodup) (b : Bool) : On (hemi N b L) (Outer N) := by
  induction L generalizing b with
  | nil => intro u v _; rfl
  | cons j L ih =>
    obtain ⟨t,d⟩ := List.nodup_cons.mp h
    have s : On (shell N L) (Outer N) := by
      rw [shell_split N d]
      exact (ih d true).add (ih d false)
    rw [hemi]
    exact (cap_outer t (by split <;> simp)).add
      (side_outer (box_flat N t).bd s m _ (by split <;> omega))

assert_kernel_only hemi_outer
end
end TetraStereo.Clar.Six.Fan
