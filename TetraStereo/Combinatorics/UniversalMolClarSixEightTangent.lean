import TetraStereo.Combinatorics.UniversalMolClarSixEightTriples

/-! # The five-constraint certificate, including the real tangent
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


theorem all_rows {k : ℕ} {a b c d e f : ℝ} {s : Finset (Fin 5)}
    (u : 1 ≤ k) (v : k ≤ 3) (p : Plane k a b c d e f) (m : s ∈ choices k)
    (h : ∀ i ∈ s, rows a b c d e f i = 0) : False := by
  interval_cases k
  · exact pairs p m h
  · exact triples p m h
  exact fours p m h

theorem tangent : Correct (points (-1)) := by
  rintro k s ⟨⟨U,V⟩,a,i,j,p⟩
  have q : k.val+1 ≤ 3 := by omega
  refine all_rows (Nat.succ_pos _) q
    (plane q (body_degree U) (body_degree V) (body_real U) (body_real V) p.free)
    s.property (fun n h => ?_)
  rw [←points_test]
  exact a ⟨n,h⟩

def packet : Finset ℂ := {oneZ,twoZ,threeZ,fourZ}

theorem packet_size : packet.card = 4 := by
  have e : Real.sqrt 2 ≠ Real.sqrt 3 := by
    intro t
    have h := congrArg (fun x : ℝ => x^2) t
    norm_num at h
  norm_num [packet,oneZ,twoZ,threeZ,fourZ,Complex.ext_iff,e]

theorem packet_above : Above packet := by
  intro z h
  simp only [packet,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl <;> norm_num [oneZ,twoZ,threeZ,fourZ]

theorem packet_choices (z : ℂ) : insert z packet ⊆ univ.image (points z) := by
  intro w h
  simp only [packet,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact mem_image.mpr ⟨0,mem_univ _,rfl⟩
  · exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
  · exact mem_image.mpr ⟨2,mem_univ _,rfl⟩
  · exact mem_image.mpr ⟨3,mem_univ _,rfl⟩
  exact mem_image.mpr ⟨4,mem_univ _,rfl⟩

theorem packet_flex : Flexible 3 packet :=
  tangent.flexible ((subset_insert _ _).trans (packet_choices _)) packet_size packet_above

assert_kernel_only tangent
assert_kernel_only packet_flex
end
end TetraStereo.Clar.Six.Eight
