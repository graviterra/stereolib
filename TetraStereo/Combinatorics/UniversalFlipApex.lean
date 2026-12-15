import TetraStereo.Combinatorics.UniversalFlipApexLine

/-!
# A freely moving auxiliary apex

Within any open neighborhood of a point coplanar with a prescribed
triangle there is an apex coplanar with that triangle and off every
one of finitely many lines. The prescribed triangle may have zero
area. Only the pairs defining forbidden lines must be distinct.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

open HexagonStrip UniversalStereo Set
open scoped InnerProductSpace

variable {J : Type}

/-- The conclusion holds locally on the entire prescribed plane. -/
theorem free_apex_near (xs : List J) (a b : J → V)
    (ne : ∀ i ∈ xs, a i ≠ b i) (u v w : V)
    {U : Set V} (op : IsOpen U) (p : V) (hp : p ∈ U) (flat : orient ![p,u,v,w] = 0) :
    ∃ x ∈ U, orient ![x,u,v,w] = 0 ∧ ∀ i ∈ xs, 0 < area ![x,a i,b i,a i] := by
  induction xs generalizing U p with
  | nil => exact ⟨p,hp,flat,by simp⟩
  | cons i xs ih =>
    obtain ⟨q,hq,hf,good⟩ :=
      avoid_line p u v w (a i) (b i) (ne i (by simp)) flat (op.mem_nhds hp)
    have cont : Continuous (fun x : V => area ![x,a i,b i,a i]) := by
      change Continuous (fun x : V => ‖a i-x‖^2 * ‖b i-x‖^2 - ⟪a i-x,b i-x⟫_ℝ^2)
      fun_prop
    have op' : IsOpen (U ∩ {x | 0 < area ![x,a i,b i,a i]}) :=
      op.inter (isOpen_lt continuous_const cont)
    obtain ⟨x,⟨hx,hi⟩,he,h⟩ := ih (fun j hj => ne j (List.mem_cons_of_mem _ hj))
      op' q ⟨hq,good⟩ hf
    refine ⟨x,hx,he,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|h'
    · exact hi
    exact h j h'

theorem free_apex (xs : List J) (a b : J → V)
    (ne : ∀ i ∈ xs, a i ≠ b i) (u v w : V) :
    ∃ x : V, orient ![x,u,v,w] = 0 ∧ ∀ i ∈ xs, 0 < area ![x,a i,b i,a i] := by
  have e : orient ![u,u,v,w] = 0 := by
    change det (u-u) (v-u) (w-u) = 0
    simp [det]
  obtain ⟨x,_,hx⟩ := free_apex_near xs a b ne u v w isOpen_univ u (mem_univ _) e
  exact ⟨x,hx⟩

assert_kernel_only free_apex_near
assert_kernel_only free_apex

end TetraStereo.Combinatorics.Universal.Flip
