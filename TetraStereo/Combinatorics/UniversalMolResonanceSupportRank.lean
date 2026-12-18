import TetraStereo.Combinatorics.UniversalMolResonanceSingletAudit

/-!
# No nonzero singlet is supported on any subset of the displayed strings

Use twelve raising rows to eliminate the twelve possible coefficients.
The only divisions needed are cancellation of doubling, three times.
The proof applies to arbitrary real or complex amplitudes and retains
the human transcription of arXiv:2011.12266v1, equation (23).
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
namespace SupportRank

/-- One-based index in the display. Only indices 1 through 12 are used. -/
def term (i : ℕ) : Config := display23[i-1]?.getD (fun _ => false)

/-- All displayed inputs that can raise to this output, in site order. -/
def inputs (s : Config) : List Config :=
  ((List.finRange 6).filter (fun i => s i && decide (flip s i ∈ display23))).map (flip s)

theorem certificate :
    inputs ![true,true,false,false,true,true] = [term 7] ∧
    inputs ![true,true,true,false,true,false] = [term 10,term 8,term 7] ∧
    inputs ![true,false,true,false,true,true] = [term 12,term 8] ∧
    inputs ![false,true,true,false,true,true] = [term 12,term 10] ∧
    inputs ![false,false,true,true,true,true] = [term 12,term 6] ∧
    inputs ![true,false,true,true,true,false] = [term 6,term 3,term 8,term 2] ∧
    inputs ![true,false,true,true,false,true] = [term 9,term 2] ∧
    inputs ![true,false,false,true,true,true] = [term 9,term 3] ∧
    inputs ![false,true,true,true,true,false] = [term 6,term 5,term 10,term 4] ∧
    inputs ![false,true,true,true,false,true] = [term 11,term 4] ∧
    inputs ![false,true,false,true,true,true] = [term 11,term 5] ∧
    inputs ![true,true,true,true,false,false] = [term 4,term 2,term 1] := by
  decide +kernel

variable {R : Type*} [AddCommGroup R]

theorem restrict (v : Config → R) (off : ∀ s, s ∉ display23 → v s = 0) (s : Config) :
    ((inputs s).map v).sum = ladder true v s := by
  unfold inputs ladder
  induction List.finRange 6 with
  | nil => rfl
  | cons i l ih =>
    by_cases h : s i = true
    · by_cases e : flip s i ∈ display23
      · simp only [List.filter_cons,h,e,decide_true,Bool.and_self,if_true,
          List.map_cons,List.sum_cons,ih]
      simp [h,e,off _ e] at ih ⊢
      exact ih
    simp [h] at ih ⊢
    exact ih

variable [IsAddTorsionFree R]

private theorem triangle {a b c : R} (h : c + b = 0) (j : a + b = 0) (k : a + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have e : b = c := add_left_cancel (j.trans k.symm)
  have z : b = 0 := by
    apply IsAddTorsionFree.nsmul_right_injective (show (2:ℕ) ≠ 0 by decide)
    change (2 : ℕ) • b = (2 : ℕ) • (0 : R)
    rw [two_nsmul,smul_zero]
    rwa [← e] at h
  rw [z] at j
  exact ⟨by simpa using j,z,e.symm.trans z⟩

/-- The raising map has zero kernel even after allowing any of the
twelve coefficients to vanish. No normalization or signs are assumed. -/
theorem no_partial_support (v : Config → R) (off : ∀ s, s ∉ display23 → v s = 0)
    (killed : ∀ s, ladder true v s = 0) : v = 0 := by
  have test {s : Config} {l : List Config} (h : inputs s = l) : (l.map v).sum = 0 := by
    rw [← h,restrict v off,killed]
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := certificate
  have z := test a
  have b' := test b
  have c' := test c
  have d' := test d
  have e' := test e
  have f' := test f
  have g' := test g
  have h' := test h
  have i' := test i
  have j' := test j
  have k' := test k
  have l' := test l
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    at z b' c' d' e' f' g' h' i' j' k' l'
  rw [z,add_zero] at b'
  obtain ⟨z12,z8,z10⟩ := triangle b' c' d'
  rw [z12,zero_add] at e'
  rw [e',z8,zero_add,zero_add] at f'
  obtain ⟨z9,z2,z3⟩ := triangle f' g' h'
  rw [e',z10,zero_add,zero_add] at i'
  obtain ⟨z11,z4,z5⟩ := triangle i' j' k'
  rw [z4,z2,zero_add,zero_add] at l'
  funext s
  by_cases mem : s ∈ display23
  · have enumeration : display23 =
        [term 1,term 2,term 3,term 4,term 5,term 6,
         term 7,term 8,term 9,term 10,term 11,term 12] := rfl
    rw [enumeration] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals assumption
  exact off s mem

assert_kernel_only certificate
assert_kernel_only restrict
assert_kernel_only no_partial_support
end SupportRank
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
