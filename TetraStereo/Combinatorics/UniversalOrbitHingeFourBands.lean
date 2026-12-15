import TetraStereo.Combinatorics.UniversalOrbitHingeFourCross

/-!
# How many cycle lengths must be allowed to vary?

Opposite labels 0 and 2 may be exchanged at the final comparison.
Keep the four edge windows independent, including zero tolerances.
Three edges must be free. Each of the two differences has to
change somewhere, and at least one pair has to admit unequal
lengths in both orders at the endpoints.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}


structure Width where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def Width.Valid (e : Width) : Prop := 0 ≤ e.a ∧ 0 ≤ e.b ∧ 0 ≤ e.c ∧ 0 ≤ e.d

def Width.Three (e : Width) : Prop :=
  (0 < e.a ∧ 0 < e.b ∧ (0 < e.c ∨ 0 < e.d)) ∨
  (0 < e.c ∧ 0 < e.d ∧ (0 < e.a ∨ 0 < e.b))

def band (t : ℚ) := Band.closed (1-t) (1+t)

def rules (e : Width) : List (Constraint (Fin 4)) :=
  [.bond 0 1 (band e.a), .bond 2 1 (band e.b),
   .bond 0 3 (band e.c), .bond 2 3 (band e.d)]

def room (e : Width) := domain (compile (List.finRange 4) (rules e))

theorem in_room {e : Width} {ρ : Config} :
    ρ ∈ room e ↔ Function.Injective (decode ρ) ∧
      |‖decode ρ 0 - decode ρ 1‖-1| ≤ (e.a : ℝ) ∧
      |‖decode ρ 2 - decode ρ 1‖-1| ≤ (e.b : ℝ) ∧
      |‖decode ρ 0 - decode ρ 3‖-1| ≤ (e.c : ℝ) ∧
      |‖decode ρ 2 - decode ρ 3‖-1| ≤ (e.d : ℝ) := by
  have window (t : ℚ) (x : ℝ) : (band t).contains x ↔ |x-1| ≤ (t:ℝ) := by
    simp [band,Band.closed,Band.contains,abs_le]
    intro _
    rw [add_comm (1:ℝ)]
  change (compile _ _).Holds _ ↔ _
  rw [compile_iff (List.finRange 4) _ _ (fun i => List.mem_finRange i)]
  simp [Realizes,rules,Constraint.Holds,window]

variable {e : Width} {ρ σ : Config}

private theorem pinned {t : ℚ} (n : ¬ 0 < t) {x : ℝ} (h : |x-1| ≤ t) : x = 1 := by
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (h.trans (by exact_mod_cast le_of_not_gt n)))

private theorem first_pair (h : ρ ∈ room e) (n : defect (decode ρ) 1 ≠ 0) :
    0 < e.a ∨ 0 < e.b := by
  by_contra! r
  obtain ⟨_,a,b,_⟩ := in_room.mp h
  exact n (by rw [defect,pinned (not_lt.mpr r.1) a,pinned (not_lt.mpr r.2) b,sub_self])

private theorem second_pair (h : ρ ∈ room e) (n : defect (decode ρ) 3 ≠ 0) :
    0 < e.c ∨ 0 < e.d := by
  by_contra! r
  obtain ⟨_,_,_,c,d⟩ := in_room.mp h
  exact n (by rw [defect,pinned (not_lt.mpr r.1) c,pinned (not_lt.mpr r.2) d,sub_self])

private theorem release {u v : ℚ} {i : Fin 4} (fix : swap i = i)
    (m : Proper (decode σ) ((-decode ρ) ∘ swap)) (n : defect (decode ρ) i ≠ 0)
    (a : |‖decode ρ 0-decode ρ i‖-1| ≤ u) (b : |‖decode ρ 2-decode ρ i‖-1| ≤ v)
    (g : |‖decode σ 0-decode σ i‖-1| ≤ u) (k : |‖decode σ 2-decode σ i‖-1| ≤ v) :
    0 < u ∧ 0 < v := by
  have d := ((sameShape_iff 1 _ _).mpr m).1
  have f := d 0 i
  have l := d 2 i
  simp only [Function.comp_apply,fix,swap_zero,swap_two,Atlas.neg_distance] at f l
  constructor
  · by_contra z
    exact n (by rw [defect,← f,pinned z a,pinned z g,sub_self])
  by_contra z
  exact n (by rw [defect,← l,pinned z b,pinned z k,sub_self])

theorem necessary (h : Mirror.bypass mark (room e) ρ) : e.Three := by
  obtain ⟨⟨_,p,_,l⟩,⟨_,q,_,r⟩⟩ := must_separate h
  obtain ⟨σ,w,γ,hγ⟩ := h
  have m := swap_necessary γ (fun t => (hγ t).2) w
  have endpoints : JoinedIn {z | z ∈ room e ∧ Mirror.Chiral mark z} ρ σ := ⟨γ,hγ⟩
  obtain ⟨_,a,b,c,d⟩ := in_room.mp endpoints.source_mem.1
  obtain ⟨_,f,g,j,k⟩ := in_room.mp endpoints.target_mem.1
  rcases nonzero endpoints.source_mem.2 with n|n
  · have both := release swap_one m n a b f g
    exact .inl ⟨both.1,both.2,second_pair p l⟩
  have both := release swap_three m n c d j k
  exact .inr ⟨both.1,both.2,first_pair q r⟩

assert_kernel_only in_room
assert_kernel_only necessary
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
