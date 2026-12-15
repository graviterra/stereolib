import TetraStereo.Combinatorics.UniversalHingeSpatial
import TetraStereo.Combinatorics.UniversalHingeCircleFrame

/-! # Finite requests on a circle of possible positions

Only planes with a normal not parallel to the base are used. Therefore
all requests here apply even when one of the new bonds meets the base at
a right angle and its circle plane contains a previous endpoint.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Across (a b n : V) := ¬ ∃ t : ℝ, n = t • (b-a)

def Safe (a b : V) (P : V → Prop) :=
  ∃ S : List (V × V), (∀ q ∈ S, Across a b q.1) ∧
    ∀ x, (∀ q ∈ S, ⟪q.1,x-q.2⟫_ℝ ≠ 0) → P x

variable {a b c d n : V} {P Q : V → Prop}

theorem Across.ne (h : Across a b n) : n ≠ 0 :=
  fun e => h ⟨0,by rw [e,zero_smul]⟩

theorem Across.symm (h : Across a b n) : Across b a n := by
  rintro ⟨t,e⟩
  exact h ⟨-t,by rw [neg_smul,← smul_neg,neg_sub]; exact e⟩

theorem Safe.symm (h : Safe a b P) : Safe b a P := by
  obtain ⟨S,hS,g⟩ := h
  exact ⟨S,fun q h => (hS q h).symm,g⟩

theorem Safe.weaken (h : Safe a b P) (f : ∀ x, P x → Q x) : Safe a b Q := by
  obtain ⟨S,hS,g⟩ := h
  exact ⟨S,hS,fun x ok => f x (g x ok)⟩

theorem Safe.free (h : ∀ x, P x) : Safe a b P :=
  ⟨[],by simp,fun x _ => h x⟩

theorem Safe.both (h : Safe a b P) (k : Safe a b Q) :
    Safe a b (fun x => P x ∧ Q x) := by
  obtain ⟨S,hS,g⟩ := h
  obtain ⟨T,hT,f⟩ := k
  refine ⟨S ++ T,fun q h => ?_,fun x ok => ?_⟩
  · exact (List.mem_append.mp h).elim (hS q) (hT q)
  exact ⟨g x (fun q hq => ok q (List.mem_append_left _ hq)),
    f x (fun q hq => ok q (List.mem_append_right _ hq))⟩

theorem Safe.each {I : Type} (xs : List I) (R : I → V → Prop)
    (h : ∀ i ∈ xs, Safe a b (R i)) : Safe a b (fun x => ∀ i ∈ xs, R i x) := by
  induction xs with
  | nil => exact Safe.free (by simp)
  | cons i xs ih =>
    have e := h i (by simp)
    have g := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    exact (e.both g).weaken (fun x hx => by simpa using hx)

theorem Safe.plane (h : Across a b n) (c : V) : Safe a b (fun x => ⟪n,x-c⟫_ℝ ≠ 0) :=
  ⟨[(n,c)],fun q hq => by rw [List.mem_singleton.mp hq]; exact h,
    fun _ f => f (n,c) (by simp)⟩

theorem tangent (ab : a ≠ b) : ∃ n : V, Across a b n ∧ ⟪n,b-a⟫_ℝ = 0 := by
  obtain ⟨f⟩ := circleFrame_exists (b-a) (sub_ne_zero.mpr ab.symm)
  have e : ⟪f.u,b-a⟫_ℝ = 0 := (real_inner_comm ..).trans f.du
  have ne : f.u ≠ 0 := norm_ne_zero_iff.mp (by rw [f.u_unit]; norm_num)
  exact ⟨f.u,normal_nonparallel ne e,e⟩

theorem Safe.fresh (ab : a ≠ b) (c : V) : Safe a b (fun x => x ≠ c) := by
  obtain ⟨_,h,_⟩ := tangent ab
  exact (Safe.plane h c).weaken fun x hx e => hx (by rw [e,sub_self,inner_zero_right])

theorem Safe.line (ab : a ≠ b) (cd : c ≠ d) :
    Safe a b (fun x => Bent c d x) := by
  have aux : ∃ n : V, Across a b n ∧ ⟪n,d-c⟫_ℝ = 0 := by
    by_cases h : cp (b-a) (d-c) = 0
    · obtain ⟨t,he⟩ := parallel_of_normal_zero (sub_ne_zero.mpr ab.symm) h
      obtain ⟨n,hn,e⟩ := tangent ab
      exact ⟨n,hn,by rw [he,real_inner_smul_right,e,mul_zero]⟩
    exact ⟨_,normal_nonparallel h (normal_left ..),normal_right ..⟩
  obtain ⟨n,h,e⟩ := aux
  refine (Safe.plane h c).weaken fun x hx g => ?_
  obtain ⟨t,ht⟩ := parallel_of_normal_zero (sub_ne_zero.mpr cd.symm) g
  exact hx (by rw [ht,real_inner_smul_right,e,mul_zero])

theorem Safe.points (ab : a ≠ b) (xs : List V) :
    Safe a b (fun x => x ∉ xs ∧ ∀ c ∈ xs, ∀ d ∈ xs, c ≠ d → Bent c d x) := by
  have f := Safe.each xs (fun c x => x ≠ c) (fun c _ => Safe.fresh ab c)
  have g : Safe a b (fun x => ∀ c ∈ xs, ∀ d ∈ xs, c ≠ d → Bent c d x) := by
    apply Safe.each xs (fun c x => ∀ d ∈ xs, c ≠ d → Bent c d x)
    intro c _
    apply Safe.each xs (fun d x => c ≠ d → Bent c d x)
    intro d _
    by_cases h : c ≠ d
    · exact (Safe.line ab h).weaken fun _ e _ => e
    exact Safe.free fun _ e => (h e).elim
  exact (f.both g).weaken fun x h => ⟨fun e => h.1 x e rfl,h.2⟩

assert_kernel_only Safe.line
assert_kernel_only Safe.points
end
end TetraStereo.Combinatorics.Universal.Hinge
