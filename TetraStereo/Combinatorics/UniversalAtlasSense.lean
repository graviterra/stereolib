import TetraStereo.Combinatorics.UniversalAtlasBase
import TetraStereo.Combinatorics.UniversalAtlasSenseRigid

/-!
# Transporting local constraints across a shared distance table

Agreement on the distances of a list of sites suffices to transfer
every constraint supported there, up to a single reversal for the entire
list. Under reversal all metric constraints persist, including alkene
geometry and disjoint segments. Every satisfied hand fails upon reversal.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip HexagonCage
open scoped InnerProductSpace

variable {I : Type} {p q : I → V} {c d : Constraint I}

theorem support_length (c : Constraint I) : (support c).length ≤ 4 := by
  cases c <;> simp [support]

theorem holds_on_support (eq : ∀ i ∈ support c, p i = q i) :
    c.Holds p ↔ c.Holds q := by
  cases c <;> simp only [support,List.forall_mem_cons] at eq <;>
    simp only [Constraint.Holds,eq]

private theorem normal_product (u v w : V) :
    ⟪cp u v,cp u w⟫_ℝ = ⟪u,u⟫_ℝ * ⟪v,w⟫_ℝ - ⟪u,w⟫_ℝ * ⟪v,u⟫_ℝ := by
  simp only [PiLp.inner_apply]
  simp [cp,Fin.sum_univ_succ]
  ring

private theorem meets_map (R : Shape.Motion) (u v w : V) :
    meets (R u) (R v) (R w) ↔ meets u v w := by
  simp only [meets,← map_smul,← map_add,R.injective.eq_iff]

private theorem proper_holds (m : Proper p q) (c : Constraint I) :
    c.Holds p ↔ c.Holds q := by
  obtain ⟨R,b,hR,e⟩ := m
  have diff (i j : I) : q i - q j = R (p i - p j) := by
    rw [← e,← e,add_sub_add_right_eq_sub,map_sub]
  cases c <;> simp only [Constraint.Holds,Bend,alkene_iff,separated_iff,diff,
    normal_product,meets_map,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map,hR]

private theorem neg_cp (u v : V) : cp (-u) (-v) = cp u v := by
  simp [cp]

theorem metric_neg (h : IsMetric c) (p : I → V) : c.Holds (-p) ↔ c.Holds p := by
  have neg_meets (u v w : V) : meets (-u) (-v) (-w) ↔ meets u v w :=
    meets_map (LinearIsometryEquiv.neg ℝ) u v w
  cases c <;> simp only [IsMetric] at h <;> try contradiction
  all_goals
    simp only [Constraint.Holds,Pi.neg_apply,← neg_sub',norm_neg,inner_neg_neg,Bend,Alkene,
      neg_cp,separated_iff,neg_meets]

theorem exclusive (hc : ¬ IsMetric c) (h : c.Holds p) : ¬ c.Holds (-p) := by
  cases c <;> simp only [IsMetric] at hc <;> try exact (hc trivial).elim
  case hand a i j k s =>
    change s.accepts (volumeAt a p i j k) at h
    change ¬s.accepts (volumeAt a (-p) i j k)
    rw [volume_neg]
    cases s <;> simp only [Sense.accepts] at h ⊢ <;> linarith

variable {xs : List I}

/-- Every constraint on these sites has the same orientation choice,
even when the full poses outside them are unrelated. -/
theorem transport
    (eq : ∀ i ∈ xs, ∀ j ∈ xs, ‖p i - p j‖^2 = ‖q i - q j‖^2) :
    (∀ c : Constraint I, support c ⊆ xs → (c.Holds p ↔ c.Holds q)) ∨
    (∀ c : Constraint I, support c ⊆ xs → (c.Holds p ↔ c.Holds (-q))) := by
  classical
  cases xs with
  | nil =>
    left
    intro c sub
    cases c <;> simp [support] at sub
  | cons a tail =>
    let f : I → I := fun i => if i ∈ a :: tail then i else a
    have mem (i) : f i ∈ a :: tail := by
      unfold f
      split
      · assumption
      exact List.mem_cons_self
    have local_eq (r : I → V) (c : Constraint I) (sub : support c ⊆ a :: tail) :
        c.Holds r ↔ c.Holds (r ∘ f) := by
      apply holds_on_support
      intro i hi
      simp only [Function.comp_apply,f,if_pos (sub hi)]
    have full (i j) : ‖(p ∘ f) i - (p ∘ f) j‖^2 = ‖(q ∘ f) i - (q ∘ f) j‖^2 :=
      eq _ (mem i) _ (mem j)
    rcases proper_or_neg full with pos | neg
    · exact .inl fun c sub => (local_eq p c sub).trans
        ((proper_holds pos c).trans (local_eq q c sub).symm)
    exact .inr fun c sub => (local_eq p c sub).trans
      ((proper_holds neg c).trans (local_eq (-q) c sub).symm)

theorem nonhand (h : IsMetric c)
    (eq : ∀ i ∈ support c, ∀ j ∈ support c, ‖p i - p j‖^2 = ‖q i - q j‖^2) :
    c.Holds p ↔ c.Holds q := by
  rcases transport eq with pos | neg
  · exact pos c (fun _ h => h)
  exact (neg c (fun _ h => h)).trans (metric_neg h q)

/-- Both hands agree on which of the two orientations works. -/
theorem paired_unique (hc : ¬ IsMetric c) (hd : ¬ IsMetric d)
    (eq : ∀ i ∈ support c ++ support d, ∀ j ∈ support c ++ support d,
      ‖p i - p j‖^2 = ‖q i - q j‖^2)
    (holds : c.Holds p ∧ d.Holds p) :
    ((c.Holds q ∧ d.Holds q) ∧ ¬ c.Holds (-q) ∧ ¬ d.Holds (-q)) ∨
    ((c.Holds (-q) ∧ d.Holds (-q)) ∧ ¬ c.Holds q ∧ ¬ d.Holds q) := by
  have left : support c ⊆ support c ++ support d := fun _ h => List.mem_append_left _ h
  have right : support d ⊆ support c ++ support d := fun _ h => List.mem_append_right _ h
  rcases transport eq with pos | neg
  · have a := (pos c left).mp holds.1
    have b := (pos d right).mp holds.2
    exact .inl ⟨⟨a,b⟩,exclusive hc a,exclusive hd b⟩
  have a := (neg c left).mp holds.1
  have b := (neg d right).mp holds.2
  exact .inr ⟨⟨a,b⟩,fun bad => exclusive hc bad a,fun bad => exclusive hd bad b⟩

theorem paired (hc : ¬ IsMetric c) (hd : ¬ IsMetric d)
    (eq : ∀ i ∈ support c ++ support d, ∀ j ∈ support c ++ support d,
      ‖p i - p j‖^2 = ‖q i - q j‖^2)
    (holds : c.Holds p ∧ d.Holds p) :
    (c.Holds q ∧ d.Holds q) ∨ (c.Holds (-q) ∧ d.Holds (-q)) :=
  (paired_unique hc hd eq holds).imp And.left And.left

assert_kernel_only support_length
assert_kernel_only holds_on_support
assert_kernel_only metric_neg
assert_kernel_only exclusive
assert_kernel_only transport
assert_kernel_only nonhand
assert_kernel_only paired_unique
assert_kernel_only paired
end TetraStereo.Combinatorics.UniversalStereo.Atlas
