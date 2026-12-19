import TetraStereo.Combinatorics.UniversalRingNetworkQuinolAction

/-!
# Sharp reconstruction for any collection of hydroquinone torsions

All comparisons below use the entire table of all fourteen atoms.
The only returned information is whether a permitted match exists.
A joint query contains just two pairs, with no reference observation.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

variable {X : Set (Table Site)} {E F : Table Site} {g : Perm Site}

theorem in_K {m : Marking Site} (hm : Marks Bond m) (h : Allowed m g) : g ∈ K :=
  supported hm ((perm_iff m hm g).mpr h)

def register (E F : Table Site) (g : Perm Site) : Set (Table Site × Table Site) :=
  {(E,relabel g E),(F,relabel g F)}

private theorem any_match (h : g ∈ K) :
    ∃ k, Allowed (ink true) k ∧
      (∀ E, B ∈ mask E → relabel k E = relabel g E) := by
  rcases (candidates_iff g).mp h with rfl|rfl|rfl|rfl
  · exact ⟨1,(coloured _).mpr (.inl rfl),fun _ _ => rfl⟩
  · exact ⟨A,(coloured _).mpr (.inr rfl),fun _ _ => rfl⟩
  · exact ⟨1,(coloured _).mpr (.inl rfl),fun _ z => ((relabel_iff _ _).mpr z).symm⟩
  exact ⟨A,(coloured _).mpr (.inr rfl),fun _ z => by
    rw [match_iff,show A * AB⁻¹ = B by apply Equiv.ext; decide]; exact z⟩

private theorem other_match (h : g ∈ K) :
    ∃ k, Allowed (ink true) k ∧
      (∀ E, AB ∈ mask E → relabel k E = relabel g E) := by
  rcases (candidates_iff g).mp h with rfl|rfl|rfl|rfl
  · exact ⟨1,(coloured _).mpr (.inl rfl),fun _ _ => rfl⟩
  · exact ⟨A,(coloured _).mpr (.inr rfl),fun _ _ => rfl⟩
  · exact ⟨A,(coloured _).mpr (.inr rfl),fun _ z => match_iff.mpr z⟩
  exact ⟨1,(coloured _).mpr (.inl rfl),fun _ z => ((relabel_iff _ _).mpr z).symm⟩

private theorem relax (h : Allowed (ink true) g) : Allowed (ink false) g :=
  (plain _).mpr ((candidates_iff g).mp (in_K (ink_marks true) h))

theorem indistinguishable (same : ∀ E ∈ X, B ∈ mask E ∨ AB ∈ mask E) :
    concordant X (orbit (ink false)) (orbit (ink true)) := by
  intro E e F _
  rw [orbit_faithful,orbit_faithful]
  constructor
  · rintro ⟨k,v,rfl⟩
    have m := in_K (ink_marks false) v
    rcases same E e with t|t
    · obtain ⟨z,l,a⟩ := any_match m
      exact ⟨z,l,a _ t⟩
    obtain ⟨z,l,a⟩ := other_match m
    exact ⟨z,l,a _ t⟩
  rintro ⟨k,v,rfl⟩
  exact ⟨k,relax v,rfl⟩

theorem masked_joint (same : (∀ E ∈ X, B ∈ mask E) ∨ (∀ E ∈ X, AB ∈ mask E))
    {R : Set (Table Site × Table Site)} (sub : R ⊆ X ×ˢ X) :
    common (ink false) R ↔ common (ink true) R := by
  constructor
  · rintro ⟨k,v,f⟩
    have m := in_K (ink_marks false) v
    rcases same with t|t
    · obtain ⟨z,l,a⟩ := any_match m
      exact ⟨z,l,fun i u => (a _ (t _ (sub u).1)).trans (f _ u)⟩
    obtain ⟨z,l,a⟩ := other_match m
    exact ⟨z,l,fun i u => (a _ (t _ (sub u).1)).trans (f _ u)⟩
  rintro ⟨k,v,f⟩
  exact ⟨k,relax v,f⟩

theorem pair_solve (e : E ∈ States) (noB : B ∉ mask E) (noAB : AB ∉ mask F)
    (h : g ∈ K) (m : Marking Site) (hm : Marks Bond m) :
    common m (register E F g) ↔ Allowed m g := by
  constructor
  · rintro ⟨k,v,t⟩
    have eq : relabel k E = relabel g E := t _ (mem_insert _ _)
    have fq : relabel k F = relabel g F := t _ (mem_insert_of_mem _ (mem_singleton _))
    have a := match_iff.mp eq
    have b := match_iff.mp fq
    have c := K.mul_mem (in_K hm v) (K.inv_mem h)
    rcases (candidates_iff _).mp c with u|u|u|u
    · rwa [← mul_inv_eq_one.mp u]
    · exact (noB (fixA_forces_B e (u ▸ a))).elim
    · exact (noB (u ▸ a)).elim
    exact (noAB (u ▸ b)).elim
  intro v
  refine ⟨g,v,?_⟩
  rintro i (rfl|t)
  · rfl
  rw [mem_singleton_iff] at t
  rw [t]

/-- Separate readings identify the whole group precisely when some
single shape breaks both end-exchanging operations. -/
theorem ordinary_criterion (sub : X ⊆ States) (closed : Closed X) :
    OrdinaryIdentifies Bond refPose X ↔ ∃ E ∈ X, B ∉ mask E ∧ AB ∉ mask E := by
  constructor
  · intro h
    by_contra! bad
    have all (E) (e : E ∈ X) : B ∈ mask E ∨ AB ∈ mask E :=
      or_iff_not_imp_left.mpr (bad E e)
    exact isotope_difference (h _ _ (ink_marks false) (ink_marks true) (indistinguishable all))
  rintro ⟨E,e,b,t⟩ m n hm hn same
  ext g
  rw [perm_iff _ hm,perm_iff _ hn]
  by_cases k : g ∈ K
  · have one (u : Marking Site) (ok : Marks Bond u) :
        orbit u E = orbit u (relabel g E) ↔ Allowed u g := by
      rw [orbit_faithful,← pair_solve (sub e) b t k u ok]
      simp [common,register]
    exact (one m hm).symm.trans ((same E e _ (closed E e g k)).trans (one n hn))
  exact iff_of_false (fun a => k (in_K hm a)) (fun a => k (in_K hn a))

theorem joint_criterion (sub : X ⊆ States) (closed : Closed X) :
    JointIdentifies Bond refPose X ↔ (∃ E ∈ X, B ∉ mask E) ∧ (∃ F ∈ X, AB ∉ mask F) := by
  constructor
  · intro h
    by_contra! bad
    have all : (∀ E ∈ X, B ∈ mask E) ∨ (∀ E ∈ X, AB ∈ mask E) := by
      by_cases u : ∀ E ∈ X, B ∈ mask E
      · exact .inl u
      push Not at u
      exact .inr (bad u)
    exact isotope_difference (h _ _ (ink_marks false) (ink_marks true) fun _ _ r =>
      masked_joint all r)
  rintro ⟨⟨E,e,b⟩,⟨F,f,t⟩⟩ m n hm hn same
  ext g
  rw [perm_iff _ hm,perm_iff _ hn]
  by_cases k : g ∈ K
  · have inc : register E F g ⊆ X ×ˢ X := by
      rintro i (rfl|v)
      · exact ⟨e,closed E e g k⟩
      rw [mem_singleton_iff] at v
      rw [v]
      exact ⟨f,closed F f g k⟩
    rw [← pair_solve (sub e) b t k m hm,← pair_solve (sub e) b t k n hn]
    exact same _ ((finite_singleton _).insert _) inc
  exact iff_of_false (fun a => k (in_K hm a)) (fun a => k (in_K hn a))

assert_kernel_only in_K
assert_kernel_only indistinguishable
assert_kernel_only masked_joint
assert_kernel_only pair_solve
assert_kernel_only ordinary_criterion
assert_kernel_only joint_criterion

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
