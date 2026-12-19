import TetraStereo.Combinatorics.UniversalRingReconstructionUndirected

/-!
# An invisible extension on the whole equilateral four-ring family

An arbitrary squared-distance table of an equilateral four-cycle is
determined by a common edge value and the two diagonals. The cyclic
and alternating markings give the same permutations of these two
diagonals. Even the permutation multiplicities coincide on arbitrary
joint records of conformations. At a regular tetrahedron these actions
come from nonisomorphic stabilizers of order four. Forgetting the
alternation of the undirected bonds also leaves the orbit sets unchanged
and doubles the order of the central stabilizer.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex.Four
open Universal.Choice.Orbit Universal.Choice.Orbit.Fingerprint Equiv
open HexagonStrip (V)
open Obstruction Obstruction.Undirected
noncomputable section

/-- No constraints on either diagonal are needed. -/
def Equilateral (D : Table I) : Prop :=
  ∃ s, (∀ i, D (i,i) = 0) ∧ (∀ i j, D (i,j) = D (j,i)) ∧
    ∀ i j, i+1 = j ∨ j+1 = i → D (i,j) = s

theorem equilateral_of_edges (p : I → V) (s : ℝ)
    (edge : ∀ i, ‖p i - p (i+1)‖^2 = s) : Equilateral (table p) := by
  refine ⟨s,fun i => by simp [table],fun i j => by simp only [table,norm_sub_rev (p i) (p j)],?_⟩
  rintro i j (rfl|rfl)
  · exact edge i
  · simpa only [table,norm_sub_rev (p (j + 1)) (p j)] using edge j

theorem tetra_edges : Equilateral (table tetra) := by
  refine equilateral_of_edges _ 8 fun i => ?_
  have ne : ∀ j : I, j ≠ j+1 := by decide
  exact (tetra_dist i (i+1)).trans (if_neg (ne i))

/-- Equal entries, ring edges, first diagonal and second diagonal. -/
private def slot (i j : I) : I :=
  ![![0,1,2,1], ![1,0,1,3], ![2,1,0,1], ![1,3,1,0]] i j

private theorem factor {D : Table I} (h : Equilateral D) :
    ∃ v : I → ℝ, ∀ i j, D (i,j) = v (slot i j) := by
  obtain ⟨s,z,sym,edge⟩ := h
  refine ⟨![0,s,D (0,2),D (1,3)],fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact z _ | exact sym _ _ | exact edge _ _ (by decide)

private theorem slot_shift :
    ∀ b k i j, slot (step b k i) (step b k j) = slot (step false k i) (step false k j) := by
  decide

theorem same_shift {D : Table I} (h : Equilateral D) (b : Bool) (k : I) :
    relabel (shift b k) D = relabel (shift false k) D := by
  obtain ⟨v,e⟩ := factor h
  funext ⟨i,j⟩
  exact (e _ _).trans ((congrArg v (slot_shift b k i j)).trans (e _ _).symm)

private theorem slot_dihedral :
    ∀ x i j, slot (turn x i) (turn x j) = slot (step false x.1 i) (step false x.1 j) := by
  decide

theorem same_turn {D : Table I} (h : Equilateral D) (x : I × Bool) :
    relabel (symmetry x) D = relabel (shift false x.1) D := by
  obtain ⟨v,e⟩ := factor h
  funext ⟨i,j⟩
  change D (symmetry x i, symmetry x j) = D (step false x.1 i, step false x.1 j)
  rw [action,action,e,e,slot_dihedral]

theorem same_orbits {D : Table I} (h : Equilateral D) (b : Bool) :
    orbit (mark b) D = orbit (mark false) D := by
  ext F
  constructor
  · rintro ⟨g,a,rfl⟩
    exact ⟨_,allowed_shift false (g 0),(same_shift h b _).symm.trans
      (congrArg (fun k => relabel k D) (normal a).symm)⟩
  rintro ⟨g,a,rfl⟩
  exact ⟨_,allowed_shift b (g 0),by rw [same_shift h b, ← normal a]⟩

theorem same_undirected {D : Table I} (h : Equilateral D) :
    orbit plain D = orbit (mark false) D := by
  ext F
  constructor
  · rintro ⟨g,a,rfl⟩
    have hg : g ∈ Probes.perms plain := by simp [Probes.perms,a]
    rw [dihedral] at hg
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨_,allowed_shift false x.1,(same_turn h x).symm⟩
  rintro ⟨g,a,rfl⟩
  exact ⟨g,forget a,rfl⟩

private theorem base : ∀ b k, step b k 0 = k := by decide

/-- Conformations are indexed by any parameter set, all relabelled
by one common hidden permutation. Even multiplicities agree. -/
theorem all_products {P M : Type*} [CommMonoid M] (q : P → Table I)
    (eq : ∀ p, Equilateral (q p)) (w : (P → Table I) → M) :
    (∏ g ∈ Probes.perms (mark true), w (fun p => relabel g (q p))) =
    ∏ g ∈ Probes.perms (mark false), w (fun p => relabel g (q p)) := by
  have mem (b : Bool) (g : Perm I) : g ∈ Probes.perms (mark b) ↔ Allowed (mark b) g := by
    simp [Probes.perms]
  refine Finset.prod_bij (fun g _ => shift false (g 0)) (fun g _ =>
    (mem _ _).mpr (allowed_shift _ _)) ?_ ?_ ?_
  · intro g ag k ak e
    apply Obstruction.free ((mem _ _).mp ag) ((mem _ _).mp ak) 0
    exact (base false (g 0)).symm.trans ((DFunLike.congr_fun e 0).trans (base false (k 0)))
  · intro g ag
    refine ⟨_,(mem true _).mpr (allowed_shift true (g 0)),?_⟩
    change shift false (step true (g 0) 0) = g
    rw [base, ← normal ((mem _ _).mp ag)]
  · intro g ag
    apply congrArg w
    funext p
    exact (congrArg (fun k => relabel k (q p)) (normal ((mem _ _).mp ag))).trans
      (same_shift (eq p) true (g 0))

theorem same_sensor {D : Table I} (h : Equilateral D) (s t : ℝ) :
    probe (Probes.rows (mark true) D) s t =
      probe (Probes.rows (mark false) D) s t := by
  simp only [probe, Probes.rows, List.map_map, Finset.prod_map_toList, Function.comp_def]
  exact all_products (fun _ : Unit => D) (fun _ => h)
    (fun f => s - (code (Probes.row (f ()))).eval t)

theorem ambiguity :
    Equilateral (table tetra) ∧
    IsEmpty (Recover.stabilizer (mark true) (table tetra) ≃*
      Recover.stabilizer (mark false) (table tetra)) ∧
    ∀ D, Equilateral D → orbit (mark true) D = orbit (mark false) D :=
  ⟨tetra_edges,center_no_iso,fun _ h => same_orbits h true⟩

private def flip : I → I := ![0,1,3,2]

private theorem parity : ∀ b k i j, slot (step b k i) (step b k j) =
    if k = 0 ∨ k = 2 then slot i j else flip (slot i j) := by decide

/-- The two diagonals are the only coordinates on which a cyclic or
alternating relabelling can act nontrivially. -/
theorem preserved_shift {D : Table I} (h : Equilateral D) (b : Bool) (k : I) :
    Preserved D (shift b k) ↔ k = 0 ∨ k = 2 ∨ D (0,2) = D (1,3) := by
  obtain ⟨v,e⟩ := factor h
  have values : D (0,2) = D (1,3) ↔ v 2 = v 3 := by rw [e,e]; rfl
  rw [values, ← or_assoc]
  by_cases even : k = 0 ∨ k = 2
  · refine ⟨fun _ => Or.inl even,fun _ i j => ?_⟩
    change D (step b k i,step b k j) = D (i,j)
    rw [e,e,parity,if_pos even]
  rw [or_iff_right even]
  constructor
  · intro fixed
    have at02 : D (step b k 0,step b k 2) = D (0,2) := fixed 0 2
    rw [e,e,parity,if_neg even] at at02
    exact at02.symm
  · intro eq i j
    have flipped (u : I) : v (flip u) = v u := by
      fin_cases u
      · rfl
      · rfl
      · exact eq.symm
      · exact eq
    change D (step b k i,step b k j) = D (i,j)
    rw [e,e,parity,if_neg even,flipped]

theorem common_half_turn (b : Bool) : shift b 2 = shift true 2 := by
  apply Equiv.ext
  intro i
  cases b <;> fin_cases i <;> rfl

theorem half_nonidentity : shift true 2 ≠ 1 := by
  intro h
  exact (by decide : (2 : I) ≠ 0) (DFunLike.congr_fun h 0)

theorem never_free {D : Table I} (h : Equilateral D) : ¬ Recover.free D :=
  fun a => half_nonidentity (a _ ((preserved_shift h true 2).mpr (.inr (.inl rfl))))

/-- Off the equality locus the two stabilizers agree as actual permutations. -/
theorem unequal_diagonals {D : Table I} (h : Equilateral D) (ne : D (0,2) ≠ D (1,3))
    (b : Bool) (g : Perm I) :
    g ∈ Recover.stabilizer (mark b) D ↔ g = 1 ∨ g = shift true 2 := by
  have zero : shift b 0 = 1 := by
    apply Equiv.ext
    intro i
    cases b <;> fin_cases i <;> rfl
  constructor
  · intro hg
    have p := hg.2
    rw [normal hg.1, preserved_shift h] at p
    rw [normal hg.1]
    rcases p with e | e | e
    · exact .inl (by rw [e,zero])
    · exact .inr (by rw [e,common_half_turn])
    · exact (ne e).elim
  rintro (rfl|rfl)
  · exact (Recover.stabilizer _ _).one_mem
  · rw [← common_half_turn b]
    exact ⟨allowed_shift _ _,(preserved_shift h _ _).mpr (.inr (.inl rfl))⟩

theorem equal_diagonals {D : Table I} (h : Equilateral D) (eq : D (0,2) = D (1,3))
    (b : Bool) : Recover.stabilizer (mark b) D = group b := by
  apply SetLike.ext
  intro g
  refine ⟨fun a => a.1,fun a => ⟨a,?_⟩⟩
  rw [normal (show Allowed (mark b) g from a)]
  exact (preserved_shift h _ _).mpr (.inr (.inr eq))

/-- The symmetry groups become distinguishable abstractly exactly
where their actions on the constrained tables still coincide. -/
theorem wall {D : Table I} (h : Equilateral D) :
    IsEmpty (Recover.stabilizer (mark true) D ≃* Recover.stabilizer (mark false) D) ↔
      D (0,2) = D (1,3) := by
  constructor
  · intro hne
    by_contra ne
    have same : Recover.stabilizer (mark true) D = Recover.stabilizer (mark false) D := by
      apply SetLike.ext
      intro g
      rw [unequal_diagonals h ne,unequal_diagonals h ne]
    rw [same] at hne
    exact hne.false (MulEquiv.refl _)
  intro eq
  rw [equal_diagonals h eq,equal_diagonals h eq]
  exact no_iso

/-- A lift of the diagonal exchange squares to the invisible half-turn
in the cyclic case and to the identity in the alternating case. -/
theorem lift_square {D : Table I} (h : Equilateral D) {b : Bool} {g : Perm I}
    (a : Allowed (mark b) g) (moves : ¬ Preserved D g) :
    g * g = if b then shift true 2 else 1 := by
  have odd : g 0 ≠ 0 ∧ g 0 ≠ 2 := by
    rw [normal a,preserved_shift h] at moves
    exact ⟨fun e => moves (.inl e),fun e => moves (.inr (.inl e))⟩
  cases b
  · exact klein_square a
  have cases' : ∀ i : I, i ≠ 0 → i ≠ 2 → i = 1 ∨ i = 3 := by decide
  rw [normal a]
  rcases cases' (g 0) odd.1 odd.2 with e|e <;> rw [e] <;>
    apply Equiv.ext <;> intro i <;> fin_cases i <;> rfl

/-- One site rotates on the circle about the axis through sites 1 and 3.
At zero the reference is the regular tetrahedron. -/
def hinge (t : ℝ) : I → V :=
  let x := (1 - 2*t^2 + 4*t) / (1 + 2*t^2)
  let y := (1 - 6*t^2 - 4*t) / (1 + 2*t^2)
  ![!₂[x,y,x],tetra 1,tetra 2,tetra 3]

theorem hinge_zero : hinge 0 = tetra := by
  funext i
  fin_cases i
  · norm_num [hinge,tetra]
  · rfl
  · rfl
  · rfl

theorem hinge_continuous : Continuous hinge := by
  apply continuous_pi
  intro i
  fin_cases i
  · simp only [hinge,Fin.zero_eta,Matrix.cons_val_zero]
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro j
    fin_cases j <;> simp <;> fun_prop (disch := intro x; positivity)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

private def X (t : ℝ) := (1 - 2*t^2 + 4*t) / (1 + 2*t^2)
private def Y (t : ℝ) := (1 - 6*t^2 - 4*t) / (1 + 2*t^2)

private theorem circle (t : ℝ) : 2*(X t)^2 + (Y t + 1)^2 = 6 := by
  have pos : 1 + 2*t^2 ≠ 0 := by positivity
  unfold X Y
  field_simp
  ring

theorem hinge_edges (t : ℝ) (i : I) : ‖hinge t i - hinge t (i+1)‖^2 = 8 := by
  fin_cases i
  · change ‖(!₂[X t,Y t,X t] : V) - !₂[1,-1,-1]‖^2 = 8
    norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
    linarith only [circle t]
  · exact (tetra_dist 1 2).trans (if_neg (by decide))
  · exact (tetra_dist 2 3).trans (if_neg (by decide))
  · change ‖(!₂[-1,-1,1] : V) - !₂[X t,Y t,X t]‖^2 = 8
    norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
    linarith only [circle t]

theorem hinge_diagonals (t : ℝ) :
    table (hinge t) (0,2) = 8*(1+2*t)^2 / (1+2*t^2) ∧ table (hinge t) (1,3) = 8 := by
  refine ⟨?_,(tetra_dist 1 3).trans (if_neg (by decide))⟩
  have pos : 1 + 2*t^2 ≠ 0 := by positivity
  change ‖(!₂[X t,Y t,X t] : V) - !₂[-1,1,-1]‖^2 = _
  norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  unfold X Y
  field_simp
  ring

theorem hinge_open {t : ℝ} (ht : 0 < t) :
    table (hinge t) (0,2) ≠ table (hinge t) (1,3) := by
  rw [(hinge_diagonals t).1,(hinge_diagonals t).2]
  exact ne_of_gt ((lt_div_iff₀ (by positivity : 0 < 1 + 2*t^2)).mpr (by nlinarith))

open Filter Set Topology in
/-- Every open neighbourhood contains an actual pair of different
tables of equilateral realizations with equal readings for both markings. -/
theorem nearby_branches (U : Set (I → V)) (hu : IsOpen U) (hp : tetra ∈ U) :
    ∃ p ∈ U, ∃ q ∈ U,
      (∀ i, ‖p i - p (i+1)‖^2 = 8) ∧ (∀ i, ‖q i - q (i+1)‖^2 = 8) ∧
      table p ≠ table q ∧
      ∀ b, relabel (shift b 1) (table p) = table q := by
  have nears : ∀ᶠ t in 𝓝 (0 : ℝ), hinge t ∈ U ∧
      ∀ g : Perm I, Preserved (table tetra) g →
      relabel g (table (hinge t)) ∈ Set.univ ∩ table '' U := by
    have ct : Tendsto hinge (𝓝 0) (𝓝 tetra) := hinge_zero ▸ hinge_continuous.tendsto 0
    exact ct.eventually ((hu.eventually_mem hp).and (nearby_copies hu hp univ_mem))
  obtain ⟨t,⟨u,a⟩,pos⟩ := ((nears.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  have h := equilateral_of_edges _ 8 (hinge_edges t)
  have perm : Preserved (table tetra) (shift true 1) := by
    intro i j
    simp only [tetra_dist,(shift true 1).injective.eq_iff]
  obtain ⟨q,v,e⟩ := (a _ perm).2
  refine ⟨_,u,q,v,hinge_edges t,?_,?_,?_⟩
  · intro i
    change table q (i,i+1) = 8
    rw [e]
    change ‖hinge t (1+i) - hinge t (1+(i+1))‖^2 = 8
    rw [← add_assoc]
    exact hinge_edges _ _
  · rw [e,ne_eq,eq_comm,relabel_iff,preserved_shift h]
    exact fun z => z.elim (by decide) (fun y => y.elim (by decide) (hinge_open pos))
  · intro b
    rw [e,same_shift h b,same_shift h true]

assert_kernel_only hinge_zero
assert_kernel_only hinge_continuous
assert_kernel_only hinge_edges
assert_kernel_only hinge_diagonals
assert_kernel_only hinge_open
assert_kernel_only nearby_branches

assert_kernel_only preserved_shift
assert_kernel_only common_half_turn
assert_kernel_only half_nonidentity
assert_kernel_only never_free
assert_kernel_only unequal_diagonals
assert_kernel_only equal_diagonals
assert_kernel_only wall
assert_kernel_only lift_square

assert_kernel_only equilateral_of_edges
assert_kernel_only tetra_edges
assert_kernel_only same_shift
assert_kernel_only same_turn
assert_kernel_only same_orbits
assert_kernel_only same_undirected
assert_kernel_only all_products
assert_kernel_only same_sensor
assert_kernel_only ambiguity

end
end TetraStereo.Combinatorics.RingBoundary.Flex.Four
