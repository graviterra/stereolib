import TetraStereo.Combinatorics.UniversalRingNetworkObstruction
import TetraStereo.Combinatorics.UniversalRingNetworkCriterion
import TetraStereo.Combinatorics.UniversalRingNetworkHinge

/-!
# Exact symmetry diagnosis for two heads with at least three shared paths

The path interiors are free to turn independently about the common axis.
Two independent chords suffice to identify each such site. The only
remaining ambiguity is exchange of the two heads, and one unequal pair
of incident lengths rules it out.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex.Twins
open HexagonStrip Universal.Choice.Orbit Equiv Recover Network Filter Topology Set
noncomputable section

variable {n : ℕ} {fused : Bool} {p q : Site n → V}

def Splayed (p : Site n → V) :=
  ∀ i : Fin n, Triangle (p (.inr i)) (p (.inl false)) (p (.inl true))

theorem tied_iff : Tied p ↔ Preserved (table p) (exchange n) := by
  refine ⟨Tied.preserves,fun h i => ?_⟩
  simpa using h (.inl true) (.inr i)

theorem locked_tie (lock : Locked (Bond fused) p q) : Tied q ↔ Tied p :=
  ⟨fun tie => tie.locked (fused := fused) fun i j b => (lock i j b).symm,
    fun tie => tie.locked lock⟩

private theorem heads_only (g : Perm (Site n)) (spoke : ∀ i, g (.inr i) = .inr i) :
    g = 1 ∨ g = exchange n := by
  have head (b : Bool) : ∃ c, g (.inl b) = .inl c := by
    rcases e : g (.inl b) with c|i
    · exact ⟨c,rfl⟩
    exact absurd (g.injective (e.trans (spoke i).symm)) (by simp)
  obtain ⟨a,ha⟩ := head false
  obtain ⟨b,hb⟩ := head true
  have ab : a ≠ b := by
    rintro rfl
    exact absurd (g.injective (ha.trans hb.symm)) (by simp)
  cases a <;> cases b
  · exact (ab rfl).elim
  · left; apply Equiv.ext
    rintro (c|i)
    · cases c <;> assumption
    exact spoke i
  · right; apply Equiv.ext
    rintro (c|i)
    · cases c <;> simp [ha,hb]
    simp [spoke]
  · exact (ab rfl).elim

private theorem two_more (hn : 3 ≤ n) (i : Fin n) :
    ∃ j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_cases h : i.val = 0
  · exact ⟨⟨1,by omega⟩,⟨2,by omega⟩,by simp [Fin.ext_iff,h]⟩
  by_cases k : i.val = 1
  · exact ⟨⟨0,by omega⟩,⟨2,by omega⟩,by simp [Fin.ext_iff,k]⟩
  exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp [Fin.ext_iff,h,k]⟩

private theorem free_chord (hn : 3 ≤ n) (g : Perm (Site n))
    (ne : g ≠ 1) (nx : g ≠ exchange n) :
    ∃ i j : Fin n, g (.inr i) ≠ .inr i ∧ g (.inr j) ≠ .inr i ∧ j ≠ i := by
  obtain ⟨i,move⟩ := not_forall.mp (show ¬∀ i, g (.inr i) = .inr i from
    fun h => nx ((heads_only g h).resolve_left ne))
  obtain ⟨j,k,ij,ik,jk⟩ := two_more hn i
  by_cases bad : g (.inr j) = .inr i
  · exact ⟨i,k,move,fun eq => jk (Sum.inr.inj (g.injective (bad.trans eq.symm))),ik.symm⟩
  exact ⟨i,j,move,bad,ij.symm⟩

private theorem spoke_edges (fused : Bool) (i : Fin n) (l : Site n)
    (e : Bond fused (.inr i) l ∨ Bond fused l (.inr i)) :
    l = .inl false ∨ l = .inl true := by
  rcases l with b|j
  · cases b <;> simp
  simp [Bond,edge] at e

/-- A complete network with just one missing pair cannot reveal any
central candidate by flexing. The exceptional distance can vary, but
its unordered pair cannot move to a different unordered pair. -/
theorem one_missing {I : Type} {p : I → V} {bond : I → I → Prop}
    (a b : I) (only : ∀ i j, i ≠ j → ¬bond i j → (i = a ∧ j = b) ∨ (i = b ∧ j = a)) :
    blind (candidates bond p) (family bond (table p)) = candidates bond p := by
  apply le_antisymm (fun _ h => h.1)
  intro g hg
  refine ⟨hg,?_⟩
  rintro _ ⟨_,⟨q,_,rfl⟩,lock⟩ i j
  by_cases e : i = j
  · simp [table,e]
  by_cases h : bond i j
  · rw [lock _ _ ((hg.1 i j).mpr h),lock i j h,hg.2 i j]
  have hit := only (g i) (g j) (g.injective.ne e) (mt (hg.1 _ _).mp h)
  rcases only i j e h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hit with ⟨l,r⟩|⟨l,r⟩ <;> simp [table,l,r,norm_sub_rev]

theorem fused_two (p : Site 2 → V) :
    blind (candidates (Bond true) p) (family (Bond true) (table p)) =
      candidates (Bond true) p := by
  apply one_missing (.inr 0) (.inr 1)
  unfold Bond
  decide

/-- The exact permanent subgroup is unchanged by restricting observations
to any neighbourhood of the centre. -/
theorem permanent (hn : 3 ≤ n) (hp : Function.Injective p) (s : Splayed p)
    (fused : Bool) {U : Set (Table (Site n))} (u : U ∈ 𝓝 (table p))
    (g : Perm (Site n)) :
    g ∈ blind (candidates (Bond fused) p) (family (Bond fused) (table p) ∩ U) ↔
      g = 1 ∨ Tied p ∧ g = exchange n := by
  constructor
  · intro h
    by_cases ne : g = 1
    · exact .inl ne
    by_cases nx : g = exchange n
    · subst g; exact .inr ⟨tied_iff.mpr h.1.2,rfl⟩
    obtain ⟨i,j,gi,gj,ji⟩ := free_chord hn g ne nx
    have start : Locked (Bond fused) p p := fun _ _ _ => rfl
    have bound : ∀ x ∈ ({.inr i} : Set (Site n)), ∀ y ∉ ({.inr i} : Set (Site n)),
        Bond fused x y ∨ Bond fused y x → y = .inl false ∨ y = .inl true := by
      rintro x (rfl : x = .inr i) y _ e
      exact spoke_edges _ _ y e
    have near : ∀ᶠ q in 𝓝 p, table q ∈ cell (table p) ∩ U :=
      (continuous_table.tendsto p).eventually
        (inter_mem ((cell_open _).mem_nhds (center _)) u)
    have sep : (Sum.inr j : Site n) ∉ ({.inr i} : Set (Site n)) := by simp [ji]
    obtain ⟨q,⟨lock,_,same,moved⟩,inj,c,m⟩ :=
      ((move_block start (mem_singleton _) sep bound (s i) (s j)).and_eventually
        ((keep_injective hp).and near)).exists
    have eq : Preserved (table q) g := h.2 _ ⟨⟨c,⟨q,inj,rfl⟩,lock⟩,m⟩
    exact absurd ((eq (.inr i) (.inr j)).symm.trans
      ((same _ _ (iff_of_false gi gj)).trans (h.1.2 _ _))) moved
  rintro (rfl|⟨tie,rfl⟩)
  · exact Subgroup.one_mem _
  exact ⟨tie.candidate fused,fun E e => tie.survives fused E e.1⟩

theorem hinges (hn : 3 ≤ n) (s : Splayed p) (h : ¬ Tied p) (fused : Bool) :
    Hinges (Bond fused) p := by
  intro g hg ne
  have nx : g ≠ exchange n := by
    rintro rfl
    exact h (tied_iff.mpr hg.2)
  obtain ⟨i,j,gi,gj,ji⟩ := free_chord hn g ne nx
  exact ⟨.inr i,.inr j,.inl false,.inl true,gi,gj,by simp [ji],spoke_edges _ i,s i,s j⟩

/-- A single placement, chosen before the hidden marking and its
faithful reading, resolves every candidate by ordinary equalities. -/
theorem reconstruction (hn : 3 ≤ n) (hp : Function.Injective p) (s : Splayed p)
    (h : ¬ Tied p) (fused : Bool) :
    ∃ᶠ q in 𝓝 p, Locked (Bond fused) p q ∧ Function.Injective q ∧
      table q ∈ family (Bond fused) (table p) ∧
      ∀ (m : Marking (Site n)) (Y : Type) (read : Table (Site n) → Y),
        Marks (Bond fused) m → Faithful m read →
        ∀ g ∈ candidates (Bond fused) p,
          relabel g (table q) ∈ family (Bond fused) (table p) ∧
          (read (table q) = read (relabel g (table q)) ↔ g ∈ stabilizer m (table p)) := by
  apply ((hinges hn s h fused).separate hp).mono
  rintro q ⟨lock,inj,c,k⟩
  have e : table q ∈ family (Bond fused) (table p) := ⟨c,⟨q,inj,rfl⟩,lock⟩
  refine ⟨lock,inj,e,fun m Y read hm f g hg => ⟨copy_mem e hg,?_⟩⟩
  rw [response f c hg.2]
  constructor
  · rintro ⟨b,hb,v⟩
    have eq := k _ ((candidates _ _).mul_mem hg ((candidates _ _).inv_mem (supported hm hb))) v
    rwa [mul_inv_eq_one.mp eq]
  exact fun h => ⟨g,h,by rw [mul_inv_cancel]; exact fun _ _ => rfl⟩

/-- The joint identifiability test reduces to one comparison of the
two lists of incident bond lengths, at every strictly positive radius. -/
theorem joint_dichotomy (hn : 3 ≤ n) (hp : Function.Injective p) (s : Splayed p)
    (fused : Bool) {r : ℝ} (hr : 0 < r) :
    JointIdentifies (Bond fused) p (ball (Bond fused) p r) ↔ ¬ Tied p := by
  rw [joint_criterion (local_window _ hp hr),separates_iff,eq_bot_iff]
  have eq := permanent hn hp s fused (Metric.ball_mem_nhds _ hr)
  constructor
  · intro sub tie
    exact nontrivial n (sub ((eq _).mpr (.inr ⟨tie,rfl⟩)))
  intro no g hg
  exact ((eq g).mp hg).resolve_right fun v => no v.1

assert_kernel_only joint_dichotomy
assert_kernel_only reconstruction
assert_kernel_only permanent
assert_kernel_only hinges
assert_kernel_only one_missing
assert_kernel_only fused_two
assert_kernel_only tied_iff
assert_kernel_only locked_tie

end
end TetraStereo.Combinatorics.RingBoundary.Flex.Twins
