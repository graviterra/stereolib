import TetraStereo.Combinatorics.UniversalRingNetworkFamily
import TetraStereo.Combinatorics.UniversalRingNetworkPalette

/-!
# An invisible exchange on bridged and fused networks

Two heads share n two-edge paths and optionally a direct bond. Every
spoke is equidistant from both heads. Swapping the heads then fixes the
entire table at every exact-length placement. One pair of equal colours
can either occupy both heads or occupy a head and one spoke. Even a
single common relabelling across an arbitrary collection of tables
does not distinguish these two colourings.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex.Twins
open HexagonStrip Universal.Choice.Orbit Equiv Recover Network
noncomputable section

abbrev Site (n : ℕ) := Bool ⊕ Fin n

variable {n : ℕ} {fused split : Bool}

/-- The cases (3,false) and (2,true) are K₂,₃ and K₄ minus one edge. -/
def edge (fused : Bool) : Site n → Site n → ℕ
  | .inl a, .inl b => if fused && a != b then 1 else 0
  | .inr _, .inr _ => 0
  | _, _ => 1

def Bond (fused : Bool) (i j : Site n) := edge fused i j = 1

def hue (split : Bool) : Site n → ℕ
  | .inl b => if split && b then 1 else 0
  | .inr i => if split && i.val == 0 then 0 else i.val + 1

def mark (n : ℕ) (fused split : Bool) : Marking (Site n) :=
  ⟨hue split, edge fused⟩

theorem marks (n : ℕ) (fused split : Bool) :
    Marks (Bond fused) (mark n fused split) := by
  rintro (a|i) (b|j) <;> simp [mark,Bond,edge]

theorem same_composition (hn : 2 ≤ n) (fused : Bool) :
    ∃ σ : Perm (Site n), ∀ i,
      (mark n fused true).kind i = (mark n fused false).kind (σ i) := by
  let z : Fin n := ⟨0,by omega⟩
  refine ⟨swap (.inl true) (.inr z),?_⟩
  rintro (b|i)
  · cases b <;> simp [mark,hue,swap_apply_def,z]
  by_cases eq : i = z
  · subst i; simp [mark,hue,z]
  have nz : i.val ≠ 0 := fun e => eq (Fin.ext e)
  simp [mark,hue,swap_apply_def,eq,nz]

def exchange (n : ℕ) : Perm (Site n) :=
  swap (.inl false) (.inl true)

@[simp] theorem exchange_head (b : Bool) :
    exchange n (.inl b) = .inl (!b) := by
  cases b <;> simp [exchange]

@[simp] theorem exchange_spoke (i : Fin n) :
    exchange n (.inr i) = .inr i := by
  simp [exchange,swap_apply_def]

theorem nontrivial (n : ℕ) : exchange n ≠ 1 := by
  intro e
  have h := exchange_head (n := n) false
  simp [e] at h

theorem exchange_allowed (n : ℕ) (fused : Bool) :
    Allowed (mark n fused false) (exchange n) := by
  constructor
  · rintro (b|i) <;> simp [mark,hue]
  rintro (a|i) (b|j) <;> simp [mark,edge]

/-- Spoke 1 has a unique colour in either marking. Its neighbours
are exactly the heads. This also pins the repeated colour on spoke 0
in the split marking. -/
theorem allowed_iff (hn : 2 ≤ n) (g : Perm (Site n)) :
    Allowed (mark n fused split) g ↔ g = 1 ∨ split = false ∧ g = exchange n := by
  refine ⟨fun h => ?_,?_⟩
  · let j : Fin n := ⟨1,by omega⟩
    have fixed : g (.inr j) = .inr j := by
      have c := h.1 (.inr j)
      change hue split (g (.inr j)) = hue split (.inr j) at c
      rcases e : g (.inr j) with b|i <;> rw [e] at c
      · cases split <;> cases b <;> simp [hue,j] at c
      apply congrArg Sum.inr
      apply Fin.ext
      simp [hue,j] at c ⊢
      split_ifs at c
      omega
    have adj (a : Site n) : edge fused (g a) (.inr j) = edge fused a (.inr j) := by
      simpa only [fixed,mark] using h.2 a (.inr j)
    have head (b : Bool) : ∃ c, g (.inl b) = .inl c := by
      rcases e : g (.inl b) with c|i
      · exact ⟨c,rfl⟩
      have k := adj (.inl b)
      simp [e,edge] at k
    have spoke (i : Fin n) : g (.inr i) = .inr i := by
      rcases e : g (.inr i) with b|k
      · have a := adj (.inr i)
        simp [e,edge] at a
      have c := h.1 (.inr i)
      apply congrArg Sum.inr
      apply Fin.ext
      simp [mark,e,hue] at c
      split_ifs at c <;> omega
    obtain ⟨a,ha⟩ := head false
    obtain ⟨b,hb⟩ := head true
    have ab : a ≠ b := by
      rintro rfl
      exact (show (Sum.inl false : Site n) ≠ .inl true by simp)
        (g.injective (ha.trans hb.symm))
    cases a <;> cases b
    · exact (ab rfl).elim
    · left; apply Equiv.ext
      rintro (c|i)
      · cases c <;> assumption
      exact spoke i
    · right
      have c := h.1 (.inl false)
      refine ⟨by simpa [mark,ha,hue] using c,?_⟩
      apply Equiv.ext
      rintro (c|i)
      · cases c <;> simp [ha,hb]
      simp [spoke]
    · exact (ab rfl).elim
  rintro (rfl|⟨rfl,rfl⟩)
  · exact Allowed.refl _
  exact exchange_allowed n fused

def Tied (p : Site n → V) :=
  ∀ i : Fin n, table p (.inl false,.inr i) = table p (.inl true,.inr i)

variable {p q : Site n → V}

theorem Tied.locked (tie : Tied p) (lock : Locked (Bond fused) p q) : Tied q :=
  fun i => (lock (.inl false) (.inr i) rfl).trans
    ((tie i).trans (lock (.inl true) (.inr i) rfl).symm)

theorem Tied.preserves (tie : Tied p) : Preserved (table p) (exchange n) := by
  rintro (a|i) (b|j)
  · cases a <;> cases b <;> simp [table,norm_sub_rev]
  · cases a <;> simp [tie j]
  · rw [exchange_spoke,exchange_head]
    have k := tie i
    unfold table at k ⊢
    simp only [norm_sub_rev (p (.inr i))]
    cases b
    · exact k.symm
    exact k
  · simp

theorem Tied.candidate (tie : Tied p) (fused : Bool) :
    exchange n ∈ candidates (Bond fused) p :=
  ⟨fun i j => by unfold Bond; rw [show edge fused (exchange n i) (exchange n j) =
    edge fused i j from (exchange_allowed n fused).2 i j],tie.preserves⟩

theorem Tied.survives (tie : Tied p) (fused : Bool) :
    ∀ E ∈ family (Bond fused) (table p), exchange n ∈ mask E := by
  rintro _ ⟨_,⟨q,_,rfl⟩,lock⟩
  exact (tie.locked (show Locked (Bond fused) p q from lock)).preserves

theorem Tied.stabilizer_iff (tie : Tied p) (hn : 2 ≤ n) (g : Perm (Site n)) :
    g ∈ stabilizer (mark n fused split) (table p) ↔
      g = 1 ∨ split = false ∧ g = exchange n := by
  refine ⟨fun h => (allowed_iff hn g).mp h.1,fun h => ⟨(allowed_iff hn g).mpr h,?_⟩⟩
  rcases h with rfl|⟨_,rfl⟩
  · exact fun _ _ => rfl
  exact tie.preserves

theorem Tied.distinct (tie : Tied p) (hn : 2 ≤ n) (fused : Bool) :
    stabilizer (mark n fused false) (table p) ≠ stabilizer (mark n fused true) (table p) := by
  intro e
  have h : exchange n ∈ stabilizer (mark n fused false) (table p) :=
    ⟨exchange_allowed _ _,tie.preserves⟩
  rw [e,tie.stabilizer_iff hn] at h
  simp [nontrivial] at h

/-- Single-table orbit sets agree even for a test against an arbitrary
target table that need not itself come from a placement. -/
theorem Tied.singleton (tie : Tied p) (hn : 2 ≤ n) (fused split : Bool)
    (lock : Locked (Bond fused) p q) :
    orbit (mark n fused split) (table q) = {table q} := by
  ext D
  constructor
  · rintro ⟨g,a,rfl⟩
    exact (relabel_iff _ _).mpr (((tie.locked lock).stabilizer_iff hn g
      (fused := fused) (split := split)).mpr ((allowed_iff hn g).mp a)).2
  rintro rfl
  exact ⟨_,Allowed.refl _,rfl⟩

/-- Even a common witness across all records is invisible. The index
type may enumerate the entire exact-length family. -/
theorem Tied.joint (tie : Tied p) (hn : 2 ≤ n) (fused split : Bool)
    {A : Type} (f : A → Site n → V) (lock : ∀ a, Locked (Bond fused) p (f a))
    (D : A → Table (Site n)) :
    (∃ g, Allowed (mark n fused split) g ∧ ∀ a, relabel g (table (f a)) = D a) ↔
      ∀ a, table (f a) = D a := by
  constructor
  · rintro ⟨g,h,e⟩ a
    have m : D a ∈ orbit (mark n fused split) (table (f a)) := ⟨g,h,e a⟩
    rw [tie.singleton hn fused split (lock a)] at m
    exact (Set.mem_singleton_iff.mp m).symm
  exact fun h => ⟨_,Allowed.refl _,h⟩

assert_kernel_only marks
assert_kernel_only same_composition
assert_kernel_only nontrivial
assert_kernel_only exchange_allowed
assert_kernel_only allowed_iff
assert_kernel_only Tied.locked
assert_kernel_only Tied.preserves
assert_kernel_only Tied.candidate
assert_kernel_only Tied.survives
assert_kernel_only Tied.stabilizer_iff
assert_kernel_only Tied.distinct
assert_kernel_only Tied.singleton
assert_kernel_only Tied.joint

end
end TetraStereo.Combinatorics.RingBoundary.Flex.Twins
