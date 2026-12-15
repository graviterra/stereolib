import TetraStereo.Combinatorics.UniversalPathMixed
import TetraStereo.Combinatorics.UniversalAtlasSolve

/-!
# A checked distance inference

The observation array can be inconsistent or one-sided. No supplied
entry is overwritten. A failed attempt leaves the array unchanged.
The labels in an instruction may repeat, and its two bases may differ.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open HexagonStrip Atlas

variable {I : Type}

structure Instruction (I : Type) where
  x : I
  y : I
  left : Four I
  right : Four I
  deriving DecidableEq, Repr

def Extends (O T : Observations I) :=
  ∀ i j d, O i j = some d → T i j = some d

theorem Extends.trans {O T U : Observations I} (a : Extends O T) (b : Extends T U) :
    Extends O U := fun i j d e => b i j d (a i j d e)

def Present (O : Observations I) (i j : I) := (O i j).isSome = true

def Known (O : Observations I) (i j : I) := Present O i j ∧ Present O j i

theorem Extends.present {O T : Observations I} (s : Extends O T) {i j : I}
    (h : Present O i j) : Present T i j := by
  obtain ⟨d,e⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨d,s i j d e⟩

theorem Extends.known {O T : Observations I} (s : Extends O T) {i j : I}
    (h : Known O i j) : Known T i j := ⟨s.present h.1,s.present h.2⟩

theorem Extends.same {O T : Observations I} (s : Extends O T) {i j : I}
    (h : Present O i j) : zeroFill T i j = zeroFill O i j := by
  obtain ⟨d,e⟩ := Option.isSome_iff_exists.mp h
  simp only [zeroFill,s i j d e,e]

theorem mixed_stable {O T : Observations I} (s : Extends O T) (L R : Four I)
    (block : ∀ i ∈ L.sites, ∀ j ∈ R.sites, Present O i j) :
    mixed L R (zeroFill T) = mixed L R (zeroFill O) := by
  have same (i) (hi : i ∈ L.sites) (j) (hj : j ∈ R.sites) :=
    s.same (block i hi j hj)
  simp only [Four.sites,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true] at same
  simp only [mixed,scalar,same.1.1,same.1.2.1,same.1.2.2.1,same.1.2.2.2,
    same.2.1.1,same.2.1.2.1,same.2.1.2.2.1,same.2.1.2.2.2,
    same.2.2.1.1,same.2.2.1.2.1,same.2.2.1.2.2.1,same.2.2.1.2.2.2,
    same.2.2.2.1,same.2.2.2.2.1,same.2.2.2.2.2.1,same.2.2.2.2.2.2]

theorem mixed_cast (L R : Four I) (D : I → I → ℚ) :
    mixed L R (liftQ D) = ((mixed L R D : ℚ) : ℝ) := by
  simp [mixed,scalar,liftQ]

theorem corner_cast (L R : Four I) (D : I → I → ℚ) (x y : I) :
    corner L R (liftQ D) x y = ((corner L R D x y : ℚ) : ℝ) := by
  simp [corner,mixed_cast,scalar,liftQ]

namespace Instruction

variable (k : Instruction I) (O : Observations I)

def ready : Bool :=
  let l := k.left.sites
  let r := k.right.sites
  l.all (fun i => r.all fun j => (O i j).isSome) &&
  r.all (fun j => (O k.x j).isSome) &&
  l.all (fun i => (O i k.y).isSome) &&
  decide (mixed k.left k.right (zeroFill O) ≠ 0)

theorem ready_iff : k.ready O = true ↔
    Block k.left k.right (Present O) k.x k.y ∧ mixed k.left k.right (zeroFill O) ≠ 0 := by
  simp only [ready,Block,Present,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc]

theorem ready_mono {T : Observations I} (s : Extends O T)
    (h : k.ready O = true) : k.ready T = true := by
  obtain ⟨⟨a,b,c⟩,nz⟩ := (k.ready_iff _).mp h
  exact (k.ready_iff _).mpr ⟨⟨fun i hi j hj => s.present (a i hi j hj),
    fun j hj => s.present (b j hj),fun i hi => s.present (c i hi)⟩,
    (mixed_stable s _ _ a).symm ▸ nz⟩

def value := corner k.left k.right (zeroFill O) k.x k.y

def Reads (p : I → V) (O : Observations I) :=
  ∀ i j d, O i j = some d → ‖p i-p j‖^2 = (d:ℝ)

theorem value_eq {p : I → V} (r : Reads p O) (ok : k.ready O = true) :
    (k.value O : ℝ) = ‖p k.x-p k.y‖^2 := by
  obtain ⟨⟨a,b,c⟩,nz⟩ := (k.ready_iff _).mp ok
  have entry (i j) (h : Present O i j) : Exact p (liftQ (zeroFill O)) i j := by
    obtain ⟨d,e⟩ := Option.isSome_iff_exists.mp h
    simp only [Exact,liftQ,zeroFill,e,Option.getD_some,r i j d e]
  rw [value,← corner_cast]
  exact corner_exact _ _ ⟨fun i hi j hj => entry i j (a i hi j hj),
    fun j hj => entry _ j (b j hj),fun i hi => entry i _ (c i hi)⟩
    (by rw [mixed_cast]; exact_mod_cast nz)

variable [DecidableEq I]

def put (d : ℚ) : Observations I := fun i j =>
  if (i = k.x ∧ j = k.y) ∨ (i = k.y ∧ j = k.x) then (O i j).or (some d) else O i j

def step : Observations I := if k.ready O then k.put O (k.value O) else O

theorem extends_step : Extends O (k.step O) := by
  intro i j d e
  rw [step]
  split
  · simp [put,e]
  exact e

theorem step_known (ok : k.ready O = true) : Known (k.step O) k.x k.y := by
  simp [Known,Present,step,ok,put]

theorem step_iff (p : I → V) : Reads p (k.step O) ↔ Reads p O := by
  refine ⟨fun h i j d e => h i j d (k.extends_step O i j d e),?_⟩
  intro r i j d e
  rw [step] at e
  split at e
  next ok =>
    rw [put] at e
    split at e
    next h =>
      cases old : O i j with
      | some v =>
        rw [old] at e
        exact r i j d (old.trans e)
      | none =>
        rw [old] at e
        obtain rfl := Option.some.inj e
        have hit := k.value_eq O r ok
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hit.symm
        rw [norm_sub_rev]
        exact hit.symm
    exact r i j d e
  exact r i j d e

assert_kernel_only ready_mono
assert_kernel_only value_eq
assert_kernel_only extends_step
assert_kernel_only step_known
assert_kernel_only step_iff
end Instruction
end TetraStereo.Combinatorics.UniversalStereo.Path
