import TetraStereo.Combinatorics.UniversalChoiceLineSamples

/-!
# Total scalar selection with an exact root code

A single symbolic elimination keeps the least feasible root of our
chosen nonzero polynomial. The original feasible set need not have a
least point or contain any rational number. Only the finite sample
must admit a minimum. Empty sets remain empty.

The code refers to the small sample polynomial, not the expanded
formula from elimination. Its interpretation requires feasibility.
-/

namespace TetraStereo.Combinatorics.Universal.Choice

open Set Cell

def earlier (g : Formula Unit) : Formula Bool :=
  (g.rename (fun _ => true)).and (.lt (.var true) (.var false))

def least (g : Formula Unit) : Formula Unit :=
  g.and ((eliminate true (earlier g)).not.rename (fun _ => ()))

theorem least_iff (g : Formula Unit) (x : ℝ) :
    x ∈ ray (least g) ↔ x ∈ ray g ∧ ∀ y ∈ ray g, x ≤ y := by
  simp [ray,least,earlier,Formula.holds_rename,eliminate_iff,Function.comp_def]

def selectFrom (f : Formula Unit) (q : List ℚ) := least (candidates f q)

def select (f : Formula Unit) := selectFrom f (sampleCoeffs f)

theorem select_holds (f : Formula Unit) (x : ℝ) :
    (select f).Holds (fun _ => x) → f.Holds (fun _ => x) := by
  intro h
  exact ((candidates_iff f _ x).mp ((least_iff _ x).mp h).1).1

theorem select_unique (f : Formula Unit) (x y : ℝ)
    (hx : x ∈ ray (select f)) (hy : y ∈ ray (select f)) : x = y := by
  obtain ⟨hx,l⟩ := (least_iff _ x).mp hx
  obtain ⟨hy,r⟩ := (least_iff _ y).mp hy
  exact le_antisymm (l y hy) (r x hx)

theorem select_exists (f : Formula Unit) (h : f.Sat) :
    ∃! x : ℝ, (select f).Holds (fun _ => x) := by
  classical
  let q := sampleCoeffs f
  let S := (realRoots q).filter (· ∈ ray f)
  have mem (x : ℝ) : x ∈ S ↔ x ∈ ray (candidates f q) := by
    rw [Finset.mem_filter,mem_realRoots,candidates_iff,and_iff_right (sampleCoeffs_spec f).1,
      and_comm]
  obtain ⟨y,hy⟩ := sampleCoeffs_feasible f h
  have ne : S.Nonempty := ⟨y,(mem y).mpr hy⟩
  have hs : S.min' ne ∈ ray (select f) :=
    (least_iff _ _).mpr ⟨(mem _).mp (S.min'_mem ne),
      fun z hz => S.min'_le z ((mem z).mpr hz)⟩
  exact ⟨_,hs,fun z hz => select_unique f z _ hz hs⟩

theorem select_sat_iff (f : Formula Unit) : (select f).Sat ↔ f.Sat := by
  constructor
  · rintro ⟨ρ,hρ⟩
    exact ⟨ρ,select_holds f (ρ ()) hρ⟩
  intro h
  obtain ⟨x,hx,_⟩ := select_exists f h
  exact ⟨fun _ => x,hx⟩

def pickCode (f : Formula Unit) : RootCode :=
  let q := sampleCoeffs f
  encodeRoot (selectFrom f q) q

theorem pickCode_spec (f : Formula Unit) (x : ℝ)
    (h : (select f).Holds (fun _ => x)) : Represents (pickCode f) x := by
  have h₁ : ∀ t : ℝ, t ∈ ray (select f) ↔ t = x :=
    fun t => ⟨fun ht => select_unique f t x ht h,fun e => e.symm ▸ h⟩
  exact encodeRoot_spec (select f) x h₁ _ (sampleCoeffs_spec f).1
    ((candidates_iff _ _ x).mp ((least_iff _ x).mp h).1).2

theorem pickCode_degree (f : Formula Unit) :
    (readCoeffs (pickCode f).1).natDegree ≤ Energy.cutBound () f + 1 :=
  (sampleCoeffs_spec f).2

theorem pickCode_iff (f : Formula Unit) (h : f.Sat) (x : ℝ) :
    Represents (pickCode f) x ↔ (select f).Holds (fun _ => x) := by
  refine ⟨fun he => ?_,pickCode_spec f x⟩
  obtain ⟨y,hy,_⟩ := select_exists f h
  exact (he.unique (pickCode_spec f y hy)).symm ▸ hy

theorem pickCode_roundtrip (f : Formula Unit) (h : f.Sat) :
    ray (decodeRoot (pickCode f)) = ray (select f) :=
  Set.ext fun x => (decodeRoot_iff _ _).trans (pickCode_iff f h x)

assert_kernel_only least_iff
assert_kernel_only select_holds
assert_kernel_only select_unique
assert_kernel_only select_exists
assert_kernel_only select_sat_iff
assert_kernel_only pickCode_spec
assert_kernel_only pickCode_degree
assert_kernel_only pickCode_iff
assert_kernel_only pickCode_roundtrip

end TetraStereo.Combinatorics.Universal.Choice
