import TetraStereo.Combinatorics.UniversalBinaryDrawing

/-!
# The output as exact answers to rational cuts

Choose the tuple before the probe, its parameters and their widths.
Changing any of these later cannot change the source tuple.
-/
namespace TetraStereo.Combinatorics.Universal.Binary
open HexagonCage.Runtime UniversalStereo HexagonStrip

open Select
variable {I Q : Type} [DecidableEq I] [DecidableEq Q]
    {atoms : List I} {ks cs : List (Constraint I)} {B : ℕ}

theorem fixed_answer (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks)
    {z : Option (Coord I) → ℝ} (hz : z ∈ chosen atoms ks cs)
    (h : InputWidth B cs) (g : Formula (Coord I ⊕ Q)) (q : Q → ℚ)
    (fit : ∀ i, (Fraction.encode (q i)).width ≤ B) :
    ((ask atoms ks B cs g q).out = true ↔ (fun i => z (some i)) ∈ fiber g (fun i => q i)) ∧
    (ask atoms ks B cs g q).steps = total B cs.length ks.length (inspect atoms ks g) := by
  have a := ask_spec atoms ks cs full cover h g q fit
  have u := (one_drawing atoms ks cs full cover).mp
    ⟨_,chosen_realizes atoms ks cs full cover hz⟩
  refine ⟨a.1.trans ⟨?_,fun v => ⟨z,hz,v⟩⟩,a.2⟩
  rintro ⟨y,hy,ok⟩
  rwa [u.unique hy hz] at ok

def cut (i : Coord I) : Formula (Coord I ⊕ Unit) :=
  .lt (.var (.inl i)) (.var (.inr ()))

def below (atoms : List I) (ks cs : List (Constraint I)) (B : ℕ) (i : Coord I) (t : ℚ) :=
  ask atoms ks B cs (cut i) (fun _ => t)

theorem below_spec (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks)
    {z : Option (Coord I) → ℝ} (hz : z ∈ chosen atoms ks cs) (h : InputWidth B cs)
    (i : Coord I) (t : ℚ) (fit : (Fraction.encode t).width ≤ B) :
    ((below atoms ks cs B i t).out = true ↔ z (some i) < t) ∧
    (below atoms ks cs B i t).steps = total B cs.length ks.length (inspect atoms ks (cut i)) :=
  fixed_answer full cover hz h (cut i) (fun _ => t) (fun _ => fit)

omit [DecidableEq I] in
theorem InputWidth.mono {B C : ℕ} (h : InputWidth B cs) (bc : B ≤ C) : InputWidth C cs := by
  refine ⟨h.1.trans bc,fun i hi => ?_⟩
  exact ⟨(h.2 i hi).1.trans bc,(h.2 i hi).2.trans bc⟩

def answers (atoms : List I) (ks cs : List (Constraint I)) (B : ℕ)
    (p : I → V) : Prop :=
  ∀ (i : Coord I) (t : ℚ),
    (below atoms ks cs (max B (Fraction.encode t).width) i t).out = true ↔ p i.1 i.2 < t

private theorem by_cuts {x y : ℝ} (h : ∀ t : ℚ, x < t ↔ y < t) : x = y := by
  rcases lt_trichotomy x y with l|e|l
  · obtain ⟨t,a,b⟩ := exists_rat_btwn l
    exact False.elim ((not_lt.mpr b.le) ((h t).mp a))
  · exact e
  obtain ⟨t,a,b⟩ := exists_rat_btwn l
  exact False.elim ((not_lt.mpr b.le) ((h t).mpr a))

theorem determines (full : ∀ i, i ∈ atoms) (cover : ∀ c ∈ cs, key c ∈ ks)
    (h : InputWidth B cs) (feasible : ∃ p, Realizes cs p) :
    ∃! p, Realizes cs p ∧ answers atoms ks cs B p := by
  obtain ⟨z,hz,_⟩ := (one_drawing atoms ks cs full cover).mp feasible
  have ok : answers atoms ks cs B (drawing z) :=
    fun i t => (below_spec full cover hz (h.mono (le_max_left ..)) i t (le_max_right ..)).1
  refine ⟨drawing z,⟨chosen_realizes atoms ks cs full cover hz,ok⟩,?_⟩
  intro p hp
  funext i
  ext j
  exact by_cuts fun t => (hp.2 (i,j) t).symm.trans (ok (i,j) t)

assert_kernel_only fixed_answer
assert_kernel_only below_spec
assert_kernel_only determines
end TetraStereo.Combinatorics.Universal.Binary
