import TetraStereo.Combinatorics.UniversalMolClarSlice

/-! # The nonreal prime blocks are intrinsic tensor factors

An exact count of nonreal tensor blocks uses only products across
specified cuts and their corner restrictions. This also accounts for
single-site constant factors, which contribute no ambiguity.
-/
namespace TetraStereo.Clar
open Finset MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {f p q : Poly (Sites I)} {x : Bits I}
  {U V : Finset (Sites I)} {n : ℕ}

theorem ProductAcross.mul (hp : ProductAcross U p) (hq : ProductAcross U q) :
    ProductAcross U (p*q) := by
  obtain ⟨a,b,e⟩ := hp
  obtain ⟨c,d,k⟩ := hq
  refine ⟨fun z => a z*c z,fun w => b w*d w,fun z w => ?_⟩
  rw [map_mul,e,k]
  ring

variable [Fintype I]
theorem ProductAcross.one_side (h : p.vars ⊆ U ∨ p.vars ⊆ Uᶜ) : ProductAcross U p := by
  rcases h with a|a
  · refine ⟨fun z => eval (pt z) p,fun _ => 1,fun z w => ?_⟩
    rw [mul_one]
    exact onVars (by intro i hi; simp [pt,mix,a hi])
  · refine ⟨fun _ => 1,fun w => eval (pt w) p,fun z w => ?_⟩
    rw [one_mul]
    exact onVars (by intro i hi; simp [pt,mix,mem_compl.mp (a hi)])

theorem finest (t : Thin f) (b : Based (pt x) f) :
    ProductAcross U f ↔ ∀ p : Poly (Sites I), Prime p → p ∣ f → p.vars ⊆ U ∨ p.vars ⊆ Uᶜ := by
  refine ⟨fun h _ => h.prime t b,?_⟩
  obtain ⟨m,r⟩ := split_exists b
  clear b t
  induction r with
  | one =>
    intro _
    exact ⟨fun _ => 1,fun _ => 1,by simp⟩
  | real e _ _ _ ih | pair e _ _ _ ih =>
    intro hall
    exact (ProductAcross.one_side (hall _ e (dvd_mul_right ..))).mul
      (ih fun v hv d => hall v hv (dvd_mul_of_dvd_right d _))

omit [Fintype I] in
theorem Based.quotient (b : Based (pt x) (p*q)) (bp : Based (pt x) p) : Based (pt x) q := by
  unfold Based at *
  rwa [map_mul,bp,one_mul] at b

theorem slice_divisor (t : Thin f) (b : Based (pt x) f) (bp : Based (pt x) p)
    (dv : p ∣ f) : ProductAcross p.vars f ∧ slice x p.vars f = p := by
  obtain ⟨q,rfl⟩ := dv
  have bq := b.quotient bp
  have s : q.vars ⊆ p.varsᶜ := fun _ hi =>
    mem_compl.mpr fun h => disjoint_left.mp (disjointThin bp bq t) h hi
  constructor
  · exact ⟨fun z => eval (pt z) p,fun w => eval (pt w) q,splice_eval (Subset.refl _) s⟩
  · apply corners_ext (slice_thin _ _ _) (Thin.right (by rwa [mul_comm]) bq bp)
    intro z
    rw [slice_eval,splice_eval (Subset.refl _) s,show eval (pt x) q = 1 from bq,mul_one]

omit [Fintype I] in
theorem complex_prime (b : Based (pt x) f) (ne : bar f ≠ f) :
    ∃ p : Poly (Sites I), Part (pt x) f p ∧ Prime p := by
  obtain ⟨m,r⟩ := split_exists b
  clear b
  induction r with
  | one => exact (ne (map_one _)).elim
  | real _ _ e _ ih =>
    obtain ⟨v,⟨bv,k,d⟩,u⟩ := ih (fun h => ne (by rw [map_mul,e,h]))
    exact ⟨v,⟨bv,k,dvd_mul_of_dvd_right d _⟩,u⟩
  | pair h bp k _ => exact ⟨_,⟨bp,k,dvd_mul_right ..⟩,h⟩

omit [Fintype I] in
theorem Split.primes (r : Split (pt x) f n) (t : Thin f) :
    ∃ p : Fin n → Poly (Sites I), (∀ i, Part (pt x) f (p i) ∧ Prime (p i)) ∧
      ∀ i j, i ≠ j → Disjoint (p i).vars (p j).vars := by
  obtain ⟨g,hg,d⟩ := r.parts t
  choose u hu using fun i => complex_prime (hg i).1 (hg i).2.1
  have sub (i) : (u i).vars ⊆ (g i).vars := (hu i).1.sub (hg i).1
  refine ⟨u,fun i => ?_,fun i j h => (d i j h).mono (sub i) (sub j)⟩
  exact ⟨⟨(hu i).1.1,(hu i).1.2.1,dvd_trans (hu i).1.2.2 (hg i).2.2⟩,(hu i).2⟩

def NonrealBlock (x : Bits I) (U : Finset (Sites I)) (f : Poly (Sites I)) :=
  ProductAcross U f ∧ bar (slice x U f) ≠ slice x U f

theorem block_iff (t : Thin f) (b : Based (pt x) f) (h : ProductAcross U f) :
    NonrealBlock x U f ↔ ∃ p, Part (pt x) f p ∧ Prime p ∧ p.vars ⊆ U := by
  have e := (ProductAcross.iff t b).mp h
  constructor
  · rintro ⟨_,ne⟩
    obtain ⟨p,hp,pr⟩ := complex_prime (b.slice U) ne
    have dv : slice x U f ∣ f := ⟨_,e⟩
    exact ⟨p,⟨hp.1,hp.2.1,dvd_trans hp.2.2 dv⟩,pr,(hp.sub (b.slice U)).trans (slice_vars _ _ _)⟩
  · rintro ⟨p,hp,pr,sub⟩
    refine ⟨h,fun real => hp.2.1 ?_⟩
    have u : p ∣ slice x U f * slice x Uᶜ f := e ▸ hp.2.2
    have dv : p ∣ slice x U f := by
      rcases pr.dvd_or_dvd u with d | d
      · exact d
      exfalso
      have sv := (divisor_vars (b.slice Uᶜ).ne d).trans (slice_vars _ _ _)
      have empty : p.vars = ∅ := eq_empty_of_forall_notMem fun i hi =>
        mem_compl.mp (sv hi) (sub hi)
      have c : p = 1 := by
        apply corners_ext
        · obtain ⟨q,hq⟩ := hp.2.2
          have ht : Thin (p*q) := hq ▸ t
          exact Thin.right (by rwa [mul_comm]) (Based.quotient (hq ▸ b) hp.1) hp.1
        · intro i; simp
        intro z
        rw [onVars (p := p) (h := pt x) (by simp [empty]),map_one]
        exact hp.1
      exact pr.not_unit (by simp [c])
    have k := (slice_divisor (slice_thin _ _ _) (b.slice U) hp.1 dv).2
    have tp : Thin p := k ▸ slice_thin _ _ _
    apply corners_ext (fun i => by rw [degBar]; exact tp i) tp
    intro z
    rw [evalBar (realGrid (point_grid z)),←k,slice_eval,
        ←evalBar (realGrid (point_grid _)),real]

assert_kernel_only finest
assert_kernel_only Split.primes
assert_kernel_only block_iff
end
end TetraStereo.Clar
