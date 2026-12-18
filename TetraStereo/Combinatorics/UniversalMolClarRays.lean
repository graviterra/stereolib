import TetraStereo.Combinatorics.UniversalMolClarActive

/-! # Exact ambient rays with normalized physical probabilities

The input need not be anchored. Every member of its fiber belongs to
the same matching span and has exactly the same active drawings.
The exponent is the largest number of disjoint nonreal tensor blocks
and is independent of the corner used to fix scale.
-/
namespace TetraStereo.Clar
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {f g : Poly (Sites I)}
  {x : Bits I} {n m : ℕ} {s : Finset (Poly (Sites I))}

theorem BornEq.trans {k : Poly (Sites I)} (h : BornEq f g) (e : BornEq g k) :
    BornEq f k := fun l hl y hy he => (h l hl y hy he).trans (e l hl y hy he)

theorem BornEq.symm (h : BornEq f g) : BornEq g f :=
  fun l hl y hy he => (h l hl y hy he).symm

theorem BornEq.support (t : Thin f) (u : Thin g) (a : f ≠ 0) (b : g ≠ 0)
    (e : BornEq f g) (z : Bits I) : eval (pt z) f ≠ 0 ↔ eval (pt z) g ≠ 0 := by
  have p := e.grid_ratio _ (point_grid z)
  have k := (div_eq_div_iff (total_pos t a).ne' (total_pos u b).ne').mp p
  have h := (total_pos t a).ne'
  have j := (total_pos u b).ne'
  constructor
  · intro hf hg
    rw [hg,map_zero,zero_mul] at k
    exact mul_ne_zero (Complex.normSq_pos.mpr hf).ne' j k
  · intro hg hf
    rw [hf,map_zero,zero_mul] at k
    exact mul_ne_zero (Complex.normSq_pos.mpr hg).ne' h k.symm

omit [Fintype I] in
theorem Expansion.active_iff (a : Expansion E f) (P : Matching.Drawing E)
    (z : Bits I) (isol : ∀ Q : Matching.Drawing E, fits Q.val z ↔ Q = P) :
    P.val ∈ a.s ↔ eval (pt z) f ≠ 0 := by
  constructor
  · intro h
    rw [a.value,sum_eq_single_of_mem _ h,if_pos ((isol P).mpr rfl)]
    · exact a.active _ h
    · intro Q hQ ne
      exact if_neg fun e => ne (congrArg Subtype.val ((isol ⟨Q,a.ok _ hQ⟩).mp e))
  · intro nz
    obtain ⟨Q,hQ,k⟩ := a.compatible _ nz
    have eq : Q = P.val := congrArg Subtype.val ((isol ⟨Q,a.ok _ hQ⟩).mp k)
    rwa [←eq]

theorem Expansion.same_active (c : Chart E) (a : Expansion E f) (b : Expansion E g)
    (h : ∀ z, eval (pt z) f ≠ 0 ↔ eval (pt z) g ≠ 0) : a.s = b.s := by
  ext P
  by_cases ok : Allowed E P
  · let Q : Matching.Drawing E := ⟨P,ok⟩
    obtain ⟨z,hz⟩ := Matching.isolated c Q
    exact (a.active_iff Q z hz).trans ((h _).trans (b.active_iff Q z hz).symm)
  · exact iff_of_false (fun e => ok (a.ok _ e)) (fun e => ok (b.ok _ e))

def RayList (f : Poly (Sites I)) (s : Finset (Poly (Sites I))) :=
  Distinct s ∧ (∀ p ∈ s, Thin p ∧ p ≠ 0 ∧ BornEq p f) ∧
    ∀ q : Poly (Sites I), Thin q → q ≠ 0 → BornEq q f →
      ∃ p ∈ s, ∃ u : ℂ, u ≠ 0 ∧ q = C u * p

theorem RayList.le {v : Finset (Poly (Sites I))} (hs : RayList f s) (hv : RayList f v) :
    s.card ≤ v.card := by
  choose g hg k using fun p : ↥s => hv.2.2 p.val (hs.2.1 _ p.property).1
    (hs.2.1 _ p.property).2.1 (hs.2.1 _ p.property).2.2
  have inj : Function.Injective g := by
    intro a b e
    obtain ⟨u,_,ea⟩ := k a
    obtain ⟨w,nw,eb⟩ := k b
    apply Subtype.ext
    apply hs.1 _ a.property _ b.property (u / w)
    rw [ea,e,eb,←mul_assoc,←map_mul,div_mul_cancel₀ _ nw]
  have sub : univ.image g ⊆ v := by
    intro y hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hy
    exact hg p
  simpa [card_image_of_injective _ inj] using card_le_card sub

theorem rays (c : Chart E) (a : Expansion E f) (t : Thin f) (nx : eval (pt x) f ≠ 0)
    (r : Split (pt x) (scaleAt x f) n) :
    Pack E n ∧ (Blocks x (scaleAt x f) n ∧ ∀ m, Blocks x (scaleAt x f) m → m ≤ n) ∧
    ∃ s : Finset (Poly (Sites I)), s.card = 2^n ∧ RayList f s ∧
      ∀ p ∈ s, ∃ b : Expansion E p, b.s = a.s := by
  have nf : f ≠ 0 := fun h => nx (by rw [h,map_zero])
  obtain ⟨a'⟩ := scaleExpansion a nx
  have u : Thin (scaleAt x f) := scaleThin t
  obtain ⟨pack,s,size,spec,hs⟩ := exact_fiber c a' u r
  have eq : BornEq (scaleAt x f) f := scalar_born t nf _ (inv_ne_zero nx)
  refine ⟨pack,(intrinsic u r.base).mp r,s,size,⟨?_,?_,?_⟩,?_⟩
  · exact fun p hp q hq => based_injective ((spec p).mp hp).1 ((spec q).mp hq).1
  · intro p hp
    obtain ⟨bp,tp,e⟩ := (spec p).mp hp
    exact ⟨tp,bp.ne,e.trans eq⟩
  · intro q tq nq e
    obtain ⟨nz,sz⟩ := born_scale u tq nq r.base (e.trans eq.symm)
    refine ⟨scaleAt x q,(spec _).mpr ⟨scaleBased nz,scaleThin tq,sz.born (scaleThin tq) u⟩,
      eval (pt x) q,nz,?_⟩
    rw [scaleAt,←mul_assoc,←map_mul,mul_inv_cancel₀ nz,map_one,one_mul]
  · intro p hp
    obtain ⟨b⟩ := hs _ hp
    obtain ⟨bp,tp,e⟩ := (spec p).mp hp
    exact ⟨b,b.same_active c a ((e.trans eq).support tp t bp.ne nf)⟩

theorem ray_count (c : Chart E) (a : Expansion E f) (t : Thin f)
    (nx : eval (pt x) f ≠ 0) (h : RayList f s) :
    s.card = 2^n ↔ Split (pt x) (scaleAt x f) n := by
  obtain ⟨m,r⟩ := split_exists (scaleBased nx)
  obtain ⟨_,_,v,size,hv,_⟩ := rays c a t nx r
  have e := (le_antisymm (h.le hv) (hv.le h)).trans size
  constructor
  · intro k
    have eq := Nat.pow_right_injective (show 1 < 2 by decide) (e.symm.trans k)
    rwa [←eq]
  · intro r'
    obtain ⟨_,_,w,sz,hw,_⟩ := rays c a t nx r'
    exact (le_antisymm (h.le hw) (hw.le h)).trans sz

assert_kernel_only Expansion.same_active
assert_kernel_only rays
assert_kernel_only ray_count
end
end TetraStereo.Clar
