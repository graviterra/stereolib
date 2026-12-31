import TetraStereo.Engine.RingContactSequential
import Mathlib.Data.Finset.Max

/-!
# The last scalar cannot certify every sparse target

A fixes k independent or redundant equations, including the scale.
The last scalar is free to vary but must be the same for two competitors.
Compress a pair together. Keep a coordinate difference strictly positive
while moving to a smaller face of the product of the two simplexes.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingContactLimit
open RingContactOdd RingContactSequential
variable {n k : ℕ}

def supp (x : V n) : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i

def extend (s : Finset (Fin n)) : (s → ℝ) →ₗ[ℝ] V n where
  toFun v i := if h : i ∈ s then v ⟨i,h⟩ else 0
  map_add' x y := by funext i; by_cases h : i ∈ s <;> simp [h]
  map_smul' c x := by funext i; by_cases h : i ∈ s <;> simp [h]

theorem inj {s : Finset (Fin n)} (v : s → ℝ) (e : extend s v = 0) : v = 0 := by
  funext i
  simpa [extend,i.property] using congrFun e i.val

theorem off {s : Finset (Fin n)} (v : s → ℝ) : On s (extend s v) := by
  intro i h
  simp [extend,h]

/-- Two support-restricted moves pay only one equation between them. -/
theorem simultaneous (A : V n →ₗ[ℝ] V k) (g : V n →ₗ[ℝ] ℝ)
    (s t : Finset (Fin n)) (hs : k < s.card) (ht : k < t.card) :
    ∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ On s u ∧ On t v ∧ A u = 0 ∧ A v = 0 ∧ g u = g v := by
  let l := (extend s).comp (LinearMap.fst ℝ (s → ℝ) (t → ℝ))
  let r := (extend t).comp (LinearMap.snd ℝ (s → ℝ) (t → ℝ))
  let B := ((A.comp l).prod (A.comp r)).prod (g.comp l - g.comp r)
  have dim : Module.finrank ℝ ((V k × V k) × ℝ) <
      Module.finrank ℝ ((s → ℝ) × (t → ℝ)) := by
    simp only [Module.finrank_prod,Module.finrank_self,V,Module.finrank_pi,Fintype.card_fin,
      Fintype.card_coe]
    omega
  obtain ⟨⟨x,y⟩,h,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := B) dim)
  change ((A (extend s x),A (extend t y)), g (extend s x) - g (extend t y)) = ((0,0),0) at h
  obtain ⟨e,d⟩ := Prod.mk.inj h
  obtain ⟨a,b⟩ := Prod.mk.inj e
  refine ⟨_,_,?_,off x,off y,a,b,sub_eq_zero.mp d⟩
  by_contra! z
  exact ne (Prod.ext (inj x z.1) (inj y z.2))

/-- Travel in direction -u up to the first coordinate hitting zero.
The zero displacement has a separate case in the simultaneous move. -/
theorem boundary {A : V n →ₗ[ℝ] V k} (ha : Responsive A)
    {x u : V n} (hx : ∀ i, 0 ≤ x i) (hu : u ≠ 0) (onS : On (supp x) u) (au : A u = 0) :
    ∃ t : ℝ, 0 < t ∧
      (∀ r : ℝ, 0 < r → r ≤ t → (∀ i, 0 ≤ (x - r • u) i) ∧
        (supp (x - r • u)).card ≤ (supp x).card) ∧
      (supp (x - t • u)).card < (supp x).card := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < u j := by
    by_contra! no
    exact ha (-u) ⟨fun i => neg_nonneg.mpr (no i),neg_ne_zero.mpr hu⟩ (by rw [map_neg,au,neg_zero])
  have pos (i) (h : 0 < u i) : 0 < x i := by
    by_contra z
    exact h.ne' (onS i (by simp [supp,z]))
  obtain ⟨i,hi,mi⟩ := Finset.exists_min_image (supp u) (fun i => x i / u i)
    ⟨j,by simp [supp,hj]⟩
  have a : 0 < u i := (Finset.mem_filter.mp hi).2
  have sub (r : ℝ) : supp (x - r • u) ⊆ supp x := by
    intro l h
    by_contra e
    have q := (Finset.mem_filter.mp h).2
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,onS _ e,mul_zero,sub_zero] at q
    exact e (by simp [supp,q])
  refine ⟨_,div_pos (pos i a) a,fun r hr le => ⟨?_,Finset.card_le_card (sub r)⟩,?_⟩
  · intro l
    apply sub_nonneg.mpr
    change r * u l ≤ x l
    rcases lt_or_ge 0 (u l) with p|p
    · exact (le_div_iff₀ p).mp (le.trans (mi l (by simp [supp,p])))
    exact (mul_nonpos_of_nonneg_of_nonpos hr.le p).trans (hx l)
  · apply Finset.card_lt_card
    refine ⟨sub _,fun rev => ?_⟩
    have c := (Finset.mem_filter.mp (rev (show i ∈ supp x by simp [supp,pos i a]))).2
    simp [div_mul_cancel₀ _ a.ne'] at c


theorem shrink {A : V n →ₗ[ℝ] V k} (ha : Responsive A)
    {x y u v : V n} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (ne : u ≠ 0 ∨ v ≠ 0) (su : On (supp x) u) (sv : On (supp y) v)
    (au : A u = 0) (av : A v = 0) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, 0 ≤ (x - r • u) i) ∧ (∀ i, 0 ≤ (y - r • v) i) ∧
      (supp (x - r • u)).card + (supp (y - r • v)).card < (supp x).card + (supp y).card := by
  by_cases hu : u = 0
  · obtain ⟨t,ht,h,l⟩ := boundary ha hy (ne.resolve_left (not_not.mpr hu)) sv av
    subst u
    simp only [smul_zero,sub_zero]
    exact ⟨t,ht,hx,(h t ht le_rfl).1,Nat.add_lt_add_left l _⟩
  obtain ⟨t,ht,h,l⟩ := boundary ha hx hu su au
  by_cases hv : v = 0
  · subst v
    simp only [smul_zero,sub_zero]
    exact ⟨t,ht,(h t ht le_rfl).1,hy,Nat.add_lt_add_right l _⟩
  obtain ⟨s,hs,w,p⟩ := boundary ha hy hv sv av
  rcases le_total t s with e|e
  · exact ⟨t,ht,(h t ht le_rfl).1,(w t ht e).1, Nat.add_lt_add_of_lt_of_le l (w t ht e).2⟩
  · exact ⟨s,hs,(h s hs e).1,(w s hs le_rfl).1,Nat.add_lt_add_of_le_of_lt (h s hs e).2 p⟩

/-- Compress while preserving a strictly ordered coordinate. -/
theorem compress {A : V n →ₗ[ℝ] V k} (ha : Responsive A) (g : V n →ₗ[ℝ] ℝ)
    {x y : V n} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (ax : A x = A y)
    (same : g x = g y) (i : Fin n) (sep : x i < y i) :
    ∃ p r, (∀ j, 0 ≤ p j) ∧ (∀ j, 0 ≤ r j) ∧ A p = A x ∧ A r = A x ∧
      g p = g r ∧ p i < r i ∧ ((supp p).card ≤ k ∨ (supp r).card ≤ k) := by
  generalize hd : (supp x).card + (supp y).card = d
  induction d using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    by_cases h : (supp x).card ≤ k ∨ (supp y).card ≤ k
    · exact ⟨x,y,hx,hy,rfl,ax.symm,same,sep,h⟩
    push Not at h
    obtain ⟨u,v,ne,su,sv,au,av,eq⟩ := simultaneous A g (supp x) (supp y) h.1 h.2
    have move (a b : V n) (nz : a ≠ 0 ∨ b ≠ 0) (sa : On (supp x) a) (sb : On (supp y) b)
        (aa : A a = 0) (ab : A b = 0) (e : g a = g b) (orient : b i ≤ a i) :
        ∃ p r, (∀ j, 0 ≤ p j) ∧ (∀ j, 0 ≤ r j) ∧ A p = A x ∧ A r = A x ∧
          g p = g r ∧ p i < r i ∧ ((supp p).card ≤ k ∨ (supp r).card ≤ k) := by
      obtain ⟨t,ht,px,py,lt⟩ := shrink ha hx hy nz sa sb aa ab
      have e1 : A (x - t • a) = A x := by rw [map_sub,map_smul,aa,smul_zero,sub_zero]
      have e2 : A (x - t • a) = A (y - t • b) := by
        rw [e1,ax,map_sub,map_smul,ab,smul_zero,sub_zero]
      have e3 : g (x - t • a) = g (y - t • b) := by
        rw [map_sub,map_sub,map_smul,map_smul,same,e]
      have e4 : (x - t • a) i < (y - t • b) i :=
        by
          change x i - t * a i < y i - t * b i
          linarith only [sep,mul_le_mul_of_nonneg_left orient ht.le]
      have res := ih _ (hd ▸ lt) px py e2 e3 e4 rfl
      rwa [e1] at res
    rcases le_total (v i) (u i) with t|t
    · exact move u v ne su sv au av eq t
    · exact move (-u) (-v) (ne.imp neg_ne_zero.mpr neg_ne_zero.mpr)
        (fun j e => by simp [su j e]) (fun j e => by simp [sv j e])
        (by simp [au]) (by simp [av]) (by simp [eq]) (neg_le_neg t)


theorem few_of_card {p : V n} (h : ∀ i, 0 ≤ p i) (c : (supp p).card ≤ k) : Few k p := by
  refine ⟨supp p,c,fun i he => le_antisymm (le_of_not_gt ?_) (h i)⟩
  exact fun e => he (by simp [supp,e])

/-- A strictly positive input fixes the previous readings and thereby the
choice of the final row. It need not be one of the two indistinguishable
inputs. Their final readings agree with each other. -/
theorem limit {A : V n →ₗ[ℝ] V k} (ha : Responsive A)
    (dim : k + 1 < n) (g : V n →ₗ[ℝ] ℝ) (x : V n) (hx : ∀ i, 0 < x i) :
    ∃ p r, Mass p ∧ Mass r ∧ Few k p ∧ p ≠ r ∧ A p = A x ∧ A r = A x ∧ g p = g r := by
  have d : Module.finrank ℝ (V k × ℝ) < Module.finrank ℝ (V n) := by
    simpa only [Module.finrank_prod,Module.finrank_self,V,Module.finrank_pi,
      Fintype.card_fin] using dim
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.prod g) d)
  change (A u,g u) = (0,0) at hu
  obtain ⟨au,gu⟩ := Prod.mk.inj hu
  have nn (i) := (hx i).le
  have allS : On (supp x) u := fun i h => (h (by simp [supp,hx i])).elim
  obtain ⟨t,ht,h,drop⟩ := boundary ha nn ne allS au
  let y := x - t • u
  have yn : ∀ i, 0 ≤ y i := (h t ht le_rfl).1
  have ay : A y = A x := by simp [y,au]
  have gy : g y = g x := by simp [y,gu]
  obtain ⟨i,hi⟩ : ∃ i, y i < x i := by
    by_contra! no
    exact (not_le.mpr drop) (Finset.card_le_card fun i _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,(hx i).trans_le (no i)⟩)
  obtain ⟨p,r,np,nr,ap,ar,e,sep,hk⟩ := compress ha g yn nn ay gy i hi
  rw [ay] at ap ar
  have mx : Mass x := ⟨nn,fun z => (hx i).ne' (congrFun z i)⟩
  have mp : Mass p := ⟨np,fun z => ha _ mx (by rw [← ap,z,map_zero])⟩
  have mr : Mass r := ⟨nr,fun z => ha _ mx (by rw [← ar,z,map_zero])⟩
  have different : p ≠ r := fun z => sep.ne (congrFun z i)
  rcases hk with a|a
  · exact ⟨p,r,mp,mr,few_of_card np a,different,ap,ar,e⟩
  · exact ⟨r,p,mr,mp,few_of_card nr a,different.symm,ar,ap,e.symm⟩

assert_kernel_only simultaneous
assert_kernel_only boundary
assert_kernel_only shrink
assert_kernel_only compress
assert_kernel_only limit
end TetraStereo.Engine.RingContactLimit
end
