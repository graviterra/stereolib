import TetraStereo.Combinatorics.UniversalMolClarTorusTopology

/-! # Counting the rays with a real representative

Fixing the phase at the all-false label removes precisely the common
sign. All other signs are independent and every real ray arises this
way.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply)
variable {h : ℕ}

def realSet (h : ℕ) : Set (Matrix (State h) (State h) ℂ) :=
  {M | M ∈ pureSet (flat h) ∧
    ∃ f : State h → ℂ, (∀ x, conj (f x) = f x) ∧ M = density (vector f)}

def polarity : Bool → Phase
  | false => ⟨1,by simp⟩
  | true => ⟨-1,by simp⟩

theorem polarity_injective : Function.Injective polarity := by
  intro a b p
  have j := congrArg Subtype.val p
  cases a <;> cases b
  · rfl
  · norm_num [polarity] at j
  · norm_num [polarity] at j
  · rfl

theorem polarity_real (a : Bool) : conj (polarity a).val = (polarity a).val := by
  cases a <;> simp [polarity]

theorem real_phase (p : Phase) (m : conj p.val = p.val) : ∃ a, polarity a = p := by
  have t := Complex.mul_conj p.val
  rw [m,p.property,Complex.ofReal_one] at t
  rcases mul_self_eq_one_iff.mp t with e|e
  · exact ⟨false,Subtype.ext e.symm⟩
  · exact ⟨true,Subtype.ext e.symm⟩

theorem phased_real (p : Free h → Bool) (s : Label h) :
    conj (phased (flat h) (polarity ∘ p) s) = phased (flat h) (polarity ∘ p) s := by
  unfold phased
  split
  · exact flat_real _
  · rw [map_mul,Function.comp_apply,polarity_real,flat_real]

theorem combination_real {a : Label h → ℂ} (r : ∀ s, conj (a s) = a s) (x : State h) :
    conj (superpose a x) = superpose a x := by
  simp only [superpose_apply,map_sum,map_mul,r,code_real]

def realPoint (p : Free h → Bool) : realSet h :=
  ⟨(parametrize (flat h) (polarity ∘ p)).val,
    (parametrize (flat h) (polarity ∘ p)).property,
    _,combination_real (phased_real p),rfl⟩

theorem realPoint_injective (h : ℕ) : Function.Injective (realPoint (h := h)) := by
  intro p q e
  have t : parametrize (flat h) (polarity ∘ p) = parametrize (flat h) (polarity ∘ q) :=
    Subtype.ext (congrArg (fun z : realSet h => z.val) e)
  have u := parametrize_injective flat_ne t
  exact funext fun s => polarity_injective (congrFun u s)

theorem forces_real (u : Parameters h) (f : State h → ℂ)
    (r : ∀ x, conj (f x) = f x)
    (e : (parametrize (flat h) u).val = density (vector f)) (s : Free h) :
    conj (u s).val = (u s).val := by
  let a := phased (flat h) u
  have t := Matrix.ext_iff.mpr e (corner s.val) (corner (origin h))
  change density (vector (superpose a)) _ _ = _ at t
  simp only [density_apply,Inertia.gram,Fintype.sum_unique,vector] at t
  rw [superpose_at a (corner_ne (origin h)),superpose_at a (corner_ne s.val)] at t
  unfold a at t
  rw [phased_origin,phased_free,map_mul,flat_real,code_real,r] at t
  have k := congrArg (starRingEnd ℂ) t
  simp only [map_mul,flat_real,code_real,r] at k
  have no := mul_ne_zero (flat_ne (origin h)) (corner_ne (origin h))
  exact mul_right_cancel₀ (flat_ne s.val)
    (mul_right_cancel₀ (corner_ne s.val) (mul_left_cancel₀ no (k.trans t.symm)))

theorem realPoint_surjective (h : ℕ) : Function.Surjective (realPoint (h := h)) := by
  rintro ⟨M,w,f,r,e⟩
  obtain ⟨u,t⟩ := parametrize_surjective flat_ne ⟨M,w⟩
  have k : (parametrize (flat h) u).val = M := congrArg Subtype.val t
  choose p q using fun s => real_phase (u s) (forces_real u f r (k.trans e) s)
  have eq : polarity ∘ p = u := funext q
  exact ⟨p,Subtype.ext (show (parametrize (flat h) (polarity ∘ p)).val = M by rwa [eq])⟩

def signEquiv (h : ℕ) : (Free h → Bool) ≃ realSet h :=
  Equiv.ofBijective realPoint ⟨realPoint_injective h,realPoint_surjective h⟩

theorem real_count (h : ℕ) : Nat.card (realSet h) = 2^(2^h-1) := by
  rw [← Nat.card_congr (signEquiv h),Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_bool,free_count]

assert_kernel_only forces_real
assert_kernel_only signEquiv
assert_kernel_only real_count
end
end TetraStereo.Clar.Torus
