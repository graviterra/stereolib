import TetraStereo.Gaussian.HatLabel

/-!
# Graviterra — the exact dyadic loss bound for any finite homomorphism

If the image of f is killed by 2^N, multiplication by 2^k leaves
at most (N-k)/N of its logarithmic length. The successive losses
are nonincreasing, by the inclusion of the order-two kernels.
Neither the source nor the target needs to be a free module.
-/

noncomputable section
namespace Graviterra.Probe.Layers

open Hat

variable (E : Type)
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  (f : A →+ B)

def times (j : ℕ) : A →+ B := (2^j : ℕ) • f

lemma times_apply (j : ℕ) (x : A) : times f j x = (2^j : ℕ) • f x := rfl

def doubleOn (j : ℕ) : (times f j).range →+ B :=
  (2 : ℕ) • (times f j).range.subtype

lemma next (j : ℕ) : (doubleOn f j).range = (times f (j+1)).range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := x.property
    refine ⟨z,?_⟩
    change times f (j+1) z = (2:ℕ) • x.val
    rw [← hz,times_apply,times_apply,pow_succ',mul_smul]
  rintro ⟨z,rfl⟩
  refine ⟨⟨_,z,rfl⟩,?_⟩
  change (2:ℕ) • times f j z = times f (j+1) z
  rw [times_apply,times_apply,pow_succ',mul_smul]

lemma nested : Antitone fun j => (times f j).range := by
  apply antitone_nat_of_succ_le
  intro j
  rw [← next]
  rintro _ ⟨x,rfl⟩
  exact (times f j).range.nsmul_mem x.property 2

def loss (j : ℕ) : ℝ := size E (doubleOn f j).ker

theorem loss_decreases [Finite B] [Finite E] [Nontrivial E] : Antitone (loss E f) := by
  intro i j hij
  let g : (doubleOn f j).ker → (doubleOn f i).ker :=
    fun x => ⟨⟨x.val.val,nested f hij x.val.property⟩,x.property⟩
  apply size_le E
  apply Nat.card_le_card_of_injective g
  exact fun x y h => Subtype.ext (Subtype.ext
    (congrArg (fun z : (doubleOn f i).ker => z.val.val) h))

def length (j : ℕ) : ℝ := size E (times f j).range

lemma step [Finite B] (j : ℕ) : length E f j = length E f (j+1) + loss E f j := by
  have e := size_map E (doubleOn f j)
  rwa [next] at e

lemma support_line [Finite B] [Finite E] [Nontrivial E] (k j : ℕ) :
    length E f k + (k:ℝ) * loss E f k ≤ length E f j + (j:ℝ) * loss E f k := by
  rcases le_total k j with h|h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih =>
      rw [Nat.cast_succ]
      linarith only [ih,step E f j,loss_decreases E f h]
  have aux (i : ℕ) (hji : j ≤ i) (hik : i ≤ k) :
      length E f i + (i:ℝ) * loss E f k ≤ length E f j + (j:ℝ) * loss E f k := by
    induction i, hji using Nat.le_induction with
    | base => exact le_rfl
    | succ i hji ih =>
      have h' := (Nat.le_succ i).trans hik
      rw [Nat.cast_succ]
      linarith only [ih h',step E f i,loss_decreases E f h']
  exact aux k h le_rfl

lemma empty {N : ℕ} (h : ∀ a, (2^N : ℕ) • f a = 0) : length E f N = 0 := by
  have z : times f N = 0 := AddMonoidHom.ext h
  have hr : (times f N).range = ⊥ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact h x
    intro hy
    exact ⟨0,by rw [z]; exact (show y = 0 from hy).symm⟩
  unfold length size
  rw [hr,Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩]
  simp

theorem contraction [Finite B] [Finite E] [Nontrivial E] {N k : ℕ}
    (h : ∀ a, (2^N : ℕ) • f a = 0) (hk : k ≤ N) :
    (N:ℝ) * size E (times f k).range ≤ ((N:ℝ)-k) * size E f.range := by
  have a := support_line E f k 0
  have b := support_line E f k N
  have e : length E f 0 = size E f.range := by simp [length,times]
  rw [e,Nat.cast_zero,zero_mul,add_zero] at a
  rw [empty E f h,zero_add] at b
  have hn : 0 ≤ (N:ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  change (N:ℝ) * length E f k ≤ _
  linarith only [mul_le_mul_of_nonneg_left a hn,
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) k)]

#print axioms loss_decreases
#print axioms support_line
#print axioms contraction

end Graviterra.Probe.Layers
