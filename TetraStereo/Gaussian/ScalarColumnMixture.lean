import TetraStereo.Gaussian.ScalarColumnPair

/-!
# Graviterra — maximum column defect for a mixture of two visible actions

Take two old actions A and B with injective difference and an avoiding
reference U. If the column ranks of X are the indicated weighted mean,
only the two old components contribute to the maximum. Each pays once
for the dimension it occupies. No choice of a common maximizer for
different lengths is imposed.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain

variable {S : Hat.System} {D : Old (Space S)} {A B U X : Space S →+ Space S}
  {a b : ℝ} {n : ℕ}

structure Mixture (D : Old (Space S)) (A B U X : Space S →+ Space S) (a b : ℝ) : Prop where
  first : D.has (ScalarTerms.graph A)
  second : D.has (ScalarTerms.graph B)
  apart : ∀ x, A x = B x → x = 0
  keepsA : Preserves D A
  keepsB : Preserves D B
  generic : Admissible D U
  evaluated : (ambient S).alg.has (ScalarTerms.graph X)
  a_pos : 0 ≤ a
  b_pos : 0 ≤ b
  rest : 0 ≤ 1-a-b
  reads : ∀ {n : ℕ} {P : Set (Index n Unit → Space S)}, D.has P →
    rank (list X P) = a * rank (list A P) + b * rank (list B P) + (1-a-b) * rank (list U P)

theorem product_cap {x r : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    r * x ≤ max r 0 := by
  rcases le_total r 0 with e|e
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg e h.1) (le_max_right _ _)
  exact le_trans (mul_le_of_le_one_right e h.2) (le_max_left _ _)

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)

include hd cl l

theorem unit_increment (hu : Admissible D U) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (keep : Preserves D X) {P : Set (Index n Unit → Space S)} (hp : D.has P) :
    rank (list X P) - rank (list U P) ∈ Icc (0:ℝ) 1 := by
  refine ⟨(kernel_budget prev next hd l cl hu hx keep (one hd hx) hp).1,?_⟩
  exact (sub_le_self _ (nonneg (ranks S) (labeled hu.graph (hd hp)))).trans (unit_size hx (hd hp))

variable (mix : Mixture D A B U X a b)
include mix

theorem Mixture.upper (n : ℕ) :
    potential D X (n+1) ≤ max (((n:ℝ)+2)*a-1) 0 + max (((n:ℝ)+2)*b-1) 0 := by
  obtain ⟨P,hp,e,_⟩ := maximizer hd cl l mix.evaluated (n+1)
  have ha := unit_increment hd cl l mix.generic (hd mix.first) mix.keepsA hp
  have hb := unit_increment hd cl l mix.generic (hd mix.second) mix.keepsB hp
  have w := pair_budget (hd mix.first) (hd mix.second) mix.apart hd cl mix.generic n hp
  apply le_trans _ (add_le_add (product_cap ha) (product_cap hb))
  rw [← e,gain,mix.reads hp,Nat.cast_succ]
  linarith only [w]

omit mix cl l [Module ℚ (Space S)] in
theorem full_contact (hg : D.has (ScalarTerms.graph A))
    {P : Set (Index n Unit → Space S)} (inc : list A univ ⊆ P) :
    rank (list A P) = 1 := by
  have eq : list A P = list A (univ : Set (Index n Unit → Space S)) := by
    ext v
    exact ⟨fun h => ⟨mem_univ _,h.2⟩,fun h => ⟨inc h,h.2⟩⟩
  rw [eq,rank_full (hd hg)]

theorem Mixture.lower (n : ℕ) :
    max (((n:ℝ)+1)*a-1) 0 + max (((n:ℝ)+1)*b-1) 0 ≤ potential D X n := by
  let F : Set (Index n Unit → Space S) := univ
  let P := list A F
  let Q := list B F
  have hp : D.has P := list_old mix.first D.full
  have hq : D.has Q := list_old mix.second D.full
  have hP : rank P = 1 := rank_full (hd mix.first) n
  have hQ : rank Q = 1 := rank_full (hd mix.second) n
  have lo {R : Set (Index n Unit → Space S)} (hr : D.has R) :
      ((n:ℝ)+1)*(a * rank (list A R) + b * rank (list B R)) - rank R ≤ potential D X n := by
    apply le_trans _ (le_potential hd cl l mix.evaluated hr)
    rw [gain,mix.reads hr]
    apply sub_le_sub _ le_rfl
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg mix.rest (nonneg (ranks S) (labeled mix.generic.graph (hd hr))))) (by positivity)
  have left := lo hp
  have right := lo hq
  rw [hP,full_contact hd mix.first (show list A univ ⊆ P from Subset.rfl)] at left
  rw [hQ,full_contact hd mix.second (show list B univ ⊆ Q from Subset.rfl)] at right
  have pp : 0 ≤ (n:ℝ)+1 := by positivity
  have lb : 0 ≤ ((n:ℝ)+1)*(b*rank (list B P)) :=
    mul_nonneg pp (mul_nonneg mix.b_pos (nonneg (ranks S) (labeled (hd mix.second) (hd hp))))
  have ra : 0 ≤ ((n:ℝ)+1)*(a*rank (list A Q)) :=
    mul_nonneg pp (mul_nonneg mix.a_pos (nonneg (ranks S) (labeled (hd mix.first) (hd hq))))
  have p : P ⊆ plus P Q := fun x h => ⟨_,h,0,(ambient S).zero (hd hq),add_zero _⟩
  have q : Q ⊆ plus P Q := fun x h => ⟨0,(ambient S).zero (hd hp),_,h,zero_add _⟩
  have both := lo (ScalarMatrixRules.sum l hp hq)
  rw [full_contact hd mix.first p,full_contact hd mix.second q] at both
  have cap : rank (plus P Q) + rank (P ∩ Q) = rank P + rank Q := modular (ranks S) (hd hp) (hd hq)
  have pos : 0 ≤ rank (P ∩ Q) := nonneg (ranks S) (hd (D.cap hp hq))
  rcases le_total 0 (((n:ℝ)+1)*a-1) with ha|ha <;>
    rcases le_total 0 (((n:ℝ)+1)*b-1) with hb|hb
  · rw [max_eq_left ha,max_eq_left hb]; linarith only [cap,pos,hP,hQ,both]
  · rw [max_eq_left ha,max_eq_right hb]; linarith only [left,lb]
  · rw [max_eq_right ha,max_eq_left hb]; linarith only [right,ra]
  rw [max_eq_right ha,max_eq_right hb,add_zero]
  exact potential_nonneg hd cl l mix.evaluated n

theorem Mixture.formula (n : ℕ) :
    potential D X n = max (((n:ℝ)+1)*a-1) 0 + max (((n:ℝ)+1)*b-1) 0 := by
  refine le_antisymm ?_ (mix.lower hd cl l n)
  cases n with
  | zero =>
    rw [potential_zero hd cl l mix.evaluated]
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  | succ n =>
    rw [Nat.cast_succ,add_assoc,one_add_one_eq_two]
    exact mix.upper hd cl l n

#print axioms unit_increment
#print axioms Mixture.upper
#print axioms Mixture.lower
#print axioms Mixture.formula

end Graviterra.ScalarIteration
end
