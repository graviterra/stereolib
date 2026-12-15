import TetraStereo.Combinatorics.UniversalPathDenominator
import Mathlib.Data.List.Induction

/-!
# An order-sensitive denominator test

Cancel matching prefixes and suffixes in a collision. Each of the
two remaining endpoints occurs in just one of the products. Only
the strictly interior factors can contribute twice. This detects,
for instance, a pair of consecutive factors with denominators 2
and 4, where the two full square tests both fail.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Denominator

variable {I G : Type} [Group G] {d : G → ℕ} {F : I → G}
  {L M : List I} {i j : I} {u v : I → Bool}

/-- Both divisibilities are necessary for endpoints with unequal bits. -/
def Balanced (a b w : ℕ) := a ∣ b * w^2 ∧ b ∣ a * w^2

def Intervals (a : I → ℕ) (L : List I) :=
  (∀ i ∈ L, a i ≠ 1) ∧
  ∀ i M j, (i :: M) ++ [j] <:+: L → ¬ Balanced (a i) (a j) (weight a M)

theorem Intervals.restrict {a : I → ℕ} (test : Intervals a L) (sub : M <:+: L) :
    Intervals a M :=
  ⟨fun i mem => test.1 i (sub.subset mem),fun i K j ss => test.2 i K j (ss.trans sub)⟩

private theorem square (h : Law d) (x z A B : G) (w : ℕ) (a : d A ∣ w) (b : d B ∣ w)
    (eq : x*A = B*z) : Balanced (d x) (d z) w := by
  constructor
  · have f := factor h x A
    rw [eq] at f
    have bz := dvd_trans (h.mul B z) (Nat.mul_dvd_mul b (dvd_refl _))
    rw [pow_two,← mul_assoc,mul_comm (d z) w]
    exact dvd_trans f (Nat.mul_dvd_mul bz a)
  have f := rest h B z
  rw [← eq] at f
  have xa := dvd_trans (h.mul x A) (Nat.mul_dvd_mul (dvd_refl _) a)
  rw [pow_two,← mul_assoc]
  exact dvd_trans f (Nat.mul_dvd_mul xa b)

private theorem move (p q r s A B : G) (eq : p*A*r = q*B*s) :
    (q⁻¹*p)*A = B*(s*r⁻¹) := by
  rw [mul_assoc,← mul_inv_cancel_right (p*A) r,eq,← mul_assoc q⁻¹,
    mul_assoc q B s,inv_mul_cancel_left,mul_assoc]

private def pick (x : G) (b : Bool) := if b then x else 1

private theorem flip (h : Law d) (x : G) {b c : Bool} (ne : b ≠ c) :
    d ((pick x c)⁻¹ * pick x b) = d x ∧ d (pick x c * (pick x b)⁻¹) = d x := by
  cases b <;> cases c <;> simp_all [pick,h.inv]

theorem end_collision (h : Law d) (first : u i ≠ v i) (last : u j ≠ v j)
    (eq : word F ((i::M) ++ [j]) u = word F ((i::M) ++ [j]) v) :
    Balanced (d (F i)) (d (F j)) (weight (d ∘ F) M) := by
  have H : pick (F i) (u i) * word F M u * pick (F j) (u j) =
      pick (F i) (v i) * word F M v * pick (F j) (v j) := by
    simpa only [pick,word,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one] using eq
  have bound := square h _ _ _ _ _ (divides h F M u) (divides h F M v)
    (move _ _ _ _ _ _ H)
  rw [(flip h (F i) first).1,(flip h (F j) last).2] at bound
  exact bound

private theorem head_eq (h : Law d) (test : Intervals (d ∘ F) (i::L))
    (eq : word F (i::L) u = word F (i::L) v) : u i = v i := by
  induction L using List.reverseRecOn with
  | nil =>
    by_contra ne
    have H : pick (F i) (u i) = pick (F i) (v i) := by simpa [pick,word] using eq
    have f := (flip h (F i) ne).1
    rw [H,inv_mul_cancel,h.one] at f
    exact test.1 i List.mem_cons_self f.symm
  | append_singleton L j ih =>
    by_cases last : u j = v j
    · have suffix : word F (i::L) u * pick (F j) (u j) =
          word F (i::L) v * pick (F j) (u j) := by
        rw [← List.cons_append] at eq
        simpa only [word,pick,List.map_append,List.map_cons,List.map_nil,List.prod_append,
          List.prod_cons,List.prod_nil,mul_one,last] using eq
      exact ih (test.restrict List.infix_append_left) (mul_right_cancel suffix)
    by_contra first
    exact test.2 i L j List.infix_rfl (end_collision h first last eq)

theorem interval_agree (h : Law d) (test : Intervals (d ∘ F) L) (eq : word F L u = word F L v) :
    ∀ i ∈ L, u i = v i := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have first := head_eq h test eq
    have prefixEq : pick (F i) (u i) * word F L u = pick (F i) (u i) * word F L v := by
      simpa only [pick,word,List.map_cons,List.prod_cons,first] using eq
    intro j mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first
    exact ih (test.restrict (List.infix_cons List.infix_rfl)) (mul_left_cancel prefixEq) j mem

theorem interval_injective (h : Law d) (test : Intervals (d ∘ F) L)
    (cover : ∀ i, i ∈ L) : Function.Injective (word F L) :=
  fun _ _ eq => funext fun i => interval_agree h test eq i (cover i)

theorem interval_count [Finite I] (h : Law d) (test : Intervals (d ∘ F) L)
    (cover : ∀ i, i ∈ L) : Nat.card (Set.range (word F L)) = 2 ^ Nat.card I := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (interval_injective h test cover)),Nat.card_fun]
  simp

assert_kernel_only end_collision
assert_kernel_only interval_agree
assert_kernel_only interval_injective
assert_kernel_only interval_count
end TetraStereo.Combinatorics.UniversalStereo.Path.Denominator
