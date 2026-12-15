import TetraStereo.Combinatorics.UniversalFlipFanRuntime

/-!
# Sign-coded inputs and small exact replays

Rational codes only need to preserve the strict positive and negative
tests. In particular −1, 0 and 1 encode every real orientation. The
two-tip example has all four strict endpoint sign patterns, so every
strict-code run on that example has actual geometric witnesses.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip HexagonCage.Runtime

variable {J : Type}

def Signed (a : ℚ) (x : ℝ) : Prop := (a < 0 ↔ x < 0) ∧ (0 < a ↔ 0 < x)

theorem ternary (x : ℝ) : ∃ a : ℚ, (a = -1 ∨ a = 0 ∨ a = 1) ∧ Signed a x := by
  rcases lt_trichotomy x 0 with h|e|h
  · exact ⟨-1,Or.inl rfl,by norm_num [Signed,h,not_lt.mpr h.le]⟩
  · exact ⟨0,Or.inr (Or.inl rfl),by simp [Signed,e]⟩
  exact ⟨1,Or.inr (Or.inr rfl),by norm_num [Signed,h,not_lt.mpr h.le]⟩

theorem runM_signs {xs : List J} {l L : ℚ} {k a b : J → ℚ} {p q : Fin 3 ⊕ J → V}
    (ne : xs ≠ []) (full : ∀ i, i ∈ xs) (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (hp : Model l L (fun i => k i) p) (hq : Model l L (fun i => k i) q)
    (ha : ∀ j, Signed (a j) (orient (p ∘ cell j)))
    (hb : ∀ j, Signed (b j) (orient (q ∘ cell j))) :
    (runM xs l L k a b).out.2 = true ↔ JoinedIn {x | Model l L (fun i => k i) x} p q := by
  apply runM_iff ne full hl hk hp hq
  intro j
  rw [mul_neg_iff,mul_neg_iff,(ha j).1,(ha j).2,(hb j).1,(hb j).2]

def pairQ (j : Bool) : ℚ := if j then 2 else 1

def strictCode (b : Bool) : ℚ := if b then 1 else -1

theorem pairQ_endpoints (b : Bool → Bool) :
    ∃ p, Model (1:ℚ) (3:ℚ) (fun i => pairQ i) p ∧
      ∀ j, Signed (strictCode (b j)) (orient (p ∘ cell j)) := by
  obtain ⟨p,h,hb⟩ := pair_endpoints b
  have eq : (fun i => (pairQ i : ℝ)) = pair := by
    funext i
    cases i <;> norm_num [pair,pairQ]
  refine ⟨p,by simpa [eq] using h,fun j => ?_⟩
  have e := hb j
  cases z : b j <;> simp only [z,Bool.false_eq_true,↓reduceIte] at e <;>
    norm_num [strictCode,Signed,e,not_lt.mpr e.le]

/-- Every strict code pair is witnessed by actual endpoints. -/
theorem pairQ_motion (b c : Bool → Bool) :
    ∃ p q, Model 1 3 pair p ∧ Model 1 3 pair q ∧
      (∀ i, Signed (strictCode (b i)) (orient (p ∘ cell i))) ∧
      (∀ i, Signed (strictCode (c i)) (orient (q ∘ cell i))) ∧
      ((runM [false,true] 1 3 pairQ (strictCode ∘ b) (strictCode ∘ c)).out.2 = true ↔
        JoinedIn {x | Model 1 3 pair x} p q) := by
  obtain ⟨p,hp,hb⟩ := pairQ_endpoints b
  obtain ⟨q,hq,hc⟩ := pairQ_endpoints c
  have eq : (fun i => (pairQ i : ℝ)) = pair := by
    funext i
    cases i <;> norm_num [pair,pairQ]
  have solve := runM_signs (xs := [false,true]) (a := strictCode ∘ b) (b := strictCode ∘ c)
    (by decide) (fun i => by cases i <;> simp) (by norm_num : (0:ℚ) < 1)
    (fun i => by cases i <;> norm_num [pairQ]) hp hq hb hc
  simp only [Rat.cast_one,Rat.cast_ofNat,eq] at hp hq solve
  exact ⟨p,q,hp,hq,hb,hc,solve⟩

/-- In order, no reversal, reversing the lower tip, reversing the
maximum, and reversing both. All return in exactly 38 steps. -/
theorem pairQ_replay :
    let run := fun (b : Bool → ℚ) => runM [false,true] 1 3 pairQ (fun _ => 1) b
    (run (fun _ => 1)).out = (false,true) ∧
    (run strictCode).out = (true,false) ∧
    (run (fun i => -strictCode i)).out = (true,true) ∧
    (run (fun _ => -1)).out = (true,false) ∧
    (∀ b, (run b).steps = 38) := by
  refine ⟨?_,?_,?_,?_,fun b => runM_steps [false,true] 1 3 pairQ (fun _ => 1) b⟩ <;>
    norm_num [runM,peakM,sweepM,bandM,pairQ,strictCode,Meter.next,Meter.both,
      Meter.localOp,Meter.or,Meter.and,unitOp]

/-- A tie among maximal tips permits simultaneous reversal. Narrowing
the upper AB bound below their common threshold prevents it. -/
theorem tie_replay :
    let run := fun L => runM [false,true] 1 L (fun _ => 2) (fun _ => 1) (fun _ => -1)
    (run 2).out = (true,true) ∧ (run (3/2)).out = (true,false) := by
  norm_num [runM,peakM,sweepM,bandM,Meter.next,Meter.both,Meter.localOp,
    Meter.or,Meter.and,unitOp]

assert_kernel_only ternary
assert_kernel_only runM_signs
assert_kernel_only pairQ_motion
assert_kernel_only pairQ_replay
assert_kernel_only tie_replay

end TetraStereo.Combinatorics.Universal.Flip.Fan
