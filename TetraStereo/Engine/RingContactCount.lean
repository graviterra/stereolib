import TetraStereo.Engine.RingContactPolicy

/-!
# Exact adaptive measurement cost

A target occupies at most k+1 of n records. Any probability vector may
compete. With n ≥ k+3, exactly k+2 sequential scalar readings suffice and
are necessary in the positive-denominator linear-fractional query model.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingContactCount
open RingContactOdd RingContactSequential RingContactPolicy
variable {n k m : ℕ}

def Certifies (s : ℕ) (P : Plan n m) :=
  ∀ p r, Prob p → Prob r → Few s p → history P p = history P r → p = r

def linear (a : V n) : V n →ₗ[ℝ] ℝ where
  toFun v := meter a v
  map_add' v w := by simp [meter,mul_add,Finset.sum_add_distrib]
  map_smul' c v := by simp [meter,Finset.mul_sum,mul_left_comm c]

def query (a : V n) : Probe n :=
  ⟨linear a,linear (fun _ => 1),fun _ h => meter_pos (fun _ => one_pos) h⟩

theorem output (a : V n) {p : V n} (hp : Prob p) :
    answer (query a) p = meter a p := by simp [answer,query,linear,meter,hp.2]

def moments (t : V n) : (d : ℕ) → Plan n d
  | 0 => .start
  | d+1 => .ask (moments t d) (fun _ => query (powRow t (d+1)))

def unpackMoments : ℕ → List ℝ → ℕ → ℝ
  | 0,_,_ => 0
  | d+1,h,j => if j = d+1 then h.headD 0 else unpackMoments d h.tail j

theorem sliced (t : V n) {p : V n} (hp : Prob p) (d : ℕ) :
    Slice t (d+1) (unpackMoments d (history (moments t d) p)) p := by
  induction d with
  | zero => exact ⟨hp,by intros; omega⟩
  | succ d ih =>
    refine ⟨hp,?_⟩
    intro j hj hu
    by_cases h : j = d+1
    · simp [moments,history,unpackMoments,h,output _ hp]
    · simpa only [moments,history,unpackMoments,if_neg h,List.tail_cons] using
        ih.2 j hj (by omega)

theorem upper (t : V n) (ht : Function.Injective t) (k : ℕ) :
    ∃ P : Plan n (k+2), Certifies (k+1) P := by
  classical
  let Q (h : List ℝ) := unpackMoments k h
  have sep := fun h => sequential ht (k+1) (Q h)
  let a (h) := (sep h).choose
  let s (h) (y) := ((sep h).choose_spec.2 y).choose
  let P := Plan.ask (moments t k) (fun h => query (a h))
  let last := fun h : List ℝ => query (test (s h.tail (h.headD 0)))
  refine ⟨.ask P last, ?_⟩
  intro p r hp hr few same
  let h := history (moments t k) p
  let y := meter (a h) p
  have sp : Slice t (k+1) (Q h) p := sliced t hp k
  have sr := sliced t hr k
  rw [history,history] at same
  obtain ⟨eq,lastEq⟩ := (List.cons.inj same).symm
  unfold P at eq lastEq
  simp only [history,output _ hp,output _ hr] at eq lastEq
  obtain ⟨eqA,eqM⟩ := List.cons.inj eq
  rw [← eqM] at sr eqA lastEq
  rw [← eqA] at lastEq
  have testEq : meter (test (s h y)) p = meter (test (s h y)) r := by
    simpa only [last,List.tail_cons,List.headD_cons,output _ hp,output _ hr] using lastEq
  exact (((sep h).choose_spec.2 y).choose_spec.2 p r sp few rfl sr eqA.symm testEq.symm).symm

theorem lower (dim : k + 2 < n) (P : Plan n (k+1)) : ¬ Certifies (k+1) P := by
  cases P with
  | ask prev next =>
    obtain ⟨p,r,hp,hr,s,ne,e⟩ := sharp prev next dim
    exact fun cert => ne (cert p r hp hr s e)

/-- A successful shorter policy could always be padded with dummy readings. -/
theorem pad {s : ℕ} (P : Plan n m) (ok : Certifies s P) (le : m ≤ k) :
    ∃ Q : Plan n k, Certifies s Q := by
  induction le with
  | refl => exact ⟨P,ok⟩
  | step _ ih =>
    obtain ⟨Q,hq⟩ := ih
    exact ⟨.ask Q (fun _ => query 0),fun p r hp hr f e =>
      hq p r hp hr f (List.cons.inj e).2⟩

theorem exact_cost (dim : k + 2 < n) :
    (∃ P : Plan n m, Certifies (k+1) P) ↔ k + 2 ≤ m := by
  constructor
  · rintro ⟨P,h⟩
    by_contra! e
    obtain ⟨Q,ok⟩ := pad P h (show m ≤ k+1 by omega)
    exact lower dim Q ok
  · intro le
    let t : V n := fun i => (i.val : ℝ) + 1
    have ht : Function.Injective t := by
      intro i j h
      apply Fin.ext
      exact_mod_cast (add_right_cancel h : (i.val : ℝ) = j.val)
    obtain ⟨P,h⟩ := upper t ht k
    exact pad P h le

assert_kernel_only output
assert_kernel_only sliced
assert_kernel_only upper
assert_kernel_only lower
assert_kernel_only exact_cost
end TetraStereo.Engine.RingContactCount
end
