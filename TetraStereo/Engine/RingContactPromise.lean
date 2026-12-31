import TetraStereo.Engine.RingContactCount

/-!
# The cost of certifying the promise

Under the same sequential measurement policy, suppose competitors must
also be sparse. Exactly one question is saved when n ≥ support bound + 2.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingContactPromise
open RingContactOdd RingContactSequential RingContactLimit RingContactPolicy RingContactCount
variable {n m k : ℕ}

def UnderPromise (s : ℕ) (P : Plan n m) :=
  ∀ p r, Prob p → Prob r → Few s p → Few s r → history P p = history P r → p = r

theorem possible (t : V n) (ht : Function.Injective t) (k : ℕ) :
    ∃ P : Plan n (k+1), UnderPromise (k+1) P := by
  classical
  let Q (h : List ℝ) := unpackMoments k h
  have sep := fun h => separate (finite ht (k+1) (Q h))
  let a (h) := (sep h).choose
  refine ⟨.ask (moments t k) (fun h => query (a h)), ?_⟩
  intro p r hp hr fp fr e
  have sp := sliced t hp k
  have sr := sliced t hr k
  simp only [history,output _ hp,output _ hr] at e
  obtain ⟨ea,em⟩ := List.cons.inj e
  rw [← em] at sr ea
  exact (sep _).choose_spec.2 (show p ∈ candidates _ _ _ from ⟨sp,fp⟩)
    (show r ∈ candidates _ _ _ from ⟨sr,fr⟩) ea

/-- At the uniform point on k+2 labels, the k readings and normalization
admit a line of perturbations. Both boundary points obey the promise. -/
theorem impossible (dim : k + 1 < n) (P : Plan n k) : ¬ UnderPromise (k+1) P := by
  obtain ⟨s,_,card⟩ := Finset.exists_subset_card_eq
    (show k + 2 ≤ (Finset.univ : Finset (Fin n)).card by simp; omega)
  let x : V n := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have pos : 0 < (s.card : ℝ) := by rw [card]; positivity
  have nn (i) : 0 ≤ x i := by unfold x; split; exact (inv_pos.mpr pos).le; exact le_rfl
  have sx : supp x = s := by
    ext i
    by_cases h : i ∈ s <;> simp [supp,x,h,pos]
  have sum : (∑ i, x i) = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ h => by simp [x,h])]
    simp [x,mul_inv_cancel₀ pos.ne']
  have mass : Mass x := ⟨nn,fun z => by simp [z] at sum⟩
  obtain ⟨B,b,h⟩ := linearize P x mass
  let a := linear (n := n) (fun _ => 1)
  let A := stack a B
  have ha : Responsive A := by
    intro u hu e
    have z : a u = 0 := congrFun e 0
    exact (meter_pos (a := fun _ => 1) (fun _ => one_pos) hu).ne' z
  have d : Module.finrank ℝ (V (k+1)) < Module.finrank ℝ (s → ℝ) := by
    simp only [V, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe,card]
    omega
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.comp (extend s)) d)
  let v := extend s w
  have nv : v ≠ 0 := fun z => nw (inj w z)
  have av : A v = 0 := hw
  have onS : On (supp x) v := by rw [sx]; exact off w
  have hit (u : V n) (ne : u ≠ 0) (onU : On (supp x) u) (au : A u = 0) :
      ∃ c : ℝ, 0 < c ∧ Prob (x - c • u) ∧ Few (k+1) (x - c • u) ∧
        history P (x - c • u) = history P x := by
    obtain ⟨c,hc,t,drop⟩ := boundary ha nn ne onU au
    have ey : A (x - c • u) = A x := by simp [au]
    obtain ⟨e1,e2⟩ := unpack ey
    have norm : (∑ i, (x - c • u) i) = 1 := by simpa [a,linear,meter,sum] using e1
    have good := (t c hc le_rfl).1
    rw [sx,card] at drop
    exact ⟨c,hc,⟨good,norm⟩,few_of_card good (by omega),
      h _ ⟨good,fun z => by rw [z] at norm; simp at norm⟩ (e2.trans b)⟩
  obtain ⟨c,pc,p,f,r⟩ := hit v nv onS av
  obtain ⟨l,pl,y,g,t⟩ := hit (-v) (neg_ne_zero.mpr nv)
    (fun i hi => by simp [onS i hi]) (by simp [av])
  intro ok
  have eq := sub_right_inj.mp (ok _ _ p y f g (r.trans t.symm))
  rw [smul_neg,← neg_smul] at eq
  exact (ne_of_gt (lt_trans (neg_neg_of_pos pl) pc)) ((smul_left_injective ℝ nv) eq)

theorem pad {s : ℕ} (P : Plan n m) (ok : UnderPromise s P) (le : m ≤ k) :
    ∃ Q : Plan n k, UnderPromise s Q := by
  induction le with
  | refl => exact ⟨P,ok⟩
  | step _ ih =>
    obtain ⟨Q,hq⟩ := ih
    exact ⟨.ask Q (fun _ => query 0),fun p r hp hr f g e =>
      hq p r hp hr f g (List.cons.inj e).2⟩

theorem promised_cost (dim : k + 1 < n) :
    (∃ P : Plan n m, UnderPromise (k+1) P) ↔ k + 1 ≤ m := by
  constructor
  · rintro ⟨P,h⟩
    by_contra! e
    obtain ⟨Q,ok⟩ := pad P h (show m ≤ k by omega)
    exact impossible dim Q ok
  · intro le
    let t : V n := fun i => (i.val : ℝ) + 1
    have ht : Function.Injective t := by
      intro i j h
      apply Fin.ext
      exact_mod_cast (add_right_cancel h : (i.val : ℝ) = j.val)
    obtain ⟨P,h⟩ := possible t ht k
    exact pad P h le

assert_kernel_only possible
assert_kernel_only impossible
assert_kernel_only promised_cost
end TetraStereo.Engine.RingContactPromise
end
