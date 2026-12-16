import TetraStereo.Combinatorics.UniversalMolFluxDepthRingJoint

/-!
# Joint words classify actual labelled height assignments up to translation

A profile is an infinite sequence but the ring uses only its first
2n+2 sites on each rail. Restrict to these sites and subtract the
common starting height. Equality of these normalized assignments is
exactly equality of the two words. No reflection or site exchange
is factored out.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring

variable {n : ℕ} {p q : Profile}

abbrev Shape (n : ℕ) := Fin (top n + 1) → Bool → ℝ

noncomputable def shape (n : ℕ) (z : Profile) : Shape n :=
  fun i b => z i.val b - z 0 false

def Attained (n : ℕ) (x : Shape n) : Prop :=
  ∃ z, Simple n z ∧ shape n z = x

private theorem unit_eq {a b : ℝ} (ha : a^2 = 1) (hb : b^2 = 1)
    (same : decide (0 < a) = decide (0 < b)) : a = b := by
  have aa : a^2 = (1:ℝ)^2 := by simpa using ha
  have bb : b^2 = (1:ℝ)^2 := by simpa using hb
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp aa with x|x <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp bb with y|y <;> simp [x,y] at same ⊢ <;> linarith

private theorem diff_eq (h : shape n p = shape n q) (i : Fin (top n)) (b : Bool) :
    p (i.val+1) b - p i.val b = q (i.val+1) b - q i.val b := by
  have ha := congrFun (congrFun h ⟨i.val,by omega⟩) b
  have hb := congrFun (congrFun h ⟨i.val+1,by omega⟩) b
  simp only [shape] at ha hb
  linarith

theorem shape_iff (hp : Simple n p) (hq : Simple n q) :
    shape n p = shape n q ↔
      word n p = word n q ∧ rightWord n p = rightWord n q := by
  constructor
  · intro h
    constructor
    · funext i
      simp only [word,diff_eq h]
    funext i
    simp only [rightWord,diff_eq h]
  rintro ⟨left,right⟩
  have up := (spatialBonds_iff n p).mp hp.2.1
  have uq := (spatialBonds_iff n q).mp hq.2.1
  have initial (b : Bool) : p 0 b = p 0 false ∧ q 0 b = q 0 false := by
    cases b
    · exact ⟨rfl,rfl⟩
    exact ⟨((closedEnds_iff n p).mp hp.1).1.symm,((closedEnds_iff n q).mp hq.1).1.symm⟩
  have positions (b : Bool) (i : ℕ) (hi : i ≤ top n) :
      p i b - p 0 false = q i b - q 0 false := by
    induction i with
    | zero => rw [(initial b).1,(initial b).2,sub_self,sub_self]
    | succ i ih =>
      have step : p (i+1) b - p i b = q (i+1) b - q i b := by
        apply unit_eq (up i hi b) (uq i hi b)
        cases b
        · exact congrFun left ⟨i,hi⟩
        exact congrFun right ⟨i,hi⟩
      linarith [ih (by omega)]
  exact funext fun i => funext fun b => positions b i.val (by omega)

noncomputable def shapeEquiv (n : ℕ) :
    {w // Joint n w} ≃ {x // Attained n x} := by
  let W := {w // Joint n w}
  let z : W → Profile := fun w => w.property.choose
  have rep (w : W) : Simple n (z w) ∧ word n (z w) = w.val.1 ∧ rightWord n (z w) = w.val.2 :=
    w.property.choose_spec
  refine Equiv.ofBijective (fun w : W => ⟨shape n (z w),z w,(rep w).1,rfl⟩) ⟨?_,?_⟩
  · intro a b same
    have eq : shape n (z a) = shape n (z b) := congrArg Subtype.val same
    obtain ⟨l,r⟩ := (shape_iff (rep a).1 (rep b).1).mp eq
    exact Subtype.ext (Prod.ext ((rep a).2.1.symm.trans (l.trans (rep b).2.1))
      ((rep a).2.2.symm.trans (r.trans (rep b).2.2)))
  intro x
  obtain ⟨p,hp,eq⟩ := x.property
  let w : W := ⟨(word n p,rightWord n p),p,hp,rfl,rfl⟩
  exact ⟨w,Subtype.ext (((shape_iff (rep w).1 hp).mpr (rep w).2).trans eq)⟩

theorem shape_card (n : ℕ) :
    Nat.card {x // Attained n x} = Nat.card {w // Joint n w} :=
  Nat.card_congr (shapeEquiv n).symm

assert_kernel_only shape_iff
assert_kernel_only shapeEquiv
assert_kernel_only shape_card

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
