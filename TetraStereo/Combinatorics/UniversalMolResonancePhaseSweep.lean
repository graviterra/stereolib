import TetraStereo.Combinatorics.UniversalMolResonancePhaseReturn
import TetraStereo.Combinatorics.UniversalMolResonancePhaseReentry

/-!
# Which singlet wins on the two sides of triplet reentry?

As the intertriangle exchange varies from zero to x the constant term
of the singlet cubic increases strictly. It changes sign inside the
triplet interval. This locates a hidden crossing of the two singlets
even though neither is then the ground spin.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
open private cubic_mode from TetraStereo.Combinatorics.UniversalMolResonancePhaseReturn

/-- Strict growth of P(0) all the way to z = x. -/
theorem sweep_increasing (x y z w : ℝ) (hy : 0 < y) (h : y < x)
    (hz : 0 ≤ z) (hw : w ≤ x) (lt : z < w) : P x y z 0 < P x y w 0 := by
  have hx := hy.trans h
  have wp := hz.trans_lt lt
  have zx := lt.le.trans hw
  have e : P x y w 0 - P x y z 0 =
      (w-z)*((x-y)^2+(4*x+2*y)*(w+z)-3*(w^2+w*z+z^2)) := by
    rw [return_polynomial,return_polynomial]
    ring
  have p : 0 < (x-y)^2 + (4*y-x)*(w+z)/2 := by
    apply pos_of_mul_pos_right _ hx.le
    have a : 0 ≤ 2*x-w-z := by linarith
    have b := mul_nonneg a (sq_nonneg (x-y))
    have c := mul_pos (add_pos_of_pos_of_nonneg wp hz)
      (show 0 < 2*x*y+y^2 by positivity)
    linarith only [b,c]
  apply sub_pos.mp
  rw [e]
  apply mul_pos (sub_pos.mpr lt)
  linarith only [p,mul_le_mul_of_nonneg_right hw wp.le,mul_le_mul_of_nonneg_right zx hz,
    sq_nonneg (w-z)]

theorem sweep_before (x y l z : ℝ) (hy : 0 < y) (h : y < x)
    (hl : 0 < l) (lx : l < x) (he : 0 < ell x y l)
    (hr : R x y l (ell x y l) = 0) (hz : 0 < z) (zl : z ≤ l) :
    P x y z 0 < 0 ∧ low x y z 0 < A x y z ∧ Mode (matrices x y z 2) (low x y z 0) := by
  have p : P x y l 0 < 0 := by
    have hd : 0 < d x l := mul_pos hl (sub_pos.mpr lx)
    have ha : 0 < a x y l := by unfold a; linarith
    have eq : P x y l 0 = a x y l * R x y l (ell x y l) -
        ell x y l * (a x y l * ell x y l + 6*d x l + 4*l*y) := by
      unfold P R a d
      ring
    rw [eq,hr,mul_zero,zero_sub]
    exact neg_neg_of_pos (by positivity)
  have q : P x y z 0 < 0 := by
    rcases zl.eq_or_lt with e|lt
    · rwa [e]
    exact lt_trans (sweep_increasing x y z l hy h hz.le lx.le lt) p
  obtain ⟨s,hs,root⟩ := P_after x y z 0 hz le_rfl q
  have le : low x y z 0 < A x y z := by linarith only [hs,low_zero_le x y z s root]
  refine ⟨q,le,(cubic_mode x y z).mpr ?_⟩
  exact (low_zero_root x y z (hy.trans h).le hy.le hz).resolve_left (sub_pos.mpr le).ne'

/-- The linear coefficient of P is positive whenever the constant term
is nonnegative. The squared identity avoids any assumption on ell. -/
theorem sweep_above (x y z s : ℝ) (hy : 0 < y) (h : y < x) (hz : 0 < z)
    (zx : z ≤ x) (hs : 0 < s) (p : 0 ≤ P x y z 0) : 0 < P x y z s := by
  have hx := hy.trans h
  have lin : 0 < z*(6*x+3*y-2*z) - (x-y)^2 := by
    have e : 12*(2*x+y-z)*(z*(6*x+3*y-2*z) - (x-y)^2) =
        12*P x y z 0 + z*((6*(2*x+y)-7*z)^2 + 11*z^2) := by
      rw [return_polynomial]
      ring
    apply pos_of_mul_pos_right _ (show 0 ≤ 12*(2*x+y-z) by linarith)
    rw [e]
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have e : P x y z s = P x y z 0 + s*((z*(6*x+3*y-2*z) - (x-y)^2) +
      s*(2*x+y+2*z+s)) := by
    unfold P R a r d ell
    ring
  rw [e]
  exact add_pos_of_nonneg_of_pos p (mul_pos hs (add_pos lin (by positivity)))

theorem sweep_after (x y u z : ℝ) (hy : 0 < y) (h : y < x)
    (hu : 0 < u) (ux : u < x) (he : ell x y u < 0)
    (hq : Q x y u 0 = 0) (uz : u ≤ z) (zx : z ≤ x) :
    (∀ s, 0 ≤ s → 0 < P x y z s) ∧ low x y z 0 = A x y z ∧
      ¬ Mode (matrices x y z 2) (low x y z 0) := by
  have hz := hu.trans_le uz
  have p := (at_root x y u 0 hy.le hu ux le_rfl hq).2.2 he
  have q : 0 < P x y z 0 := by
    rcases uz.eq_or_lt with e|lt
    · rwa [← e]
    exact lt_trans p (sweep_increasing x y u z hy h hu.le zx lt)
  have pos (s : ℝ) (hs : 0 ≤ s) : 0 < P x y z s := by
    rcases hs.eq_or_lt with e|lt
    · rwa [← e]
    exact sweep_above x y z s hy h hz zx lt q.le
  have l := (le_low_zero x y z 0 (hy.trans h).le hy.le hz le_rfl).mpr
    (fun s hs => (pos s hs.le).ne')
  rw [sub_zero] at l
  have eq := le_antisymm (low_zero_le_A x y z) l
  refine ⟨pos,eq,?_⟩
  rw [cubic_mode,eq,sub_self]
  exact q.ne'

/-- Between the two external spin crossings there is exactly one
crossing of the singlet levels. The cubic and scalar singlets coexist
there even though spin one is lower on the open reentry interval. -/
theorem hidden_switch (x y l u : ℝ) (hy : 0 < y) (h : y < x)
    (hl : 0 < l) (lu : l < u) (ux : u < x) (he : 0 < ell x y l)
    (hr : R x y l (ell x y l) = 0) (ht : ell x y u < 0)
    (hq : Q x y u 0 = 0) :
    ∃ b, l < b ∧ b < u ∧ P x y b 0 = 0 ∧
      ∀ z, 0 < z → z ≤ x →
        (P x y z 0 = 0 ↔ z = b) ∧
        (low x y z 0 < A x y z ↔ z < b) ∧
        (low x y z 0 = A x y z ↔ b ≤ z) ∧
        (Mode (matrices x y z 2) (low x y z 0) ↔ z ≤ b) := by
  have left := (sweep_before x y l l hy h hl (lu.trans ux) he hr hl le_rfl).1
  have right := (at_root x y u 0 hy.le (hl.trans lu) ux le_rfl hq).2.2 ht
  have cont : Continuous (fun z => P x y z 0) := by
    simp only [return_polynomial]
    fun_prop
  obtain ⟨b,hb,q⟩ := intermediate_value_Icc lu.le cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (P x y l 0) (P x y u 0) from ⟨left.le,right.le⟩)
  have lb := lt_of_le_of_ne hb.1 (fun e => left.ne (e ▸ q))
  have bu := lt_of_le_of_ne hb.2 (fun e => right.ne' (e ▸ q))
  have bp := hl.trans lb
  have bx := bu.trans ux
  refine ⟨b,lb,bu,q,?_⟩
  intro z hz zx
  have hx := hy.trans h
  rcases lt_or_ge z b with lt|ge
  · have p := (sweep_increasing x y z b hy h hz.le bx.le lt).trans_eq q
    obtain ⟨s,hs,root⟩ := P_after x y z 0 hz le_rfl p
    have le : low x y z 0 < A x y z := by linarith only [hs,low_zero_le x y z s root]
    have m := (cubic_mode x y z).mpr
      ((low_zero_root x y z hx.le hy.le hz).resolve_left (sub_pos.mpr le).ne')
    exact ⟨iff_of_false p.ne lt.ne,iff_of_true le lt,iff_of_false le.ne lt.not_ge,
      iff_of_true m lt.le⟩
  have t : P x y z 0 = 0 ↔ z = b := by
    rcases ge.eq_or_lt with e|gt
    · exact iff_of_true (e ▸ q) e.symm
    have pos := q.symm.trans_lt (sweep_increasing x y b z hy h bp.le zx gt)
    exact iff_of_false pos.ne' gt.ne'
  have p : 0 ≤ P x y z 0 := by
    rcases ge.eq_or_lt with e|gt
    · exact (t.mpr e.symm).ge
    exact (q.symm.trans_lt (sweep_increasing x y b z hy h bp.le zx gt)).le
  have k := (le_low_zero x y z 0 hx.le hy.le hz le_rfl).mpr
    (fun s hs => (sweep_above x y z s hy h hz zx hs p).ne')
  rw [sub_zero] at k
  have eq := le_antisymm (low_zero_le_A x y z) k
  refine ⟨t,iff_of_false k.not_gt ge.not_gt,iff_of_true eq ge,?_⟩
  rw [cubic_mode,eq,sub_self,t]
  exact ⟨fun e => e.le,fun le => le_antisymm le ge⟩

assert_kernel_only hidden_switch
/-- Complete sweep in the return window. The spin crossings are l and u.
The *lowest singlet* switches block at b and c. The first switch b occurs
inside the triplet region. The later switch c is a ground-level crossing
with no change of total spin. All endpoints retain both relevant labels. -/
theorem complete_sweep (x y : ℝ) (hx : 0 < x) (hy : x/2 < y) (hp : y < peak x) :
    ∃ l b u c, 0 < l ∧ l < b ∧ b < u ∧ u < x ∧ x < c ∧ c < 2*x+y ∧
      P x y b 0 = 0 ∧ P x y c 0 = 0 ∧
      ∀ z, 0 < z →
        (GroundSpin x y z 0 0 ↔ z ≤ l ∨ u ≤ z) ∧
        (GroundSpin x y z 0 1 ↔ l ≤ z ∧ z ≤ u) ∧
        ¬ GroundSpin x y z 0 2 ∧ ¬ GroundSpin x y z 0 3 ∧
        (low x y z 0 = A x y z ↔ b ≤ z ∧ z ≤ c) ∧
        (Mode (matrices x y z 2) (low x y z 0) ↔ z ≤ b ∨ c ≤ z) := by
  obtain ⟨l,u,hl,hlt,htu,ux,ql,qu⟩ := two_roots x y hx hy hp
  have yp : 0 < y := by linarith only [hx,hy]
  have yx := hp.trans (turn_bounds x hx).2.2.2.2
  have lu := hlt.trans htu
  have lx := lu.trans ux
  have vp := vertex_pos x l hl hlt
  have sign : 0 ≤ 9*x^2-26*x*l-19*l^2 := by linarith only [vp,curve_vertex x l]
  obtain ⟨v,d⟩ := (rise_iff x y l hl lx yp.le sign).mp ql.ge
  have he : 0 < ell x y l := by
    have lt : (x+5*l)/4 < y := lt_of_le_of_ne v (by
      intro eq
      rw [eq] at vp
      exact d.not_gt vp)
    unfold ell
    linarith
  have hr : R x y l (ell x y l) = 0 := by
    have p := ql
    rw [curve_probe x y l v] at p
    rw [curve_identity,(curve_sign x y l hl lx v).2.1.mp p]
    norm_num
  have ht : ell x y u < 0 := by
    unfold ell
    unfold peak at hp
    linarith only [hp,htu]
  have qq : Q x y u 0 = 0 := by
    have p := qu
    rwa [probe,max_eq_left ht.le] at p
  obtain ⟨b,lb,bu,qb,inside⟩ := hidden_switch x y l u yp yx hl lu ux he hr ht qq
  obtain ⟨c,xc,ct,qc,outside⟩ := singlet_return x y yp yx
  refine ⟨l,b,u,c,hl,lb,bu,ux,xc,ct,qb,qc,?_⟩
  intro z hz
  obtain ⟨s0,s1,s2,s3⟩ := zero_field x y z hx.le yp.le hz
  refine ⟨?_,?_,s2,s3,?_,?_⟩
  · rw [s0]
    rcases lt_or_ge z x with lt|ge
    · rw [test,if_neg (not_lt.mpr lt.le),if_neg lt.ne']
      exact (two_signs x y l u z yp.le hp.le hl hlt htu ux ql qu hz lt).1
    refine iff_of_true ?_ (.inr (ux.le.trans ge))
    rcases ge.eq_or_lt with e|gt
    · subst z
      rw [test,if_neg (lt_irrefl x),if_pos rfl]
      exact le_max_left _ _
    rw [test,if_pos gt]
    exact zero_le_one
  · rw [s1]
    rcases lt_or_ge z x with lt|ge
    · rw [test,if_neg (not_lt.mpr lt.le),if_neg lt.ne']
      exact (two_signs x y l u z yp.le hp.le hl hlt htu ux ql qu hz lt).2
    refine iff_of_false ?_ (fun e => (ux.trans_le ge).not_ge e.2)
    apply not_le.mpr
    rcases ge.eq_or_lt with e|gt
    · subst z
      rw [test,if_neg (lt_irrefl x),if_pos rfl]
      have k : 0 < r x y x := by
        unfold r
        linarith only [mul_pos yp (sub_pos.mpr yx),sq_pos_of_pos hx]
      exact lt_of_lt_of_le (mul_pos yp k) (le_max_right _ _)
    rw [test,if_pos gt]
    exact zero_lt_one
  · rcases le_or_gt z x with le|gt
    · rw [(inside z hz le).2.2.1,and_iff_left (le.trans xc.le)]
    rw [(outside z gt).1,and_iff_right ((bu.trans ux).trans gt).le]
  rcases le_or_gt z x with le|gt
  · rw [(inside z hz le).2.2.2,or_iff_left (le.trans_lt xc).not_ge]
  rw [(outside z gt).2.2.1,or_iff_right ((bu.trans ux).trans gt).not_ge]

assert_kernel_only complete_sweep
assert_kernel_only sweep_increasing
assert_kernel_only sweep_before
assert_kernel_only sweep_above
assert_kernel_only sweep_after
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
