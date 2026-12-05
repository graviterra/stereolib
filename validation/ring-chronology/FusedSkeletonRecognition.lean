import TetraStereo.Engine.RingMancudePositions

namespace FusedSkeletonRecognition
open TetraStereo.Engine.RingMancudePositions
open private consistentPair from TetraStereo.Engine.RingMancudePositions

/-- Every ordered pair of mapped vertices agrees on bonding, including
nonedges and loops. This definition also applies to directed graphs. -/
def Agrees (s t : Nat → Nat → Bool) (ps : List (Nat × Nat)) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ ps, s p.1 q.1 = t p.2 q.2

private theorem extend_iff (s t p ps) :
    Agrees s t (p::ps) ↔
    (s p.1 p.1 == t p.2 p.2 && ps.all (consistentPair s t p)) = true ∧ Agrees s t ps := by
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,consistentPair]
  constructor
  · intro h
    exact ⟨⟨h p (by simp) p (by simp),fun q hq =>
      ⟨h p (by simp) q (by simp [hq]),h q (by simp [hq]) p (by simp)⟩⟩,
      fun q hq r hr => h q (by simp [hq]) r (by simp [hr])⟩
  · rintro ⟨⟨diag,cross⟩,old⟩ q hq r hr
    by_cases qp : q = p
    · subst q
      exact (List.mem_cons.mp hr).elim (fun e => e ▸ diag) (fun hit => (cross _ hit).1)
    · have hit := (List.mem_cons.mp hq).resolve_left qp
      exact (List.mem_cons.mp hr).elim (fun e => e ▸ (cross _ hit).2) (old q hit r)

/-- Exhaustive recognition theorem for every finite input. A returned order
uses all target vertices exactly at their original multiplicities and preserves
the entire adjacency matrix under the indicated pairing. Every such order is found. -/
theorem orders_iff (s t xs candidates prior order) (hprior : Agrees s t prior) :
    order ∈ skeletonOrders s t xs candidates prior ↔ order.Perm candidates ∧
      xs.length = order.length ∧ Agrees s t ((xs.zip order).reverse ++ prior) := by
  induction xs generalizing candidates prior order with
  | nil =>
    cases candidates <;> cases order <;> simp [skeletonOrders,hprior]
  | cons x xs ih =>
    cases order with
    | nil => simp [skeletonOrders,List.mem_flatMap]
    | cons y ys =>
      have locate : y::ys ∈ skeletonOrders s t (x::xs) candidates prior ↔ y ∈ candidates ∧
          (s x x == t y y && prior.all (consistentPair s t (x,y))) = true ∧
          ys ∈ skeletonOrders s t xs (candidates.erase y) ((x,y)::prior) := by
        constructor
        · intro h
          obtain ⟨z,hz,branch⟩ := List.mem_flatMap.mp h
          split at branch
          · rename_i test
            obtain ⟨rest,hr,eq⟩ := List.mem_map.mp branch
            cases eq
            exact ⟨hz,test,hr⟩
          · simp at branch
        · rintro ⟨hy,test,hr⟩
          apply List.mem_flatMap.mpr
          exact ⟨y,hy,by simp [test,hr]⟩
      rw [locate,List.cons_perm_iff_perm_erase]
      simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append]
      constructor
      · rintro ⟨hy,test,hr⟩
        have hp := (extend_iff s t (x,y) prior).mpr ⟨test,hprior⟩
        obtain ⟨perm,len,full⟩ := (ih _ _ _ hp).mp hr
        exact ⟨⟨hy,perm⟩,len,full⟩
      · rintro ⟨⟨hy,perm⟩,len,full⟩
        have hp : Agrees s t ((x,y)::prior) := fun p hm q hn =>
          full p (List.mem_append_right _ hm) q (List.mem_append_right _ hn)
        exact ⟨hy,((extend_iff ..).mp hp).1,(ih _ _ _ hp).mpr ⟨perm,len,full⟩⟩

/-- Renumbering the target by any injective function preserves and reflects
each complete alignment. The assigned numbers can be sparse. -/
theorem rename_iff (s t t' : Nat → Nat → Bool) (xs ys order : List Nat)
    (f : Nat → Nat) (inj : Function.Injective f)
    (edges : ∀ a b, t' (f a) (f b) = t a b) :
    order.map f ∈ skeletonOrders s t' xs (ys.map f) [] ↔ order ∈ skeletonOrders s t xs ys [] := by
  have empty (u : Nat → Nat → Bool) : Agrees s u [] := by simp [Agrees]
  rw [orders_iff _ _ _ _ _ _ (empty t'),orders_iff _ _ _ _ _ _ (empty t)]
  simp only [List.map_perm_map_iff inj,List.length_map,List.append_nil,List.zip_map_right,← List.map_reverse]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h p hp q hq
    have e := h _ (List.mem_map.mpr ⟨p,hp,rfl⟩) _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
    change s p.1 q.1 = t' (f p.2) (f q.2) at e
    rwa [edges] at e
  · intro h p hp q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    change s a.1 b.1 = t' (f a.2) (f b.2)
    rw [edges]
    exact h _ ha _ hb


/-- A source-defined set of sites transfers unambiguously to an isomorphic
target exactly when every automorphism of the source preserves that set. -/
theorem transfer_iff {α β : Type} (s : α → α → Bool) (t : β → β → Bool)
    (base : α ≃ β) (copy : ∀ a b, t (base a) (base b) = s a b) (vacant : α → Prop) :
    (∀ f : α ≃ β, (∀ a b, t (f a) (f b) = s a b) →
      ∀ y, vacant (f.symm y) ↔ vacant (base.symm y)) ↔
    (∀ p : α ≃ α, (∀ a b, s (p a) (p b) = s a b) → ∀ x, vacant (p x) ↔ vacant x) := by
  constructor
  · intro unique p auto x
    have iso (a b) : t ((p.symm.trans base) a) ((p.symm.trans base) b) = s a b := by
      change t (base (p.symm a)) (base (p.symm b)) = s a b
      rw [copy,← auto (p.symm a) (p.symm b)]
      simp
    simpa using unique (p.symm.trans base) iso (base x)
  · intro stable f iso y
    let p := base.trans f.symm
    have auto (a b) : s (p a) (p b) = s a b := by
      rw [← iso (p a) (p b),← copy a b]
      simp [p]
    simpa [p] using stable p auto (base.symm y)

end FusedSkeletonRecognition
assert_kernel_only FusedSkeletonRecognition.orders_iff
assert_kernel_only FusedSkeletonRecognition.rename_iff
assert_kernel_only FusedSkeletonRecognition.transfer_iff
