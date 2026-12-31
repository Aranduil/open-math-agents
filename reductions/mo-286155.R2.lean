import OMAStatements.S_mo_286155
import Mathlib

-- Credit @PythonProgrammer77.
-- Escape with at most one reflection for at most three mirrors.
namespace OMA.R_mo_286155_R2
open OMA.S_mo_286155


private lemma dot_zero_left (v : Point) : dot (0,0) v = 0 := by simp [dot]

private lemma dot_self_pos {u : Point} (h : u ≠ (0,0)) : 0 < dot u u := by
  by_contra! he
  apply h
  unfold dot at he
  ext <;> dsimp <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]

set_option maxHeartbeats 900000 in
private lemma line_data (m : Mirror) (s : Point) :
    ∃ u : Point, ∃ h : ℝ,
    (∀ v t, Hit ⟨s,v⟩ m t → 0 < dot u v) ∧
    (u ≠ (0,0) → 0 < h) ∧
    (∀ v w t, Hit ⟨advance s v 1,w⟩ m t → dot u v + t * dot u w = h) ∧
    (∀ v t, Hit ⟨s,v⟩ m t → t * dot u v = h) ∧
    (∀ v z, dot u u * dot z (reflected m v) =
        dot u u * dot z v - 2 * dot u v * dot z u) := by
  let e := m.tangent
  let a : Point := (-e.2,e.1)
  let b := dot a m.startPoint - dot a s
  let u : Point := (b*a.1,b*a.2)
  have hl (r : Ray) (t : ℝ) (H : Hit r m t) :
      dot a r.origin + t * dot a r.direction = dot a m.startPoint := by
    obtain ⟨d, _, _, he⟩ := H.2.1
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change r.origin.1 + t*r.direction.1 = m.startPoint.1 + d*e.1 at h1
    change r.origin.2 + t*r.direction.2 = m.startPoint.2 + d*e.2 at h2
    dsimp [a,dot]
    linear_combination e.1*h2 - e.2*h1
  have eq (v : Point) (t : ℝ) (H : Hit ⟨s,v⟩ m t) : t*dot a v = b := by
    have q := hl _ _ H
    change dot a s + t*dot a v = dot a m.startPoint at q
    exact eq_sub_of_add_eq' q
  refine ⟨u,b*b,?_,?_,?_,?_,?_⟩
  · intro v t H
    have nz : dot a v ≠ 0 := by
      intro h
      apply H.2.2
      change v.1*e.2 = v.2*e.1
      dsimp [dot,a] at h
      linarith
    have f : dot u v = t * (dot a v)^2 := by
      change dot (b*a.1,b*a.2) v = _
      rw [← eq v t H]
      simp only [dot]
      ring
    rw [f]
    exact mul_pos H.1 (sq_pos_of_ne_zero nz)
  · intro nu
    apply mul_self_pos.mpr
    intro hz
    apply nu
    simp [u,hz]
  · intro v w t H
    have q := hl _ _ H
    have r : dot a s + dot a v + t * dot a w = dot a m.startPoint := by
      dsimp [advance,dot] at q ⊢
      linarith
    have p : dot a v + t*dot a w = b := by dsimp [b]; linarith
    calc
      _ = b*(dot a v + t*dot a w) := by dsimp [u,dot]; ring
      _ = _ := by rw [p]
  · intro v t H
    calc
      _ = b*(t * dot a v) := by dsimp [u,dot]; ring
      _ = _ := by rw [eq v t H]
  · intro v z
    have he : e ≠ (0,0) := by
      intro h
      apply m.nondegenerate
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp [e,Mirror.tangent] at h1 h2
      ext <;> linarith
    have hn : dot e e ≠ 0 := ne_of_gt (dot_self_pos he)
    change dot u u * dot z (2*dot v e / dot e e * e.1 - v.1,
      2*dot v e / dot e e * e.2 - v.2) = _
    let k := 2*dot v e / dot e e
    have hk : k * dot e e = 2*dot v e := div_mul_cancel₀ _ hn
    change dot u u * dot z (k*e.1-v.1,k*e.2-v.2) = _
    dsimp [u,a,dot] at hk ⊢
    linear_combination (b^2 * (z.1*e.1+z.2*e.2)) * hk

private lemma direction_triple {n : ℕ} (hn : n ≤ 3)
    (U : Fin n → Point) (cover : ∀ v : Point, v ≠ (0,0) → ∃ i, 0 < dot (U i) v) :
    ∃ i j k : Fin n, (∀ l, l = i ∨ l = j ∨ l = k) ∧
      0 < dot (U j) (-(U i).2,(U i).1) ∧
      0 < dot (U k) (-(U j).2,(U j).1) ∧
      0 < dot (U i) (-(U k).2,(U k).1) := by
  have rot (v : Point) (hv : v ≠ (0,0)) : (-v.2,v.1) ≠ ((0,0) : Point) := by
    simpa [Prod.ext_iff, and_comm] using hv
  have sk (a b : Point) : dot a (-b.2,b.1) = - dot b (-a.2,a.1) := by
    simp only [dot]
    ring
  have perp (a : Point) : dot a (-a.2,a.1) = 0 := by simp [dot]; ring
  obtain ⟨i, hi⟩ := cover (1,0) (by simp)
  have ni : U i ≠ (0,0) := by
    intro h; rw [h,dot_zero_left] at hi; exact lt_irrefl _ hi
  obtain ⟨j,hj⟩ := cover _ (rot _ ni)
  obtain ⟨k,hk⟩ := cover ((U i).2,-(U i).1) (by simpa [Prod.ext_iff,and_comm] using ni)
  have hki : 0 < dot (U i) (-(U k).2,(U k).1) := by
    dsimp [dot] at hk ⊢
    linarith
  have ne1 : j ≠ i := by intro h; rw [h,perp] at hj; exact lt_irrefl _ hj
  have ne2 : k ≠ i := by intro h; rw [h,perp] at hki; exact lt_irrefl _ hki
  have ne3 : k ≠ j := by intro h; rw [h,sk] at hki; linarith
  have all3 (l : Fin n) : l=i ∨ l=j ∨ l=k := by omega
  refine ⟨i,j,k,all3,hj,?_,hki⟩
  have nj : U j ≠ (0,0) := by
    intro h; rw [h,dot_zero_left] at hj; exact lt_irrefl _ hj
  obtain ⟨l,hl⟩ := cover _ (rot _ nj)
  rcases all3 l with rfl | rfl | rfl
  · rw [sk] at hl; linarith
  · rw [perp] at hl; exact (lt_irrefl _ hl).elim
  · exact hl

set_option maxHeartbeats 900000 in
private lemma balanced {n : ℕ} (hn : n ≤ 3)
    (U : Fin n → Point) (cover : ∀ v : Point, v ≠ (0,0) → ∃ i, 0 < dot (U i) v)
    (P : Fin n → Point → Prop)
    (data : ∀ i, U i ≠ (0,0) → ∀ r : ℝ, 0 < r →
        P i (r*(U i).1,r*(U i).2)) :
    ∃ (i j k : Fin n) (a b c : Point), (∀ l, l = i ∨ l = j ∨ l = k) ∧
      P i a ∧ P j b ∧ P k c ∧ a + b + c = 0 ∧
      dot b (-a.2,a.1) ≠ 0 ∧ dot c c ≤ dot a a ∧ dot c c ≤ dot b b := by
  obtain ⟨i,j,k,all3,x,y,z⟩ := direction_triple hn U cover
  let f (a b : Point) := dot b (-a.2,a.1)
  let A : Point := (f (U j) (U k)*(U i).1,f (U j) (U k)*(U i).2)
  let B : Point := (f (U k) (U i)*(U j).1,f (U k) (U i)*(U j).2)
  let C : Point := (f (U i) (U j)*(U k).1,f (U i) (U j)*(U k).2)
  have pa : P i A := data i (by intro e; rw [e,dot_zero_left] at z; exact lt_irrefl _ z) _ y
  have pb : P j B := data j (by intro e; rw [e,dot_zero_left] at x; exact lt_irrefl _ x) _ z
  have pc : P k C := data k (by intro e; rw [e,dot_zero_left] at y; exact lt_irrefl _ y) _ x
  have sum0 : A+B+C=0 := by ext <;> dsimp [A,B,C,f,dot] <;> ring
  have det (a b : Point) (r s : ℝ) (ha : 0 < f a b) (hr : 0 < r) (hs : 0 < s) :
      f (r*a.1,r*a.2) (s*b.1,s*b.2) ≠ 0 := by
    have eq : f (r*a.1,r*a.2) (s*b.1,s*b.2) = r*s*f a b := by
      dsimp [f,dot]; ring
    exact ne_of_gt (eq.symm ▸ mul_pos (mul_pos hr hs) ha)
  have da : f A B ≠ 0 := det (U i) (U j) _ _ x y z
  have db : f B C ≠ 0 := det (U j) (U k) _ _ y z x
  have dc : f C A ≠ 0 := det (U k) (U i) _ _ z x y
  rcases le_total (dot A A) (dot B B) with ab | ba
  · rcases le_total (dot C C) (dot A A) with ca | ac
    · exact ⟨i,j,k,A,B,C,all3,pa,pb,pc,sum0,da,ca,ca.trans ab⟩
    · exact ⟨j,k,i,B,C,A,fun l => by specialize all3 l; tauto,pb,pc,pa,
        by rw [← sum0]; abel,db,ab,ac⟩
  · rcases le_total (dot C C) (dot B B) with cb | bc
    · exact ⟨i,j,k,A,B,C,all3,pa,pb,pc,sum0,da,cb.trans ba,cb⟩
    · exact ⟨k,i,j,C,A,B,fun l => by specialize all3 l; tauto,pc,pa,pb,
        by rw [← sum0]; abel,dc,bc,ba⟩

private lemma vertex (a b : Point) (x y : ℝ) (hd : dot b (-a.2,a.1) ≠ 0) :
    ∃ v : Point, dot a v = x ∧ dot b v = y := by
  let d := dot b (-a.2,a.1)
  refine ⟨((x*b.2-y*a.2)/d,(y*a.1-x*b.1)/d),?_,?_⟩
  all_goals
    have h : d ≠ 0 := hd
    simp only [dot]
    field_simp
    dsimp [d,dot]
    ring

-- With a+b+c=0, the outgoing dot product with c is negative
-- if the norm of c is at most that of b.
set_option maxHeartbeats 900000 in
private lemma reflected_signs {a b c v w : Point} (s : a+b+c=0)
    (short : dot c c ≤ dot b b) (x : 0 < dot a v) (y : 0 < dot b v)
    (refl : ∀ z, dot a a * dot z w =
        dot a a * dot z v - 2 * dot a v * dot z a) :
    dot a w < 0 ∧ 0 < dot b w ∧ dot c w < 0 := by
  have aa := dot_self_pos (u := a) (by intro e; rw [e,dot_zero_left] at x; exact lt_irrefl _ x)
  have t (d : Point) : dot a d + dot b d + dot c d = 0 := by
    have key : dot (a+b+c) d = 0 := by rw [s]; exact dot_zero_left d
    dsimp [dot] at key ⊢
    linear_combination key
  have ca : dot a a + 2*dot c a = dot b b - dot c c := by
    have h : b = -(a+c) := by
      rw [eq_neg_iff_add_eq_zero]
      rw [← s]; abel
    rw [h]
    dsimp [dot]
    ring
  have ha : dot a w < 0 := by
    apply (mul_lt_mul_iff_right₀ aa).mp
    linarith [refl a, mul_pos aa x]
  have hc : dot c w < 0 := by
    apply (mul_lt_mul_iff_right₀ aa).mp
    have eq : dot a a * dot c w =
        -dot a a * dot b v - dot a v * (dot b b - dot c c) := by
      linear_combination refl c + dot a a * t v - dot a v * ca
    rw [eq]
    linarith [mul_nonneg x.le (sub_nonneg.mpr short),mul_pos aa y]
  exact ⟨ha,by linarith [t w],hc⟩

set_option maxHeartbeats 900000 in
private lemma escape_three {n : ℕ} (hn : n ≤ 3) (M : Fin n → Mirror) (s : Point) :
    ∃ v : Point, v ≠ (0,0) ∧ Escapes M ⟨s,v⟩ := by
  classical
  choose U H law using fun i => line_data (M i) s
  by_cases direct : ∃ v : Point, v ≠ (0,0) ∧ ∀ i t, ¬ Hit ⟨s,v⟩ (M i) t
  · obtain ⟨v,h,cl⟩ := direct
    exact ⟨v,h,Escapes.free _ h cl⟩
  have cover (v : Point) (h : v ≠ (0,0)) : ∃ i, 0 < dot (U i) v := by
    by_contra bad
    exact direct ⟨v,h,fun i t e => bad ⟨i,(law i).1 v t e⟩⟩
  let P := fun (i : Fin n) (u : Point) => ∃ l : ℝ, 0 < l ∧
    (∀ v t, Hit ⟨s,v⟩ (M i) t → t * dot u v = l) ∧
    (∀ v w t, Hit ⟨advance s v 1,w⟩ (M i) t → dot u v + t * dot u w = l) ∧
    (∀ v z, dot u u * dot z (reflected (M i) v) =
      dot u u * dot z v - 2 * dot u v * dot z u)
  have scale (i) (nu : U i ≠ (0,0)) (r : ℝ) (hr : 0 < r) :
      P i (r*(U i).1,r*(U i).2) := by
    obtain ⟨_,pos,outgoing,initial,refl⟩ := law i
    refine ⟨r*H i,mul_pos hr (pos nu),?_,?_,?_⟩
    · intro v t e
      have q := initial _ _ e
      dsimp [dot] at q ⊢
      linear_combination r*q
    · intro v w t e
      have q := outgoing _ _ _ e
      dsimp [dot] at q ⊢
      linear_combination r*q
    · intro v z
      have q := refl v z
      dsimp [dot] at q ⊢
      linear_combination r^2*q
  obtain ⟨i,j,k,a,b,c,all3,pa,pb,pc,sum0,indep,ca,cb⟩ := balanced hn U cover P scale
  obtain ⟨A,ha,ia,oa,ra⟩ := pa
  obtain ⟨B,hb,ib,ob,rb⟩ := pb
  obtain ⟨C,hc,ic,oc,_⟩ := pc
  obtain ⟨v,va,vb⟩ := vertex a b A B indep
  have av : 0 < dot a v := va.symm ▸ ha
  have bv : 0 < dot b v := vb.symm ▸ hb
  have cv : dot c v < 0 := by
    have q : dot (a+b+c) v = 0 := by rw [sum0]; exact dot_zero_left _
    dsimp [dot] at q av bv ⊢
    linarith
  have vn : v ≠ (0,0) := by
    intro h; rw [h] at av; simp [dot] at av
  have whenHit (l : Fin n) (t : ℝ) (e : Hit ⟨s,v⟩ (M l) t) :
      t = 1 ∧ (l=i ∨ l=j) := by
    rcases all3 l with h|h|h
    · subst l
      have q := ia _ _ e
      rw [va] at q
      exact ⟨by apply mul_right_cancel₀ ha.ne'; simpa using q, Or.inl rfl⟩
    · subst l
      have q := ib _ _ e
      rw [vb] at q
      exact ⟨by apply mul_right_cancel₀ hb.ne'; simpa using q, Or.inr rfl⟩
    · subst l
      exact (not_lt_of_ge hc.le ((ic _ _ e) ▸ mul_neg_of_pos_of_neg e.1 cv)).elim
  have clear (w : Point) (aw : dot a w ≠ 0) (bw : dot b w ≠ 0) (cw : dot c w < 0) :
      Escapes M ⟨advance s v 1,w⟩ := by
    apply Escapes.free
    · change w ≠ (0,0)
      intro h; rw [h] at aw; simp [dot] at aw
    · intro l t e
      rcases all3 l with h|h|h
      · subst l
        exact mul_ne_zero e.1.ne' aw (by linarith [oa _ _ _ e])
      · subst l
        exact mul_ne_zero e.1.ne' bw (by linarith [ob _ _ _ e])
      · subst l
        linarith [oc _ _ _ e, mul_neg_of_pos_of_neg e.1 cw]
  refine ⟨v,vn,?_⟩
  by_cases someHit : ∃ l t, Hit ⟨s,v⟩ (M l) t
  · obtain ⟨l,t,e⟩ := someHit
    obtain ⟨rfl,side⟩ := whenHit l t e
    refine Escapes.bounce _ l 1 e (fun j u hu g => hu.ne (whenHit j u g).1) ?_
    rcases side with h | h
    · subst l
      obtain ⟨p,q,r⟩ := reflected_signs sum0 cb av bv (ra v)
      exact clear _ p.ne q.ne' r
    · subst l
      have rev : b+a+c=0 := by rw [add_comm b a]; exact sum0
      obtain ⟨p,q,r⟩ := reflected_signs rev ca bv av (rb v)
      exact clear _ q.ne' p.ne r
  · exact Escapes.free _ vn fun l t e => someHit ⟨l,t,e⟩

-- The two remaining cases assume that no direction escapes on
-- its initial leg or on its first reflected leg.
def H1 : Prop :=
  ∀ (M : Fin 4 → Mirror) (s : Point),
    (∀ i j, i ≠ j → Disjoint (M i).closedSegment (M j).closedSegment) →
    (∀ i, s ∉ (M i).closedSegment) →
    (∀ v : Point, v ≠ (0,0) → ∃ i t, Hit ⟨s,v⟩ (M i) t) →
    (∀ (v : Point) i t, v ≠ (0,0) → Hit ⟨s,v⟩ (M i) t →
      (∀ j u, u < t → ¬ Hit ⟨s,v⟩ (M j) u) →
      ∃ j u, Hit ⟨advance s v t,reflected (M i) v⟩ (M j) u) →
    ∃ v : Point, v ≠ (0,0) ∧ Escapes M ⟨s,v⟩

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ (M : Fin n → Mirror) (s : Point),
    (∀ i j, i ≠ j → Disjoint (M i).closedSegment (M j).closedSegment) →
    (∀ i, s ∉ (M i).closedSegment) →
    (∀ v : Point, v ≠ (0,0) → ∃ i t, Hit ⟨s,v⟩ (M i) t) →
    (∀ (v : Point) i t, v ≠ (0,0) → Hit ⟨s,v⟩ (M i) t →
      (∀ j u, u < t → ¬ Hit ⟨s,v⟩ (M j) u) →
      ∃ j u, Hit ⟨advance s v t,reflected (M i) v⟩ (M j) u) →
    ∃ v : Point, v ≠ (0,0) ∧ Escapes M ⟨s,v⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_286155.main := by
  intro four many n M s disj off
  by_cases hn : n ≤ 3
  · exact escape_three hn M s
  by_contra blocked
  have direct (v : Point) (h : v ≠ (0,0)) : ∃ i t, Hit ⟨s,v⟩ (M i) t := by
    by_contra none
    exact blocked ⟨v,h,Escapes.free _ h fun i t e => none ⟨i,t,e⟩⟩
  have second (v : Point) (i : Fin n) (t : ℝ) (h : v ≠ (0,0)) (e : Hit ⟨s,v⟩ (M i) t)
      (first : ∀ j u, u < t → ¬ Hit ⟨s,v⟩ (M j) u) :
      ∃ j u, Hit ⟨advance s v t,reflected (M i) v⟩ (M j) u := by
    by_contra none
    refine blocked ⟨v,h,Escapes.bounce _ i t e first (Escapes.free _ ?_ ?_)⟩
    · change reflected (M i) v ≠ (0,0)
      intro bad
      apply e.2.2
      have h1 := congrArg Prod.fst bad
      have h2 := congrArg Prod.snd bad
      dsimp [reflected] at h1 h2
      change v.1 * (M i).tangent.2 = v.2 * (M i).tangent.1
      linear_combination (M i).tangent.1*h2 - (M i).tangent.2*h1
    · exact fun j u g => none ⟨j,u,g⟩
  rcases Nat.eq_or_lt_of_le (show 4 ≤ n by omega) with he | hl
  · subst n
    exact blocked (four M s disj off direct second)
  · exact blocked (many n hl M s disj off direct second)

end OMA.R_mo_286155_R2
