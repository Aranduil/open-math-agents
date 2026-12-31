import OMAStatements.S_oeis_a193555
import Mathlib
/-!
# Lattice packing by exact boundary contacts
Credit: @huynd2210. OEIS A193555 and A193556.
Source: https://oeis.org/A193555
The published coordinates from Al Zimmermann's Point Packing final report
and their upper-bound proofs, enclosure facts, translation and coordinate
inequalities are taken or adapted from @romius's A193555.R1.
https://azspcs.com/Contest/PointPacking/FinalReport

Move a covering center toward a farthest point until a second site
becomes tight. Then move toward their midpoint, stopping at an earlier
third contact. Each move weakly decreases the squared radius.
In relative integer coordinates the resulting disk is determined
by the origin, q and optionally r (use r=0 for diameters).
-/
namespace OMA.R_oeis_a193555_R2
open OMA.S_oeis_a193555 Set

/-- Elementary facts about the set of feasible squared radii of a finite lattice set. -/
private theorem enclosure_facts (S : Finset (ℤ × ℤ)) :
    let F : Set ℝ := {r | ∃ c : ℝ × ℝ, ∀ p ∈ S,
      ((p.1 : ℝ) - c.1)^2 + ((p.2 : ℝ) - c.2)^2 ≤ r}
    F.Nonempty ∧ (S.Nonempty → 0 ≤ encR2 S) ∧
      (∀ r ∈ F, S.Nonempty → encR2 S ≤ r) ∧
      (∀ r : ℝ, (∀ t ∈ F, r ≤ t) → r ≤ encR2 S) := by
  let score (p : (ℤ × ℤ)) (c : ℝ × ℝ) : ℝ := (p.1 - c.1)^2 + (p.2 - c.2)^2
  let feasible (S : Finset (ℤ × ℤ)) : Set ℝ := {r | ∃ c, ∀ p ∈ S, score p c ≤ r}
  have score_nonneg (p : (ℤ × ℤ)) (c : ℝ × ℝ) : 0 ≤ score p c := by unfold score; positivity
  have feasible_some (S : Finset (ℤ × ℤ)) : (feasible S).Nonempty :=
    ⟨∑ p ∈ S, score p (0, 0), (0, 0), fun _p hp =>
      Finset.single_le_sum (fun q _ => score_nonneg q (0, 0)) hp⟩
  have feasible_nonneg {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {r : ℝ} (h : r ∈ feasible S) :
      0 ≤ r := by
    obtain ⟨p, hp⟩ := hS
    obtain ⟨c, hc⟩ := h
    exact (score_nonneg p c).trans (hc p hp)

  have enc_nonneg {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) : 0 ≤ encR2 S :=
    le_csInf (feasible_some S) fun _ h => feasible_nonneg hS h

  have enc_le {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {r : ℝ} (h : r ∈ feasible S) :
      encR2 S ≤ r := csInf_le ⟨0, fun _ h => feasible_nonneg hS h⟩ h

  have enc_ge {S : Finset (ℤ × ℤ)} {r : ℝ} (h : ∀ t ∈ feasible S, r ≤ t) :
      r ≤ encR2 S := le_csInf (feasible_some S) h
  exact ⟨feasible_some S, fun h => enc_nonneg h, fun _ hr h => enc_le h hr,
    fun _ h => enc_ge h⟩

/-- The contest sets have all distances distinct and attain the indicated radii. -/
private theorem published_disks :
    (∃ S : Finset (ℤ × ℤ), S.card = 17 ∧ DistinctDists S ∧ encR2 S = 19720 / 121) ∧
    (∃ S : Finset (ℤ × ℤ), S.card = 18 ∧ DistinctDists S ∧ encR2 S = 5002 / 25) := by
  let before (p q : (ℤ × ℤ)) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)
  let beforeDecision (p q : (ℤ × ℤ)) : Decidable (before p q) := by unfold before; infer_instance
  let ordered (p q : (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) := if before p q then (p, q) else (q, p)
  let edges (S : Finset (ℤ × ℤ)) := (S ×ˢ S).filter (fun t => before t.1 t.2)
  let labels (S : Finset (ℤ × ℤ)) := (edges S).image (fun t => sqDist t.1 t.2)

  -- Each edge is oriented lexicographically, so equal label counts certify distinct distances.
  have reverse_before {p q : (ℤ × ℤ)} (ne : p ≠ q) (h : ¬before p q) : before q p := by
    unfold before at *
    by_contra hh
    exact ne (Prod.ext (by omega) (by omega))

  have ordered_mem {S : Finset (ℤ × ℤ)} {p q : (ℤ × ℤ)} (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) :
      ordered p q ∈ edges S := by
    by_cases h : before p q
    · simp only [ordered, if_pos h]
      exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product hp hq, h⟩
    · simp only [ordered, if_neg h]
      exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product hq hp, reverse_before ne h⟩

  have ordered_dist (p q : (ℤ × ℤ)) : sqDist (ordered p q).1 (ordered p q).2 = sqDist p q := by
    unfold ordered
    split
    · rfl
    · dsimp [sqDist]; ring

  have distinct_of_count (S : Finset (ℤ × ℤ)) (h : (labels S).card = (edges S).card) :
      DistinctDists S := by
    have inj : Set.InjOn (fun t : (ℤ × ℤ) × (ℤ × ℤ) => sqDist t.1 t.2) (edges S) :=
      Finset.card_image_iff.mp h
    intro p hp q hq a ha b hb pq ab he
    have eqv : ordered p q = ordered a b :=
      inj (ordered_mem hp hq pq) (ordered_mem ha hb ab)
        ((ordered_dist p q).trans (he.trans (ordered_dist a b).symm))
    unfold ordered at eqv
    split at eqv <;> split at eqv <;> simp only [Prod.mk.injEq] at eqv <;> tauto

  let score (p : (ℤ × ℤ)) (c : ℝ × ℝ) : ℝ := (p.1 - c.1)^2 + (p.2 - c.2)^2
  let feasible (S : Finset (ℤ × ℤ)) : Set ℝ := {r | ∃ c, ∀ p ∈ S, score p c ≤ r}
  have enc_le {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {r : ℝ} (h : r ∈ feasible S) :
      encR2 S ≤ r := (enclosure_facts S).2.2.1 r h hS
  have enc_ge {S : Finset (ℤ × ℤ)} {r : ℝ} (h : ∀ t ∈ feasible S, r ≤ t) :
      r ≤ encR2 S := (enclosure_facts S).2.2.2 r h

  let points17 : Finset (ℤ × ℤ) := {(0, 6), (0, 14), (1, 14), (2, 4), (5, 24), (8, 9), (9, 24), (10, 0), (10, 25), (13, 0), (14, 21), (16, 3), (16, 24), (17, 22), (21, 20), (22, 9), (23, 13)}

  have card17 : points17.card = 17 := by decide +kernel

  have distinct17 : DistinctDists points17 := distinct_of_count _ (by decide +kernel)

  have cover17 : (19720 / 121:ℝ) ∈ feasible points17 := by
    have certificate : ∀ p ∈ points17, (11 * p.1 - 117)^2 + (11 * p.2 - 138)^2 ≤ 19720 := by decide +kernel
    refine ⟨(117 / 11, 138 / 11), ?_⟩
    intro p hp
    have bound : (11 * (p.1:ℝ) - 117)^2 + (11 * (p.2:ℝ) - 138)^2 ≤ 19720 := by
      exact_mod_cast certificate p hp
    change ((p.1:ℝ) - 117 / 11)^2 + ((p.2:ℝ) - 138 / 11)^2 ≤ 19720 / 121
    nlinarith only [bound]

  have exact17 : encR2 points17 = 19720 / 121 := by
    apply le_antisymm (enc_le (Finset.card_pos.mp (by rw [card17]; decide)) cover17)
    apply enc_ge
    rintro r ⟨c, hc⟩
    have A := hc (5, 24) (by decide +kernel)
    have B := hc (13, 0) (by decide +kernel)
    have C := hc (21, 20) (by decide +kernel)
    have bound : 203 * score (5, 24) c + 221 * score (13, 0) c + 60 * score (21, 20) c ≤ 484 * r := by
      linarith only [A, B, C]
    -- The boundary points have positive weights with the displayed center as their mean.
    have moment : 203 * score (5, 24) c + 221 * score (13, 0) c + 60 * score (21, 20) c =
        484 * (19720 / 121 + (c.1 - 117 / 11)^2 + (c.2 - 138 / 11)^2) := by
      norm_num [score]
      ring
    rw [moment] at bound
    nlinarith only [bound, sq_nonneg (c.1 - 117 / 11), sq_nonneg (c.2 - 138 / 11)]

  let points18 : Finset (ℤ × ℤ) := {(0, 9), (0, 15), (1, 6), (1, 7), (3, 24), (5, 22), (6, 26), (8, 6), (11, 0), (15, 0), (15, 21), (17, 27), (18, 3), (23, 4), (23, 6), (25, 11), (25, 16), (26, 17)}

  have card18 : points18.card = 18 := by decide +kernel

  have distinct18 : DistinctDists points18 := distinct_of_count _ (by decide +kernel)

  have cover18 : (5002 / 25:ℝ) ∈ feasible points18 := by
    have certificate : ∀ p ∈ points18, (5 * p.1 - 64)^2 + (5 * p.2 - 69)^2 ≤ 5002 := by decide +kernel
    refine ⟨(64 / 5, 69 / 5), ?_⟩
    intro p hp
    have bound : (5 * (p.1:ℝ) - 64)^2 + (5 * (p.2:ℝ) - 69)^2 ≤ 5002 := by
      exact_mod_cast certificate p hp
    change ((p.1:ℝ) - 64 / 5)^2 + ((p.2:ℝ) - 69 / 5)^2 ≤ 5002 / 25
    nlinarith only [bound]

  have exact18 : encR2 points18 = 5002 / 25 := by
    apply le_antisymm (enc_le (Finset.card_pos.mp (by rw [card18]; decide)) cover18)
    apply enc_ge
    rintro r ⟨c, hc⟩
    have A := hc (1, 6) (by decide +kernel)
    have B := hc (3, 24) (by decide +kernel)
    have C := hc (23, 4) (by decide +kernel)
    have bound : 5 * score (1, 6) c + 122 * score (3, 24) c + 123 * score (23, 4) c ≤ 250 * r := by
      linarith only [A, B, C]
    -- The boundary points have positive weights with the displayed center as their mean.
    have moment : 5 * score (1, 6) c + 122 * score (3, 24) c + 123 * score (23, 4) c =
        250 * (5002 / 25 + (c.1 - 64 / 5)^2 + (c.2 - 69 / 5)^2) := by
      norm_num [score]
      ring
    rw [moment] at bound
    nlinarith only [bound, sq_nonneg (c.1 - 64 / 5), sq_nonneg (c.2 - 69 / 5)]
  exact ⟨⟨points17, card17, distinct17, exact17⟩, ⟨points18, card18, distinct18, exact18⟩⟩

private theorem stop_at_edge {α : Type} (S : Finset α) (u v : α → ℝ)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hz : ∀ i ∈ S, u i = 0 → 0 ≤ v i) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ i ∈ S, 0 ≤ (1-t)*u i+t*v i) ∧
        (t = 1 ∨ ∃ i ∈ S, 0 < u i ∧ (1-t)*u i+t*v i = 0) := by
  classical
  by_cases h : ∀ i ∈ S, 0 ≤ v i
  · exact ⟨1,by norm_num,le_rfl,by simpa using h,Or.inl rfl⟩
  push Not at h
  obtain ⟨i,hi,lt⟩ := h
  let T := S.filter fun j => v j < 0
  let f := fun j => u j / (u j - v j)
  have ex : T.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,lt⟩⟩
  obtain ⟨j,hj,mn⟩ := Finset.exists_min_image T f ex
  have data (k) (hk : k ∈ T) : 0 < u k ∧ 0 < u k - v k ∧ f k ≤ 1 := by
    obtain ⟨hs,hv⟩ := Finset.mem_filter.mp hk
    have ub := (hu k hs).lt_of_ne (fun eq => hv.not_ge (hz k hs eq.symm))
    have den : 0 < u k - v k := by linarith
    exact ⟨ub,den,(div_le_iff₀ den).mpr (by linarith)⟩
  obtain ⟨a,b,c⟩ := data j hj
  refine ⟨f j,div_nonneg a.le b.le,c,?_,Or.inr ⟨j,(Finset.mem_filter.mp hj).1,a,?_⟩⟩
  · intro k hk
    by_cases nn : 0 ≤ v k
    · exact add_nonneg (mul_nonneg (by linarith) (hu k hk)) (mul_nonneg (div_nonneg a.le b.le) nn)
    have hkt : k ∈ T := Finset.mem_filter.mpr ⟨hk,lt_of_not_ge nn⟩
    have l := (le_div_iff₀ (data k hkt).2.1).mp (mn k hkt)
    linarith
  · have eq : f j * (u j-v j) = u j := div_mul_cancel₀ _ b.ne'
    linarith

set_option maxHeartbeats 1300000 in
private theorem disk_frame (S : Finset (ℤ × ℤ)) (zero : (0,0) ∈ S)
    (many : 3 ≤ S.card) (x y : ℝ)
    (ok : ∀ p ∈ S, ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2 ≤ x^2+y^2) :
    ∃ q ∈ S, q ≠ (0,0) ∧ ∃ a b : ℝ, a^2+b^2 ≤ x^2+y^2 ∧
      (∀ p ∈ S, ((p.1:ℝ)-a)^2+((p.2:ℝ)-b)^2 ≤ a^2+b^2) ∧
      2*a*q.1 + 2*b*q.2 = (q.1:ℝ)^2 + (q.2:ℝ)^2 ∧
      ((2*a = q.1 ∧ 2*b = q.2) ∨ ∃ r ∈ S, r ≠ (0,0) ∧ r ≠ q ∧
        2*a*r.1 + 2*b*r.2 = (r.1:ℝ)^2 + (r.2:ℝ)^2) := by
  let g := fun (a b : ℝ) (p : ℤ × ℤ) => 2*a*p.1+2*b*p.2-(p.1:ℝ)^2-(p.2:ℝ)^2
  have good (p) (hp : p ∈ S) : 0 ≤ g x y p := by
    dsimp [g]
    linarith [ok p hp]
  have right (a b : ℝ) (p : ℤ × ℤ) (hp : 0 ≤ g a b p) :
      ((p.1:ℝ)-a)^2+((p.2:ℝ)-b)^2 ≤ a^2+b^2 := by
    dsimp [g] at hp
    linarith
  have two : ∃ q ∈ S, q ≠ (0,0) ∧ ∃ a b : ℝ, a^2+b^2 ≤ x^2+y^2 ∧
      (∀ p ∈ S, 0 ≤ g a b p) ∧ g a b q = 0 := by
    by_cases already : ∃ q ∈ S, q ≠ (0,0) ∧ g x y q = 0
    · obtain ⟨q,hq,nq,e⟩ := already
      exact ⟨q,hq,nq,x,y,le_rfl,good,e⟩
    have unique (p) (hp : p ∈ S) (e : g x y p = 0) : p = (0,0) :=
      Classical.byContradiction fun ne => already ⟨p,hp,ne,e⟩
    obtain ⟨t,ta,tb,ht,final⟩ := stop_at_edge S (g x y) (g 0 0) good (by
      intro p hp e
      rw [unique p hp e]
      simp [g])
    let a := (1-t)*x
    let b := (1-t)*y
    have eq (p) : g a b p = (1-t)*g x y p+t*g 0 0 p := by dsimp [a,b,g]; ring
    rcases final with h|⟨q,hq,hpos,e⟩
    · have sub : S ⊆ {(0,0)} := by
        intro p hp
        have hh := ht p hp
        rw [h] at hh
        simp only [g,sub_self,zero_mul,one_mul,mul_zero,zero_add] at hh
        have u : (p.1:ℝ) = 0 := by nlinarith [sq_nonneg (p.2:ℝ)]
        have v : (p.2:ℝ) = 0 := by nlinarith [sq_nonneg (p.1:ℝ)]
        exact Finset.mem_singleton.mpr (Prod.ext (by exact_mod_cast u) (by exact_mod_cast v))
      have := Finset.card_le_card sub
      simp only [Finset.card_singleton] at this
      omega
    · refine ⟨q,hq,?_,a,b,?_,fun p hp => by rw [eq]; exact ht p hp,(eq q).trans e⟩
      · rintro rfl
        simp [g] at hpos
      · have e' : a^2+b^2 = (1-t)^2*(x^2+y^2) := by dsimp [a,b]; ring
        rw [e']
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
  obtain ⟨q,hq,nq,a,b,rr,good',edge⟩ := two
  have contact (s t : ℝ) (p : ℤ × ℤ) (h : g s t p = 0) :
      2*s*p.1+2*t*p.2=(p.1:ℝ)^2+(p.2:ℝ)^2 := by dsimp [g] at h; linarith
  refine ⟨q,hq,nq,?_⟩
  by_cases more : ∃ r ∈ S, r ≠ (0,0) ∧ r ≠ q ∧ g a b r = 0
  · obtain ⟨r,hr,nr,neq,e⟩ := more
    exact ⟨a,b,rr,fun p hp => right _ _ p (good' p hp),contact a b q edge,
      Or.inr ⟨r,hr,nr,neq,contact a b r e⟩⟩
  let u := (q.1:ℝ)/2
  let v := (q.2:ℝ)/2
  have mid : g u v q = 0 := by dsimp [g,u,v]; ring
  obtain ⟨t,ta,tb,ht,final⟩ := stop_at_edge S (g a b) (g u v) good' (by
    intro p hp e
    by_cases h : p = q
    · rw [h,mid]
    have z : p = (0,0) := Classical.byContradiction fun ne => more ⟨p,hp,ne,h,e⟩
    rw [z]
    simp [g])
  let A := (1-t)*a+t*u
  let B := (1-t)*b+t*v
  have eq (p) : g A B p = (1-t)*g a b p+t*g u v p := by dsimp [g,A,B]; ring
  refine ⟨A,B,le_trans ?_ rr,fun p hp => right _ _ p (by rw [eq]; exact ht p hp),
    contact _ _ q (by rw [eq,edge,mid]; ring),?_⟩
  · have bound : u^2+v^2 ≤ a^2+b^2 := by
      dsimp [u,v]
      linarith [contact a b q edge,sq_nonneg (2*a-q.1),sq_nonneg (2*b-q.2)]
    dsimp [A,B]
    have hh := mul_nonneg (mul_nonneg ta (sub_nonneg.mpr tb))
      (add_nonneg (sq_nonneg (a-u)) (sq_nonneg (b-v)))
    linarith [mul_nonneg ta (sub_nonneg.mpr bound)]
  · rcases final with h|⟨r,hr,hpos,e⟩
    · left
      simp [A,B,u,v,h]
      constructor <;> ring
    · refine Or.inr ⟨r,hr,?_,?_,contact _ _ r ((eq r).trans e)⟩
      · rintro rfl
        simp [g] at hpos
      · rintro rfl
        linarith

set_option maxHeartbeats 1300000 in
private theorem rational_frame (q : ℤ × ℤ) (nq : q ≠ (0,0)) (a b : ℝ)
    (cq : 2*a*q.1+2*b*q.2=(q.1:ℝ)^2+(q.2:ℝ)^2)
    (S : Finset (ℤ × ℤ)) (zero : (0,0) ∈ S)
    (alt : (2*a = q.1 ∧ 2*b = q.2) ∨ ∃ r ∈ S, r ≠ (0,0) ∧ r ≠ q ∧
        2*a*r.1 + 2*b*r.2 = (r.1:ℝ)^2 + (r.2:ℝ)^2) :
    ∃ r ∈ S,
      let A := q.1^2+q.2^2
      let B := r.1^2+r.2^2
      let d := if r = (0,0) then 2 else 2*(q.1*r.2-q.2*r.1)
      let u := if r = (0,0) then q.1 else A*r.2-B*q.2
      let v := if r = (0,0) then q.2 else B*q.1-A*r.1
      d ≠ 0 ∧ (d:ℝ)*a = u ∧ (d:ℝ)*b = v := by
  rcases alt with ⟨eq1,eq2⟩|⟨r,hr,nr,neq,cr⟩
  · exact ⟨(0,0),zero,by norm_num; exact ⟨eq1,eq2⟩⟩
  refine ⟨r,hr,?_⟩
  simp only [if_neg nr,Int.cast_mul,Int.cast_ofNat,Int.cast_sub,Int.cast_add,Int.cast_pow]
  let d : ℤ := 2*(q.1*r.2-q.2*r.1)
  let u := (q.1^2+q.2^2)*r.2-(r.1^2+r.2^2)*q.2
  let v := (r.1^2+r.2^2)*q.1-(q.1^2+q.2^2)*r.1
  have x : (d:ℝ)*a = u := by
    unfold d u
    push_cast
    linear_combination (r.2:ℝ)*cq - (q.2:ℝ)*cr
  have y : (d:ℝ)*b = v := by
    unfold d v
    push_cast
    linear_combination (q.1:ℝ)*cr - (r.1:ℝ)*cq
  refine ⟨?_,by simpa [d,u] using x,by simpa [d,v] using y⟩
  change d ≠ 0
  intro e
  rw [e,Int.cast_zero,zero_mul] at x y
  have ux : u = 0 := by exact_mod_cast x.symm
  have vy : v = 0 := by exact_mod_cast y.symm
  have h : u^2+v^2 = (q.1^2+q.2^2)*(r.1^2+r.2^2)*((r.1-q.1)^2+(r.2-q.2)^2) := by
    unfold u v
    ring
  have pos (i j : ℤ) (nz : i ≠ 0 ∨ j ≠ 0) : 0 < i^2+j^2 := by
    rcases nz with h|h <;> positivity
  have hq := pos q.1 q.2 (by by_contra! h; exact nq (Prod.ext h.1 h.2))
  have hr' := pos r.1 r.2 (by by_contra! h; exact nr (Prod.ext h.1 h.2))
  have ht := pos (r.1-q.1) (r.2-q.2) (by
    by_contra! h
    exact neq (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2)))
  rw [ux,vy] at h
  have := mul_pos (mul_pos hq hr') ht
  norm_num at h
  omega

private theorem coordinate_cap (k : ℤ) (k0 : 0 ≤ k) (c x y : ℝ) (X Y : ℤ)
    (R : ℝ) (cap : 4 * R ≤ ((k:ℝ) + 1)^2)
    (hX : ((X:ℝ) - c)^2 + x^2 < R) (hY : ((Y:ℝ) - c)^2 + y^2 < R) : X - Y ≤ k := by
  by_contra! h
  have diff : (k:ℝ) + 1 ≤ X - Y := by exact_mod_cast (show k + 1 ≤ X - Y by omega)
  have kp : (0:ℝ) ≤ (k:ℝ) + 1 := by exact_mod_cast (show 0 ≤ k + 1 by omega)
  have ds := sq_le_sq' (by linarith : -((X:ℝ) - Y) ≤ (k:ℝ) + 1) diff
  nlinarith only [ds, hX, hY, cap, sq_nonneg ((X:ℝ) + Y - 2 * c), sq_nonneg x, sq_nonneg y]

/- A set of n points needs n(n−1)/2 distinct labels. Bit t of the
table records whether 1 ≤ t < 424 is a sum of two squares. Only coverage
and the two counts are needed, all checked below in the kernel. -/
set_option maxHeartbeats 2400000 in
private theorem wide (S : Finset (ℤ × ℤ)) (d : DistinctDists S)
    (m : ℕ) (hm : (S.card = 17 ∧ m = 370) ∨ (S.card = 18 ∧ m = 424)) :
    ∃ p ∈ S, ∃ q ∈ S, (m:ℤ) ≤ sqDist p q := by
  let mask : ℕ := 5588699230161581868893824858751978324197524701537490383498069699795949567740698533492469055978103130403143330243575575418971958
  have tab : ((List.range 21).all fun i => (List.range 21).all fun j =>
     decide (i*i + j*j = 0 ∨ 424 ≤ i*i+j*j) || mask.testBit (i*i+j*j)) = true := by
    unfold mask
    decide +kernel
  have a : ((List.range 370).filter mask.testBit).length = 135 := by unfold mask; decide +kernel
  have b : ((List.range 424).filter mask.testBit).length = 152 := by unfold mask; decide +kernel
  let L := (List.range m).filter mask.testBit
  have cap : 2*L.length < S.card*S.card-S.card := by
    dsimp [L]
    rcases hm with ⟨h,rfl⟩|⟨h,rfl⟩
    · rw [h,a]; decide
    · rw [h,b]; decide
  by_contra! h
  let norm (p q : ℤ × ℤ) := (sqDist p q).toNat
  have pos (p q) : 0 ≤ sqDist p q := by unfold sqDist; positivity
  have cover (p q) (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) : norm p q ∈ L := by
    have t : norm p q < m := by unfold norm; have := h p hp q hq; have := pos p q; omega
    let i := (p.1-q.1).natAbs
    let j := (p.2-q.2).natAbs
    have eq : norm p q = i*i+j*j := by
      have e : (norm p q : ℤ) = sqDist p q := Int.toNat_of_nonneg (pos p q)
      zify
      rw [e]
      simp only [sqDist,i,j,Int.natCast_natAbs,← sq, sq_abs]
    have hb : i*i+j*j < 424 := by omega
    have hi : i < 21 := by nlinarith
    have hj : j < 21 := by nlinarith
    have hn : i*i+j*j ≠ 0 := by
      intro hx
      have ii : i = 0 := by nlinarith
      have jj : j = 0 := by nlinarith
      exact ne (Prod.ext (by dsimp [i] at ii; omega) (by dsimp [j] at jj; omega))
    have top := List.all_eq_true.mp (List.all_eq_true.mp tab i (List.mem_range.mpr hi))
      j (List.mem_range.mpr hj)
    refine List.mem_filter.mpr ⟨List.mem_range.mpr t,?_⟩
    rw [eq]
    have hf : decide (i*i+j*j = 0 ∨ 424 ≤ i*i+j*j) = false := by
      exact decide_eq_false (fun bad => bad.elim hn (not_le.mpr hb))
    rw [hf] at top
    exact top
  let tag (p q : ℤ × ℤ) := decide (p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2)
  let f (z : (ℤ × ℤ) × (ℤ × ℤ)) := (tag z.1 z.2, norm z.1 z.2)
  have size : S.offDiag.card ≤ ((Finset.univ : Finset Bool) ×ˢ L.toFinset).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨p,q⟩ hz
      obtain ⟨hp,hq,hn⟩ := Finset.mem_offDiag.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,List.mem_toFinset.mpr (cover p q hp hq hn)⟩
    · rintro ⟨p,q⟩ hz ⟨u,v⟩ hw eq
      obtain ⟨hp,hq,hn⟩ := Finset.mem_offDiag.mp hz
      obtain ⟨hu,hv,hm'⟩ := Finset.mem_offDiag.mp hw
      have leq : (sqDist p q).toNat = (sqDist u v).toNat := congrArg Prod.snd eq
      have same : sqDist p q = sqDist u v := by have := pos p q; have := pos u v; omega
      have teq : tag p q = tag u v := congrArg Prod.fst eq
      rcases d p hp q hq u hu v hv hn hm' same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · rw [Bool.eq_iff_iff] at teq
        simp only [tag,decide_eq_true_eq] at teq
        exfalso
        change p ≠ q at hn
        by_cases ord : p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2
        · have rev := teq.mp ord
          omega
        · have rev := mt teq.mpr ord
          exact hn (Prod.ext (by omega) (by omega))
  rw [Finset.offDiag_card,Finset.card_product,Finset.card_univ,Fintype.card_bool] at size
  have := L.toFinset_card_le
  omega

set_option maxHeartbeats 2800000 in
private theorem minimum_criterion (k L N : ℤ) (n m : ℕ) (bounds : (n = 17 ∧ m = 370) ∨ (n = 18 ∧ m = 424)) (n3 : 3 ≤ n)
    (hn : 0 < N) (k0 : 0 ≤ k) (cap : 4 * ((L:ℝ) / N) ≤ ((k:ℝ) + 1)^2)
    (known : ∃ S : Finset (ℤ × ℤ), S.card = n ∧ DistinctDists S ∧ encR2 S = (L:ℝ) / N)
    (ex : ∀ q ∈ (Finset.Icc (-(k:ℤ)) k ×ˢ Finset.Icc (-(k:ℤ)) k), q ≠ (0,0) →
  ∀ r ∈ (Finset.Icc (-(k:ℤ)) k ×ˢ Finset.Icc (-(k:ℤ)) k),
    let A := q.1^2+q.2^2
    let B := r.1^2+r.2^2
    let d := if r = (0,0) then 2 else 2*(q.1*r.2-q.2*r.1)
    let u := if r = (0,0) then q.1 else A*r.2-B*q.2
    let v := if r = (0,0) then q.2 else B*q.1-A*r.1
    d ≠ 0 → (m:ℤ)*d^2 ≤ 4*(u^2+v^2) → (u^2+v^2)*N < L*d^2 →
    ∀ T ∈ (((Finset.Icc (-(k:ℤ)) k ×ˢ Finset.Icc (-(k:ℤ)) k).filter fun z =>
      (d*z.1-u)^2+(d*z.2-v)^2 ≤ u^2+v^2).powersetCard n),
      (0,0) ∈ T → q ∈ T → r ∈ T → ¬ DistinctDists T) : minR2 n = (L:ℝ) / N := by
  let score (p : (ℤ × ℤ)) (c : ℝ × ℝ) : ℝ := (p.1 - c.1)^2 + (p.2 - c.2)^2
  let feasible (S : Finset (ℤ × ℤ)) : Set ℝ := {r | ∃ c, ∀ p ∈ S, score p c ≤ r}
  have feasible_some (S : Finset (ℤ × ℤ)) : (feasible S).Nonempty := (enclosure_facts S).1
  have enc_nonneg {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) : 0 ≤ encR2 S :=
    (enclosure_facts S).2.1 hS
  have enc_le {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) {r : ℝ} (h : r ∈ feasible S) :
      encR2 S ≤ r := (enclosure_facts S).2.2.1 r h hS

  have minimum_le {n : ℕ} (pos : 0 < n) {S : Finset (ℤ × ℤ)} (card : S.card = n)
      (dist : DistinctDists S) : minR2 n ≤ encR2 S := by
    apply csInf_le (s := {r : ℝ | ∃ T : Finset (ℤ × ℤ), T.card = n ∧ DistinctDists T ∧ encR2 T = r})
    · refine ⟨0, ?_⟩
      rintro x ⟨T, ht, _, rfl⟩
      exact enc_nonneg (Finset.card_pos.mp (ht ▸ pos))
    · exact ⟨S, card, dist, rfl⟩

  let Fits (S : Finset (ℤ × ℤ)) (R : ℝ) : Prop := ∃ c, ∀ p ∈ S, score p c < R

  have enc_lt_iff {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) (R : ℝ) :
      encR2 S < R ↔ Fits S R := by
    constructor
    · intro h
      obtain ⟨r, ⟨c, hc⟩, lt⟩ := exists_lt_of_csInf_lt (feasible_some S) h
      exact ⟨c, fun p hp => (hc p hp).trans_lt lt⟩
    · rintro ⟨c, hc⟩
      let D := S.image (fun p => score p c)
      have dn : D.Nonempty := hS.image _
      obtain ⟨p, hp, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem D dn)
      apply lt_of_le_of_lt (enc_le hS (r:=D.max' dn) ⟨c, fun q hq =>
        Finset.le_max' D _ (Finset.mem_image_of_mem _ hq)⟩)
      rw [←hmax]
      exact hc p hp

  let shift (u : (ℤ × ℤ)) : (ℤ × ℤ) ↪ (ℤ × ℤ) := ⟨fun p => (p.1 - u.1, p.2 - u.2), by
      intro p q h
      have h1 : p.1 - u.1 = q.1 - u.1 := congrArg Prod.fst h
      have h2 : p.2 - u.2 = q.2 - u.2 := congrArg Prod.snd h
      exact Prod.ext (by omega) (by omega)⟩

  have shift_apply (u p : (ℤ × ℤ)) : shift u p = (p.1 - u.1, p.2 - u.2) := rfl

  have shift_dist (u p q : (ℤ × ℤ)) : sqDist (shift u p) (shift u q) = sqDist p q := by
    simp only [shift_apply, sqDist]
    ring

  have shift_distinct {S : Finset (ℤ × ℤ)} (dist : DistinctDists S) (u : (ℤ × ℤ)) :
      DistinctDists (S.map (shift u)) := by
    rintro _ hp _ hq _ ha _ hb
    obtain ⟨p, origp, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨q, origq, rfl⟩ := Finset.mem_map.mp hq
    obtain ⟨a, origa, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b, origb, rfl⟩ := Finset.mem_map.mp hb
    rw [shift_dist, shift_dist]
    intro ne1 ne2 eqn
    rcases dist p origp q origq a origa b origb (fun h => ne1 (congrArg _ h)) (fun h => ne2 (congrArg _ h)) eqn with h | h
    · exact Or.inl ⟨congrArg _ h.1, congrArg _ h.2⟩
    · exact Or.inr ⟨congrArg _ h.1, congrArg _ h.2⟩

  obtain ⟨S0, h0, d0, e0⟩ := known
  have pos : 0 < n := by omega
  apply le_antisymm ((minimum_le pos h0 d0).trans e0.le)
  apply le_csInf (s:={r : ℝ | ∃ S : Finset (ℤ × ℤ), S.card = n ∧ DistinctDists S ∧ encR2 S = r})
    ⟨encR2 S0, S0, h0, d0, rfl⟩
  rintro t ⟨S, card, dist, rfl⟩
  by_contra! lt
  have nonempty : S.Nonempty := Finset.card_pos.mp (card ▸ pos)
  obtain ⟨c,hc⟩ := (enc_lt_iff nonempty _).mp lt
  obtain ⟨p,hp,far⟩ := Finset.exists_max_image S (fun p => score p c) nonempty
  let T := S.map (shift p)
  let x := c.1-p.1
  let y := c.2-p.2
  have zero : ((0:ℤ),(0:ℤ)) ∈ T := Finset.mem_map.mpr ⟨p,hp,by simp [shift_apply]⟩
  have ct : T.card = n := (Finset.card_map _).trans card
  have lim : x^2+y^2 < (L:ℝ)/N := by
    have e : x^2+y^2 = score p c := by dsimp [x,y,score]; ring
    exact e.trans_lt (hc p hp)
  have old (z) (hz : z ∈ T) : ((z.1:ℝ)-x)^2+((z.2:ℝ)-y)^2 ≤ x^2+y^2 := by
    obtain ⟨z,origz,rfl⟩ := Finset.mem_map.mp hz
    have h := far z origz
    dsimp [score] at h
    simp only [shift_apply,Int.cast_sub,x,y]
    linarith
  let box := Finset.Icc (-k) k ×ˢ Finset.Icc (-k) k
  have sub (z) (hz : z ∈ T) : z ∈ box := by
    have hit := (old z hz).trans_lt lim
    have base := (old _ zero).trans_lt lim
    have hit' := hit
    have base' := base
    rw [add_comm] at hit' base'
    have xl := coordinate_cap k k0 x _ _ z.1 0 _ cap hit base
    have xr := coordinate_cap k k0 x _ _ 0 z.1 _ cap base hit
    have yl := coordinate_cap k k0 y _ _ z.2 0 _ cap hit' base'
    have yr := coordinate_cap k k0 y _ _ 0 z.2 _ cap base' hit'
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega),Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨q,hq,nq,a,b,rr,ok,cq,alt⟩ := disk_frame T zero (by omega) x y old
  obtain ⟨r,hr,hd,hu,hv⟩ := rational_frame q nq a b cq T zero alt
  let A := q.1^2+q.2^2
  let B := r.1^2+r.2^2
  let d := if r = (0,0) then 2 else 2*(q.1*r.2-q.2*r.1)
  let u := if r = (0,0) then q.1 else A*r.2-B*q.2
  let v := if r = (0,0) then q.2 else B*q.1-A*r.1
  change d ≠ 0 at hd
  change (d:ℝ)*a = u at hu
  change (d:ℝ)*b = v at hv
  have sc : (u^2+v^2)*N < L*d^2 := by
    have dn : (d:ℝ) ≠ 0 := by exact_mod_cast hd
    have nn : (0:ℝ) < N := by exact_mod_cast hn
    have small := (lt_div_iff₀ nn).mp (rr.trans_lt lim)
    have h : ((u:ℝ)^2+(v:ℝ)^2)*N < L*(d:ℝ)^2 := by
      rw [← hu,← hv]
      linarith only [mul_lt_mul_of_pos_right small (sq_pos_of_ne_zero dn)]
    exact_mod_cast h
  have inc : T ⊆ box.filter (fun z => (d*z.1-u)^2+(d*z.2-v)^2 ≤ u^2+v^2) := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨sub z hz,?_⟩
    have h : ((d:ℝ)*z.1-u)^2+((d:ℝ)*z.2-v)^2 ≤ (u:ℝ)^2+(v:ℝ)^2 := by
      rw [← hu,← hv]
      linarith only [mul_le_mul_of_nonneg_left (ok z hz) (sq_nonneg (d:ℝ))]
    exact_mod_cast h
  have lo : (m:ℤ)*d^2 ≤ 4*(u^2+v^2) := by
    obtain ⟨i,hi,j,hj,dij⟩ := wide T (shift_distinct dist p) m (by rw [ct]; exact bounds)
    have si := (Finset.mem_filter.mp (inc hi)).2
    have sj := (Finset.mem_filter.mp (inc hj)).2
    unfold sqDist at dij
    linarith only [si,sj,mul_le_mul_of_nonneg_right dij (sq_nonneg d),
      sq_nonneg (d*i.1+d*j.1-2*u),sq_nonneg (d*i.2+d*j.2-2*v)]
  exact ex q (sub _ hq) nq r (sub _ hr) hd lo sc T
    (Finset.mem_powersetCard.mpr ⟨inc,ct⟩) zero hq hr (shift_distinct dist p)

def H1 : Prop :=
  ∀ q ∈ (Finset.Icc (-(25:ℤ)) 25 ×ˢ Finset.Icc (-(25:ℤ)) 25), q ≠ (0,0) →
  ∀ r ∈ (Finset.Icc (-(25:ℤ)) 25 ×ˢ Finset.Icc (-(25:ℤ)) 25),
    let A := q.1^2+q.2^2
    let B := r.1^2+r.2^2
    let d := if r = (0,0) then 2 else 2*(q.1*r.2-q.2*r.1)
    let u := if r = (0,0) then q.1 else A*r.2-B*q.2
    let v := if r = (0,0) then q.2 else B*q.1-A*r.1
    d ≠ 0 → 370*d^2 ≤ 4*(u^2+v^2) → (u^2+v^2)*121 < 19720*d^2 →
    ∀ T ∈ (((Finset.Icc (-(25:ℤ)) 25 ×ˢ Finset.Icc (-(25:ℤ)) 25).filter fun z =>
      (d*z.1-u)^2+(d*z.2-v)^2 ≤ u^2+v^2).powersetCard 17),
      (0,0) ∈ T → q ∈ T → r ∈ T → ¬ DistinctDists T

def H2 : Prop :=
  ∀ q ∈ (Finset.Icc (-(28:ℤ)) 28 ×ˢ Finset.Icc (-(28:ℤ)) 28), q ≠ (0,0) →
  ∀ r ∈ (Finset.Icc (-(28:ℤ)) 28 ×ˢ Finset.Icc (-(28:ℤ)) 28),
    let A := q.1^2+q.2^2
    let B := r.1^2+r.2^2
    let d := if r = (0,0) then 2 else 2*(q.1*r.2-q.2*r.1)
    let u := if r = (0,0) then q.1 else A*r.2-B*q.2
    let v := if r = (0,0) then q.2 else B*q.1-A*r.1
    d ≠ 0 → 424*d^2 ≤ 4*(u^2+v^2) → (u^2+v^2)*25 < 5002*d^2 →
    ∀ T ∈ (((Finset.Icc (-(28:ℤ)) 28 ×ˢ Finset.Icc (-(28:ℤ)) 28).filter fun z =>
      (d*z.1-u)^2+(d*z.2-v)^2 ≤ u^2+v^2).powersetCard 18),
      (0,0) ∈ T → q ∈ T → r ∈ T → ¬ DistinctDists T


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a193555.main := by
  intro h17 h18
  exact ⟨minimum_criterion 25 19720 121 17 370 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    published_disks.1 h17,
    minimum_criterion 28 5002 25 18 424 (by decide) (by decide) (by decide) (by decide) (by norm_num)
    published_disks.2 h18⟩

end OMA.R_oeis_a193555_R2


