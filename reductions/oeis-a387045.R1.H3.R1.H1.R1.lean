import OMAReductions.R_oeis_a387045_R1_H3_R1

-- Reduction oeis-a387045.R1.H3.R1.H1.R1 of step oeis-a387045.R1.H3.R1.H1
-- Credit: @Guria

namespace OMA.R_oeis_a387045_R1_H3_R1_H1_R1

open Finset

/-- A lower bound for the mean excess when the radius doubles. -/
def H1 : Prop :=
  let D (R : ℕ) (t : ℤ) : ℤ :=
    let b := 2*(R:ℤ)
    (((Icc (-b) b ×ˢ Icc (-b) b).filter fun p => p.1^2+p.2^2 < t*(R:ℤ)^2).card : ℤ)
  ∀ M : ℕ, ∃ N ≥ M, (∑ R ∈ Ico N (2*N), (6*(R.sqrt:ℤ) + 4)) <
    ∑ R ∈ Ico N (2*N), (D R 4 - 4*D R 1)

/-- An upper bound for the mean absolute difference between the two larger scales. -/
def H2 : Prop :=
  let D (R : ℕ) (t : ℤ) : ℤ :=
    let b := 2*(R:ℤ)
    (((Icc (-b) b ×ˢ Icc (-b) b).filter fun p => p.1^2+p.2^2 < t*(R:ℤ)^2).card : ℤ)
  ∃ M : ℕ, ∀ N ≥ M, (∑ R ∈ Ico N (2*N), |D R 4 - 2*D R 2|) ≤
    ∑ R ∈ Ico N (2*N), 6*(R.sqrt:ℤ)

lemma in_box {x y r : ℤ} (hr : 0 ≤ r) (h : x^2+y^2 < r^2) :
    (x,y) ∈ Icc (-r) r ×ˢ Icc (-r) r := by
  simp only [mem_product, mem_Icc]
  constructor <;> constructor <;> by_contra! h' <;>
    nlinarith [sq_nonneg x, sq_nonneg y]

lemma in_small {x y r i j : ℤ} (hr : 0 ≤ r) (hi : 0 ≤ i) (hi' : i ≤ 1)
    (hj : 0 ≤ j) (hj' : j ≤ 1) (h : (2*x-i)^2+(2*y-j)^2 < (2*r)^2) :
    (x,y) ∈ Icc (-(r+1)) (r+1+1) ×ˢ Icc (-(r+1)) (r+1+1) := by
  have t := in_box (by omega : 0 ≤ 2*r) h
  simp only [mem_product, mem_Icc] at t ⊢
  omega

lemma scale_split (r : ℤ) (hr : 0 ≤ r) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 1) :
    let S := Icc (-(r+1)) (r+1+1) ×ˢ Icc (-(r+1)) (r+1+1)
    let T := Icc (-(2*r)) (2*r) ×ˢ Icc (-(2*r)) (2*r)
    let B := T.filter fun p => p.1^2+p.2^2 < 2*r^2
    (S.filter fun p => (2*p.1-i)^2+(2*p.2-i)^2 < (2*r)^2).card =
      (B.filter fun p => (p.1+p.2)%2 = i).card := by
  intro S T B
  apply card_bij (fun p _ => (p.1+p.2-i,p.1-p.2))
  · rintro ⟨x,y⟩ h
    have hh := (mem_filter.mp h).2
    change (2*x-i)^2+(2*y-i)^2 < (2*r)^2 at hh
    have he : (x+y-i)^2+(x-y)^2 < 2*r^2 := by nlinarith
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨in_box (by omega : 0 ≤ 2*r)
      (by nlinarith [sq_nonneg r] : (x+y-i)^2+(x-y)^2 < (2*r)^2), he⟩, by
      change ((x+y-i)+(x-y))%2 = i
      omega⟩
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ eq
    simp only [Prod.mk.injEq] at eq ⊢
    omega
  · rintro ⟨x,y⟩ h
    simp only [B, mem_filter] at h
    let a := (x+y+i)/2
    let b := (x-y+i)/2
    have ha : 2*a-i = x+y := by dsimp [a]; omega
    have hb : 2*b-i = x-y := by dsimp [b]; omega
    have he : (2*a-i)^2+(2*b-i)^2 < (2*r)^2 := by rw [ha,hb]; nlinarith [h.1.2]
    exact ⟨(a,b), mem_filter.mpr ⟨in_small hr hi hi' hi hi' he, he⟩,
      Prod.ext (show a+b-i=x by omega) (show a-b=y by omega)⟩

set_option maxHeartbeats 600000 in
lemma mid_split (r : ℤ) (hr : 0 ≤ r) :
    let S := Icc (-(r+1)) (r+1+1) ×ˢ Icc (-(r+1)) (r+1+1)
    let T := Icc (-(2*r)) (2*r) ×ˢ Icc (-(2*r)) (2*r)
    let B := T.filter fun p => p.1^2+p.2^2 < 2*r^2
    let C := T.filter fun p => p.1^2+p.2^2 < (2*r)^2
    let E := S.filter fun p => (2*p.1-1)^2+(2*p.2-0)^2 < (2*r)^2
    B.card + 2*E.card = C.card := by
  intro S T B C E
  let P (p : ℤ × ℤ) := (p.1+p.2)%2 = 0
  let Q (p : ℤ × ℤ) := p.1%2 = 1
  let O := C.filter fun p => ¬ P p
  have eb : B.card = (C.filter P).card := by
    apply card_bij (fun p _ => (p.1+p.2,p.1-p.2))
    · rintro ⟨x,y⟩ h
      have hh := (mem_filter.mp h).2
      change x^2+y^2 < 2*r^2 at hh
      have h' : (x+y)^2+(x-y)^2 < (2*r)^2 := by nlinarith
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨in_box (by omega) h', h'⟩, by
        change ((x+y)+(x-y))%2 = 0
        omega⟩
    · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      omega
    · rintro ⟨x,y⟩ h
      simp only [C, mem_filter, P] at h
      let a := (x+y)/2
      let b := (x-y)/2
      have ha : 2*a = x+y := by dsimp [a]; omega
      have hb : 2*b = x-y := by dsimp [b]; omega
      have he : a^2+b^2 < 2*r^2 := by
        have hsum : (2*a)^2+(2*b)^2 < 2*(2*r)^2 := by rw [ha,hb]; nlinarith [h.1.2]
        nlinarith
      exact ⟨(a,b), mem_filter.mpr ⟨in_box (by omega : 0 ≤ 2*r)
        (by nlinarith [sq_nonneg r] : a^2+b^2 < (2*r)^2),he⟩,
          Prod.ext (show a+b=x by omega) (show a-b=y by omega)⟩
  have eo : E.card = (O.filter Q).card := by
    apply card_bij (fun p _ => (2*p.1-1,2*p.2-0))
    · rintro ⟨x,y⟩ h
      have hh := (mem_filter.mp h).2
      change (2*x-1)^2+(2*y-0)^2 < (2*r)^2 at hh
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨in_box (by omega) hh,hh⟩,
        by dsimp [P]; omega⟩, by dsimp [Q]; omega⟩
    · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      omega
    · rintro ⟨x,y⟩ h
      simp only [O,C,mem_filter,P,Q] at h
      let a := (x+1)/2
      let b := y/2
      have ha : 2*a-1 = x := by dsimp [a]; omega
      have hb : 2*b-0 = y := by dsimp [b]; omega
      have he : (2*a-1)^2+(2*b-0)^2 < (2*r)^2 := by rw [ha,hb]; exact h.1.1.2
      exact ⟨(a,b),mem_filter.mpr ⟨in_small hr (by decide) (by decide)
        (by decide) (by decide) he,he⟩, Prod.ext ha hb⟩
  have swap : (O.filter Q).card = (O.filter fun p => ¬ Q p).card := by
    apply card_bij (fun p _ => (p.2,p.1))
    · rintro ⟨x,y⟩ h
      simp only [O,C,T,mem_filter,mem_product,mem_Icc,P,Q] at h ⊢
      rw [add_comm (y^2) (x^2)]
      omega
    · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      exact e.symm
    · rintro ⟨x,y⟩ h
      refine ⟨(y,x), ?_, rfl⟩
      simp only [O,C,T,mem_filter,mem_product,mem_Icc,P,Q] at h ⊢
      rw [add_comm (y^2) (x^2)]
      omega
  have hO := card_filter_add_card_filter_not (s := O) Q
  have hC := card_filter_add_card_filter_not (s := C) P
  change (C.filter P).card + O.card = C.card at hC
  omega

lemma origin_split (r : ℤ) (hr : 0 ≤ r) :
    let S := Icc (-(r+1)) (r+1+1) ×ˢ Icc (-(r+1)) (r+1+1)
    let T := Icc (-(2*r)) (2*r) ×ˢ Icc (-(2*r)) (2*r)
    let A := S.filter fun p => (2*p.1-0)^2+(2*p.2-0)^2 < (2*r)^2
    let G := S.filter fun p => (2*p.1-1)^2+(2*p.2-1)^2 < (2*r)^2
    A = T.filter (fun p => p.1^2+p.2^2 < r^2) ∧
      A.card + G.card = (T.filter fun p => p.1^2+p.2^2 < 2*r^2).card := by
  intro S T A G
  constructor
  · ext ⟨x,y⟩
    simp only [A,mem_filter]
    constructor
    · rintro ⟨_,h⟩
      have hh : x^2+y^2 < r^2 := by nlinarith
      exact ⟨in_box (by omega : 0 ≤ 2*r)
        (by nlinarith [sq_nonneg r] : x^2+y^2 < (2*r)^2),hh⟩
    · rintro ⟨_,h⟩
      have hh : (2*x-0)^2+(2*y-0)^2 < (2*r)^2 := by nlinarith
      exact ⟨in_small hr (by decide) (by decide) (by decide) (by decide) hh,hh⟩
  · let B := T.filter fun p => p.1^2+p.2^2 < 2*r^2
    let P (p : ℤ × ℤ) := (p.1+p.2)%2 = 0
    have e : (B.filter fun p => (p.1+p.2)%2 = 1) = B.filter fun p => ¬ P p := by
      ext p
      simp only [mem_filter, P]
      exact and_congr_right fun _ => by omega
    have h0 : A.card = (B.filter P).card := scale_split r hr 0 (by decide) (by decide)
    have h1 : G.card = (B.filter fun p => (p.1+p.2)%2 = 1).card :=
      scale_split r hr 1 (by decide) (by decide)
    rw [h0,h1,e]
    exact card_filter_add_card_filter_not P

lemma origin_bounds (R : ℕ) (hR : 0 < R) :
    let r : ℤ := R
    let S := Icc (-(r+1)) (r+1+1) ×ˢ Icc (-(r+1)) (r+1+1)
    let A := S.filter fun p => (2*p.1-0)^2+(2*p.2-0)^2 < (2*r)^2
    let F := S.filter fun p => (2*p.1-0)^2+(2*p.2-0)^2 ≤ (2*r)^2
    R ≤ A.card ∧ A.card+2 ≤ F.card := by
  intro r S A F
  have hr : 0 < r := by dsimp [r]; exact_mod_cast hR
  constructor
  · rw [← card_range R]
    apply card_le_card_of_injOn (fun i : ℕ => ((i:ℤ), (0:ℤ)))
    · intro i hi
      have hi' : (i:ℤ) < r := by dsimp [r]; exact_mod_cast mem_range.mp hi
      have h : (2*(i:ℤ)-0)^2+(2*(0:ℤ)-0)^2 < (2*r)^2 := by nlinarith
      exact mem_filter.mpr ⟨in_small hr.le (by decide) (by decide)
        (by decide) (by decide) h,h⟩
    · intro i _ j _ e
      simpa using e
  · have h₁ : (r,0) ∉ A := by simp [A]
    have h₂ : (-r,0) ∉ insert (r,0) A := by
      simp only [mem_insert,Prod.mk.injEq,A,mem_filter]
      rintro (⟨h,_⟩ | ⟨_,h⟩) <;> nlinarith
    have sub : insert (-r,0) (insert (r,0) A) ⊆ F := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · simp only [F,S,mem_filter,mem_product,mem_Icc]
        exact ⟨by omega,by nlinarith⟩
      rcases mem_insert.mp hp with rfl | hp
      · simp only [F,S,mem_filter,mem_product,mem_Icc]
        exact ⟨by omega,by nlinarith⟩
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.le⟩
    have e := card_le_card sub
    rw [card_insert_of_notMem h₂, card_insert_of_notMem h₁] at e
    exact e

/- The diagonal count G is B - A and the edge count E is (C - B) / 2.
Then 2 min (G - A) (2 (E - A)) = C - 4A - |C - 2B|. -/
set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_oeis_a387045_R1_H3_R1.H1 := by
  intro lower upper
  let D (R : ℕ) (t : ℤ) : ℤ :=
    let b := 2*(R:ℤ)
    (((Icc (-b) b ×ˢ Icc (-b) b).filter fun p => p.1^2+p.2^2 < t*(R:ℤ)^2).card : ℤ)
  obtain ⟨M, hM⟩ := upper
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨N, hN, h⟩ := lower (M+K+1)
  have pick : (∑ R ∈ Ico N (2*N), (|D R 4 - 2*D R 2| + 4)) <
      ∑ R ∈ Ico N (2*N), (D R 4 - 4*D R 1) := by
    rw [sum_add_distrib]
    rw [sum_add_distrib] at h
    exact lt_of_le_of_lt (add_le_add (hM N (by omega)) le_rfl) h
  obtain ⟨R, hR, gap⟩ := exists_lt_of_sum_lt pick
  have hn := (mem_Ico.mp hR).1
  have hp : 0 < R := by omega
  let r : ℤ := R
  let S := Icc (-(r+1)) (r+1+1) ×ˢ Icc (-(r+1)) (r+1+1)
  let A := S.filter fun p => (2*p.1-0)^2+(2*p.2-0)^2 < (2*r)^2
  let F := S.filter fun p => (2*p.1-0)^2+(2*p.2-0)^2 ≤ (2*r)^2
  let E := S.filter fun p => (2*p.1-1)^2+(2*p.2-0)^2 < (2*r)^2
  let G := S.filter fun p => (2*p.1-1)^2+(2*p.2-1)^2 < (2*r)^2
  have hr : 0 ≤ r := Int.natCast_nonneg R
  have bounds : R ≤ A.card ∧ A.card + 2 ≤ F.card := origin_bounds R hp
  have a : D R 1 = A.card := by
    dsimp only [D]
    rw [one_mul]
    exact congrArg (fun X : Finset (ℤ × ℤ) => (X.card : ℤ)) (origin_split r hr).1.symm
  have b : D R 2 = (A.card:ℤ) + G.card := by
    rw [← Nat.cast_add]
    exact congrArg Nat.cast (origin_split r hr).2.symm
  have c : D R 4 = D R 2 + 2*(E.card:ℤ) := by
    dsimp only [D]
    rw [show 4*(R:ℤ)^2 = (2*r)^2 by dsimp [r]; ring]
    exact_mod_cast (mid_split r hr).symm
  rw [c,b,a] at gap
  have l := le_abs_self ((A.card:ℤ) + G.card + 2*E.card - 2*(A.card+G.card:ℤ))
  have u := neg_le_abs ((A.card:ℤ) + G.card + 2*E.card - 2*(A.card+G.card:ℤ))
  refine ⟨A.card+1, ⟨R, hp, ?_⟩, by omega⟩
  change A.card < A.card+1 ∧ A.card+1 < F.card ∧ A.card+1 < E.card ∧ A.card+1 < G.card
  omega

end OMA.R_oeis_a387045_R1_H3_R1_H1_R1
