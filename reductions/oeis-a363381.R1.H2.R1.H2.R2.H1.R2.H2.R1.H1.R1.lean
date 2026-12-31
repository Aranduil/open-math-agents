import OMAReductions.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A363381
-- Uses countCopies and scanBoard from #414544.
namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1
open OMA.S_oeis_a363381 OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1 Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ P : Finset Cell, P.card = p → P ⊆ board p →
    ∀ a b c d : ℤ, a < b → c < d → Even (b-a) → Even (d-c) →
    b-a+(d-c)=(p:ℤ)-1 → b-a ≠ d-c →
    (∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d) →
    (a,c)∈P → (a,d)∈P → (b,c)∈P → (b,d)∈P →
    2*(∑ z ∈ P, z.1) = p*(a+b) → 2*(∑ z ∈ P, z.2) = p*(c+d) →
    P.image (fun z => z.1+z.2) = Icc (a+c) (b+d) →
    P.image (fun z => z.1-z.2) = Icc (a-d) (b-c) →
    4 ≤ b-a → 4 ≤ d-c →
    ∀ u w : ℤ, 1 ≤ u → 1 ≤ w → 8*u ≤ (b-a)^2 → 8*w ≤ (d-c)^2 →
    (∑ z ∈ P, (z.1-(a+b)/2)^2) = 2*p*u →
    (∑ z ∈ P, (z.2-(c+d)/2)^2) = 2*p*w →
    24*(u+w)=(p:ℤ)^2-1 →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∃ i j k l : Fin p,
        (0,0) ∈ copy P (m i) (v i) ∧ ((p:ℤ)-1,0) ∈ copy P (m j) (v j) ∧
        (0,(p:ℤ)-1) ∈ copy P (m k) (v k) ∧ ((p:ℤ)-1,(p:ℤ)-1) ∈ copy P (m l) (v l) ∧
        (m i).swap=(m j).swap ∧ (m i).swap=(m k).swap ∧ (m i).swap=(m l).swap) →
      (∃ i, (m i).swap=false) → (∃ i, (m i).swap=true) →
      (∃ (A : ℤ) (q : Bool),
        ((u=1 ∧ A=(b-a)/2 ∧ q=false) ∨ (w=1 ∧ A=(d-c)/2 ∧ q=true)) ∧ A=2 ∧
        (A ≤ 15 ∧ |2*((univ.filter fun i => (m i).swap=q).card:ℤ)-p| * A*(2*A+1) ≤
          (p:ℤ)*(16-A)) ∧ p ≤ 11^(2*A).toNat * ((4*A+1).toNat^(2*A+1).toNat)^2) →
      ¬ (∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i))



def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ P : Finset Cell, P.card = p → P ⊆ board p →
    ∀ a b c d : ℤ, a < b → c < d → Even (b-a) → Even (d-c) →
    b-a+(d-c)=(p:ℤ)-1 → b-a ≠ d-c →
    (∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d) →
    (a,c)∈P → (a,d)∈P → (b,c)∈P → (b,d)∈P →
    2*(∑ z ∈ P, z.1) = p*(a+b) → 2*(∑ z ∈ P, z.2) = p*(c+d) →
    P.image (fun z => z.1+z.2) = Icc (a+c) (b+d) →
    P.image (fun z => z.1-z.2) = Icc (a-d) (b-c) →
    4 ≤ b-a → 4 ≤ d-c →
    ∀ u w : ℤ, 1 ≤ u → 1 ≤ w → 8*u ≤ (b-a)^2 → 8*w ≤ (d-c)^2 →
    (∑ z ∈ P, (z.1-(a+b)/2)^2) = 2*p*u →
    (∑ z ∈ P, (z.2-(c+d)/2)^2) = 2*p*w →
    24*(u+w)=(p:ℤ)^2-1 →
    ∀ (m : Fin p → Motion) (v : Fin p → Cell),
      (∀ i, copy P (m i) (v i) ⊆ board p) →
      (∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅) →
      (∃ i j k l : Fin p,
        (0,0) ∈ copy P (m i) (v i) ∧ ((p:ℤ)-1,0) ∈ copy P (m j) (v j) ∧
        (0,(p:ℤ)-1) ∈ copy P (m k) (v k) ∧ ((p:ℤ)-1,(p:ℤ)-1) ∈ copy P (m l) (v l) ∧
        (m i).swap=(m j).swap ∧ (m i).swap=(m k).swap ∧ (m i).swap=(m l).swap) →
      (∃ i, (m i).swap=false) → (∃ i, (m i).swap=true) →
      (∃ (A : ℤ) (q : Bool),
        ((u=1 ∧ A=(b-a)/2 ∧ q=false) ∨ (w=1 ∧ A=(d-c)/2 ∧ q=true)) ∧ 3 ≤ A ∧
        (A ≤ 15 ∧ |2*((univ.filter fun i => (m i).swap=q).card:ℤ)-p| * A*(2*A+1) ≤
          (p:ℤ)*(16-A)) ∧ p ≤ 11^(2*A).toNat * ((4*A+1).toNat^(2*A+1).toNat)^2) →
      ¬ (∀ x ∈ board p, ∃ i, x ∈ copy P (m i) (v i))



set_option maxHeartbeats 18000000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1.H1 := by
  /- Give each line of the square weight equal to its depth inside
  either of the two strips of thickness A. -/
  let wedge (A x : ℤ) : ℤ := max (A-x) 0
  let edge (p : ℕ) (A x : ℤ) : ℤ := wedge A x + wedge A ((p:ℤ)-1-x)

  have triSum (n : ℕ) (A : ℤ) :
      2*(∑ i ∈ range n, wedge A i) =
        max A 0*(max A 0+1) - max (A-n) 0*(max (A-n) 0+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih]
      unfold wedge
      push_cast
      by_cases e : A ≤ n
      · rw [max_eq_right (show A-n ≤ 0 by omega),
          max_eq_right (show A-(n+1) ≤ 0 by omega)]
        ring
      rw [max_eq_left (show 0 ≤ A-n by omega),
        max_eq_left (show 0 ≤ A-(n+1) by omega)]
      ring

  have edgeSum (p : ℕ) (A t : ℤ) (l : -A ≤ t) (r : t ≤ A) (h : 2*A ≤ p) :
      ∑ i ∈ range p, edge p A (i+t) = A*(A+1)+t^2 := by
    unfold edge
    rw [sum_add_distrib]
    have e : (∑ i ∈ range p, wedge A ((p:ℤ)-1-(i+t))) =
        ∑ i ∈ range p, wedge (A+t) i := by
      apply sum_bij' (fun i _ => p-1-i) (fun i _ => p-1-i)
      · intro i hi;rw [mem_range] at hi ⊢;omega
      · intro i hi;rw [mem_range] at hi ⊢;omega
      · intro i hi;rw [mem_range] at hi;omega
      · intro i hi;rw [mem_range] at hi;omega
      · intro i hi
        rw [mem_range] at hi
        unfold wedge
        congr 1
        omega
    rw [e]
    have u := triSum p (A-t)
    have v := triSum p (A+t)
    rw [max_eq_left (by omega : 0 ≤ A-t),max_eq_right (by omega : A-t-p ≤ 0)] at u
    rw [max_eq_left (by omega : 0 ≤ A+t),max_eq_right (by omega : A+t-p ≤ 0)] at v
    have f : (∑ i ∈ range p, wedge A (i+t)) = ∑ i ∈ range p, wedge (A-t) i := by
      refine sum_congr rfl fun i _ => ?_
      unfold wedge
      congr 1
      omega
    rw [f]
    linarith

  have midEdge (p : ℕ) (A x y z : ℤ) (h : y+z=2*x) :
      2*edge p A x ≤ edge p A y + edge p A z := by
    unfold edge wedge
    omega

  let Uniform (p : ℕ) (P : Finset Cell) (g : Cell → ℤ) : Prop :=
    ∀ f : ℤ → ℤ, ∑ z ∈ P, f (g z) = ∑ i ∈ range p, f i

  have uniform_of_interval {p : ℕ} {P : Finset Cell} (card : P.card=p)
      (g : Cell → ℤ) (a b : ℤ) (len : b-a=(p:ℤ)-1)
      (img : P.image g = Icc a b) :
      Uniform p P (fun z => g z-a) := by
    have inj : Set.InjOn g (↑P : Set Cell) := by
      rw [← card_image_iff,img,Int.card_Icc,card]
      omega
    intro f
    rw [← sum_image (f:=fun x => f (x-a)) inj,img]
    apply sum_bij' (fun x _ => (x-a).toNat) (fun i _ => (i:ℤ)+a)
    · intro i hi;rw [mem_Icc] at hi;rw [mem_range];omega
    · intro i hi;rw [mem_range] at hi;rw [mem_Icc];omega
    · intro i hi;rw [mem_Icc] at hi;omega
    · intro i hi;omega
    · intro i hi;rw [mem_Icc] at hi;congr 1;omega

  have revUniform {p : ℕ} {P : Finset Cell} {g : Cell → ℤ}
      (h : Uniform p P g) : Uniform p P (fun z => (p:ℤ)-1-g z) := by
    intro f
    rw [h (fun x => f ((p:ℤ)-1-x))]
    apply sum_bij' (fun i _ => p-1-i) (fun i _ => p-1-i)
    · intro i hi;rw [mem_range] at hi ⊢;omega
    · intro i hi;rw [mem_range] at hi ⊢;omega
    · intro i hi;rw [mem_range] at hi;omega
    · intro i hi;rw [mem_range] at hi;omega
    · intro i hi;rw [mem_range] at hi;congr 1;omega

  /- Average the two uniform diagonal projections. This bounds the
  contribution in the direction perpendicular to the small variance. -/
  have wideEdge {p : ℕ} {P : Finset Cell} {g h : Cell → ℤ}
      (u : Uniform p P g) (v : Uniform p P h) (A t : ℤ)
      (lt : -A ≤ t) (rt : t ≤ A) (ap : 2*A ≤ p)
      (y : Cell → ℤ) (mid : ∀ z : Cell, g z+h z+2*t=2*y z) :
      ∑ z ∈ P, edge p A (y z) ≤ A*(2*A+1) := by
    have m := sum_le_sum (s:=P) (fun z _ =>
      midEdge p A (y z) (g z+t) (h z+t) (by have := mid z;omega))
    conv_rhs at m => rw [sum_add_distrib]
    rw [← Finset.mul_sum,u (fun x => edge p A (x+t)),
      v (fun x => edge p A (x+t)),edgeSum p A t lt rt ap] at m
    nlinarith [mul_nonneg (sub_nonneg.mpr rt) (show 0 ≤ A+t by omega)]

  /- At most four copies can share any specified center on the same
  board axis when the half-span is greater than two. -/
  let cap (c x : ℤ) : ℤ := max (4-(x-c)^2) 0

  have capRange (p : ℕ) (c : ℤ) :
      ∑ i ∈ range p, cap c i ≤ 10 := by
    let mark := fun t : ℤ => fun i : ℕ => if (i:ℤ)=t then (1:ℤ) else 0
    have one (t : ℤ) : ∑ i ∈ range p, mark t i ≤ 1 := by
      calc
        _ ≤ ∑ i ∈ range p, if i=t.toNat then (1:ℤ) else 0 := by
          refine sum_le_sum fun i _ => ?_
          unfold mark
          split_ifs <;> omega
        _ ≤ 1 := by rw [sum_ite_eq'];split <;> omega
    have eq (i : ℕ) : cap c i = 3*mark (c-1) i+4*mark c i+3*mark (c+1) i := by
      unfold cap mark
      by_cases a : (i:ℤ)=c-1
      · rw [show (i:ℤ)-c = -1 by omega];split_ifs <;> norm_num <;> omega
      by_cases b : (i:ℤ)=c
      · rw [show (i:ℤ)-c = 0 by omega,if_neg a,if_pos b,if_neg (show (i:ℤ)≠c+1 by omega)];norm_num
      by_cases d : (i:ℤ)=c+1
      · rw [show (i:ℤ)-c = 1 by omega,if_neg a,if_neg b,if_pos d];norm_num
      have le : 4 ≤ ((i:ℤ)-c)^2 := by
        rcases (show (i:ℤ)-c ≤ -2 ∨ 2 ≤ (i:ℤ)-c by omega) with h|h <;> nlinarith
      rw [if_neg a,if_neg b,if_neg d,max_eq_right (by omega)]
      norm_num
    simp_rw [eq,sum_add_distrib,← Finset.mul_sum]
    linarith [one (c-1),one c,one (c+1)]

  have capLower {p : ℕ} {P : Finset Cell} (card : P.card=p)
      (x : Cell → ℤ) (s : ∑ z ∈ P, (x z)^2=2*p)
      (ext : ∃ z ∈ P, 2 < x z) (c : ℤ) (g : Cell → ℤ)
      (sh : ∀ z, g z = c+x z ∨ g z = c-x z) :
      2*(p:ℤ) < ∑ z ∈ P, cap c (g z) := by
    have q (z : Cell) : (g z-c)^2=(x z)^2 := by
      rcases sh z with e|e <;> rw [e] <;> ring
    have h : (∑ z ∈ P, (4-(x z)^2)) < ∑ z ∈ P, cap c (g z) := by
      apply sum_lt_sum
      · intro z _;unfold cap;rw [q];exact le_max_left _ _
      · obtain ⟨z,hz,b⟩ := ext
        refine ⟨z,hz,?_⟩
        unfold cap
        exact lt_of_lt_of_le (by nlinarith : 4-(x z)^2 < 0) (le_max_right _ _)
    rw [sum_sub_distrib,sum_const,card,nsmul_eq_mul,s] at h
    linarith

  have packing {p : ℕ} {P : Finset Cell} (card : P.card=p)
      (x : Cell → ℤ) (s : ∑ z ∈ P, (x z)^2=2*p)
      (ext : ∃ z ∈ P, 2 < x z) (c : ℤ)
      (g : Fin p → Cell → ℤ)
      (bd : (∑ i, ∑ z ∈ P, cap c (g i z)) ≤ (p:ℤ)*10)
      (F : Finset (Fin p)) (sh : ∀ i ∈ F, ∀ z, g i z = c+x z ∨ g i z = c-x z) :
      F.card ≤ 4 := by
    by_contra! h
    have lt : (∑ _i ∈ F, 2*(p:ℤ)) < ∑ i ∈ F, ∑ z ∈ P, cap c (g i z) := by
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < F.card by omega)
      exact sum_lt_sum (fun i hi => (capLower card x s ext c _ (sh i hi)).le)
        ⟨j,hj,capLower card x s ext c _ (sh j hj)⟩
    have le : (∑ i ∈ F, ∑ z ∈ P, cap c (g i z)) ≤ ∑ i, ∑ z ∈ P, cap c (g i z) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        sum_nonneg fun z _ => le_max_right _ _
    rw [sum_const,nsmul_eq_mul] at lt
    have e : 5 ≤ (F.card:ℤ) := by omega
    nlinarith

  /- The estimate at center distance zero uses the zero mean. For the
  remaining distances the sign can be chosen separately for each copy.
  All these estimates together cost precisely one second moment. -/
  let cost (d : ℕ) (x : ℤ) : ℤ :=
    2*wedge |x| d - if d=0 then |x| else 0

  have costNN (d : ℕ) (x : ℤ) : 0 ≤ cost d x := by
    unfold cost wedge
    have := abs_nonneg x
    split <;> omega

  have costSum (p : ℕ) (x : ℤ) (h : |x| ≤ p) :
      ∑ d ∈ range p, cost d x = x^2 := by
    have n := abs_nonneg x
    have t := triSum p |x|
    rw [max_eq_left n,max_eq_right (by omega : |x|-p ≤ 0)] at t
    by_cases z : p=0
    · have : x=0 := abs_eq_zero.mp (by omega)
      simp [this,z]
    unfold cost
    rw [sum_sub_distrib,← Finset.mul_sum,t,sum_ite_eq',if_pos (mem_range.mpr (by omega))]
    nlinarith [sq_abs x]

  have costBudget (p : ℕ) (P : Finset Cell) (x : Cell → ℤ)
      (s : ∑ z ∈ P, (x z)^2=2*p) (h : ∀ z ∈ P, |x z| ≤ (p:ℤ)) :
      (∑ d ∈ range p, ∑ z ∈ P, cost d (x z)) = 2*p := by
    rw [sum_comm,← s]
    exact sum_congr rfl fun z hz => costSum p (x z) (h z hz)

  have costTile {P : Finset Cell} {x : Cell → ℤ}
      (zero : ∑ z ∈ P, x z=0) (A : ℤ) (d : ℕ)
      (g : Cell → ℤ)
      (sh : (∀ z, g z = A+d+x z) ∨ (∀ z, g z = A+d-x z)) :
      2*(∑ z ∈ P, wedge A (g z)) ≤ ∑ z ∈ P, cost d (x z) := by
    rw [Finset.mul_sum]
    by_cases dd : d=0
    · subst d
      rcases sh with sh|sh
      · have t : (∑ z ∈ P, (2*wedge A (g z) + x z)) ≤ ∑ z ∈ P, cost 0 (x z) := by
          refine sum_le_sum fun z _ => ?_
          rw [sh]
          simp only [cost,wedge,if_true,Nat.cast_zero,abs_eq_max_neg]
          omega
        rwa [sum_add_distrib,zero,add_zero] at t
      · have t : (∑ z ∈ P, (2*wedge A (g z) - x z)) ≤ ∑ z ∈ P, cost 0 (x z) := by
          refine sum_le_sum fun z _ => ?_
          rw [sh]
          simp only [cost,wedge,if_true,Nat.cast_zero,abs_eq_max_neg]
          omega
        rwa [sum_sub_distrib,zero,sub_zero] at t
    refine sum_le_sum fun z _ => ?_
    simp only [cost,if_neg dd,wedge,abs_eq_max_neg]
    rcases sh with sh|sh <;> rw [sh] <;> omega
  have shortSum {p : ℕ} {P : Finset Cell} {x : Cell → ℤ}
      (zero : ∑ z ∈ P, x z=0) (A : ℤ) (hA : 0 ≤ A)
      (ext : ∃ z ∈ P, 2 < x z) (card : P.card=p)
      (s : ∑ z ∈ P, (x z)^2=2*p) (h : ∀ z ∈ P, |x z| ≤ (p:ℤ))
      (g : Fin p → Cell → ℤ)
      (bd : ∀ c, (∑ i, ∑ z ∈ P, cap c (g i z)) ≤ (p:ℤ)*10)
      (I : Finset (Fin p)) (cent : ∀ i ∈ I, ∃ c : ℤ, A ≤ c ∧ c < p ∧
        ((∀ z, g i z = c+x z) ∨ (∀ z, g i z = c-x z))) :
      (∑ i ∈ I, ∑ z ∈ P, wedge A (g i z)) ≤ 4*(p:ℤ) := by
    choose! c lo hi sign using cent
    let D (i : Fin p) := (c i-A).toNat
    have maps (i : Fin p) (hi' : i ∈ I) : D i ∈ range p := by
      have := hi i hi'
      have := lo i hi'
      unfold D
      rw [mem_range]
      omega
    let F (d : ℕ) := I.filter fun i => D i=d
    have shifts (d : ℕ) (i : Fin p) (hi' : i ∈ F d) :
        (∀ z, g i z = A+d+x z) ∨ (∀ z, g i z = A+d-x z) := by
      obtain ⟨mem,he⟩ := mem_filter.mp hi'
      have := lo i mem
      unfold D at he
      rw [show A+d=c i by omega]
      exact sign i mem
    have small (d : ℕ) : (F d).card ≤ 4 := by
      apply packing card x s ext (A+d) g (bd _) (F d)
      intro i hi' z
      exact (shifts d i hi').imp (· z) (· z)
    have block (d : ℕ) : 2*(∑ i ∈ F d, ∑ z ∈ P, wedge A (g i z)) ≤
        4*∑ z ∈ P, cost d (x z) := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _i ∈ F d, ∑ z ∈ P, cost d (x z) :=
          sum_le_sum fun i hi' => costTile zero A d (g i) (shifts d i hi')
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast small d)
            (sum_nonneg fun z _ => costNN _ _)
    have e := sum_le_sum (s:=range p) fun d _ => block d
    rw [← Finset.mul_sum,← Finset.mul_sum,costBudget p P x s h] at e
    unfold F at e
    rw [sum_fiberwise_of_maps_to maps] at e
    omega

  let Snug (p : ℕ) (A : ℤ) (x f : Cell → ℤ) : Prop :=
    ∃ c : ℤ, A ≤ c ∧ c+A < p ∧ ((∀ z, f z = c+x z) ∨ (∀ z, f z = c-x z))

  have reverseSnug {p : ℕ} {A : ℤ} {x f : Cell → ℤ} (h : Snug p A x f) :
      Snug p A x (fun z => (p:ℤ)-1-f z) := by
    obtain ⟨c,lo,hi,y⟩ := h
    refine ⟨(p:ℤ)-1-c,by omega,by omega,?_⟩
    rcases y with y|y
    · right;intro z;simp only [y];omega
    · left;intro z;simp only [y];omega

  have oppositeCap (p : ℕ) (f : Cell → ℤ) (ax : f=Prod.fst ∨ f=Prod.snd)
      (g : Fin p → Cell → ℤ) (P : Finset Cell)
      (scan : ∀ u : ℤ → ℤ, (∑ i, ∑ z ∈ P, u (g i z)) =
          ∑ z ∈ board p, u (f z)) (c : ℤ) :
      (∑ i, ∑ z ∈ P, cap c (g i z)) ≤ (p:ℤ)*10 := by
    rw [scan (cap c),scanBoard p f ax (cap c),nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (capRange p c) (by omega)

  have axisBound {p : ℕ} {P : Finset Cell} {x : Cell → ℤ}
      (zero : ∑ z ∈ P, x z=0) (A : ℤ) (hA : 0 ≤ A) (ap : 2*A ≤ p)
      (ext : ∃ z ∈ P, 2 < x z) (card : P.card=p)
      (s : ∑ z ∈ P, (x z)^2=2*p) (h : ∀ z ∈ P, |x z| ≤ (p:ℤ))
      (f : Cell → ℤ) (ax : f=Prod.fst ∨ f=Prod.snd) (g : Fin p → Cell → ℤ)
      (scan : ∀ u : ℤ → ℤ, (∑ i, ∑ z ∈ P, u (g i z)) =
          ∑ z ∈ board p, u (f z))
      (I : Finset (Fin p)) (sh : ∀ i ∈ I, Snug p A x (g i))
      (wide : ∀ i ∈ Iᶜ, (∑ z ∈ P, edge p A (g i z)) ≤ A*(2*A+1)) :
      (p:ℤ)*A*(A+1) ≤ 8*p+((Iᶜ.card:ℕ):ℤ)*A*(2*A+1) := by
    have e := shortSum zero A hA ext card s h g (oppositeCap p f ax g P scan) I (by
      intro i hi
      obtain ⟨c,l,r,v⟩ := sh i hi
      exact ⟨c,l,by omega,v⟩)
    have bb (c : ℤ) : (∑ i, ∑ z ∈ P, cap c ((p:ℤ)-1-g i z)) ≤ (p:ℤ)*10 := by
      have b := oppositeCap p f ax g P scan ((p:ℤ)-1-c)
      have eq (a : ℤ) : cap c ((p:ℤ)-1-a) = cap ((p:ℤ)-1-c) a := by
        unfold cap
        rw [show (p:ℤ)-1-a-c = -(a-(p-1-c)) by omega,neg_sq]
      simp_rw [eq]
      exact b
    have e' := shortSum zero A hA ext card s h (fun i z => (p:ℤ)-1-g i z) bb I (by
      intro i hi
      obtain ⟨c,l,r,v⟩ := reverseSnug (sh i hi)
      exact ⟨c,l,by omega,v⟩)
    have t : (∑ i ∈ I, ∑ z ∈ P, edge p A (g i z)) ≤ 8*(p:ℤ) := by
      simp only [edge,sum_add_distrib]
      linarith
    have w := sum_le_sum wide
    rw [sum_const,nsmul_eq_mul] at w
    have all := sum_add_sum_compl I (fun i => ∑ z ∈ P, edge p A (g i z))
    rw [scan (edge p A),scanBoard p f ax (edge p A),nsmul_eq_mul] at all
    have b := edgeSum p A 0 (by omega) hA ap
    simp only [add_zero,zero_pow (by decide : 2≠0)] at b
    rw [b] at all
    linarith

  have longBound {p : ℕ} {P : Finset Cell} {A B : ℤ} {x y g : Cell → ℤ}
      (len : 2*(A+B)=(p:ℤ)-1) (b : 0 ≤ B)
      (plus : Uniform p P (fun z => A+B+y z+x z))
      (minus : Uniform p P (fun z => A+B+y z-x z))
      (sg : Snug p B y g) :
      (∑ z ∈ P, edge p A (g z)) ≤ A*(2*A+1) := by
    obtain ⟨c,lo,hi,v⟩ := sg
    rcases v with e|e
    · apply wideEdge plus minus A (c-(A+B)) (by omega) (by omega) (by omega)
      intro z
      rw [e]
      omega
    · apply wideEdge (revUniform plus) (revUniform minus) A (c-(A+B))
        (by omega) (by omega) (by omega)
      intro z
      rw [e]
      omega

  have snugOfEndpoints {p : ℕ} {P : Finset Cell} (A : ℤ) (x g : Cell → ℤ)
      (inside : ∀ z ∈ P, 0 ≤ g z ∧ g z < (p:ℤ))
      (lo : ∃ z ∈ P, x z = -A) (hi : ∃ z ∈ P, x z = A)
      (sh : ∃ c : ℤ, (∀ z, g z = c+x z) ∨ (∀ z, g z = c-x z)) :
      Snug p A x g := by
    obtain ⟨c,sign⟩ := sh
    obtain ⟨z,hz,l⟩ := lo
    obtain ⟨w,hw,r⟩ := hi
    have k := inside z hz
    have u := inside w hw
    have v : A ≤ c ∧ c+A < p := by
      rcases sign with e|e <;> rw [e] at k u <;> omega
    exact ⟨c,v.1,v.2,sign⟩

  have centerShift {p : ℕ} {P : Finset Cell} (card : P.card=p)
      (f : Cell → ℤ) (a b : ℤ) (e : Even (b-a))
      (cen : 2*(∑ z ∈ P, f z)=p*(a+b)) :
      ∑ z ∈ P, (f z-(a+b)/2) = 0 := by
    obtain ⟨j,hj⟩ := e
    have g : 2*((a+b)/2)=a+b := by omega
    rw [sum_sub_distrib,sum_const,card,nsmul_eq_mul]
    linarith [congrArg (fun t : ℤ => (p:ℤ)*t) g]

  let Balance (p : ℕ) (A : ℤ) (I : Finset (Fin p)) : Prop :=
    A ≤ 15 ∧ |2*(I.card:ℤ)-p| * A*(2*A+1) ≤ (p:ℤ)*(16-A)

  have balanceOfAxes {p : ℕ} (op : Odd p) (A : ℤ) (a : 2 ≤ A)
      (I : Finset (Fin p))
      (e : (p:ℤ)*A*(A+1) ≤ 8*p+((Iᶜ.card:ℕ):ℤ)*A*(2*A+1))
      (f : (p:ℤ)*A*(A+1) ≤ 8*p+(I.card:ℤ)*A*(2*A+1)) :
      Balance p A I := by
    have u := card_add_card_compl I
    rw [Fintype.card_fin] at u
    have v : ((Iᶜ.card:ℕ):ℤ)=(p:ℤ)-I.card := by omega
    rw [v] at e
    have gap : |2*(I.card:ℤ)-p| * A*(2*A+1) ≤ (p:ℤ)*(16-A) := by
      rw [abs_eq_max_neg]
      rcases le_total (2*(I.card:ℤ)-p) (-(2*(I.card:ℤ)-p)) with h|h
      · rw [max_eq_right h];linarith
      · rw [max_eq_left h];linarith
    refine ⟨?_,gap⟩
    obtain ⟨r,hr⟩ := op
    have n : (2*(I.card:ℤ)-p) ≠ 0 := by omega
    by_contra! h
    have pos : 0 < |2*(I.card:ℤ)-p| * A*(2*A+1) := by
      have := abs_pos.mpr n
      positivity
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (by omega : (0:ℤ) ≤ p) (by omega : 16-A ≤ 0))) (pos.trans_le gap)

  have balanceSmall (p : ℕ) (I : Finset (Fin p)) : Balance p 2 I := by
    have t := card_le_univ I
    rw [Fintype.card_fin] at t
    unfold Balance
    rw [abs_eq_max_neg]
    omega


  /- Prefix counts at cuts through the board. -/
  let hit (r z : ℤ) : ℤ := if z < r then 1 else 0

  have hitBound (p : ℕ) (r : ℤ) :
      min r p ≤ ∑ i ∈ range p, hit r i ∧ ∑ i ∈ range p, hit r i ≤ max r 0 := by
    have eq : ((range p).filter fun i : ℕ => (i:ℤ)<r) = range (min p r.toNat) := by
      ext i
      rw [mem_filter,mem_range,mem_range]
      omega
    unfold hit
    rw [sum_boole,eq,card_range]
    omega

  let reflectValue (e : Bool) (a : ℤ) := if e then -a else a
  let level {p : ℕ} (r : Fin p) : ℤ := (r.val:ℤ)

  let longCount {p : ℕ} (P : Finset Cell) (y : Cell → ℤ) (L : ℤ) (r : Fin p)
      (b : Bool) (d : ℤ) :=
    (∑ z ∈ P, hit (level r) (L+d+reflectValue b (y z))) - level r

  have longRange {p : ℕ} (P : Finset Cell) (y x : Cell → ℤ) (A L : ℤ)
      (len : 2*L=(p:ℤ)-1) (U : Uniform p P (fun z => L+y z+x z))
      (xb : ∀ z ∈ P, |x z| ≤ A)
      (r : Fin p) (b : Bool) (d : ℤ) (bd : d ∈ Icc (-A) A) :
      longCount P y L r b d ∈ Icc (-(2*A)) (2*A) := by
    let H := fun z => if b then (p:ℤ)-1-(L+y z+x z) else L+y z+x z
    have uni : Uniform p P H := by
      cases b
      · exact U
      · exact revUniform U
    obtain ⟨low,high⟩ := mem_Icc.mp bd
    have bn (z : Cell) (iz : z ∈ P) :
        H z-2*A ≤ L+d+reflectValue b (y z) ∧ L+d+reflectValue b (y z) ≤ H z+2*A := by
      have := abs_le.mp (xb z iz)
      cases b <;> simp only [H,reflectValue,if_true,Bool.false_eq_true,if_false] <;> omega
    let G := fun z => L+d+reflectValue b (y z)
    have le : (∑ z ∈ P, hit (level r-2*A) (H z)) ≤ ∑ z ∈ P, hit (level r) (G z) := by
      apply sum_le_sum
      intro z hz
      have := bn z hz
      unfold hit G
      split_ifs <;> omega
    have ge : (∑ z ∈ P, hit (level r) (G z)) ≤ ∑ z ∈ P, hit (level r+2*A) (H z) := by
      apply sum_le_sum
      intro z hz
      have := bn z hz
      unfold hit G
      split_ifs <;> omega
    rw [uni] at le ge
    have lo := (hitBound p (level r-2*A)).1.trans le
    have hi := ge.trans (hitBound p (level r+2*A)).2
    have lt : 0 ≤ level r ∧ level r < (p:ℤ) := by unfold level;omega
    rw [mem_Icc]
    change -(2*A) ≤ (∑ z ∈ P, hit (level r) (G z))-level r ∧
      (∑ z ∈ P, hit (level r) (G z))-level r ≤ 2*A
    omega

  have atMostFive {p : ℕ} (pos : 0 < p) {P : Finset Cell} (card : P.card=p)
      (x : Cell → ℤ) (s : ∑ z ∈ P, (x z)^2=2*p)
      (c : Fin p → ℤ) (g : Fin p → Cell → ℤ) (I : Finset (Fin p))
      (bd : ∀ t, (∑ i, ∑ z ∈ P, cap t (g i z)) ≤ (p:ℤ)*10)
      (sh : ∀ i ∈ I, ∀ z, g i z = c i+x z ∨ g i z = c i-x z) (t : ℤ) :
      (I.filter fun i => c i=t).card ≤ 5 := by
    let F := I.filter fun i => c i=t
    have lt : (∑ _i ∈ F, 2*(p:ℤ)) ≤ ∑ i ∈ F, ∑ z ∈ P, cap t (g i z) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨mem,eq⟩ := mem_filter.mp hi
      have e : (∑ z ∈ P, (4-(x z)^2)) ≤ ∑ z ∈ P, cap t (g i z) := by
        apply sum_le_sum
        intro z hz
        have q : (g i z-t)^2=(x z)^2 := by
          rcases sh i mem z with e|e <;> rw [e,eq] <;> ring
        unfold cap;rw [q];exact le_max_left _ _
      rw [sum_sub_distrib,sum_const,card,nsmul_eq_mul,s] at e
      linarith
    have le : (∑ i ∈ F, ∑ z ∈ P, cap t (g i z)) ≤ ∑ i, ∑ z ∈ P, cap t (g i z) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        sum_nonneg fun z _ => le_max_right _ _
    rw [sum_const,nsmul_eq_mul] at lt
    have e := (lt.trans le).trans (bd t)
    change F.card ≤ 5
    by_contra! n
    have bad : 6 ≤ (F.card:ℤ) := by omega
    nlinarith

  let shortCount {p : ℕ} (I : Finset (Fin p)) (c : Fin p → ℤ) (e : Fin p → Bool)
      (r : Fin p) (x : ℤ) : ℤ := ∑ i ∈ I, hit (level r) (c i+reflectValue (e i) x)

  let jump {p : ℕ} (I : Finset (Fin p)) (c : Fin p → ℤ) (e : Fin p → Bool)
      (r : Fin p) (x : ℤ) : ℤ := shortCount I c e r (x+1) - shortCount I c e r x

  have jump_range {p : ℕ} (I : Finset (Fin p)) (c : Fin p → ℤ) (e : Fin p → Bool)
      (five : ∀ t, (I.filter fun i => c i=t).card ≤ 5) (r : Fin p) (x : ℤ) :
      jump I c e r x ∈ Icc (-5) 5 := by
    let f := fun i => hit (level r) (c i+reflectValue (e i) (x+1)) -
      hit (level r) (c i+reflectValue (e i) x)
    have up : (∑ i ∈ I, f i) ≤ ∑ i ∈ I, if c i=level r+x then (1:ℤ) else 0 := by
      apply sum_le_sum
      intro i _
      unfold f hit reflectValue
      split_ifs <;> omega
    have lo : (∑ i ∈ I, -f i) ≤ ∑ i ∈ I, if c i=level r-x-1 then (1:ℤ) else 0 := by
      apply sum_le_sum
      intro i _
      unfold f hit reflectValue
      split_ifs <;> omega
    rw [sum_boole] at up lo
    rw [sum_neg_distrib] at lo
    rw [mem_Icc]
    unfold jump shortCount
    rw [← sum_sub_distrib]
    change -5 ≤ (∑ i ∈ I, f i) ∧ (∑ i ∈ I, f i) ≤ 5
    have := five (level r+x)
    have := five (level r-x-1)
    omega

  let CutData (A : ℤ) :=
    (↥(Icc (-A) (A-1)) → ↥(Icc (-5 : ℤ) 5)) ×
    (Bool → ↥(Icc (-A) A) → ↥(Icc (-(2*A)) (2*A)))

  let cutBound (A : ℤ) : ℕ := 11^(2*A).toNat * ((4*A+1).toNat^(2*A+1).toNat)^2

  have cutSize (A : ℤ) :
      Fintype.card (CutData A) = cutBound A := by
    simp only [CutData,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
      Int.card_Icc,Fintype.card_bool,cutBound]
    rw [show A-1+1- -A=2*A by ring,show A+1- -A=2*A+1 by ring,
        show 2*A+1- -(2*A)=4*A+1 by ring]
    rfl

  have constantGap (A : ℤ) (f g : ℤ → ℤ)
      (e : ∀ j ∈ Icc (-A) (A-1), f (j+1)-f j=g (j+1)-g j) (x : ℤ) (h : |x| ≤ A) :
      f x - g x = f (-A) - g (-A) := by
    have t (i : ℕ) (hi : -A+i ≤ A) :
        f (-A+i)-g (-A+i) = f (-A)-g (-A) := by
      induction i with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,← add_assoc] at hi ⊢
        have u := e (-A+n) (mem_Icc.mpr ⟨by omega,by omega⟩)
        have := ih (by omega)
        omega
    have b := abs_le.mp h
    have v := t (x+A).toNat (by omega)
    rwa [show -A+((x+A).toNat:ℤ)=x by omega] at v

  have primeStep {p q : ℕ} (hp : p.Prime) (l : 0<q) (u : q<p)
      (r t : Fin p) (h : (p:ℤ) ∣ (q:ℤ)*(level r-level t)) : r=t := by
    have no : ¬p ∣ q := fun d => u.not_ge (Nat.le_of_dvd l d)
    have key (a b : Fin p) (ab : b.val ≤ a.val)
        (e : (p:ℤ) ∣ (q:ℤ)*(level a-level b)) : a=b := by
      unfold level at e
      rw [← Nat.cast_sub ab,← Nat.cast_mul,Int.natCast_dvd_natCast,hp.dvd_mul] at e
      have d := e.resolve_left no
      apply Fin.ext
      by_contra n
      have := Nat.le_of_dvd (show 0 < a.val-b.val by omega) d
      omega
    rcases le_total t.val r.val with h'|h'
    · exact key r t h' h
    exact (key t r h' (by rw [← neg_sub,mul_neg];exact dvd_neg.mpr h)).symm

  have cutsDistinct {p : ℕ} (hp : p.Prime) (A L : ℤ) (len : 2*L=(p:ℤ)-1)
      (P : Finset Cell) (card : P.card=p) (x y : Cell → ℤ)
      (xb : ∀ z ∈ P, |x z| ≤ A)
      (U : Uniform p P (fun z => L+y z+x z))
      (I : Finset (Fin p)) (live : 0 < Iᶜ.card) (mix : Iᶜ.card < p)
      (g : Fin p → Cell → ℤ)
      (scan : ∀ r : Fin p, (p:ℤ) ∣ ∑ i, ∑ z ∈ P, hit (level r) (g i z))
      (c : Fin p → ℤ) (e : Fin p → Bool) (d : Fin p → ℤ) (b : Fin p → Bool)
      (five : ∀ t, (I.filter fun i => c i=t).card ≤ 5)
      (sh : ∀ i ∈ I, ∀ z, g i z=c i+reflectValue (e i) (x z))
      (lo : ∀ i ∈ Iᶜ, ∀ z, g i z=L+d i+reflectValue (b i) (y z))
      (bd : ∀ i ∈ Iᶜ, d i ∈ Icc (-A) A) :
      p ≤ cutBound A := by
    let encode (r : Fin p) : CutData A :=
      (fun k => ⟨jump I c e r k, jump_range I c e five r k⟩,
       fun flag k => ⟨longCount P y L r flag k,longRange P y x A L len U xb r flag k k.2⟩)
    have inj : Function.Injective encode := by
      intro r t same
      have du (j : ℤ) (hj : j ∈ Icc (-A) (A-1)) :
          jump I c e r j = jump I c e t j :=
        congrArg (fun u : CutData A => (u.1 ⟨j,hj⟩).val) same
      have dv (flag : Bool) (j : ℤ) (hj : j ∈ Icc (-A) A) :
          longCount P y L r flag j = longCount P y L t flag j :=
        congrArg (fun u : CutData A => (u.2 flag ⟨j,hj⟩).val) same
      let F := fun (i : Fin p) (z : Cell) => hit (level r) (g i z)-hit (level t) (g i z)
      let K := shortCount I c e r (-A)-shortCount I c e t (-A)
      have u (z : Cell) (hz : z ∈ P) : ∑ i ∈ I, F i z = K := by
        calc
          _ = shortCount I c e r (x z)-shortCount I c e t (x z) := by
            unfold shortCount
            rw [← sum_sub_distrib]
            refine sum_congr rfl fun i hi => ?_
            unfold F;rw [sh i hi]
          _ = K := constantGap A _ _ du _ (xb z hz)
      have v (i : Fin p) (hi : i ∈ Iᶜ) : ∑ z ∈ P, F i z = level r-level t := by
        have a := dv (b i) (d i) (bd i hi)
        unfold longCount at a
        unfold F
        simp_rw [lo i hi]
        rw [sum_sub_distrib]
        omega
      have su : (∑ i ∈ I, ∑ z ∈ P, F i z) = (p:ℤ)*K := by
        rw [sum_comm,sum_congr (g:=fun _ => K) rfl u,sum_const,card,nsmul_eq_mul]
      have sv : (∑ i ∈ Iᶜ, ∑ z ∈ P, F i z) = (Iᶜ.card:ℤ)*(level r-level t) := by
        rw [sum_congr (g:=fun _ => level r-level t) rfl v,sum_const,nsmul_eq_mul]
      have total : (p:ℤ) ∣ ∑ i, ∑ z ∈ P, F i z := by
        simp only [F,sum_sub_distrib]
        exact dvd_sub (scan r) (scan t)
      rw [← sum_add_sum_compl I,su,sv] at total
      apply primeStep hp live mix
      exact (dvd_add_right (dvd_mul_right (p:ℤ) K)).mp total
    have t := Fintype.card_le_of_injective encode inj
    rwa [Fintype.card_fin,cutSize] at t

  have unpackSnug {p : ℕ} {A : ℤ} {x f : Cell → ℤ} (sg : Snug p A x f) :
      ∃ (c : ℤ) (e : Bool), A ≤ c ∧ c+A < p ∧ ∀ z, f z=c+reflectValue e (x z) := by
    obtain ⟨c,l,r,t⟩ := sg
    rcases t with t|t
    · exact ⟨c,false,l,r,t⟩
    exact ⟨c,true,l,r,fun z => by rw [t];simp [reflectValue,sub_eq_add_neg]⟩

  have primeBound {p : ℕ} (hp : p.Prime) (A B : ℤ) (len : 2*(A+B)=(p:ℤ)-1)
      (P : Finset Cell) (card : P.card=p) (x y : Cell → ℤ)
      (xb : ∀ z ∈ P, |x z| ≤ A)
      (s : ∑ z ∈ P, (x z)^2=2*p)
      (U : Uniform p P (fun z => A+B+y z+x z))
      (I : Finset (Fin p)) (hI : I.Nonempty) (hJ : Iᶜ.Nonempty)
      (g : Fin p → Cell → ℤ)
      (scan : ∀ u : ℤ → ℤ, (∑ i, ∑ z ∈ P, u (g i z)) =
          ∑ z ∈ board p, u z.1)
      (sh : ∀ i ∈ I, Snug p A x (g i))
      (lg : ∀ i ∈ Iᶜ, Snug p B y (g i)) :
      p ≤ cutBound A := by
    have cardI := card_pos.mpr hI
    have tot := card_add_card_compl I
    rw [Fintype.card_fin] at tot
    have small (i : Fin p) (hi : i ∈ I) := unpackSnug (sh i hi)
    have big (i : Fin p) (hi : i ∈ Iᶜ) := unpackSnug (lg i hi)
    choose! c e cl cr cs using small
    choose! t b tl tr ts using big
    have five := atMostFive hp.pos card x s c g I (oppositeCap p _ (.inl rfl) g P scan)
      (by
        intro i hi z
        rw [cs i hi]
        cases e i <;> simp [reflectValue,sub_eq_add_neg])
    have dvd (r : Fin p) : (p:ℤ) ∣ ∑ i, ∑ z ∈ P, hit (level r) (g i z) := by
      rw [scan (hit (level r)),scanBoard p Prod.fst (.inl rfl) (hit (level r)),nsmul_eq_mul]
      exact dvd_mul_right _ _
    exact cutsDistinct hp A (A+B) len P card x y xb U I (card_pos.mpr hJ)
      (by omega) g dvd c e (fun i => t i-(A+B)) b five cs
      (fun i hi z => by rw [ts i hi];ring)
      (fun i hi => by have := tl i hi;have := tr i hi;rw [mem_Icc];omega)

  let Limits (p : ℕ) (A : ℤ) (I : Finset (Fin p)) : Prop :=
    Balance p A I ∧ p ≤ cutBound A

  have varianceTwo {p : ℕ} {P : Finset Cell} (op : Odd p) (hp : p.Prime)
      (card : P.card=p) (A B : ℤ) (a : 2 ≤ A) (b : 0 ≤ B)
      (len : 2*(A+B)=(p:ℤ)-1) (x y : Cell → ℤ)
      (zero : ∑ z ∈ P, x z=0) (s : ∑ z ∈ P, (x z)^2=2*p)
      (h : ∀ z ∈ P, |x z| ≤ A)
      (xl : ∃ z ∈ P, x z = -A) (xh : ∃ z ∈ P, x z = A)
      (yl : ∃ z ∈ P, y z = -B) (yh : ∃ z ∈ P, y z = B)
      (plus : Uniform p P (fun z => A+B+y z+x z))
      (minus : Uniform p P (fun z => A+B+y z-x z))
      (m : Fin p → Motion) (v : Fin p → Cell)
      (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
      (sep : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
      (covers : ∀ z ∈ board p, ∃ i, z ∈ copy P (m i) (v i))
      (I : Finset (Fin p)) (hi : I.Nonempty) (hj : Iᶜ.Nonempty)
      (placed : ∀ i, ∀ f : Cell → ℤ, ∀ g : Cell → ℤ,
        ((i ∈ I ∧ f=Prod.fst ∧ g=x) ∨ (i ∉ I ∧ f=Prod.snd ∧ g=x) ∨
         (i ∈ I ∧ f=Prod.snd ∧ g=y) ∨ (i ∉ I ∧ f=Prod.fst ∧ g=y)) →
        ∃ c : ℤ, (∀ z, f ((m i).move z + v i)=c+g z) ∨ (∀ z, f ((m i).move z + v i)=c-g z)) :
      Limits p A I := by
    let M := fun (i : Fin p) z => (m i).move z + v i
    have inside (i : Fin p) (z : Cell) (hz : z ∈ P) :
        0 ≤ (M i z).1 ∧ (M i z).1 < (p:ℤ) ∧ 0 ≤ (M i z).2 ∧ (M i z).2 < (p:ℤ) := by
      have t : M i z ∈ board p := sub i (mem_image.mpr ⟨z,hz,rfl⟩)
      have := OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2.limits t
      omega
    have pb := primeBound hp A B len P card x y h s plus I hi hj (fun i z => (M i z).1)
      (fun u => countCopies p P m v sub sep covers (fun t => u t.1))
      (fun i hi => snugOfEndpoints A x _
        (fun z hz => ⟨(inside i z hz).1,(inside i z hz).2.1⟩) xl xh
        (placed i Prod.fst x (.inl ⟨hi,rfl,rfl⟩)))
      (fun i hi => snugOfEndpoints B y _
        (fun z hz => ⟨(inside i z hz).1,(inside i z hz).2.1⟩) yl yh
        (placed i Prod.fst y (.inr (.inr (.inr ⟨mem_compl.mp hi,rfl,rfl⟩)))))
    refine ⟨?_,pb⟩
    have wider : ∀ z ∈ P, |x z| ≤ (p:ℤ) := fun z hz => (h z hz).trans (by omega)
    by_cases sm : A=2
    · subst A;exact balanceSmall _ _
    have ext : ∃ z ∈ P, 2 < x z := by
      obtain ⟨z,hz,e⟩ := xh
      exact ⟨z,hz,by omega⟩
    have e := axisBound zero A (by omega) (by omega) ext card s wider
      Prod.fst (.inl rfl) (fun i z => (M i z).1)
      (fun u => countCopies p P m v sub sep covers (fun t => u t.1)) I
      (fun i hi => snugOfEndpoints A x _
        (fun z hz => ⟨(inside i z hz).1,(inside i z hz).2.1⟩) xl xh
        (placed i Prod.fst x (.inl ⟨hi,rfl,rfl⟩)))
      (fun i hi => longBound len b plus minus (snugOfEndpoints B y _
        (fun z hz => ⟨(inside i z hz).1,(inside i z hz).2.1⟩) yl yh
        (placed i Prod.fst y (.inr (.inr (.inr ⟨mem_compl.mp hi,rfl,rfl⟩))))))
    have f := axisBound zero A (by omega) (by omega) ext card s wider
      Prod.snd (.inr rfl) (fun i z => (M i z).2)
      (fun u => countCopies p P m v sub sep covers (fun t => u t.2)) Iᶜ
      (fun i hi => snugOfEndpoints A x _
        (fun z hz => (inside i z hz).2.2) xl xh
        (placed i Prod.snd x (.inr (.inl ⟨mem_compl.mp hi,rfl,rfl⟩))))
      (fun i hi => longBound len b plus minus (snugOfEndpoints B y _
        (fun z hz => (inside i z hz).2.2) yl yh
        (placed i Prod.snd y (.inr (.inr (.inl ⟨by simpa using hi,rfl,rfl⟩))))))
    rw [compl_compl] at f
    exact balanceOfAxes op A a I e f

  let along {p : ℕ} (m : Fin p → Motion) (b : Bool) : Finset (Fin p) :=
    univ.filter fun i => (m i).swap = b

  have oriented (t s : ℤ) (b : Bool) (f : Cell → ℤ) :
      ∃ c : ℤ, (∀ z, (if b then -f z else f z)+t=c+(f z-s)) ∨
               (∀ z, (if b then -f z else f z)+t=c-(f z-s)) := by
    cases b
    · exact ⟨t+s,Or.inl fun z => by simp;ring⟩
    · exact ⟨t-s,Or.inr fun z => by simp;ring⟩

  have placed0 {p : ℕ} (m : Fin p → Motion) (v : Fin p → Cell) (s t : ℤ)
      (i : Fin p) (f g : Cell → ℤ)
      (h : (i ∈ along m false ∧ f=Prod.fst ∧ g=(fun z : Cell => z.1-s)) ∨
         (i ∉ along m false ∧ f=Prod.snd ∧ g=(fun z : Cell => z.1-s)) ∨
         (i ∈ along m false ∧ f=Prod.snd ∧ g=(fun z : Cell => z.2-t)) ∨
         (i ∉ along m false ∧ f=Prod.fst ∧ g=(fun z : Cell => z.2-t))) :
      ∃ c : ℤ, (∀ z, f ((m i).move z + v i)=c+g z) ∨ (∀ z, f ((m i).move z + v i)=c-g z) := by
    simp [along] at h
    rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
    · simp [Motion.move,e]
      simpa using oriented (v i).1 s (m i).negx Prod.fst
    · simp [Motion.move,e]
      simpa using oriented (v i).2 s (m i).negy Prod.fst
    · simp [Motion.move,e]
      simpa using oriented (v i).2 t (m i).negy Prod.snd
    · simp [Motion.move,e]
      simpa using oriented (v i).1 t (m i).negx Prod.snd

  have placed1 {p : ℕ} (m : Fin p → Motion) (v : Fin p → Cell) (s t : ℤ)
      (i : Fin p) (f g : Cell → ℤ)
      (h : (i ∈ along m true ∧ f=Prod.fst ∧ g=(fun z : Cell => z.2-t)) ∨
         (i ∉ along m true ∧ f=Prod.snd ∧ g=(fun z : Cell => z.2-t)) ∨
         (i ∈ along m true ∧ f=Prod.snd ∧ g=(fun z : Cell => z.1-s)) ∨
         (i ∉ along m true ∧ f=Prod.fst ∧ g=(fun z : Cell => z.1-s))) :
      ∃ c : ℤ, (∀ z, f ((m i).move z + v i)=c+g z) ∨ (∀ z, f ((m i).move z + v i)=c-g z) := by
    simp [along] at h
    rcases h with ⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩
    · simp [Motion.move,e]
      simpa using oriented (v i).1 t (m i).negx Prod.snd
    · simp [Motion.move,e]
      simpa using oriented (v i).2 t (m i).negy Prod.snd
    · simp [Motion.move,e]
      simpa using oriented (v i).2 s (m i).negy Prod.fst
    · simp [Motion.move,e]
      simpa using oriented (v i).1 s (m i).negx Prod.fst

  have orientationBound {p : ℕ} {P : Finset Cell} (op : Odd p) (hp : p.Prime)
      (card : P.card=p) (a b c d : ℤ) (e : Even (b-a)) (f : Even (d-c))
      (len : b-a+(d-c)=(p:ℤ)-1)
      (bounds : ∀ z ∈ P, a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d)
      (ac : (a,c)∈P) (bd : (b,d)∈P)
      (cx : 2*(∑ z ∈ P, z.1)=p*(a+b)) (cy : 2*(∑ z ∈ P, z.2)=p*(c+d))
      (plus : P.image (fun z => z.1+z.2) = Icc (a+c) (b+d))
      (minus : P.image (fun z => z.1-z.2) = Icc (a-d) (b-c))
      (lx : 4 ≤ b-a) (ly : 4 ≤ d-c)
      (u w : ℤ)
      (ex : (∑ z ∈ P, (z.1-(a+b)/2)^2) = 2*p*u)
      (ey : (∑ z ∈ P, (z.2-(c+d)/2)^2) = 2*p*w)
      (m : Fin p → Motion) (v : Fin p → Cell)
      (sub : ∀ i, copy P (m i) (v i) ⊆ board p)
      (sep : ∀ i j, i≠j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
      (mh : ∃ i, (m i).swap=false) (mv : ∃ i, (m i).swap=true)
      (covers : ∀ z ∈ board p, ∃ i, z ∈ copy P (m i) (v i)) :
      (u=1 → Limits p ((b-a)/2) (along m false)) ∧
      (w=1 → Limits p ((d-c)/2) (along m true)) := by
    let X : Cell → ℤ := fun z => z.1-(a+b)/2
    let Y : Cell → ℤ := fun z => z.2-(c+d)/2
    let A := (b-a)/2
    let B := (d-c)/2
    have e' : b-a=2*A := by obtain ⟨k,hk⟩ := e;unfold A;omega
    have f' : d-c=2*B := by obtain ⟨k,hk⟩ := f;unfold B;omega
    have xp : Uniform p P (fun z => A+B+Y z+X z) := by
      have eq : (fun z => A+B+Y z+X z) = (fun z : Cell => z.1+z.2-(a+c)) := by
        funext z;unfold X Y;omega
      rw [eq]
      exact uniform_of_interval card (fun z => z.1+z.2) _ _ (by omega) plus
    have ym : Uniform p P (fun z => B+A+X z-Y z) := by
      have eq : (fun z => B+A+X z-Y z) = (fun z : Cell => z.1-z.2-(a-d)) := by
        funext z;unfold X Y;omega
      rw [eq]
      exact uniform_of_interval card (fun z => z.1-z.2) _ _ (by omega) minus
    have xlo : ∃ z ∈ P, X z = -A := ⟨_,ac,by dsimp [X];omega⟩
    have xhi : ∃ z ∈ P, X z = A := ⟨_,bd,by dsimp [X];omega⟩
    have ylo : ∃ z ∈ P, Y z = -B := ⟨_,ac,by dsimp [Y];omega⟩
    have yhi : ∃ z ∈ P, Y z = B := ⟨_,bd,by dsimp [Y];omega⟩
    obtain ⟨i,hi⟩ := mh
    obtain ⟨j,hj⟩ := mv
    have ff : (along m false).Nonempty := ⟨i,by simp [along,hi]⟩
    have tt : (along m true).Nonempty := ⟨j,by simp [along,hj]⟩
    have nf : (along m false)ᶜ.Nonempty := ⟨j,by simp [along,hj]⟩
    have nt : (along m true)ᶜ.Nonempty := ⟨i,by simp [along,hi]⟩
    constructor
    · intro h
      have xm : Uniform p P (fun z => A+B+Y z-X z) := by
        have eq : (fun z => A+B+Y z-X z) = (fun z => (p:ℤ)-1-(B+A+X z-Y z)) := by
          funext z;omega
        rw [eq]
        exact revUniform ym
      rw [h,mul_one] at ex
      apply varianceTwo op hp card A B (by omega) (by omega) (by omega) X Y
        (centerShift card Prod.fst _ _ e cx) ex _ xlo xhi ylo yhi xp xm m v sub sep covers _ ff nf
        (placed0 m v ((a+b)/2) ((c+d)/2))
      intro z hz
      have := bounds z hz
      unfold X
      rw [abs_le];omega
    · intro h
      have yp : Uniform p P (fun z => B+A+X z+Y z) := by
        have eq : (fun z => B+A+X z+Y z) = (fun z => A+B+Y z+X z) := by funext z;omega
        rwa [eq]
      rw [h,mul_one] at ey
      apply varianceTwo op hp card B A (by omega) (by omega) (by omega) Y X
        (centerShift card Prod.snd _ _ f cy) ey _ ylo yhi xlo xhi yp ym m v sub sep covers _ tt nt
        (placed1 m v ((a+b)/2) ((c+d)/2))
      intro z hz
      have := bounds z hz
      unfold Y
      rw [abs_le];omega

  intro h1 h2 p hp op P card subP a b c d ab cd e f len asym bd ac ad bc dd
    cx cy plus minus lx ly u w hu hw ux wy ex ey trace low m v sub sep corners mh mv covers
  have z := orientationBound op hp card a b c d e f len bd ac dd cx cy plus minus lx ly
    u w ex ey m v sub sep mh mv covers
  have z1 := h1 p hp op P card subP a b c d ab cd e f len asym bd ac ad bc dd
    cx cy plus minus lx ly u w hu hw ux wy ex ey trace m v sub sep corners mh mv
  have z2 := h2 p hp op P card subP a b c d ab cd e f len asym bd ac ad bc dd
    cx cy plus minus lx ly u w hu hw ux wy ex ey trace m v sub sep corners mh mv
  rcases low with l|l
  · by_cases h : (b-a)/2=2
    · exact z1 ⟨_,false,.inl ⟨l,rfl,rfl⟩,h,z.1 l⟩ covers
    exact z2 ⟨_,false,.inl ⟨l,rfl,rfl⟩,by omega,z.1 l⟩ covers
  by_cases h : (d-c)/2=2
  · exact z1 ⟨_,true,.inr ⟨l,rfl,rfl⟩,h,z.2 l⟩ covers
  exact z2 ⟨_,true,.inr ⟨l,rfl,rfl⟩,by omega,z.2 l⟩ covers

end OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1
