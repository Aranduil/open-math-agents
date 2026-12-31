import OMAReductions.R_Erdos288_erdos_288_R6_H2_R1
import Mathlib

-- Credit: @kumagi
/-!
# Erdős 288: finite differences on the dyadic primes
Source: https://www.erdosproblems.com/288
Parent: @Ho2ru, #188152. For a stronger scale estimate on actual solutions
via large prime factors, see the scale-separation note at
https://github.com/1337isnot1337/solved-conjectures/blob/71c8e3516a0680c4cdb1ab1f55c8a676fa8a2f38/research/erdos-288-harmonic-intervals/scale-separation.md

H1 is proved here using only the parent's dyadic congruences. For every
prime b/2 < p ≤ b, a multiple of p² must be within b of d. Thus d/p²
is within 4/b of an integer. A positive function above its error tolerance
that is close to integers on a dense set must have size bounded below.
Find a common gap with many pairs in the set and take a difference.
The mean value theorem propagates two-sided derivative bounds, and the
gap is chosen large enough for the new scale to exceed the doubled
tolerance. After 2m steps, d ≤ b^m would force the scale to be too small.
The needed density follows from the central binomial argument in #188152.

H2 remains open. It involves one harmonic interval and two integers h,Z.
In an actual completion these would be the upper length and the sum
of the upper endpoints. For deficit δ, put e = Zδ - 2h. Centering at Z/2
shows that Z e is a weighted second moment. Subtracting its leading
term gives a positive weighted fourth moment, yielding the narrow
window in H2. This test is sufficient. No converse is claimed.
-/
namespace OMA.R_Erdos288_erdos_288_R6_H2_R1_H2_R1
open Finset Filter

/-- Many pairs with the same small gap. Bad starting points have
disjoint translates by the first 8R multiples of H. -/
lemma pairs (S : Finset ℕ) (b R H : ℕ) (hb : 1 ≤ b) (hr : 16 ≤ R) (_hh : 0 < H)
    (small : H * (8 * R) ≤ b) (sub : ∀ x ∈ S, x ≤ b) (many : b ≤ R * S.card) :
    ∃ h : ℕ, H ≤ h ∧ h ≤ H * (8*R) ∧
      b ≤ R^3 * (S.filter fun x => x+h ∈ S).card := by
  classical
  let m := 8 * R
  let D := Icc 1 m
  let T (i : ℕ) := S.filter fun x => x + H*i ∈ S
  let B := S \ D.biUnion T
  have bad (x : ℕ) (u : x ∈ B) (i : ℕ) (hi : 1 ≤ i) (l : i ≤ m) : x+H*i ∉ S := by
    intro e
    exact (mem_sdiff.mp u).2 (mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,l⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp u).1,e⟩⟩)
  have cnt : B.card * m ≤ 2*b+1 := by
    let f (z : ℕ × ℕ) := z.1 + H*z.2
    have one (x y i j : ℕ) (u : x ∈ B) (v : y ∈ B) (l : i < m)
        (e : x+H*i = y+H*j) : i ≤ j := by
      by_contra! g
      apply bad x u (i-j) (by omega) (by omega)
      have := Nat.mul_le_mul_left H g.le
      rw [Nat.mul_sub,show x + (H*i-H*j) = y by omega]
      exact (mem_sdiff.mp v).1
    have inj : Set.InjOn f ↑(B ×ˢ range m) := by
      rintro ⟨x,i⟩ u ⟨y,j⟩ v e
      simp only [mem_coe,mem_product,mem_range] at u v
      have eq := le_antisymm (one x y i j u.1 v.1 u.2 e) (one y x j i v.1 u.1 v.2 e.symm)
      subst j
      simp only [f,add_left_inj] at e
      exact Prod.ext e rfl
    have bd : (B ×ˢ range m).image f ⊆ range (2*b+1) := by
      intro z hz
      obtain ⟨⟨x,i⟩,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨u,v⟩ := mem_product.mp hi
      have vx := sub x (mem_sdiff.mp u).1
      have vi : H*i ≤ b := (Nat.mul_le_mul_left H (mem_range.mp v).le).trans small
      exact mem_range.mpr (by dsimp [f]; omega)
    simpa [card_image_of_injOn inj] using card_le_card bd
  have all : S.card ≤ B.card + ∑ i ∈ D, (T i).card := by
    have s : S ⊆ B ∪ D.biUnion T := by
      intro x hx
      by_cases v : x ∈ D.biUnion T
      · exact mem_union_right _ v
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,v⟩)
    exact (card_le_card s).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  obtain ⟨i,hi,top⟩ := exists_max_image D (fun j => (T j).card)
    ⟨1,mem_Icc.mpr ⟨le_rfl,by unfold m;omega⟩⟩
  have dc : D.card = m := by simp [D]
  have bound : S.card ≤ B.card + m*(T i).card := by
    apply all.trans
    apply Nat.add_le_add_left
    simpa only [dc,smul_eq_mul] using sum_le_card_nsmul D _ _ top
  obtain ⟨lo,up⟩ := mem_Icc.mp hi
  refine ⟨H*i,by simpa using Nat.mul_le_mul_left H lo,Nat.mul_le_mul_left H up,?_⟩
  change b ≤ R^3 * (T i).card
  have h := Nat.mul_le_mul_left R bound
  unfold m at cnt h
  nlinarith only [hb,cnt,many,h,Nat.mul_le_mul_right (R^2 * (T i).card) hr]

/-- The alternating derivatives of the new difference have the same
bounds, with the scale multiplied by h/b. -/
lemma difference (b r h X C : ℝ) (bp : 0 < b) (hp : 0 < h)
    (k : ℕ) (F : ℕ → ℝ → ℝ)
    (der : ∀ i < k+1, ∀ x ∈ Set.Icc (b/2) r, HasDerivAt (F i) (-F (i+1) x) x)
    (bounds : ∀ i ≤ k+1, ∀ x ∈ Set.Icc (b/2) r,
      X ≤ F i x * b^i ∧ F i x * b^i ≤ C*X) :
    let G := fun (i : ℕ) (x : ℝ) => F i x - F i (x+h)
    (∀ i < k, ∀ x ∈ Set.Icc (b/2) (r-h), HasDerivAt (G i) (-G (i+1) x) x) ∧
    (∀ i ≤ k, ∀ x ∈ Set.Icc (b/2) (r-h),
      X*h/b ≤ G i x * b^i ∧ G i x * b^i ≤ C*(X*h/b)) := by
  intro G
  constructor
  · rintro i l x ⟨a,z⟩
    have d := der i (by omega) x ⟨a,by linarith⟩
    have e := der i (by omega) (x+h) ⟨by linarith,by linarith⟩
    rw [show -G (i+1) x = -F (i+1) x - -F (i+1) (x+h) by dsimp [G]; ring]
    exact d.sub (e.comp_add_const x h)
  · rintro i l x ⟨a,z⟩
    have step (y : ℝ) (u : y ∈ Set.Icc x (x+h)) : y ∈ Set.Icc (b/2) r :=
      ⟨a.trans u.1,u.2.trans (by linarith)⟩
    have d (y : ℝ) (u : y ∈ Set.Icc x (x+h)) := der i (by omega) y (step y u)
    obtain ⟨y,u,e⟩ := exists_hasDerivAt_eq_slope (F i) (fun t => -F (i+1) t)
      (show x < x+h by linarith) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => d t (Set.Ioo_subset_Icc_self ht))
    rw [add_sub_cancel_left,eq_div_iff hp.ne'] at e
    have eq : G i x = F (i+1) y * h := by dsimp [G]; linarith
    obtain ⟨lo,hi⟩ := bounds (i+1) (by omega) y (step y (Set.Ioo_subset_Icc_self u))
    rw [pow_succ] at lo hi
    rw [eq,← mul_div_assoc,div_le_iff₀ bp,le_div_iff₀ bp]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right lo hp.le]
    · linarith only [mul_le_mul_of_nonneg_right hi hp.le]

/- At each stage, a positive nearby integer forces a lower bound
on the size of the function. Taking a sufficiently long difference
keeps this larger than the next error tolerance. -/
set_option maxHeartbeats 1200000 in
lemma descent (k b R H : ℕ) (C X E r : ℝ) (F : ℕ → ℝ → ℝ) (S : Finset ℕ)
    (bc : 1 ≤ b) (hc : 1 ≤ C) (he : 0 < E) (hh : 0 < H) (hr : 16 ≤ R)
    (hR : H*8 ≤ R) (bound : R^(4*3^k) ≤ b)
    (sp : 8*C*(2^k*E) ≤ H)
    (pos : E < b*X) (top : 4*C*X ≤ Real.sqrt b ^ k)
    (der : ∀ i < k, ∀ x ∈ Set.Icc ((b:ℝ)/2) r, HasDerivAt (F i) (-F (i+1) x) x)
    (bounds : ∀ i ≤ k, ∀ x ∈ Set.Icc ((b:ℝ)/2) r,
      X ≤ F i x * (b:ℝ)^i ∧ F i x * (b:ℝ)^i ≤ C*X)
    (many : b ≤ R*S.card)
    (good : ∀ x ∈ S, x ≤ b ∧ (x:ℝ) ∈ Set.Icc ((b:ℝ)/2) r ∧
      ∃ z : ℤ, |F 0 x - z| ≤ E / b) : False := by
  induction k generalizing R X E r F S
  all_goals
    have bp : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have xm : (0:ℝ) < X := pos_of_mul_pos_right (he.trans pos) bp.le
    have near : 2*C*X ≥ 1 := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by
        by_contra! h; rw [show S.card = 0 by omega,mul_zero] at many; omega)
      obtain ⟨_,a,z,hz⟩ := good x hx
      obtain ⟨lo,hi⟩ := bounds 0 (by omega) x a
      simp only [pow_zero,mul_one] at lo hi
      have less : E / b < X := (div_lt_iff₀ bp).mpr (by rwa [mul_comm])
      have zp : (0:ℝ) < z := by linarith [(abs_le.mp hz).2]
      have one : (1:ℝ) ≤ z := by
        have z0 : (0:ℤ) < z := by exact_mod_cast zp
        exact_mod_cast (show (1:ℤ) ≤ z by omega)
      nlinarith only [less,one,hi,(abs_le.mp hz).1,mul_le_mul_of_nonneg_right hc xm.le]
  case zero => rw [pow_zero] at top; linarith
  case succ k ih =>
    have quart : R^4 ≤ b := (Nat.pow_le_pow_right (by omega : 0 < R)
      (show 4 ≤ 4*3^(k+1) by exact Nat.le_mul_of_pos_right _ (by positivity))).trans bound
    have lowsq : H*(8*R) ≤ R^2 := by rw [← mul_assoc,pow_two]; exact Nat.mul_le_mul_right R hR
    have sm := lowsq.trans ((Nat.pow_le_pow_right (by omega : 0 < R)
      (by decide : 2 ≤ 4)).trans quart)
    obtain ⟨h,hmin,hmax,hm⟩ := pairs S b R H bc hr hh sm (fun x u => (good x u).1) many
    have ph : (0:ℝ) < h := by exact_mod_cast hh.trans_le hmin
    have sh : (h:ℝ) ≤ Real.sqrt b := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast (Nat.pow_le_pow_left (hmax.trans lowsq) 2).trans
        (by rw [← pow_mul]; exact quart)
    have hlow : 8*C*E ≤ (h:ℝ) := by
      have h1 : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
      have hl : (H:ℝ) ≤ h := by exact_mod_cast hmin
      nlinarith only [hl,sp,mul_le_mul_of_nonneg_right h1
        (show 0 ≤ 8*C*E by positivity)]
    have pos' : 2*E < b*(X*h/b) := by
      rw [mul_div_cancel₀ _ bp.ne']
      nlinarith only [mul_le_mul_of_nonneg_right near he.le,
        mul_le_mul_of_nonneg_left hlow xm.le,he]
    have top' : 4*C*(X*h/b) ≤ Real.sqrt b ^ k := by
      rw [← mul_div_assoc,div_le_iff₀ bp]
      calc
        _ = (4*C*X)*h := by ring
        _ ≤ (Real.sqrt b ^ (k+1))*Real.sqrt b :=
          mul_le_mul top sh ph.le (by positivity)
        _ = _ := by rw [pow_succ,mul_assoc,← sq,Real.sq_sqrt (by positivity)]
    obtain ⟨dg,bg⟩ := difference b r h X C bp ph k F der bounds
    rw [pow_succ] at sp
    refine ih (R^3) (X*h/b) (2*E) (r-h) (fun i x => F i x - F i (x+h))
      (S.filter fun x => x+h ∈ S) (by positivity) ?_ ?_ ?_ (by linarith only [sp])
      pos' top' dg bg hm ?_
    · exact hr.trans (Nat.le_self_pow (by decide) R)
    · exact hR.trans (Nat.le_self_pow (by decide) R)
    · rw [← pow_mul,show 3*(4*3^k) = 4*3^(k+1) by ring]
      exact bound
    intro x hx
    obtain ⟨a,u,i,l⟩ := good x (mem_filter.mp hx).1
    obtain ⟨_,v,j,m⟩ := good (x+h) (mem_filter.mp hx).2
    refine ⟨a,⟨u.1,?_⟩,i-j,?_⟩
    · rw [le_sub_iff_add_le]
      simpa using v.2
    · push_cast at m ⊢
      rw [abs_le] at l m ⊢
      rw [mul_div_assoc]
      constructor <;> linarith only [l.1,l.2,m.1,m.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/188152
-- Credit: @Ho2ru. Retain the prime count in the parent's logarithmic
-- estimate instead of bounding it by a fixed constant.
/-- Retain the prime factors in the upper half in the estimate used for Bertrand's postulate. -/
private theorem centralBinom_le_dyadic (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ (Nat.sqrt (2 * n) + ((Ioc n (2 * n)).filter Nat.Prime).card) *
        4 ^ (2 * n / 3) := by
  have hn2 : 0 < 2 * n := by omega
  let P := (range (2 * n + 1)).filter Nat.Prime
  let S := (range (2 * n / 3 + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have allFactors : n.centralBinom = ∏ p ∈ P, f p := by
    calc
      n.centralBinom = ∏ p ∈ range (2 * n + 1), f p :=
        n.prod_pow_factorization_centralBinom.symm
      _ = _ := by
        symm
        apply prod_filter_of_ne
        intro p _ h
        contrapose h
        simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
  have lowerFactors : (∏ p ∈ P.filter (· ≤ n), f p) = ∏ p ∈ S, f p := by
    symm
    apply prod_subset
    · intro p hp
      simp only [S, mem_filter, mem_range] at hp
      simp only [P, mem_filter, mem_range]
      exact ⟨⟨by omega, hp.2⟩, by omega⟩
    · intro p hp hS
      simp only [P, mem_filter, mem_range] at hp
      have hlarge : 2 * n < 3 * p := by
        by_contra! h
        apply hS
        simp only [S, mem_filter, mem_range]
        exact ⟨by omega, hp.1.2⟩
      simp only [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp.2 hlarge,
        pow_zero]
  have lowerBound : (∏ p ∈ S, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    rw [← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (prod_le_prod' fun p _ => (Nat.pow_factorization_choose_le hn2 : f p ≤ 2 * n)).trans ?_
      have hcard : (Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [prod_const]
      refine pow_right_mono₀ hn2 ((card_le_card fun p hp => ?_).trans hcard.le)
      obtain ⟨hpS, hps⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hpS).2.one_lt.le, hps⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨hpS, hps⟩ := mem_filter.mp hp
        refine (pow_right_mono₀ (mem_filter.mp hpS).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hps))
      refine prod_le_prod_of_subset_of_one_le' (filter_subset _ _) ?_
      exact fun p hp _ => (mem_filter.mp hp).2.one_lt.le
  have upperSet : P.filter (fun p => ¬ p ≤ n) = (Ioc n (2 * n)).filter Nat.Prime := by
    ext p
    simp only [P, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨⟨hp, hprime⟩, hn'⟩
      exact ⟨⟨by omega, by omega⟩, hprime⟩
    · rintro ⟨⟨hn', hp⟩, hprime⟩
      exact ⟨⟨by omega, hprime⟩, by omega⟩
  have upperBound :
      (∏ p ∈ P.filter (fun p => ¬ p ≤ n), f p) ≤
        (2 * n) ^ ((Ioc n (2 * n)).filter Nat.Prime).card := by
    rw [upperSet, ← prod_const]
    exact prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hn2
  rw [allFactors, ← prod_filter_mul_prod_filter_not P (· ≤ n), lowerFactors, pow_add]
  exact (mul_le_mul' lowerBound upperBound).trans_eq (by ac_rfl)

private theorem dense_even :
    ∃ T : ℕ, ∀ n ≥ T, 3 * (n:ℝ) ≤ 100 * Real.log (2*n) *
      (((Ioc n (2*n)).filter Nat.Prime).card : ℝ) := by
  let A : ℕ := 0
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hevent : ∀ᶠ x : ℝ in atTop, Real.log x ≤ Real.log 4 / 20 * Real.sqrt x := by
    filter_upwards
      [(isLittleO_log_rpow_atTop (r := (1 : ℝ) / 2) (by norm_num)).bound
        (show 0 < Real.log 4 / 20 from div_pos hlog4 (by norm_num)), eventually_ge_atTop (1 : ℝ)] with x hx h1
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg h1),
      Real.norm_of_nonneg (Real.sqrt_nonneg x)] at hx
    exact hx
  obtain ⟨x, hx⟩ := eventually_atTop.mp hevent
  obtain ⟨T, hT⟩ := exists_nat_ge x
  refine ⟨max 4 (max T ((A + 1) ^ 2)), ?_⟩
  intro n hn
  have hn4 : 4 ≤ n := le_max_left _ _ |>.trans hn
  have hnA : (A + 1) ^ 2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hnT : T ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hnx : x ≤ 2 * (n : ℝ) := by
    have hnT' : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnT
    linarith
  have hsqrtA : (A : ℝ) + 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
    have hA : ((A : ℝ) + 1) ^ 2 ≤ 2 * (n : ℝ) := by
      have : ((A : ℝ) + 1) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnA
      linarith
    have h := Real.sqrt_le_sqrt hA
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ (A : ℝ) + 1)] using h
  have hsqrtN : (Nat.sqrt (2 * n) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    simpa using (Real.nat_sqrt_le_real_sqrt (a := 2 * n))
  have hlog2n : 0 ≤ Real.log (2 * (n : ℝ)) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact Real.log_nonneg (by linarith)
  have hcoef : ((Nat.sqrt (2 * n) + A : ℕ) : ℝ) + 1 ≤ 2 * Real.sqrt (2 * (n : ℝ)) := by
    push_cast
    linarith
  have hcost :
      Real.log n + ((Nat.sqrt (2 * n) + A : ℕ) : ℝ) * Real.log (2 * (n : ℝ)) ≤
        (n : ℝ) * Real.log 4 / 5 := by
    calc
      _ ≤ (2 * Real.sqrt (2 * (n : ℝ))) * Real.log (2 * (n : ℝ)) := by
        have hmono := Real.log_le_log hn0 (by linarith : (n : ℝ) ≤ 2 * (n : ℝ))
        have hmul := mul_le_mul_of_nonneg_right hcoef hlog2n
        linarith
      _ ≤ (2 * Real.sqrt (2 * (n : ℝ))) * (Real.log 4 / 20 * Real.sqrt (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hx _ hnx) (by positivity)
      _ = (Real.log 4 / 10) * Real.sqrt (2 * (n : ℝ)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hn2.le]; ring
  have hupper := centralBinom_le_dyadic n (by omega)
  have hstrict := (Nat.four_pow_lt_mul_centralBinom n hn4).trans_le (Nat.mul_le_mul_left n hupper)
  have hstrictR : (4 : ℝ) ^ n <
      (n : ℝ) * ((2 * (n : ℝ)) ^ (Nat.sqrt (2 * n) + ((Ioc n (2*n)).filter Nat.Prime).card) * (4 : ℝ) ^ (2 * n / 3)) := by
    exact_mod_cast hstrict
  have hstrictLog := Real.log_lt_log (by positivity) hstrictR
  rw [Real.log_pow, Real.log_mul hn0.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hstrictLog
  have hthird : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    simpa using (Nat.cast_div_le (α := ℝ) (m := 2 * n) (n := 3))
  have hthirdLog := mul_le_mul_of_nonneg_right hthird hlog4.le
  have hl : 1 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  simp only [A,Nat.add_zero] at hcost
  push_cast at hstrictLog
  nlinarith only [hstrictLog,hcost,hthirdLog,mul_lt_mul_of_pos_left hl hn0,hn0]

lemma dense (D m : ℕ) : ∀ᶠ b : ℕ in atTop, ∃ R : ℕ, D ≤ R ∧ R^m ≤ b ∧
    b ≤ R * ((Ioc (b/2) b).filter Nat.Prime).card := by
  obtain ⟨T,hT⟩ := dense_even
  have ev : ∀ᶠ x : ℝ in atTop, (101 * Real.log x)^m ≤ x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (m : ℝ) (show (0:ℝ) < 1 by norm_num)).bound
      (show (0:ℝ) < 1 / 101 ^ m by positivity), eventually_ge_atTop (1:ℝ)] with x h u
    rw [Real.rpow_natCast,Real.rpow_one,Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg u) _),
      Real.norm_of_nonneg (by linarith : 0 ≤ x),one_div,inv_mul_eq_div,
      le_div_iff₀ (by positivity)] at h
    rwa [mul_pow,mul_comm]
  filter_upwards [eventually_ge_atTop (2*T+2),tendsto_natCast_atTop_atTop.eventually ev,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((D:ℝ)+1))] with b hb hpow hlog
  change (D:ℝ) + 1 ≤ Real.log b at hlog
  let R := ⌈100 * Real.log b⌉₊
  have l : 100 * Real.log b ≤ (R:ℝ) := Nat.le_ceil _
  have u : (R:ℝ) < 100 * Real.log b + 1 :=
    Nat.ceil_lt_add_one (by linarith [Nat.cast_nonneg (α := ℝ) D])
  have z : (0:ℝ) ≤ D := by positivity
  refine ⟨R,?_,?_,?_⟩
  · exact_mod_cast (show (D:ℝ) ≤ R by linarith)
  · have p : (R:ℝ)^m ≤ b :=
      (pow_le_pow_left₀ (by positivity) (show (R:ℝ) ≤ 101 * Real.log b by linarith) m).trans hpow
    exact_mod_cast p
  let n := b/2
  have e : 2*n ≤ b := by unfold n; omega
  have t := hT n (by unfold n; omega)
  have a : 100 * Real.log (2*n) ≤ (R:ℝ) := by
    have s : 2 * (n:ℝ) ≤ b := by exact_mod_cast e
    have p : (0:ℝ) < n := by exact_mod_cast (by unfold n; omega : 0 < n)
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) s) (by norm_num)) l
  have g : (b:ℝ) ≤ 3 * n := by exact_mod_cast (by unfold n; omega : b ≤ 3*n)
  have c : ((Ioc n (2*n)).filter Nat.Prime).card ≤ ((Ioc (b/2) b).filter Nat.Prime).card :=
    card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right e))
  have j := (g.trans t).trans (mul_le_mul_of_nonneg_right a (by positivity))
  exact le_trans (by exact_mod_cast j : b ≤ R * ((Ioc n (2*n)).filter Nat.Prime).card)
    (Nat.mul_le_mul_left R c)

/-- Uniform bounds for the signed derivatives of d/x² on [b/2,b]. -/
lemma reciprocal (k : ℕ) (d b : ℝ) (hp : 0 < b) (dp : 0 < d) :
    let F := fun (i : ℕ) (x : ℝ) => d * (i+1).factorial / x^(i+2)
    let C := ((k+1).factorial : ℝ)*2^(k+2)
    (∀ i < k, ∀ x ∈ Set.Icc (b/2) b, HasDerivAt (F i) (-F (i+1) x) x) ∧
    ∀ i ≤ k, ∀ x ∈ Set.Icc (b/2) b,
      d/b^2 ≤ F i x * b^i ∧ F i x * b^i ≤ C*(d/b^2) := by
  intro F C
  constructor
  · rintro i _ x ⟨l,_⟩
    have xp : 0 < x := by linarith
    have h := (hasDerivAt_const x (d * ((i+1).factorial : ℝ))).div
      ((hasDerivAt_id' x).pow (i+2)) (show x^(i+2) ≠ 0 by positivity)
    convert h using 1 <;> try rfl
    dsimp [F]
    rw [Nat.factorial_succ (i+1)]
    push_cast
    field_simp
    ring
  · rintro i ik x ⟨l,u⟩
    have xp : 0 < x := by linarith
    have a : (1 : ℝ) ≤ (i+1).factorial := by exact_mod_cast Nat.factorial_pos (i+1)
    have e : ((i+1).factorial : ℝ) ≤ (k+1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.succ_le_succ ik)
    have v : (b/x)^(i+2) ≤ (2 : ℝ)^(k+2) := calc
      _ ≤ (2:ℝ)^(i+2) := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ xp).mpr (by linarith)) _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have w : 1 ≤ (b/x)^(i+2) := one_le_pow₀ ((one_le_div xp).mpr u)
    rw [show F i x * b^i = (((i+1).factorial : ℝ) * (b/x)^(i+2)) * (d / b^2) by
          dsimp [F]; rw [div_pow,pow_add]; field_simp;rw [pow_add]]
    exact ⟨le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le a w),
      mul_le_mul_of_nonneg_right (mul_le_mul e v (by positivity) (by positivity)) (by positivity)⟩

lemma near_int {b d p : ℕ} (bp : 1 ≤ b) (lo : b/2 < p) (hi : p ≤ b)
    (hm : ∃ y : ℕ, y ≤ d ∧ d ≤ y + b ∧ p^2 ∣ y+p) :
    ∃ z : ℤ, |(d:ℝ) / (p:ℝ)^2 - z| ≤ 4 / b := by
  obtain ⟨y,u,v,z,e⟩ := hm
  have ps : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have bs : (0:ℝ) < b := by exact_mod_cast bp
  have a : (b:ℝ)^2 ≤ 4*(p:ℝ)^2 := by
    have h : (b:ℝ) ≤ 2*p := by exact_mod_cast (by omega : b ≤ 2*p)
    nlinarith
  have x : (p:ℝ)^2*z ≤ d+b := by exact_mod_cast (by omega : p^2*z ≤ d+b)
  have w : (d:ℝ) ≤ (p:ℝ)^2*z+b := by exact_mod_cast (by omega : d ≤ p^2*z+b)
  refine ⟨z,?_⟩
  push_cast
  rw [div_sub' (by positivity : (p:ℝ)^2 ≠ 0),abs_div,abs_of_pos (by positivity : (0:ℝ) < (p:ℝ)^2),
    div_le_div_iff₀ (by positivity) bs]
  have g : |(d:ℝ)-(p:ℝ)^2*z| ≤ b := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right g bs.le]

/-- An elementary superpolynomial bound using just the dyadic congruences. -/
theorem escape (m : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ d : ℕ, b^2 < d →
    (∀ p ∈ (Ioc (b/2) b).filter Nat.Prime,
      ∃ y : ℕ, y ≤ d ∧ d ≤ y+b ∧ p^2 ∣ y+p) → b^m < d := by
  let k := 2*m
  let C : ℝ := ((k+1).factorial : ℝ)*2^(k+2)
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos (k+1)) (one_le_pow₀ (by norm_num))
  obtain ⟨H,hH⟩ := exists_nat_ge (8*C*(2^k*4))
  have hh : 0 < H := by exact_mod_cast (show (0:ℝ) < H from lt_of_lt_of_le (by positivity) hH)
  filter_upwards [dense (max 16 (H*8)) (4*3^k),eventually_ge_atTop 5,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*C))] with b hd l u
  change 4*C ≤ b at u
  intro d big witnesses
  by_contra! small
  obtain ⟨R,r,bound,many⟩ := hd
  have bp : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have dp : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨der,bd⟩ := reciprocal k d b bp dp
  apply descent k b R H C ((d:ℝ)/b^2) 4 b
    (fun i x => (d:ℝ) * (i+1).factorial / x^(i+2))
    ((Ioc (b/2) b).filter Nat.Prime) (by omega) hc (by norm_num) hh
    (by omega) (by omega) bound hH _ _ der bd many
  · intro p hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have bl : (b:ℝ) < 2*p := by exact_mod_cast (by omega : b < 2*p)
    refine ⟨hi,⟨by linarith,by exact_mod_cast hi⟩,?_⟩
    simpa using near_int (by omega : 1 ≤ b) lo hi (witnesses p hp)
  · have t : 1 < (d:ℝ)/b^2 := (one_lt_div (by positivity)).mpr (by exact_mod_cast big)
    have h5 : (5:ℝ) ≤ b := by exact_mod_cast l
    nlinarith
  · have b1 : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
    have s : (d:ℝ) ≤ (b:ℝ)^m := by exact_mod_cast small
    rw [show k = 2*m by rfl, pow_mul,Real.sq_sqrt bp.le,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (u.trans (by nlinarith : (b:ℝ) ≤ (b:ℝ)^2)) dp.le).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right s (by positivity))

/-- Telescoping in the centered variable, which drops by two at each step. -/
lemma centered {c d : ℕ} (cd : c < d) (Y h : ℚ)
    (ey : Y = c + (d:ℚ)) (eh : h = d + 1 - (c:ℚ)) (f g : ℚ → ℚ)
    (diff : ∀ t, f t = g (t-1) - g (t+1)) :
    (∑ x ∈ Icc c d, f (Y-2*x)) = g (-h) - g h := by
  let F (x : ℕ) := g (Y - 2*x + 1)
  rw [show Icc c d = Ico c (d+1) by ext; simp]
  calc
    _ = ∑ x ∈ Ico c (d+1), (F (x+1) - F x) := by
      refine sum_congr rfl fun x _ => ?_
      unfold F
      rw [diff,Nat.cast_add,Nat.cast_one,show Y-2*((x:ℚ)+1)+1 = Y-2*x-1 by ring]
    _ = _ := by
      rw [sum_Ico_sub F (by omega)]
      unfold F
      push_cast
      rw [show Y-2*((d:ℚ)+1)+1 = -h by linarith,show Y-2*c+1 = h by linarith]

/- A rational test involving just the small deficit, the length and one integer.
The discrepancy after the second moment is exactly a positive fourth moment. -/
set_option maxHeartbeats 1100000 in
lemma narrow {c d : ℕ} (hc : 1 ≤ c) (cd : c < d) (Y h δ : ℚ)
    (ey : Y = c + (d:ℚ)) (eh : h = d + 1 - (c:ℚ))
    (ed : δ = ∑ x ∈ Icc c d, (x:ℚ)⁻¹) :
    let e := Y*δ-2*h
    let w := 3*Y^2*e - 2*h*(h^2-1)
    0 < w ∧ w ≤ 3*(h-1)^2*e := by
  intro e w
  let t (x : ℕ) := Y-2*(x:ℚ)
  let S := Icc c d
  have y : 0 < Y := by
    rw [ey]
    have : (0:ℚ) < c := by exact_mod_cast hc
    positivity
  have card : (S.card : ℚ) = h := by
    unfold S
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,eh]
  have odd1 : (∑ x ∈ S, t x) = 0 := by
    have l := centered cd Y h ey eh (fun t => t) (fun z => -z^2/4) (by intro; ring)
    exact l.trans (by ring)
  have second : (∑ x ∈ S, t x ^ 2) = h*(h^2-1)/3 := by
    have l := centered cd Y h ey eh (fun t => t^2) (fun z => -(z^3-z)/6) (by intro; ring)
    exact l.trans (by ring)
  have odd3 : (∑ x ∈ S, t x ^ 3) = 0 := by
    have l := centered cd Y h ey eh (fun t => t^3) (fun z => -(z^4-2*z^2)/8) (by intro; ring)
    exact l.trans (by ring)
  have xp (x : ℕ) (hx : x ∈ S) : (0:ℚ) < x :=
    by exact_mod_cast (show 0 < x from hc.trans (mem_Icc.mp hx).1)
  have sqsum : (∑ x ∈ S, t x ^ 2 / (x:ℚ)) = Y*e := calc
    _ = ∑ x ∈ S, (Y^2*(x:ℚ)⁻¹ - 2*Y - 2*t x) := by
      refine sum_congr rfl fun x hx => ?_
      have := xp x hx
      unfold t
      field_simp
    _ = _ := by
      rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card,← mul_sum,odd1]
      rw [show (∑ x ∈ S, (x:ℚ)⁻¹) = δ from ed.symm]
      change Y^2*δ - h*(2*Y) - 2*0 = Y*e
      unfold e
      ring
  have fourth : 3*(∑ x ∈ S, t x ^ 4 / (x:ℚ)) = Y*w := calc
    _ = 3*(∑ x ∈ S, (Y^2 * (t x ^ 2 / (x:ℚ)) - 2*Y*t x^2 - 2*t x^3)) := by
      congr 1
      refine sum_congr rfl fun x hx => ?_
      have := xp x hx
      unfold t
      field_simp
    _ = _ := by
      rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,sqsum,second,odd3]
      unfold w
      ring
  have lo : 0 < ∑ x ∈ S, t x ^ 4 / (x:ℚ) := by
    apply sum_pos' (by intro x hx; positivity)
    have u : 0 < t c := by unfold t; rw [ey]; linarith [show (c:ℚ) < d by exact_mod_cast cd]
    have v : (0:ℚ) < c := by exact_mod_cast hc
    exact ⟨c,mem_Icc.mpr ⟨le_rfl,cd.le⟩,by positivity⟩
  have upper : (∑ x ∈ S, t x ^ 4 / (x:ℚ)) ≤ (h-1)^2 * (Y*e) := by
    rw [← sqsum,mul_sum]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨a,b⟩ := mem_Icc.mp hx
    have u : (c:ℚ) ≤ x := by exact_mod_cast a
    have v : (x:ℚ) ≤ d := by exact_mod_cast b
    have l : t x ^ 2 ≤ (h-1)^2 := by
      unfold t
      nlinarith only [mul_nonneg (show 0 ≤ h-1-(Y-2*x) by linarith)
        (show 0 ≤ h-1+(Y-2*x) by linarith)]
    rw [← mul_div_assoc,show t x ^ 4 = t x ^ 2 * t x ^ 2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right l (sq_nonneg _)) (xp x hx).le
  constructor
  · exact pos_of_mul_pos_right (by rw [← fourth]; positivity : 0 < Y*w) y.le
  · apply le_of_mul_le_mul_left _ y
    linarith only [fourth,upper]

/-- Superpolynomial separation from dyadic congruences alone.
This holds for every fixed exponent, independently of the total. -/
def H1 : Prop := ∀ m : ℕ, ∀ᶠ b : ℕ in atTop, ∀ d : ℕ, b^2 < d →
    (∀ p ∈ (Ioc (b/2) b).filter Nat.Prime,
      ∃ y : ℕ, y ≤ d ∧ d ≤ y+b ∧ p^2 ∣ y+p) → b^m < d

/-- Remaining one-block test. Only the lower harmonic sum occurs.
The positive error after the quadratic correction has to fit into
a fourth-moment window. -/
def H2 : Prop := ∃ K B : ℕ, ∀ a b N h Z : ℕ,
    1 ≤ a → 2*a ≤ b → 2 ≤ N → 2 ≤ h → 2*h < b → h < Z → Odd (Z+h) →
    let δ := (N:ℚ) - ∑ x ∈ Icc a b, (x:ℚ)⁻¹
    let e := (Z:ℚ)*δ - 2*h
    let w := 3*(Z:ℚ)^2*e - 2*h*((h:ℚ)^2-1)
    0 < δ → (b:ℚ)^K*δ < 1 → 0 < w → w ≤ 3*((h:ℚ)-1)^2*e → b ≤ B

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R6_H2_R1.H2 := by
  rintro sep ⟨K,B,gap⟩
  obtain ⟨T,t⟩ := eventually_atTop.mp (sep (K+2))
  refine ⟨1,max T B,?_⟩
  intro a b c d N ha hab bc cd short far hn total
  by_cases sb : b < T
  · omega
  have height : b^(K+2) < d := by
    apply t b (by omega) d (by simpa using far)
    intro p hp
    obtain ⟨⟨lo,hi⟩,pp⟩ := mem_filter.mp hp |>.imp_left mem_Ioc.mp
    obtain ⟨y,u,m⟩ := Erdos288Dyadic.matches_dyadic_prime
      (a := a) (N := N) ⟨ha,by omega,bc,cd.le,total⟩ hab short pp lo hi
    obtain ⟨l,v⟩ := mem_Icc.mp u
    exact ⟨y,v,by omega,m⟩
  let h := d-c+1
  let δ := (N:ℚ) - ∑ x ∈ Icc a b, (x:ℚ)⁻¹
  have hd : δ = ∑ x ∈ Icc c d, (x:ℚ)⁻¹ := by unfold δ; linarith
  have hp : 0 < δ := by
    rw [hd]
    refine sum_pos (fun x u => ?_) ⟨c,mem_Icc.mpr ⟨le_rfl,cd.le⟩⟩
    have : 0 < x := by have := (mem_Icc.mp u).1; omega
    positivity
  have hsmall : (b:ℚ)^K * δ < 1 := by
    have hb : 2 ≤ b := by omega
    have h1 : 1 ≤ b^K := Nat.one_le_pow _ _ (by omega)
    have h2 : b^K * h < c := by
      rw [pow_add,pow_two] at height
      have h3 : b^K * b + b ≤ b^K * (b*b) := by
        nlinarith only [Nat.mul_le_mul_left (b^K*b) hb, Nat.mul_le_mul_right b h1]
      have h4 := Nat.mul_le_mul_left (b^K) (show h ≤ b by unfold h; omega)
      omega
    have up : δ ≤ (h:ℚ)/c := by
      rw [hd,div_eq_mul_inv]
      have hc : (Icc c d).card = h := by rw [Nat.card_Icc]; unfold h; omega
      rw [← hc,← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun x hx => ?_
      exact (inv_anti₀ (by exact_mod_cast (by omega : 0 < c) : (0:ℚ) < c)
        (by exact_mod_cast (mem_Icc.mp hx).1))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left up (by positivity))
    rw [← mul_div_assoc,div_lt_iff₀ (by exact_mod_cast (by omega : 0 < c) : (0:ℚ)<c),one_mul]
    exact_mod_cast h2
  have hh : (h:ℚ) = d+1-(c:ℚ) := by
    unfold h
    rw [Nat.cast_add,Nat.cast_sub cd.le,Nat.cast_one]
    ring
  have win := narrow (by omega : 1 ≤ c) cd ((c+d : ℕ):ℚ) h δ (by simp) hh hd
  exact le_max_of_le_right (gap a b N h (c+d) ha hab hn (by unfold h; omega) short
    (by unfold h; omega) ⟨d,by unfold h;omega⟩ hp hsmall win.1 win.2)

theorem H1_holds : H1 := escape

end OMA.R_Erdos288_erdos_288_R6_H2_R1_H2_R1
