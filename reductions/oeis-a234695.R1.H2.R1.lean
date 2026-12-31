import OMAReductions.R_oeis_a234695_R1
import Mathlib

-- Reduction oeis-a234695.R1.H2.R1 of step oeis-a234695.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a234695_R1_H2_R1

-- Odd levels and a sieve at the cube root
--
-- Write R(i) = π(π(i)) and U(i) = floor((i - π(i))/2).
-- The jump of R singles out prime q with prime rank. Except at q = 3
-- the shift is the odd level Y(q) = 2 U(q)+1. Rank jumps contributing
-- at positive levels have distinct Y. The jumps of U visit all the
-- positive levels, with π(Y(x))-1 odd primes among them.
--
-- For x = z³ and W(i) = U(x) R(i) - R(x) U(i), summation by parts
-- turns the count into the main term D and the sum of W times the
-- jumps of the odd-prime indicator. The two hypotheses estimate
-- different parts of that signed sum, averaged over n ≤ z ≤ 2n.
--
-- H1 involves divisibility progressions weighted by the Möbius
-- function. Their sum sifts every prime divisor through z.
-- H2 involves the complementary products a b with z < a < b,
-- a ≤ sqrt x and b ≤ z². These are the only surviving composites
-- apart from squares. The proof pays for squares by an injection
-- into their roots and for small primes by an injection into levels.
--
-- If the prime hits were bounded, at some x in every good window
-- D would be at most a fixed multiple of x sqrt x. Chebyshev gives
-- x^5 ≤ 36^6 π(x)^6 and then x^55 ≤ const D^36. This bounds x.
--
-- The fixed-cutoff lemmas record a separate unconditional result
-- and the obstruction to scaling the same progression to z.
-- The inclusive rank calculation also occurs in the proof library
-- as primeCounting_nth_prime for Erdos218.erdos_218.variants.ge.R2.H2.R1.H2.
-- Here it follows from Nat.primeCounting'_nth_eq in Mathlib.

open Finset
open scoped Classical

/-- A signed sum over divisibility progressions on arbitrarily late windows. -/
def H1 : Prop :=
  let U := fun i : ℕ => (i - i.primeCounting)/2
  let R := fun i : ℕ => i.primeCounting.primeCounting
  let Y := fun i => 2 * U i + 1
  let D := fun z : ℕ =>
    let x := z^3
    (R x : ℝ) * ((Y x).primeCounting - 1 : ℕ)
  let A := fun z : ℕ =>
    let x := z^3
    let W := fun i => (U x : ℝ) * R i - (R x : ℝ) * U i
    let S := (Icc 1 x).filter (fun d => d ∣ z.factorial)
    let T := fun d i => if 1 < Y i ∧ d ∣ Y i then (1:ℝ) else 0
    ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) *
      (∑ i ∈ range x, W i * (T d (i+1) - T d i))
  ∀ m : ℕ, ∃ n ≥ m, 3 * (∑ z ∈ Icc n (2*n), A z) ≤ ∑ z ∈ Icc n (2*n), D z

/-- A one-sided bilinear bound restricted to the distinct-factor region. -/
def H2 : Prop :=
  let U := fun i : ℕ => (i - i.primeCounting)/2
  let R := fun i : ℕ => i.primeCounting.primeCounting
  let Y := fun i => 2 * U i + 1
  let D := fun z : ℕ =>
    let x := z^3
    (R x : ℝ) * ((Y x).primeCounting - 1 : ℕ)
  let B := fun z : ℕ =>
    let x := z^3
    let W := fun i => (U x : ℝ) * R i - (R x : ℝ) * U i
    let P := ((Icc (z+1) x.sqrt) ×ˢ (Icc (z+1) (z^2))).filter
      (fun p => p.1 < p.2 ∧ p.1.Prime ∧ p.2.Prime ∧ p.1*p.2 ≤ x)
    let T := fun (p : ℕ × ℕ) i => if Y i = p.1*p.2 then (1:ℝ) else 0
    ∑ p ∈ P, ∑ i ∈ range x, W i * (T p i - T p (i+1))
  ∃ m : ℕ, ∀ n ≥ m, 3 * (∑ z ∈ Icc n (2*n), B z) ≤ ∑ z ∈ Icc n (2*n), D z

lemma stepP (n : ℕ) : (n+1).primeCounting = n.primeCounting +
    if (n+1).Prime then 1 else 0 := Nat.count_succ Nat.Prime (n+1)

lemma rank_le (n : ℕ) : n.primeCounting ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [stepP]; split <;> omega

lemma prime_rank_ge {n : ℕ} (h : 2 ≤ n) : 1 ≤ n.primeCounting :=
  le_trans (by decide : 1 ≤ Nat.primeCounting 2) (Nat.monotone_primeCounting h)

lemma level_mono : Monotone (fun i : ℕ => (i - i.primeCounting)/2) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [stepP]
  split <;> omega

lemma index_of_prime (p : ℕ) (hp : p.Prime) :
    (Nat.nth Nat.Prime (p-1)).primeCounting = p := by
  have hb := hp.two_le
  have hi : Nat.count Nat.Prime (Nat.nth Nat.Prime (p-1)) = p-1 :=
    Nat.primeCounting'_nth_eq _
  change Nat.count Nat.Prime (_+1) = p
  rw [Nat.count_succ, hi, if_pos (Nat.prime_nth_prime _)]
  omega

-- Related fixed-cutoff observation in Yi Yu, aiXiv 2612.02055.
lemma sieve (B M : ℕ) : ∃ q > M, Nat.Prime q ∧ (Nat.primeCounting q).Prime ∧
    B < (q - Nat.primeCounting q + 1).minFac := by
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (M+B)
    (Nat.factorial_pos B).ne' (Nat.coprime_one_left _)
  let q := Nat.nth Nat.Prime (p-1)
  have hq : q.Prime := Nat.prime_nth_prime _
  have hr : q.primeCounting = p := index_of_prime p hpr
  have hqp : p < q := by
    have h := Nat.add_two_le_nth_prime (p-1)
    exact lt_of_lt_of_le (by omega) h
  refine ⟨q, by omega, hq, hr.symm ▸ hpr, ?_⟩
  rw [hr]
  let d := (q - p + 1).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hd₂ := hd.two_le
  by_contra! hle
  have h₁ : d ∣ p-1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp
      (Nat.ModEq.of_dvd (Nat.dvd_factorial hd.pos hle) hmod.symm)
  have h₂ : d ∣ q-p+1 := Nat.minFac_dvd _
  have hdq : d ∣ q := by
    convert Nat.dvd_add h₁ h₂ using 1
    omega
  have he := (hq.dvd_iff_eq hd.ne_one).mp hdq
  change d ≤ B at hle
  omega

lemma factorial_cubic {z : ℕ} (h : 6 ≤ z) : z^3 ≤ z.factorial := by
  induction z, h using Nat.le_induction with
  | base => decide
  | succ z hz ih =>
    have h₁ : z+1 ≤ 2*z := by omega
    have h₂ : (z+1)^2 ≤ z^3 := calc
      _ ≤ (2*z)^2 := Nat.pow_le_pow_left h₁ _
      _ = 4*z^2 := by ring
      _ ≤ z*z^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    rw [Nat.factorial_succ, show (z+1)^3 = (z+1)*(z+1)^2 by ring]
    exact Nat.mul_le_mul_left _ (h₂.trans ih)

lemma no_factorial_rank (q z : ℕ) (hz : 6 ≤ z) (hq : q ≤ z^3)
    (hp : q.primeCounting.Prime) : ¬q.primeCounting ≡ 1 [MOD z.factorial] := by
  intro hm
  have hl := hp.two_le
  have hd := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q.primeCounting)).mp hm.symm
  have he := Nat.le_of_dvd (by omega : 0 < q.primeCounting - 1) hd
  have := factorial_cubic hz
  have := rank_le q
  omega

lemma nextLevel (i : ℕ) :
    (i+1 - (i+1).primeCounting)/2 = (i - i.primeCounting)/2 ∨
    (i+1 - (i+1).primeCounting)/2 = (i - i.primeCounting)/2 + 1 := by
  rw [stepP]
  split <;> omega

lemma nextRank (i : ℕ) :
    (i+1).primeCounting.primeCounting = i.primeCounting.primeCounting +
      if (i+1).Prime ∧ (i+1).primeCounting.Prime then 1 else 0 := by
  by_cases hp : (i+1).Prime
  · rw [stepP i, if_pos hp, stepP i.primeCounting]
    simp [hp]
  · rw [stepP i, if_neg hp, if_neg (by simp [hp])]
    simp

lemma odd_at_rank {q : ℕ} (h : q.Prime) (hr : q.primeCounting.Prime)
    (hg : 1 < 2 * ((q - q.primeCounting)/2) + 1) :
    2 * ((q - q.primeCounting)/2) = q - q.primeCounting ∧ 5 ≤ q := by
  have h₄ : q ≥ 5 := by
    by_contra! hc
    interval_cases q <;> revert h hr hg <;> decide
  refine ⟨?_,h₄⟩
  have h₃ := Nat.monotone_primeCounting h₄
  have hπ : Nat.primeCounting 5 = 3 := by decide
  rcases h.eq_two_or_odd with hq | hq <;> rcases hr.eq_two_or_odd with hp | hp <;> omega

lemma rank_separated {q r : ℕ} (hqr : q < r)
    (hq : q.Prime) (hqp : q.primeCounting.Prime)
    (hr : r.Prime) (hrp : r.primeCounting.Prime)
    (h₁ : 1 < 2 * ((q - q.primeCounting)/2) + 1)
    (h₂ : 1 < 2 * ((r - r.primeCounting)/2) + 1) :
    2 * ((q - q.primeCounting)/2) + 1 < 2 * ((r - r.primeCounting)/2) + 1 := by
  obtain ⟨eq,hq₅⟩ := odd_at_rank hq hqp h₁
  obtain ⟨er,_⟩ := odd_at_rank hr hrp h₂
  have hm : Monotone (fun n : ℕ => n - n.primeCounting) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [stepP]
    split <;> omega
  have ht : q+1 - (q+1).primeCounting ≤ r-r.primeCounting := hm hqr
  have hn : ¬(q+1).Prime := by
    intro hp
    have := hp.eq_two_or_odd
    have := hq.eq_two_or_odd
    omega
  rw [stepP, if_neg hn] at ht
  have := rank_le q
  omega

lemma two_large {y z : ℕ} (hy : 1 < y) (hsize : y ≤ z^3) (hn : ¬y.Prime)
    (hf : ∀ d : ℕ, 2 ≤ d → d ≤ z → d < y → ¬d ∣ y) :
    ∃ a b : ℕ, z < a ∧ z < b ∧ a.Prime ∧ b.Prime ∧ y = a*b := by
  let a := y.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have had : a ∣ y := Nat.minFac_dvd _
  have halt : a < y := by
    obtain ⟨d,hd,hd₂,hdy⟩ := (Nat.not_prime_iff_exists_dvd_lt hy).mp hn
    exact lt_of_le_of_lt (Nat.minFac_le_of_dvd hd₂ hd) hdy
  have haz : z < a := lt_of_not_ge (fun hh => hf a ha.two_le hh halt had)
  obtain ⟨b,hb⟩ := had
  have hb₂ : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp at hb <;> omega
  have hab : a ≤ b := Nat.minFac_le_of_dvd hb₂ (hb ▸ Nat.dvd_mul_left b a)
  refine ⟨a,b,haz,lt_of_lt_of_le haz hab,ha,?_,hb⟩
  by_contra hbp
  have hma : a ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd _) (by rw [hb]; exact Nat.dvd_mul_left _ _))
  have hsq : a^2 ≤ b := le_trans (Nat.pow_le_pow_left hma 2)
    (Nat.minFac_sq_le_self (by omega) hbp)
  have hc : a^3 ≤ z^3 := calc
    a^3 = a * a^2 := by ring
    _ ≤ a*b := Nat.mul_le_mul_left _ hsq
    _ = y := hb.symm
    _ ≤ z^3 := hsize
  exact (not_lt_of_ge hc) (Nat.pow_lt_pow_left haz (by decide))

lemma clean_pair {a b z : ℕ} (ha : a.Prime) (hb : b.Prime) (haz : z < a) (hbz : z < b) :
    1 < a*b ∧ ∀ d : ℕ, 2 ≤ d → d ≤ z → ¬d ∣ a*b := by
  refine ⟨one_lt_mul_of_lt_of_le ha.one_lt hb.one_lt.le, ?_⟩
  intro d hd hdz hdvd
  have hf := Nat.minFac_prime (by omega : d ≠ 1)
  have hle := Nat.minFac_le (by omega : 0 < d)
  rcases hf.dvd_mul.mp (dvd_trans (Nat.minFac_dvd _) hdvd) with h | h
  · have he := (ha.dvd_iff_eq hf.ne_one).mp h
    omega
  · have he := (hb.dvd_iff_eq hf.ne_one).mp h
    omega

lemma sift_survivor {y z : ℕ} (hy : 1 < y) (hsize : y ≤ z^3)
    (hn : ¬ y.Prime) (hf : ∀ d : ℕ, 2 ≤ d → d ≤ z → ¬d ∣ y)
    (hno : ¬ ∃ a b : ℕ, z < a ∧ a < b ∧ a.Prime ∧ b.Prime ∧ y = a*b) :
    ∃ a : ℕ, y = a*a := by
  obtain ⟨a,b,ha,hb,hpa,hpb,he⟩ :=
    two_large hy hsize hn (fun d hd hz _ => hf d hd hz)
  rcases lt_trichotomy a b with hl | heq | hg
  · exact (hno ⟨a,b,ha,hl,hpa,hpb,he⟩).elim
  · exact ⟨a, by rw [he,heq]⟩
  · exact (hno ⟨b,a,hb,hg,hpb,hpa,he.trans (Nat.mul_comm _ _)⟩).elim

lemma defect (z y : ℕ) (hy : y ≤ z^3) :
  let F : ℕ → ℝ := fun y : ℕ =>
      if 1 < y ∧ (∀ d : ℕ, 2 ≤ d → d ≤ z → ¬d ∣ y) then 1 else 0
  let G : ℕ → ℝ := fun y : ℕ =>
      if ∃ a b : ℕ, z < a ∧ a < b ∧ a.Prime ∧ b.Prime ∧ y = a*b then 1 else 0
  let e := (if y.Prime then (1:ℝ) else 0) - F y + G y
  (0 < e → e ≤ 1 ∧ y ≤ z) ∧
    (e < 0 → -1 ≤ e ∧ 1 < y ∧ y = y.sqrt * y.sqrt) := by
  dsimp only
  by_cases hp : y.Prime
  · have hn : ¬∃ a b : ℕ, z < a ∧ a < b ∧ a.Prime ∧ b.Prime ∧ y = a*b := by
      rintro ⟨a,b,_,_,ha,hb,rfl⟩
      exact Nat.not_prime_mul ha.ne_one hb.ne_one hp
    rw [if_pos hp, if_neg hn]
    split
    · norm_num
    · next h =>
      have hz : y ≤ z := by
        by_contra! hlt
        refine h ⟨hp.one_lt, ?_⟩
        intro d hd hdz hdvd
        have he := (hp.dvd_iff_eq (by omega)).mp hdvd
        omega
      norm_num [hz]
  · rw [if_neg hp]
    by_cases hg : ∃ a b : ℕ, z < a ∧ a < b ∧ a.Prime ∧ b.Prime ∧ y = a*b
    · rw [if_pos hg]
      obtain ⟨a,b,haz,hab,ha,hb,rfl⟩ := hg
      rw [if_pos (clean_pair ha hb haz (haz.trans hab))]
      norm_num
    · rw [if_neg hg]
      split
      · next h =>
        obtain ⟨a,he⟩ := sift_survivor h.1 hy hp h.2 hg
        have hs : y = y.sqrt * y.sqrt := by rw [he, Nat.sqrt_eq]
        norm_num
        exact ⟨h.1, hs⟩
      · norm_num

open ArithmeticFunction in
lemma moebius_orthogonal (n : ℕ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ)) = if n = 1 then (1:ℝ) else 0 := by
  have ht := DFunLike.congr_fun moebius_mul_coe_zeta n
  rw [coe_mul_zeta_apply, one_apply] at ht
  exact_mod_cast ht

lemma no_small_iff (z y : ℕ) :
    (∀ d : ℕ, 2 ≤ d → d ≤ z → ¬d ∣ y) ↔ y.gcd z.factorial = 1 := by
  constructor
  · intro h
    by_contra hn
    have hp := Nat.minFac_prime hn
    obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp (Nat.minFac_dvd (y.gcd z.factorial))
    exact h _ hp.two_le (hp.dvd_factorial.mp hb) ha
  · intro he d hd hdz hdvd
    have ht := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega : 0 < d) hdz)
    rw [he] at ht
    have := Nat.le_of_dvd (by decide : 0 < 1) ht
    omega

lemma linear_sieve (z x y : ℕ) (hy : y ≤ x) :
    (if 1 < y ∧ (∀ d : ℕ, 2 ≤ d → d ≤ z → ¬d ∣ y) then (1:ℝ) else 0) =
      ∑ d ∈ (Icc 1 x).filter (fun d => d ∣ z.factorial),
        (ArithmeticFunction.moebius d : ℝ) * (if 1 < y ∧ d ∣ y then 1 else 0) := by
  by_cases ht : 1 < y
  · have hg := Nat.gcd_pos_of_pos_left z.factorial (by omega : 0 < y)
    have hf : ((Icc 1 x).filter (fun d => d ∣ z.factorial)).filter (fun d => d ∣ y) =
        (y.gcd z.factorial).divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨_,hdf⟩,hdy⟩
        exact ⟨⟨hdy,hdf⟩, hg.ne'⟩
      · rintro ⟨⟨hdy,hdf⟩,_⟩
        have h₁ := Nat.pos_of_dvd_of_pos hdy (by omega : 0 < y)
        have h₂ := Nat.le_of_dvd (by omega : 0 < y) hdy
        exact ⟨⟨⟨h₁,h₂.trans hy⟩,hdf⟩,hdy⟩
    simp only [ht, true_and, no_small_iff, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, hf, moebius_orthogonal]
  · simp [ht]

lemma unique_pair {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (hab : a < b) (hcd : c < d) (he : a*b = c*d) : (c,d) = (a,b) := by
  have hv : a ∣ c*d := he ▸ Nat.dvd_mul_right _ _
  rcases ha.dvd_mul.mp hv with h | h
  · have heq := (hc.dvd_iff_eq ha.ne_one).mp h
    subst c
    rw [Nat.eq_of_mul_eq_mul_left ha.pos he]
  · have heq := (hd.dvd_iff_eq ha.ne_one).mp h
    subst d
    rw [Nat.mul_comm c a] at he
    have hbc := Nat.eq_of_mul_eq_mul_left ha.pos he
    omega

lemma bilinear_sieve (z y : ℕ) (hy : y ≤ z^3) :
    let x := z^3
    let P := ((Icc (z+1) x.sqrt) ×ˢ (Icc (z+1) (z^2))).filter
      (fun p => p.1 < p.2 ∧ p.1.Prime ∧ p.2.Prime ∧ p.1*p.2 ≤ x)
    (if ∃ a b : ℕ, z < a ∧ a < b ∧ a.Prime ∧ b.Prime ∧ y = a*b then (1:ℝ) else 0) =
      ∑ p ∈ P, (if y = p.1*p.2 then (1:ℝ) else 0) := by
  intro x P
  split
  · next h =>
    obtain ⟨a,b,hz,hab,ha,hb,rfl⟩ := h
    have has : a ≤ x.sqrt := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hab.le).trans hy)
    have hbs : b ≤ z^2 := by
      by_contra! hg
      have he : z*b < a*b := Nat.mul_lt_mul_of_pos_right hz hb.pos
      have : z^3 ≤ z*b := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hg.le
      omega
    have hm : (a,b) ∈ P := mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hz,has⟩,mem_Icc.mpr ⟨hz.trans hab,hbs⟩⟩,hab,ha,hb,hy⟩
    rw [sum_eq_single_of_mem (a,b) hm]
    · simp
    · rintro ⟨c,d⟩ hp hne
      obtain ⟨_,hcd,hc,hd,_⟩ := mem_filter.mp hp
      exact if_neg (fun he => hne (unique_pair ha hc hd hab hcd he))
  · next hn =>
    symm
    apply sum_eq_zero
    rintro ⟨a,b⟩ hp
    obtain ⟨h,hlt,ha,hb,_⟩ := mem_filter.mp hp
    have haz : z < a := (mem_Icc.mp (mem_product.mp h).1).1
    exact if_neg (fun he => hn ⟨a,b,haz,hlt,ha,hb,he⟩)

lemma linear_weight (z : ℕ) (W : ℕ → ℝ) (Y : ℕ → ℕ) (h : ∀ i ≤ z^3, Y i ≤ z^3) :
    let F : ℕ → ℝ := fun y : ℕ =>
      if 1 < y ∧ (∀ d : ℕ, 2 ≤ d → d ≤ z → ¬d ∣ y) then 1 else 0
    let S := (Icc 1 (z^3)).filter (fun d => d ∣ z.factorial)
    let T := fun d i => if 1 < Y i ∧ d ∣ Y i then (1:ℝ) else 0
    (∑ i ∈ range (z^3), W i * (F (Y (i+1)) - F (Y i))) =
    ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) *
      (∑ i ∈ range (z^3), W i * (T d (i+1) - T d i)) := by
  intro F S T
  have hl : ∀ i ≤ z^3, F (Y i) = ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) * T d i :=
    fun i hi => linear_sieve z (z^3) (Y i) (h i hi)
  simp only [mul_sum]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i hi
  have hil := mem_range.mp hi
  rw [hl _ hil, hl i hil.le, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro d _
  ring

lemma product_weight (z : ℕ) (W : ℕ → ℝ) (Y : ℕ → ℕ) (h : ∀ i ≤ z^3, Y i ≤ z^3) :
    let G : ℕ → ℝ := fun y : ℕ =>
      if ∃ a b : ℕ, z < a ∧ a < b ∧ a.Prime ∧ b.Prime ∧ y = a*b then 1 else 0
    let x := z^3
    let P := ((Icc (z+1) x.sqrt) ×ˢ (Icc (z+1) (z^2))).filter
      (fun p => p.1 < p.2 ∧ p.1.Prime ∧ p.2.Prime ∧ p.1*p.2 ≤ x)
    let T := fun (p : ℕ × ℕ) i => if Y i = p.1*p.2 then (1:ℝ) else 0
    (∑ i ∈ range x, W i * (G (Y i) - G (Y (i+1)))) =
      ∑ p ∈ P, ∑ i ∈ range x, W i * (T p i - T p (i+1)) := by
  intro G x P T
  have hg : ∀ i ≤ x, G (Y i) = ∑ p ∈ P, T p i :=
    fun i hi => bilinear_sieve z (Y i) (h i hi)
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro i hi
  have hil := mem_range.mp hi
  rw [hg i hil.le, hg _ hil, ← sum_sub_distrib, mul_sum]

lemma odd_count_succ (u : ℕ) :
    (2*(u+1)+1).primeCounting - 1 =
      ((2*u+1).primeCounting - 1) + if (2*(u+1)+1).Prime then 1 else 0 := by
  by_cases hu : u = 0
  · subst u
    decide
  have h₁ := prime_rank_ge (by omega : 2 ≤ 2*u+1)
  have h₂ : ¬(2*u+1+1).Prime := by
    intro hp
    rcases hp.eq_two_or_odd with hh | hh <;> omega
  rw [show 2*(u+1)+1 = 2*u+1+1+1 by omega, stepP, stepP (2*u+1), if_neg h₂]
  split <;> omega

lemma count_levels (U : ℕ → ℕ) (hU : U 0 = 0)
    (h : ∀ i, U (i+1) = U i ∨ U (i+1) = U i + 1) (x : ℕ) :
    ∑ i ∈ range x, ((U (i+1) : ℝ) - U i) * (if (2*U (i+1)+1).Prime then 1 else 0) =
      (((2*U x+1).primeCounting - 1 : ℕ) : ℝ) := by
  let F := fun i => (((2*U i+1).primeCounting - 1 : ℕ) : ℝ)
  have hF : F 0 = 0 := by simp [F, hU]
  calc
    _ = ∑ i ∈ range x, (F (i+1) - F i) := by
      apply sum_congr rfl
      intro i _
      unfold F
      rcases h i with e | e
      · simp [e]
      · rw [e, odd_count_succ]
        split <;> push_cast <;> ring
    _ = _ := by rw [sum_range_sub, hF, sub_zero]

lemma path_identity (R U J : ℕ → ℝ) (hR : R 0 = 0) (hU : U 0 = 0) (x : ℕ) :
    U x * (∑ i ∈ range x, (R (i+1) - R i) * J (i+1)) +
      (∑ i ∈ range x, (U x * R i - R x * U i) * (J (i+1) - J i)) =
    R x * (∑ i ∈ range x, (U (i+1) - U i) * J (i+1)) := by
  let F := fun i => (U x * R i - R x * U i) * J i
  have h₀ : F 0 = 0 := by simp [F, hR, hU]
  have hx : F x = 0 := by simp [F, mul_comm]
  apply sub_eq_zero.mp
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range x, (F (i+1) - F i) := by
      apply sum_congr rfl
      intro i _
      dsimp [F]
      ring
    _ = 0 := by rw [sum_range_sub, hx, h₀, sub_zero]

-- A coarse uniform lower bound suffices, even after iterating the prime count.
lemma lower_pi (n : ℕ) (hn : 2 ≤ n) :
    (n:ℝ)^5 ≤ 36^6 * (n.primeCounting:ℝ)^6 := by
  have ha : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1:ℝ) ≤ n.primeCounting := by exact_mod_cast prime_rank_ge hn
  have hpos : (0:ℝ) < n := by linarith
  have he : Real.log ((n:ℝ)+1) ≤ Real.log n + Real.log n := by
    rw [← Real.log_mul hpos.ne' hpos.ne']
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hm : Real.log n ≤ n.primeCounting * Real.log n :=
    le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hp
  have hl : (n:ℝ) ≤ 6 * (n.primeCounting:ℝ) * Real.log n := by
    have ht := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9] :
      (1:ℝ)/2 ≤ Real.log 2) hpos.le
    linarith [Chebyshev.psi_ge n, Chebyshev.psi_le_primeCounting_mul_log n]
  have hr := Real.log_le_rpow_div hpos.le (by norm_num : (0:ℝ) < 1/6)
  have hs : (n:ℝ) ≤ 36 * (n.primeCounting:ℝ) * (n:ℝ)^((1:ℝ)/6) := by
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n.primeCounting)]
  have hc := pow_le_pow_left₀ hpos.le hs 6
  have heq : ((n:ℝ)^((1:ℝ)/6))^6 = (n:ℝ) := by
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num
  rw [mul_pow, mul_pow, heq] at hc
  apply (mul_le_mul_iff_left₀ hpos).mp
  linarith

lemma even_bound (x : ℕ) : 2*x.primeCounting ≤ x+1 := by
  induction x using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ _ =>
    by_cases h : n ≤ 1
    · interval_cases n <;> decide
    rw [stepP (n+1), stepP n]
    split
    · next ha =>
      have hh : ¬(n+1+1).Prime := by
        intro hb
        have := ha.eq_two_or_odd
        have := hb.eq_two_or_odd
        omega
      rw [if_neg hh]
      omega
    · split <;> omega

lemma size_of_level (x : ℕ) (h : 8 ≤ x) : x ≤ 8*((x-x.primeCounting)/2) := by
  have := even_bound x
  omega

lemma twice_lower (x : ℕ) (hx : 8 ≤ x) :
    (x:ℝ)^25 ≤ 36^66 * (x.primeCounting.primeCounting:ℝ)^36 := by
  have hn := Nat.monotone_primeCounting (by omega : 3 ≤ x)
  have ht : Nat.primeCounting 3 = 2 := by decide
  calc
    _ = ((x:ℝ)^5)^5 := by ring
    _ ≤ (36^6 * (x.primeCounting:ℝ)^6)^5 :=
      pow_le_pow_left₀ (by positivity) (lower_pi x (by omega)) 5
    _ = 36^30 * ((x.primeCounting:ℝ)^5)^6 := by ring
    _ ≤ 36^30 * (36^6 * (x.primeCounting.primeCounting:ℝ)^6)^6 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (lower_pi x.primeCounting (by omega)) 6) (by positivity)
    _ = _ := by ring

lemma odd_lower (x u : ℕ) (h : 1 ≤ u) (hu : x ≤ 8*u) :
    (x:ℝ)^5 ≤ (8^5 * 36^6 * 2^6) * (((2*u+1).primeCounting - 1 : ℕ):ℝ)^6 := by
  let C := (((2*u+1).primeCounting - 1 : ℕ):ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have he := Nat.monotone_primeCounting (by omega : 3 ≤ 2*u+1)
  have ht : Nat.primeCounting 3 = 2 := by decide
  have hp : ((2*u+1).primeCounting:ℝ) ≤ 2*C := by
    dsimp [C]
    exact_mod_cast (by omega : (2*u+1).primeCounting ≤ 2*((2*u+1).primeCounting-1))
  have heq : (x:ℝ) ≤ 8 * ((↑(2*u+1 : ℕ)):ℝ) := by
    exact_mod_cast (by omega : x ≤ 8*(2*u+1))
  calc
    _ ≤ (8 * ((↑(2*u+1 : ℕ)):ℝ))^5 := pow_le_pow_left₀ (by positivity) heq 5
    _ = 8^5 * ((↑(2*u+1 : ℕ)):ℝ)^5 := mul_pow _ _ _
    _ ≤ 8^5 * (36^6 * ((2*u+1).primeCounting:ℝ)^6) :=
      mul_le_mul_of_nonneg_left (lower_pi _ (by omega)) (by positivity)
    _ ≤ 8^5 * (36^6 * (2*C)^6) := by gcongr
    _ = (8^5 * 36^6 * 2^6) * C^6 := by ring

-- The exponent margin is one: 25 + 30 = 55, whereas 36 times 3/2 is 54.
lemma growth (x u : ℕ) (m : ℝ) (hx : 8 ≤ x) (hu : 1 ≤ u) (hxu : x ≤ 8*u)
    (h : (x.primeCounting.primeCounting : ℝ) * ((2*u+1).primeCounting - 1 : ℕ) ≤
       m * x * x.sqrt) :
    (x:ℝ) ≤ 36^66 * (8^5 * 36^6 * 2^6)^6 * m^36 := by
  let B := (x.primeCounting.primeCounting : ℝ)
  let C := (((2*u+1).primeCounting - 1 : ℕ) : ℝ)
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hsq : ((x.sqrt:ℝ)^2) ≤ x := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le x
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (x:ℝ)^54 by positivity)).mp
  calc
    _ = (x:ℝ)^25 * ((x:ℝ)^5)^6 := by ring
    _ ≤ (36^66 * B^36) * ((8^5 * 36^6 * 2^6) * C^6)^6 :=
      mul_le_mul (twice_lower x hx) (pow_le_pow_left₀ (by positivity)
        (odd_lower x u hu hxu) 6) (by positivity) (by positivity)
    _ = 36^66 * (8^5 * 36^6 * 2^6)^6 * (B*C)^36 := by ring
    _ ≤ 36^66 * (8^5 * 36^6 * 2^6)^6 * (m*x*x.sqrt)^36 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB hC) h 36) (by positivity)
    _ = 36^66 * (8^5 * 36^6 * 2^6)^6 * m^36 * (x:ℝ)^36 * ((x.sqrt:ℝ)^2)^18 := by ring
    _ ≤ 36^66 * (8^5 * 36^6 * 2^6)^6 * m^36 * (x:ℝ)^36 * (x:ℝ)^18 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsq 18) (by positivity)
    _ = _ := by ring

lemma sparse_sum (x k : ℕ) (f : ℕ → ℝ) (t : ℕ → ℕ)
    (h : ∀ i < x, 0 < f i → f i ≤ 1 ∧ t i ≤ k)
    (hinj : ∀ i j, i < j → j < x → 0 < f i → 0 < f j → t i ≠ t j) :
    (∑ i ∈ range x, f i) ≤ (k:ℝ) + 1 := by
  let S := (range x).filter (fun i => 0 < f i)
  have hc : S.card ≤ (range (k+1)).card := by
    apply card_le_card_of_injOn t
    · intro i hi
      obtain ⟨hi,hfi⟩ := mem_filter.mp hi
      exact mem_range.mpr (Nat.lt_succ_of_le (h i (mem_range.mp hi) hfi).2)
    · intro i hi j hj he
      obtain ⟨hi,hfi⟩ := mem_filter.mp hi
      obtain ⟨hj,hfj⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact (hinj i j hlt (mem_range.mp hj) hfi hfj he).elim
      · exact heq
      · exact (hinj j i hgt (mem_range.mp hi) hfj hfi he.symm).elim
  calc
    _ ≤ ∑ i ∈ S, f i := by
      unfold S
      rw [sum_filter]
      apply sum_le_sum
      intro i _
      split <;> linarith
    _ ≤ S.card • (1:ℝ) := sum_le_card_nsmul _ _ _ (by
      intro i hi
      obtain ⟨hi,hfi⟩ := mem_filter.mp hi
      exact (h i (mem_range.mp hi) hfi).1)
    _ ≤ _ := by
      rw [card_range] at hc
      simp only [nsmul_eq_mul, mul_one]
      exact_mod_cast hc

lemma drop_small (x z : ℕ) (e : ℕ → ℝ)
    (he : ∀ i ≤ x, 0 < e i → e i ≤ 1 ∧ 2 * ((i-i.primeCounting)/2) + 1 ≤ z) :
    let U := fun i : ℕ => (i - i.primeCounting)/2
    (∑ i ∈ range x, ((U (i+1):ℝ) - U i) * e (i+1)) ≤ (z:ℝ)+1 := by
  intro U
  let f := fun i => ((U (i+1):ℝ) - U i) * e (i+1)
  have hh : ∀ i < x, 0 < f i → f i ≤ 1 ∧ U (i+1) ≤ z ∧ U i < U (i+1) := by
    intro i hi hfi
    have hg : U (i+1) = U i ∨ U (i+1) = U i + 1 := nextLevel i
    rcases hg with h | h
    · simp [f, h] at hfi
    · have eq : f i = e (i+1) := by simp [f, h]
      rw [eq] at hfi ⊢
      obtain ⟨hle,hz⟩ := he _ hi hfi
      change 2 * U (i+1) + 1 ≤ z at hz
      exact ⟨hle, by omega, by omega⟩
  apply sparse_sum x z f (fun i => U (i+1))
  · intro i hi hfi
    exact ⟨(hh i hi hfi).1, (hh i hi hfi).2.1⟩
  · intro i j hij hj _ hfj
    have hm : U (i+1) ≤ U j := level_mono hij
    exact ne_of_lt (lt_of_le_of_lt hm (hh j hj hfj).2.2)

lemma drop_squares (x : ℕ) (e : ℕ → ℝ) :
  let U := fun i : ℕ => (i - i.primeCounting)/2
  let R := fun i : ℕ => i.primeCounting.primeCounting
  let Y := fun i => 2 * U i + 1
  (∀ i ≤ x, e i < 0 → -1 ≤ e i ∧ 1 < Y i ∧ Y i = (Y i).sqrt * (Y i).sqrt) →
  (∀ i ≤ x, Y i ≤ x) →
  (∑ i ∈ range x, ((R (i+1):ℝ) - R i) * (-e (i+1))) ≤ (x.sqrt:ℝ)+1 := by
  intro U R Y he hY
  let f := fun i => ((R (i+1):ℝ) - R i) * (-e (i+1))
  have hh : ∀ i < x, 0 < f i →
      f i ≤ 1 ∧ (i+1).Prime ∧ (i+1).primeCounting.Prime ∧ 1 < Y (i+1) ∧
        Y (i+1) = (Y (i+1)).sqrt * (Y (i+1)).sqrt := by
    intro i hi hfi
    by_cases h : (i+1).Prime ∧ (i+1).primeCounting.Prime
    · have eq : f i = -e (i+1) := by simp [f, R, nextRank i, h]
      rw [eq] at hfi ⊢
      obtain ⟨hle,hg,hs⟩ := he _ hi (by linarith)
      exact ⟨by linarith,h.1,h.2,hg,hs⟩
    · simp [f, R, nextRank i, h] at hfi
  apply sparse_sum x x.sqrt f (fun i => (Y (i+1)).sqrt)
  · intro i hi hfi
    exact ⟨(hh i hi hfi).1, Nat.sqrt_le_sqrt (hY _ hi)⟩
  · intro i j hij hj hfi hfj heq
    obtain ⟨_,hi,hip,hgi,hsi⟩ := hh i (hij.trans hj) hfi
    obtain ⟨_,hj,hjp,hgj,hsj⟩ := hh j hj hfj
    have hlt : Y (i+1) < Y (j+1) :=
      rank_separated (by omega) hi hip hj hjp hgi hgj
    rw [heq] at hsi
    exact hlt.ne (hsi.trans hsj.symm)

lemma sum_bounded (f : ℕ → ℝ) (m x : ℕ) (h₁ : ∀ i, f i ≤ 1)
    (h₀ : ∀ i, m ≤ i → f i = 0) : ∑ i ∈ range x, f i ≤ (m:ℝ) := by
  induction x with
  | zero => simp
  | succ x ih =>
    by_cases hm : m ≤ x
    · rw [sum_range_succ, h₀ _ hm, add_zero]
      exact ih
    · calc
        _ ≤ ∑ _i ∈ range (x+1), (1:ℝ) := sum_le_sum (fun i _ => h₁ i)
        _ = ((x+1:ℕ):ℝ) := by simp
        _ ≤ m := by exact_mod_cast (show x+1 ≤ m by omega)

lemma hit_bound (m x : ℕ)
    (hm : ∀ q : ℕ, q.Prime → q.primeCounting.Prime → (q - q.primeCounting + 1).Prime → q ≤ m) :
    ∑ i ∈ range x, (((i+1).primeCounting.primeCounting:ℝ) - i.primeCounting.primeCounting) *
      (if (2 * ((i+1 - (i+1).primeCounting)/2) + 1).Prime then 1 else 0) ≤ (m:ℝ) := by
  apply sum_bounded
  · intro i
    rw [nextRank]
    split <;> split <;> push_cast <;> linarith
  · intro i hi
    rw [nextRank]
    split
    · next hp =>
      split
      · next hj =>
        rw [(odd_at_rank hp.1 hp.2 hj.one_lt).1] at hj
        have := hm (i+1) hp.1 hp.2 hj
        omega
      · simp
    · simp

lemma error_bound (R U J F G : ℕ → ℝ) (x : ℕ) (a b : ℝ)
    (hR : R 0 = 0) (hU : U 0 = 0) (hr : 0 ≤ R x) (hu : 0 ≤ U x) :
    let e := fun i => J i - F i + G i
    let W := fun i => U x * R i - R x * U i
    (∑ i ∈ range x, (U (i+1) - U i) * e (i+1)) ≤ a →
    (∑ i ∈ range x, (R (i+1) - R i) * (-e (i+1))) ≤ b →
    (∑ i ∈ range x, W i * (J (i+1) - J i)) ≤
      (∑ i ∈ range x, W i * (F (i+1) - F i)) +
      (∑ i ∈ range x, W i * (G i - G (i+1))) + (R x * a + U x * b) := by
  intro e W ha hb
  have h := path_identity R U e hR hU x
  change U x * (∑ i ∈ range x, (R (i+1) - R i) * e (i+1)) +
    (∑ i ∈ range x, W i * (e (i+1) - e i)) =
    R x * (∑ i ∈ range x, (U (i+1) - U i) * e (i+1)) at h
  simp only [mul_neg, sum_neg_distrib] at hb
  have hE : (∑ i ∈ range x, W i * (e (i+1) - e i)) ≤ R x * a + U x * b := by
    linarith [mul_le_mul_of_nonneg_left ha hr, mul_le_mul_of_nonneg_left hb hu]
  calc
    _ = (∑ i ∈ range x, W i * (F (i+1) - F i)) +
        (∑ i ∈ range x, W i * (G i - G (i+1))) +
        (∑ i ∈ range x, W i * (e (i+1) - e i)) := by
          rw [← sum_add_distrib, ← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          unfold e
          ring
    _ ≤ _ := add_le_add_right hE _

lemma small_term {u r x a b d v m E z s : ℝ} (hid : u * v + E = d)
    (he : E ≤ a + b + (r * (z + 1) + u * (s + 1)))
    (hs : 3 * (a + b) ≤ 2 * d) (hv : v ≤ m)
    (hu : 0 ≤ u) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (hur : u ≤ x) (hrr : r ≤ x) (hz : z ≤ s) (h₁ : 1 ≤ s) :
    d ≤ (3*(m+4))*x*s := by
  have hx := hu.trans hur
  have h₃ : u * v ≤ x * (m*s) := calc
    _ ≤ u * m := mul_le_mul_of_nonneg_left hv hu
    _ ≤ x * m := mul_le_mul_of_nonneg_right hur hm
    _ ≤ x * (m*s) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hm h₁) hx
  have h₄ : r * (z+1) ≤ x * (2*s) :=
    mul_le_mul_of_nonneg_left (by linarith : z+1 ≤ 2*s) hr |>.trans
      (mul_le_mul_of_nonneg_right hrr (by linarith))
  have h₅ : u * (s+1) ≤ x * (2*s) :=
    mul_le_mul_of_nonneg_left (by linarith : s+1 ≤ 2*s) hu |>.trans
      (mul_le_mul_of_nonneg_right hur (by linarith))
  linarith

lemma select_sum (n : ℕ) (a b d : ℕ → ℝ)
    (ha : 3 * (∑ z ∈ Icc n (2*n), a z) ≤ ∑ z ∈ Icc n (2*n), d z)
    (hb : 3 * (∑ z ∈ Icc n (2*n), b z) ≤ ∑ z ∈ Icc n (2*n), d z) :
    ∃ z ∈ Icc n (2*n), 3 * (a z + b z) ≤ 2 * d z := by
  by_contra! h
  have hn : (Icc n (2*n)).Nonempty := ⟨n, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have ht := sum_lt_sum_of_nonempty hn h
  rw [← mul_sum, ← mul_sum, sum_add_distrib] at ht
  linarith

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_oeis_a234695_R1.H2 := by
  intro h₁ h₂ hf
  obtain ⟨m,hm⟩ := Set.Finite.bddAbove hf
  obtain ⟨k,hk⟩ := exists_nat_gt (36^66 * (8^5 * 36^6 * 2^6)^6 * (3*((m:ℝ)+4))^36)
  let U := fun i : ℕ => (i - i.primeCounting)/2
  let R := fun i : ℕ => i.primeCounting.primeCounting
  let Y := fun i => 2 * U i + 1
  let D := fun z : ℕ =>
    let x := z^3
    (R x : ℝ) * ((Y x).primeCounting - 1 : ℕ)
  let A := fun z : ℕ =>
    let x := z^3
    let W := fun i => (U x : ℝ) * R i - (R x : ℝ) * U i
    let S := (Icc 1 x).filter (fun d => d ∣ z.factorial)
    let T := fun d i => if 1 < Y i ∧ d ∣ Y i then (1:ℝ) else 0
    ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) *
      (∑ i ∈ range x, W i * (T d (i+1) - T d i))
  let B := fun z : ℕ =>
    let x := z^3
    let W := fun i => (U x : ℝ) * R i - (R x : ℝ) * U i
    let P := ((Icc (z+1) x.sqrt) ×ˢ (Icc (z+1) (z^2))).filter
      (fun p => p.1 < p.2 ∧ p.1.Prime ∧ p.2.Prime ∧ p.1*p.2 ≤ x)
    let T := fun (p : ℕ × ℕ) i => if Y i = p.1*p.2 then (1:ℝ) else 0
    ∑ p ∈ P, ∑ i ∈ range x, W i * (T p i - T p (i+1))
  obtain ⟨n₀,hn₀⟩ := h₂
  obtain ⟨n,hn,hA⟩ := h₁ (k + n₀ + 8)
  obtain ⟨z,hz,hgood⟩ := select_sum n A B D hA (hn₀ n (by omega))
  have hnz := (mem_Icc.mp hz).1
  let x := z^3
  have hzx : z ≤ x := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hx : 8 ≤ x := by omega
  let W := fun i => (U x : ℝ) * R i - (R x : ℝ) * U i
  let F : ℕ → ℝ := fun y : ℕ =>
      if 1 < y ∧ (∀ d : ℕ, 2 ≤ d → d ≤ z → ¬d ∣ y) then 1 else 0
  let G : ℕ → ℝ := fun y : ℕ =>
      if ∃ a b : ℕ, z < a ∧ a < b ∧ a.Prime ∧ b.Prime ∧ y = a*b then 1 else 0
  let J := fun i => if (Y i).Prime then (1:ℝ) else 0
  let e := fun i => J i - F (Y i) + G (Y i)
  have hxu : x ≤ 8*U x := size_of_level x hx
  have hlev : 1 ≤ U x := by omega
  have hus : U x ≤ x := by dsimp [U]; omega
  have hrs : R x ≤ x := (rank_le _).trans (rank_le _)
  have hly : ∀ i ≤ x, Y i ≤ x := by
    intro i hi
    have hu : U i ≤ U x := level_mono hi
    have hyt : Y i ≤ Y x := Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _
    refine hyt.trans ?_
    have hh := prime_rank_ge (by omega : 2 ≤ x)
    dsimp [Y,U]
    omega
  have hU : U 0 = 0 := by simp [U]
  have hU₀ : (U 0 : ℝ) = 0 := by simp [hU]
  have hR : (R 0 : ℝ) = 0 := by simp [R]
  have hsplit : (∑ i ∈ range x, W i * (J (i+1) - J i)) ≤ A z + B z +
      ((R x : ℝ) * (z+1) + (U x : ℝ) * (x.sqrt+1)) := by
    have ha : (∑ i ∈ range x, W i * (F (Y (i+1)) - F (Y i))) = A z :=
      linear_weight z W Y hly
    have hb : (∑ i ∈ range x, W i * (G (Y i) - G (Y (i+1)))) = B z :=
      product_weight z W Y hly
    rw [← ha, ← hb]
    apply error_bound (fun i => (R i:ℝ)) (fun i => (U i:ℝ)) J
      (fun i => F (Y i)) (fun i => G (Y i)) x _ _ hR hU₀ (by positivity) (by positivity)
    · exact drop_small x z e (fun i hi => (defect z (Y i) (hly i hi)).1)
    · exact drop_squares x e (fun i hi => (defect z (Y i) (hly i hi)).2) hly
  have hid := path_identity (fun i => (R i:ℝ)) (fun i => (U i:ℝ)) J hR hU₀ x
  have hcount : (∑ i ∈ range x, ((U (i+1):ℝ) - U i) * J (i+1)) =
      (((Y x).primeCounting - 1 : ℕ) : ℝ) := count_levels U hU nextLevel x
  change (U x:ℝ) * (∑ i ∈ range x, ((R (i+1):ℝ) - R i) * J (i+1)) +
    (∑ i ∈ range x, W i * (J (i+1) - J i)) =
    (R x:ℝ) * (∑ i ∈ range x, ((U (i+1):ℝ) - U i) * J (i+1)) at hid
  rw [hcount] at hid
  have hbound := hit_bound m x (fun _ hq hp hy => hm ⟨hq,hp,hy⟩)
  have hsz : z ≤ x.sqrt := by
    apply Nat.le_sqrt.mpr
    change z*z ≤ z^3
    rw [pow_succ, sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hs₁ : 1 ≤ x.sqrt := Nat.sqrt_pos.mpr (by omega)
  have hd : D z ≤ (3*((m:ℝ)+4))*x*x.sqrt :=
    small_term hid hsplit hgood hbound (by positivity) (by positivity)
      (by positivity) (by exact_mod_cast hus) (by exact_mod_cast hrs)
      (by exact_mod_cast hsz) (by exact_mod_cast hs₁)
  have hcap := growth x (U x) (3*((m:ℝ)+4)) hx hlev hxu hd
  have hle : (k:ℝ) ≤ x := by exact_mod_cast (show k ≤ x by omega)
  exact (not_le.mpr hk) (hle.trans hcap)

end OMA.R_oeis_a234695_R1_H2_R1
