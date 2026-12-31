import OMAReductions.R_oeis_a234647_R1
import Mathlib

-- Reduction oeis-a234647.R1.H2.R2 of step oeis-a234647.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a234647_R1_H2_R2

-- Use the same recurrence in both estimates. Mark each occurrence
-- of an odd part d and sum over the number of copies removed.
-- This gives the recurrence, and rec_unique proves uniqueness.
-- The finite certificates below also verify twelve prime witnesses.
--
-- For the output b(n)−1 put u = Λ / log. The score u(2u−1) is
-- one on primes, zero on squares of primes, and nonpositive
-- everywhere else. In both estimates w is the score divided by
-- the square root of n, centered by subtracting 1/n.
--
-- On the input side expand Λ as the convolution of μ with log.
-- In ad ≤ T², first take d ≤ a. Summing by parts gives the H1
-- expression in the progression errors F(d,A). The rest is H2.
-- Its terms all have composite indices, since a = 1 costs zero.
--
-- The input proper powers are covered by m² and m² minFac(m).
-- The extra cost of the second image is at most a quarter of
-- the first for bases at least 16. Each smaller base costs a
-- bounded geometric sum. Write S(X) for the sum of Λ(n)/n up to X.
-- The log factorial bounds give S(T²) ≥ 2 log T − 1 and
-- S(T) ≤ (16/15) log(16T). Thus S(T²) pays for (5/4) S(T)
-- and both losses of (log T)/3 up to a bounded error.
-- An unbounded surplus then forces infinitely many witnesses.

open OMA.S_oeis_a234647 Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ b : ℕ → ℕ, b 0 = 1 →
  (∀ n : ℕ, 0 < n → n * b n =
    ∑ i ∈ Icc 1 n, (∑ d ∈ i.divisors with Odd d, d) * b (n-i)) →
  let u := fun n : ℕ => vonMangoldt (b n - 1) / Real.log (↑(b n - 1 : ℕ))
  let w := fun n : ℕ => u n * (2*u n - 1) / Real.sqrt n - 1/(n:ℝ)
  let F := fun d A : ℕ => ∑ i ∈ Icc d A, w (d*i)
  ∀ K : ℝ, ∃ T : ℕ, 1 ≤ T ∧ K - Real.log T / 3 <
    (∑ d ∈ Icc 1 T, (moebius d : ℝ) *
      (Real.log (↑(T^2/d : ℕ)) * F d (T^2/d) -
        ∑ a ∈ Ico d (T^2/d), (Real.log (↑(a+1 : ℕ)) - Real.log a) * F d a))

def H2 : Prop :=
  ∀ b : ℕ → ℕ, b 0 = 1 →
  (∀ n : ℕ, 0 < n → n * b n =
    ∑ i ∈ Icc 1 n, (∑ d ∈ i.divisors with Odd d, d) * b (n-i)) →
  let u := fun n : ℕ => vonMangoldt (b n - 1) / Real.log (↑(b n - 1 : ℕ))
  let w := fun n : ℕ => u n * (2*u n - 1) / Real.sqrt n - 1/(n:ℝ)
  ∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → -C - Real.log T / 3 ≤
    (∑ a ∈ Icc 2 T, Real.log a *
      ∑ d ∈ Icc (a+1) (T^2/a), (moebius d : ℝ) * w (a*d))

lemma odd_parts {n : ℕ} (u : Nat.Partition n) :
    u ∈ Nat.Partition.odds n ↔ ∀ d ∈ u.parts, Odd d := by
  simp [Nat.Partition.odds,Nat.Partition.restricted,Nat.not_even_iff_odd]

lemma q_zero : q 0 = 1 := by
  rw [q,← Nat.Partition.card_odds_eq_card_distincts]
  have h : Nat.Partition.odds 0 = univ := by
    ext u
    simp only [odd_parts, mem_univ, iff_true]
    intro d hd
    have := u.parts_pos hd
    have := Nat.Partition.le_of_mem_parts hd
    omega
  rw [h,card_univ,Fintype.card_unique]

lemma rep_le {d j : ℕ} {u : Multiset ℕ} (hj : j ≤ u.count d) :
    Multiset.replicate j d ≤ u := by
  rw [Multiset.le_iff_count]
  intro a
  by_cases ha : a = d
  · subst a
    rw [Multiset.count_replicate_self]
    exact hj
  · have h : a ∉ Multiset.replicate j d := fun hx => ha (Multiset.mem_replicate.mp hx).2
    rw [Multiset.count_eq_zero_of_notMem h]
    exact Nat.zero_le _

lemma sum_via_counts {n : ℕ} (u : Nat.Partition n) (hu : u ∈ Nat.Partition.odds n) :
    (∑ d ∈ (Icc 1 n).filter Odd, d * u.parts.count d) = n := by
  have h : u.parts.toFinset ⊆ (Icc 1 n).filter Odd := by
    intro d hd
    have hmem := Multiset.mem_toFinset.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨u.parts_pos hmem,Nat.Partition.le_of_mem_parts hmem⟩,
      (odd_parts _).mp hu d hmem⟩
  have hi := Finset.sum_multiset_count u.parts
  have hs : (∑ d ∈ u.parts.toFinset, d * u.parts.count d) = u.parts.sum := by
    rw [hi]
    simp only [smul_eq_mul,mul_comm]
  exact (sum_subset h (f:=fun d => d * u.parts.count d)
    (by
      intro d hd hn
      rw [Multiset.count_eq_zero_of_notMem (by simpa using hn),mul_zero])).symm.trans (hs.trans u.parts_sum)

lemma remove_odd {n d j : ℕ} (hd : 0 < d) (ho : Odd d) (hle : j*d ≤ n) :
    ((Nat.Partition.odds n).filter (fun u => j ≤ u.parts.count d)).card = q (n-j*d) := by
  let s := Multiset.replicate j d
  have hsum : s.sum = j*d := by rw [Multiset.sum_replicate,smul_eq_mul]
  let F (u : Nat.Partition (n-j*d)) : Nat.Partition n :=
    ⟨u.parts + s, by
      intro i hi
      rcases Multiset.mem_add.mp hi with h|h
      · exact u.parts_pos h
      · rw [(Multiset.mem_replicate.mp h).2]
        exact hd, by rw [Multiset.sum_add,hsum,u.parts_sum,Nat.sub_add_cancel hle]⟩
  rw [q,← Nat.Partition.card_odds_eq_card_distincts]
  symm
  refine card_bij (fun u _ => F u) ?_ ?_ ?_
  · intro u hu
    refine mem_filter.mpr ⟨(odd_parts _).mpr ?_,?_⟩
    · intro i hi
      change i ∈ u.parts + s at hi
      rcases Multiset.mem_add.mp hi with h|h
      · exact (odd_parts u).mp hu _ h
      · rw [(Multiset.mem_replicate.mp h).2]
        exact ho
    · change j ≤ (u.parts + s).count d
      rw [Multiset.count_add,Multiset.count_replicate_self]
      omega
  · intro u _ v _ he
    apply Nat.Partition.ext
    exact add_right_cancel (show u.parts+s = v.parts+s from congrArg Nat.Partition.parts he)
  · intro v hv
    obtain ⟨hvo,hvj⟩ := mem_filter.mp hv
    have he : v.parts - s + s = v.parts := Multiset.sub_add_cancel (rep_le hvj)
    let u : Nat.Partition (n-j*d) :=
      ⟨v.parts - s,fun {i} hi => v.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),by
        have h := congrArg Multiset.sum he
        rw [Multiset.sum_add,v.parts_sum,hsum] at h
        omega⟩
    refine ⟨u,(odd_parts _).mpr ?_,Nat.Partition.ext he⟩
    intro i hi
    exact (odd_parts _).mp hvo _ (Multiset.mem_of_le (Multiset.sub_le_self v.parts s) hi)

lemma part_count {n d : ℕ} (hd : 0 < d) (ho : Odd d) :
    (∑ u ∈ Nat.Partition.odds n, u.parts.count d) =
      ∑ i ∈ Icc 1 n with d ∣ i, q (n-i) := by
  have row (u : Nat.Partition n) :
      u.parts.count d =
        ∑ j ∈ Icc 1 (n/d), if j ≤ u.parts.count d then 1 else 0 := by
    have hi : u.parts.count d ≤ n/d := by
      have he := congrArg Multiset.sum (Multiset.sub_add_cancel (rep_le
        (le_refl (u.parts.count d))))
      rw [Multiset.sum_add,Multiset.sum_replicate,smul_eq_mul,u.parts_sum] at he
      exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have hs : (Icc 1 (n/d)).filter (· ≤ u.parts.count d) = Icc 1 (u.parts.count d) := by
      ext i
      simp only [mem_filter,mem_Icc]
      omega
    rw [← Finset.sum_filter,hs,sum_const,Nat.card_Icc,smul_eq_mul,mul_one]
    omega
  calc
    _ = ∑ j ∈ Icc 1 (n/d),
        ((Nat.Partition.odds n).filter (fun u => j ≤ u.parts.count d)).card := by
          rw [Finset.sum_congr (rfl : Nat.Partition.odds n = _) (fun u _ => row u)]
          rw [sum_comm]
          apply sum_congr rfl
          intro j _
          rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    _ = ∑ j ∈ Icc 1 (n/d), q (n-j*d) := by
          apply sum_congr rfl
          intro j hj
          exact remove_odd hd ho ((Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hj).2)
    _ = _ := by
      refine sum_bij (fun j _ => j*d) ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨ha,hb⟩ := mem_Icc.mp hj
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hd,
          (Nat.le_div_iff_mul_le hd).mp hb⟩,dvd_mul_left _ _⟩
      · exact fun _ _ _ _ he => Nat.mul_right_cancel hd he
      · intro i hi
        obtain ⟨hi,hdv⟩ := mem_filter.mp hi
        have he := Nat.div_mul_cancel hdv
        refine ⟨i/d,mem_Icc.mpr ⟨?_,?_⟩,he⟩
        · exact (Nat.le_div_iff_mul_le hd).mpr (by
            rw [one_mul]
            exact Nat.le_of_dvd (mem_Icc.mp hi).1 hdv)
        · exact Nat.div_le_div_right (mem_Icc.mp hi).2
      · intro j _
        rfl

lemma partition_rec (n : ℕ) :
    n * q n = ∑ i ∈ Icc 1 n, (∑ d ∈ i.divisors with Odd d, d) * q (n-i) := by
  let D := (Icc 1 n).filter Odd
  have mass :
      n * q n = ∑ u ∈ Nat.Partition.odds n, ∑ d ∈ D, d * u.parts.count d := by
    rw [sum_congr (s₂:=Nat.Partition.odds n) rfl (fun u hu => sum_via_counts u hu)]
    rw [sum_const,smul_eq_mul,Nat.Partition.card_odds_eq_card_distincts,q,mul_comm]
  rw [mass,sum_comm]
  have parts (d : ℕ) (hd : d ∈ D) :
      (∑ u ∈ Nat.Partition.odds n, d * u.parts.count d) =
        ∑ i ∈ Icc 1 n, if d ∣ i then d * q (n-i) else 0 := by
    obtain ⟨hh,ho⟩ := mem_filter.mp hd
    rw [← Finset.mul_sum,part_count (mem_Icc.mp hh).1 ho,← sum_filter,Finset.mul_sum]
  rw [sum_congr rfl parts,sum_comm]
  apply sum_congr rfl
  intro i hi
  obtain ⟨hp,hin⟩ := mem_Icc.mp hi
  have hs : D.filter (fun d => d ∣ i) = i.divisors.filter Odd := by
    ext d
    simp only [D,mem_filter,mem_Icc,Nat.mem_divisors]
    constructor
    · exact fun h => ⟨⟨h.2,by omega⟩,h.1.2⟩
    · rintro ⟨⟨ha,he⟩,ho⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos ha hp,(Nat.le_of_dvd hp ha).trans hin⟩,ho⟩,ha⟩
  rw [← sum_filter,hs,Finset.sum_mul]

lemma q_step {n : ℕ} (hn : 4 ≤ n) : q n < q (n+1) := by
  have he : ((Nat.Partition.odds (n+1)).filter (fun u => 1 ≤ u.parts.count 1)).card = q n := by
    simpa using (remove_odd (n:=n+1) (j:=1) (d:=1) (by decide) ⟨0,rfl⟩ (by omega))
  obtain ⟨s,hodd,hsmall,hval⟩ : ∃ s : Multiset ℕ, (∀ i ∈ s, Odd i) ∧
      (∀ i ∈ s, 1 < i) ∧ s.sum = n+1 := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 2*k ∨ n = 2*k+1 := ⟨n/2,by omega⟩
    rcases hk with h|h
    · refine ⟨{n+1},?_,?_,by simp⟩
      · intro i hi
        rw [Multiset.mem_singleton.mp hi]
        exact ⟨k,by omega⟩
      · simp
        omega
    · refine ⟨3 ::ₘ {n-2},?_,?_,by simp; omega⟩
      · intro i hi
        rcases Multiset.mem_cons.mp hi with hi|hi
        · exact ⟨1,by omega⟩
        · rw [Multiset.mem_singleton.mp hi]
          exact ⟨k-1,by omega⟩
      · intro i hi
        simp only [Multiset.mem_cons,Multiset.mem_singleton] at hi
        omega
  let u : Nat.Partition (n+1) := ⟨s,fun {i} hi => (hsmall i hi).trans' (by decide),hval⟩
  rw [← he,q,← Nat.Partition.card_odds_eq_card_distincts]
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  have hm : u ∈ Nat.Partition.odds (n+1) := (odd_parts _).mpr hodd
  have hi := (mem_filter.mp (h hm)).2
  exact (lt_irrefl 1) (hsmall 1 (Multiset.count_pos.mp hi))

lemma rec_unique {b : ℕ → ℕ} (hz : b 0 = 1)
    (hr : ∀ n : ℕ, 0 < n → n * b n =
      ∑ i ∈ Icc 1 n, (∑ d ∈ i.divisors with Odd d, d) * b (n-i)) : b = q := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn,hz,q_zero]
    have hp : 0 < n := by omega
    apply Nat.mul_left_cancel hp
    rw [hr n hp,partition_rec]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ih (n-i) (by have := mem_Icc.mp hi; omega)]

lemma totient_floor (n : ℕ) :
    n ≤ (if 2 ∣ n then 2 else 1) * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p t hp ht =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_pow]
    have hp₂ := hp.two_le
    have hsq : p^j ≤ (p^j)^2 := Nat.le_self_pow (by decide) _
    by_cases h : p = 2
    · subst p
      rw [if_pos (dvd_mul_left _ _)]
      simp only [Nat.reduceSubDiff,one_pow,mul_one]
      omega
    · have ha : p ≤ (p-1)^2 := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ p)
        nlinarith [show 2 ≤ p-1 by omega]
      have hb := Nat.mul_le_mul hsq ha
      exact hb.trans (Nat.le_mul_of_pos_left _ (by split <;> decide))
  | coprime a b ha hb hc ia ib =>
    rw [Nat.totient_mul hc,mul_pow]
    have hh : ¬(2 ∣ a ∧ 2 ∣ b) := fun h =>
      (by decide : ¬Nat.Coprime 2 2) (hc.of_dvd h.1 h.2)
    have hm : (2 ∣ a*b) ↔ 2 ∣ a ∨ 2 ∣ b := Nat.prime_two.dvd_mul
    rw [if_congr hm rfl rfl]
    split_ifs at ia ib ⊢ <;> first | tauto | (simpa only [one_mul,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul ia ib)

lemma from_representations (h :
    ∀ N : ℕ, ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ N < k+m ∧
      let r := Nat.nth Nat.Prime (k-1) + m.totient
      r.Prime ∧ (q r - 1).Prime) :
    Set.Infinite {r : ℕ | r.Prime ∧ (q r - 1).Prime} := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro N
  obtain ⟨k,m,hk,_,hbig,hp⟩ := h (N+1 + 2*N^2)
  refine ⟨_,hp,?_⟩
  have hidx : k-1 ≤ Nat.nth Nat.Prime (k-1) :=
    Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
  by_contra! small
  have hφ := totient_floor m
  have := Nat.pow_le_pow_left (show m.totient ≤ N by omega) 2
  split at hφ <;> omega

lemma prefix_equal (b : ℕ → ℕ) (N : ℕ) (hz : b 0 = 1)
    (hr : ∀ n : Fin (N+1), n.val * b n.val =
      ∑ i ∈ Icc 1 n.val, (∑ d ∈ i.divisors with Odd d, d) * b (n.val-i)) :
    ∀ n ≤ N, q n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n = 0
    · rw [h,hz,q_zero]
    apply Nat.mul_left_cancel (by omega : 0 < n)
    rw [partition_rec,hr ⟨n,by omega⟩]
    apply Finset.sum_congr rfl
    intro i hi
    have := mem_Icc.mp hi
    rw [ih (n-i) (by omega) (by omega)]

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 6500 in
lemma verify_prefix :
    let b := fun n : ℕ => ([1,1,1,2,2,3,4,5,6,8,10,12,15,18,22,27,32,38,46,54,64,76,89,104,122,142,165,192,222,256,296,340,390,448,512,585,668,760,864,982,1113,1260,1426,1610,1816,2048,2304,2590,2910,3264,3658,4097,4582,5120,5718,6378,7108,7917,8808,9792,10880,12076,13394,14848,16444,18200,20132,22250,24576,27130,29927,32992,36352,40026,44046,48446,53250,58499,64234,70488,77312,84756,92864,101698,111322,121792,133184,145578,159046,173682,189586,206848,225585,245920,267968,291874,317788,345856,376256,409174,444793,483330,525016,570078] : List ℕ)[n]?.getD 0
    ∀ n ≤ 103, q n = b n := by
  intro b
  refine prefix_equal b 103 rfl ?_
  unfold b
  decide

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4500 in
lemma prime_prefix :
    12 ≤ ((Icc 1 103).filter (fun r => Nat.Prime r ∧ (q r-1).Prime)).card := by
  let b := fun n : ℕ => ([1,1,1,2,2,3,4,5,6,8,10,12,15,18,22,27,32,38,46,54,64,76,89,104,122,142,165,192,222,256,296,340,390,448,512,585,668,760,864,982,1113,1260,1426,1610,1816,2048,2304,2590,2910,3264,3658,4097,4582,5120,5718,6378,7108,7917,8808,9792,10880,12076,13394,14848,16444,18200,20132,22250,24576,27130,29927,32992,36352,40026,44046,48446,53250,58499,64234,70488,77312,84756,92864,101698,111322,121792,133184,145578,159046,173682,189586,206848,225585,245920,267968,291874,317788,345856,376256,409174,444793,483330,525016,570078] : List ℕ)[n]?.getD 0
  have hh : ∀ n ≤ 103, q n = b n := verify_prefix
  let S : Finset ℕ := {5,11,13,17,19,23,41,43,53,59,79,103}
  have hc : S.card = 12 := by decide
  rw [← hc]
  apply Finset.card_le_card
  intro i hi
  have ht : i ∈ Icc 1 103 := (show S ⊆ Icc 1 103 by decide) hi
  refine mem_filter.mpr ⟨ht,?_⟩
  rw [hh _ (mem_Icc.mp ht).2]
  simp only [S, mem_insert, mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Nat.Prime 5 ∧ Nat.Prime 2
    norm_num
  · change Nat.Prime 11 ∧ Nat.Prime 11
    norm_num
  · change Nat.Prime 13 ∧ Nat.Prime 17
    norm_num
  · change Nat.Prime 17 ∧ Nat.Prime 37
    norm_num
  · change Nat.Prime 19 ∧ Nat.Prime 53
    norm_num
  · change Nat.Prime 23 ∧ Nat.Prime 103
    norm_num
  · change Nat.Prime 41 ∧ Nat.Prime 1259
    norm_num
  · change Nat.Prime 43 ∧ Nat.Prime 1609
    norm_num
  · change Nat.Prime 53 ∧ Nat.Prime 5119
    norm_num
  · change Nat.Prime 59 ∧ Nat.Prime 9791
    norm_num
  · change Nat.Prime 79 ∧ Nat.Prime 70487
    norm_num
  · change Nat.Prime 103 ∧ Nat.Prime 570077
    norm_num

lemma weight_le (m : ℕ) :
  let u := vonMangoldt m / Real.log (m : ℝ)
  u * (2*u - 1) ≤ if m.Prime then 1 else 0 := by
  intro u
  by_cases h : m.Prime
  · have hu : u = 1 := by
      unfold u
      rw [vonMangoldt_apply_prime h]
      exact div_self (Real.log_pos (by exact_mod_cast h.one_lt)).ne'
    rw [if_pos h,hu]
    norm_num
  rw [if_neg h]
  by_cases hpow : IsPrimePow m
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have h₂ : 2 ≤ k := by
      by_contra! hsmall
      have : k = 1 := by omega
      exact h (by rw [this,pow_one]; exact hp)
    have hu : 2*u ≤ 1 := by
      unfold u
      rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp, Nat.cast_pow,
        Real.log_pow,← mul_div_assoc]
      have hx := Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)
      rw [div_le_one (by positivity)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) hx.le
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg _)) (by linarith)
  · simp [u,vonMangoldt_eq_zero_iff.mpr hpow]

lemma powers_cover (T : ℕ) :
    let P := (Icc 1 T).filter IsPrimePow
    ((Icc 1 (T^2)).filter (fun n => IsPrimePow n ∧ ¬n.Prime)) ⊆
      P.image (fun m => m^2) ∪ P.image (fun m => m^2*m.minFac) := by
  intro P n hn
  obtain ⟨hb,hq,hnot⟩ := mem_filter.mp hn
  have hle := (mem_Icc.mp hb).2
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp hq
  have h₂ : 2 ≤ k := by
    by_contra! h
    exact hnot (by rw [show k=1 by omega,pow_one]; exact hp)
  let j := k/2
  have hj : 0 < j := by unfold j; omega
  have hsmall : p^j ≤ T := by
    rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0),← pow_mul]
    exact (Nat.pow_le_pow_right hp.pos (show j*2 ≤ k by unfold j; omega)).trans hle
  have hmem : p^j ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos hp.pos _),hsmall⟩,
    (isPrimePow_nat_iff _).mpr ⟨p,j,hp,hj,rfl⟩⟩
  by_cases h : k = j*2
  · exact mem_union_left _ (mem_image.mpr ⟨p^j,hmem,by rw [← pow_mul,← h]⟩)
  · have he : j*2+1 = k := by unfold j at h ⊢; omega
    exact mem_union_right _ (mem_image.mpr ⟨p^j,hmem,by
      rw [hp.pow_minFac hj.ne',← pow_mul,← pow_succ,he]⟩)

lemma cover_by_two {s t : Finset ℕ} {f g : ℕ → ℕ} (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : s ⊆ t.image f ∪ t.image g) :
    ∑ i ∈ s, w i ≤ ∑ j ∈ t, (w (f j) + w (g j)) := by
  have a := sum_le_sum_of_subset_of_nonneg (f:=w) h (fun i _ _ => hw i)
  have b := sum_union_inter (s₁:=t.image f) (s₂:=t.image g) (f:=w)
  have c : 0 ≤ ∑ i ∈ t.image f ∩ t.image g, w i := sum_nonneg (fun i _ => hw i)
  have d := sum_image_le_of_nonneg (s:=t) (g:=f) (f:=w) (fun i _ => hw i)
  have e := sum_image_le_of_nonneg (s:=t) (g:=g) (f:=w) (fun i _ => hw i)
  rw [sum_add_distrib]
  linarith

lemma square_terms {m : ℕ} (h : IsPrimePow m) :
    let w := fun n : ℕ => vonMangoldt n / Real.sqrt n
    w (m^2) + w (m^2*m.minFac) =
      (vonMangoldt m / (m : ℝ)) * (1 + (Real.sqrt m.minFac)⁻¹) := by
  intro w
  obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff m).mp h
  have hv : vonMangoldt ((p^j)^2 * (p^j).minFac) = vonMangoldt (p^j) := by
    rw [hp.pow_minFac hj.ne',← pow_mul,← pow_succ,vonMangoldt_apply_pow (by omega),
      vonMangoldt_apply_pow hj.ne']
  unfold w
  rw [hv,vonMangoldt_apply_pow (by decide : 2 ≠ 0),Nat.cast_mul,
    Real.sqrt_mul (by positivity),Nat.cast_pow,Real.sqrt_sq (by positivity)]
  simp only [Nat.cast_pow,div_eq_mul_inv,
    mul_inv_rev]
  ring

lemma single_base (T p : ℕ) (hp : p.Prime) :
    (∑ m ∈ (Icc 1 T).filter (fun m => IsPrimePow m ∧ m.minFac = p),
        vonMangoldt m / (m:ℝ)) ≤ Real.log p := by
  let S := (Icc 1 T).filter (fun m => IsPrimePow m ∧ m.minFac = p)
  let f (m : ℕ) := vonMangoldt m / (m : ℝ)
  have pos (m : ℕ) : 0 ≤ f m := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have sub : S ⊆ (Ico 1 (T+1)).image (fun j => p^j) := by
    intro m hm
    obtain ⟨hb,hq,he⟩ := mem_filter.mp hm
    obtain ⟨a,j,ha,hj,rfl⟩ := (isPrimePow_nat_iff m).mp hq
    rw [ha.pow_minFac hj.ne'] at he
    subst a
    have hjt : j < p^j := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le _)
    exact mem_image.mpr ⟨j,mem_Ico.mpr ⟨hj,by have := (mem_Icc.mp hb).2; omega⟩,rfl⟩
  refine (sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun i _ _ => pos i)).trans ?_
  refine (sum_image_le_of_nonneg (fun i _ => pos i)).trans ?_
  have hterm (j : ℕ) (hj : j ∈ Ico 1 (T+1)) :
      f (p^j) ≤ Real.log p * ((1:ℝ)/2)^j := by
    unfold f
    rw [vonMangoldt_apply_pow (show j ≠ 0 by have := (mem_Ico.mp hj).1; omega),
      vonMangoldt_apply_prime hp,Nat.cast_pow,one_div,inv_pow,← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _
  refine (sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hgeom := geom_sum_Ico_le_of_lt_one (m:=1) (n:=T+1) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  refine (mul_le_mul_of_nonneg_left hgeom (Real.log_natCast_nonneg p)).trans ?_
  norm_num

lemma proper_powers :
    ∃ C : ℝ, ∀ T : ℕ,
    (∑ n ∈ (Icc 1 (T^2)).filter (fun n => IsPrimePow n ∧ ¬n.Prime),
       vonMangoldt n / Real.sqrt n) ≤
    5/4 * (∑ n ∈ Icc 1 T, vonMangoldt n / (n:ℝ)) + C := by
  let F := (range 16).filter Nat.Prime
  refine ⟨∑ p ∈ F, Real.log p, ?_⟩
  intro T
  let P := (Icc 1 T).filter IsPrimePow
  let w (n : ℕ) := vonMangoldt n / Real.sqrt n
  let v (n : ℕ) := vonMangoldt n / (n:ℝ)
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hv (n : ℕ) : 0 ≤ v n := div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  let S := P.filter fun m => m.minFac < 16
  have small : ∑ m ∈ S, v m ≤ ∑ p ∈ F, Real.log p := by
    have maps (m : ℕ) (hm : m ∈ S) : m.minFac ∈ F := by
      obtain ⟨ht,hlo⟩ := mem_filter.mp hm
      obtain ⟨p,j,hp,hj,he⟩ := (isPrimePow_nat_iff m).mp (mem_filter.mp ht).2
      refine mem_filter.mpr ⟨mem_range.mpr hlo,?_⟩
      rw [← he,hp.pow_minFac hj.ne']
      exact hp
    rw [← sum_fiberwise_of_maps_to (g:=Nat.minFac) maps v]
    apply sum_le_sum
    intro p hp
    refine le_trans ?_ (single_base T p (mem_filter.mp hp).2)
    apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hv n)
    intro m hm
    obtain ⟨hs,he⟩ := mem_filter.mp hm
    obtain ⟨hI,hp'⟩ := mem_filter.mp (mem_filter.mp hs).1
    exact mem_filter.mpr ⟨hI,hp',he⟩
  have piece (m : ℕ) (hm : m ∈ P) :
      w (m^2) + w (m^2*m.minFac) ≤ 5/4 * v m + if m.minFac < 16 then v m else 0 := by
    have hq := (mem_filter.mp hm).2
    refine (square_terms hq).le.trans ?_
    change v m * (1 + (Real.sqrt m.minFac)⁻¹) ≤ _
    by_cases h : m.minFac < 16
    · rw [if_pos h]
      have hp : 1 ≤ m.minFac := by
        obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff _).mp hq
        rw [hp.pow_minFac hj.ne']
        exact hp.pos
      have he : (Real.sqrt m.minFac)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by
          apply (Real.le_sqrt (by norm_num) (by positivity)).2
          rw [one_pow]
          exact_mod_cast hp)
      nlinarith [hv m]
    · rw [if_neg h,add_zero]
      have hs : (4:ℝ) ≤ Real.sqrt m.minFac := by
        apply (Real.le_sqrt (by norm_num) (by positivity)).2
        norm_num
        exact_mod_cast (by omega : 16 ≤ m.minFac)
      have he : (Real.sqrt m.minFac)⁻¹ ≤ (4:ℝ)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hs
      nlinarith [hv m]
  refine (cover_by_two w hw (powers_cover T)).trans ((sum_le_sum piece).trans ?_)
  rw [sum_add_distrib,← Finset.mul_sum,← sum_filter]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hv n)) (by norm_num)) small

lemma invert_log (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (moebius x.1 : ℝ) * Real.log (x.2 : ℝ) =
    vonMangoldt n := by
  have h : (↑moebius : ArithmeticFunction ℝ) * ArithmeticFunction.log = vonMangoldt := by
    rw [← vonMangoldt_mul_zeta, mul_comm vonMangoldt, ← mul_assoc,
      coe_moebius_mul_coe_zeta,one_mul]
  have hh := congrArg (fun a : ArithmeticFunction ℝ => a n) h
  simpa only [mul_apply,intCoe_apply,log_apply] using hh

lemma triangular (t r : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 (t^2), ∑ x ∈ n.divisorsAntidiagonal with x.1 + r ≤ x.2, f x.1 x.2) =
    ∑ d ∈ Icc 1 t, ∑ a ∈ Icc (d+r) (t^2/d), f d a := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun i _ => ⟨i.2.1,i.2.2⟩)
      (fun j _ => ⟨j.1*j.2,(j.1,j.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,d,a⟩ h
    simp only [mem_sigma,mem_Icc,mem_filter,Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hn,ht⟩,⟨hd,he⟩,hr⟩ := h
    have hp : d ≠ 0 := fun h0 => he (by rw [←hd,h0,zero_mul])
    have hdt : d ≤ t := by
      rw [← Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0),sq]
      exact (Nat.mul_le_mul_left d (show d ≤ a by omega)).trans (hd.le.trans ht)
    exact ⟨⟨by omega,hdt⟩,hr,(Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [mul_comm,hd]; exact ht)⟩
  · rintro ⟨d,a⟩ h
    simp only [mem_sigma,mem_Icc,mem_filter,Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨hd,_⟩,ha,ht⟩ := h
    have hp : 0 < d*a := Nat.mul_pos hd (by omega)
    exact ⟨⟨hp,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp ht⟩,⟨trivial,hp.ne'⟩,ha⟩
  · rintro ⟨n,d,a⟩ h
    simp only [mem_sigma,mem_filter,Nat.mem_divisorsAntidiagonal] at h
    have hh : d*a = n := h.2.1.1
    subst n
    rfl
  · intro j _
    rfl
  · intro i _
    rfl

lemma swap_half (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ x ∈ n.divisorsAntidiagonal with ¬x.1 ≤ x.2, f x.1 x.2) =
    ∑ x ∈ n.divisorsAntidiagonal with x.1+1 ≤ x.2, f x.2 x.1 := by
  refine sum_bij' (fun i _ => i.swap) (fun j _ => j.swap) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d,a⟩ h
    simp only [mem_filter,Nat.mem_divisorsAntidiagonal,Prod.swap_prod_mk] at h ⊢
    exact ⟨⟨(mul_comm a d).trans h.1.1,h.1.2⟩,by omega⟩
  · rintro ⟨d,a⟩ h
    simp only [mem_filter,Nat.mem_divisorsAntidiagonal,Prod.swap_prod_mk] at h ⊢
    exact ⟨⟨(mul_comm a d).trans h.1.1,h.1.2⟩,by omega⟩
  · intro i _
    rfl
  · intro i _
    rfl
  · intro i _
    rfl

lemma hyperbola (w : ℕ → ℝ) (T : ℕ) :
    (∑ n ∈ Icc 1 (T^2), vonMangoldt n * w n) =
    (∑ d ∈ Icc 1 T, (moebius d : ℝ) *
      ∑ a ∈ Icc d (T^2/d), Real.log a * w (d*a)) +
    (∑ a ∈ Icc 2 T, Real.log a *
      ∑ d ∈ Icc (a+1) (T^2/a), (moebius d : ℝ) * w (a*d)) := by
  let f (d a : ℕ) := (moebius d : ℝ) * Real.log a * w (d*a)
  have point (n : ℕ) :
      vonMangoldt n * w n =
      (∑ x ∈ n.divisorsAntidiagonal with x.1 + 0 ≤ x.2, f x.1 x.2) +
      ∑ x ∈ n.divisorsAntidiagonal with x.1 + 1 ≤ x.2, f x.2 x.1 := by
    rw [← swap_half n f]
    simp only [Nat.add_zero]
    rw [sum_filter_add_sum_filter_not,← invert_log,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    unfold f
    rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
  simp_rw [point]
  rw [sum_add_distrib,triangular T 0 f,triangular T 1 (fun a d => f d a)]
  congr 1
  · apply sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    exact mul_assoc _ _ _
  · calc
      _ = ∑ a ∈ Icc 1 T, Real.log a *
          ∑ d ∈ Icc (a+1) (T^2/a), (moebius d : ℝ) * w (a*d) := by
            apply sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
            apply sum_congr rfl
            intro d _
            unfold f
            rw [mul_comm d a]
            ring
      _ = _ := by
        symm
        apply sum_subset
        · intro i hi
          simp only [mem_Icc] at hi ⊢
          omega
        · intro i hi hne
          have : i = 1 := by simp only [mem_Icc] at hi hne; omega
          simp [this]

lemma witness_bound (b : ℕ → ℕ) (T : ℕ) :
  let u := fun n : ℕ => vonMangoldt (b n - 1) / Real.log (↑(b n - 1 : ℕ))
  let w := fun n : ℕ => u n * (2*u n - 1) / Real.sqrt n
  let h := fun n : ℕ => vonMangoldt n / Real.sqrt n
  (∑ n ∈ Icc 1 (T^2), vonMangoldt n * w n) ≤
    (∑ n ∈ (Icc 1 (T^2)).filter (fun n => n.Prime ∧ (b n - 1).Prime), h n) +
    ∑ n ∈ (Icc 1 (T^2)).filter (fun n => IsPrimePow n ∧ ¬n.Prime), h n := by
  intro u w h
  rw [sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro n _
  have hpos : 0 ≤ h n := div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hu : u n * (2*u n - 1) ≤ if (b n-1).Prime then 1 else 0 := weight_le (b n - 1)
  have he : vonMangoldt n * w n = h n * (u n * (2*u n-1)) := by
    unfold w h
    ring
  rw [he]
  by_cases hpow : IsPrimePow n
  · refine (mul_le_mul_of_nonneg_left hu hpos).trans ?_
    split_ifs <;> first | linarith | tauto
  · have hz : h n = 0 := by unfold h; rw [vonMangoldt_eq_zero_iff.mpr hpow,zero_div]
    rw [hz]
    split_ifs <;> simp

lemma floor_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, Real.log n) =
      ∑ d ∈ Icc 1 N, (↑(N/d) : ℝ) * vonMangoldt d := by
  have elem (n : ℕ) (hn : n ∈ Icc 1 N) :
      Real.log n = ∑ d ∈ Icc 1 N, (if d ∣ n then vonMangoldt d else 0) := by
    have hs : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      obtain ⟨hp,hl⟩ := mem_Icc.mp hn
      simp only [mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans hl⟩,h.1⟩⟩
    rw [← sum_filter,hs,vonMangoldt_sum]
  rw [sum_congr rfl elem,sum_comm]
  apply sum_congr rfl
  intro d hd
  have hp := (mem_Icc.mp hd).1
  have cnt : ((Icc 1 N).filter (fun n => d ∣ n)).card = N/d := by
    have he : ((Icc 1 N).filter (fun n => d ∣ n)) = (Icc 1 (N/d)).image (· * d) := by
      ext n
      rw [mem_filter,mem_Icc,mem_image]
      constructor
      · rintro ⟨⟨hn,hN⟩,hv⟩
        refine ⟨n/d,mem_Icc.mpr ⟨?_,Nat.div_le_div_right hN⟩,Nat.div_mul_cancel hv⟩
        exact (Nat.le_div_iff_mul_le hp).mpr (by simpa using Nat.le_of_dvd hn hv)
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
        exact ⟨⟨Nat.mul_pos hlo hp,(Nat.le_div_iff_mul_le hp).mp hhi⟩,dvd_mul_left _ _⟩
    rw [he,card_image_of_injOn (fun _ _ _ _ e => Nat.mul_right_cancel hp e),Nat.card_Icc,Nat.add_sub_cancel]
  rw [← sum_filter,sum_const,cnt,nsmul_eq_mul]

lemma log_lower (N : ℕ) :
    (N:ℝ) * Real.log N - N ≤ ∑ n ∈ Icc 1 N, Real.log n := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    by_cases hz : n = 0
    · simp [hz]
    have hp : (0:ℝ) < n := by positivity
    have q := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < (n+1:ℝ)/n)
    rw [Real.log_div (by positivity) hp.ne'] at q
    have v := (le_div_iff₀ hp).mp (show Real.log ((n:ℝ)+1) - Real.log n + 1 ≤
        ((n:ℝ)+1)/n by linarith)
    linarith

lemma level_lo {T : ℕ} (ht : 1 ≤ T) :
    Real.log T - 1 ≤ (∑ n ∈ Icc 1 T, vonMangoldt n / (n:ℝ)) := by
  have hpos : (0:ℝ) < T := by exact_mod_cast ht
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_sub,mul_one]
  refine (log_lower T).trans ?_
  rw [floor_sum,Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  have hd₀ : (0:ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
  have hdiv : (↑(T/d) : ℝ) ≤ (T:ℝ)/d :=
    (le_div_iff₀ hd₀).mpr (by exact_mod_cast Nat.div_mul_le_self T d)
  refine (mul_le_mul_of_nonneg_right hdiv vonMangoldt_nonneg).trans ?_
  exact le_of_eq (by ring)

lemma level_hi {T : ℕ} (ht : 1 ≤ T) :
    15 * (∑ n ∈ Icc 1 T, vonMangoldt n / (n:ℝ)) ≤
      16 * (Real.log 16 + Real.log T) := by
  have hpos : (0:ℝ) < T := by exact_mod_cast ht
  have ub : (∑ n ∈ Icc 1 (16*T), Real.log n) ≤
      16 * (T : ℝ) * (Real.log 16 + Real.log T) := by
    refine (sum_le_sum (g:=fun _ => Real.log (↑(16*T : ℕ))) ?_).trans ?_
    · intro n hn
      exact Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
        (by exact_mod_cast (mem_Icc.mp hn).2)
    · rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,
        Nat.cast_ofNat,Real.log_mul (by norm_num) hpos.ne']
  rw [floor_sum] at ub
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc,Finset.mul_sum]
  have hsub : Icc 1 T ⊆ Icc 1 (16*T) := by
    intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg
    (f:=fun d : ℕ => (↑(16*T/d) : ℝ) * vonMangoldt d) hsub
    (fun d _ _ => mul_nonneg (Nat.cast_nonneg _) vonMangoldt_nonneg)).trans
      (ub.trans (le_of_eq (by ring))))
  apply sum_le_sum
  intro d hd
  obtain ⟨hp,hle⟩ := mem_Icc.mp hd
  have hs : 15*T ≤ (16*T/d)*d := by
    have hh := Nat.lt_mul_div_succ (16*T) hp
    rw [mul_add,mul_one,mul_comm d] at hh
    omega
  have hr : (T:ℝ)*15/d ≤ (↑(16*T/d) : ℝ) := by
    apply (div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < d)).mpr
    rw [mul_comm (T:ℝ)]
    exact_mod_cast hs
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hr vonMangoldt_nonneg)

lemma force_infinitely_many (b : ℕ → ℕ) :
  let u := fun n : ℕ => vonMangoldt (b n - 1) / Real.log (↑(b n - 1 : ℕ))
  let w := fun n : ℕ => u n * (2*u n - 1) / Real.sqrt n - 1/(n:ℝ)
  (∀ K : ℝ, ∃ T : ℕ, 1 ≤ T ∧ K - Real.log T / 3 <
    (∑ d ∈ Icc 1 T, (moebius d : ℝ) *
      ∑ a ∈ Icc d (T^2/d), Real.log a * w (d*a))) →
  (∃ C : ℝ, ∀ T : ℕ, 1 ≤ T → -C - Real.log T / 3 ≤
    (∑ a ∈ Icc 2 T, Real.log a *
      ∑ d ∈ Icc (a+1) (T^2/a), (moebius d : ℝ) * w (a*d))) →
  Set.Infinite {n : ℕ | n.Prime ∧ (b n - 1).Prime} := by
  intro u w h₁ h₂ finite
  obtain ⟨C,hC⟩ := h₂
  obtain ⟨B,hB⟩ := proper_powers
  let h (n : ℕ) := vonMangoldt n / Real.sqrt n
  obtain ⟨T,ht,hT⟩ := h₁ (C+B+1+4/3*Real.log 16+∑ n ∈ finite.toFinset, h n)
  have small : (∑ n ∈ (Icc 1 (T^2)).filter (fun n => n.Prime ∧ (b n - 1).Prime), h n)
      ≤ ∑ n ∈ finite.toFinset, h n := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      exact finite.mem_toFinset.mpr (mem_filter.mp hn).2
    · exact fun _ _ _ => div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  let raw (n : ℕ) := u n * (2*u n - 1) / Real.sqrt n
  have common : (∑ n ∈ Icc 1 (T^2), vonMangoldt n * raw n) ≤
      (∑ n ∈ finite.toFinset, h n) + (5/4 * (∑ n ∈ Icc 1 T, vonMangoldt n / (n:ℝ)) + B) :=
    (witness_bound b T).trans (add_le_add small (hB T))
  have he : (∑ n ∈ Icc 1 (T^2), vonMangoldt n * w n) =
      (∑ n ∈ Icc 1 (T^2), vonMangoldt n * raw n)
        - (∑ n ∈ Icc 1 (T^2), vonMangoldt n / (n:ℝ)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    change vonMangoldt n * (raw n - 1/(n:ℝ)) = _
    ring
  rw [hyperbola] at he
  have lo := level_lo (T:=T^2) (by nlinarith)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at lo
  linarith only [hC T ht,level_hi ht,lo,hT,common,he]

lemma abel_interval (d M : ℕ) (f g : ℕ → ℝ) :
    (∑ a ∈ Icc d M, f a * g a) =
      f M * (∑ a ∈ Icc d M, g a) -
        ∑ a ∈ Ico d M, (f (a+1) - f a) * (∑ i ∈ Icc d a, g i) := by
  rcases lt_or_ge M d with h | h
  · simp [Icc_eq_empty_of_lt h,Ico_eq_empty_of_le h.le]
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    have h₁ : Icc d (M+1) = insert (M+1) (Icc d M) := by
      ext x
      simp only [mem_insert,mem_Icc]
      omega
    have h₂ : Ico d (M+1) = insert M (Ico d M) := by
      ext x
      simp only [mem_insert,mem_Ico]
      omega
    rw [h₁,h₂,sum_insert (by simp),sum_insert (by simp),sum_insert (by simp),ih]
    ring

lemma block_identity (w : ℕ → ℝ) (T : ℕ) :
    (∑ d ∈ Icc 1 T, (moebius d : ℝ) *
      ∑ a ∈ Icc d (T^2/d), Real.log a * w (d*a)) =
    (∑ d ∈ Icc 1 T, (moebius d : ℝ) *
      (Real.log (↑(T^2/d : ℕ)) * (∑ i ∈ Icc d (T^2/d), w (d*i)) -
        ∑ a ∈ Ico d (T^2/d), (Real.log (↑(a+1 : ℕ)) - Real.log a) *
          (∑ i ∈ Icc d a, w (d*i)))) := by
  apply sum_congr rfl
  intro d _
  exact congrArg ((moebius d : ℝ) * ·)
    (abel_interval d (T^2/d) (fun a => Real.log a) (fun i => w (d*i)))

theorem main : H1 → H2 → OMA.R_oeis_a234647_R1.H2 := by
  intro h₁ h₂
  have rec_q : ∀ n : ℕ, 0 < n → n * q n =
      ∑ i ∈ Icc 1 n, (∑ d ∈ i.divisors with Odd d, d) * q (n-i) :=
    fun n _ => partition_rec n
  refine force_infinitely_many q ?_ (h₂ q q_zero rec_q)
  intro K
  obtain ⟨T,ht,h⟩ := h₁ q q_zero rec_q K
  refine ⟨T,ht,?_⟩
  let u := fun n : ℕ => vonMangoldt (q n - 1) / Real.log (↑(q n - 1 : ℕ))
  let w := fun n : ℕ => u n * (2*u n - 1) / Real.sqrt n - 1/(n:ℝ)
  exact lt_of_lt_of_eq h (block_identity w T).symm

end OMA.R_oeis_a234647_R1_H2_R2
