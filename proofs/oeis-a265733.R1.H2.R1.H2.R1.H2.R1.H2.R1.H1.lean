import OMAReductions.R_oeis_a265733_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @BAIPIAOKER with OpenAI Codex
-- Source: https://oeis.org/A265733
-- We use the repunit decomposition of @Air-crypto and the sieve of
-- @mattdax and @parton69. The digit counting and image argument below
-- adapt the preceding interval.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a099e803edeec76dd17c4143144d4b841a5cc300/reductions/oeis-a265733.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a099e803edeec76dd17c4143144d4b841a5cc300/proofs/oeis-a265733.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/364048

/-!
# A265733. A variable modulus sieve and 33 progressions of arbitrary length

For a prime with n digits we can use *any* positive modulus smaller
than 10^(n-1), with no need to certify its factorization. Each row in the
finite calculation selects its own modulus. For the infinite families we
use a single divisor of the 5040-digit repunit. Count one full cycle and
the initial segment separately to retain the constant term.
-/

open Finset
open OMA.S_oeis_a265733 (a)
open private rep raw rep_formula rep_add ofDigits_almost_ones from OMAReductions.R_oeis_a265733_R1

namespace DigitChangeSieve

private def weight (M r w : ℕ) : ℕ :=
  let u := Nat.sub (Nat.add r M) w
  Nat.add (Nat.div 1 (Nat.gcd u M)) <|
  Nat.add (Nat.div 1 (Nat.gcd (Nat.add u (Nat.mul 2 w)) M)) <|
  Nat.add (Nat.div 1 (Nat.gcd (Nat.add u (Nat.mul 3 w)) M)) <|
  Nat.add (Nat.div 1 (Nat.gcd (Nat.add u (Nat.mul 4 w)) M)) <|
  Nat.add (Nat.div 1 (Nat.gcd (Nat.add u (Nat.mul 5 w)) M)) <|
  Nat.add (Nat.div 1 (Nat.gcd (Nat.add u (Nat.mul 6 w)) M)) <|
  Nat.add (Nat.div 1 (Nat.gcd (Nat.add u (Nat.mul 7 w)) M)) <|
  Nat.add (Nat.div 1 (Nat.gcd (Nat.add u (Nat.mul 8 w)) M)) <|
  Nat.div 1 (Nat.gcd (Nat.add u (Nat.mul 9 w)) M)

private def walk (M r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1 % M, 0)
  | j+1 =>
    let s := walk M r j
    (Nat.mod (Nat.mul s.1 10) M, Nat.add s.2 (weight M r s.1))

private def scan (M n k : ℕ) : ℕ :=
  (walk M (((10^n-1)/9)%M) k).2

private def digitCount (M r w : ℕ) : ℕ :=
  ((range 10).filter (fun d => d ≠ 1 ∧ (r + M - w + d*w).gcd M = 1)).card

private lemma one_div_indicator (t : ℕ) : 1 / t = if t = 1 then 1 else 0 := by
  by_cases ht : t = 1
  · simp [ht]
  rw [if_neg ht]
  rcases eq_or_ne t 0 with h | h
  · simp [h]
  exact Nat.div_eq_of_lt (by omega)

private lemma weight_normal (M r w : ℕ) :
    weight M r w =
    let u := r + M - w
    1 / Nat.gcd u M +
    1 / Nat.gcd (u+2*w) M +
    1 / Nat.gcd (u+3*w) M +
    1 / Nat.gcd (u+4*w) M +
    1 / Nat.gcd (u+5*w) M +
    1 / Nat.gcd (u+6*w) M +
    1 / Nat.gcd (u+7*w) M +
    1 / Nat.gcd (u+8*w) M +
    1 / Nat.gcd (u+9*w) M := by
  simp only [add_assoc]
  rfl

private lemma weight_eq (M r w : ℕ) : weight M r w = digitCount M r w := by
  rw [weight_normal]
  unfold digitCount
  rw [card_filter, show (10 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by rfl]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, one_div_indicator]
  norm_num

private lemma walk_spec (M r k : ℕ) :
    (walk M r k).1 = 10^k % M ∧
    (walk M r k).2 = ∑ i ∈ range k, digitCount M r (10^i % M) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rcases ih with ⟨hw,hc⟩
    simp only [walk, weight_eq, hw, hc, pow_succ, sum_range_succ]
    exact ⟨Nat.mod_mul_mod _ _ _, rfl⟩

private lemma rep_closed (n : ℕ) : rep n = (10^n-1)/9 := by
  have h := rep_formula n
  omega

private lemma scan_eq (M n k : ℕ) :
    scan M n k = (walk M (rep n % M) k).2 := by rw [scan, rep_closed]

private lemma mod_raw {M : ℕ} (hM : 0 < M) (n i d : ℕ) :
    (rep n % M + M - 10^i % M + d*(10^i % M)).gcd M = Int.gcd (raw n i d) (M:ℤ) := by
  have h1 : ((rep n % M : ℕ) : ℤ) ≡ (rep n : ℤ) [ZMOD (M:ℤ)] := by
    exact_mod_cast Nat.mod_modEq (rep n) M
  have h2 : ((10^i % M : ℕ) : ℤ) ≡ (10:ℤ)^i [ZMOD (M:ℤ)] := by
    exact_mod_cast Nat.mod_modEq (10^i) M
  have h3 : (M:ℤ) ≡ 0 [ZMOD (M:ℤ)] := by simp [Int.ModEq]
  have hw : 10^i % M ≤ rep n % M + M := by have := Nat.mod_lt (10^i) hM; omega
  have he : ((rep n % M + M - 10^i % M + d*(10^i % M) : ℕ) : ℤ) ≡
      raw n i d [ZMOD (M:ℤ)] := by
    rw [Int.natCast_add, Int.natCast_sub hw, Int.natCast_add, Int.natCast_mul, raw]
    rw [show (rep n : ℤ) + ((d:ℤ)-1) * 10^i =
        ((rep n:ℤ) + 0 - 10^i) + (d:ℤ)*10^i by ring]
    exact ((h1.add h3).sub h2).add ((Int.ModEq.refl _).mul h2)
  rw [← Int.gcd_natCast_natCast]
  unfold Int.ModEq at he
  rw [← Int.gcd_emod _ (M:ℤ), he, Int.gcd_emod]

/-- Only the size of the modulus matters for the upper bound. -/
theorem card_bound (n M : ℕ) (hM : 0 < M) (hlt : M < 10^(n-1)) :
    a n ≤ 1 + scan M n n := by
  let r := rep n % M
  let good := ((range n) ×ˢ range 10).filter
    (fun (i,d) => d ≠ 1 ∧ (r + M - 10^i % M + d*(10^i % M)).gcd M = 1)
  let image := good.image (fun (i,d) => (raw n i d).toNat)
  have hcard : good.card = scan M n n := by
    rw [scan_eq, (walk_spec M (rep n % M) n).2]
    unfold good digitCount
    rw [card_filter, sum_product]
    simp_rw [card_filter]
    rfl
  unfold a
  calc
    _ ≤ (insert (rep n) image).card := by
      apply card_le_card
      intro p hp
      rcases mem_filter.mp hp with ⟨hpm,hprime,hcount⟩
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hpm
      have hd : (Nat.digits 10 p).length = n := by
        have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hhi
        have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hlo
        omega
      have hdl : (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count 1 + 1 := by omega
      rcases ofDigits_almost_ones (Nat.digits 10 p) hdl
        (fun d hm => Nat.digits_lt_base (by decide : 1 < 10) hm) with h | ⟨i,d,hi,hd',hd1,he⟩
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at h
        rw [Nat.ofDigits_digits, hd] at h
        exact mem_insert.mpr (Or.inl (by exact_mod_cast h))
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at he
        rw [Nat.ofDigits_digits, hd] at he
        have hc : p.Coprime M :=
          (hprime.coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt hM (hlt.trans_le hlo))
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨(i,d), mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_range.mpr (by omega), mem_range.mpr hd'⟩, hd1, ?_⟩, ?_⟩
        · change (rep n % M + M - 10^i % M + d*(10^i % M)).gcd M = 1
          rw [mod_raw hM, ← he, Int.gcd_natCast_natCast, hc.gcd_eq_one]
        · simp [← he]
    _ ≤ image.card + 1 := card_insert_le _ _
    _ ≤ 1 + scan M n n := by
      have h := card_image_le (s := good) (f := fun (i,d) => (raw n i d).toNat)
      change image.card ≤ good.card at h
      omega

private theorem scan_add (M n k t : ℕ) (ht : 10^t % M = 1) :
    scan M n (t+k) = scan M n t + scan M n k := by
  simp only [scan_eq, (walk_spec _ _ _).2]
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add, Nat.mul_mod, ht, one_mul, Nat.mod_mod]

private theorem progress (M r t : ℕ) (hr : rep t % M = 0) (ht : 10^t % M = 1)
    (hcycle : scan M r t ≤ 4*t) (hstart : 1 + scan M r r ≤ 4*r) (k : ℕ) :
    1 + scan M (r+t*k) (r+t*k) ≤ 4*(r+t*k) := by
  have hrep : rep (r+t*k) % M = rep r % M := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← add_assoc, rep_add, Nat.add_mod, Nat.mul_mod, hr, ih]
      simp
  have he : scan M (r+t*k) (r+t*k) = scan M r (r+t*k) := by
    rw [scan_eq, scan_eq, hrep]
  rw [he]
  clear he hrep
  induction k with
  | zero => simpa using hstart
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc, add_comm (r+t*k) t, scan_add _ _ _ _ ht]
    omega

private def sieveModulus : ℕ := 54036951281155106743089696231377579978949127703471577

private def certified (r : ℕ) : Prop :=
  scan sieveModulus r 5040 ≤ 4*5040 ∧ 1 + scan sieveModulus r r ≤ 4*r

private instance (r : ℕ) : Decidable (certified r) := by
  unfold certified
  infer_instance

private theorem periodic_bound (r k : ℕ) (hk : 54 < r+5040*k) (hc : certified r) :
    a (r+5040*k) ≤ 4*(r+5040*k) := by
  have hl : sieveModulus < 10^(r+5040*k-1) :=
    lt_of_lt_of_le (show sieveModulus < 10^54 by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
  apply (card_bound _ sieveModulus (by decide) hl).trans
  exact progress sieveModulus r 5040 (by rw [rep_closed]; decide +kernel)
    (by decide +kernel) hc.1 hc.2 k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle6 : certified 6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle174 : certified 174 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle426 : certified 426 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle834 : certified 834 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle1014 : certified 1014 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle1074 : certified 1074 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle1254 : certified 1254 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle1266 : certified 1266 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle1434 : certified 1434 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle1506 : certified 1506 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle1686 : certified 1686 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle1914 : certified 1914 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle2094 : certified 2094 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle2274 : certified 2274 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle2346 : certified 2346 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle2514 : certified 2514 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle2526 : certified 2526 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle2694 : certified 2694 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle2946 : certified 2946 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle3354 : certified 3354 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle3522 : certified 3522 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle3534 : certified 3534 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle3594 : certified 3594 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle3774 : certified 3774 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle3786 : certified 3786 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle3954 : certified 3954 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle4026 : certified 4026 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle4206 : certified 4206 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle4434 : certified 4434 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle4614 : certified 4614 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle4794 : certified 4794 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle4866 : certified 4866 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem cycle5034 : certified 5034 := by decide +kernel

/-- Residues for which a single pair of counts suffices at all lengths above 2040. -/
def offsets : List ℕ :=
  [6, 174, 426, 834, 1014, 1074, 1254, 1266,
   1434, 1506, 1686, 1914, 2094, 2274, 2346, 2514,
   2526, 2694, 2946, 3354, 3522, 3534, 3594, 3774,
   3786, 3954, 4026, 4206, 4434, 4614, 4794, 4866,
   5034]

private theorem certified_of_mem {r : ℕ} (h : r ∈ offsets) : certified r := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl
  · exact cycle6
  · exact cycle174
  · exact cycle426
  · exact cycle834
  · exact cycle1014
  · exact cycle1074
  · exact cycle1254
  · exact cycle1266
  · exact cycle1434
  · exact cycle1506
  · exact cycle1686
  · exact cycle1914
  · exact cycle2094
  · exact cycle2274
  · exact cycle2346
  · exact cycle2514
  · exact cycle2526
  · exact cycle2694
  · exact cycle2946
  · exact cycle3354
  · exact cycle3522
  · exact cycle3534
  · exact cycle3594
  · exact cycle3774
  · exact cycle3786
  · exact cycle3954
  · exact cycle4026
  · exact cycle4206
  · exact cycle4434
  · exact cycle4614
  · exact cycle4794
  · exact cycle4866
  · exact cycle5034

/-- The interval and periodic estimates use the same variable-modulus bound. -/
private def Covers (l h : ℕ) : Prop :=
  ∀ j : ℕ, l ≤ j → j ≤ h → a (6*j) ≤ 4*(6*j)

private theorem combine {l m h : ℕ} (x : Covers l m) (y : Covers (m+1) h) : Covers l h := by
  intro j hj hj'
  rcases le_or_gt j m with h | h
  · exact x j hj h
  · exact y j h hj'

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2046 : a 2046 ≤ 4*2046 :=
  (card_bound 2046 130665381436376063538387
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2052 : a 2052 ≤ 4*2052 :=
  (card_bound 2052 4331974641094539231009
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2058 : a 2058 ≤ 4*2058 :=
  (card_bound 2058 25213280547495611815987029
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2064 : a 2064 ≤ 4*2064 :=
  (card_bound 2064 16955999111937290085031827
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2070 : a 2070 ≤ 4*2070 :=
  (card_bound 2070 2268487022670410493573235970129074539
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2076 : a 2076 ≤ 4*2076 :=
  (card_bound 2076 570946515071554579461
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2082 : a 2082 ≤ 4*2082 :=
  (card_bound 2082 11874885915766381179
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2088 : a 2088 ≤ 4*2088 :=
  (card_bound 2088 143290877375473535279196289982967540571762007054289
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2094 : a 2094 ≤ 4*2094 :=
  (card_bound 2094 41267692647358401
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2100 : a 2100 ≤ 4*2100 :=
  (card_bound 2100 305163979730950621990746455866463540350030147144580625177
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group341 : Covers 341 350 := by
  intro j hl hh
  interval_cases j
  · exact at2046
  · exact at2052
  · exact at2058
  · exact at2064
  · exact at2070
  · exact at2076
  · exact at2082
  · exact at2088
  · exact at2094
  · exact at2100

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2106 : a 2106 ≤ 4*2106 :=
  (card_bound 2106 773230522012216648519377
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2112 : a 2112 ≤ 4*2112 :=
  (card_bound 2112 294283446388679459980582475497114774847390400067773
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2118 : a 2118 ≤ 4*2118 :=
  (card_bound 2118 730842979710798318816629877
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2124 : a 2124 ≤ 4*2124 :=
  (card_bound 2124 4928998112340929952900771
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2130 : a 2130 ≤ 4*2130 :=
  (card_bound 2130 345872410612959642691503
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2136 : a 2136 ≤ 4*2136 :=
  (card_bound 2136 581915734020400812501
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2142 : a 2142 ≤ 4*2142 :=
  (card_bound 2142 13077626773620173545243884939
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2148 : a 2148 ≤ 4*2148 :=
  (card_bound 2148 10748582610734105449740493070523
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2154 : a 2154 ≤ 4*2154 :=
  (card_bound 2154 11317159784495757759
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2160 : a 2160 ≤ 4*2160 :=
  (card_bound 2160 12355778575273735449583723353432778747385755333384624562066911201888369282336942361240133
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group351 : Covers 351 360 := by
  intro j hl hh
  interval_cases j
  · exact at2106
  · exact at2112
  · exact at2118
  · exact at2124
  · exact at2130
  · exact at2136
  · exact at2142
  · exact at2148
  · exact at2154
  · exact at2160

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2166 : a 2166 ≤ 4*2166 :=
  (card_bound 2166 7874380427021251521
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2172 : a 2172 ≤ 4*2172 :=
  (card_bound 2172 3838766739893281707
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2178 : a 2178 ≤ 4*2178 :=
  (card_bound 2178 1220512720592328851652390181115728620987
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2184 : a 2184 ≤ 4*2184 :=
  (card_bound 2184 1398854039942926832990350011267
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2190 : a 2190 ≤ 4*2190 :=
  (card_bound 2190 24177606607402396317590673
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2196 : a 2196 ≤ 4*2196 :=
  (card_bound 2196 4663615129817160839886947271
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2202 : a 2202 ≤ 4*2202 :=
  (card_bound 2202 516860910333685627521
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2208 : a 2208 ≤ 4*2208 :=
  (card_bound 2208 1783218234932010671404422298586776851
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2214 : a 2214 ≤ 4*2214 :=
  (card_bound 2214 1247382923387785431806204331
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2220 : a 2220 ≤ 4*2220 :=
  (card_bound 2220 9705280656927852142149740163
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group361 : Covers 361 370 := by
  intro j hl hh
  interval_cases j
  · exact at2166
  · exact at2172
  · exact at2178
  · exact at2184
  · exact at2190
  · exact at2196
  · exact at2202
  · exact at2208
  · exact at2214
  · exact at2220

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2226 : a 2226 ≤ 4*2226 :=
  (card_bound 2226 24471351545844147861
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2232 : a 2232 ≤ 4*2232 :=
  (card_bound 2232 79472143793692979286224169
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2238 : a 2238 ≤ 4*2238 :=
  (card_bound 2238 4566412017334694578401471468459
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2244 : a 2244 ≤ 4*2244 :=
  (card_bound 2244 10813591769856449217295953
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2250 : a 2250 ≤ 4*2250 :=
  (card_bound 2250 75456365846702592597892795502607
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2256 : a 2256 ≤ 4*2256 :=
  (card_bound 2256 12407851762731785736301611
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2262 : a 2262 ≤ 4*2262 :=
  (card_bound 2262 21418280559935428827
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2268 : a 2268 ≤ 4*2268 :=
  (card_bound 2268 40911139733058914943112428219838670840316036331044651
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2274 : a 2274 ≤ 4*2274 :=
  (card_bound 2274 14306598218136146601
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2280 : a 2280 ≤ 4*2280 :=
  (card_bound 2280 7703740638211693862985726616540809
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group371 : Covers 371 380 := by
  intro j hl hh
  interval_cases j
  · exact at2226
  · exact at2232
  · exact at2238
  · exact at2244
  · exact at2250
  · exact at2256
  · exact at2262
  · exact at2268
  · exact at2274
  · exact at2280

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2286 : a 2286 ≤ 4*2286 :=
  (card_bound 2286 7012874150971839012220197
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2292 : a 2292 ≤ 4*2292 :=
  (card_bound 2292 402780789444274331559
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2298 : a 2298 ≤ 4*2298 :=
  (card_bound 2298 122640018105790470914517
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2304 : a 2304 ≤ 4*2304 :=
  (card_bound 2304 1930177520034234425918545240898340314451
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2310 : a 2310 ≤ 4*2310 :=
  (card_bound 2310 101393046916254974749852608507079096587177
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2316 : a 2316 ≤ 4*2316 :=
  (card_bound 2316 25146693314332597497
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2322 : a 2322 ≤ 4*2322 :=
  (card_bound 2322 12048871119258230096169939
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2328 : a 2328 ≤ 4*2328 :=
  (card_bound 2328 3361574058829499054160528240357198744243
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2334 : a 2334 ≤ 4*2334 :=
  (card_bound 2334 82810590612466731
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2340 : a 2340 ≤ 4*2340 :=
  (card_bound 2340 2012759456283686891153476502137271892079149320830163998721965233
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group381 : Covers 381 390 := by
  intro j hl hh
  interval_cases j
  · exact at2286
  · exact at2292
  · exact at2298
  · exact at2304
  · exact at2310
  · exact at2316
  · exact at2322
  · exact at2328
  · exact at2334
  · exact at2340

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2346 : a 2346 ≤ 4*2346 :=
  (card_bound 2346 68615643106173025023
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2352 : a 2352 ≤ 4*2352 :=
  (card_bound 2352 6538226906123227391987232184346754150816452364696756235742631
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2358 : a 2358 ≤ 4*2358 :=
  (card_bound 2358 721207825066373557221765322272385269297
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2364 : a 2364 ≤ 4*2364 :=
  (card_bound 2364 4072638542585764641
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2370 : a 2370 ≤ 4*2370 :=
  (card_bound 2370 43325083425138102345333513
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2376 : a 2376 ≤ 4*2376 :=
  (card_bound 2376 29179730089594256089386801917478453
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2382 : a 2382 ≤ 4*2382 :=
  (card_bound 2382 16440665130186889011
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2388 : a 2388 ≤ 4*2388 :=
  (card_bound 2388 7044827999784489904647777
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2394 : a 2394 ≤ 4*2394 :=
  (card_bound 2394 5633642044824084893298601317
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2400 : a 2400 ≤ 4*2400 :=
  (card_bound 2400 568000099252058971068871107026283425885707903410159
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group391 : Covers 391 400 := by
  intro j hl hh
  interval_cases j
  · exact at2346
  · exact at2352
  · exact at2358
  · exact at2364
  · exact at2370
  · exact at2376
  · exact at2382
  · exact at2388
  · exact at2394
  · exact at2400

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2406 : a 2406 ≤ 4*2406 :=
  (card_bound 2406 8619226445986940847
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2412 : a 2412 ≤ 4*2412 :=
  (card_bound 2412 146958278710706280087001957239
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2418 : a 2418 ≤ 4*2418 :=
  (card_bound 2418 23474799147542162020812813
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2424 : a 2424 ≤ 4*2424 :=
  (card_bound 2424 148522425837842885199
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2430 : a 2430 ≤ 4*2430 :=
  (card_bound 2430 14717676682614867253810608689151
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2436 : a 2436 ≤ 4*2436 :=
  (card_bound 2436 1315321394592856593994578536641687797
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2442 : a 2442 ≤ 4*2442 :=
  (card_bound 2442 7805549023505529053331
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2448 : a 2448 ≤ 4*2448 :=
  (card_bound 2448 14041174208429958253946116418550009330788762043461313072070401174429297531536385443467727816561853
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2454 : a 2454 ≤ 4*2454 :=
  (card_bound 2454 6747747604734346917
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2460 : a 2460 ≤ 4*2460 :=
  (card_bound 2460 85701505222711381948264626465570810137529
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group401 : Covers 401 410 := by
  intro j hl hh
  interval_cases j
  · exact at2406
  · exact at2412
  · exact at2418
  · exact at2424
  · exact at2430
  · exact at2436
  · exact at2442
  · exact at2448
  · exact at2454
  · exact at2460

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2466 : a 2466 ≤ 4*2466 :=
  (card_bound 2466 2553249169642681091757
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2472 : a 2472 ≤ 4*2472 :=
  (card_bound 2472 26112698216907577611
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2478 : a 2478 ≤ 4*2478 :=
  (card_bound 2478 64519780475255121272903948553
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2484 : a 2484 ≤ 4*2484 :=
  (card_bound 2484 5274557373938119397977483203
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2490 : a 2490 ≤ 4*2490 :=
  (card_bound 2490 6886940831848578782769117
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2496 : a 2496 ≤ 4*2496 :=
  (card_bound 2496 297315040572937025568345783335945191971
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2502 : a 2502 ≤ 4*2502 :=
  (card_bound 2502 576674802401286238982381679
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2508 : a 2508 ≤ 4*2508 :=
  (card_bound 2508 457209660907420469414363949581765930403
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2514 : a 2514 ≤ 4*2514 :=
  (card_bound 2514 18045556629693922833
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2520 : a 2520 ≤ 4*2520 :=
  (card_bound 2520 44832163248170879446138054448952493893093008362321839781143699
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group411 : Covers 411 420 := by
  intro j hl hh
  interval_cases j
  · exact at2466
  · exact at2472
  · exact at2478
  · exact at2484
  · exact at2490
  · exact at2496
  · exact at2502
  · exact at2508
  · exact at2514
  · exact at2520

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2526 : a 2526 ≤ 4*2526 :=
  (card_bound 2526 2261255951705728231779
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2532 : a 2532 ≤ 4*2532 :=
  (card_bound 2532 344382921258561696189
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2538 : a 2538 ≤ 4*2538 :=
  (card_bound 2538 7129402367586073762282352056687826130969
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2544 : a 2544 ≤ 4*2544 :=
  (card_bound 2544 1067121626688308785881
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2550 : a 2550 ≤ 4*2550 :=
  (card_bound 2550 124267222942476316144575116109
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2556 : a 2556 ≤ 4*2556 :=
  (card_bound 2556 147592206433911132391701
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2562 : a 2562 ≤ 4*2562 :=
  (card_bound 2562 1522813121443698546273
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2568 : a 2568 ≤ 4*2568 :=
  (card_bound 2568 359672244218185820881583285781
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2574 : a 2574 ≤ 4*2574 :=
  (card_bound 2574 7910836020362631294160595201230320166921617
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2580 : a 2580 ≤ 4*2580 :=
  (card_bound 2580 5116595761875249726926721079833483
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group421 : Covers 421 430 := by
  intro j hl hh
  interval_cases j
  · exact at2526
  · exact at2532
  · exact at2538
  · exact at2544
  · exact at2550
  · exact at2556
  · exact at2562
  · exact at2568
  · exact at2574
  · exact at2580

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2586 : a 2586 ≤ 4*2586 :=
  (card_bound 2586 192414492339832623
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2592 : a 2592 ≤ 4*2592 :=
  (card_bound 2592 1755197668693924085973745952570527413544725330921
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2598 : a 2598 ≤ 4*2598 :=
  (card_bound 2598 242958630450083237752587
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2604 : a 2604 ≤ 4*2604 :=
  (card_bound 2604 2890111776525519185971291863
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2610 : a 2610 ≤ 4*2610 :=
  (card_bound 2610 3357293240621434328291339708691
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2616 : a 2616 ≤ 4*2616 :=
  (card_bound 2616 246477796525600710357
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2622 : a 2622 ≤ 4*2622 :=
  (card_bound 2622 970926805906157722461
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2628 : a 2628 ≤ 4*2628 :=
  (card_bound 2628 3430402927815454257144584622281552481940235588941791
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2634 : a 2634 ≤ 4*2634 :=
  (card_bound 2634 4001734315371455691
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2640 : a 2640 ≤ 4*2640 :=
  (card_bound 2640 3257894345930084210804426257543428022346367325976555689093265201340843
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group431 : Covers 431 440 := by
  intro j hl hh
  interval_cases j
  · exact at2586
  · exact at2592
  · exact at2598
  · exact at2604
  · exact at2610
  · exact at2616
  · exact at2622
  · exact at2628
  · exact at2634
  · exact at2640

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2646 : a 2646 ≤ 4*2646 :=
  (card_bound 2646 8134164053860122405783033
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2652 : a 2652 ≤ 4*2652 :=
  (card_bound 2652 124100158174197921457329
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2658 : a 2658 ≤ 4*2658 :=
  (card_bound 2658 86323182113193080582588010243
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2664 : a 2664 ≤ 4*2664 :=
  (card_bound 2664 2197283266939866659115165093
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2670 : a 2670 ≤ 4*2670 :=
  (card_bound 2670 46460518348207750419838306659537
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2676 : a 2676 ≤ 4*2676 :=
  (card_bound 2676 9918571707873837813
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2682 : a 2682 ≤ 4*2682 :=
  (card_bound 2682 810949084061593070398371
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2688 : a 2688 ≤ 4*2688 :=
  (card_bound 2688 1423472794823001200046894904969092011771543762456515309966449
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2694 : a 2694 ≤ 4*2694 :=
  (card_bound 2694 631204668516684199917
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2700 : a 2700 ≤ 4*2700 :=
  (card_bound 2700 6817566630579565533571827254896175487530807907
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group441 : Covers 441 450 := by
  intro j hl hh
  interval_cases j
  · exact at2646
  · exact at2652
  · exact at2658
  · exact at2664
  · exact at2670
  · exact at2676
  · exact at2682
  · exact at2688
  · exact at2694
  · exact at2700

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2706 : a 2706 ≤ 4*2706 :=
  (card_bound 2706 9179237502659981658206697
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2712 : a 2712 ≤ 4*2712 :=
  (card_bound 2712 4216350353653276629
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2718 : a 2718 ≤ 4*2718 :=
  (card_bound 2718 11011802680490886079199451013870767
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2724 : a 2724 ≤ 4*2724 :=
  (card_bound 2724 8979726732922957137
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2730 : a 2730 ≤ 4*2730 :=
  (card_bound 2730 10052767498400591371933558011
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2736 : a 2736 ≤ 4*2736 :=
  (card_bound 2736 6569181540797485277093154079309161
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2742 : a 2742 ≤ 4*2742 :=
  (card_bound 2742 142655258134085551161069
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2748 : a 2748 ≤ 4*2748 :=
  (card_bound 2748 3769640144026573201543996209095988124371
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2754 : a 2754 ≤ 4*2754 :=
  (card_bound 2754 889333980437338357803
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2760 : a 2760 ≤ 4*2760 :=
  (card_bound 2760 6493090692969000441697174002291120426219445269
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group451 : Covers 451 460 := by
  intro j hl hh
  interval_cases j
  · exact at2706
  · exact at2712
  · exact at2718
  · exact at2724
  · exact at2730
  · exact at2736
  · exact at2742
  · exact at2748
  · exact at2754
  · exact at2760

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2766 : a 2766 ≤ 4*2766 :=
  (card_bound 2766 8521589777187381783
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2772 : a 2772 ≤ 4*2772 :=
  (card_bound 2772 2104032774778734069277614176608758184613455017982239600002354381035497942068700741016374353260047
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2778 : a 2778 ≤ 4*2778 :=
  (card_bound 2778 333361841780346768079131
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2784 : a 2784 ≤ 4*2784 :=
  (card_bound 2784 14788046128582755257839242255815073
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2790 : a 2790 ≤ 4*2790 :=
  (card_bound 2790 1229055672218281976302736182196365060316049
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2796 : a 2796 ≤ 4*2796 :=
  (card_bound 2796 4791045994769125329
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2802 : a 2802 ≤ 4*2802 :=
  (card_bound 2802 10667270398908783093
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2808 : a 2808 ≤ 4*2808 :=
  (card_bound 2808 267879400299621854054016697468163401395009
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2814 : a 2814 ≤ 4*2814 :=
  (card_bound 2814 628578249996813016047
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2820 : a 2820 ≤ 4*2820 :=
  (card_bound 2820 18979132779998593012024390029
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group461 : Covers 461 470 := by
  intro j hl hh
  interval_cases j
  · exact at2766
  · exact at2772
  · exact at2778
  · exact at2784
  · exact at2790
  · exact at2796
  · exact at2802
  · exact at2808
  · exact at2814
  · exact at2820

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2826 : a 2826 ≤ 4*2826 :=
  (card_bound 2826 7373189789396827372283097
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2832 : a 2832 ≤ 4*2832 :=
  (card_bound 2832 3857244949116428552356065063
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2838 : a 2838 ≤ 4*2838 :=
  (card_bound 2838 4275065448137854970190015093827319
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2844 : a 2844 ≤ 4*2844 :=
  (card_bound 2844 617540612694188838459
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2850 : a 2850 ≤ 4*2850 :=
  (card_bound 2850 24858665948455984946255199
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2856 : a 2856 ≤ 4*2856 :=
  (card_bound 2856 199448765602805398554777
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2862 : a 2862 ≤ 4*2862 :=
  (card_bound 2862 61776545978993411842264947
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2868 : a 2868 ≤ 4*2868 :=
  (card_bound 2868 93637040363537768231140522173
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2874 : a 2874 ≤ 4*2874 :=
  (card_bound 2874 8452056041585439339
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2880 : a 2880 ≤ 4*2880 :=
  (card_bound 2880 62654210413738697969042966774679222309621141923658804565277257528913798266870771547741971535451
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group471 : Covers 471 480 := by
  intro j hl hh
  interval_cases j
  · exact at2826
  · exact at2832
  · exact at2838
  · exact at2844
  · exact at2850
  · exact at2856
  · exact at2862
  · exact at2868
  · exact at2874
  · exact at2880

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2886 : a 2886 ≤ 4*2886 :=
  (card_bound 2886 7941154905944476041
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2892 : a 2892 ≤ 4*2892 :=
  (card_bound 2892 17310665110084798641
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2898 : a 2898 ≤ 4*2898 :=
  (card_bound 2898 651913778501304603631094397772431130773
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2904 : a 2904 ≤ 4*2904 :=
  (card_bound 2904 14524711504308996051993771
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2910 : a 2910 ≤ 4*2910 :=
  (card_bound 2910 185854911159364533335571
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2916 : a 2916 ≤ 4*2916 :=
  (card_bound 2916 391206279051744284775101272180622133
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2922 : a 2922 ≤ 4*2922 :=
  (card_bound 2922 11544032349504025539
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2928 : a 2928 ≤ 4*2928 :=
  (card_bound 2928 64999005367139429657776307848857388538890151352651
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2934 : a 2934 ≤ 4*2934 :=
  (card_bound 2934 2993673539782026303027
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2940 : a 2940 ≤ 4*2940 :=
  (card_bound 2940 2781397846966484962111225195565243073607125281321979467867706927
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group481 : Covers 481 490 := by
  intro j hl hh
  interval_cases j
  · exact at2886
  · exact at2892
  · exact at2898
  · exact at2904
  · exact at2910
  · exact at2916
  · exact at2922
  · exact at2928
  · exact at2934
  · exact at2940

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2946 : a 2946 ≤ 4*2946 :=
  (card_bound 2946 50941807650066190263
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2952 : a 2952 ≤ 4*2952 :=
  (card_bound 2952 52000007003924992971272968399557
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2958 : a 2958 ≤ 4*2958 :=
  (card_bound 2958 231617051244934796029318990827
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2964 : a 2964 ≤ 4*2964 :=
  (card_bound 2964 2969612006332538679
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2970 : a 2970 ≤ 4*2970 :=
  (card_bound 2970 242511568186886785826575237595678792509509
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2976 : a 2976 ≤ 4*2976 :=
  (card_bound 2976 26607713299962951326877231
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2982 : a 2982 ≤ 4*2982 :=
  (card_bound 2982 3526945085156132550981
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2988 : a 2988 ≤ 4*2988 :=
  (card_bound 2988 118551596997991576425229491324277729683
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at2994 : a 2994 ≤ 4*2994 :=
  (card_bound 2994 16117560017900215791
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3000 : a 3000 ≤ 4*3000 :=
  (card_bound 3000 10539332291869849281001209
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group491 : Covers 491 500 := by
  intro j hl hh
  interval_cases j
  · exact at2946
  · exact at2952
  · exact at2958
  · exact at2964
  · exact at2970
  · exact at2976
  · exact at2982
  · exact at2988
  · exact at2994
  · exact at3000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3006 : a 3006 ≤ 4*3006 :=
  (card_bound 3006 167324976609672047191683199941
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3012 : a 3012 ≤ 4*3012 :=
  (card_bound 3012 5140043600874055167
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3018 : a 3018 ≤ 4*3018 :=
  (card_bound 3018 28769017895404117409711073
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3024 : a 3024 ≤ 4*3024 :=
  (card_bound 3024 70406395050448371643641979827253774219897972154015458143
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3030 : a 3030 ≤ 4*3030 :=
  (card_bound 3030 15959485612185545188831233
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3036 : a 3036 ≤ 4*3036 :=
  (card_bound 3036 535944758461777136517786484149
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3042 : a 3042 ≤ 4*3042 :=
  (card_bound 3042 57061634923279542530918013
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3048 : a 3048 ≤ 4*3048 :=
  (card_bound 3048 406295546174518041033843374938659
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3054 : a 3054 ≤ 4*3054 :=
  (card_bound 3054 7420944526561317507
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3060 : a 3060 ≤ 4*3060 :=
  (card_bound 3060 362715518510287412654678518068647769169789791655209
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group501 : Covers 501 510 := by
  intro j hl hh
  interval_cases j
  · exact at3006
  · exact at3012
  · exact at3018
  · exact at3024
  · exact at3030
  · exact at3036
  · exact at3042
  · exact at3048
  · exact at3054
  · exact at3060

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3066 : a 3066 ≤ 4*3066 :=
  (card_bound 3066 12676178265798521229
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3072 : a 3072 ≤ 4*3072 :=
  (card_bound 3072 33886426350633552049631161935351
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3078 : a 3078 ≤ 4*3078 :=
  (card_bound 3078 242404374751213007087080692830667903
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3084 : a 3084 ≤ 4*3084 :=
  (card_bound 3084 384046799237563897533
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3090 : a 3090 ≤ 4*3090 :=
  (card_bound 3090 2078644374674414761263
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3096 : a 3096 ≤ 4*3096 :=
  (card_bound 3096 2161098437424081709831469367
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3102 : a 3102 ≤ 4*3102 :=
  (card_bound 3102 8243665293607213957977
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3108 : a 3108 ≤ 4*3108 :=
  (card_bound 3108 11529330458852497970223084433853757
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3114 : a 3114 ≤ 4*3114 :=
  (card_bound 3114 188335385394429063645813
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3120 : a 3120 ≤ 4*3120 :=
  (card_bound 3120 1537193925689995322860069177579253302635848261904420279897738738388371
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group511 : Covers 511 520 := by
  intro j hl hh
  interval_cases j
  · exact at3066
  · exact at3072
  · exact at3078
  · exact at3084
  · exact at3090
  · exact at3096
  · exact at3102
  · exact at3108
  · exact at3114
  · exact at3120

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3126 : a 3126 ≤ 4*3126 :=
  (card_bound 3126 587309921283302023821
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3132 : a 3132 ≤ 4*3132 :=
  (card_bound 3132 65311728894517714192391997
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3138 : a 3138 ≤ 4*3138 :=
  (card_bound 3138 57839800198243177475664325197
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3144 : a 3144 ≤ 4*3144 :=
  (card_bound 3144 48658921181213637
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3150 : a 3150 ≤ 4*3150 :=
  (card_bound 3150 713733025325394650695537100392299056272950867933
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3156 : a 3156 ≤ 4*3156 :=
  (card_bound 3156 37784911661639059701
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3162 : a 3162 ≤ 4*3162 :=
  (card_bound 3162 1056864846503207924931
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3168 : a 3168 ≤ 4*3168 :=
  (card_bound 3168 211374249176230942633968242326154204958054631132530554316036366745737732703419274218599602734251499023955893650277859
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3174 : a 3174 ≤ 4*3174 :=
  (card_bound 3174 5237783023069760793
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3180 : a 3180 ≤ 4*3180 :=
  (card_bound 3180 58584995550907206317024975379591
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group521 : Covers 521 530 := by
  intro j hl hh
  interval_cases j
  · exact at3126
  · exact at3132
  · exact at3138
  · exact at3144
  · exact at3150
  · exact at3156
  · exact at3162
  · exact at3168
  · exact at3174
  · exact at3180

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3186 : a 3186 ≤ 4*3186 :=
  (card_bound 3186 746657371533189023293701
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3192 : a 3192 ≤ 4*3192 :=
  (card_bound 3192 7447447288650143336412065187
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3198 : a 3198 ≤ 4*3198 :=
  (card_bound 3198 657252097533476831680812241689
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3204 : a 3204 ≤ 4*3204 :=
  (card_bound 3204 16804079971146960464577657104241
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3210 : a 3210 ≤ 4*3210 :=
  (card_bound 3210 15936260465935452324307143
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3216 : a 3216 ≤ 4*3216 :=
  (card_bound 3216 266258343391706075779277073039
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3222 : a 3222 ≤ 4*3222 :=
  (card_bound 3222 175099727455943124438597
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3228 : a 3228 ≤ 4*3228 :=
  (card_bound 3228 1335288222010033838709623309185071
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3234 : a 3234 ≤ 4*3234 :=
  (card_bound 3234 2583756783842922782283
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3240 : a 3240 ≤ 4*3240 :=
  (card_bound 3240 9152977296541245642470625829213862502321092223
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group531 : Covers 531 540 := by
  intro j hl hh
  interval_cases j
  · exact at3186
  · exact at3192
  · exact at3198
  · exact at3204
  · exact at3210
  · exact at3216
  · exact at3222
  · exact at3228
  · exact at3234
  · exact at3240

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3246 : a 3246 ≤ 4*3246 :=
  (card_bound 3246 15454518707617375197
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3252 : a 3252 ≤ 4*3252 :=
  (card_bound 3252 3577120237668895519132587
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3258 : a 3258 ≤ 4*3258 :=
  (card_bound 3258 279297414509479294364607870363
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3264 : a 3264 ≤ 4*3264 :=
  (card_bound 3264 21175252872525635355504039
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3270 : a 3270 ≤ 4*3270 :=
  (card_bound 3270 5818883007912174543655444503
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3276 : a 3276 ≤ 4*3276 :=
  (card_bound 3276 104071991936558982218975846215929923779202943
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3282 : a 3282 ≤ 4*3282 :=
  (card_bound 3282 4422152283003885158589
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3288 : a 3288 ≤ 4*3288 :=
  (card_bound 3288 195488007565346925791515974213183147
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3294 : a 3294 ≤ 4*3294 :=
  (card_bound 3294 697018941597637064330488389
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3300 : a 3300 ≤ 4*3300 :=
  (card_bound 3300 49172263457578374303094949925515903228387259
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group541 : Covers 541 550 := by
  intro j hl hh
  interval_cases j
  · exact at3246
  · exact at3252
  · exact at3258
  · exact at3264
  · exact at3270
  · exact at3276
  · exact at3282
  · exact at3288
  · exact at3294
  · exact at3300

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3306 : a 3306 ≤ 4*3306 :=
  (card_bound 3306 11586275190640301109
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3312 : a 3312 ≤ 4*3312 :=
  (card_bound 3312 38131218857056249886901478060763347869
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3318 : a 3318 ≤ 4*3318 :=
  (card_bound 3318 351214854324343956258619718271
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3324 : a 3324 ≤ 4*3324 :=
  (card_bound 3324 3260147719141313679
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3330 : a 3330 ≤ 4*3330 :=
  (card_bound 3330 410681139375079966632610538583063769947
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3336 : a 3336 ≤ 4*3336 :=
  (card_bound 3336 197290983575642041533
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3342 : a 3342 ≤ 4*3342 :=
  (card_bound 3342 5600823604106591343
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3348 : a 3348 ≤ 4*3348 :=
  (card_bound 3348 6695772241388249800755839938530031099412601
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3354 : a 3354 ≤ 4*3354 :=
  (card_bound 3354 18045556629693922833
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3360 : a 3360 ≤ 4*3360 :=
  (card_bound 3360 1186963401493179605125503540642592851058484504467145180263334351521500044415046519397751660617140454741559911253125050759697395925061
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group551 : Covers 551 560 := by
  intro j hl hh
  interval_cases j
  · exact at3306
  · exact at3312
  · exact at3318
  · exact at3324
  · exact at3330
  · exact at3336
  · exact at3342
  · exact at3348
  · exact at3354
  · exact at3360

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3366 : a 3366 ≤ 4*3366 :=
  (card_bound 3366 9137056495329341481110050059
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3372 : a 3372 ≤ 4*3372 :=
  (card_bound 3372 27520118758294936557483
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3378 : a 3378 ≤ 4*3378 :=
  (card_bound 3378 191090260769487477936573
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3384 : a 3384 ≤ 4*3384 :=
  (card_bound 3384 32255200558568383728827901
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3390 : a 3390 ≤ 4*3390 :=
  (card_bound 3390 112560016617643308921543
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3396 : a 3396 ≤ 4*3396 :=
  (card_bound 3396 2616318641027815460709
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3402 : a 3402 ≤ 4*3402 :=
  (card_bound 3402 52455176742578333123618360802681
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3408 : a 3408 ≤ 4*3408 :=
  (card_bound 3408 297831838242604138418050567194235741732358342186961
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3414 : a 3414 ≤ 4*3414 :=
  (card_bound 3414 252142722934012339989
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3420 : a 3420 ≤ 4*3420 :=
  (card_bound 3420 37713318836415556566624054785565919438727166909050229
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group561 : Covers 561 570 := by
  intro j hl hh
  interval_cases j
  · exact at3366
  · exact at3372
  · exact at3378
  · exact at3384
  · exact at3390
  · exact at3396
  · exact at3402
  · exact at3408
  · exact at3414
  · exact at3420

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3426 : a 3426 ≤ 4*3426 :=
  (card_bound 3426 7874380427021251521
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3432 : a 3432 ≤ 4*3432 :=
  (card_bound 3432 70134639369299035266253413
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3438 : a 3438 ≤ 4*3438 :=
  (card_bound 3438 27392288657290246172802995795721
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3444 : a 3444 ≤ 4*3444 :=
  (card_bound 3444 5265113590713765296404671537
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3450 : a 3450 ≤ 4*3450 :=
  (card_bound 3450 18366877592602685162843036511
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3456 : a 3456 ≤ 4*3456 :=
  (card_bound 3456 451461210202421192945421987331992506781
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3462 : a 3462 ≤ 4*3462 :=
  (card_bound 3462 29402997629432026203807
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3468 : a 3468 ≤ 4*3468 :=
  (card_bound 3468 31552121446475240642241
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3474 : a 3474 ≤ 4*3474 :=
  (card_bound 3474 162629485123554789237177
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3480 : a 3480 ≤ 4*3480 :=
  (card_bound 3480 140754550851828014642395323
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group571 : Covers 571 580 := by
  intro j hl hh
  interval_cases j
  · exact at3426
  · exact at3432
  · exact at3438
  · exact at3444
  · exact at3450
  · exact at3456
  · exact at3462
  · exact at3468
  · exact at3474
  · exact at3480

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3486 : a 3486 ≤ 4*3486 :=
  (card_bound 3486 842057655656108002629
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3492 : a 3492 ≤ 4*3492 :=
  (card_bound 3492 14240833670404767240048338139
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3498 : a 3498 ≤ 4*3498 :=
  (card_bound 3498 456341394631572335870927233951740843
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3504 : a 3504 ≤ 4*3504 :=
  (card_bound 3504 1203561620984983216421256267
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3510 : a 3510 ≤ 4*3510 :=
  (card_bound 3510 66811569235376005914705644928072099171351
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3516 : a 3516 ≤ 4*3516 :=
  (card_bound 3516 421397523092156053191
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3522 : a 3522 ≤ 4*3522 :=
  (card_bound 3522 10329373113170039103
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3528 : a 3528 ≤ 4*3528 :=
  (card_bound 3528 2711669172211321123492834855596789636497849628713857941
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3534 : a 3534 ≤ 4*3534 :=
  (card_bound 3534 4740284205304742451
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3540 : a 3540 ≤ 4*3540 :=
  (card_bound 3540 3698084907486668231555691879181220326233009
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group581 : Covers 581 590 := by
  intro j hl hh
  interval_cases j
  · exact at3486
  · exact at3492
  · exact at3498
  · exact at3504
  · exact at3510
  · exact at3516
  · exact at3522
  · exact at3528
  · exact at3534
  · exact at3540

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3546 : a 3546 ≤ 4*3546 :=
  (card_bound 3546 6176023667554582573428459
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3552 : a 3552 ≤ 4*3552 :=
  (card_bound 3552 583332249295796301417821473257273771
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3558 : a 3558 ≤ 4*3558 :=
  (card_bound 3558 6965415918840552220334721
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3564 : a 3564 ≤ 4*3564 :=
  (card_bound 3564 9911371782947270785753166014738388403
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3570 : a 3570 ≤ 4*3570 :=
  (card_bound 3570 50392194969756109213324371
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3576 : a 3576 ≤ 4*3576 :=
  (card_bound 3576 22589402468807248599
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3582 : a 3582 ≤ 4*3582 :=
  (card_bound 3582 489946919783355788978843461311
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3588 : a 3588 ≤ 4*3588 :=
  (card_bound 3588 203567233229899555797014813382438313095709475043
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3594 : a 3594 ≤ 4*3594 :=
  (card_bound 3594 113041635139638177
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3600 : a 3600 ≤ 4*3600 :=
  (card_bound 3600 18671764698003312816240467191216045164125620705203862000485803255644194205287
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group591 : Covers 591 600 := by
  intro j hl hh
  interval_cases j
  · exact at3546
  · exact at3552
  · exact at3558
  · exact at3564
  · exact at3570
  · exact at3576
  · exact at3582
  · exact at3588
  · exact at3594
  · exact at3600

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3606 : a 3606 ≤ 4*3606 :=
  (card_bound 3606 8765819720646298863
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3612 : a 3612 ≤ 4*3612 :=
  (card_bound 3612 34739140750854020309482143
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3618 : a 3618 ≤ 4*3618 :=
  (card_bound 3618 66915019542478200524308450430228847
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3624 : a 3624 ≤ 4*3624 :=
  (card_bound 3624 4072638542585764641
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3630 : a 3630 ≤ 4*3630 :=
  (card_bound 3630 2201515903950728625096870763502119851
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3636 : a 3636 ≤ 4*3636 :=
  (card_bound 3636 66076845558278205715113
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3642 : a 3642 ≤ 4*3642 :=
  (card_bound 3642 17912963500054371609
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3648 : a 3648 ≤ 4*3648 :=
  (card_bound 3648 236532109301001272074935094544734860979558738839
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3654 : a 3654 ≤ 4*3654 :=
  (card_bound 3654 51008917529446539860948793
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3660 : a 3660 ≤ 4*3660 :=
  (card_bound 3660 3393101570484615324395227503
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group601 : Covers 601 610 := by
  intro j hl hh
  interval_cases j
  · exact at3606
  · exact at3612
  · exact at3618
  · exact at3624
  · exact at3630
  · exact at3636
  · exact at3642
  · exact at3648
  · exact at3654
  · exact at3660

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3666 : a 3666 ≤ 4*3666 :=
  (card_bound 3666 22279887228305865963
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3672 : a 3672 ≤ 4*3672 :=
  (card_bound 3672 82179145744703621982309158673635823231
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3678 : a 3678 ≤ 4*3678 :=
  (card_bound 3678 676796128800630503664426441
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3684 : a 3684 ≤ 4*3684 :=
  (card_bound 3684 183990467828969544351
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3690 : a 3690 ≤ 4*3690 :=
  (card_bound 3690 11059489645384128460562905113
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3696 : a 3696 ≤ 4*3696 :=
  (card_bound 3696 1006495490438268596685343591931271551256945815103915798892014598677
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3702 : a 3702 ≤ 4*3702 :=
  (card_bound 3702 2290678165153688872821
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3708 : a 3708 ≤ 4*3708 :=
  (card_bound 3708 18118411002457253913032515009174482484862509104411
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3714 : a 3714 ≤ 4*3714 :=
  (card_bound 3714 11317159784495757759
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3720 : a 3720 ≤ 4*3720 :=
  (card_bound 3720 3100326635291842457307988544995313577
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group611 : Covers 611 620 := by
  intro j hl hh
  interval_cases j
  · exact at3666
  · exact at3672
  · exact at3678
  · exact at3684
  · exact at3690
  · exact at3696
  · exact at3702
  · exact at3708
  · exact at3714
  · exact at3720

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3726 : a 3726 ≤ 4*3726 :=
  (card_bound 3726 10607784165811470447453777
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3732 : a 3732 ≤ 4*3732 :=
  (card_bound 3732 15550258488720242847
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3738 : a 3738 ≤ 4*3738 :=
  (card_bound 3738 8502379377109330713472227
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3744 : a 3744 ≤ 4*3744 :=
  (card_bound 3744 10421142692863447888598432229693255951
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3750 : a 3750 ≤ 4*3750 :=
  (card_bound 3750 564458292384118884858537291
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3756 : a 3756 ≤ 4*3756 :=
  (card_bound 3756 120243730863004870286361
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3762 : a 3762 ≤ 4*3762 :=
  (card_bound 3762 139940229667683130177478246992221
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3768 : a 3768 ≤ 4*3768 :=
  (card_bound 3768 192320415500316825618183
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3774 : a 3774 ≤ 4*3774 :=
  (card_bound 3774 141700077851095743
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3780 : a 3780 ≤ 4*3780 :=
  (card_bound 3780 9694122248304113295568607629781387078238951729639569435481998594399691758086542093
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group621 : Covers 621 630 := by
  intro j hl hh
  interval_cases j
  · exact at3726
  · exact at3732
  · exact at3738
  · exact at3744
  · exact at3750
  · exact at3756
  · exact at3762
  · exact at3768
  · exact at3774
  · exact at3780

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3786 : a 3786 ≤ 4*3786 :=
  (card_bound 3786 64398134199140278257
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3792 : a 3792 ≤ 4*3792 :=
  (card_bound 3792 26699825564806210243458717
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3798 : a 3798 ≤ 4*3798 :=
  (card_bound 3798 2413671451478810002021377440098690276652267458894467
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3804 : a 3804 ≤ 4*3804 :=
  (card_bound 3804 2580154694026631967
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3810 : a 3810 ≤ 4*3810 :=
  (card_bound 3810 125047118446936692644883
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3816 : a 3816 ≤ 4*3816 :=
  (card_bound 3816 15971718643082357858438631
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3822 : a 3822 ≤ 4*3822 :=
  (card_bound 3822 170009155463818194307497
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3828 : a 3828 ≤ 4*3828 :=
  (card_bound 3828 94268756744587391112547971899609993565524241470187
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3834 : a 3834 ≤ 4*3834 :=
  (card_bound 3834 407250871898609963031087
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3840 : a 3840 ≤ 4*3840 :=
  (card_bound 3840 1764410394669877461423790718290232180875436054274139121313639
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group631 : Covers 631 640 := by
  intro j hl hh
  interval_cases j
  · exact at3786
  · exact at3792
  · exact at3798
  · exact at3804
  · exact at3810
  · exact at3816
  · exact at3822
  · exact at3828
  · exact at3834
  · exact at3840

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3846 : a 3846 ≤ 4*3846 :=
  (card_bound 3846 6989618581288526631
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3852 : a 3852 ≤ 4*3852 :=
  (card_bound 3852 231548315407325083786735586883
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3858 : a 3858 ≤ 4*3858 :=
  (card_bound 3858 329336677834650815152467
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3864 : a 3864 ≤ 4*3864 :=
  (card_bound 3864 192911885921392943732153202449253
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3870 : a 3870 ≤ 4*3870 :=
  (card_bound 3870 3344626189438236745766182203549
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3876 : a 3876 ≤ 4*3876 :=
  (card_bound 3876 198964004424280091493
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3882 : a 3882 ≤ 4*3882 :=
  (card_bound 3882 1302647368945814419101
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3888 : a 3888 ≤ 4*3888 :=
  (card_bound 3888 532869327534341588203413656079609369574864089891267860832547470559271607
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3894 : a 3894 ≤ 4*3894 :=
  (card_bound 3894 626184426131385610083
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3900 : a 3900 ≤ 4*3900 :=
  (card_bound 3900 8715148001062079131860057995537812587
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group641 : Covers 641 650 := by
  intro j hl hh
  interval_cases j
  · exact at3846
  · exact at3852
  · exact at3858
  · exact at3864
  · exact at3870
  · exact at3876
  · exact at3882
  · exact at3888
  · exact at3894
  · exact at3900

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3906 : a 3906 ≤ 4*3906 :=
  (card_bound 3906 38171329884941864738278809
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3912 : a 3912 ≤ 4*3912 :=
  (card_bound 3912 1367542543696699092639
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3918 : a 3918 ≤ 4*3918 :=
  (card_bound 3918 83359011772922217335906298963
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3924 : a 3924 ≤ 4*3924 :=
  (card_bound 3924 90749747246850680702847
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3930 : a 3930 ≤ 4*3930 :=
  (card_bound 3930 3384203925103733312000446803
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3936 : a 3936 ≤ 4*3936 :=
  (card_bound 3936 18155491780857496949520987
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3942 : a 3942 ≤ 4*3942 :=
  (card_bound 3942 59279892526300497436163247
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3948 : a 3948 ≤ 4*3948 :=
  (card_bound 3948 502153670828128830139350930631871469
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3954 : a 3954 ≤ 4*3954 :=
  (card_bound 3954 14674196434207659153
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3960 : a 3960 ≤ 4*3960 :=
  (card_bound 3960 74120410389680434107468542541000270764538848291722079623612160080836369
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group651 : Covers 651 660 := by
  intro j hl hh
  interval_cases j
  · exact at3906
  · exact at3912
  · exact at3918
  · exact at3924
  · exact at3930
  · exact at3936
  · exact at3942
  · exact at3948
  · exact at3954
  · exact at3960

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3966 : a 3966 ≤ 4*3966 :=
  (card_bound 3966 426403093534452154281
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3972 : a 3972 ≤ 4*3972 :=
  (card_bound 3972 4216350353653276629
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3978 : a 3978 ≤ 4*3978 :=
  (card_bound 3978 29870559586146703860798279748248829305153
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3984 : a 3984 ≤ 4*3984 :=
  (card_bound 3984 17650291510596548950136949
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3990 : a 3990 ≤ 4*3990 :=
  (card_bound 3990 558395931272342943087777933597
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at3996 : a 3996 ≤ 4*3996 :=
  (card_bound 3996 14624734111815304927905189
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4002 : a 4002 ≤ 4*4002 :=
  (card_bound 4002 37111122303180432423
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4008 : a 4008 ≤ 4*4008 :=
  (card_bound 4008 12182310796936940509893069929469
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4014 : a 4014 ≤ 4*4014 :=
  (card_bound 4014 954793034405328913683
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4020 : a 4020 ≤ 4*4020 :=
  (card_bound 4020 9568684523979563854594495104829077
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group661 : Covers 661 670 := by
  intro j hl hh
  interval_cases j
  · exact at3966
  · exact at3972
  · exact at3978
  · exact at3984
  · exact at3990
  · exact at3996
  · exact at4002
  · exact at4008
  · exact at4014
  · exact at4020

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4026 : a 4026 ≤ 4*4026 :=
  (card_bound 4026 3705409537463087183121
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4032 : a 4032 ≤ 4*4032 :=
  (card_bound 4032 4142080680148672381569996818181294704420895201712103384357314743764106194603110305797359278452059149
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4038 : a 4038 ≤ 4*4038 :=
  (card_bound 4038 5624953608774711922145337
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4044 : a 4044 ≤ 4*4044 :=
  (card_bound 4044 6580201840145900102926209
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4050 : a 4050 ≤ 4*4050 :=
  (card_bound 4050 415506097894143887978039454153
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4056 : a 4056 ≤ 4*4056 :=
  (card_bound 4056 8045341387442493477
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4062 : a 4062 ≤ 4*4062 :=
  (card_bound 4062 823596539609934080949
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4068 : a 4068 ≤ 4*4068 :=
  (card_bound 4068 528134453133217866900977698045141310823
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4074 : a 4074 ≤ 4*4074 :=
  (card_bound 4074 886827993344464682343
    (by decide) (by decide +kernel)).trans (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
private theorem at4080 : a 4080 ≤ 4*4080 :=
  (card_bound 4080 5775708290528838318078910545193353889497
    (by decide) (by decide +kernel)).trans (by decide +kernel)

private theorem group671 : Covers 671 680 := by
  intro j hl hh
  interval_cases j
  · exact at4026
  · exact at4032
  · exact at4038
  · exact at4044
  · exact at4050
  · exact at4056
  · exact at4062
  · exact at4068
  · exact at4074
  · exact at4080

private theorem interval : Covers 341 680 :=
  (combine (combine (combine (combine (combine group341 group351) (combine group361 group371))
    (combine (combine group381 group391) (combine group401 group411)))
    (combine (combine (combine group421 group431) (combine group441 group451))
    (combine (combine group461 group471) (combine group481 (combine group491 group501)))))
    (combine (combine (combine (combine group511 group521) (combine group531 group541))
    (combine (combine group551 group561) (combine group571 group581)))
    (combine (combine (combine group591 group601) (combine group611 group621))
    (combine (combine group631 group641) (combine group651 (combine group661 group671))))))

/-- Includes 33 full arithmetic progressions continuing above 4080. -/
theorem extended (n : ℕ) (hn : 2040 < n)
    (case_n : (n ≤ 4080 ∧ 6 ∣ n) ∨ n % 5040 ∈ offsets) : a n ≤ 4*n := by
  rcases case_n with ⟨hu, k, rfl⟩ | h
  · exact interval k (by omega) (by omega)
  · have he : n % 5040 + 5040 * (n / 5040) = n := Nat.mod_add_div _ _
    have hl : 54 < n % 5040 + 5040 * (n / 5040) := by omega
    have hit := periodic_bound (n % 5040) (n / 5040) hl (certified_of_mem h)
    rw [he] at hit
    exact hit

end DigitChangeSieve

theorem OMA.solution : OMA.R_oeis_a265733_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu hd _
  exact DigitChangeSieve.extended n hn (Or.inl ⟨hu, hd⟩)
