import OMAReductions.R_oeis_a321576_R3_H2_R1_H2_R1

-- Reduction of oeis-a321576.R3.H2.R1.H2.R1.H1
-- Credit: @oneski
/-!
For p in (300,600] other than 521, an explicit divisor of 2^p - 1
forces the second prime q to divide 1890p. Since q differs from p,
this gives q ≤ 7, contradicting the congruence at q.

For p = 521, the factorization of 2^521 - 2 and a check modulo 521
leave ten possible prime exponents. Check the available witnesses by
binary powering, without expanding the second Mersenne number.
Three explicit cases remain. In each, any divisor not congruent to
1 modulo 521 suffices. Its own primality need not be proved.

The small-exponent divisor data come from the Cunningham tables
https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt .
For 42641 and 858001 see the GIMPS public exponent reports at
https://www.mersenne.org/report_exponent/?exp_lo=42641&exp_hi=42641
and https://www.mersenne.org/report_exponent/?exp_lo=858001&exp_hi=858001 .
All arithmetic data are checked in the kernel.
-/

namespace OMA.R_oeis_a321576_R3_H2_R1_H2_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8ad46a3beab31dd65a6bb4f24442e97f2b657bf8/proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H1.R1.H2.lean#L25-L34 (via LTS Wiki)
private theorem luc {p : ℕ} (a : ZMod (p + 1)) (l : List ℕ) (hl : ∀ x ∈ l, x.Prime)
    (h : p = l.prod ∧ npowBinRecAuto p a = 1 ∧ ∀ x ∈ l, npowBinRecAuto (p / x) a ≠ 1) :
    (p + 1).Prime := by
  have e (k) : a ^ k = npowBinRecAuto k a := by
    change npowRecAuto k a = _; rw [npowRec_eq_npowBinRec]
  refine lucas_primality _ a (by simpa [e] using h.2.1) fun q hq hd => ?_
  rw [Nat.add_sub_cancel, h.1, Prime.dvd_prod_iff hq.prime] at hd
  obtain ⟨x, hx, hqx⟩ := hd
  rw [Nat.add_sub_cancel, e, (Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 hqx]
  exact h.2.2 x hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8ad46a3beab31dd65a6bb4f24442e97f2b657bf8/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.lean#L73-L76 (via LTS Wiki)
private theorem fast_power {m : ℕ} (b : ZMod (m+1)) (k : ℕ) :
    b ^ k = npowBinRecAuto k b := by
  change npowRecAuto k b = _
  rw [npowRec_eq_npowBinRec]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8ad46a3beab31dd65a6bb4f24442e97f2b657bf8/reductions/oeis-a287299.R1.H2.R1.lean#L53-L64 (via LTS Wiki)
private theorem prime_mem_of_dvd_product {a : ℕ} (ha : a.Prime)
    {xs : List ℕ} (hp : ∀ p ∈ xs, Nat.Prime p) (h : a ∣ xs.prod) : a ∈ xs := by
  induction xs with
  | nil => exact False.elim (ha.not_dvd_one (by simpa using h))
  | cons p tail ih =>
    rw [List.prod_cons] at h
    rcases ha.dvd_mul.mp h with hh | hh
    · have hpr : p.Prime := hp p (by simp)
      have e := (Nat.prime_dvd_prime_iff_eq ha hpr).mp hh
      simp [e]
    · have hh' := ih (fun q hq => hp q (by simp [hq])) hh
      simp [hh']

private theorem p1051 : Nat.Prime 1051 := by
  refine luc (p := 1050) 7 [2, 3, 5, 5, 7] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p1237 : Nat.Prime 1237 := by
  refine luc (p := 1236) 2 [2, 2, 3, 103] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p1381 : Nat.Prime 1381 := by
  refine luc (p := 1380) 2 [2, 2, 3, 5, 23] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p1433 : Nat.Prime 1433 := by
  refine luc (p := 1432) 3 [2, 2, 2, 179] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p1613 : Nat.Prime 1613 := by
  refine luc (p := 1612) 3 [2, 2, 13, 31] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p1663 : Nat.Prime 1663 := by
  refine luc (p := 1662) 3 [2, 3, 277] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p2437 : Nat.Prime 2437 := by
  refine luc (p := 2436) 2 [2, 2, 3, 7, 29] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p2731 : Nat.Prime 2731 := by
  refine luc (p := 2730) 3 [2, 3, 5, 7, 13] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p3191 : Nat.Prime 3191 := by
  refine luc (p := 3190) 11 [2, 5, 11, 29] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p8191 : Nat.Prime 8191 := by
  refine luc (p := 8190) 17 [2, 3, 3, 5, 7, 13] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p23609 : Nat.Prime 23609 := by
  refine luc (p := 23608) 6 [2, 2, 2, 13, 227] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p28793 : Nat.Prime 28793 := by
  refine luc (p := 28792) 3 [2, 2, 2, 59, 61] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p42641 : Nat.Prime 42641 := by
  refine luc (p := 42640) 3 [2, 2, 2, 2, 5, 13, 41] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p49481 : Nat.Prime 49481 := by
  refine luc (p := 49480) 3 [2, 2, 2, 5, 1237] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p1237

private theorem p51481 : Nat.Prime 51481 := by
  refine luc (p := 51480) 17 [2, 2, 2, 3, 3, 5, 11, 13] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p61681 : Nat.Prime 61681 := by
  refine luc (p := 61680) 29 [2, 2, 2, 2, 3, 5, 257] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p409891 : Nat.Prime 409891 := by
  refine luc (p := 409890) 14 [2, 3, 5, 13, 1051] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p1051

private theorem p858001 : Nat.Prime 858001 := by
  refine luc (p := 858000) 17 [2, 2, 2, 2, 3, 5, 5, 5, 11, 13] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p2995763 : Nat.Prime 2995763 := by
  refine luc (p := 2995762) 2 [2, 7, 7, 7, 11, 397] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p5746001 : Nat.Prime 5746001 := by
  refine luc (p := 5746000) 15 [2, 2, 2, 2, 5, 5, 5, 13, 13, 17] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p7623851 : Nat.Prime 7623851 := by
  refine luc (p := 7623850) 6 [2, 5, 5, 13, 37, 317] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p8620289 : Nat.Prime 8620289 := by
  refine luc (p := 8620288) 3 [2, 2, 2, 2, 2, 2, 2, 2, 151, 223] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)

private theorem p9211861 : Nat.Prime 9211861 := by
  refine luc (p := 9211860) 2 [2, 2, 3, 3, 3, 5, 7, 2437] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p2437

private theorem p34110701 : Nat.Prime 34110701 := by
  refine luc (p := 34110700) 15 [2, 2, 5, 5, 13, 19, 1381] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p1381

private theorem p308761441 : Nat.Prime 308761441 := by
  refine luc (p := 308761440) 17 [2, 2, 2, 2, 2, 3, 5, 13, 49481] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p49481

private theorem p2400573761 : Nat.Prime 2400573761 := by
  refine luc (p := 2400573760) 3 [2, 2, 2, 2, 2, 2, 5, 13, 347, 1663] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p1663

private theorem p2534364967 : Nat.Prime 2534364967 := by
  refine luc (p := 2534364966) 3 [2, 3, 7, 7, 8620289] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p8620289

private theorem p24098228377 : Nat.Prime 24098228377 := by
  refine luc (p := 24098228376) 7 [2, 2, 2, 3, 109, 9211861] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p9211861

private theorem p65427463921 : Nat.Prime 65427463921 := by
  refine luc (p := 65427463920) 17 [2, 2, 2, 2, 3, 5, 7, 13, 2995763] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p2995763

private theorem p674750394557 : Nat.Prime 674750394557 := by
  refine luc (p := 674750394556) 2 [2, 2, 7, 24098228377] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p24098228377

private theorem p108140989558681 : Nat.Prime 108140989558681 := by
  refine luc (p := 108140989558680) 17 [2, 2, 2, 3, 3, 5, 13, 683, 1433, 23609] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p1433
  · exact p23609

private theorem p145295143558111 : Nat.Prime 145295143558111 := by
  refine luc (p := 145295143558110) 7 [2, 3, 3, 5, 7, 7, 13, 2534364967] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p2534364967

private theorem p361725589517273017 : Nat.Prime 361725589517273017 := by
  refine luc (p := 361725589517273016) 17 [2, 2, 2, 3, 7, 3191, 674750394557] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p3191
  · exact p674750394557

private theorem p173308343918874810521923841 : Nat.Prime 173308343918874810521923841 := by
  refine luc (p := 173308343918874810521923840) 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 13, 28793, 361725589517273017] ?_ (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p28793
  · exact p361725589517273017

-- One divisor suffices for each ordinary exponent. The certificate checks
-- all exponents in the interval and searches the short list of witnesses.
set_option maxHeartbeats 5000000 in
private theorem ordinary {p : ℕ} (hp : p.Prime) (lo : 300 < p) (hi : p ≤ 600)
    (hne : p ≠ 521) :
    ∃ d : ℕ, 1 ≤ d ∧ d ∣ 2^p - 1 ∧ Nat.gcd (2^p - 2) (d - 1) ∣ p * 1890 := by
  let ds : List ℕ := [85798519, 5344847, 10960009, 9511, 865118802936559, 18199, 14143189112952632419639, 1779973928671, 931921, 719, 12479, 25569151, 180818808679, 1440847, 56478911, 2383, 856971565399, 4480666067023, 839, 614002928307599, 863, 737748363812546584876297, 104110607, 887, 1256303, 150327409, 2767, 11113, 121606801, 33385343, 4871, 983, 20959, 3213684984979279, 12619129, 160188778313202118610543685368878688932828701136501444932217468039063, 77146448294831869472151022106713, 5471, 3343, 2815747080256641401887817, 15854617, 5711, 3463, 554129, 104369, 16659379034607403556537]
  have checked : (List.range' 301 300).all (fun t =>
      decide (t.Prime → t ≠ 521 → ∃ d ∈ ds,
        1 ≤ d ∧ d ∣ 2^t - 1 ∧ Nat.gcd (2^t - 2) (d-1) ∣ t * 1890)) = true := by
    unfold ds
    decide +kernel
  have pin : p ∈ List.range' 301 300 := by rw [List.mem_range'_1]; omega
  obtain ⟨d, _, hd⟩ := of_decide_eq_true (List.all_eq_true.mp checked p pin) hp hne
  exact ⟨d, hd⟩

private theorem div_pow_sub_two {t m : ℕ} (ht : 0 < t)
    (h : 2^t - 1 ≡ 1 [MOD m]) : m ∣ 2^t - 2 := by
  have hp : 1 < (2:ℕ)^t := Nat.one_lt_pow ht.ne' (by decide)
  have h' := (Nat.modEq_iff_dvd' (show 1 ≤ 2^t - 1 by omega)).mp h.symm
  rwa [Nat.sub_sub] at h'

private theorem force_special {p q : ℕ} (lo : 300 < p) (hi : p ≤ 600)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ha : 2^p - 1 ≡ 1 [MOD p*q]) (hb : 2^q - 1 ≡ 1 [MOD p*q])
    (all : ∀ d : ℕ, d ∣ 2^p - 1 → d ≡ 1 [MOD p*q]) : p = 521 := by
  by_contra h
  obtain ⟨d, hpos, hd, hg⟩ := ordinary hp lo hi h
  have hd' := (Nat.modEq_iff_dvd' hpos).mp (all d hd).symm
  have hq' : q ∣ p * 1890 := dvd_trans (dvd_mul_left q p)
    (dvd_trans (Nat.dvd_gcd (div_pow_sub_two hp.pos ha) hd') hg)
  rcases hq.dvd_mul.mp hq' with ep | hsmall
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp ep).symm
  have h7 : q ≤ 7 := by
    have hin := prime_mem_of_dvd_product (xs := [2,3,3,3,5,7]) hq
      (by decide +kernel) (by change q ∣ 1890; exact hsmall)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    omega
  have hlow : 4 ≤ 2^q := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hq.two_le
  have hupp : 2^q ≤ 128 := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) h7
  have hdq := (dvd_mul_right p q).trans (div_pow_sub_two hq.pos hb)
  have := Nat.le_of_dvd (by omega) hdq
  omega


private theorem factor_primes : ∀ x ∈ ([2, 31, 8191, 145295143558111, 3, 11, 2731, 131, 409891, 7623851, 5, 5, 41, 1613, 53, 157, 108140989558681, 521, 51481, 34110701, 17, 61681, 858001, 308761441, 42641, 5746001, 2400573761, 65427463921, 173308343918874810521923841] : List ℕ), x.Prime := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p8191
  · exact p145295143558111
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p2731
  · exact (by decide +kernel)
  · exact p409891
  · exact p7623851
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p1613
  · exact (by decide +kernel)
  · exact (by decide +kernel)
  · exact p108140989558681
  · exact (by decide +kernel)
  · exact p51481
  · exact p34110701
  · exact (by decide +kernel)
  · exact p61681
  · exact p858001
  · exact p308761441
  · exact p42641
  · exact p5746001
  · exact p2400573761
  · exact p65427463921
  · exact p173308343918874810521923841

private theorem classified {q : ℕ} (hq : q.Prime) (hne : 521 ≠ q)
    (ha : 2^521 - 1 ≡ 1 [MOD 521*q]) (hb : 2^q - 1 ≡ 1 [MOD 521*q]) :
    q ∈ ([42641, 51481, 858001, 5746001, 34110701, 308761441, 2400573761, 65427463921, 108140989558681, 173308343918874810521923841] : List ℕ) := by
  have hc := (dvd_mul_left q 521).trans (div_pow_sub_two (by decide) ha)
  have prodEq : 2^521 - 2 = ([2, 31, 8191, 145295143558111, 3, 11, 2731, 131, 409891, 7623851, 5, 5, 41, 1613, 53, 157, 108140989558681, 521, 51481, 34110701, 17, 61681, 858001, 308761441, 42641, 5746001, 2400573761, 65427463921, 173308343918874810521923841] : List ℕ).prod := by decide +kernel
  rw [prodEq] at hc
  have hin := prime_mem_of_dvd_product hq factor_primes hc
  have hpow : (2 : ZMod 521)^q = 2 := by
    have hq' : 2^q ≡ 2 [MOD 521] := by
      have h := (hb.of_dvd (dvd_mul_right 521 q)).add_right 1
      rw [Nat.sub_add_cancel (Nat.one_le_two_pow : 1 ≤ 2^q)] at h
      exact h
    rw [← ZMod.natCast_eq_natCast_iff] at hq'
    push_cast at hq'
    exact hq'
  rw [fast_power (m := 520)] at hpow
  have filter : ∀ t ∈ ([2, 31, 8191, 145295143558111, 3, 11, 2731, 131, 409891, 7623851, 5, 5, 41, 1613, 53, 157, 108140989558681, 521, 51481, 34110701, 17, 61681, 858001, 308761441, 42641, 5746001, 2400573761, 65427463921, 173308343918874810521923841] : List ℕ), t ≠ 521 →
      npowBinRecAuto t (2 : ZMod 521) = 2 → t ∈ ([42641, 51481, 858001, 5746001, 34110701, 308761441, 2400573761, 65427463921, 108140989558681, 173308343918874810521923841] : List ℕ) := by
    decide +kernel
  exact filter q hin hne.symm hpow

private theorem certified {q k : ℕ}
    (h : npowBinRecAuto q (2 : ZMod (k+1)) = 1) (hn : ¬ (k+1 ≡ 1 [MOD 521])) :
    ∃ d : ℕ, d ∣ 2^q - 1 ∧ ¬ (d ≡ 1 [MOD 521]) := by
  refine ⟨k+1, ?_, hn⟩
  rw [← Nat.modEq_iff_dvd' (Nat.one_le_two_pow : 1 ≤ 2^q), ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [fast_power]
  exact h.symm


def H1 : Prop := ∃ d : ℕ, d ∣ 2^5746001 - 1 ∧ ¬ (d ≡ 1 [MOD 521])

def H2 : Prop := ∃ d : ℕ, d ∣ 2^308761441 - 1 ∧ ¬ (d ≡ 1 [MOD 521])

def H3 : Prop := ∃ d : ℕ, d ∣ 2^173308343918874810521923841 - 1 ∧ ¬ (d ≡ 1 [MOD 521])

theorem main : H1 → H2 → H3 → OMA.R_oeis_a321576_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 p q lo hi hp hq hne ha hb
  by_contra hbad
  have all := (OMA.R_oeis_a321576_R3.semiprime_criterion hp hq).mpr
    (fun r hr hd => by
      by_contra hn
      exact hbad ⟨r, hr, hd, hn⟩)
  have ep := force_special lo hi hp hq hne ha hb (fun d hd =>
    all d (hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right p q))))
  subst p
  have hin := classified hq hne ha hb
  have hx : ∃ d : ℕ, d ∣ 2^q - 1 ∧ ¬ (d ≡ 1 [MOD 521]) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
    rcases hin with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certified (k := 29716876354047376387782) (by decide +kernel) (by decide +kernel)
    · exact certified (k := 4998084366) (by decide +kernel) (by decide +kernel)
    · exact certified (k := 123387407808) (by decide +kernel) (by decide +kernel)
    · exact h1
    · exact certified (k := 272885608) (by decide +kernel) (by decide +kernel)
    · exact h2
    · exact certified (k := 332136563141331238) (by decide +kernel) (by decide +kernel)
    · exact certified (k := 2736677291972453435446) (by decide +kernel) (by decide +kernel)
    · exact certified (k := 20546788016149390) (by decide +kernel) (by decide +kernel)
    · exact h3

  obtain ⟨d, hd, hn⟩ := hx
  exact hn ((all d (hd.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_left q 521)))).of_dvd
    (dvd_mul_right 521 q))

end OMA.R_oeis_a321576_R3_H2_R1_H2_R1_H1_R1
