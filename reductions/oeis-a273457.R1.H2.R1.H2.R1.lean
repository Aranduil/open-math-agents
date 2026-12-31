import OMAReductions.R_oeis_a273457_R1_H2_R1

-- Reduction oeis-a273457.R1.H2.R1.H2.R1 of step oeis-a273457.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
For m = 2n, sieve the possible smaller summands p and the complements m-p.
Keep x on its respective side when its least prime factor r satisfies
r^5 ≥ c x^2, with c = 32 on the left and c = 2048 on the right.
This allows composite values on both sides. A composite survivor is ab
with primes a ≤ b and c b^2 ≤ a^3. In particular a ≥ c.

H1 asks for a survivor. H2 and H3 bound the losses from the two kinds of
prime products by sums over the smaller factor a. The intervals for b use
integer division. On the right we turn the closed lower endpoint into a
strict one by subtracting one before division. The two bounds leave at
least one candidate, even when some candidates are counted in both sums.

The exceptional half-indices in H2 and H3 have direct certificates below.
The constants and lists were chosen by finite experimentation. Only the
conditional argument and these explicit certificates are proved here.
-/

namespace OMA.R_oeis_a273457_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 7851302 < n →
    ∃ p : ℕ, n < p ^ 2 ∧ p ^ 2 ≤ 2 * n ∧
      32 * p ^ 2 ≤ p.minFac ^ 5 ∧ 2048 * (2 * n - p) ^ 2 ≤ (2 * n - p).minFac ^ 5

def H2 : Prop :=
  ∀ n : ℕ, 7851302 < n →
    n ∉ [8444942, 9528713, 10760011, 13743766, 13822384, 14425519, 14512648, 15502216,
        18926962, 21590693, 36640969] →
    let S := (Finset.Ioc n.sqrt (2 * n).sqrt).filter fun p =>
      32 * p ^ 2 ≤ p.minFac ^ 5 ∧ 2048 * (2 * n - p) ^ 2 ≤ (2 * n - p).minFac ^ 5
    let P := (Finset.Icc 32 (2 * n).sqrt.sqrt).filter Nat.Prime
    let A := fun a : ℕ =>
      (Finset.Ioc (n.sqrt / a) ((2 * n).sqrt / a)).filter fun b =>
        b.Prime ∧ a ≤ b ∧ 32 * b ^ 2 ≤ a ^ 3 ∧ 2048 * (2 * n - a * b) ^ 2 ≤ (2 * n - a * b).minFac ^ 5
    2 * (∑ a ∈ P, (A a).card) ≤ S.card

def H3 : Prop :=
  ∀ n : ℕ, 7851302 < n →
    n ∉ [7901684, 7956908, 8019751, 8206048, 8226338, 8229668, 8248873, 8584333,
        8584438, 8604718, 8632139, 8864609, 8864693, 9024614, 9037118, 9534517,
        9736901, 9956179, 10045298, 10302569, 10411601, 10581308, 10594099, 12355117,
        12883294, 13386143, 16277614, 23726149, 26269168, 35320162] →
    let S := (Finset.Ioc n.sqrt (2 * n).sqrt).filter fun p =>
      32 * p ^ 2 ≤ p.minFac ^ 5 ∧ 2048 * (2 * n - p) ^ 2 ≤ (2 * n - p).minFac ^ 5
    let Q := (Finset.Icc 2048 (2 * n).sqrt).filter Nat.Prime
    let B := fun a : ℕ =>
      (Finset.Ioc ((2 * n - (2 * n).sqrt - 1) / a) ((2 * n - n.sqrt - 1) / a)).filter fun b =>
        b.Prime ∧ a ≤ b ∧ 2048 * b ^ 2 ≤ a ^ 3 ∧ 32 * (2 * n - a * b) ^ 2 ≤ (2 * n - a * b).minFac ^ 5
    2 * (∑ a ∈ Q, (B a).card) ≤ S.card - 1

theorem gap {m p : ℕ} (hm : 4 < m) (h : p ^ 2 ≤ m) : p < m - p := by
  have : 2 * p < m := by
    by_cases h2 : p ≤ 2
    · omega
    · nlinarith
  omega

theorem complement {n p : ℕ} (hn : 2 < n) (lo : n < p ^ 2)
    (hi : p ^ 2 ≤ 2 * n) (hp : p.Prime) (hq : (2 * n - p).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 2 * n = p + q ∧ n < p ^ 2 ∧ p ^ 2 ≤ 2 * n := by
  have h := gap (by omega : 4 < 2 * n) hi
  exact ⟨p, 2 * n - p, hp, hq, h, by omega, lo, hi⟩

/-- A third prime factor would force the cofactor to be at least the square of the first. -/
theorem rough_factor {x c : ℕ} (hx : 1 < x) (hc : 0 < c)
    (hr : c * x ^ 2 ≤ x.minFac ^ 5) (h : ¬x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ c * b ^ 2 ≤ a ^ 3 ∧ x = a * b := by
  let a := x.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have ha2 := ha.two_le
  obtain ⟨b, hb⟩ : a ∣ x := Nat.minFac_dvd x
  have hab : a ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ ha.pos
    rw [← hb, ← sq]
    exact Nat.minFac_sq_le_self (by omega) h
  have hpow : c * b ^ 2 ≤ a ^ 3 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos ha.pos 2)
    calc
      a ^ 2 * (c * b ^ 2) = c * x ^ 2 := by rw [hb]; ring
      _ ≤ a ^ 5 := hr
      _ = a ^ 2 * a ^ 3 := by ring
  refine ⟨a,b,ha,?_,hab,hpow,hb⟩
  by_contra hbp
  have hba : a ≤ b.minFac := by
    apply Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le
    exact dvd_trans (Nat.minFac_dvd b) (by rw [hb]; exact dvd_mul_left _ _)
  have hasq := (Nat.pow_le_pow_left hba 2).trans (Nat.minFac_sq_le_self (by omega) hbp)
  have hh : a ^ 4 ≤ a ^ 3 := by
    calc
      a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ ≤ b ^ 2 := Nat.pow_le_pow_left hasq 2
      _ ≤ c * b ^ 2 := Nat.le_mul_of_pos_left _ hc
      _ ≤ a ^ 3 := hpow
  exact (Nat.pow_lt_pow_right ha2 (by decide : 3 < 4)).not_ge hh

theorem factor_interval {a b c t : ℕ} (ha : a.Prime) (hab : a ≤ b)
    (hc : c * b ^ 2 ≤ a ^ 3) (ht : a * b ≤ t) :
    a ∈ (Finset.Icc c t.sqrt).filter Nat.Prime := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ha⟩
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos ha.pos 2)
    calc
      a ^ 2 * c = c * a ^ 2 := by ring
      _ ≤ c * b ^ 2 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab 2)
      _ ≤ a ^ 3 := hc
      _ = a ^ 2 * a := by ring
  · exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hab).trans ht)

/-- Remove the images of both families of factor pairs from the survivors. -/
theorem sift {n c d : ℕ} (hn : 2 < n) (hc : 0 < c) (hd : 0 < d) :
  let S := (Finset.Ioc n.sqrt (2 * n).sqrt).filter fun p =>
    c * p ^ 2 ≤ p.minFac ^ 5 ∧ d * (2 * n - p) ^ 2 ≤ (2 * n - p).minFac ^ 5
  let P := (Finset.Icc c (2 * n).sqrt.sqrt).filter Nat.Prime
  let A := fun a : ℕ =>
    (Finset.Ioc (n.sqrt / a) ((2 * n).sqrt / a)).filter fun b =>
      b.Prime ∧ a ≤ b ∧ c * b ^ 2 ≤ a ^ 3 ∧ d * (2 * n - a * b) ^ 2 ≤ (2 * n - a * b).minFac ^ 5
  let Q := (Finset.Icc d (2 * n).sqrt).filter Nat.Prime
  let B := fun a : ℕ =>
    (Finset.Ioc ((2 * n - (2 * n).sqrt - 1) / a) ((2 * n - n.sqrt - 1) / a)).filter fun b =>
      b.Prime ∧ a ≤ b ∧ d * b ^ 2 ≤ a ^ 3 ∧ c * (2 * n - a * b) ^ 2 ≤ (2 * n - a * b).minFac ^ 5
  0 < S.card → 2 * (∑ a ∈ P, (A a).card) ≤ S.card →
    2 * (∑ a ∈ Q, (B a).card) ≤ S.card - 1 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 2 * n = p + q ∧ n < p ^ 2 ∧ p ^ 2 ≤ 2 * n := by
  intro S P A Q B hs ha hb
  let U := (P.sigma A).image (fun ab => ab.1 * ab.2)
  let V := (Q.sigma B).image (fun ab => 2 * n - ab.1 * ab.2)
  have hu : U.card ≤ ∑ a ∈ P, (A a).card :=
    Finset.card_image_le.trans_eq (Finset.card_sigma P A)
  have hv : V.card ≤ ∑ a ∈ Q, (B a).card :=
    Finset.card_image_le.trans_eq (Finset.card_sigma Q B)
  have hl : (U ∪ V).card < S.card := by
    have := Finset.card_union_le U V
    omega
  obtain ⟨p, hps, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  obtain ⟨hpi, hp, hq⟩ := Finset.mem_filter.mp hps
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hpi
  have lo := Nat.sqrt_lt'.mp hlo
  have hi := Nat.le_sqrt'.mp hhi
  have hp2 : 1 < p := by nlinarith
  have hgap := gap (by omega : 4 < 2 * n) hi
  apply complement hn lo hi
  · by_contra hh
    obtain ⟨a,b,pa,pb,le,bd,he⟩ := rough_factor hp2 hc hp hh
    apply hnot
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨⟨a,b⟩, Finset.mem_sigma.mpr
      ⟨factor_interval pa le bd (by omega : a * b ≤ (2 * n).sqrt),
        Finset.mem_filter.mpr ⟨?_,pb,le,bd,?_⟩⟩, he.symm⟩
    · apply Finset.mem_Ioc.mpr
      rw [Nat.div_lt_iff_lt_mul pa.pos, Nat.le_div_iff_mul_le pa.pos, Nat.mul_comm b a, ← he]
      exact ⟨hlo,hhi⟩
    · simpa only [← he] using hq
  · by_contra hh
    obtain ⟨a,b,pa,pb,le,bd,he⟩ := rough_factor (by omega : 1 < 2 * n - p) hd hq hh
    have e : 2 * n - a * b = p := by omega
    apply hnot
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨⟨a,b⟩, Finset.mem_sigma.mpr
      ⟨factor_interval pa le bd (by omega : a * b ≤ 2 * n),
        Finset.mem_filter.mpr ⟨?_,pb,le,bd,?_⟩⟩, e⟩
    · apply Finset.mem_Ioc.mpr
      rw [Nat.div_lt_iff_lt_mul pa.pos, Nat.le_div_iff_mul_le pa.pos, Nat.mul_comm b a]
      omega
    · simpa only [e] using hp

/-- A single gcd with a factorial can certify a whole list of large primes. -/
theorem prime_of_batch {x t D : ℕ} (hx : 1 < x) (hlt : x < (t+1)^2)
    (hd : x ∣ D) (h : Nat.gcd D (Nat.factorialBinarySplitting t) = 1) : x.Prime := by
  rw [← Nat.factorial_eq_factorialBinarySplitting] at h
  have hc : Nat.Coprime x t.factorial := Nat.Coprime.of_dvd_left hd h
  have hu := (Nat.coprime_factorial_iff (by omega : x ≠ 1)).mp hc
  by_contra hn
  have hh := Nat.minFac_sq_le_self (by omega : 0 < x) hn
  exact hlt.not_ge ((Nat.pow_le_pow_left hu 2).trans hh)

/-- Each row stores the half-index n and a witness p. Check both columns in batches. -/
theorem table (L : List (ℕ × ℕ)) (u v : ℕ)
    (checks : L.all (fun z =>
      let n := z.1
      let p := z.2
      let q := 2 * n - p
      decide (2 < n ∧ n < p ^ 2 ∧ p ^ 2 ≤ 2 * n ∧ 1 < p ∧ p < (u+1)^2 ∧
        1 < q ∧ q < (v+1)^2)) = true)
    (left : Nat.gcd (L.map Prod.snd).prod (Nat.factorialBinarySplitting u) = 1)
    (right : Nat.gcd (L.map fun z => 2 * z.1 - z.2).prod (Nat.factorialBinarySplitting v) = 1)
    {n : ℕ} (mem : n ∈ L.map Prod.fst) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 2 * n = p + q ∧ n < p ^ 2 ∧ p ^ 2 ≤ 2 * n := by
  obtain ⟨⟨k,p⟩,h,rfl⟩ := List.mem_map.mp mem
  have he := of_decide_eq_true (List.all_eq_true.mp checks (k,p) h)
  obtain ⟨hk,lo,hi,hp,up,hq,uq⟩ := he
  apply complement hk lo hi
  · exact prime_of_batch hp up (List.dvd_prod (List.mem_map_of_mem (f := Prod.snd) h)) left
  · exact prime_of_batch hq uq
      (List.dvd_prod (List.mem_map_of_mem (f := fun z => 2 * z.1 - z.2) h)) right

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem left_exceptions {n : ℕ} (hn : n ∈ [8444942, 9528713, 10760011, 13743766, 13822384, 14425519, 14512648, 15502216,
      18926962, 21590693, 36640969]) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 2 * n = p + q ∧ n < p ^ 2 ∧ p ^ 2 ≤ 2 * n := by
  exact table [(8444942,3041), (9528713,3719), (10760011,3433), (13743766,4201), (13822384,4159),
      (14425519,4201), (14512648,3907), (15502216,4129), (18926962,4591), (21590693,5417),
      (36640969,6961)]
    84 8561 (by decide +kernel) (by decide +kernel) (by decide +kernel) hn

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
theorem right_exceptions {n : ℕ} (hn : n ∈ [7901684, 7956908, 8019751, 8206048, 8226338, 8229668, 8248873, 8584333,
      8584438, 8604718, 8632139, 8864609, 8864693, 9024614, 9037118, 9534517,
      9736901, 9956179, 10045298, 10302569, 10411601, 10581308, 10594099, 12355117,
      12883294, 13386143, 16277614, 23726149, 26269168, 35320162]) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 2 * n = p + q ∧ n < p ^ 2 ∧ p ^ 2 ≤ 2 * n := by
  exact table [(7901684,3119), (7956908,3167), (8019751,3583), (8206048,3313), (8226338,3083),
      (8229668,3593), (8248873,3517), (8584333,3967), (8584438,3253), (8604718,3607),
      (8632139,3407), (8864609,3407), (8864693,3407), (9024614,3089), (9037118,3257),
      (9534517,3613), (9736901,3203), (9956179,3559), (10045298,4139), (10302569,3257),
      (10411601,3989), (10581308,3557), (10594099,3499), (12355117,3847), (12883294,3931),
      (13386143,3779), (16277614,4051), (23726149,4987), (26269168,5683), (35320162,6037)]
    78 8405 (by decide +kernel) (by decide +kernel) (by decide +kernel) hn

theorem main : H1 → H2 → H3 → OMA.R_oeis_a273457_R1_H2_R1.H2 := by
  intro h1 h2 h3 m _ hm
  obtain ⟨n, _, rfl, bad⟩ := hm
  by_contra h
  have hn : 7851302 < n := by omega
  apply bad
  rcases or_iff_not_imp_left.mpr (h2 n hn) with hL | ha
  · exact left_exceptions hL
  rcases or_iff_not_imp_left.mpr (h3 n hn) with hR | hb
  · exact right_exceptions hR
  refine sift (n := n) (c := 32) (d := 2048) (by omega) (by decide) (by decide) ?_ ha hb
  obtain ⟨p,lo,hi,hp,hq⟩ := h1 n hn
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioc.mpr ⟨Nat.sqrt_lt'.mpr lo, Nat.le_sqrt'.mpr hi⟩, hp, hq⟩⟩

end OMA.R_oeis_a273457_R1_H2_R1_H2_R1
