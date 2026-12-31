import OMAReductions.R_oeis_a068696_R1_H2_R1
import Mathlib

-- Reduction oeis-a068696.R1.H2.R1.H2.R1 of step oeis-a068696.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

/-!
For u = 10^d and 10u ≤ n < 100u, every integer in the block
[n * 10u + u, n * 10u + 10u) is an allowed concatenation.
Sieve the block by primes up to the fourth root of 10u. A surviving
composite v has a canonical factorization v = p q with p its least prime
factor. When q ≥ p² the cofactor has no prime factor below p. When
q < p² it has to be prime. Count these two cases in disjoint ranges.

All three estimates use the same weight 3d + 4. The weighted survivor count
is at least 24u. The two weighted losses are at most 18u and less than 6u,
respectively, so at least one prime survives.
The small prefix range is certified separately by explicit witnesses.
-/

namespace OMA.R_oeis_a068696_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a068696

-- Lower-bound sieve at the fourth root of the suffix scale.
-- The five smaller scales d = 2,...,6 are handled below without assumptions.
def H1 : Prop :=
  ∀ d n : ℕ, 7 ≤ d → 10^(d+1) ≤ n → n < 10^(d+2) →
    let u := 10^d
    let x := n * 10^(d+1) + u - 1
    24*u ≤ (3*d+4) *
      ((Finset.Ioc x (x+9*u)).filter (fun v => 10*u < v.minFac^4)).card

-- Upper-bound sieve for products p*q with q ≥ p^2 and no prime below p in q.
def H2 : Prop :=
  ∀ d n : ℕ, 2 ≤ d → 10^(d+1) ≤ n → n < 10^(d+2) →
    let u := 10^d
    let x := n * 10^(d+1) + u - 1
    let b := x + 9*u
    (3*d+4) * (∑ p ∈ b.sqrt.primesLE.filter (fun p => 10*u < p^4),
      ((Finset.Ioc (x / p) (b / p)).filter (fun q => p^2 ≤ q ∧ p ≤ q.minFac)).card)
      ≤ 18*u

-- An upper bound averaged over the smaller prime in p*q, p ≤ q < p^2.
-- The two truncations allow an empty cofactor interval and include squares.
def H3 : Prop :=
  ∀ d n : ℕ, 2 ≤ d → 10^(d+1) ≤ n → n < 10^(d+2) →
    let u := 10^d
    let x := n * 10^(d+1) + u - 1
    let b := x + 9*u
    (3*d+4) * (∑ p ∈ b.sqrt.primesLE,
      (Nat.primeCounting (min (b / p) (p^2 - 1)) -
       Nat.primeCounting (max (x / p) (p - 1)))) < 6*u

lemma witness {n k : ℕ} (hn : 325 < n) (hl : 1 ≤ k) (hu : k ≤ n)
    (hp : Nat.Prime (concat n k)) : a n = 0 ↔ n = 2 := by
  have h : 0 < a n := Finset.card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu⟩, hp⟩⟩
  omega

lemma full_block {n d y : ℕ} (hn : 325 < n) (hm : 10 ^ (d+1) ≤ n)
    (hlo : n * 10 ^ (d+1) + 10 ^ d ≤ y)
    (hhi : y < n * 10 ^ (d+1) + 10 ^ (d+1))
    (hp : Nat.Prime y) : a n = 0 ↔ n = 2 := by
  let k := y - n * 10 ^ (d+1)
  have hl : 10 ^ d ≤ k := by unfold k; omega
  have hr : k < 10 ^ (d+1) := by unfold k; omega
  have hpos : 0 < k := lt_of_lt_of_le (by positivity) hl
  have len : (Nat.digits 10 k).length = d+1 := by
    rw [Nat.length_digits 10 k (by decide) (by omega),
      Nat.log_eq_of_pow_le_of_lt_pow hl hr]
  apply witness (k := k) hn hpos (by omega)
  rw [concat, len, Nat.add_sub_of_le (by omega : n * 10 ^ (d+1) ≤ y)]
  exact hp

lemma prime_after_sieve {x : ℕ} (hx : 1 < x)
    (hs : ∀ p : ℕ, p.Prime → p ^ 2 ≤ x → ¬ p ∣ x) : Nat.Prime x := by
  by_contra h
  exact hs x.minFac (Nat.minFac_prime (by omega))
    (Nat.minFac_sq_le_self (by omega) h) (Nat.minFac_dvd x)

lemma prime_cofactor {x : ℕ} (hx : 1 < x) (nc : ¬ x.Prime)
    (h : x < x.minFac ^ 3) : (x / x.minFac).Prime := by
  have hp := Nat.minFac_prime (n := x) (by omega)
  have hle := Nat.minFac_le_div (by omega : 0 < x) nc
  have hmul := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hq : 1 < x / x.minFac := lt_of_lt_of_le hp.one_lt hle
  by_contra hc
  have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime (n := x / x.minFac)
    (by omega)).two_le (dvd_trans (Nat.minFac_dvd (x / x.minFac))
      (show x / x.minFac ∣ x from ⟨x.minFac, by rw [mul_comm, hmul]⟩))
  have hl : x.minFac ^ 2 ≤ x / x.minFac :=
    le_trans (Nat.pow_le_pow_left hmin _) (Nat.minFac_sq_le_self (by omega) hc)
  have hle3 := Nat.mul_le_mul_left x.minFac hl
  rw [hmul, ← pow_succ'] at hle3
  exact (not_le_of_gt h) hle3

lemma scale {n : ℕ} (hn : 1000 ≤ n) :
    ∃ d : ℕ, 3 ≤ d ∧ 10 ^ d ≤ n ∧ n < 10 ^ (d+1) := by
  refine ⟨Nat.log 10 n, ?_, Nat.pow_log_le_self 10 (by omega),
    Nat.lt_pow_succ_log_self (by decide) n⟩
  exact Nat.le_log_of_pow_le (by decide) hn

-- The ith base-100 digit, starting at the right, is the suffix for prefix 326+i.
-- The factorial bound covers the square root of every number tested.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma small_block {n : ℕ} (hn : 325 < n) (hu : n < 1000) :
    a n = 0 ↔ n = 2 := by
  let code : ℕ := 2317131123311723191311371121191117132311191311131123271317211121314317192311371311131317271311131121331123131321211911331111192923191929134721211723511311191133211111211311312921191121311711371317211117195311131317131317191121431311211117191111191311211311191123131127311311391111311711191311131321211311132921211311211111131717371711191723131121132921391729131917271117213123191311191311132917211121391157133111192911311923132311271129211729131111131717133717131917311121331323311321211111312311331123211311211111193117391921131717273721131117191333211311391917211133271117331911132317192923132311191121372339271321191117131111213711131123271923191111391121211921131723133721372921271317191323131111191117131333191723131323191121191111132921192317331711131911271317131117311121271311191121131717271321332311131733191311133111131111131111131729133727132921193711131111191711371339211311191111131317211729131717131117211117131711271123311317191311271133132321211317131311132917313123212327131111211121191111132311311117194717311123131121191711191123131717211117191123191111271933214317371323131733191317191117191751211117135311131711132317132321191133332321311311131911131133131311271339271923431311132921191911191317131917211111433117191311511117191123131717131321132923331317311111312917211911211123131921131121131123191111131321131111131311311311
  let k := fun i : ℕ => code / 100 ^ i % 100
  have cert : ∀ i ∈ List.range 674, 10 ≤ k i ∧
      Nat.gcd (100 * (326 + i) + k i) (Nat.factorial 317) = 1 := by
    unfold k code
    decide +kernel
  have hc := cert (n - 326) (List.mem_range.mpr (by omega))
  rw [show 326 + (n - 326) = n by omega] at hc
  have hk : k (n-326) < 100 := Nat.mod_lt _ (by decide)
  have hlow := hc.1
  have hp : Nat.Prime (100*n + k (n-326)) := by
    apply prime_after_sieve (by omega)
    intro p hpr hsq hd
    have hple : p ≤ 317 := by
      by_contra! h
      have : 318 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h 2
      omega
    have hg := Nat.dvd_gcd hd (Nat.dvd_factorial hpr.pos hple)
    rw [hc.2] at hg
    exact hpr.ne_one (Nat.eq_one_of_dvd_one hg)
  refine full_block (d := 1) hn (by norm_num; omega) ?_ ?_ hp <;> norm_num <;> omega

-- On complete periods the preliminary sieve modulo M has no remainder.
lemma coprime_periods (x M t : ℕ) :
    ((Ioc x (x + M*t)).filter (Nat.Coprime M)).card = t * M.totient := by
  let f : ℕ → ℕ := fun a => if M.Coprime a then 1 else 0
  have one (s : ℕ) : ∑ i ∈ range M, f (s + i) = M.totient := by
    have per (i : ℕ) : f (M + i) = f i := by
      simp only [f, add_comm M i, Nat.coprime_add_self_right]
    have a := sum_range_add f s M
    have b := sum_range_add f M s
    simp_rw [per] at b
    rw [add_comm s M, b, add_comm] at a
    have hphi : M.totient = ∑ i ∈ range M, f i := by
      rw [Nat.totient_eq_card_coprime, Finset.card_filter]
    rw [hphi]
    omega
  have he : Ioc x (x + M*t) = Ico (x+1) (x+1+M*t) := by
    ext i
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [he, Finset.card_filter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  change ∑ i ∈ range (M*t), f (x+1+i) = t * M.totient
  clear he
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
    simp_rw [← add_assoc]
    rw [one]

lemma drop_multiples (x M t p : ℕ) (hp : 0 < p) :
    (((Ioc x (x + M*t)).filter (Nat.Coprime M)).filter (fun v => p ∣ v)).card ≤
      ((t + (p-1)) / p) * M.totient := by
  let c := (t + (p-1)) / p
  have hc : t ≤ c * p := by
    have h := Nat.mod_lt (t+(p-1)) hp
    have he := Nat.mod_add_div (t+(p-1)) p
    rw [mul_comm p] at he
    unfold c
    omega
  rw [← coprime_periods (x/p) M c]
  refine Finset.card_le_card_of_injOn (fun v => v / p) ?_ ?_
  · intro v hv
    obtain ⟨ha, hd⟩ := mem_filter.mp hv
    obtain ⟨hi, hcop⟩ := mem_filter.mp ha
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    have hdv := Nat.div_mul_cancel hd
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩,
      hcop.of_dvd_right (show v/p ∣ v from ⟨p, hdv.symm⟩)⟩
    · exact (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [hdv])
    · calc
        v / p ≤ (x + M*(c*p)) / p :=
          Nat.div_le_div_right (le_trans hu (Nat.add_le_add_left (Nat.mul_le_mul_left M hc) x))
        _ = x/p + M*c := by rw [← mul_assoc, Nat.add_mul_div_right _ _ hp]
  · intro v hv w hw h
    exact (Nat.div_mul_cancel (mem_filter.mp hv).2).symm.trans
      ((congrArg (fun a => a * p) h).trans (Nat.div_mul_cancel (mem_filter.mp hw).2))

-- Charge every discarded residue to a prime outside M. The use of complete
-- periods in the cofactor interval gives an explicit ceiling for each loss.
lemma wheel_bound {x u : ℕ} (hx : 1 ≤ x) (M t z : ℕ) (ht : M*t ≤ 9*u)
    (hz : 10*u < (z+1)^4) :
    t * M.totient ≤ ((Ioc x (x+9*u)).filter (fun v => 10*u < v.minFac^4)).card +
      ∑ p ∈ z.primesLE.filter (Nat.Coprime M), ((t+(p-1))/p) * M.totient := by
  let C := (Ioc x (x+M*t)).filter (Nat.Coprime M)
  let P := z.primesLE.filter (Nat.Coprime M)
  let D := fun p : ℕ => C.filter (fun v => p ∣ v)
  let R := (Ioc x (x+9*u)).filter (fun v => 10*u < v.minFac^4)
  have sub : C ⊆ R ∪ P.biUnion D := by
    intro v hv
    obtain ⟨hi,hcop⟩ := mem_filter.mp hv
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    by_cases h : 10*u < v.minFac^4
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,h⟩)
    have hle : v.minFac ≤ z := by
      by_contra! hgt
      exact h (lt_of_lt_of_le hz (Nat.pow_le_pow_left hgt 4))
    have hd := Nat.minFac_dvd v
    have hp : v.minFac ∈ P := mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨hle,Nat.minFac_prime (by omega)⟩, hcop.of_dvd_right hd⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨v.minFac,hp,mem_filter.mpr ⟨hv,hd⟩⟩)
  calc
    t * M.totient = C.card := (coprime_periods x M t).symm
    _ ≤ (R ∪ P.biUnion D).card := card_le_card sub
    _ ≤ R.card + (P.biUnion D).card := card_union_le _ _
    _ ≤ R.card + ∑ p ∈ P, (D p).card := Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := by
      apply Nat.add_le_add_left
      apply Finset.sum_le_sum
      intro p hp
      exact drop_multiples x M t p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos

lemma wheel_test {x d : ℕ} (hx : 1 ≤ x) (M t z : ℕ)
    (ht : M*t ≤ 9*10^d) (hz : 10*10^d < (z+1)^4)
    (hw : 24 * 10^d ≤ (3*d+4) *
      (t * M.totient - ∑ p ∈ z.primesLE.filter (Nat.Coprime M),
        ((t+(p-1))/p) * M.totient)) :
    24 * 10^d ≤ (3*d+4) *
      ((Ioc x (x+9*10^d)).filter (fun v => 10*10^d < v.minFac^4)).card := by
  have h := wheel_bound hx M t z ht hz
  exact le_trans hw (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add.mpr h))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
lemma first_sieves {x d : ℕ} (hx : 1 ≤ x) (hd : 2 ≤ d) (hu : d < 7) :
    24 * 10^d ≤ (3*d+4) *
      ((Ioc x (x+9*10^d)).filter (fun v => 10*10^d < v.minFac^4)).card := by
  interval_cases d
  · apply wheel_test hx 30 30 5 <;> decide +kernel
  · apply wheel_test hx 30 300 10 <;> decide +kernel
  · apply wheel_test hx 30 3000 17 <;> decide +kernel
  · apply wheel_test hx 2310 389 31 <;> decide +kernel
  · apply wheel_test hx 2310 3896 56 <;> decide +kernel

-- A composite v is charged only to the row of p = minFac v,
-- at q = v / p. Multiplication recovers v, including when p = q.
lemma count_rows {s P : Finset ℕ} (t : ℕ → Finset ℕ)
    (hs : ∀ v ∈ s, v.minFac ∈ P ∧ v / v.minFac ∈ t v.minFac) :
    s.card ≤ ∑ p ∈ P, (t p).card := by
  rw [← Finset.card_sigma (σ := fun _ => ℕ)]
  refine Finset.card_le_card_of_injOn
    (fun v => ⟨v.minFac, v / v.minFac⟩) ?_ ?_
  · exact fun v hv => Finset.mem_sigma.mpr (hs v hv)
  · intro v _ w _ he
    have h := congrArg (fun z : Σ _ : ℕ, ℕ => z.1 * z.2) he
    exact (Nat.mul_div_cancel' (Nat.minFac_dvd v)).symm.trans
      (h.trans (Nat.mul_div_cancel' (Nat.minFac_dvd w)))

lemma row_data {x b v : ℕ} (hx : 1 ≤ x) (hv : v ∈ Ioc x b) (hc : ¬v.Prime) :
    v.minFac ∈ b.sqrt.primesLE ∧ v / v.minFac ∈ Ioc (x / v.minFac) (b / v.minFac) ∧
    v.minFac ≤ v / v.minFac ∧ v.minFac ≤ (v / v.minFac).minFac := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hv
  have hp := Nat.minFac_prime (n := v) (by omega)
  have hsq := le_trans (Nat.minFac_sq_le_self (by omega : 0 < v) hc) hu
  have hle : v.minFac ≤ b.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hsq)
  have hmul : v / v.minFac * v.minFac = v := by
    rw [mul_comm, Nat.mul_div_cancel' (Nat.minFac_dvd v)]
  have hq := Nat.minFac_le_div (by omega : 0 < v) hc
  have hq2 := le_trans hp.two_le hq
  refine ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩, Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hu⟩,
    hq, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [hmul])
  · exact Nat.minFac_le_of_dvd (Nat.minFac_prime (n := v / v.minFac) (by omega)).two_le
      (dvd_trans (Nat.minFac_dvd _) ⟨v.minFac, hmul.symm⟩)

lemma pi_diff (l r : ℕ) :
    (r.primesLE \ l.primesLE).card = r.primeCounting - l.primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  rcases le_total l r with h | h
  · exact Finset.card_sdiff_of_subset (Nat.primesLE_mono h)
  · rw [Finset.sdiff_eq_empty_iff_subset.mpr (Nat.primesLE_mono h), Finset.card_empty,
      Nat.sub_eq_zero_of_le (Finset.card_le_card (Nat.primesLE_mono h))]

lemma medium_bound {x b m : ℕ} (hx : 1 ≤ x)
    (hs : ∀ v ∈ Ioc x b, ¬ Nat.Prime v) :
    (((Ioc x b).filter (fun v => m < v.minFac ^ 4)).filter
      (fun v => v.minFac ^ 3 ≤ v)).card ≤
      ∑ p ∈ b.sqrt.primesLE.filter (fun p => m < p ^ 4),
        ((Ioc (x / p) (b / p)).filter (fun q => p ^ 2 ≤ q ∧ p ≤ q.minFac)).card := by
  apply count_rows (fun p =>
    (Ioc (x / p) (b / p)).filter (fun q => p ^ 2 ≤ q ∧ p ≤ q.minFac))
  intro v hv
  obtain ⟨hv', hcub⟩ := mem_filter.mp hv
  obtain ⟨hvb, hmin⟩ := mem_filter.mp hv'
  obtain ⟨hp, hq, _, hco⟩ := row_data hx hvb (hs v hvb)
  refine ⟨mem_filter.mpr ⟨hp, hmin⟩, mem_filter.mpr ⟨hq, ?_, hco⟩⟩
  exact (Nat.le_div_iff_mul_le (Nat.mem_primesLE.mp hp).2.pos).mpr
    (by simpa only [pow_succ] using hcub)

lemma balanced_bound {x b m : ℕ} (hx : 1 ≤ x)
    (hs : ∀ v ∈ Ioc x b, ¬ Nat.Prime v) :
    (((Ioc x b).filter (fun v => m < v.minFac ^ 4)).filter
      (fun v => ¬ v.minFac ^ 3 ≤ v)).card ≤
      ∑ p ∈ b.sqrt.primesLE,
        (Nat.primeCounting (min (b / p) (p^2 - 1)) -
         Nat.primeCounting (max (x / p) (p - 1))) := by
  simp_rw [← pi_diff]
  apply count_rows (fun p =>
    (min (b / p) (p^2 - 1)).primesLE \ (max (x / p) (p - 1)).primesLE)
  intro v hv
  obtain ⟨hv', hcub⟩ := mem_filter.mp hv
  have hvb := (mem_filter.mp hv').1
  obtain ⟨hp, hq, hpq, _⟩ := row_data hx hvb (hs v hvb)
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hq
  have h1 : 1 < v := lt_of_le_of_lt hx (mem_Ioc.mp hvb).1
  have hco := prime_cofactor h1 (hs v hvb) (lt_of_not_ge hcub)
  have hq2 : v / v.minFac < v.minFac ^ 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.mem_primesLE.mp hp).2.pos).mpr
      (by simpa only [pow_succ] using lt_of_not_ge hcub)
  refine ⟨hp, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hco⟩, ?_⟩⟩
  intro h
  have hmax := (Nat.mem_primesLE.mp h).1
  have hpos := hco.pos
  omega

-- If no prime occurs, every survivor sits in one of the two product sums.
lemma block_prime {x b m w u : ℕ} (hx : 1 ≤ x)
    (hrough : 24 * u ≤ w * ((Ioc x b).filter (fun v => m < v.minFac ^ 4)).card)
    (hmed : w * (∑ p ∈ b.sqrt.primesLE.filter (fun p => m < p ^ 4),
        ((Ioc (x / p) (b / p)).filter (fun q => p ^ 2 ≤ q ∧ p ≤ q.minFac)).card)
          ≤ 18 * u)
    (hbal : w * (∑ p ∈ b.sqrt.primesLE,
        (Nat.primeCounting (min (b / p) (p^2 - 1)) -
         Nat.primeCounting (max (x / p) (p - 1)))) < 6 * u) :
    ∃ v ∈ Ioc x b, v.Prime := by
  by_contra! hs
  have hm := le_trans (Nat.mul_le_mul_left w (medium_bound (m := m) hx hs)) hmed
  have hb := lt_of_le_of_lt (Nat.mul_le_mul_left w (balanced_bound (m := m) hx hs)) hbal
  have ht := Nat.add_lt_add_of_le_of_lt hm hb
  rw [← Nat.left_distrib, Finset.card_filter_add_card_filter_not] at ht
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a068696_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  by_cases hs : n < 1000
  · exact small_block hn hs
  obtain ⟨e, he, lo, hi⟩ := scale (by omega : 1000 ≤ n)
  obtain ⟨d, rfl⟩ : ∃ d, e = d+1 := ⟨e-1, by omega⟩
  have hd : 2 ≤ d := by omega
  let u := 10^d
  let x := n * 10^(d+1) + u - 1
  have hu : 100 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 10) hd
  have hx : 1 ≤ x := by unfold x; omega
  have hrough : 24*u ≤ (3*d+4) *
      ((Ioc x (x+9*u)).filter (fun v => 10*u < v.minFac^4)).card := by
    rcases lt_or_ge d 7 with h | h
    · exact first_sieves hx hd h
    · exact h₁ d n h lo hi
  obtain ⟨v,hv,hp⟩ := block_prime hx hrough (h₂ d n hd lo hi) (h₃ d n hd lo hi)
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hv
  change n * 10^(d+1) + u - 1 < v at hl
  change v ≤ n * 10^(d+1) + u - 1 + 9*u at hr
  refine full_block hn lo ?_ ?_ hp
  · change n * 10^(d+1) + u ≤ v
    omega
  · have h10 : 10^(d+1) = u * 10 := pow_succ 10 d
    omega

end OMA.R_oeis_a068696_R1_H2_R1_H2_R1
