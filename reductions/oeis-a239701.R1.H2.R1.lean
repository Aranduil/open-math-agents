import OMAReductions.R_oeis_a239701_R1

-- Reduction oeis-a239701.R1.H2.R1 of step oeis-a239701.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a239701_R1_H2_R1

open Finset
open OMA.S_oeis_a239701 (strictPartitionNumber)

/-
The first 90 cases are checked by packing subset counts into integer digits.
Thereafter q(n) exceeds n³, so a divisor above the cube root of X = q(n)+n
has at most one multiple in the interval. Write each candidate as X-j.

T is the set of offsets j surviving all moduli through the cube root.
D counts the larger moduli up to the square root whose remainder is in T.
Each such modulus is the smaller prime factor of one surviving composite,
including the case of a square. Thus |T| equals the prime count plus |D|.
The last two estimates bound individual ranges and pairs across them.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/proofs/oeis-a239207.R1.H1.lean#L28-L55 (via LTS Wiki)
private lemma subsets (n N : ℕ) (hn : n ≤ N) :
    (Nat.Partition.distincts n).card =
      ((Icc 1 N).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  refine card_bij' (fun p _ => p.parts.toFinset)
    (fun s hs => ⟨s.val, fun {i} hi => by
        have := (mem_powerset.mp (mem_filter.mp hs).1) hi
        exact (mem_Icc.mp this).1,
      by simpa [Finset.sum_val] using (mem_filter.mp hs).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd : p.parts.Nodup := (mem_filter.mp hp).2
    simp only [mem_filter, mem_powerset]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hi
      have his := Multiset.le_sum_of_mem hi
      rw [p.parts_sum] at his
      exact mem_Icc.mpr ⟨p.parts_pos hi, his.trans hn⟩
    · rw [sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]
      simpa using p.parts_sum
  · intro s hs
    simp only [Nat.Partition.distincts, mem_filter, mem_univ, true_and]
    exact s.nodup
  · intro p hp
    have hnd : p.parts.Nodup := (mem_filter.mp hp).2
    ext1
    simp [Multiset.dedup_eq_self.mpr hnd]
  · intro s hs
    ext1
    simp

-- Fewer than B summands ensure no carry from the lower digits.
private lemma read_digit {α : Type} (S : Finset α) (f : α → ℕ) (B n : ℕ)
    (hB : S.card < B) :
    (∑ s ∈ S, B ^ f s) / B ^ n % B = (S.filter fun s => f s = n).card := by
  have hb : 0 < B := by omega
  let L := S.filter fun s => f s < n
  let E := S.filter fun s => f s = n
  let H := S.filter fun s => n < f s
  have hL : (∑ s ∈ L, B ^ f s) < B ^ n := by
    cases n with
    | zero => simp [L]
    | succ k =>
      calc
        _ ≤ ∑ _s ∈ L, B ^ k := sum_le_sum fun s hs =>
          Nat.pow_le_pow_right hb (Nat.le_of_lt_succ (mem_filter.mp hs).2)
        _ = L.card * B ^ k := by simp
        _ < B * B ^ k := Nat.mul_lt_mul_of_pos_right
          (lt_of_le_of_lt (card_filter_le _ _) hB) (by positivity)
        _ = B ^ (k+1) := (pow_succ' B k).symm
  have hH : B ^ (n+1) ∣ ∑ s ∈ H, B ^ f s :=
    dvd_sum fun s hs => Nat.pow_dvd_pow B (mem_filter.mp hs).2
  have hE : (∑ s ∈ E, B ^ f s) = B ^ n * E.card := by
    calc
      _ = ∑ _s ∈ E, B ^ n :=
        sum_congr rfl fun s hs => congrArg (B ^ ·) (mem_filter.mp hs).2
      _ = _ := by simp [mul_comm]
  have hs : (∑ s ∈ S, B ^ f s) =
      (∑ s ∈ L, B ^ f s) + (∑ s ∈ E, B ^ f s) + (∑ s ∈ H, B ^ f s) := by
    unfold L E H
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    split_ifs <;> simp_all only [add_zero, zero_add] <;> omega
  obtain ⟨u,hu⟩ := hH
  rw [hs, hu, hE, pow_succ, mul_assoc, add_assoc, ← mul_add,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hL, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_le_of_lt (card_filter_le _ _) hB)]

-- The digit of degree n in the product of 1 + B^i counts strict partitions.
-- Truncating modulo B^(N+1) after each multiplication preserves it.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/proofs/oeis-a000009.R3.H3.R1.H1.lean#L445-L463 (via LTS Wiki)
private lemma packed (N n B : ℕ) (hn : n ≤ N) (hB : 2^N < B) :
    (Nat.Partition.distincts n).card =
      (Nat.rec (motive := fun _ => ℕ) 1
        (fun i z => (z * (1 + B^(i+1))) % B^(N+1)) N) / B^n % B := by
  let P (k : ℕ) := ∏ i ∈ Icc 1 k, (1 + B^i)
  let Z (k : ℕ) := Nat.rec (motive := fun _ => ℕ) 1
    (fun i z => (z * (1 + B^(i+1))) % B^(N+1)) k
  have hc (k : ℕ) : Z k ≡ P k [MOD B^(N+1)] := by
    induction k with
    | zero => simp [P, Z, Nat.ModEq]
    | succ k ih =>
      have hp : P (k+1) = P k * (1 + B^(k+1)) :=
        prod_Icc_succ_top (by omega) _
      rw [hp]
      change Z k * (1 + B^(k+1)) % B^(N+1) % B^(N+1) = _
      rw [Nat.mod_mod]
      exact ih.mul_right _
  change _ = Z N / B^n % B
  have he : B^n * B ∣ B^(N+1) := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow B (by omega)
  rw [← Nat.mod_mul_right_div_self, show Z N % (B^n * B) = P N % (B^n * B) from
    Nat.ModEq.of_dvd he (hc N), Nat.mod_mul_right_div_self, subsets n N hn]
  unfold P
  rw [prod_one_add (f := fun i => B^i)]
  simp_rw [prod_pow_eq_pow_sum _ (fun i => i) B]
  exact (read_digit (Icc 1 N).powerset (fun s => ∑ x ∈ s, x) B n (by simpa [Nat.card_Icc] using hB)).symm

private lemma prime_certificate (p b : ℕ) (lo : 2 ≤ p) (hi : p < (b+1)^2)
    (hg : Nat.gcd p (Nat.factorial b) = 1) : Nat.Prime p := by
  refine Nat.prime_def_le_sqrt.mpr ⟨lo, ?_⟩
  intro d hd hroot hdvd
  have dsmall : d ≤ b := by
    by_contra! h
    have := Nat.le_sqrt.mp (show b+1 ≤ p.sqrt by omega)
    rw [pow_two] at hi
    omega
  have dvd1 := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega) dsmall)
  rw [hg, Nat.dvd_one] at dvd1
  omega

-- The witnesses are indexed from 26. The kernel checks the digits and each prime.
set_option maxRecDepth 4096 in
private lemma initial (n : ℕ) (lo : 25 < n) (hi : n ≤ 115) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Nat.Prime ((Nat.Partition.distincts n).card + k) := by
  let B : ℕ := 2^116
  let Z := Nat.rec (motive := fun _ => ℕ) 1
    (fun i z => (z * (1 + B^(i+1))) % B^(115+1)) 115
  let offsets : List ℕ :=
    [2,1,1,1,11,7,7,1,9,2,5,1,13,1,4,17,1,3,7,5,5,1,7,7,1,2,1,27,19,1,
     1,2,11,11,3,21,3,3,3,11,11,9,17,13,20,1,1,5,7,3,17,12,3,1,5,5,3,3,1,51,
     3,11,13,1,7,31,16,21,35,3,1,13,27,3,10,7,1,1,15,13,1,13,13,25,7,3,9,11,15,29]
  let k (i : ℕ) := offsets[i-26]?.getD 0
  let bound (i : ℕ) : ℕ := if i ≤ 40 then 35 else 1221
  have ht : (List.range' 26 90).all (fun i =>
      let p := Z / B^i % B + k i
      decide (0 < k i ∧ k i ≤ i ∧ 2 ≤ p ∧ p < (bound i+1)^2 ∧
        p.gcd (Nat.factorial (bound i)) = 1)) = true := by
    dsimp only [k, offsets, bound, Z, B]
    decide +kernel
  have hmem : n ∈ List.range' 26 90 :=
    List.mem_range'.mpr ⟨n-26, by omega, by omega⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := of_decide_eq_true (List.all_eq_true.mp ht n hmem)
  refine ⟨k n, h1, h2, ?_⟩
  rw [packed 115 n B hi (by unfold B; decide +kernel)]
  exact prime_certificate _ (bound n) h3 h4 h5

set_option maxRecDepth 4096 in
private lemma middle_growth (n : ℕ) (lo : 116 ≤ n) (hi : n ≤ 420) :
    n^3 < (Nat.Partition.distincts n).card := by
  let B : ℕ := 2^421
  let Z := Nat.rec (motive := fun _ => ℕ) 1
    (fun i z => (z * (1 + B^(i+1))) % B^(420+1)) 420
  have ht : (List.range' 116 305).all
      (fun i => decide (i^3 < Z / B^i % B)) = true := by
    dsimp only [Z, B]
    decide +kernel
  have hmem : n ∈ List.range' 116 305 :=
    List.mem_range'.mpr ⟨n-116, by omega, by omega⟩
  have hd := of_decide_eq_true (List.all_eq_true.mp ht n hmem)
  rw [packed 420 n B hi (by unfold B; decide +kernel)]
  unfold Z at hd
  exact hd

-- Complete each subset of the first m parts by a new largest part.
private lemma subset_lower (n m : ℕ) (h : (∑ i ∈ Icc 1 m, i) + m < n) :
    2^m ≤ (Nat.Partition.distincts n).card := by
  let S := (Icc 1 m).powerset
  let rem (s : ↥S) := n - ∑ i ∈ s.val, i
  have sub (s : ↥S) : s.val ⊆ Icc 1 m := mem_powerset.mp s.property
  have big (s : ↥S) : m < rem s := by
    have hs : (∑ i ∈ s.val, i) ≤ ∑ i ∈ Icc 1 m, i :=
      sum_le_sum_of_subset (sub s)
    dsimp [rem]
    omega
  let part (s : ↥S) : Nat.Partition n :=
    ⟨rem s ::ₘ s.val.val, by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · exact lt_of_le_of_lt (Nat.zero_le m) (big s)
      · exact (mem_Icc.mp (sub s hi)).1
    , by
      rw [Multiset.sum_cons, Finset.sum_val]
      have := big s
      change (n - ∑ i ∈ s.val, i) + (∑ i ∈ s.val, i) = n
      dsimp [rem] at this
      omega⟩
  have inD (s : ↥S) : part s ∈ Nat.Partition.distincts n := by
    refine mem_filter.mpr ⟨mem_univ _, Multiset.nodup_cons.mpr ⟨?_, s.val.nodup⟩⟩
    intro hs
    exact (big s).not_ge (mem_Icc.mp (sub s hs)).2
  let f : ↥S → ↥(Nat.Partition.distincts n) := fun s => ⟨part s, inD s⟩
  have recov (s : ↥S) (i : ℕ) : i ∈ s.val ↔ i ≤ m ∧ i ∈ (f s).val.parts := by
    change i ∈ s.val ↔ i ≤ m ∧ i ∈ rem s ::ₘ s.val.val
    rw [Multiset.mem_cons]
    constructor
    · intro hi
      exact ⟨(mem_Icc.mp (sub s hi)).2, Or.inr hi⟩
    · rintro ⟨hi, rfl | h'⟩
      · exact False.elim ((big s).not_ge hi)
      · exact h'
  have inj : Function.Injective f := by
    intro s t he
    apply Subtype.ext
    ext i
    rw [recov s i, recov t i, he]
  simpa [S, Nat.card_Icc] using Fintype.card_le_of_injective f inj

private lemma exp_growth (m : ℕ) (hm : 27 ≤ m) :
    (m+3)^6 ≤ 8 * 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have step := Nat.pow_le_pow_left (show 10*(m+1+3) ≤ 11*(m+3) by omega) 6
    rw [mul_pow, mul_pow] at step
    norm_num only [Nat.reducePow] at step
    rw [pow_succ (2 : ℕ) m]
    omega

private lemma tail_growth (n : ℕ) (hn : 421 ≤ n) :
    n^3 < (Nat.Partition.distincts n).card := by
  let m := Nat.sqrt (2*n) - 2
  have h29 : 29 ≤ Nat.sqrt (2*n) := Nat.le_sqrt.mpr (by omega)
  have hm : 27 ≤ m := by unfold m; omega
  have heq : Nat.sqrt (2*n) = m+2 := by unfold m; omega
  have hm2 := Nat.sqrt_le (2*n)
  have hn2 := Nat.lt_succ_sqrt (2*n)
  rw [heq] at hm2 hn2
  have hnn : 2*n < (m+3)^2 := by simpa [pow_two] using hn2
  have hT : (∑ i ∈ Icc 1 m, i) * 2 = (m+1)*m := by
    have he : Icc 1 m = (range (m+1)).erase 0 := by
      ext i
      simp only [mem_Icc, mem_erase, mem_range]
      omega
    have sumE := sum_erase_add (range (m+1)) (fun i => i) (show 0 ∈ range (m+1) by simp)
    rw [Nat.add_zero] at sumE
    rw [he, sumE, sum_range_id_mul_two, Nat.add_sub_cancel]
  apply lt_of_lt_of_le _ (subset_lower n m (by nlinarith))
  have hcube := Nat.pow_lt_pow_left hnn (by decide : 3 ≠ 0)
  rw [mul_pow, ← pow_mul] at hcube
  have h := exp_growth m hm
  change 8 * n^3 < (m+3)^6 at hcube
  omega

-- Neither factor of a nontrivial product surviving the sieve can be composite.
private lemma factor_prime {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h : u*v < (u*v).minFac^3) : u.Prime := by
  by_contra hc
  have h1 : (u*v).minFac ≤ u.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : u ≠ 1)).two_le
      ((Nat.minFac_dvd u).trans (dvd_mul_right u v))
  have h2 := (Nat.pow_le_pow_left h1 2).trans (Nat.minFac_sq_le_self (by omega) hc)
  have h3 : (u*v).minFac ≤ v := Nat.minFac_le_of_dvd hv (dvd_mul_left _ _)
  apply h.not_ge
  rw [pow_succ]
  exact Nat.mul_le_mul h2 h3

-- For a surviving composite the quotient by its least factor is prime.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/oeis-a127329.R1.H1.R1.lean#L61-L82 (via LTS Wiki)
private lemma other_factor {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hcut : m < m.minFac^3) : Nat.Prime (m / m.minFac) := by
  let p := m.minFac
  let d := m / p
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  have hd : 2 ≤ d := hp.two_le.trans (Nat.minFac_le_div (by omega) hc)
  have he : p*d = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  change d.Prime
  apply factor_prime hd hp.two_le
  rwa [mul_comm d p, he]

private lemma least_pair {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hle : p ≤ r) :
    (p*r).minFac = p ∧ ¬ (p*r).Prime := by
  have hlt : p < p*r := by
    have := Nat.mul_lt_mul_of_pos_left hr.one_lt hp.pos
    simpa using this
  have h1 : 1 < p*r := hp.one_lt.trans hlt
  have hm := Nat.minFac_prime h1.ne'
  have hu : (p*r).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)
  have hl : p ≤ (p*r).minFac := by
    rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*r)) with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp h |>.ge
    · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hm hr).mp h).ge
  refine ⟨le_antisymm hu hl, fun h => ?_⟩
  rw [h.minFac_eq] at hu
  omega

private lemma forward {x n m : ℕ} (hx : n^3 < x) (hlo : x < m) (hhi : m ≤ x+n)
    (hcut : x+n < m.minFac^3) (hc : ¬ m.Prime) :
    m.minFac ∈ Icc 2 (Nat.sqrt (x+n)) ∧ m.minFac.Prime ∧
    (x+n) % m.minFac < n ∧ Nat.Prime ((x+n) / m.minFac) ∧
    m.minFac * ((x+n)/m.minFac) = m := by
  let p := m.minFac
  have hlarge : n < p := by
    by_contra! h
    exact hcut.not_ge ((Nat.pow_le_pow_left h 3).trans (by omega))
  have hm : 1 < m := by omega
  have hp : p.Prime := Nat.minFac_prime hm.ne'
  have hpair := other_factor hm hc (hhi.trans_lt hcut)
  have hsq : p*p ≤ x+n := by
    rw [← pow_two]
    exact (Nat.minFac_sq_le_self (by omega) hc).trans hhi
  have he : m / p * p = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hquot : (x+n)/p = m/p :=
    Nat.div_eq_of_lt_le (he.le.trans hhi) (by rw [add_mul, one_mul, he]; omega)
  have he' : p * ((x+n) / p) = m := by rw [hquot, Nat.mul_comm, he]
  refine ⟨mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr hsq⟩, hp, ?_, ?_, he'⟩
  · have := Nat.mod_add_div (x+n) p
    rw [he'] at this
    change (x+n)%p < n
    omega
  · change Nat.Prime ((x+n)/p)
    rwa [hquot]

private lemma backward {x n p : ℕ} (hp : p.Prime) (hs : p ≤ Nat.sqrt (x+n))
    (hr : (x+n) % p < n) (hq : Nat.Prime ((x+n)/p)) :
    p * ((x+n)/p) ∈ Ioc x (x+n) ∧
    (p * ((x+n)/p)).minFac = p ∧ ¬ (p * ((x+n)/p)).Prime := by
  have hle : p ≤ (x+n)/p := (Nat.le_div_iff_mul_le hp.pos).mpr (Nat.le_sqrt.mp hs)
  have he := Nat.mod_add_div (x+n) p
  exact ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, least_pair hp hq hle⟩

-- A prime above the cube root exceeds the width n. Its only possible multiple
-- in this interval is the one with quotient floor ((x+n) / p).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f0497009ad166e5ded737eb116be52646655415a/reductions/Oppermann.oppermann_conjecture.parts.i.R1.H2.R2.lean#L171-L193 (via LTS Wiki)
private lemma sieve (x n : ℕ) (hx : n^3 < x) :
    let X := x+n
    let S := (Ioc x X).filter fun m => X < m.minFac^3
    let D := (Icc 2 X.sqrt).filter fun p =>
      p.Prime ∧ X < p^3 ∧ X%p < n ∧ (X/p).Prime
    S.card = ((Ioc x X).filter Nat.Prime).card + D.card := by
  intro X S D
  have hc : (S.filter fun m => ¬m.Prime).card = D.card := by
    refine card_bij' (fun m _ => m.minFac) (fun p _ => p * (X/p)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hs, hnp⟩ := mem_filter.mp hm
      obtain ⟨hi, cut⟩ := mem_filter.mp hs
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      obtain ⟨hr,hp,hmod,hq,_⟩ := forward hx hl hu cut hnp
      exact mem_filter.mpr ⟨hr,hp,cut,hmod,hq⟩
    · intro p hp
      obtain ⟨hs, hprime, hcut, hr, hq⟩ := mem_filter.mp hp
      obtain ⟨hm, he, hnp⟩ := backward (x := x) (n := n) hprime (mem_Icc.mp hs).2 hr hq
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm, by rwa [he]⟩, hnp⟩
    · intro m hm
      obtain ⟨hs, hnp⟩ := mem_filter.mp hm
      obtain ⟨hi, cut⟩ := mem_filter.mp hs
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      exact (forward hx hl hu cut hnp).2.2.2.2
    · intro p hp
      obtain ⟨hs, hprime, _, hr, hq⟩ := mem_filter.mp hp
      exact (backward (x := x) (n := n) hprime (mem_Icc.mp hs).2 hr hq).2.1
  have he : S.filter Nat.Prime = (Ioc x X).filter Nat.Prime := by
    ext m
    simp only [S, mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩, ?_⟩
    rintro ⟨hmem,hp⟩
    refine ⟨⟨hmem, ?_⟩,hp⟩
    have hm := (mem_Ioc.mp hmem).1
    have hn : n ≤ n^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
    have h2 := hp.two_le
    rw [hp.minFac_eq]
    unfold X
    have hm2 := Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)
    nlinarith
  have heq := card_filter_add_card_filter_not (s := S) Nat.Prime
  rw [he, hc] at heq
  exact heq.symm

-- Full coverage with neither range above two thirds would force
-- at least 2 R² / 9 mixed pairs, exceeding the allowed R² / 5.
private lemma missing (R A B : ℕ) (hR : 0 < R)
    (hmax : 3 * max A B ≤ 2*R) (hcross : 5*A*B ≤ R^2) :
    R ≠ A+B := by
  intro he
  have ha : A ≤ 2*B := by omega
  have hb : B ≤ 2*A := by omega
  have h : 2 * R^2 ≤ 9*A*B := by
    have hp : (A:ℤ) ≤ 2 * B := by omega
    have hq : (B:ℤ) ≤ 2 * A := by omega
    rw [he]
    zify
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]
  nlinarith

private lemma offset_iff {x n j : ℕ} (hx : n^3 < x) :
    let X := x+n
    j ∈ ((range n).filter fun a =>
      ((Icc 2 (Nat.nthRoot 3 X)).filter fun d => a % d = X % d) = ∅) ↔
    j < n ∧ X < (X-j).minFac^3 := by
  intro X
  have hX : X = x+n := rfl
  rw [mem_filter, mem_range, filter_eq_empty_iff]
  refine and_congr_right fun hj => ?_
  have hm : 1 < X-j := by omega
  constructor
  · intro ha
    by_contra! h
    have hp := Nat.minFac_prime hm.ne'
    have hd : (X-j).minFac ≤ Nat.nthRoot 3 X := (Nat.le_nthRoot_iff (by decide)).mpr h
    apply ha (mem_Icc.mpr ⟨hp.two_le, hd⟩)
    exact (Nat.modEq_iff_dvd' (by omega : j ≤ X)).mpr (Nat.minFac_dvd _)
  · intro hcut d hd he
    obtain ⟨h2,hr⟩ := mem_Icc.mp hd
    have hdvd : d ∣ X - j := (Nat.modEq_iff_dvd' (by omega : j ≤ X)).mp he
    have hp := Nat.minFac_le_of_dvd h2 hdvd
    have h3 : d^3 ≤ X := (Nat.le_nthRoot_iff (by decide)).mp hr
    exact hcut.not_ge ((Nat.pow_le_pow_left hp 3).trans h3)

-- Count offsets from the upper endpoint by sieving out fixed residue classes.
private lemma residue_card {x n : ℕ} (hx : n^3 < x) :
    let X := x+n
    ((range n).filter fun j =>
      ((Icc 2 (Nat.nthRoot 3 X)).filter fun d => j % d = X % d) = ∅).card =
    ((Ioc x X).filter fun m => X < m.minFac^3).card := by
  intro X
  have hX : X = x+n := rfl
  refine card_bij' (fun j _ => X-j) (fun m _ => X-m) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjn,hcut⟩ := (offset_iff hx).mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hcut⟩
  · intro m hm
    obtain ⟨hi,hcut⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    apply (offset_iff hx).mpr
    refine ⟨by omega, ?_⟩
    change X < (X-(X-m)).minFac^3
    rwa [Nat.sub_sub_self hu]
  · intro j hj
    have hjn := mem_range.mp (mem_filter.mp hj).1
    omega
  · intro m hm
    exact Nat.sub_sub_self (mem_Ioc.mp (mem_filter.mp hm).1).2

private lemma hit_set {x n : ℕ} (hx : n^3 < x) :
    let X := x+n
    let T := (range n).filter fun j =>
      ((Icc 2 (Nat.nthRoot 3 X)).filter fun d => j % d = X % d) = ∅
    ((Ioc (Nat.nthRoot 3 X) X.sqrt).filter fun p => X % p ∈ T) =
    ((Icc 2 X.sqrt).filter fun p =>
      p.Prime ∧ X < p^3 ∧ X%p < n ∧ (X/p).Prime) := by
  intro X T
  have hX : X = x+n := rfl
  ext p
  have hm : X - X%p = p*(X/p) := by have := Nat.mod_add_div X p; omega
  have ht : X%p ∈ T ↔ X%p < n ∧ X < (p*(X/p)).minFac^3 := by
    rw [← hm]
    exact offset_iff hx
  rw [mem_filter, ht, mem_filter, mem_Ioc, mem_Icc, Nat.nthRoot_lt_iff (by decide)]
  constructor
  · rintro ⟨⟨hcut,hs⟩,hr,hl⟩
    have hp : 2 ≤ p := by
      by_contra! h
      have := Nat.pow_le_pow_left (show p ≤ 1 by omega) 3
      omega
    have hq := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (Nat.le_sqrt.mp hs)
    have hu := (Nat.mul_div_le X p).trans_lt hl
    have hq2 := hp.trans hq
    refine ⟨⟨hp,hs⟩,factor_prime hp hq2 hu,hcut,hr,factor_prime hq2 hp ?_⟩
    rwa [mul_comm]
  · rintro ⟨⟨_,hs⟩,hp,hcut,hr,hq⟩
    have hle := (Nat.le_div_iff_mul_le hp.pos).mpr (Nat.le_sqrt.mp hs)
    exact ⟨⟨hcut,hs⟩,hr,by rwa [(least_pair hp hq hle).1]⟩

/-- No complete cover of the offsets by the residue classes of the upper
endpoint modulo integers up to its cube root. -/
def H1 : Prop :=
  ∀ n : ℕ, 116 ≤ n →
    let X := strictPartitionNumber n + n
    ∃ j < n, ∀ d ∈ Icc 2 (Nat.nthRoot 3 X), j % d ≠ X % d

/-- In either factor range, at most two thirds of the rough numbers
are hit. The splitting exponent is midway between 1/3 and 1/2. -/
def H2 : Prop :=
  ∀ n : ℕ, 116 ≤ n →
    let X := strictPartitionNumber n + n
    let T := (range n).filter fun j =>
      ((Icc 2 (Nat.nthRoot 3 X)).filter fun d => j % d = X % d) = ∅
    let D := (Ioc (Nat.nthRoot 3 X) X.sqrt).filter fun p => X % p ∈ T
    let A := (D.filter fun p => p^12 ≤ X^5).card
    let B := (D.filter fun p => ¬ p^12 ≤ X^5).card
    3 * max A B ≤ 2 * T.card

/-- An upper bound on pairs of hits from opposite factor ranges. -/
def H3 : Prop :=
  ∀ n : ℕ, 116 ≤ n →
    let X := strictPartitionNumber n + n
    let T := (range n).filter fun j =>
      ((Icc 2 (Nat.nthRoot 3 X)).filter fun d => j % d = X % d) = ∅
    let D := (Ioc (Nat.nthRoot 3 X) X.sqrt).filter fun p => X % p ∈ T
    let A := (D.filter fun p => p^12 ≤ X^5).card
    let B := (D.filter fun p => ¬ p^12 ≤ X^5).card
    5 * A * B ≤ T.card^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a239701_R1.H2 := by
  intro h1 h2 h3 n hn
  by_cases h0 : n ≤ 115
  · exact initial n hn h0
  have hn' : 116 ≤ n := by omega
  let x := strictPartitionNumber n
  let X := x+n
  have hx : n^3 < x := by
    by_cases hm : n ≤ 420
    · exact middle_growth n hn' hm
    · exact tail_growth n (by omega)
  let T := (range n).filter fun j =>
    ((Icc 2 (Nat.nthRoot 3 X)).filter fun d => j % d = X % d) = ∅
  let R := T.card
  let D := (Ioc (Nat.nthRoot 3 X) X.sqrt).filter fun p => X % p ∈ T
  let A := (D.filter fun p => p^12 ≤ X^5).card
  let B := (D.filter fun p => ¬ p^12 ≤ X^5).card
  have hR : 0 < R := by
    obtain ⟨j,hj,ha⟩ := h1 n hn'
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, filter_eq_empty_iff.mpr (fun {d} hd => ha d hd)⟩⟩
  have hmiss : R ≠ A+B := missing R A B hR (h2 n hn') (h3 n hn')
  have hc : A+B = D.card := card_filter_add_card_filter_not (s := D) (fun p => p^12 ≤ X^5)
  have hS : R = ((Ioc x X).filter Nat.Prime).card + D.card := by
    have hD : D = _ := hit_set hx
    rw [hD]
    exact (residue_card hx).trans (sieve x n hx)
  have hp : 0 < ((Ioc x X).filter Nat.Prime).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp hp
  obtain ⟨hi,hpr⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  change ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ Nat.Prime (x + k)
  unfold X at hu
  exact ⟨p-x, by omega, by omega, by rwa [Nat.add_sub_of_le hl.le]⟩

end OMA.R_oeis_a239701_R1_H2_R1
