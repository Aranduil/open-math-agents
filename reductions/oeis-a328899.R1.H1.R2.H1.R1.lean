import OMAReductions.R_oeis_a328899_R1_H1_R2

-- Reduction oeis-a328899.R1.H1.R2.H1.R1 of step oeis-a328899.R1.H1.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a328899_R1_H1_R2_H1_R1

open OMA.S_oeis_a328899

/-
For R_j = (10^j - 1)/9 with j prime, j > 3, every prime factor has
the form d(k) = 2*j*(k+1)+1. Below 318 we count divisibility hits
directly. For the other indices we check k < 1024 and leave two
independent counts on disjoint intervals of k. Neither count asks
for primality of d(k). The Jacobi symbol, small-prime sieve and
exclusion of earlier progression divisors discard impossible hits.

To turn counts into a product bound, charge every distinct prime
at the final cutoff D. For a band starting at L with at most m
exceptions we can lose at most a factor (D/L)^m. The lemma tier
does this with natural numbers only. The final comparison is strict.

The record intervals are from the parent reduction by @billylubanski.
Makoto Kamada's tables at https://stdkmd.net/nrr/repunit/ informed the
choice of cutoffs. No external factorization is used in the proof.
-/

/-- Count admissible divisors with multiplier k+1, for 2^10 ≤ k < 2^20.
A smaller progression divisor would certify compositeness. -/
def H1 : Prop :=
  ∀ j : ℕ, 318 ≤ j → j < 1980 → j.Prime →
    ((Finset.Ico 1024 1048576).filter (fun k =>
      let d := 2*j*(k+1)+1
      (d % 40 ∈ ([1,3,9,13,27,31,37,39] : List ℕ) ∧ d.Coprime (Nat.factorial 47)) ∧
      d ∣ repunit j ∧ ∀ i ∈ Finset.range 1024, ¬ (2*j*(i+1)+1) ∣ d)).card ≤
      if j < 1680 then 3 else if j < 1800 then 2 else
      if j ∈ ([1871,1877,1901,1913,1979] : List ℕ) then 1 else 0

/-- The next band starts at k = 2^20. Its upper end depends on the index,
since the available product budget changes at the record checkpoints. -/
def H2 : Prop :=
  ∀ j : ℕ, 318 ≤ j → j < 1980 → j.Prime →
    let y : ℕ :=
      if j < 420 then 2^24 else
      if j < 660 then 2^(max 20 (j/16-9)) else
      if j < 840 then 2^(j/18-9) else
      if j < 1260 then 2^(j/21-9) else
      if j < 1680 then 2^(j/28-8) else
      (if j < 1770 then 1 else if j < 1840 then 2 else if j < 1900 then 5 else
       if j < 1933 then 11 else if j < 1951 then 15 else if j < 1979 then 25 else 39) * 10^15
    ((Finset.Ico 1048576 y).filter (fun k =>
      let d := 2*j*(k+1)+1
      (d % 40 ∈ ([1,3,9,13,27,31,37,39] : List ℕ) ∧ d.Coprime (Nat.factorial 47)) ∧
      d ∣ repunit j ∧ ∀ i ∈ Finset.range 1048576, ¬ (2*j*(i+1)+1) ∣ d)).card ≤ if j < 1920 then 3 else 1

/-- The whole repunit can be taken as s once its distinct prime count is bounded. -/
theorem of_count {j b : ℕ} (hne : repunit j ≠ 0)
    (h : (repunit j).primeFactors.card ≤ b) :
    ∃ s r B t : ℕ, repunit j = s * r ∧ s ≠ 0 ∧ r ≠ 0 ∧ 1 ≤ B ∧
      s.primeFactors.card + t ≤ b ∧ (∀ p ∈ r.primeFactors, B ≤ p) ∧ r < B^(t+1) := by
  exact ⟨repunit j, 1, 2, 0, (mul_one _).symm, hne, by decide, by decide,
    by simpa using h, by simp, by decide⟩

private theorem tenOrder {v j p : ℕ} (pp : Nat.Prime p) (hd : p ∣ v)
    (hj : Nat.Prime j) (hv : 9*v+1 = 10^j) :
    (10 : ZMod p) ^ j = 1 ∧ (10 : ZMod p) ≠ 0 := by
  have : Fact (Nat.Prime p) := ⟨pp⟩
  have hpow : (10 : ZMod p) ^ j = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hv
    have hz := (ZMod.natCast_eq_zero_iff v p).mpr hd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow,
      hz, mul_zero, zero_add] at h
    exact h.symm
  have hne : (10 : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_pow hj.ne_zero] at hpow
    exact zero_ne_one hpow
  exact ⟨hpow, hne⟩

/-- The order of 10 divides both j and p - 1. Order one is excluded by coprimality with 9. -/
private theorem progression {j v p : ℕ} (hj : Nat.Prime j) (hj2 : 2 < j)
    (hv : 9 * v + 1 = 10 ^ j) (hg : v.gcd 9 = 1) (hp : p ∈ v.primeFactors) :
    ∃ k : ℕ, p = 2 * j * (k + 1) + 1 := by
  obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have : Fact (Nat.Prime p) := ⟨pp⟩
  obtain ⟨hpow,hne⟩ := tenOrder pp hd hj hv
  have hord : orderOf (10 : ZMod p) = j := by
    rcases hj.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hpow) with h|h
    · have h1 := orderOf_eq_one_iff.mp h
      have h9 : (↑(9:ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination h1
      have hd1 := Nat.dvd_gcd hd ((ZMod.natCast_eq_zero_iff 9 p).mp h9)
      rw [hg] at hd1
      exact (pp.not_dvd_one hd1).elim
    · exact h
  have hdiv : j ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hne
  have hpp := pp.one_lt
  have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hdiv
  have hp2 : 2 ∣ p - 1 := by
    have := pp.eq_two_or_odd
    omega
  have hco : Nat.Coprime 2 j :=
    Nat.coprime_two_left.mpr (hj.odd_of_ne_two (by omega))
  obtain ⟨k,hk⟩ := hco.mul_dvd_of_dvd_of_dvd hp2 hdiv
  cases k with
  | zero =>
    simp at hk
    omega
  | succ k => exact ⟨k, by omega⟩

private theorem residue (z : ℕ) (hz : z < 40) (ho : z % 2 = 1) (hs : jacobiSym 10 z = 1) :
    z ∈ ([1,3,9,13,27,31,37,39] : List ℕ) := by
  interval_cases z <;> norm_num at *

/-- Odd j makes 10 a square modulo p, so the Jacobi symbol restricts p modulo 40. -/
private theorem sieve {j v p : ℕ} (hj : Nat.Prime j) (hj0 : 2 < j)
    (hv : 9*v+1 = 10^j) (hp : p ∈ v.primeFactors) (hp47 : 47 < p) :
    p % 40 ∈ ([1,3,9,13,27,31,37,39] : List ℕ) ∧ p.Coprime (Nat.factorial 47) := by
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have : Fact (Nat.Prime p) := ⟨pp⟩
  obtain ⟨hpow,hne⟩ := tenOrder pp hd hj hv
  have hsq : IsSquare (10 : ZMod p) := by
    obtain ⟨k,hk⟩ := hj.odd_of_ne_two (by omega)
    refine ⟨10^(k+1), ?_⟩
    rw [← pow_add, show k+1+(k+1)=j+1 by omega, pow_succ, hpow, one_mul]
  have hs : legendreSym p 10 = 1 := by
    apply (legendreSym.eq_one_iff p (by norm_num; exact hne)).mpr
    norm_num
    exact hsq
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right 10
    (pp.odd_of_ne_two (by omega))] at hs
  have := pp.eq_two_or_odd
  exact ⟨residue _ (Nat.mod_lt _ (by decide)) (by omega) hs, pp.coprime_factorial_of_lt hp47⟩

/-- A balanced sum of indicators on a block of length 2^n. Natural subtraction gives
1 - (v % d) = 1 exactly for divisors d, and zero otherwise. -/
private theorem scan (j v n : ℕ) :
    ∀ a : ℕ, ((Finset.Ico a (a + 2^n)).filter
      (fun k => (2*j*(k+1)+1) ∣ v)).card =
    (Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun i => 1 - v % (2*j*(i+1)+1))
      (fun e f i => f i + f (i + 2^e)) n) a := by
  induction n with
  | zero =>
    intro a
    simp [Nat.dvd_iff_mod_eq_zero, Finset.filter_singleton, apply_ite Finset.card]
    split <;> omega
  | succ n ih =>
    intro a
    have h1 : a ≤ a + 2^n := Nat.le_add_right _ _
    have h2 : a + 2^n ≤ a + 2^n + 2^n := Nat.le_add_right _ _
    rw [pow_succ, mul_two, ← Nat.add_assoc, ← Finset.Ico_union_Ico_eq_Ico h1 h2,
      Finset.filter_union, Finset.card_union_of_disjoint, ih, ih]
    · simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_Ico]
      rintro k ⟨⟨_,hk⟩,_⟩ ⟨⟨hk',_⟩,_⟩
      omega

/-- Attach one band to an already bounded tail. The cap m may exceed the actual count. -/
private theorem tier {s : Finset ℕ} {L U D m w c : ℕ}
    (hLD : L ≤ D) (hL : ∀ p ∈ s, L ≤ p)
    (hm : (s.filter (fun p => p < U)).card ≤ m)
    (hrest : D ^ (s.filter (fun p => ¬ p < U)).card * w ≤
      (∏ p ∈ s.filter (fun p => ¬ p < U), p) * c) :
    D ^ s.card * (L ^ m * w) ≤ (∏ p ∈ s, p) * (D ^ m * c) := by
  let t := s.filter (fun p => p < U)
  let r := s.filter (fun p => ¬ p < U)
  have hprod : L ^ t.card ≤ ∏ p ∈ t, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => hL p (Finset.mem_filter.mp hp).1)
  have hsmall : D ^ t.card * L ^ m ≤ (∏ p ∈ t, p) * D ^ m := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show t.card ≤ m from hm)
    rw [ha, pow_add, pow_add]
    calc
      _ = L ^ t.card * (D ^ t.card * L ^ a) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul hprod (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLD _))
  have hc : t.card + r.card = s.card := Finset.card_filter_add_card_filter_not _
  have he : (∏ p ∈ t, p) * ∏ p ∈ r, p = ∏ p ∈ s, p :=
    Finset.prod_filter_mul_prod_filter_not s _ (fun p => p)
  rw [← hc, pow_add, ← he]
  calc
    _ = (D ^ t.card * L ^ m) * (D ^ r.card * w) := by ac_rfl
    _ ≤ ((∏ p ∈ t, p) * D ^ m) * ((∏ p ∈ r, p) * c) := Nat.mul_le_mul hsmall hrest
    _ = _ := by ac_rfl

private theorem tailBound {s : Finset ℕ} {D : ℕ} (h : ∀ p ∈ s, D ≤ p) :
    D ^ s.card * 1 ≤ (∏ p ∈ s, p) * 1 := by
  simpa using (Finset.prod_le_prod' (s := s) h)

/-- Every prime in this band comes from an admissible k. An earlier progression term
would be a proper divisor greater than one. -/
private theorem band {Q : ℕ → Prop} [DecidablePred Q] {j v a b m : ℕ} {s : Finset ℕ}
    (hj : 2 < j)
    (hform : ∀ p ∈ v.primeFactors, ∃ k : ℕ, p = 2*j*(k+1)+1)
    (hsieve : ∀ p ∈ v.primeFactors, Q p)
    (hsub : s ⊆ v.primeFactors)
    (hlo : ∀ p ∈ s, 2*j*(a+1)+1 ≤ p)
    (hcard : ((Finset.Ico a b).filter (fun k =>
      Q (2*j*(k+1)+1) ∧ (2*j*(k+1)+1) ∣ v ∧ ∀ t ∈ Finset.range a, ¬ (2*j*(t+1)+1) ∣ (2*j*(k+1)+1))).card ≤ m) :
    (s.filter (fun p => p < 2*j*(b+1)+1)).card ≤ m := by
  refine le_trans (Finset.card_le_card_of_surjOn (fun k => 2*j*(k+1)+1) ?_) hcard
  intro p hp
  obtain ⟨hs,hu⟩ := Finset.mem_filter.mp hp
  obtain ⟨k,hk⟩ := hform p (hsub hs)
  have hmin := hlo p hs
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp (hsub hs)
  have hjp : 0 < 2*j := by omega
  rw [hk] at hu hmin
  have ha : a+1 ≤ k+1 := Nat.le_of_mul_le_mul_left (Nat.le_of_succ_le_succ hmin) hjp
  have hb : k+1 < b+1 := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_succ_lt_succ hu)
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), hk ▸ hsieve p (hsub hs), hk ▸ hd, ?_⟩, hk.symm⟩
  intro t ht htdiv
  have hta := Finset.mem_range.mp ht
  have hpos := Nat.mul_le_mul_left (2*j) (show 1 ≤ t+1 by omega)
  rw [← hk] at htdiv
  have heq := (pp.dvd_iff_eq (show 2*j*(t+1)+1 ≠ 1 by omega)).mp htdiv
  have hlt := Nat.mul_lt_mul_of_pos_left (show t+1 < k+1 by omega) hjp
  omega

private theorem under {j v b m : ℕ} (hj : 2 < j)
    (hform : ∀ p ∈ v.primeFactors, ∃ k : ℕ, p = 2*j*(k+1)+1)
    (hcard : ((Finset.Ico 0 b).filter (fun k => (2*j*(k+1)+1) ∣ v)).card ≤ m) :
    (v.primeFactors.filter (fun p => p < 2*j*(b+1)+1)).card ≤ m := by
  apply band (Q := fun _ => True) (a := 0) hj hform (fun _ _ => trivial) (Finset.Subset.refl _)
  · intro p hp
    obtain ⟨k,rfl⟩ := hform p hp
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  · simpa using hcard

private theorem finish {v b D w c : ℕ} (hv : v ≠ 0) (hD : 0 < D)
    (h : D ^ v.primeFactors.card * w ≤ (∏ p ∈ v.primeFactors, p) * c)
    (hsize : v * c < D ^ (b+1) * w) : v.primeFactors.card ≤ b := by
  have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (Nat.prod_primeFactors_dvd v)
  by_contra! hbig
  exact (not_le_of_gt hsize) (le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hD hbig))
    (h.trans (Nat.mul_le_mul_right _ hd)))

private theorem initialCount {j v e m : ℕ} (hj : 2 < j)
    (hform : ∀ p ∈ v.primeFactors, ∃ k : ℕ, p = 2*j*(k+1)+1)
    (h : Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun i => 1 - v % (2*j*(i+1)+1))
      (fun z f i => f i + f (i + 2^z)) e 0 ≤ m) :
    (v.primeFactors.filter (fun p => p < 2*j*(2^e+1)+1)).card ≤ m := by
  apply under hj hform
  have he := scan j v e 0
  rw [zero_add] at he
  exact he.le.trans h

private theorem baseSize {j v : ℕ}
    (hform : ∀ p ∈ v.primeFactors, ∃ k : ℕ, p = 2*j*(k+1)+1) :
    ∀ p ∈ v.primeFactors, 2*j+1 ≤ p := by
  intro p hp
  obtain ⟨k,rfl⟩ := hform p hp
  have h := Nat.mul_le_mul_left (2*j) (Nat.succ_pos k)
  simpa using Nat.add_le_add_right h 1

private theorem afterCut (s : Finset ℕ) (M : ℕ) :
    ∀ p ∈ s.filter (fun p => ¬ p < M), M ≤ p :=
  fun _ h => le_of_not_gt (Finset.mem_filter.mp h).2

/-- A single checked prefix suffices for this index. All other primes are above its cutoff. -/
private theorem small (j b e m : ℕ)
    (h : 2 < j ∧ 9 * repunit j + 1 = 10 ^ j ∧ (repunit j).gcd 9 = 1 ∧ repunit j ≠ 0 ∧
      Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun i => 1 - repunit j % (2*j*(i+1)+1))
        (fun z f i => f i + f (i + 2^z)) e 0 ≤ m ∧
      repunit j * ((2*j*(2^e+1)+1)^m * 1) <
        (2*j*(2^e+1)+1)^(b+1) * ((2*j+1)^m * 1))
    (hj : Nat.Prime j) : repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ b := by
  obtain ⟨hj2, heq, hg, hv, hc, hsize⟩ := h
  have hf := fun p hp => progression (p := p) hj hj2 heq hg hp
  have hD : 2*j+1 ≤ 2*j*(2^e+1)+1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨hv, finish hv (lt_of_lt_of_le (Nat.succ_pos _) hD)
    (tier hD (baseSize hf) (initialCount hj2 hf hc) (tailBound (afterCut _ _))) hsize⟩

/-- Combine three bands and the tail. Only the second and third bands use hypotheses. -/
private theorem large (j b e m x y n t : ℕ)
    (h : 47 < j ∧ 9 * repunit j + 1 = 10 ^ j ∧ (repunit j).gcd 9 = 1 ∧ repunit j ≠ 0 ∧
      Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun i => 1 - repunit j % (2*j*(i+1)+1))
        (fun z f i => f i + f (i + 2^z)) e 0 ≤ m ∧
      2^e ≤ x ∧ x ≤ y ∧
      repunit j * ((2*j*(y+1)+1)^m * ((2*j*(y+1)+1)^n * ((2*j*(y+1)+1)^t * 1))) <
        (2*j*(y+1)+1)^(b+1) * ((2*j+1)^m * ((2*j*(2^e+1)+1)^n * ((2*j*(x+1)+1)^t * 1))))
    (hj : Nat.Prime j)
    (h₁ : ((Finset.Ico (2^e) x).filter (fun k =>
      let d := 2*j*(k+1)+1
      (d % 40 ∈ ([1,3,9,13,27,31,37,39] : List ℕ) ∧ d.Coprime (Nat.factorial 47)) ∧
      d ∣ repunit j ∧ ∀ i ∈ Finset.range (2^e), ¬ (2*j*(i+1)+1) ∣ d)).card ≤ n)
    (h₂ : ((Finset.Ico x y).filter (fun k =>
      let d := 2*j*(k+1)+1
      (d % 40 ∈ ([1,3,9,13,27,31,37,39] : List ℕ) ∧ d.Coprime (Nat.factorial 47)) ∧
      d ∣ repunit j ∧ ∀ i ∈ Finset.range x, ¬ (2*j*(i+1)+1) ∣ d)).card ≤ t) :
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ b := by
  obtain ⟨hj47, heq, hg, hv, hc, hex, hxy, hsize⟩ := h
  have hj2 : 2 < j := by omega
  have hf := fun p hp => progression (p := p) hj hj2 heq hg hp
  have hD : 2*j+1 ≤ 2*j*(y+1)+1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hE : 2*j*(2^e+1)+1 ≤ 2*j*(y+1)+1 :=
    Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hex.trans hxy)))
  have hX : 2*j*(x+1)+1 ≤ 2*j*(y+1)+1 :=
    Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hxy))
  let s := (repunit j).primeFactors
  let r := s.filter (fun p => ¬ p < 2*j*(2^e+1)+1)
  let u := r.filter (fun p => ¬ p < 2*j*(x+1)+1)
  have hrs : r ⊆ s := Finset.filter_subset _ _
  have hus : u ⊆ s := (Finset.filter_subset _ _).trans hrs
  have hsieve : ∀ p ∈ (repunit j).primeFactors, (fun d : ℕ => d % 40 ∈ ([1,3,9,13,27,31,37,39] : List ℕ) ∧ d.Coprime (Nat.factorial 47)) p := by
    intro p hp
    have hmin := baseSize hf p hp
    exact sieve hj hj2 heq hp (by omega)
  have hn := band hj2 hf hsieve hrs (afterCut _ _) h₁
  have ht := band hj2 hf hsieve hus (afterCut _ _) h₂
  have hlast := tier hX (afterCut _ _) ht (tailBound (afterCut _ _))
  have hmid := tier hE (afterCut _ _) hn hlast
  exact ⟨hv, finish hv (lt_of_lt_of_le (Nat.succ_pos _) hD)
    (tier hD (baseSize hf) (initialCount hj2 hf hc) hmid) hsize⟩

/-- Verify coverage against all prime indices in the original half-open interval. -/
private theorem window (l u b : ℕ) (js : List ℕ)
    (hc : ((List.range' l (u-l)).filter (fun j =>
      if j ≤ 47 then decide (Nat.Prime j) else decide (j.Coprime (Nat.factorial 47)))) = js)
    (hr : ∀ j ∈ js, Nat.Prime j → repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ b) :
    ∀ j, l ≤ j → j < u → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ b := by
  intro j hl hu hj
  apply hr j _ hj
  rw [← hc, List.mem_filter, List.mem_range']
  refine ⟨⟨j-l, by omega, ?_⟩, ?_⟩
  · rw [one_mul]
    omega
  · split
    · exact decide_eq_true hj
    · exact decide_eq_true (hj.coprime_factorial_of_lt (by omega))

private theorem consRow {j b : ℕ} {js : List ℕ}
    (h : Nat.Prime j → repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ b)
    (h' : ∀ i ∈ js, Nat.Prime i → repunit i ≠ 0 ∧ (repunit i).primeFactors.card ≤ b) :
    ∀ i ∈ j :: js, Nat.Prime i → repunit i ≠ 0 ∧ (repunit i).primeFactors.card ≤ b :=
  List.forall_mem_cons.mpr ⟨h,h'⟩

/-- Each pair gives an index and a cap on the number of hits before k = 1024.
The kernel checks those caps and all the numerical product comparisons. -/
private theorem lateRows (h₁ : H1) (h₂ : H2) (b : ℕ) (xs : List (ℕ × ℕ))
    (h : xs.all (fun row =>
        let j := row.1
        let m := row.2
        let e := 10
        let x := 1048576
        let y : ℕ :=
          if j < 420 then 2^24 else
          if j < 660 then 2^(max 20 (j/16-9)) else
          if j < 840 then 2^(j/18-9) else
          if j < 1260 then 2^(j/21-9) else
          if j < 1680 then 2^(j/28-8) else
          (if j < 1770 then 1 else if j < 1840 then 2 else if j < 1900 then 5 else
           if j < 1933 then 11 else if j < 1951 then 15 else if j < 1979 then 25 else 39) * 10^15
        let n := if j < 1680 then 3 else if j < 1800 then 2 else
          if j ∈ ([1871,1877,1901,1913,1979] : List ℕ) then 1 else 0
        let t := if j < 1920 then 3 else 1
        decide (318 ≤ j ∧ j < 1980 ∧ 47 < j ∧ 9 * repunit j + 1 = 10 ^ j ∧ (repunit j).gcd 9 = 1 ∧ repunit j ≠ 0 ∧
          Nat.rec (motive := fun _ => ℕ → ℕ)
            (fun i => 1 - repunit j % (2*j*(i+1)+1))
            (fun z f i => f i + f (i + 2^z)) e 0 ≤ m ∧
          2^e ≤ x ∧ x ≤ y ∧
          repunit j * ((2*j*(y+1)+1)^m * ((2*j*(y+1)+1)^n * ((2*j*(y+1)+1)^t * 1))) <
            (2*j*(y+1)+1)^(b+1) * ((2*j+1)^m * ((2*j*(2^e+1)+1)^n * ((2*j*(x+1)+1)^t * 1))))) = true) :
    ∀ j ∈ xs.map Prod.fst, Nat.Prime j → repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ b := by
  intro j hmem hp
  obtain ⟨⟨a,m⟩, he, rfl⟩ := List.mem_map.mp hmem
  have hw := of_decide_eq_true (List.all_eq_true.mp h (a,m) he)
  exact large a b 10 m 1048576 _ _ _ hw.2.2 hp
    (h₁ a hw.1 hw.2.1 hp) (h₂ a hw.1 hw.2.1 hp)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w12 :
    ∀ j, 12 ≤ j → j < 18 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 7 :=
  window 12 18 7
    [13, 17] (by decide +kernel) (
    consRow (small 13 7 0 0 (by decide +kernel)) (
    consRow (small 17 7 1 0 (by decide +kernel)) (
    by simp)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w18 :
    ∀ j, 18 ≤ j → j < 24 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 8 :=
  window 18 24 8
    [19, 23] (by decide +kernel) (
    consRow (small 19 8 1 0 (by decide +kernel)) (
    consRow (small 23 8 3 0 (by decide +kernel)) (
    by simp)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w24 :
    ∀ j, 24 ≤ j → j < 30 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 10 :=
  window 24 30 10
    [29] (by decide +kernel) (
    consRow (small 29 10 3 0 (by decide +kernel)) (
    by simp))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w30 :
    ∀ j, 30 ≤ j → j < 42 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 13 :=
  window 30 42 13
    [31, 37, 41] (by decide +kernel) (
    consRow (small 31 13 1 0 (by decide +kernel)) (
    consRow (small 37 13 3 0 (by decide +kernel)) (
    consRow (small 41 13 4 2 (by decide +kernel)) (
    by simp))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w42 :
    ∀ j, 42 ≤ j → j < 60 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 14 :=
  window 42 60 14
    [43, 47, 53, 59] (by decide +kernel) (
    consRow (small 43 14 3 1 (by decide +kernel)) (
    consRow (small 47 14 4 0 (by decide +kernel)) (
    consRow (small 53 14 6 1 (by decide +kernel)) (
    consRow (small 59 14 6 0 (by decide +kernel)) (
    by simp)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w60 :
    ∀ j, 60 ≤ j → j < 84 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 20 :=
  window 60 84 20
    [61, 67, 71, 73, 79, 83] (by decide +kernel) (
    consRow (small 61 20 3 1 (by decide +kernel)) (
    consRow (small 67 20 4 0 (by decide +kernel)) (
    consRow (small 71 20 4 0 (by decide +kernel)) (
    consRow (small 73 20 5 0 (by decide +kernel)) (
    consRow (small 79 20 6 2 (by decide +kernel)) (
    consRow (small 83 20 6 0 (by decide +kernel)) (
    by simp)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w84 :
    ∀ j, 84 ≤ j → j < 96 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 21 :=
  window 84 96 21
    [89] (by decide +kernel) (
    consRow (small 89 21 6 0 (by decide +kernel)) (
    by simp))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w96 :
    ∀ j, 96 ≤ j → j < 120 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 22 :=
  window 96 120 22
    [97, 101, 103, 107, 109, 113] (by decide +kernel) (
    consRow (small 97 22 7 0 (by decide +kernel)) (
    consRow (small 101 22 7 0 (by decide +kernel)) (
    consRow (small 103 22 8 1 (by decide +kernel)) (
    consRow (small 107 22 8 1 (by decide +kernel)) (
    consRow (small 109 22 8 0 (by decide +kernel)) (
    consRow (small 113 22 9 1 (by decide +kernel)) (
    by simp)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry167 : Nat.Prime 167 → repunit 167 ≠ 0 ∧ (repunit 167).primeFactors.card ≤ 26 :=
  small 167 26 13 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w120 :
    ∀ j, 120 ≤ j → j < 168 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 26 :=
  window 120 168 26
    [127, 131, 137, 139, 149, 151, 157, 163, 167] (by decide +kernel) (
    consRow (small 127 26 8 1 (by decide +kernel)) (
    consRow (small 131 26 8 0 (by decide +kernel)) (
    consRow (small 137 26 9 1 (by decide +kernel)) (
    consRow (small 139 26 9 0 (by decide +kernel)) (
    consRow (small 149 26 11 1 (by decide +kernel)) (
    consRow (small 151 26 11 1 (by decide +kernel)) (
    consRow (small 157 26 11 0 (by decide +kernel)) (
    consRow (small 163 26 12 0 (by decide +kernel)) (
    consRow entry167 (
    by simp))))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w168 :
    ∀ j, 168 ≤ j → j < 180 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 29 :=
  window 168 180 29
    [173, 179] (by decide +kernel) (
    consRow (small 173 29 11 1 (by decide +kernel)) (
    consRow (small 179 29 12 1 (by decide +kernel)) (
    by simp)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry199 : Nat.Prime 199 → repunit 199 ≠ 0 ∧ (repunit 199).primeFactors.card ≤ 32 :=
  small 199 32 13 3 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w180 :
    ∀ j, 180 ≤ j → j < 210 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 32 :=
  window 180 210 32
    [181, 191, 193, 197, 199] (by decide +kernel) (
    consRow (small 181 32 10 1 (by decide +kernel)) (
    consRow (small 191 32 11 0 (by decide +kernel)) (
    consRow (small 193 32 12 2 (by decide +kernel)) (
    consRow (small 197 32 12 1 (by decide +kernel)) (
    consRow entry199 (
    by simp))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry223 : Nat.Prime 223 → repunit 223 ≠ 0 ∧ (repunit 223).primeFactors.card ≤ 33 :=
  small 223 33 14 1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry227 : Nat.Prime 227 → repunit 227 ≠ 0 ∧ (repunit 227).primeFactors.card ≤ 33 :=
  small 227 33 14 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry229 : Nat.Prime 229 → repunit 229 ≠ 0 ∧ (repunit 229).primeFactors.card ≤ 33 :=
  small 229 33 14 1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry233 : Nat.Prime 233 → repunit 233 ≠ 0 ∧ (repunit 233).primeFactors.card ≤ 33 :=
  small 233 33 15 2 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry239 : Nat.Prime 239 → repunit 239 ≠ 0 ∧ (repunit 239).primeFactors.card ≤ 33 :=
  small 239 33 15 1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w210 :
    ∀ j, 210 ≤ j → j < 240 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 33 :=
  window 210 240 33
    [211, 223, 227, 229, 233, 239] (by decide +kernel) (
    consRow (small 211 33 12 0 (by decide +kernel)) (
    consRow entry223 (
    consRow entry227 (
    consRow entry229 (
    consRow entry233 (
    consRow entry239 (
    by simp)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry241 : Nat.Prime 241 → repunit 241 ≠ 0 ∧ (repunit 241).primeFactors.card ≤ 34 :=
  small 241 34 14 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry251 : Nat.Prime 251 → repunit 251 ≠ 0 ∧ (repunit 251).primeFactors.card ≤ 34 :=
  small 251 34 15 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w240 :
    ∀ j, 240 ≤ j → j < 252 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 34 :=
  window 240 252 34
    [241, 251] (by decide +kernel) (
    consRow entry241 (
    consRow entry251 (
    by simp)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry257 : Nat.Prime 257 → repunit 257 ≠ 0 ∧ (repunit 257).primeFactors.card ≤ 35 :=
  small 257 35 16 1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry263 : Nat.Prime 263 → repunit 263 ≠ 0 ∧ (repunit 263).primeFactors.card ≤ 35 :=
  small 263 35 16 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry269 : Nat.Prime 269 → repunit 269 ≠ 0 ∧ (repunit 269).primeFactors.card ≤ 35 :=
  small 269 35 16 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry271 : Nat.Prime 271 → repunit 271 ≠ 0 ∧ (repunit 271).primeFactors.card ≤ 35 :=
  small 271 35 17 2 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry277 : Nat.Prime 277 → repunit 277 ≠ 0 ∧ (repunit 277).primeFactors.card ≤ 35 :=
  small 277 35 17 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry281 : Nat.Prime 281 → repunit 281 ≠ 0 ∧ (repunit 281).primeFactors.card ≤ 35 :=
  small 281 35 18 1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry283 : Nat.Prime 283 → repunit 283 ≠ 0 ∧ (repunit 283).primeFactors.card ≤ 35 :=
  small 283 35 17 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry293 : Nat.Prime 293 → repunit 293 ≠ 0 ∧ (repunit 293).primeFactors.card ≤ 35 :=
  small 293 35 19 1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w252 :
    ∀ j, 252 ≤ j → j < 300 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 35 :=
  window 252 300 35
    [257, 263, 269, 271, 277, 281, 283, 293] (by decide +kernel) (
    consRow entry257 (
    consRow entry263 (
    consRow entry269 (
    consRow entry271 (
    consRow entry277 (
    consRow entry281 (
    consRow entry283 (
    consRow entry293 (
    by simp)))))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry307 : Nat.Prime 307 → repunit 307 ≠ 0 ∧ (repunit 307).primeFactors.card ≤ 40 :=
  small 307 40 16 1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry311 : Nat.Prime 311 → repunit 311 ≠ 0 ∧ (repunit 311).primeFactors.card ≤ 40 :=
  small 311 40 16 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry313 : Nat.Prime 313 → repunit 313 ≠ 0 ∧ (repunit 313).primeFactors.card ≤ 40 :=
  small 313 40 17 1 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem entry317 : Nat.Prime 317 → repunit 317 ≠ 0 ∧ (repunit 317).primeFactors.card ≤ 40 :=
  small 317 40 17 0 (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w300 (h₁ : H1) (h₂ : H2) :
    ∀ j, 300 ≤ j → j < 360 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 40 :=
  window 300 360 40
    [307, 311, 313, 317, 331, 337, 347, 349, 353, 359] (by decide +kernel) (
    consRow entry307 (
    consRow entry311 (
    consRow entry313 (
    consRow entry317 (
    lateRows h₁ h₂ 40
      [(331,1), (337,1), (347,1), (349,1), (353,0), (359,2)]
      (by decide +kernel))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w360 (h₁ : H1) (h₂ : H2) :
    ∀ j, 360 ≤ j → j < 420 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 44 :=
  window 360 420 44
    [367, 373, 379, 383, 389, 397, 401, 409, 419] (by decide +kernel) (
    lateRows h₁ h₂ 44
      [(367,2), (373,2), (379,0), (383,0), (389,0), (397,0), (401,1), (409,3), (419,2)]
      (by decide +kernel))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w420 (h₁ : H1) (h₂ : H2) :
    ∀ j, 420 ≤ j → j < 630 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 55 :=
  window 420 630 55
    [421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
     541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619] (by decide +kernel) (
    lateRows h₁ h₂ 55
      [(421,2), (431,1), (433,2), (439,0), (443,1), (449,1), (457,0), (461,0), (463,0),
       (467,0), (479,0), (487,1), (491,1), (499,1), (503,1), (509,0), (521,0), (523,0),
       (541,1), (547,1), (557,0), (563,1), (569,1), (571,1), (577,0), (587,0), (593,1),
       (599,1), (601,1), (607,0), (613,0), (617,0), (619,2)]
      (by decide +kernel))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w630 (h₁ : H1) (h₂ : H2) :
    ∀ j, 630 ≤ j → j < 660 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 56 :=
  window 630 660 56
    [631, 641, 643, 647, 653, 659] (by decide +kernel) (
    lateRows h₁ h₂ 56
      [(631,2), (641,2), (643,0), (647,0), (653,2), (659,1)]
      (by decide +kernel))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w660 (h₁ : H1) (h₂ : H2) :
    ∀ j, 660 ≤ j → j < 840 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 63 :=
  window 660 840 63
    [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
     797, 809, 811, 821, 823, 827, 829, 839] (by decide +kernel) (
    lateRows h₁ h₂ 63
      [(661,0), (673,0), (677,1), (683,0), (691,0), (701,1), (709,2), (719,2), (727,0),
       (733,1), (739,1), (743,1), (751,1), (757,2), (761,3), (769,0), (773,0), (787,1),
       (797,2), (809,1), (811,2), (821,0), (823,0), (827,2), (829,0), (839,0)]
      (by decide +kernel))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w840 (h₁ : H1) (h₂ : H2) :
    ∀ j, 840 ≤ j → j < 1260 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 73 :=
  window 840 1260 73
    [853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971,
     977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063,
     1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
     1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259] (by decide +kernel) (
    lateRows h₁ h₂ 73
      [(853,2), (857,0), (859,1), (863,0), (877,0), (881,0), (883,0), (887,0), (907,1),
       (911,0), (919,1), (929,0), (937,1), (941,1), (947,0), (953,1), (967,0), (971,0),
       (977,1), (983,0), (991,0), (997,0), (1009,0), (1013,3), (1019,2), (1021,0),
       (1031,0), (1033,1), (1039,0), (1049,2), (1051,0), (1061,0), (1063,1), (1069,0),
       (1087,0), (1091,1), (1093,2), (1097,0), (1103,0), (1109,1), (1117,0), (1123,1),
       (1129,1), (1151,1), (1153,0), (1163,0), (1171,2), (1181,2), (1187,0), (1193,1),
       (1201,0), (1213,0), (1217,1), (1223,1), (1229,1), (1231,1), (1237,0), (1249,0),
       (1259,0)]
      (by decide +kernel))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w1260 (h₁ : H1) (h₂ : H2) :
    ∀ j, 1260 ≤ j → j < 1680 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 94 :=
  window 1260 1680 94
    [1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
     1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481,
     1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571,
     1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667,
     1669] (by decide +kernel) (
    lateRows h₁ h₂ 94
      [(1277,0), (1279,0), (1283,1), (1289,0), (1291,0), (1297,0), (1301,1), (1303,0),
       (1307,0), (1319,1), (1321,1), (1327,2), (1361,0), (1367,0), (1373,0), (1381,0),
       (1399,0), (1409,0), (1423,1), (1427,0), (1429,1), (1433,2), (1439,2), (1447,0),
       (1451,1), (1453,0), (1459,1), (1471,0), (1481,1), (1483,1), (1487,4), (1489,1),
       (1493,0), (1499,1), (1511,0), (1523,0), (1531,0), (1543,1), (1549,0), (1553,0),
       (1559,3), (1567,2), (1571,0), (1579,0), (1583,1), (1597,0), (1601,1), (1607,0),
       (1609,1), (1613,2), (1619,1), (1621,1), (1627,0), (1637,0), (1657,0), (1663,0),
       (1667,2), (1669,0)]
      (by decide +kernel))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem w1680 (h₁ : H1) (h₂ : H2) :
    ∀ j, 1680 ≤ j → j < 1980 → Nat.Prime j →
    repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ 99 :=
  window 1680 1980 99
    [1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789,
     1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907,
     1913, 1931, 1933, 1949, 1951, 1973, 1979] (by decide +kernel) (
    lateRows h₁ h₂ 99
      [(1693,0), (1697,0), (1699,1), (1709,1), (1721,0), (1723,0), (1733,2), (1741,0),
       (1747,1), (1753,0), (1759,0), (1777,1), (1783,2), (1787,0), (1789,1), (1801,3),
       (1811,1), (1823,0), (1831,0), (1847,1), (1861,1), (1867,1), (1871,0), (1873,0),
       (1877,0), (1879,1), (1889,0), (1901,1), (1907,1), (1913,0), (1931,1), (1933,2),
       (1949,0), (1951,2), (1973,1), (1979,1)]
      (by decide +kernel))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a328899_R1_H1_R2.H1 := by
  intro h₁ h₂ l u b hm j hl hu hj
  have h : repunit j ≠ 0 ∧ (repunit j).primeFactors.card ≤ b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · exact w12 j hl hu hj
    · exact w18 j hl hu hj
    · exact w24 j hl hu hj
    · exact w30 j hl hu hj
    · exact w42 j hl hu hj
    · exact w60 j hl hu hj
    · exact w84 j hl hu hj
    · exact w96 j hl hu hj
    · exact w120 j hl hu hj
    · exact w168 j hl hu hj
    · exact w180 j hl hu hj
    · exact w210 j hl hu hj
    · exact w240 j hl hu hj
    · exact w252 j hl hu hj
    · exact w300 h₁ h₂ j hl hu hj
    · exact w360 h₁ h₂ j hl hu hj
    · exact w420 h₁ h₂ j hl hu hj
    · exact w630 h₁ h₂ j hl hu hj
    · exact w660 h₁ h₂ j hl hu hj
    · exact w840 h₁ h₂ j hl hu hj
    · exact w1260 h₁ h₂ j hl hu hj
    · exact w1680 h₁ h₂ j hl hu hj
  exact of_count h.1 h.2

end OMA.R_oeis_a328899_R1_H1_R2_H1_R1
