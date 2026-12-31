import OMAReductions.R_oeis_a218086_R1

-- Reduction oeis-a218086.R1.H1.R1 of step oeis-a218086.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a218086_R1_H1_R1

open OMA.S_oeis_a218086

/-
A218086 via an explicit prime bound and separation of Lucas-Lehmer zeros

The finite argument through exponent 40576 is unconditional. A divisor count in
the required range forces a Mersenne prime except at index 1. Count primes by
testing divisibility against 202! above 202. Since 202² exceeds 40576, this
suffices for all ranks in the table. For the index sieve, compute the necessary
Lucas-Lehmer residues on six blocks so each kernel check stays small. Then
invert each surviving rank and check its unique prime. The sole large direct
divisibility certificate used in the table is 62743 dividing 2^10457 - 1.

For larger ranks an extra elementary sieve discards p congruent to 3 mod 4
when 2p+1 is prime. For both surviving exponents the Lucas-Lehmer residue must
vanish. H1 and H2 give incompatible bounds on a single real number.

H1 involves only ordinary primes. Compare P. Dusart, arXiv:1002.0442,
Propositions 6.6 and 6.7. The upper estimate here is weaker above 688383.
The finite extension down to 4253 also needs verification in Lean.

H2 is a separate conjectural spacing estimate. It tests all surviving prime
pairs in a window of width 0.6 k / log k, which includes more pairs than the
single exact prime rank. A list of known Mersenne primes is never assumed.
-/

/-- Two explicit bounds for the ordinary k-th prime, counted from 1.
The coefficients leave room to use the same interval at every scale. -/
def H1 : Prop :=
  ∀ k : ℕ, 4252 < k →
    let L := Real.log k
    let v := Real.log L
    let p : ℝ := Nat.nth Nat.Prime (k-1)
    (k : ℝ) * (L + v - 1 + (v - 21/10) / L) ≤ p ∧
      p ≤ (k : ℝ) * (L + v - 1 + (v - 3/2) / L)

/-- Separation of simultaneous Lucas-Lehmer zeros after the elementary
congruence exclusions. The variables are independent, without a prime rank. -/
def H2 : Prop :=
  ∀ k n : ℕ, 4252 < k → 40576 < n → k.Prime → n.Prime →
    (k % 4 = 3 → ¬ (2*k+1).Prime) → (n % 4 = 3 → ¬ (2*n+1).Prime) →
    LucasLehmerTest k → LucasLehmerTest n →
    let L := Real.log k
    let v := Real.log L
    let e := ((n : ℝ) / k - (L + v - 1)) * L - v + 9/5
    3/10 < |e|

lemma divisor_gate {a : ℕ} (ha : 1 < a) (h : a.divisors.card < 3) : a.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨ha, ?_⟩
  intro d hd hda hdiv
  have ne : a ≠ 0 := by omega
  have hs : ({1,d,a} : Finset ℕ) ⊆ a.divisors := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    refine Nat.mem_divisors.mpr ⟨?_,ne⟩
    rcases ht with rfl | rfl | rfl
    · exact one_dvd _
    · exact hdiv
    · exact dvd_refl _
  have he : ({1,d,a} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega),Finset.card_pair hda.ne]
  have := Finset.card_le_card hs
  omega

lemma extract {n : ℕ} (h : IsTerm n) :
    n.Prime ∧ (mersenne n).Prime ∧ (Nat.primeCounting n = 1 ∨ (mersenne n.primeCounting).Prime) := by
  obtain ⟨_,ha,hb,hc⟩ := h
  have hk : 0 < n.primeCounting := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at hb
    simp at hb
  have hn : 1 < n := lt_of_not_ge fun e =>
    hk.ne' (Nat.primeCounting_eq_zero_iff.mpr e)
  have hp := divisor_gate (one_lt_mersenne.mpr hn) ha
  exact ⟨Nat.Prime.of_mersenne hp,hp,or_iff_not_imp_left.mpr fun he =>
    divisor_gate (one_lt_mersenne.mpr (by omega)) hc⟩

lemma recover_prime {n : ℕ} (hn : n.Prime) :
    Nat.nth Nat.Prime (n.primeCounting - 1) = n := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (n+1)-1) = n
  rw [Nat.count_succ,if_pos hn,Nat.add_sub_cancel,Nat.nth_count hn]

lemma index_unique {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : p.primeCounting = q.primeCounting) : p = q := by
  exact (recover_prime hp).symm.trans (he ▸ recover_prime hq)

lemma trial202 (k : ℕ) (hk : k ≤ 202*202) :
    (if k ≤ 202 then decide k.Prime else decide (Nat.gcd k (Nat.factorial 202) = 1)) = true ↔
      k.Prime := by
  split
  · exact decide_eq_true_iff
  rw [decide_eq_true_eq]
  constructor
  · intro hg
    by_contra hn
    have hp := Nat.minFac_prime (by omega : k ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < k) hn
    have hle : k.minFac ≤ 202 := by nlinarith
    exact hp.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd k) (Nat.dvd_factorial hp.pos hle))
  intro hp
  exact (hp.coprime_iff_not_dvd.mpr (by rw [Nat.Prime.dvd_factorial hp]; omega)).gcd_eq_one

lemma count202 (n : ℕ) (hn : n ≤ 40804) :
    n.primeCounting =
      Nat.rec (motive := fun _ => ℕ) 0 (fun k v =>
        v + if (if k ≤ 202 then decide k.Prime else decide (Nat.gcd k (Nat.factorial 202) = 1)) then 1 else 0)
        (n+1) := by
  change Nat.count Nat.Prime (n+1) = _
  have eq (m : ℕ) (hm : m ≤ 40805) :
      Nat.count Nat.Prime m = Nat.rec (motive := fun _ => ℕ) 0 (fun k v =>
        v + if (if k ≤ 202 then decide k.Prime else decide (Nat.gcd k (Nat.factorial 202) = 1)) then 1 else 0) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.count_succ,ih (by omega)]
      simp only [trial202 m (by omega)]
  exact eq _ (by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma index_40576 : Nat.primeCounting 40576 = 4252 := by
  rw [count202 _ (by decide)]
  decide +kernel

lemma large_idx {n : ℕ} (h : 4252 < n.primeCounting) : 40576 < n := by
  by_contra! e
  exact (not_lt_of_ge ((Nat.monotone_primeCounting e).trans_eq index_40576)) h

lemma residue_zero (p : ℕ) (h : 3 ≤ p) (hp : (mersenne p).Prime) :
    (fun p : ℕ => let q : ℕ := 2^p-1; Nat.rec (motive := fun _ => ℕ) 4 (fun _ u => (u^2+q-2)%q) (p-2) % q) p = 0 := by
  let q : ℕ := 2^p-1
  let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 4 (fun _ u => (u^2+q-2)%q)
  have hq : 2 ≤ q := hp.two_le
  have hv (i : ℕ) : (Nat.cast (s i) : ZMod q) = LucasLehmer.sZMod p i := by
    induction i with
    | zero =>
      change (Nat.cast 4 : ZMod q) = _
      simp [LucasLehmer.sZMod]
    | succ i ih =>
      change (Nat.cast ((s i ^ 2 + q - 2) % q) : ZMod q) = _
      rw [ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero,
        Nat.cast_pow,ih,Nat.cast_ofNat,LucasLehmer.sZMod]
  apply Nat.mod_eq_zero_of_dvd
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  change (Nat.cast (s (p-2)) : ZMod q) = 0
  rw [hv]
  exact lucas_lehmer_necessity p h hp

set_option maxRecDepth 50000 in
set_option maxHeartbeats 22000000 in
lemma small_indices (k : ℕ) (hk : k ≤ 4252)
    (h : k = 1 ∨ (mersenne k).Prime) :
    k ∈ ([1,2,3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281,3217] : List ℕ) := by
  rcases h with rfl | h
  · decide
  have hp := Nat.Prime.of_mersenne h
  by_cases he : k = 2
  · subst k
    decide
  have gt : 3 ≤ k := by have := hp.two_le; omega
  let ok := fun p : ℕ =>
    decide (p ∈ ([1,2,3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281,3217] : List ℕ)) ||
    !(if p ≤ 202 then decide p.Prime else decide (Nat.gcd p (Nat.factorial 202) = 1)) ||
    decide ((fun p : ℕ => let q := 2^p-1; Nat.rec (motive := fun _ => ℕ) 4 (fun _ u => (u^2+q-2)%q) (p-2) % q) p ≠ 0)
  have hh : ok k = true := by
    have span : k ∈ List.range' 0 1450 ∨
        k ∈ List.range' 1450 753 ∨
        k ∈ List.range' 2203 597 ∨
        k ∈ List.range' 2800 500 ∨
        k ∈ List.range' 3300 500 ∨
        k ∈ List.range' 3800 453 := by
      have hit (a b : ℕ) (ha : a ≤ k) (hb : k < a + b) : k ∈ List.range' a b := by
        exact List.mem_range'.mpr ⟨k-a,by omega,by omega⟩
      by_cases e : k < 1450
      · exact Or.inl (hit _ _ (by omega) e)
      right
      by_cases e : k < 2203
      · exact Or.inl (hit _ _ (by omega) e)
      right
      by_cases e : k < 2800
      · exact Or.inl (hit _ _ (by omega) e)
      right
      by_cases e : k < 3300
      · exact Or.inl (hit _ _ (by omega) e)
      right
      by_cases e : k < 3800
      · exact Or.inl (hit _ _ (by omega) e)
      right
      exact hit _ _ (by omega) (by omega)
    rcases span with hmem | hmem | hmem | hmem | hmem | hmem <;>
      exact (List.all_eq_true (p := ok)).mp (by unfold ok; decide +kernel) k hmem
  have hk' := (trial202 k (by omega)).mpr hp
  have hz := residue_zero k gt h
  simp only [ok,hk',hz,ne_eq,not_true_eq_false,decide_false,Bool.not_true,
    Bool.or_false,decide_eq_true_eq] at hh
  exact hh

set_option maxRecDepth 180000 in
set_option maxHeartbeats 12000000 in
lemma small_proved (n : ℕ) (hn : n.Prime) (hp : (mersenne n).Prime)
    (hs : n.primeCounting ≤ 4252)
    (hi : n.primeCounting = 1 ∨ (mersenne n.primeCounting).Prime) :
    n ∈ ({2, 3, 5, 17, 127} : Set ℕ) := by
  let pairs : List (ℕ × ℕ) :=
    [(1, 2), (2, 3), (3, 5), (5, 11), (7, 17), (13, 41), (17, 59), (19, 67),
     (31, 127), (61, 283), (89, 461), (107, 587), (127, 709), (521, 3733), (607, 4463), (1279, 10457),
     (2203, 19433), (2281, 20161), (3217, 29641)]
  let trial := fun k : ℕ =>
    if k ≤ 202 then decide k.Prime else decide (Nat.gcd k (Nat.factorial 202) = 1)
  let rank := fun n : ℕ =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun k v =>
        v + if (if k ≤ 202 then decide k.Prime else decide (Nat.gcd k (Nat.factorial 202) = 1)) then 1 else 0)
        (n+1)
  let test := fun x : ℕ × ℕ =>
    decide (x.2 ≤ 40804) && trial x.2 && decide (rank x.2 = x.1) &&
      (decide (x.2 ∈ ([2,3,5,17,127] : List ℕ)) ||
        decide (x.2 = 10457) ||
        decide ((fun p : ℕ => let q := 2^p-1; Nat.rec (motive := fun _ => ℕ) 4 (fun _ u => (u^2+q-2)%q) (p-2) % q) x.2 ≠ 0))
  have check : pairs.all test = true := by
    unfold pairs test trial rank
    decide +kernel
  have mem : n.primeCounting ∈ pairs.map Prod.fst := small_indices _ hs hi
  obtain ⟨⟨k,p⟩,hmem,hk⟩ := List.mem_map.mp mem
  change k = n.primeCounting at hk
  have ht := List.all_eq_true.mp check _ hmem
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hle,ht'⟩,hr⟩,hpass⟩ := ht
  have hpp := (trial202 p hle).mp ht'
  have he : n = p := index_unique hn hpp (hk.symm.trans (hr.symm.trans (count202 p hle).symm))
  subst p
  have hmem' : n ∈ ([2,3,5,17,127] : List ℕ) := by
    by_cases h2 : n = 2
    · simp [h2]
    have ht := hpass.resolve_right fun he => he (residue_zero n (by have := hn.two_le; omega) hp)
    apply ht.resolve_right
    intro e
    subst n
    have hq : 62743 ∣ mersenne 10457 := by decide +kernel
    exact (show 62743 ≠ mersenne 10457 by decide +kernel)
      ((hp.eq_one_or_self_of_dvd _ hq).resolve_left (by decide))
  simpa using hmem'

lemma sg_exclusion {p : ℕ} (hp : 3 < p) (h3 : p % 4 = 3)
    (hm : (mersenne p).Prime) : ¬ (2*p+1).Prime := by
  have hl : 2*p+2 < 2^p := by
    clear h3 hm
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  intro hq
  have inst : Fact (2*p+1).Prime := ⟨hq⟩
  have hq2 : 2*p+1 ≠ 2 := by omega
  obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr (by omega))
  have ha0 : a ≠ 0 := by
    intro e
    rw [e,zero_mul] at ha
    have h := (ZMod.natCast_eq_zero_iff 2 (2*p+1)).mp (by simpa using ha)
    have := Nat.le_of_dvd (by decide) h
    omega
  have hx : (2 : ZMod (2*p+1)) ^ p = 1 := by
    rw [ha, ← pow_two, ← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one ha0
  have hdiv : 2*p+1 ∣ mersenne p := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    unfold mersenne
    rw [Nat.cast_sub (show 1 ≤ 2^p by exact Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hx, sub_self]
  have hlt : 2*p+1 < mersenne p := by
    unfold mersenne
    omega
  exact hlt.ne ((hm.eq_one_or_self_of_dvd _ hdiv).resolve_left (by omega))

lemma estimated_error (hr : H1) (k : ℕ) (hk : 4252 < k) :
    let L := Real.log k
    let v := Real.log L
    let p : ℝ := Nat.nth Nat.Prime (k-1)
    let e := (p / k - (L + v - 1)) * L - v + 9/5
    |e| ≤ 3/10 := by
  have hl := hr k hk
  have hk' : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlog := Real.log_pos hk'
  have hk0 : 0 < (k : ℝ) := by linarith
  dsimp only at hl ⊢
  obtain ⟨ha,hb⟩ := hl
  rw [mul_comm, ← le_div_iff₀ hk0,add_comm, ← le_sub_iff_add_le,div_le_iff₀ hlog] at ha
  rw [mul_comm, ← div_le_iff₀ hk0,add_comm, ← sub_le_iff_le_add,le_div_iff₀ hlog] at hb
  rw [abs_le]
  constructor <;> linarith

theorem main : H1 → H2 → OMA.R_oeis_a218086_R1.H1 := by
  intro hbound hsep n hn
  obtain ⟨hp,hm,hi⟩ := extract hn
  by_cases hs : n.primeCounting ≤ 4252
  · exact small_proved n hp hm hs hi
  have hk := Nat.lt_of_not_ge hs
  have hn' := large_idx hk
  have hm' := hi.resolve_left (by omega)
  have herr := estimated_error hbound n.primeCounting hk
  dsimp only at herr
  rw [recover_prime hp] at herr
  have hs' := hsep _ n hk hn' (Nat.Prime.of_mersenne hm') hp
    (fun hd => sg_exclusion (by omega) hd hm')
    (fun hd => sg_exclusion (by omega) hd hm)
    (lucas_lehmer_necessity _ (by omega) hm')
    (lucas_lehmer_necessity _ (by omega) hm)
  exact False.elim ((not_lt_of_ge herr) hs')

end OMA.R_oeis_a218086_R1_H1_R1
