import OMAStatements.S_do_almost_all_n_fail_the_factorial_inequality_of_erdos_and_h_p_0138

-- Reduction do-almost-all-n-fail-the-factorial-inequality-of-erdos-and-h-p-0138.R1 of Do almost all n fail the factorial inequality of Erdős and Hall (Erdős problem 394)?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_do_almost_all_n_fail_the_factorial_inequality_of_erdos_and_h_p_0138_R1

-- At scale L, retain the prime powers of the factorials with base at
-- most L^4. For fixed span k, W counts levels j whose first successful
-- time s also reaches j+k, with j+k at most L and s+j+k at most 2^L.
-- H1 asks only for unbounded mean counts at arbitrarily large scales.
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ A : ℕ, ∃ L : ℕ, A ≤ L ∧
    let M := (L^4).factorial ^ (2^L)
    let W := fun r : ℕ => Set.ncard {j : ℕ | 1 ≤ j ∧ j+k ≤ L ∧
      ∃ s : ℕ, s+(j+k) ≤ 2^L ∧
        Nat.gcd (s+(j+k)).factorial M ∣ (∏ i ∈ Finset.range s, (r+1+i)) ∧
        ∀ u < s, ¬Nat.gcd (u+j).factorial M ∣ ∏ i ∈ Finset.range u, (r+1+i)}
    A*M ≤ ∑ r ∈ Finset.range M, W r

-- H2 bounds the second moment by a uniform multiple of the squared
-- mean plus a linear term. Its coefficient D may depend on k, allowing
-- for the overlap between ties at nearby levels.
def H2 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ L : ℕ,
    let M := (L^4).factorial ^ (2^L)
    let W := fun r : ℕ => Set.ncard {j : ℕ | 1 ≤ j ∧ j+k ≤ L ∧
      ∃ s : ℕ, s+(j+k) ≤ 2^L ∧
        Nat.gcd (s+(j+k)).factorial M ∣ (∏ i ∈ Finset.range s, (r+1+i)) ∧
        ∀ u < s, ¬Nat.gcd (u+j).factorial M ∣ ∏ i ∈ Finset.range u, (r+1+i)}
    M * (∑ r ∈ Finset.range M, (W r)^2) ≤
      C * (∑ r ∈ Finset.range M, W r)^2 + D*M*(∑ r ∈ Finset.range M, W r)

open OMA.S_do_almost_all_n_fail_the_factorial_inequality_of_erdos_and_h_p_0138
open Nat Filter Finset

-- The factorial first-hit criterion also appears in the problem notes by
-- @perturbedmuffin and @Harry-Jing. See V. Strach, Lower density bounds
-- for the factorial gap question of Erdos and Hall, Section 2.
lemma prefix_prod (a b : ℕ) :
    a.factorial * (∏ i ∈ Finset.range b, (a + 1 + i)) = (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ,
      show a + 1 + b = a + b + 1 by omega, mul_comm]

lemma blocks_iff {a k n s : ℕ} (h : a + k = n + s) :
    n.factorial ∣ (∏ i ∈ range k, (a + 1 + i)) ↔
      a.factorial ∣ (∏ i ∈ range s, (n + 1 + i)) := by
  rw [← Nat.mul_dvd_mul_iff_left (Nat.factorial_pos a), prefix_prod, h,
    mul_comm a.factorial, ← prefix_prod n, Nat.mul_dvd_mul_iff_left (Nat.factorial_pos n)]

-- At level j the starting point for a block of n-j factors is s+j+1.
-- A simultaneous hit of the next level certifies membership in F.
lemma first_hit {n j s : ℕ} (hj : 1 ≤ j) (hn : j + 2 ≤ n)
    (hit : (s + j + 1).factorial ∣ (∏ i ∈ range s, (n + 1 + i)))
    (miss : ∀ u < s, ¬(u + j).factorial ∣ (∏ i ∈ range u, (n + 1 + i))) :
    n ∈ F := by
  let k := n - j
  have hk : k + j = n := by dsimp [k]; omega
  refine ⟨by omega, k, by omega, by omega, ?_⟩
  have hi : t (k - 1) n.factorial ≤ s + j + 1 + 1 := by
    apply Nat.sInf_le
    exact ⟨by omega, (blocks_iff (a := s+j+1) (s := s) (by omega)).2 hit⟩
  have hne : {m : ℕ | 1 ≤ m ∧ n.factorial ∣ ∏ i ∈ range k, (m + i)}.Nonempty := by
    refine ⟨s+j+1, by omega, (blocks_iff (s := s) (by omega)).2 ?_⟩
    exact (Nat.factorial_dvd_factorial (by omega : s+j ≤ s+j+1)).trans hit
  have ht : 1 ≤ t k n.factorial ∧
      n.factorial ∣ ∏ i ∈ range k, (t k n.factorial + i) := Nat.sInf_mem hne
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t k n.factorial ≠ 0)
  rw [ha] at ht ⊢
  have haj : j ≤ a := by
    by_contra! bad
    have hd : n.factorial ∣ (a + k).factorial := by
      rw [← prefix_prod]
      exact dvd_mul_of_dvd_right ht.2 _
    exact (Nat.not_le_of_gt (Nat.factorial_lt_of_lt (by omega : 0 < a + k)
      (by omega : a + k < n))) (Nat.le_of_dvd (Nat.factorial_pos _) hd)
  have hsa : s ≤ a - j := by
    by_contra! h
    apply miss (a-j) h
    rw [Nat.sub_add_cancel haj]
    exact (blocks_iff (a := a) (k := k) (by omega)).1 ht.2
  omega

-- At most L squared different primes occur in the d extra factors.
lemma window_bound {s d L : ℕ} (hs : s + d ≤ 2^L) (hd : d ≤ L) :
    (∏ i ∈ range d, (s + 1 + i)).primeFactors.card ≤ L^2 := by
  let W := ∏ i ∈ range d, (s + 1 + i)
  have hW : 0 < W := Finset.prod_pos (by intros; omega)
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  calc
    2 ^ W.primeFactors.card = ∏ _p ∈ W.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ W.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ W := Nat.le_of_dvd hW (Nat.prod_primeFactors_dvd _)
    _ ≤ ∏ _i ∈ range d, 2^L := by
      exact Finset.prod_le_prod' fun i hi => by have := mem_range.mp hi; omega
    _ ≤ 2^(L^2) := by
      rw [prod_const, card_range, ← pow_mul, sq]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd)

-- When n mod p is at least d, extending the block on its left adds
-- only factors coprime to p. The longer block contains the full factorial.
lemma end_block {n d s p e : ℕ} (hp : Nat.Prime p) (hd : d ≤ n % p)
    (he : p^e ∣ (s+d).factorial) :
    p^e ∣ ∏ i ∈ range s, (n + 1 + i) := by
  have hdn := hd.trans (Nat.mod_le n p)
  have hc : p.Coprime (∏ i ∈ range d, (n-d + 1 + i)) := by
    rw [Nat.coprime_prod_right_iff]
    intro i hi
    rw [hp.coprime_iff_not_dvd]
    intro h
    have hi' := mem_range.mp hi
    have hm : d - (i+1) ≡ n [MOD p] := by
      rw [Nat.modEq_iff_dvd' (by omega)]
      rwa [show n - (d - (i+1)) = n-d+1+i by omega]
    change (d - (i+1)) % p = n % p at hm
    rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt n hp.pos; omega)] at hm
    omega
  apply (hc.pow_left e).dvd_of_dvd_mul_left
  have h := Nat.factorial_dvd_ascFactorial (n-d+1) (s+d)
  rw [Nat.ascFactorial_eq_prod_range, add_comm s d, prod_range_add] at h
  rw [add_comm s d] at he
  simp_rw [show ∀ x : ℕ, n - d + 1 + (d + x) = n + 1 + x from fun x => by omega] at h
  exact he.trans h

-- Only primes in the extra d factors and outside M require a new test.
lemma restore {n M s d : ℕ}
    (small : Nat.gcd (s+d).factorial M ∣ ∏ i ∈ range s, (n + 1 + i))
    (large : ∀ p ∈ (∏ i ∈ range d, (s + 1 + i)).primeFactors,
       ¬p ∣ M → d ≤ n % p)
    (cover : ∀ p e : ℕ, Nat.Prime p → p ∣ M → p^e ∣ (s+d).factorial → p^e ∣ M) :
    (s+d).factorial ∣ ∏ i ∈ range s, (n + 1 + i) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro p e hp he
  by_cases hm : p ∣ M
  · exact (Nat.dvd_gcd he (cover p e hp hm he)).trans small
  by_cases hw : p ∣ ∏ i ∈ range d, (s + 1 + i)
  · exact end_block hp (large p (Nat.mem_primeFactors.mpr
      ⟨hp, hw, ne_of_gt (Finset.prod_pos (by intros; omega))⟩) hm) he
  rw [← prefix_prod] at he
  have h := ((hp.coprime_iff_not_dvd.mpr hw).pow_left e).dvd_of_dvd_mul_right he
  rw [← Nat.ascFactorial_eq_prod_range]
  exact h.trans (Nat.factorial_dvd_ascFactorial _ _)

-- A block of p consecutive lifts hits each residue once. Count the bad
-- ones by their block number and residue, allowing one incomplete block.
lemma veto_count {M p K d : ℕ} (r : ℕ) (hm : p.Coprime M) :
    p * ((range K).filter fun b => (M*b + r) % p < d).card ≤ (K+p)*d := by
  have h : ((range K).filter fun b => (M*b+r)%p < d).card ≤
      ((range (K/p+1)) ×ˢ (range d)).card := by
    apply Finset.card_le_card_of_injOn (fun b => (b/p, (M*b+r)%p))
    · intro b hb
      obtain ⟨hb, hd⟩ := mem_filter.mp hb
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hb).le)), mem_range.mpr hd⟩
    · intro b _ c _ hbc
      have he : M*b + r ≡ M*c + r [MOD p] := congrArg Prod.snd hbc
      have hq : b / p = c / p := congrArg Prod.fst hbc
      have hv : b ≡ c [MOD p] := Nat.ModEq.cancel_left_of_coprime
        hm (Nat.ModEq.add_right_cancel (Nat.ModEq.refl r) he)
      change b%p = c%p at hv
      have hb := Nat.div_add_mod b p
      rw [hq, hv, Nat.div_add_mod] at hb
      exact hb.symm
  rw [card_product, card_range, card_range] at h
  apply (Nat.mul_le_mul_left p h).trans
  rw [← mul_assoc, mul_add, mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_div_le _ _) _)

-- For one selected record, the discarded primes veto at most a 2/L share
-- of its lifts. The choice of record may depend on the entire residue r.
lemma many_lifts {K L M s d : ℕ} (r : ℕ)
    (hL : 1 ≤ L) (hK : 2^L ≤ K) (hs : s+d ≤ 2^L) (hd : d ≤ L)
    (hM : ∀ p : ℕ, Nat.Prime p → p ≤ L^4 → p ∣ M) :
    ∃ U : Finset ℕ, U ⊆ range K ∧ (L - 2)*K ≤ L*U.card ∧
      ∀ b ∈ U, ∀ p ∈ (∏ i ∈ range d, (s+1+i)).primeFactors,
        ¬p ∣ M → d ≤ (M*b+r) % p := by
  let W := ∏ i ∈ range d, (s+1+i)
  let P := W.primeFactors.filter fun p => ¬p ∣ M
  let V := fun p => (range K).filter fun b => (M*b+r)%p < d
  let B := P.biUnion V
  have hp : ∀ p ∈ P, L^4 * (V p).card ≤ (K+K)*L := by
    intro p h
    obtain ⟨hp, hm⟩ := mem_filter.mp h
    obtain ⟨hp, hw, _⟩ := Nat.mem_primeFactors.mp hp
    have hlarge : L^4 ≤ p := le_of_not_ge (fun h => hm (hM _ hp h))
    have hsmall : p ≤ K := by
      apply le_trans _ (hs.trans hK)
      rw [← hp.dvd_factorial, ← prefix_prod]
      exact dvd_mul_of_dvd_right hw _
    exact (Nat.mul_le_mul_right _ hlarge).trans ((veto_count r (hp.coprime_iff_not_dvd.mpr hm)).trans
      (Nat.mul_le_mul (by omega) hd))
  have hB : L^4 * B.card ≤ L^2 * ((K+K)*L) := by
    calc
      _ ≤ L^4 * ∑ p ∈ P, (V p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, L^4 * (V p).card := Finset.mul_sum ..
      _ ≤ ∑ _p ∈ P, (K+K)*L := Finset.sum_le_sum hp
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (window_bound hs hd))
  have hb' : L*B.card ≤ 2*K := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < L^3 by positivity)
    calc
      _ = L^4 * B.card := by ring
      _ ≤ _ := hB
      _ = _ := by ring
  refine ⟨range K \ B, sdiff_subset, ?_, ?_⟩
  · have h := card_sdiff_add_card_inter (range K) B
    rw [card_range] at h
    have hi := card_le_card (inter_subset_right (s₁ := range K) (s₂ := B))
    have hle : K ≤ (range K \ B).card + B.card := by omega
    have := Nat.mul_le_mul_left L hle
    rw [mul_add] at this
    rw [Nat.sub_mul]
    omega
  · intro b hb p hp hm
    obtain ⟨hb, hn⟩ := mem_sdiff.mp hb
    exact le_of_not_gt fun hl => hn (mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨hp, hm⟩, mem_filter.mpr ⟨hb, hl⟩⟩)

-- The small-prime failures at earlier times persist in every lift.
lemma extend_record {M L r j s K k : ℕ} (hL : 1 ≤ L) (hK : 2^L ≤ K)
    (hM : M = (L^4).factorial ^ (2^L))
    (hjl : j+k ≤ L) (hs : s+(j+k) ≤ 2^L)
    (hit : Nat.gcd (s+(j+k)).factorial M ∣ ∏ i ∈ range s, (r+1+i))
    (miss : ∀ u < s, ¬Nat.gcd (u+j).factorial M ∣ ∏ i ∈ range u, (r+1+i)) :
    ∃ U : Finset ℕ, U ⊆ range K ∧ (L-2)*K ≤ L*U.card ∧
      ∀ b ∈ U, (s+(j+k)).factorial ∣ (∏ i ∈ range s, (M*b+r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (M*b+r+1+i) := by
  have base : ∀ p : ℕ, Nat.Prime p → p ≤ L^4 → p ∣ M := by
    intro p hp ph
    rw [hM]
    exact dvd_pow (hp.dvd_factorial.mpr ph) (by positivity)
  have cover : ∀ p e : ℕ, Nat.Prime p → p ∣ M → p^e ∣ (s+(j+k)).factorial → p^e ∣ M := by
    intro p e hp hpm he
    rw [hM] at hpm ⊢
    have hb := hp.dvd_of_dvd_pow hpm
    have hle := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp he
    have hpe : e ≤ 2^L :=
      hle.trans ((Nat.factorization_factorial_le_div_pred hp _).trans
        ((Nat.div_le_self _ _).trans (by omega)))
    exact (Nat.pow_dvd_pow p hpe).trans (pow_dvd_pow_of_dvd hb _)
  obtain ⟨U,hu,hc,hp⟩ := many_lifts (s:=s) (d:=j+k) r hL hK (by omega) hjl base
  refine ⟨U,hu,hc,?_⟩
  intro b hb
  have equiv : ∀ u a : ℕ,
      Nat.gcd a M ∣ (∏ i ∈ range u, (M*b+r+1+i)) ↔
      Nat.gcd a M ∣ (∏ i ∈ range u, (r+1+i)) := by
    intro u a
    have eq : M*b+r ≡ r [MOD M] := Nat.ModEq.modulus_mul_add
    exact (Nat.ModEq.prod fun i _ => (eq.add_right 1).add_right i).dvd_iff
      (Nat.gcd_dvd_right _ _)
  constructor
  · apply restore (M:=M) _ (hp b hb) cover
    exact (equiv s _).mpr hit
  · intro u hu hd
    exact miss u hu ((equiv u _).mp ((Nat.gcd_dvd_left _ M).trans hd))

-- Cauchy-Schwarz gives a positive fraction with W nonzero. Once the mean
-- reaches D this fraction is bounded below independently of the span k.
lemma many_records {M C D : ℕ} {W : ℕ → ℕ}
    (big : D * M ≤ ∑ r ∈ range M, W r)
    (pos : 0 < ∑ r ∈ range M, W r)
    (bound : M * (∑ r ∈ range M, (W r)^2) ≤
      C * (∑ r ∈ range M, W r)^2 + D * M * (∑ r ∈ range M, W r)) :
    M ≤ (C+1) * ((range M).filter fun r => W r ≠ 0).card := by
  let S := (range M).filter fun r => W r ≠ 0
  let u := ∑ r ∈ range M, W r
  let v := ∑ r ∈ range M, (W r)^2
  have hsq : u^2 ≤ S.card * v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => 1) W
    simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] at h
    have hs : ∑ r ∈ S, W r = u := Finset.sum_filter_ne_zero _
    rw [hs] at h
    exact h.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
      (Finset.filter_subset _ _)))
  have hub : M*v ≤ (C+1) * u^2 := by
    refine bound.trans ?_
    change C * u^2 + D*M*u ≤ _
    rw [add_mul, one_mul, sq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right u big) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
  calc
    M * u^2 ≤ M * (S.card * v) := Nat.mul_le_mul_left _ hsq
    _ = S.card * (M*v) := by ring
    _ ≤ S.card * ((C+1)*u^2) := Nat.mul_le_mul_left _ hub
    _ = _ := by ring

-- Use the full factorial period in the lift coordinate to retain a
-- fixed fraction of long ties for the untruncated divisibility tests.
lemma record_grid {K L M C k : ℕ} {A : Finset ℕ} (hm : 0 < M) (hl : 4 ≤ L)
    (hs : A ⊆ range M) (ha : M ≤ C * A.card)
    (hk : K = (2^L).factorial)
    (h : ∀ r ∈ A, ∃ j s : ℕ, 1 ≤ j ∧ s+(j+k) ≤ 2^L ∧
      ∃ U : Finset ℕ, U ⊆ range K ∧ (L-2)*K ≤ L*U.card ∧
      ∀ b ∈ U, (s+(j+k)).factorial ∣ (∏ i ∈ range s, (M*b+r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (M*b+r+1+i)) :
    ∃ T : Finset ℕ, T ⊆ range (M*K) ∧ M*K ≤ 2*C*T.card ∧
      ∀ r ∈ T, ∃ j s : ℕ, 1 ≤ j ∧ (s+(j+k)).factorial ∣ M*K ∧
        (s+(j+k)).factorial ∣ (∏ i ∈ range s, (r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (r+1+i) := by
  classical
  choose! j s hj hsz U hu hc hf using h
  let g : (Σ _ : ℕ, ℕ) → ℕ := fun a => M*a.2+a.1
  refine ⟨(A.sigma U).image g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨r,b⟩,h, rfl⟩ := mem_image.mp hx
    obtain ⟨hr,hb⟩ := mem_sigma.mp h
    have hr' : r < M := mem_range.mp (hs hr)
    have hb' : b < K := mem_range.mp (hu r hr hb)
    apply mem_range.mpr
    change M*b+r < M*K
    exact (Nat.add_lt_add_left hr' _).trans_le
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb')
  · have hi : Set.InjOn g (↑(A.sigma U)) := by
      rintro ⟨r,b⟩ hx ⟨t,c⟩ hy he
      have hr := mem_range.mp (hs (mem_sigma.mp hx).1)
      have ht := mem_range.mp (hs (mem_sigma.mp hy).1)
      change M*b+r = M*c+t at he
      have er := congrArg (fun x => x%M) he
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht] at er
      subst t
      have eq := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he)
      subst c
      rfl
    rw [Finset.card_image_of_injOn hi, Finset.card_sigma]
    have hhalf : A.card*K ≤ 2*∑ r ∈ A, (U r).card := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ _r ∈ A, K := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro r hr
          apply Nat.le_of_mul_le_mul_left _ (show 0 < L by omega)
          calc
            L*K ≤ (2*(L-2))*K := Nat.mul_le_mul_right _ (by omega)
            _ = 2*((L-2)*K) := by ring
            _ ≤ _ := (Nat.mul_le_mul_left 2 (hc r hr)).trans_eq (by ring)
    calc
      _ ≤ C*A.card*K := Nat.mul_le_mul_right _ ha
      _ = C*(A.card*K) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left C hhalf).trans_eq (by ring)
  · intro x hx
    obtain ⟨⟨r,b⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,hb⟩ := mem_sigma.mp h
    exact ⟨j r, s r, hj r hr, dvd_mul_of_dvd_right (hk.symm ▸
      Nat.factorial_dvd_factorial (hsz r hr)) M, hf r hr b hb⟩

-- Shift only at primes dividing a given earlier modulus m.
-- The same multiplier works for every prime power dividing N.
lemma local_shift (m N : ℕ) (hN : 0 < N) :
    ∃ z : ℕ, z ≡ 1 [MOD m] ∧ ∀ p a : ℕ, Nat.Prime p → p^a ∣ N →
      (p ∣ m → z ≡ 1 [MOD p^a]) ∧ (¬p ∣ m → z ≡ 0 [MOD p^a]) := by
  let P := N.primeFactors.filter fun p => ¬p ∣ m
  let v := ∏ p ∈ P, p
  have hc : m.Coprime v := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    exact ((Nat.mem_primeFactors.mp h1).1.coprime_iff_not_dvd.mpr h2).symm
  obtain ⟨z, hz, hz'⟩ := Nat.chineseRemainder (hc.pow N N) 1 0
  refine ⟨z,hz.of_dvd (dvd_pow (dvd_refl m) hN.ne'), ?_⟩
  intro p a hp ha
  have hle : a ≤ N := le_trans (Nat.lt_pow_self hp.one_lt).le (Nat.le_of_dvd hN ha)
  constructor
  · intro h
    exact hz.of_dvd ((Nat.pow_dvd_pow _ hle).trans (pow_dvd_pow_of_dvd h _))
  · intro h
    by_cases he : a = 0
    · simp [he, Nat.ModEq, Nat.mod_one]
    have hv : p ∣ v := Finset.dvd_prod_of_mem (fun p : ℕ => p)
      (show p ∈ P from mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp,(dvd_pow (dvd_refl p) he).trans ha,hN.ne'⟩,h⟩)
    exact hz'.of_dvd ((Nat.pow_dvd_pow _ hle).trans (pow_dvd_pow_of_dvd hv _))

lemma prefix_dvd (r t s : ℕ) :
    (∏ i ∈ range t, (r+1+i)) * (∏ i ∈ range s, (r+t+1+i)) =
      ∏ i ∈ range (t+s), (r+1+i) := by
  rw [Finset.prod_range_add]
  simp_rw [← add_assoc, show r+1+t = r+t+1 by omega]

lemma prime_transfer {x y p a s : ℕ} (e : x ≡ y [MOD p^a])
    (h : p^a ∣ ∏ i ∈ range s, (x+1+i)) :
    p^a ∣ ∏ i ∈ range s, (y+1+i) :=
  ((Nat.ModEq.prod (s:=range s) (fun i _ => (e.add_right 1).add_right i)).dvd_iff
    (dvd_refl _)).mp h

-- For a shift by t at the selected primes, the first t factors can
-- cost at most m*d copies of any such prime outside the exceptional set.
lemma shift_hit {m d r t s f N y : ℕ} (hm : 0 < m) (ht : t < m)
    (good : ∀ p ∈ m.primeFactors, ∀ i < m, ¬p^d ∣ r+1+i)
    (eq : ∀ p a : ℕ, Nat.Prime p → p^a ∣ N →
      (p ∣ m → y ≡ r+t [MOD p^a]) ∧ (¬p ∣ m → y ≡ r [MOD p^a]))
    (hN : f.factorial ∣ N)
    (hit : (f+m^(m*d)).factorial ∣ ∏ i ∈ range s, (r+1+i)) :
    f.factorial ∣ ∏ i ∈ range s, (y+1+i) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp ha
  obtain ⟨e1,e2⟩ := eq p a hp (ha.trans hN)
  by_cases hpm : p ∣ m
  · apply prime_transfer (e1 hpm).symm
    let R := ∏ i ∈ range t, (r+1+i)
    let S := ∏ i ∈ range s, (r+t+1+i)
    have hR : 0 < R := Finset.prod_pos (by intros; omega)
    have hS : 0 < S := Finset.prod_pos (by intros; omega)
    have hr : R.factorization p ≤ m*d := by
      have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩
      unfold R
      rw [Nat.factorization_prod (by intros; omega), Finsupp.finsetSum_apply]
      calc
        _ ≤ ∑ _i ∈ range t, d := by
          apply Finset.sum_le_sum
          intro i hi
          exact le_of_not_ge (fun he => good p hmem i ((mem_range.mp hi).trans ht)
            ((hp.pow_dvd_iff_le_factorization (by omega)).mpr he))
        _ ≤ m*d := by rw [sum_const, smul_eq_mul, card_range]; gcongr
    have hd : p^(m*d) ∣ (m^(m*d)).factorial :=
      Nat.dvd_factorial (pow_pos hp.pos _) (Nat.pow_le_pow_left (Nat.le_of_dvd hm hpm) _)
    have hv : p^(a+m*d) ∣ R*S := by
      rw [pow_add]
      apply ((mul_dvd_mul ha hd).trans (Nat.factorial_mul_factorial_dvd_factorial_add ..)).trans
      apply hit.trans
      change _ ∣ (∏ i ∈ range t, (r+1+i)) * (∏ i ∈ range s, (r+t+1+i))
      rw [prefix_dvd, add_comm t s, Finset.prod_range_add]
      exact dvd_mul_right _ _
    rw [hp.pow_dvd_iff_le_factorization (mul_pos hR hS).ne',
      Nat.factorization_mul hR.ne' hS.ne', Finsupp.add_apply] at hv
    change p^a ∣ S
    rw [hp.pow_dvd_iff_le_factorization hS.ne']
    omega
  · exact prime_transfer (e2 hpm).symm
      (ha.trans ((Nat.factorial_dvd_factorial (Nat.le_add_right _ _)).trans hit))

-- In the absence of a double hit, stepping down one level forces a
-- strictly earlier time. Iterate this observation t+1 times.
lemma descend_record {J : ℕ → ℕ → ℕ → Prop}
    (defJ : ∀ N r k, J N r k ↔ ∃ j s : ℕ, 1 ≤ j ∧ (s+(j+k)).factorial ∣ N ∧
        (s+(j+k)).factorial ∣ (∏ i ∈ range s, (r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (r+1+i))
    {N y s b t : ℕ} (hn : ¬J N y 1) (hb : 1 ≤ b)
    (hN : (s+(b+t)).factorial ∣ N)
    (h : (s+(b+t)).factorial ∣ ∏ i ∈ range s, (y+1+i)) :
    ∃ u : ℕ, u+t ≤ s ∧ (u+b).factorial ∣ ∏ i ∈ range u, (y+1+i) := by
  induction t generalizing s with
  | zero => exact ⟨s, le_rfl, h⟩
  | succ t ih =>
    by_cases hx : ∃ u < s, (u+(b+t)).factorial ∣ ∏ i ∈ range u, (y+1+i)
    · obtain ⟨u,hu,hd⟩ := hx
      obtain ⟨v,hv,hf⟩ := ih (s:=u)
        ((Nat.factorial_dvd_factorial (by omega)).trans hN) hd
      exact ⟨v, by omega, hf⟩
    · exact (hn ((defJ ..).mpr ⟨b+t,s,by omega,hN,h,
        fun u hu hd => hx ⟨u,hu,hd⟩⟩)).elim

-- An adequately long tie before the shift guarantees a double hit
-- afterwards. A putative earlier hit can be pulled back with delay t.
lemma transport {J : ℕ → ℕ → ℕ → Prop}
    (defJ : ∀ N r k, J N r k ↔ ∃ j s : ℕ, 1 ≤ j ∧ (s+(j+k)).factorial ∣ N ∧
        (s+(j+k)).factorial ∣ (∏ i ∈ range s, (r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (r+1+i))
    {m N d k r t z : ℕ} (hm : 0 < m) (ht : t < m)
    (hsize : m^(m*d)+2*m+1 ≤ k)
    (good : ∀ p ∈ m.primeFactors, ∀ i < m, ¬p^d ∣ r+1+i)
    (hz : ∀ p a : ℕ, Nat.Prime p → p^a ∣ N →
      (p ∣ m → z ≡ 1 [MOD p^a]) ∧ (¬p ∣ m → z ≡ 0 [MOD p^a]))
    (jump : J N r k) : J N ((r+t*z)%N) 1 := by
  let y := (r+t*z)%N
  have eq : ∀ p a : ℕ, Nat.Prime p → p^a ∣ N →
      (p ∣ m → y ≡ r+t [MOD p^a]) ∧ (¬p ∣ m → y ≡ r [MOD p^a]) := by
    intro p a hp ha
    have hm' := (Nat.mod_modEq (r+t*z) N).of_dvd ha
    obtain ⟨h1,h2⟩ := hz p a hp ha
    constructor
    · intro hd
      simpa using hm'.trans (((h1 hd).mul_left t).add_left r)
    · intro hd
      simpa using hm'.trans (((h2 hd).mul_left t).add_left r)
  obtain ⟨j,s,hj,hn,hh,he⟩ := (defJ ..).mp jump
  let f := s+((j+t)+(t+1))
  have hN : f.factorial ∣ N := (Nat.factorial_dvd_factorial
      (show f ≤ s+(j+k) by unfold f; omega)).trans hn
  have hy : f.factorial ∣ ∏ i ∈ range s, (y+1+i) :=
    shift_hit hm ht good eq hN
      ((Nat.factorial_dvd_factorial (by unfold f; omega)).trans hh)
  by_contra hno
  obtain ⟨u,hu,hd⟩ := descend_record defJ (y:=y) (b:=j+t) (t:=t+1)
    hno (by omega) hN hy
  apply he (t+u) (by omega)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p a hp ha
  have hb : t+u+j = u+(j+t) := by omega
  rw [hb] at ha
  have hl : p^a ∣ N := ha.trans ((Nat.factorial_dvd_factorial (by omega)).trans hn)
  obtain ⟨e1,e2⟩ := eq p a hp hl
  by_cases hpm : p ∣ m
  · rw [← prefix_dvd]
    exact dvd_mul_of_dvd_right (prime_transfer (e1 hpm) (ha.trans hd)) _
  · rw [add_comm t u, Finset.prod_range_add]
    exact dvd_mul_of_dvd_left (prime_transfer (e2 hpm) (ha.trans hd)) _

-- Exclude residues where one of the first m factors loses too many
-- copies of a prime dividing m. The loss in the total count is bounded.
lemma trim_shifts {m N C d : ℕ} {T : Finset ℕ} (hm : 0 < m)
    (hd : d = 4*C*(m.primeFactors.card*m)+1) (hN : m^d ≤ N)
    (hs : T ⊆ range N) (ht : N ≤ C*T.card) :
    ∃ U : Finset ℕ, U ⊆ T ∧ N ≤ 2*C*U.card ∧
      ∀ r ∈ U, ∀ p ∈ m.primeFactors, ∀ i < m, ¬p^d ∣ r+1+i := by
  let P := m.primeFactors ×ˢ range m
  let V := fun a : ℕ × ℕ =>
    (range N).filter fun b => (1*b+(1+a.2))%(a.1^d) < 1
  let B := P.biUnion V
  have hcnt : ∀ a ∈ P, d*(V a).card ≤ N+N := by
    rintro ⟨p,i⟩ ha
    obtain ⟨hp,hpm,_⟩ := Nat.mem_primeFactors.mp (mem_product.mp ha).1
    have h := veto_count (M:=1) (p:=p^d) (K:=N) (d:=1) (1+i) (Nat.coprime_one_right _)
    rw [mul_one] at h
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le).trans
      (h.trans (Nat.add_le_add_left ((Nat.pow_le_pow_left (Nat.le_of_dvd hm hpm) d).trans hN) _))
  have hb : d*B.card ≤ P.card*(N+N) := by
    calc
      _ ≤ d*(∑ a ∈ P, (V a).card) := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ a ∈ P, d*(V a).card := Finset.mul_sum ..
      _ ≤ ∑ _a ∈ P, (N+N) := Finset.sum_le_sum hcnt
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hh : 2*C*B.card ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < d by omega)
    have hp : 4*C*P.card ≤ d := by
      unfold P
      rw [card_product,card_range]; omega
    calc
      _ = 2*C*(d*B.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
      _ = 4*C*P.card*N := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hp
  refine ⟨T \ B, sdiff_subset, ?_, ?_⟩
  · have h := card_sdiff_add_card_inter T B
    have ht' : T.card ≤ (T \ B).card + B.card := by
      have := card_le_card (inter_subset_right (s₁ := T) (s₂ := B))
      omega
    have hx := Nat.mul_le_mul_left (2*C) ht'
    rw [mul_add, mul_assoc 2 C T.card] at hx
    omega
  · intro r hr p hp i hi he
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hr
    apply h2
    apply mem_biUnion.mpr
    refine ⟨(p,i), mem_product.mpr ⟨hp,mem_range.mpr hi⟩, mem_filter.mpr ⟨hs h1,?_⟩⟩
    change (1*r+(1+i))%(p^d) < 1
    rw [one_mul, ← add_assoc, Nat.mod_eq_zero_of_dvd he]
    decide

lemma translate_to {m N z : ℕ} (hm : 0 < m) (h : m ∣ N)
    (hz : z ≡ 1 [MOD m]) (r a : ℕ) (ha : a < m) :
    ∃ t < m, ((r+t*z)%N)%m = a := by
  let b := a+m-r%m
  have hr := Nat.mod_lt r hm
  have eq : r+b ≡ a [MOD m] := by
    have e := (Nat.mod_modEq r m).symm.add_right b
    rw [show r%m+b=a+m by unfold b; omega] at e
    exact e.trans (show a+m ≡ a [MOD m] from Nat.add_mod_right a m)
  refine ⟨b%m, Nat.mod_lt _ hm, ?_⟩
  have e : b%m*z ≡ b [MOD m] := by
    simpa only [mul_one] using (Nat.mod_modEq b m).mul hz
  rw [Nat.mod_mod_of_dvd _ h, (show (r+b%m*z)%m=a%m from (e.add_left r).trans eq),
    Nat.mod_eq_of_lt ha]

-- Send each good residue into each previously uncovered class. Retaining
-- the shift t makes this map injective. The images cover new classes.
lemma progress_count {m N z C : ℕ} {U S B : Finset ℕ} {P : ℕ → Prop}
    (hm : 0 < m) (hN : 0 < N) (h : m ∣ N)
    (hz : z ≡ 1 [MOD m]) (hs : S ⊆ range m) (hu : U ⊆ range N)
    (ht : N ≤ C * U.card)
    (hb : ∀ y ∈ B, y < N ∧ y%m ∈ S ∧ ¬P y)
    (hp : ∀ r ∈ U, ∀ t < m, P ((r+t*z)%N)) :
    C * (m*B.card) + N*S.card ≤ C * (N*S.card) := by
  classical
  let Z := (range N).filter fun y => y%m ∈ S ∧ P y
  have hmaps : U.card*S.card ≤ Z.card*m := by
    have he : ∀ r a : ℕ, a ∈ S → ∃ t < m, ((r+t*z)%N)%m = a :=
      fun r a ha => translate_to hm h hz r a (mem_range.mp (hs ha))
    choose! T hlt heq using he
    let f := fun x : ℕ × ℕ => ((x.1+T x.1 x.2*z)%N,T x.1 x.2)
    suffices #(U ×ˢ S) ≤ #(Z ×ˢ range m) by simpa using this
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨r,a⟩ hx
      obtain ⟨hr,ha⟩ := mem_product.mp hx
      have ht' := hlt r a ha
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hN),
        (heq r a ha).symm ▸ ha, hp r hr _ ht'⟩, mem_range.mpr ht'⟩
    · rintro ⟨r,a⟩ hx ⟨w,b⟩ hy he
      obtain ⟨hr,ha⟩ := mem_product.mp hx
      obtain ⟨hw,hb'⟩ := mem_product.mp hy
      have e : (r+T r a*z)%N = (w+T w b*z)%N := congrArg Prod.fst he
      have et : T r a = T w b := congrArg Prod.snd he
      have ea : a=b := by rw [← heq r a ha, e, heq w b hb']
      rw [et] at e
      have er := (Nat.ModEq.add_right_cancel (Nat.ModEq.refl (T w b*z))
        (show r+T w b*z ≡ w+T w b*z [MOD N] from e)).eq_of_lt_of_lt
          (mem_range.mp (hu hr)) (mem_range.mp (hu hw))
      exact Prod.ext er ea
  have hle : m*(B.card+Z.card) ≤ N*S.card := by
    have dis : Disjoint B Z := Finset.disjoint_left.mpr fun y hb' hz' =>
      (hb y hb').2.2 (mem_filter.mp hz').2.2
    have hi : (B ∪ Z).card ≤ (range (N/m) ×ˢ S).card := by
      apply Finset.card_le_card_of_injOn fun y => (y/m, y%m)
      · intro y hy
        have hv : y < N ∧ y%m ∈ S := by
          rcases mem_union.mp hy with hy|hy
          · exact ⟨(hb y hy).1,(hb y hy).2.1⟩
          · exact ⟨mem_range.mp (mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩
        exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr
          (by rw [Nat.div_mul_cancel h]; exact hv.1)), hv.2⟩
      · intro y _ w _ h
        have e : y/m=w/m := congrArg Prod.fst h
        have e' : y%m=w%m := congrArg Prod.snd h
        exact (Nat.div_add_mod y m).symm.trans (by rw [e,e',Nat.div_add_mod])
    rw [Finset.card_union_of_disjoint dis, card_product, card_range] at hi
    exact (Nat.mul_le_mul_left m hi).trans_eq (by rw [← mul_assoc,Nat.mul_div_cancel' h])
  calc
    _ ≤ C*(m*B.card) + C*U.card*S.card :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _
    _ = C*(m*B.card+U.card*S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [mul_add] at hle; rw [mul_comm Z.card] at hmaps; omega)

lemma lift_certificate {J : ℕ → ℕ → ℕ → Prop}
    (defJ : ∀ N r k, J N r k ↔ ∃ j s : ℕ, 1 ≤ j ∧ (s+(j+k)).factorial ∣ N ∧
        (s+(j+k)).factorial ∣ (∏ i ∈ range s, (r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (r+1+i))
    {m N y : ℕ} (hm : m ∣ N) (h : J m (y%m) 1) : J N y 1 := by
  obtain ⟨j,s,hj,hd,hh,he⟩ := (defJ ..).mp h
  have eq : ∀ u, (∏ i ∈ range u, (y%m+1+i)) ≡ (∏ i ∈ range u, (y+1+i)) [MOD m] :=
    fun u => Nat.ModEq.prod fun i _ => ((Nat.mod_modEq y m).add_right 1).add_right i
  refine (defJ ..).mpr ⟨j,s,hj,hd.trans hm,((eq s).dvd_iff hd).mp hh,?_⟩
  intro u hu hu'
  exact he u hu (((eq u).dvd_iff ((Nat.factorial_dvd_factorial (by omega)).trans hd)).mpr hu')

-- The span can depend on m. The proportion recovered must be uniform.
lemma contraction {J : ℕ → ℕ → ℕ → Prop}
    (defJ : ∀ N r k, J N r k ↔ ∃ j s : ℕ, 1 ≤ j ∧ (s+(j+k)).factorial ∣ N ∧
        (s+(j+k)).factorial ∣ (∏ i ∈ range s, (r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (r+1+i)) {C : ℕ}
    (tall : ∀ k E : ℕ, 1 ≤ k → 0 < E → ∃ N : ℕ, E ∣ N ∧ 0 < N ∧
      ∃ T : Finset ℕ, T ⊆ range N ∧ N ≤ C*T.card ∧ ∀ r ∈ T, J N r k)
    (bad : ℕ → Finset ℕ)
    (hbad : ∀ m r, r ∈ bad m ↔ r < m ∧ ¬J m r 1) (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, 0 < N ∧
      (2*C)*(m*(bad N).card)+N*(bad m).card ≤ (2*C)*(N*(bad m).card) := by
  let d := 4*C*(m.primeFactors.card*m)+1
  let k := m^(m*d)+2*m+1
  obtain ⟨N,he,hN,T,hs,ht,hj⟩ := tall k (m*m^d) (by unfold k; omega) (by positivity)
  have hmN : m ∣ N := (dvd_mul_right m _).trans he
  have hsz := Nat.le_of_dvd hN ((dvd_mul_left (m^d) m).trans he)
  obtain ⟨U,hu,hh,good⟩ := trim_shifts hm rfl hsz hs ht
  obtain ⟨z,hz,ez⟩ := local_shift m N hN
  refine ⟨N,hN,progress_count (P:=fun y => J N y 1) hm hN hmN hz
    (fun a ha => mem_range.mpr (((hbad m a).mp ha).1)) (hu.trans hs) hh ?_ ?_⟩
  · intro y hy
    obtain ⟨hy',hn⟩ := (hbad N y).mp hy
    exact ⟨hy', (hbad ..).mpr ⟨Nat.mod_lt _ hm,fun hb => hn (lift_certificate defJ hmN hb)⟩,hn⟩
  · intro r hr t ht'
    exact transport defJ hm ht' (le_refl k) (good r hr) ez (hj r (hu hr))

-- Iterate with integer inequalities to make the uncovered portion small.
lemma iterate_bound {D : ℕ} (hD : 0 < D) (bad : ℕ → Finset ℕ)
    (base : (bad 1).card ≤ 1)
    (step : ∀ m : ℕ, 0 < m → ∃ N : ℕ, 0 < N ∧
      D*(m*(bad N).card)+N*(bad m).card ≤ D*(N*(bad m).card)) (q : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (q+D)*(bad m).card ≤ D*m := by
  induction q with
  | zero => exact ⟨1,by decide,by rw [zero_add]; exact Nat.mul_le_mul_left _ base⟩
  | succ q ih =>
    obtain ⟨m,hm,hi⟩ := ih
    obtain ⟨N,hN,hs⟩ := step m hm
    refine ⟨N,hN,?_⟩
    have hx : m*(bad N).card ≤ N*(bad m).card :=
      Nat.le_of_mul_le_mul_left (by omega : D*(m*(bad N).card) ≤ D*(N*(bad m).card)) hD
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D*m by positivity)
    calc
      _ = (q+D)*(D*(m*(bad N).card)) + D*(m*(bad N).card) := by ring
      _ ≤ (q+D)*(D*(m*(bad N).card)) + (q+D)*(N*(bad m).card) :=
        Nat.add_le_add_left (Nat.mul_le_mul (by omega) hx) _
      _ = (q+D)*(D*(m*(bad N).card)+N*(bad m).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hs
      _ = D*N*((q+D)*(bad m).card) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left (D*N) hi).trans_eq (by ring)

-- Skip the first two periods so that the certified level is in range.
lemma covered_blocks {J : ℕ → ℕ → ℕ → Prop}
    (defJ : ∀ N r k, J N r k ↔ ∃ j s : ℕ, 1 ≤ j ∧ (s+(j+k)).factorial ∣ N ∧
        (s+(j+k)).factorial ∣ (∏ i ∈ range s, (r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (r+1+i))
    {m K N : ℕ} {A : Finset ℕ} (hm : 0 < m) (hN : m*(K+2) ≤ N)
    (hA : ∀ r ∈ A, r < m ∧ J m r 1) :
    A.card*K ≤ (F ∩ Set.Icc 1 N).ncard := by
  let g := fun a : ℕ × ℕ => m*(a.2+2)+a.1
  rw [← card_range K, ← card_product, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn g
  · rintro ⟨r,b⟩ hb
    obtain ⟨hr,hb⟩ := mem_product.mp hb
    obtain ⟨hr',hj⟩ := hA r hr
    have hb' : b < K := mem_range.mp hb
    have hmod : (g (r,b))%m = r := (Nat.mul_add_mod m (b+2) r).trans (Nat.mod_eq_of_lt hr')
    have hmem : J m (g (r,b)%m) 1 := hmod.symm ▸ hj
    obtain ⟨j,s,hj,hd,hh,he⟩ := (defJ ..).mp (lift_certificate defJ (dvd_refl m) hmem)
    have hlow : j+2 ≤ g (r,b) := by
      have hi := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hm hd)
      have hlo := Nat.mul_le_mul_left m (show 2 ≤ b+2 by omega)
      change j+2 ≤ m*(b+2)+r
      omega
    refine ⟨first_hit hj hlow hh he, by omega, ?_⟩
    change m*(b+2)+r ≤ N
    calc
      _ ≤ m*(b+2)+m := Nat.add_le_add_left hr'.le _
      _ = m*(b+2+1) := by ring
      _ ≤ _ := le_trans (Nat.mul_le_mul_left m (by omega)) hN
  · rintro ⟨r,b⟩ hx ⟨t,c⟩ hy he
    have hr := (hA r (mem_product.mp hx).1).1
    have ht := (hA t (mem_product.mp hy).1).1
    change m*(b+2)+r = m*(c+2)+t at he
    have er := congrArg (fun x => x%m) he
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht] at er
    subst t
    have eq := Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he)
    exact Prod.ext rfl (Nat.add_right_cancel eq)

-- The initial two periods and the final incomplete one cost at most 3m.
lemma real_density {J : ℕ → ℕ → ℕ → Prop}
    (defJ : ∀ N r k, J N r k ↔ ∃ j s : ℕ, 1 ≤ j ∧ (s+(j+k)).factorial ∣ N ∧
        (s+(j+k)).factorial ∣ (∏ i ∈ range s, (r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (r+1+i)) {D : ℕ} (hD : 0 < D)
    (bad : ℕ → Finset ℕ)
    (hbad : ∀ m r, r ∈ bad m ↔ r < m ∧ ¬J m r 1)
    (approx : ∀ q : ℕ, ∃ m : ℕ, 0 < m ∧ (q+D)*(bad m).card ≤ D*m) :
    Tendsto (fun x : ℝ => ((F ∩ Set.Icc 1 ⌊x⌋₊).ncard : ℝ) / x) atTop (nhds 1) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (((D:ℝ)+1)/ε)
  have hq' : (D:ℝ)+1 < (↑(q+D:ℕ):ℝ)*ε := by
    push_cast
    have := (div_lt_iff₀ hε).mp hq
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) hε.le]
  obtain ⟨m,hm,hb⟩ := approx q
  let A := (range m) \ bad m
  have hA : ∀ r ∈ A, r < m ∧ J m r 1 := by
    intro r hr
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hr
    exact ⟨mem_range.mp h1, Classical.byContradiction fun hn =>
      h2 ((hbad ..).mpr ⟨mem_range.mp h1,hn⟩)⟩
  have ha : A.card+(bad m).card=m := by
    rw [show A=(range m) \ bad m from rfl,
      card_sdiff_add_card_eq_card (by
        intro r hr; exact mem_range.mpr ((hbad ..).mp hr).1),card_range]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  let R := (↑(q+D:ℕ):ℝ)
  have hr : 1 ≤ R := by unfold R; exact_mod_cast (by omega : 1 ≤ q+D)
  filter_upwards [eventually_ge_atTop (3*(m:ℝ)*R)] with x hx
  have hx' : 3*(m:ℝ) ≤ x := by nlinarith
  have xp : 0 < x := by linarith
  let K := ⌊x / m⌋₊ - 2
  have hfl : K+2 = ⌊x / m⌋₊ :=
    Nat.sub_add_cancel (Nat.le_floor ((le_div_iff₀ hm').mpr (by norm_num; linarith)))
  have hc : (m:ℝ)*(K+2) ≤ x := by
    rw [mul_comm]
    apply (le_div_iff₀ hm').mp
    have hf := Nat.floor_le (div_nonneg xp.le hm'.le)
    rw [← hfl] at hf
    push_cast at hf
    exact hf
  have ht : x < (m:ℝ)*(K+3) := by
    have hf := Nat.lt_floor_add_one (x/m)
    rw [← hfl] at hf
    push_cast at hf
    rw [mul_comm]
    apply (div_lt_iff₀ hm').mp
    linarith
  let Y := (F ∩ Set.Icc 1 ⌊x⌋₊).ncard
  have hy : A.card*K ≤ Y := covered_blocks defJ hm (Nat.le_floor (by push_cast; exact hc)) hA
  have hy' : (Y:ℝ) ≤ x := by
    have hh : Y ≤ ⌊x⌋₊ := by
      apply (Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc _ _)).trans
      rw [Set.ncard_Icc_nat]; omega
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le xp.le)
  have hdiff : x-(Y:ℝ) ≤ (↑(bad m).card:ℝ)*K + 3*m := by
    have ha' : (↑A.card:ℝ)+(bad m).card=m := by exact_mod_cast ha
    have hv : (↑A.card:ℝ)*K ≤ Y := by exact_mod_cast hy
    nlinarith [congrArg (fun z : ℝ => z*K) ha']
  have hcost : R*(x-Y) ≤ ((D:ℝ)+1)*x := by
    have hfirst : R*(bad m).card ≤ (D:ℝ)*m := by unfold R; exact_mod_cast hb
    have hkm : (m:ℝ)*K ≤ x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hdiff (by linarith : 0 ≤ R),
      mul_le_mul_of_nonneg_right hfirst (Nat.cast_nonneg (α:=ℝ) K),
      mul_le_mul_of_nonneg_left hkm (Nat.cast_nonneg (α:=ℝ) D)]
  have hfinal : x-(Y:ℝ) < ε*x := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ R)
    exact hcost.trans_lt ((mul_lt_mul_of_pos_right hq' xp).trans_eq (mul_assoc _ _ _))
  change dist ((Y:ℝ)/x) 1 < ε
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ xp).mpr (by simpa using hy')))]
  linarith [(lt_div_iff₀ xp).mpr (by linarith : (1-ε)*x < (Y:ℝ))]

theorem main : H1 → H2 → type_of% @OMA.S_do_almost_all_n_fail_the_factorial_inequality_of_erdos_and_h_p_0138.main := by
  intro h1 h2
  classical
  let J := fun N r k : ℕ => ∃ j s : ℕ, 1 ≤ j ∧ (s+(j+k)).factorial ∣ N ∧
        (s+(j+k)).factorial ∣ (∏ i ∈ range s, (r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (r+1+i)
  have defJ : ∀ N r k, J N r k ↔ ∃ j s : ℕ, 1 ≤ j ∧ (s+(j+k)).factorial ∣ N ∧
        (s+(j+k)).factorial ∣ (∏ i ∈ range s, (r+1+i)) ∧
        ∀ u < s, ¬(u+j).factorial ∣ ∏ i ∈ range u, (r+1+i) := fun _ _ _ => Iff.rfl
  let bad := fun m => (range m).filter fun r => ¬ J m r 1
  have hbad : ∀ m r, r ∈ bad m ↔ r < m ∧ ¬J m r 1 := by
    intro m r
    simp only [bad, mem_filter, mem_range]
  obtain ⟨C, hC⟩ := h2
  have tall : ∀ k E : ℕ, 1 ≤ k → 0 < E → ∃ N : ℕ, E ∣ N ∧ 0 < N ∧
      ∃ T : Finset ℕ, T ⊆ range N ∧ N ≤ 2*(C+1)*T.card ∧ ∀ r ∈ T, J N r k := by
    intro k E hk hE
    obtain ⟨D,hD⟩ := hC k hk
    obtain ⟨L,hL,hl⟩ := h1 k hk (D+E+4)
    let M := (L^4).factorial ^ (2^L)
    let W := fun r : ℕ => Set.ncard {j : ℕ | 1 ≤ j ∧ j+k ≤ L ∧
      ∃ s : ℕ, s+(j+k) ≤ 2^L ∧
        Nat.gcd (s+(j+k)).factorial M ∣ (∏ i ∈ Finset.range s, (r+1+i)) ∧
        ∀ u < s, ¬Nat.gcd (u+j).factorial M ∣ ∏ i ∈ Finset.range u, (r+1+i)}
    let K := (2^L).factorial
    have hM : 0 < M := pow_pos (Nat.factorial_pos _) _
    have hK : 0 < K := Nat.factorial_pos _
    have hbig : (D+E+4)*M ≤ ∑ r ∈ range M, W r := hl
    have hpos : 0 < ∑ r ∈ range M, W r := lt_of_lt_of_le (by positivity) hbig
    have ha := many_records (C:=C) (D:=D) (M:=M) (W:=W)
      ((Nat.mul_le_mul_right _ (by omega)).trans hbig) hpos (hD L)
    have he : E ∣ K := Nat.dvd_factorial hE (le_trans (by omega) Nat.lt_two_pow_self.le)
    refine ⟨M*K,dvd_mul_of_dvd_right he _,mul_pos hM hK,?_⟩
    apply record_grid (L:=L) hM (by omega) (filter_subset _ _) ha rfl
    intro r hr
    have hw : W r ≠ 0 := (mem_filter.mp hr).2
    obtain ⟨j,hj,hjl,s,hs,hit,miss⟩ := Set.nonempty_of_ncard_ne_zero hw
    exact ⟨j,s,hj,hs,extend_record (by omega) (Nat.self_le_factorial _) rfl hjl hs hit miss⟩
  have base : (bad 1).card ≤ 1 := (card_filter_le _ _).trans (by rw [card_range])
  have hcontr := contraction defJ tall bad hbad
  have hpos : 0 < 2*(2*(C+1)) := by positivity
  exact real_density defJ hpos bad hbad (iterate_bound hpos bad base hcontr)

end OMA.R_do_almost_all_n_fail_the_factorial_inequality_of_erdos_and_h_p_0138_R1
