import OMAReductions.R_oeis_a387231_c2_R2

-- Reduction of oeis-a387231-c2.R2.H1
-- Credit: @soyo-seoul

/-!
# Prime-product maxima via three estimates on unused values

The source is OEIS A387231. We use the corrected permutation statement.
The three estimates concern local choices in the full sequence. They
require no prime distribution input. The key point is parity. On the
odd-to-odd sharing step the change is a multiple of twice a common
prime. A bound slightly above the square-root threshold still works:
all surviving products lie in a narrow band, counted below by weighting
one term of the binomial expansion of (1+64)^n.
-/

namespace OMA.R_oeis_a387231_c2_R2_H1_R1
open OMA.S_oeis_a387231_c2
open scoped Classical

-- The parent uses private lemmas. Reproduce the greedy rule with its credits.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404618 (@Tina-Sprant)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcd7669c698799b3fae55970032d646c411dced8/reductions/oeis-a387231.R1.lean#L16-L388 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b4bfc064012b0097e22e7390525fa41a6e6d46d/reductions/oeis-a387231.R1.H1.R2.lean#L33-L246 (via LTS Wiki)
-- Sequence lemmas adapted from the cited reductions.
private theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

private theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih]

private theorem getD_one_cons (x : ℕ) (l : List ℕ) :
    (x :: l).getD 1 0 = l.headD 0 := by
  cases l <;> rfl

private theorem first_in_reverse (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons, List.getD_append _ _ _ _ (by simp [length_terms])]
      exact ih

private theorem head_in_reverse {k i : ℕ} (hi : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = (terms i).headD 0 := by
  induction k with
  | zero =>
      have he : i = 0 := by omega
      subst i
      rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons]
      by_cases h : i ≤ k
      · rw [List.getD_append _ _ _ _ (by simp only [List.length_reverse, length_terms]; omega)]
        exact ih h
      · have he : i = k + 1 := by omega
        subst i
        rw [List.getD_append_right _ _ _ _ (by simp [length_terms]), List.length_reverse,
          length_terms, show k + 1 + 1 = k + 2 by omega, Nat.sub_self]
        rfl

private theorem a_one : a 1 = 1 := by
  change (terms 1).reverse.getD 0 0 = 1
  exact first_in_reverse 1

private theorem a_head (k : ℕ) : a (k + 2) = (terms k).headD 0 := by
  unfold a
  rw [if_neg (by omega : k + 2 ≠ 0), show k + 2 - 1 = k + 1 by omega]
  exact head_in_reverse (by omega)

private theorem a_next (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [show k + 3 = (k + 1) + 2 by omega, a_head (k + 1), terms_succ k]
  rfl

private theorem second_at (k : ℕ) : (terms k).getD 1 0 = a (k + 1) := by
  cases k with
  | zero => exact a_one.symm
  | succ k =>
      rw [terms_succ, getD_one_cons]
      exact (a_head k).symm

private theorem head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k with
  | zero => simp [terms]
  | succ k =>
      change next (terms k) ∈ next (terms k) :: terms k
      simp

private theorem mem_terms (k m : ℕ) :
    m ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = m := by
  induction k with
  | zero =>
      change m ∈ [2, 1] ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ a i = m
      constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨2, by decide, by decide, a_head 0⟩
        · exact ⟨1, by decide, by decide, a_one⟩
      · rintro ⟨i, hi, hi', rfl⟩
        obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        · simp [a_one]
        · rw [a_head 0]
          decide
  | succ k ih =>
      rw [terms_succ, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, hik, he⟩)
        · exact ⟨k + 3, by omega, by omega, a_next k⟩
        · exact ⟨i, hi, by omega, he⟩
      · rintro ⟨i, hi, hik, he⟩
        by_cases h : i ≤ k + 2
        · exact Or.inr ⟨i, hi, h, he⟩
        · have h' : i = k + 3 := by omega
          rw [h', a_next] at he
          exact Or.inl he.symm

private theorem sharing_dvd {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hypos : 0 < y) : 1 < Nat.gcd x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hypos) (Nat.dvd_gcd hx hy))

private theorem next_spec (l : List ℕ) (hx : 1 < l.headD 0)
    (hdiff : l.headD 0 ≠ l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧
      ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd (next l) (l.headD 0)) ∨
        (l.headD 0 < l.getD 1 0 ∧ Nat.gcd (next l) (l.headD 0) = 1)) := by
  obtain ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {m : ℕ | m ∈ l}) (by simp))
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ l ∧
    ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd m (l.headD 0)) ∨
      (l.headD 0 < l.getD 1 0 ∧ Nat.gcd m (l.headD 0) = 1))}
  change sInf candidates ∈ candidates
  apply Nat.sInf_mem
  rcases lt_or_gt_of_ne hdiff with h | h
  · obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (max B (l.headD 0) + 1)
    refine ⟨q, hq.pos, ?_, Or.inr ⟨h, ?_⟩⟩
    · intro hmem
      have hl := hB hmem
      change q ≤ B at hl
      have := le_max_left B (l.headD 0)
      omega
    · apply hq.coprime_iff_not_dvd.mpr
      apply Nat.not_dvd_of_pos_of_lt (by omega)
      have := le_max_right B (l.headD 0)
      omega
  · let v := l.headD 0 * (B + 1)
    have hle : B + 1 ≤ v := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨v, by omega, ?_, Or.inl ⟨h, sharing_dvd hx (dvd_mul_right _ _) dvd_rfl (by omega)⟩⟩
    intro hm
    have hh := hB hm
    change v ≤ B at hh
    omega

private theorem history (k : ℕ) : 1 ∈ terms k ∧ 1 < (terms k).headD 0 ∧
    (terms k).headD 0 ≠ (terms k).getD 1 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hs := next_spec (terms k) ih.2.1 ih.2.2
      rw [terms_succ]
      refine ⟨List.mem_cons_of_mem _ ih.1, ?_, ?_⟩
      · change 1 < next (terms k)
        have hnot : next (terms k) ≠ 1 := fun he => hs.2.1 (he.symm ▸ ih.1)
        omega
      · rw [getD_one_cons]
        change next (terms k) ≠ (terms k).headD 0
        intro he
        apply hs.2.1
        rw [he]
        exact head_mem k

/-- At each index after the two seeds, the term is the least unused positive admissible value. -/
private theorem step {n : ℕ} (hn : 3 ≤ n) :
    (∀ i, 1 ≤ i → i < n → a i ≠ a n) ∧
    ((a (n - 2) < a (n - 1) ∧ 1 < Nat.gcd (a n) (a (n - 1))) ∨
      (a (n - 1) < a (n - 2) ∧ Nat.gcd (a n) (a (n - 1)) = 1)) ∧
    (∀ m, 0 < m → (∀ i, 1 ≤ i → i < n → a i ≠ m) →
      ((a (n - 2) < a (n - 1) ∧ 1 < Nat.gcd m (a (n - 1))) ∨
        (a (n - 1) < a (n - 2) ∧ Nat.gcd m (a (n - 1)) = 1)) → a n ≤ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
    a_next k, a_head k, ← second_at k]
  have hs := next_spec (terms k) (history k).2.1 (history k).2.2
  refine ⟨?_, hs.2.2, ?_⟩
  · intro i hi hlt h
    exact hs.2.1 ((mem_terms k _).mpr ⟨i, hi, by omega, h⟩)
  · intro m hm fresh eligible
    unfold next
    apply Nat.sInf_le
    refine ⟨hm, ?_, eligible⟩
    intro h
    obtain ⟨i, hi, hlt, he⟩ := (mem_terms k _).mp h
    exact fresh i hi (by omega) he

private theorem a_large {n : ℕ} (hn : 2 ≤ n) : 1 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [a_head]
  exact (history k).2.1

private theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  by_cases h : n = 1
  · rw [h, a_one]
    decide
  · exact lt_trans zero_lt_one (a_large (by omega : 2 ≤ n))

private theorem a_injective : Function.Injective a := by
  have hlt : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij he
    by_cases hi : i = 0
    · have hp := a_pos (show 1 ≤ j by omega)
      rw [hi] at he
      change 0 = a j at he
      omega
    by_cases hj : 3 ≤ j
    · exact (step hj).1 i (by omega) hij he
    · have h1 : i = 1 := by omega
      have ha := a_large (by omega : 2 ≤ j)
      rw [h1, a_one] at he
      omega
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (hlt i j h he).elim
  · exact h
  · exact (hlt j i h he.symm).elim

private theorem common_prime {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  let p := (Nat.gcd x y).minFac
  have hp := Nat.minFac_dvd (Nat.gcd x y)
  exact ⟨p, Nat.minFac_prime (by omega), hp.trans (Nat.gcd_dvd_left _ _),
    hp.trans (Nat.gcd_dvd_right _ _)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b4bfc064012b0097e22e7390525fa41a6e6d46d/reductions/oeis-a387231.R1.H1.R2.lean#L407-L424 (via LTS Wiki)
private theorem arrive {i : ℕ} (hi : 2 ≤ i) :
    a (i-1) < a i ∨ a i < a (i-1) := by
  have h : a (i-1) ≠ a i := fun e => by have := a_injective e; omega
  omega

private theorem leave {i : ℕ} (hi : 2 ≤ i) :
    (a (i-1) < a i ∧ 1 < Nat.gcd (a (i+1)) (a i)) ∨
    (a i < a (i-1) ∧ Nat.gcd (a (i+1)) (a i) = 1) := by
  have h := (step (show 3 ≤ i+1 by omega)).2.1
  rwa [show i+1-2 = i-1 by omega, show i+1-1 = i by omega] at h

private theorem greedy {i v : ℕ} (hi : 2 ≤ i) (hv : 0 < v)
    (fresh : ∀ j, 1 ≤ j → j ≤ i → a j ≠ v)
    (ok : (a (i-1) < a i ∧ 1 < Nat.gcd v (a i)) ∨
      (a i < a (i-1) ∧ Nat.gcd v (a i) = 1)) : a (i+1) ≤ v := by
  have h := (step (show 3 ≤ i+1 by omega)).2.2 v hv (fun j hj hji => fresh j hj (by omega))
  rw [show i+1-2 = i-1 by omega, show i+1-1 = i by omega] at h
  exact h ok

-- The k-th term in (1+64)^n, with powers of two kept integral.
private theorem small_choose (n k : ℕ) (hk : k ≤ n) :
    n.choose k ≤ 2 ^ (6*k + (n/32+1)) := by
  have hterm : 64^(n-k) * n.choose k ≤ (1+64:ℕ)^n := by
    rw [add_pow]
    have h := Finset.single_le_sum (f:=fun i : ℕ =>
      (1:ℕ)^i * 64^(n-i) * (n.choose i : ℕ)) (s:=Finset.range (n+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    simpa using h
  have base : (65:ℕ)^32 ≤ 2 * 64^32 := by decide
  let t := n/32+1
  have hnt : n ≤ 32*t := by unfold t; omega
  have hb : 65^n ≤ 2^t * 64^n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 64^(32*t-n) by positivity)
    calc
      _ ≤ 65^n * 65^(32*t-n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = (65^32)^t := by rw [← pow_add, Nat.add_sub_of_le hnt, pow_mul]
      _ ≤ (2 * 64^32)^t := Nat.pow_le_pow_left base _
      _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hnt]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64^(n-k) by positivity)
  refine (hterm.trans hb).trans (le_of_eq ?_)
  change 2^t * 64^n = 64^(n-k) * 2^(6*k+t)
  rw [pow_add 2 (6*k) t, pow_mul, show (2:ℕ)^6 = 64 by decide, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hk, mul_comm]

/-- An elementary upper bound for any subset of the primes in (p/2,51p/100]. -/
private theorem band_count {p : ℕ} (hp : 128 ≤ p) (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ p < 2*q ∧ 100*q ≤ 51*p) :
    4 * (Nat.log 2 p + 1) * s.card < p := by
  let n := 51*p/100
  let k := n - p/2
  let L := Nat.log 2 p
  have hl : 7 ≤ L := (show 7 ≤ Nat.log 2 128 by decide).trans (Nat.log_mono_right hp)
  have hk : k ≤ n := Nat.sub_le _ _
  have hd : (∏ q ∈ s, q) ∣ n.choose k := by
    apply Finset.prod_primes_dvd
    · exact fun q hq => Nat.prime_iff.mp (hs q hq).1
    intro q hq
    obtain ⟨hpr, hlo, hhi⟩ := hs q hq
    unfold k n
    exact hpr.dvd_choose (by omega) (by omega) (by omega)
  have low : (2^(L-1)) ^ s.card ≤ ∏ q ∈ s, q := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro q hq
    have hlo := (hs q hq).2.1
    have hp2 : 2^L ≤ p := Nat.pow_log_le_self 2 (by omega)
    rw [show L = (L-1)+1 by omega, pow_succ] at hp2
    omega
  have hb := low.trans ((Nat.le_of_dvd (Nat.choose_pos hk) hd).trans (small_choose n k hk))
  rw [← pow_mul] at hb
  have he : (L-1)*s.card ≤ 6*k+(n/32+1) := by
    by_contra! ht
    exact (not_lt_of_ge hb) (Nat.pow_lt_pow_right (by decide) ht)
  have hscale := Nat.mul_le_mul_right s.card (show 4*(L+1) ≤ 6*(L-1) by omega)
  rw [mul_assoc 6] at hscale
  change 4*(L+1)*s.card < p
  unfold k n at he
  omega

private theorem gap_factor {p q y v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hle : q ≤ p) (he : y = q*p) (hv : v < y) (hg : 1 < Nat.gcd v y) :
    q ≤ y-v := by
  obtain ⟨r,hr,hrv,hry⟩ := common_prime hg
  have hqr : q ≤ r := by
    rw [he] at hry
    rcases hr.dvd_mul.mp hry with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp h |>.symm.le
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h]
      exact hle
  exact hqr.trans (Nat.le_of_dvd (by omega) (Nat.dvd_sub hry hrv))

private theorem double_gap {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hle : q ≤ p) (he : y = q*p) (hx : x < y) (hg : 1 < Nat.gcd y x)
    (hxo : ¬ 2 ∣ x) (hyo : ¬ 2 ∣ y) : 2*q ≤ y-x := by
  obtain ⟨r,hr,hry,hrx⟩ := common_prime hg
  have hqr : q ≤ r := by
    rw [he] at hry
    rcases hr.dvd_mul.mp hry with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp h]
    · rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp h]
      exact hle
  obtain ⟨k,hk⟩ := Nat.dvd_sub hry hrx
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · simp at hk; omega
    · simp at hk
      have ho : ¬ 2 ∣ r := fun h2 => hyo (dvd_trans h2 hry)
      omega
  rw [hk, mul_comm r k]
  exact Nat.mul_le_mul hk2 hqr

private theorem used_successor {i : ℕ} (hi : 2 ≤ i) (hrise : a (i-1) < a i)
    (hx : a i < a (i+1)) (hg : 1 < Nat.gcd (a (i+1)) (a i))
    (ho : ¬ 2 ∣ a (i+1)) (hxo : ¬ 2 ∣ a i) :
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ a j = a i + (a i).minFac := by
  have hlarge := a_large hi
  have hm := Nat.minFac_prime (show a i ≠ 1 by omega)
  have hd := Nat.minFac_dvd (a i)
  have ho' : ¬ 2 ∣ (a i).minFac := fun h => hxo (dvd_trans h hd)
  by_contra! hf
  have hpos : 0 < a i + (a i).minFac := by omega
  have hshare : 1 < Nat.gcd (a i + (a i).minFac) (a i) :=
    hm.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos)
      (Nat.dvd_gcd (dvd_add hd (dvd_refl _)) hd))
  have hle := greedy hi hpos hf (.inl ⟨hrise,hshare⟩)
  obtain ⟨r,hr,hry,hrx⟩ := common_prime hg
  have hmin := Nat.minFac_le_of_dvd hr.one_lt hrx
  have hdiff : r ≤ a (i+1) - a i := Nat.le_of_dvd (by omega) (Nat.dvd_sub hry hrx)
  omega


/-- After a descent, if v is any unused label, there is an unused coprime
choice at most v + sqrt(v/2). Smaller choices are allowed. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, a i < a (i-1) →
    ∀ v : ℕ, 0 < v → (∀ j, 1 ≤ j → j ≤ i → a j ≠ v) →
      ∃ w : ℕ, 0 < w ∧ (∀ j, 1 ≤ j → j ≤ i → a j ≠ w) ∧
        Nat.Coprime w (a i) ∧ 2 * (w-v)^2 ≤ v

/-- After a rise to an even number, bound the first unused even number.
This assertion involves only the occupancy of the even progression. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, a (i-1) < a i → 2 ∣ a i →
    ∃ w : ℕ, 0 < w ∧ (∀ j, 1 ≤ j → j ≤ i → a j ≠ w) ∧
      2 ∣ w ∧ 2 * (w-a i)^2 ≤ a i

/-- At an odd value x reached by a rise, the immediate multiple
x + minFac x is normally available. When it has been used, ask for
some available common-factor choice at most x + sqrt(51x/25). -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ i ≥ N, a (i-1) < a i → ¬ 2 ∣ a i →
    (∃ j, 1 ≤ j ∧ j ≤ i ∧ a j = a i + (a i).minFac) →
    ∃ w : ℕ, 0 < w ∧ (∀ j, 1 ≤ j → j ≤ i → a j ≠ w) ∧
      1 < Nat.gcd w (a i) ∧ 25 * (w-a i)^2 ≤ 51*a i

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387231_c2_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  let N := A+B+C+2
  refine ⟨128 + (terms N).sum, ?_⟩
  intro p hpbig hp
  apply band_count (by omega)
  intro q hq
  obtain ⟨hqmem,hqp,hnear,i,hi,he,hl,hr⟩ := Finset.mem_filter.mp hq
  have hle := (Finset.mem_Icc.mp hqmem).2
  refine ⟨hqp,by omega,?_⟩
  have hqi := hqp.pos
  have hcut : N+2 < i := by
    by_contra! hiN
    have hsum := List.le_sum_of_mem ((mem_terms N (a i)).mpr ⟨i,by omega,hiN,rfl⟩)
    have := Nat.le_mul_of_pos_left p hqi
    omega
  unfold N at hcut
  have hodd : ¬ 2 ∣ a i := by
    rw [he]
    intro hd
    rcases Nat.prime_two.dvd_mul.mp hd with h|h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
      omega
  have hsize : a i < 2*q^2 := by
    rw [he]
    nlinarith [Nat.mul_lt_mul_of_pos_left (show p < 2*q by omega) hqi]
  have hgR : 1 < Nat.gcd (a (i+1)) (a i) := by
    rcases leave (i:=i) (by omega) with h|h
    · exact h.2
    · omega
  have hgapR := gap_factor hp hqp hle he hr hgR
  have hj : 2 ≤ i-1 := by omega
  have hj' : i-1+1 = i := by omega
  rcases leave hj with ⟨hup,hgL⟩ | ⟨hdn,_⟩
  · rw [hj'] at hgL
    by_cases hxe : 2 ∣ a (i-1)
    · obtain ⟨w,hw,hfree,hd,hbound⟩ := hB (i-1) (by omega) hup hxe
      have hg : 1 < Nat.gcd w (a (i-1)) :=
        Nat.prime_two.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hw)
          (Nat.dvd_gcd hd hxe))
      have hchoice := greedy hj hw hfree (.inl ⟨hup,hg⟩)
      rw [hj'] at hchoice
      have hgap := gap_factor hp hqp hle he hl (by rwa [Nat.gcd_comm])
      have hsq := Nat.pow_le_pow_left (hgap.trans (Nat.sub_le_sub_right hchoice _)) 2
      omega
    · have hx : a (i-1) < a (i-1+1) := by rwa [hj']
      have hg : 1 < Nat.gcd (a (i-1+1)) (a (i-1)) := by rwa [hj']
      have ho : ¬ 2 ∣ a (i-1+1) := by rwa [hj']
      have hused := used_successor hj hup hx hg ho hxe
      obtain ⟨w,hw,hfree,hgw,hbound⟩ := hC (i-1) (by omega) hup hxe hused
      have hchoice := greedy hj hw hfree (.inl ⟨hup,hgw⟩)
      rw [hj'] at hchoice
      have hgap := double_gap hp hqp hle he hl hgL hxe hodd
      have hsq := Nat.pow_le_pow_left (hgap.trans (Nat.sub_le_sub_right hchoice _)) 2
      apply Nat.le_of_mul_le_mul_left _ hqi
      nlinarith only [hsq,hbound,hl,he]
  · have hfree : ∀ j, 1 ≤ j → j ≤ i-1 → a j ≠ a (i+1) := by
      intro j _ hjl heq
      have := a_injective heq
      omega
    obtain ⟨w,hw,hwfree,hcop,hbound⟩ := hA (i-1) (by omega) hdn (a (i+1))
      (a_pos (by omega)) hfree
    have hchoice := greedy hj hw hwfree (.inr ⟨hdn,hcop⟩)
    rw [hj'] at hchoice
    have hsq := Nat.pow_le_pow_left (hgapR.trans (Nat.sub_le_sub_right hchoice _)) 2
    omega

end OMA.R_oeis_a387231_c2_R2_H1_R1
