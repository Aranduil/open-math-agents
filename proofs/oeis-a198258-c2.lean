import OMAStatements.S_oeis_a198258_c2
import Mathlib

/-!
Proof of oeis-a198258-c2: with offset 1, a(n p^r) ≡ a(n p^(r-1)) (mod p^(3r)) for every prime p ≥ 3.

Part 1 (namespace A198258c2, written for this edition). Write C(N,K) for binomials, N = p^R m with p ∤ m,
R ≥ 1, L = N / p. Luschny's formula says a(N) = Sum_k Sum_(j<6) C(N-1,k)^(6-j) C(N-1,k+1)^j (`Asum`).
Adding the sum read backwards and using N C(N-1,K-1) = K C(N,K) gives (`Asum_W`)
  2 N^4 a(N) = W(N) := Sum_K C(N,K)^6 T(K, N-K),   T(x,y) = x^4 + x^2 y^2 + y^4.
So the claim is p^(7R) | W(N) - p^4 W(L) (`W_congr`).
* Terms with p ∤ K (`unit_part`). There C(N,K) = p^R c with K c = m C(N-1,K-1), and T(K,-K) = 3 K^4, so
  the sum is p^(6R) m^6 Sum 3 C(N-1,K-1)^6 / K^2 modulo p^(7R). The sum of 3 / K^2 over a block of p^s
  consecutive K prime to p is 0 modulo p^s (`block_sum`: multiply K by 2; the factor 3 is what makes p = 3
  work), and C(N-1,K-1)^6 is constant modulo p^(R+1-s) on such a block (`flat_choose`); summing scale by
  scale (`multiscale`) gives 0 modulo p^R (`key_sum`). The inverse square is written as a power K^E.
* Terms K = p K' (`mult_term`). T(p K', p M') = p^4 T(K',M'), and C(pL,pK')^6 - C(L,K')^6 is C(L,K')^6
  times a multiple of p^3 K' M' L, up to a factor prime to p (`jacob`, a Jacobsthal type congruence for
  sixth powers, valid for p = 3 too); since L divides K' C(L,K') and M' C(L,K') at p, the product with T is
  divisible by p^(7(R-1)+3).

A written proof of the same congruence, by a similar route (reflection, Jacobsthal scaling and block sums of
inverse squares), is in the note of rbajaj5 named in the statement.

Part 2 (namespace OMA.A198258Proof) is the text of @hafidh561's pull request 132864, which shortens
@xor2k's pull request 70901: the meander count equals Luschny's formula. Only its last theorem, `solve_int`,
is added, to pass to the integer form `Asum`.
-/

namespace A198258c2

open Finset

lemma sum_blocks {M : Type*} [AddCommMonoid M] (a b : ℕ) (h : ℕ → M) :
    ∑ k ∈ range (a * b), h k = ∑ j ∈ range b, ∑ i ∈ range a, h (a * j + i) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

/-- Multi-scale summation: f is nearly constant on blocks, the block sums of g are small. -/
lemma multiscale (p n : ℕ) (hp : 0 < p) : ∀ (r : ℕ) (f g : ℕ → ℤ),
    (∀ s t, s + 1 + t = r → ∀ j i, j < p ^ t * n → i < p ^ (s + 1) →
      ((p : ℤ) ^ (t + 1)) ∣ f (p ^ (s + 1) * j + i) - f (p ^ (s + 1) * j)) →
    (∀ s, s ≤ r → ∀ j, ((p : ℤ) ^ s) ∣ ∑ i ∈ range (p ^ s), g (p ^ s * j + i)) →
    ((p : ℤ) ^ r) ∣ ∑ k ∈ range (p ^ r * n), f k * g k := by
  intro r
  induction r with
  | zero => intro f g _ _; simp
  | succ r ih =>
    intro f g hf hg
    have hG : ∀ j, ∃ c, ∑ i ∈ range p, g (p * j + i) = (p : ℤ) * c := by
      intro j
      have h := hg 1 (by omega) j
      simp only [pow_one] at h
      exact h
    choose g' hg' using hG
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    have h1 : ((p : ℤ) ^ r) ∣ ∑ j ∈ range (p ^ r * n), f (p * j) * g' j := by
      refine ih (fun j => f (p * j)) g' ?_ ?_
      · intro s t hst j i hj hi
        have h2 := hf (s + 1) t (by omega) j (p * i) hj (by
          rw [pow_succ' p (s + 1)]; exact Nat.mul_lt_mul_of_pos_left hi hp)
        have e1 : p * (p ^ (s + 1) * j + i) = p ^ (s + 1 + 1) * j + p * i := by ring
        have e2 : p * (p ^ (s + 1) * j) = p ^ (s + 1 + 1) * j := by ring
        simp only [e1, e2]; exact h2
      · intro s hs j
        have h2 := hg (s + 1) (by omega) j
        rw [pow_succ' p s, sum_blocks] at h2
        have e : ∀ i, ∑ i' ∈ range p, g (p * p ^ s * j + (p * i + i'))
            = (p : ℤ) * g' (p ^ s * j + i) := by
          intro i
          rw [← hg']
          refine sum_congr rfl (fun i' _ => ?_)
          congr 1; ring
        simp only [e] at h2
        rw [← mul_sum, pow_succ'] at h2
        exact (mul_dvd_mul_iff_left hpz).1 h2
    have h3 : ∑ k ∈ range (p ^ (r + 1) * n), f k * g k
        = (p : ℤ) * ∑ j ∈ range (p ^ r * n), f (p * j) * g' j
          + ∑ j ∈ range (p ^ r * n), ∑ i ∈ range p,
              (f (p * j + i) - f (p * j)) * g (p * j + i) := by
      rw [show p ^ (r + 1) * n = p * (p ^ r * n) by ring, sum_blocks, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      rw [show (p : ℤ) * (f (p * j) * g' j) = f (p * j) * ((p : ℤ) * g' j) by ring, ← hg',
        mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun i _ => ?_)
      ring
    rw [h3]
    refine dvd_add ?_ ?_
    · rw [pow_succ']; exact mul_dvd_mul_left _ h1
    · refine dvd_sum (fun j hj => dvd_sum (fun i hi => ?_))
      have h2 := hf 0 r (by omega) j i (mem_range.1 hj) (by simpa using hi)
      simp only [zero_add, pow_one] at h2
      exact Dvd.dvd.mul_right h2 _

/-- The exponent used for inverse squares of units. -/
def E (p r : ℕ) : ℕ := 2 * (Nat.totient (p ^ r) * (r + 1)) - 2

lemma E_add (p r : ℕ) (hp : 0 < p) : E p r + 2 = Nat.totient (p ^ r) * (2 * (r + 1)) := by
  have h : 0 < Nat.totient (p ^ r) := Nat.totient_pos.2 (pow_pos hp r)
  have h2 : 1 * 1 ≤ Nat.totient (p ^ r) * (r + 1) := Nat.mul_le_mul h (by omega)
  unfold E
  rw [show Nat.totient (p ^ r) * (2 * (r + 1)) = 2 * (Nat.totient (p ^ r) * (r + 1)) by ring]
  omega

lemma E_ge (p r : ℕ) (hp : 0 < p) : r ≤ E p r := by
  have h : 0 < Nat.totient (p ^ r) := Nat.totient_pos.2 (pow_pos hp r)
  have h2 : 1 * (r + 1) ≤ Nat.totient (p ^ r) * (r + 1) := Nat.mul_le_mul h le_rfl
  unfold E; omega

lemma unit_pow (p r s : ℕ) (hp : p.Prime) (hs : s ≤ r) (k : ℕ) (hk : ¬ p ∣ k) :
    (k : ZMod (p ^ s)) ^ (E p r + 2) = 1 := by
  have hc : Nat.Coprime k (p ^ r) :=
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hk).symm
  have h := Nat.ModEq.pow (2 * (r + 1)) (Nat.ModEq.pow_totient hc)
  rw [← pow_mul, one_pow, ← E_add p r hp.pos] at h
  have h2 := h.of_dvd (pow_dvd_pow p hs)
  have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h2
  simpa using h3

lemma three_sum_zero (p r s : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hs : s ≤ r) [NeZero (p ^ s)] :
    (3 : ZMod (p ^ s)) * ∑ x : ZMod (p ^ s), x ^ E p r = 0 := by
  have h2 : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
  have hu : (2 : ZMod (p ^ s)) ^ (E p r + 2) = 1 := by
    have := unit_pow p r s hp hs 2 h2; simpa using this
  have hU : IsUnit (2 : ZMod (p ^ s)) := IsUnit.of_pow_eq_one hu (by omega)
  obtain ⟨u, hu2⟩ := hU
  have h1 : ∑ x : ZMod (p ^ s), x ^ E p r = ∑ x : ZMod (p ^ s), (2 * x) ^ E p r := by
    refine (Fintype.sum_equiv (Units.mulLeft u) _ _ (fun x => ?_)).symm
    simp [hu2]
  have h3 : ∑ x : ZMod (p ^ s), (2 * x) ^ E p r
      = 2 ^ E p r * ∑ x : ZMod (p ^ s), x ^ E p r := by
    rw [mul_sum]; exact sum_congr rfl (fun x _ => mul_pow _ _ _)
  rw [h3] at h1
  rw [pow_add] at hu
  linear_combination 4 * h1 + (∑ x : ZMod (p ^ s), x ^ E p r) * hu

lemma sum_range_zmod (m : ℕ) [NeZero m] (F : ZMod m → ZMod m) (a : ZMod m) :
    ∑ i ∈ range m, F ((i : ZMod m) + a) = ∑ x : ZMod m, F x := by
  have h1 : ∑ i ∈ range m, F ((i : ZMod m) + a) = ∑ x : ZMod m, F (x + a) := by
    refine sum_bij' (fun i _ => (i : ZMod m)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
    · intro i _; exact mem_univ _
    · intro x _; exact mem_range.2 (ZMod.val_lt x)
    · intro i hi; exact ZMod.val_cast_of_lt (mem_range.1 hi)
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro i _; rfl
  rw [h1]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun x => rfl)

/-- Block sums of 3 k^E. -/
lemma block_sum (p r s : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hs : s ≤ r) (c : ℕ) :
    ((p : ℤ) ^ s) ∣ ∑ i ∈ range (p ^ s), 3 * ((c + i : ℕ) : ℤ) ^ E p r := by
  have : NeZero (p ^ s) := ⟨(pow_pos hp.pos s).ne'⟩
  have h := three_sum_zero p r s hp hp2 hs
  rw [← sum_range_zmod (p ^ s) (fun x => x ^ E p r) (c : ZMod (p ^ s)), mul_sum] at h
  have h2 : ((∑ i ∈ range (p ^ s), 3 * ((c + i : ℕ) : ℤ) ^ E p r : ℤ) : ZMod (p ^ s)) = 0 := by
    rw [← h]; push_cast
    refine sum_congr rfl (fun i _ => ?_)
    rw [add_comm (c : ZMod (p ^ s))]
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
  exact_mod_cast h3


/-- For p^(a+u) | N and k + 1 = p^a m with p not dividing m, neighbouring entries k, k+1 of row N - 1 of
the Pascal triangle have the same sixth power modulo p^u. -/
lemma step_choose (p a u m k : ℕ) (hp : p.Prime) (hm : ¬ p ∣ m) (hk : k + 1 = p ^ a * m)
    (N : ℕ) (hN : p ^ (a + u) ∣ N) (hkN : k + 1 < N) :
    ((p : ℤ) ^ u) ∣ ((N - 1).choose (k + 1) : ℤ) ^ 6 - ((N - 1).choose k : ℤ) ^ 6 := by
  obtain ⟨n, rfl⟩ := hN
  have h1 := Nat.choose_succ_right_eq (p ^ (a + u) * n - 1) k
  have h2 : ((p ^ (a + u) * n - 1 - k : ℕ) : ℤ) = (p : ℤ) ^ (a + u) * n - ((k + 1 : ℕ) : ℤ) := by
    push_cast [Nat.sub_sub]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h3 := congrArg (fun x : ℕ => (x : ℤ)) h1
  simp only [Nat.cast_mul] at h3
  rw [h2] at h3
  generalize ((p ^ (a + u) * n - 1).choose (k + 1) : ℤ) = x at h3 ⊢
  generalize ((p ^ (a + u) * n - 1).choose k : ℤ) = y at h3 ⊢
  rw [hk] at h3
  have hpa : ((p : ℤ) ^ a) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have h4 : (m : ℤ) * (x + y) = (p : ℤ) ^ u * (n * y) := by
    apply mul_left_cancel₀ hpa
    push_cast at h3
    rw [pow_add] at h3
    linear_combination h3
  have hc : IsCoprime ((p : ℤ) ^ u) (m : ℤ) := by
    refine IsCoprime.pow_left ?_
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hm
  have h5 : ((p : ℤ) ^ u) ∣ x + y := hc.dvd_of_dvd_mul_left ⟨_, h4⟩
  have e : x ^ 6 - y ^ 6 = (x + y) * ((x - y) * (x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4)) := by ring
  rw [e]; exact Dvd.dvd.mul_right h5 _

lemma flat_choose (p r n : ℕ) (hp : p.Prime) (s t : ℕ) (hst : s + 1 + t = r) (j i : ℕ)
    (hj : j < p ^ t * n) (hi : i < p ^ (s + 1)) :
    ((p : ℤ) ^ (t + 1)) ∣
      (((p ^ r * n - 1).choose (p ^ (s + 1) * j + i) : ℤ) ^ 6
        - ((p ^ r * n - 1).choose (p ^ (s + 1) * j) : ℤ) ^ 6) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    obtain ⟨a, m, hm, hk⟩ : ∃ a m, ¬ p ∣ m ∧ p ^ (s + 1) * j + i + 1 = p ^ a * m :=
      Nat.exists_eq_pow_mul_and_not_dvd (n := p ^ (s + 1) * j + i + 1) (Nat.succ_ne_zero _) p
        hp.ne_one
    have ha : a ≤ s := by
      by_contra hcon
      have h2 : p ^ (s + 1) ∣ p ^ (s + 1) * j + i + 1 := by
        rw [hk]; exact Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) _
      have h3 : p ^ (s + 1) ∣ i + 1 := by
        rw [add_assoc] at h2; exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 h2
      exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
    have hlt : p ^ (s + 1) * j + i + 1 < p ^ r * n := by
      have h4 : p ^ (s + 1) * (j + 1) ≤ p ^ (s + 1) * (p ^ t * n) := Nat.mul_le_mul_left _ hj
      rw [← mul_assoc, ← pow_add, hst] at h4
      rw [Nat.mul_add] at h4; omega
    have h5 := step_choose p a (t + 1) m (p ^ (s + 1) * j + i) hp hm hk (p ^ r * n)
      (Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) _) hlt
    rw [← add_assoc]
    have := dvd_add h5 h1
    simpa using this

/-- The key sum: units and multiples of p together. -/
lemma key_sum (p r n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p : ℤ) ^ r) ∣ ∑ k ∈ range (p ^ r * n),
      ((p ^ r * n - 1).choose k : ℤ) ^ 6 * (3 * ((k + 1 : ℕ) : ℤ) ^ E p r) := by
  refine multiscale p n hp.pos r (fun k => ((p ^ r * n - 1).choose k : ℤ) ^ 6)
    (fun k => 3 * ((k + 1 : ℕ) : ℤ) ^ E p r) ?_ ?_
  · intro s t hst j i hj hi
    exact flat_choose p r n hp s t hst j i hj hi
  · intro s hs j
    have := block_sum p r s hp hp2 hs (p ^ s * j + 1)
    have e : ∀ i, p ^ s * j + 1 + i = p ^ s * j + i + 1 := fun i => by ring
    simp only [e] at this
    exact this

/-- The symmetric form T. -/
def T (x y : ℤ) : ℤ := x ^ 4 + x ^ 2 * y ^ 2 + y ^ 4

/-- The part of the sum over K not divisible by p. -/
lemma unit_part (p r n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hn : 0 < n) :
    ((p : ℤ) ^ (7 * r)) ∣ ∑ k ∈ range (p ^ r * n), if p ∣ k + 1 then 0 else
      ((p ^ r * n).choose (k + 1) : ℤ) ^ 6 * T ((k + 1 : ℕ) : ℤ) ((p ^ r * n : ℕ) - (k + 1 : ℕ)) := by
  have hc : ∀ k, ¬ p ∣ k + 1 → ∃ c : ℤ, ((p ^ r * n).choose (k + 1) : ℤ) = (p : ℤ) ^ r * c ∧
      ((k + 1 : ℕ) : ℤ) * c = n * ((p ^ r * n - 1).choose k : ℤ) := by
    intro k hk
    have hNpos : 0 < p ^ r * n := Nat.mul_pos (pow_pos hp.pos r) hn
    have h1 := Nat.add_one_mul_choose_eq (p ^ r * n - 1) k
    rw [Nat.sub_add_cancel hNpos] at h1
    have h2 : ((p ^ r * n : ℕ) : ℤ) * ((p ^ r * n - 1).choose k : ℤ)
        = ((p ^ r * n).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by exact_mod_cast h1
    have hcop : IsCoprime ((p : ℤ) ^ r) ((k + 1 : ℕ) : ℤ) := by
      refine IsCoprime.pow_left ?_
      rw [Nat.isCoprime_iff_coprime]
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 hk
    have h3 : ((p : ℤ) ^ r) ∣ ((p ^ r * n).choose (k + 1) : ℤ) := by
      refine hcop.dvd_of_dvd_mul_right ⟨n * ((p ^ r * n - 1).choose k : ℤ), ?_⟩
      rw [← h2]; push_cast; ring
    obtain ⟨c, hc⟩ := h3
    refine ⟨c, hc, ?_⟩
    have hpr : ((p : ℤ) ^ r) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    apply mul_left_cancel₀ hpr
    rw [hc] at h2; push_cast at h2 ⊢
    linear_combination -h2
  choose! c hc1 hc2 using hc
  have e1 : ∑ k ∈ range (p ^ r * n), (if p ∣ k + 1 then 0 else
      ((p ^ r * n).choose (k + 1) : ℤ) ^ 6 * T ((k + 1 : ℕ) : ℤ) ((p ^ r * n : ℕ) - (k + 1 : ℕ)))
      = (p : ℤ) ^ (6 * r) * ∑ k ∈ range (p ^ r * n), (if p ∣ k + 1 then 0 else
        c k ^ 6 * T ((k + 1 : ℕ) : ℤ) ((p ^ r * n : ℕ) - (k + 1 : ℕ))) := by
    rw [mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    split_ifs with h
    · simp
    · rw [hc1 k h]; ring
  rw [e1, show 7 * r = 6 * r + r by ring, pow_add]
  refine mul_dvd_mul_left _ ?_
  have hk := Dvd.dvd.mul_left (key_sum p r n hp hp2) ((n : ℤ) ^ 6)
  have hNe : NeZero (p ^ r) := ⟨(pow_pos hp.pos r).ne'⟩
  have cast : ∀ x : ℤ, ((p : ℤ) ^ r) ∣ x ↔ ((x : ℤ) : ZMod (p ^ r)) = 0 := by
    intro x; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  rw [cast] at hk ⊢
  rw [← hk]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  have hpr0 : ((p : ZMod (p ^ r)) ^ r) = 0 := by
    have := ZMod.natCast_self (p ^ r); push_cast at this; exact this
  split_ifs with h
  · have h0 : ((k : ZMod (p ^ r)) + 1) ^ E p r = 0 := by
      obtain ⟨m, hm⟩ := h
      have : ((k : ZMod (p ^ r)) + 1) = (p : ZMod (p ^ r)) * m := by exact_mod_cast congrArg (Nat.cast) hm
      rw [this, mul_pow, ← Nat.sub_add_cancel (E_ge p r hp.pos), pow_add, hpr0]; ring
    rw [h0]; ring
  · have hu := unit_pow p r r hp le_rfl (k + 1) h
    have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ r)) (hc2 k h)
    push_cast at h2 hu
    unfold T
    push_cast
    generalize ((k : ZMod (p ^ r)) + 1) = x at hu h2 ⊢
    generalize ((p ^ r * n - 1).choose k : ZMod (p ^ r)) = y at h2 ⊢
    rw [hpr0, zero_mul, zero_sub]
    have h3 : (n : ZMod (p ^ r)) ^ 6 * y ^ 6 = x ^ 6 * (c k : ZMod (p ^ r)) ^ 6 := by
      rw [← mul_pow, ← h2, mul_pow]
    have h4 : x ^ E p r * x ^ 2 = 1 := by rw [← pow_add]; exact hu
    linear_combination (-3 * x ^ E p r) * h3 - 3 * x ^ 4 * (c k : ZMod (p ^ r)) ^ 6 * h4


/-- Expansion of a product of (c + y) to first order in y, with inverses modulo m. -/
lemma prod_expand {ι : Type} (S : Finset ι) (c c' : ι → ℤ) (y m : ℤ) (hy : m ∣ y)
    (hc : ∀ i ∈ S, m ∣ c i * c' i - 1) :
    ∃ Z, ∏ i ∈ S, (c i + y) = ∏ i ∈ S, c i + y * Z ∧
      m ∣ Z - (∏ i ∈ S, c i) * ∑ i ∈ S, c' i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨Z, h1, h2⟩ := ih (fun i hi => hc i (mem_insert_of_mem hi))
    obtain ⟨q, hq⟩ := hc a (mem_insert_self a s)
    obtain ⟨w, hw⟩ := h2
    obtain ⟨v, hv⟩ := hy
    refine ⟨Z * c a + ∏ i ∈ s, c i + y * Z, ?_, ?_⟩
    · rw [prod_insert ha, prod_insert ha, h1]; ring
    · rw [prod_insert ha, sum_insert ha]
      refine ⟨w * c a + v * Z - (∏ i ∈ s, c i) * q, ?_⟩
      rw [hv]
      linear_combination c a * hw - (∏ i ∈ s, c i) * hq

/-- Product over the numbers u = p j + i + 1 below p B not divisible by p of (x + u). -/
def Q (p B : ℕ) (x : ℤ) : ℤ := ∏ t ∈ range B ×ˢ range (p - 1), (x + ((p * t.1 + t.2 + 1 : ℕ) : ℤ))

lemma asc_split (p B M : ℕ) (hp : 0 < p) :
    ((p * M + 1).ascFactorial (p * B) : ℤ)
      = (p : ℤ) ^ B * ((M + 1).ascFactorial B : ℤ) * Q p B (p * M) := by
  have h : ∀ n k : ℕ, (n + 1).ascFactorial k = ∏ i ∈ range k, (n + i + 1) := by
    intro n k
    rw [Nat.ascFactorial_eq_prod_range]
    exact prod_congr rfl (fun i _ => by ring)
  rw [h, h]
  unfold Q
  rw [prod_product]
  push_cast
  induction B with
  | zero => simp
  | succ B ih =>
    rw [prod_range_succ (n := B), prod_range_succ (n := B), Nat.mul_succ, prod_range_add, ih]
    have e : ∏ i ∈ range p, ((p : ℤ) * M + ((p * B + i : ℕ) : ℤ) + 1)
        = (∏ i ∈ range (p - 1), ((p : ℤ) * M + (p * B + i + 1))) * (p * (M + B + 1)) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [prod_range_succ, Nat.add_sub_cancel]
      have e2 : ∏ i ∈ range q, (((q + 1 : ℕ) : ℤ) * M + (((q + 1) * B + i : ℕ) : ℤ) + 1)
          = ∏ i ∈ range q, (((q + 1 : ℕ) : ℤ) * M + (((q + 1 : ℕ) : ℤ) * B + i + 1)) :=
        prod_congr rfl (fun i _ => by push_cast; ring)
      rw [e2]; push_cast; ring
    push_cast at e ⊢
    rw [e]; ring

lemma choose_Q (p B M : ℕ) (hp : 0 < p) :
    ((p * (M + B)).choose (p * B) : ℤ) * Q p B 0 = ((M + B).choose B : ℤ) * Q p B (p * M) := by
  have h1 := asc_split p B M hp
  have h2 := asc_split p B 0 hp
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose] at h1 h2
  rw [← Nat.mul_add] at h1
  simp only [Nat.zero_add, Nat.cast_zero, mul_zero, Nat.choose_self, Nat.mul_one] at h2
  push_cast at h1 h2
  have h3 : ((p : ℤ) ^ B * (B.factorial : ℤ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne')) (by exact_mod_cast B.factorial_ne_zero)
  rw [h2] at h1
  apply mul_left_cancel₀ h3
  linear_combination h1

lemma Q_sq (p B : ℕ) (hp : 0 < p) (x : ℤ) :
    Q p B x ^ 2 = ∏ t ∈ range B ×ˢ range (p - 1),
      (((p * t.1 + t.2 + 1 : ℕ) : ℤ) * (p * B - ((p * t.1 + t.2 + 1 : ℕ) : ℤ)) + x * (x + p * B)) := by
  have h1 : Q p B x = ∏ t ∈ range B ×ˢ range (p - 1),
      (x + (p * B - ((p * t.1 + t.2 + 1 : ℕ) : ℤ))) := by
    unfold Q
    refine prod_nbij' (fun t => (B - 1 - t.1, p - 1 - 1 - t.2)) (fun t => (B - 1 - t.1, p - 1 - 1 - t.2))
      ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [mem_product, mem_range] at ht ⊢; omega
    · intro t ht; simp only [mem_product, mem_range] at ht ⊢; omega
    · intro t ht; simp only [mem_product, mem_range] at ht
      refine Prod.ext ?_ ?_ <;> simp only <;> omega
    · intro t ht; simp only [mem_product, mem_range] at ht
      refine Prod.ext ?_ ?_ <;> simp only <;> omega
    · intro t ht; simp only [mem_product, mem_range] at ht
      obtain ⟨j, hj⟩ : ∃ j, B = t.1 + j + 1 := ⟨B - 1 - t.1, by omega⟩
      obtain ⟨i, hi⟩ : ∃ i, p = t.2 + i + 2 := ⟨p - 2 - t.2, by omega⟩
      have e1 : B - 1 - t.1 = j := by omega
      have e2 : p - 1 - 1 - t.2 = i := by omega
      simp only [e1, e2]
      have hB : (B : ℤ) = t.1 + j + 1 := by exact_mod_cast hj
      have hP : (p : ℤ) = t.2 + i + 2 := by exact_mod_cast hi
      push_cast
      rw [hB]
      linear_combination -hP
  rw [sq]
  nth_rewrite 2 [h1]
  unfold Q
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun t _ => by ring)

lemma sum_units (p b B0 : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p : ℤ) ^ (b + 1)) ∣ 3 * ∑ t ∈ range (p ^ b * B0) ×ˢ range (p - 1),
      ((p * t.1 + t.2 + 1 : ℕ) : ℤ) ^ E p (b + 1) := by
  have h1 : ((p : ℤ) ^ (b + 1)) ∣ ∑ k ∈ range (p ^ (b + 1) * B0),
      3 * ((k + 1 : ℕ) : ℤ) ^ E p (b + 1) := by
    rw [sum_blocks]
    refine dvd_sum (fun j _ => ?_)
    have h := block_sum p (b + 1) (b + 1) hp hp2 le_rfl (p ^ (b + 1) * j + 1)
    have e : ∀ i, p ^ (b + 1) * j + 1 + i = p ^ (b + 1) * j + i + 1 := fun i => by ring
    simp only [e] at h
    exact h
  rw [show p ^ (b + 1) * B0 = p * (p ^ b * B0) by ring, sum_blocks] at h1
  have h2 : ∑ j ∈ range (p ^ b * B0), ∑ i ∈ range p, 3 * ((p * j + i + 1 : ℕ) : ℤ) ^ E p (b + 1)
      = 3 * ∑ t ∈ range (p ^ b * B0) ×ˢ range (p - 1), ((p * t.1 + t.2 + 1 : ℕ) : ℤ) ^ E p (b + 1)
        + ∑ j ∈ range (p ^ b * B0), 3 * ((p * (j + 1) : ℕ) : ℤ) ^ E p (b + 1) := by
    rw [sum_product, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [sum_range_succ, Nat.add_sub_cancel, mul_sum]
    congr 1
  rw [h2] at h1
  refine (Int.dvd_add_left (dvd_sum (fun j _ => ?_))).1 h1
  refine Dvd.dvd.mul_left ?_ _
  push_cast
  rw [mul_pow]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ (E_ge p (b + 1) hp.pos)) _

lemma unit_index (p j i : ℕ) (hi : i < p - 1) : ¬ p ∣ p * j + i + 1 := by
  intro h
  rw [add_assoc] at h
  have h2 := (Nat.dvd_add_right (dvd_mul_right p j)).1 h
  exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)

lemma Q0_not_dvd (p B : ℕ) (hp : p.Prime) : IsCoprime (p : ℤ) (Q p B 0) := by
  unfold Q
  refine IsCoprime.prod_right (fun t ht => ?_)
  simp only [mem_product, mem_range] at ht
  rw [zero_add, Nat.isCoprime_iff_coprime]
  exact (Nat.Prime.coprime_iff_not_dvd hp).2 (unit_index p t.1 t.2 ht.2)

/-- Jacobsthal type congruence for sixth powers, when p^b exactly divides B and p^b divides M. -/
lemma jacob (p b B0 M : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hM : p ^ b ∣ M) :
    ∃ q, ((B0 : ℤ) * Q p (p ^ b * B0) 0 ^ 6) *
        (((p * (M + p ^ b * B0)).choose (p * (p ^ b * B0)) : ℤ) ^ 6
          - ((M + p ^ b * B0).choose (p ^ b * B0) : ℤ) ^ 6)
      = (p : ℤ) ^ 3 * (((M + p ^ b * B0).choose (p ^ b * B0) : ℤ) ^ 6
          * M * (p ^ b * B0 : ℕ) * (M + p ^ b * B0 : ℕ)) * q := by
  have hB : ∃ B, B = p ^ b * B0 := ⟨_, rfl⟩
  obtain ⟨B, hBe⟩ := hB
  have h3 := sum_units p b B0 hp hp2
  have hC := choose_Q p B M hp.pos
  rw [← hBe] at h3 ⊢
  obtain ⟨M0, hM0⟩ := hM
  have hMz : (M : ℤ) = (p : ℤ) ^ b * M0 := by exact_mod_cast hM0
  have hBz : (B : ℤ) = (p : ℤ) ^ b * B0 := by exact_mod_cast hBe
  have hx := Q_sq p B hp.pos (p * M)
  have h0 := Q_sq p B hp.pos 0
  simp only [zero_mul, add_zero] at h0
  obtain ⟨Z, hZ1, w, hw⟩ := prod_expand (range B ×ˢ range (p - 1))
    (fun t => ((p * t.1 + t.2 + 1 : ℕ) : ℤ) * (p * B - ((p * t.1 + t.2 + 1 : ℕ) : ℤ)))
    (fun t => -((p * t.1 + t.2 + 1 : ℕ) : ℤ) ^ E p (b + 1)) ((p : ℤ) * M * (p * M + p * B))
    ((p : ℤ) ^ (b + 1)) ⟨M0 * (p * M + p * B), by rw [hMz]; ring⟩ (by
      intro t ht
      simp only [mem_product, mem_range] at ht
      have hu := unit_pow p (b + 1) (b + 1) hp le_rfl (p * t.1 + t.2 + 1)
        (unit_index p t.1 t.2 ht.2)
      have hu2 : ((p : ℤ) ^ (b + 1)) ∣ ((p * t.1 + t.2 + 1 : ℕ) : ℤ) ^ (E p (b + 1) + 2) - 1 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd
          (((p * t.1 + t.2 + 1 : ℕ) : ℤ) ^ (E p (b + 1) + 2) - 1) (p ^ (b + 1))).1 (by
            push_cast at hu ⊢; rw [hu]; ring)
        exact_mod_cast this
      obtain ⟨v, hv⟩ := hu2
      refine ⟨v - B0 * ((p * t.1 + t.2 + 1 : ℕ) : ℤ) ^ (E p (b + 1) + 1), ?_⟩
      rw [hBz]
      linear_combination hv)
  rw [← hx, ← h0] at hZ1
  rw [← h0, sum_neg_distrib] at hw
  obtain ⟨w3, hw3⟩ := h3
  have hZ3 : 3 * Z = (p : ℤ) ^ (b + 1) * (3 * w - Q p B 0 ^ 2 * w3) := by
    linear_combination 3 * hw - Q p B 0 ^ 2 * hw3
  generalize Q p B 0 = q0 at *
  generalize Q p B (p * M) = qx at *
  have hC6 : ((p * (M + B)).choose (p * B) : ℤ) ^ 6 * q0 ^ 6
      = ((M + B).choose B : ℤ) ^ 6 * qx ^ 6 := by rw [← mul_pow, ← mul_pow, hC]
  generalize ((p * (M + B)).choose (p * B) : ℤ) = a at *
  generalize ((M + B).choose B : ℤ) = c at *
  refine ⟨(3 * w - q0 ^ 2 * w3) * (q0 ^ 4 + (p : ℤ) * M * (p * M + p * B) * Z * q0 ^ 2)
    + M0 * (p * M + p * B) * ((p : ℤ) * M * (p * M + p * B)) * Z ^ 3, ?_⟩
  have hx6 : qx ^ 6 = q0 ^ 6 + 3 * Z * ((p : ℤ) * M * (p * M + p * B)) *
      (q0 ^ 4 + (p : ℤ) * M * (p * M + p * B) * Z * q0 ^ 2)
      + ((p : ℤ) * M * (p * M + p * B)) ^ 3 * Z ^ 3 := by
    rw [show qx ^ 6 = (qx ^ 2) ^ 3 by ring, hZ1]; ring
  have hy : (p : ℤ) * M = (p : ℤ) ^ (b + 1) * M0 := by rw [hMz]; ring
  push_cast
  linear_combination (B0 : ℤ) * hC6 + B0 * c ^ 6 * hx6
    + B0 * c ^ 6 * ((p : ℤ) * M * (p * M + p * B))
        * (q0 ^ 4 + (p : ℤ) * M * (p * M + p * B) * Z * q0 ^ 2) * hZ3
    + B0 * c ^ 6 * ((p : ℤ) * M * (p * M + p * B)) ^ 2 * Z ^ 3 * (p * M + p * B) * hy
    - (p : ℤ) ^ 3 * M * (M + B) * c ^ 6 * ((3 * w - q0 ^ 2 * w3)
        * (q0 ^ 4 + (p : ℤ) * M * (p * M + p * B) * Z * q0 ^ 2)
      + M0 * (p * M + p * B) * ((p : ℤ) * M * (p * M + p * B)) * Z ^ 3) * hBz


/-- p-divisibility of the difference of sixth powers times T, one orientation. -/
lemma mult_term_aux (p b B0 M R : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hB0 : ¬ p ∣ B0)
    (hM : p ^ b ∣ M) (hpos : 0 < M + p ^ b * B0) (hR : p ^ R ∣ M + p ^ b * B0) :
    ((p : ℤ) ^ (7 * R + 3)) ∣ T ((p ^ b * B0 : ℕ) : ℤ) M *
      (((p * (M + p ^ b * B0)).choose (p * (p ^ b * B0)) : ℤ) ^ 6
          - ((M + p ^ b * B0).choose (p ^ b * B0) : ℤ) ^ 6) := by
  obtain ⟨q, hq⟩ := jacob p b B0 M hp hp2 hM
  have hcop : IsCoprime ((p : ℤ) ^ (7 * R + 3)) ((B0 : ℤ) * Q p (p ^ b * B0) 0 ^ 6) := by
    refine IsCoprime.pow_left (IsCoprime.mul_right ?_ (IsCoprime.pow_right (Q0_not_dvd p _ hp)))
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hB0
  refine hcop.dvd_of_dvd_mul_left ?_
  generalize p ^ b * B0 = B at *
  obtain ⟨A, hA⟩ := hR
  have hX : ((p : ℤ) ^ R) ∣ (B : ℤ) * ((M + B).choose B : ℤ) := by
    cases B with
    | zero => simp
    | succ B =>
      have h := Nat.add_one_mul_choose_eq (M + B) B
      refine ⟨A * ((M + B).choose B : ℤ), ?_⟩
      have h2 : ((M + B + 1 : ℕ) : ℤ) * ((M + B).choose B : ℤ)
          = ((M + B + 1).choose (B + 1) : ℤ) * ((B + 1 : ℕ) : ℤ) := by exact_mod_cast h
      have h3 : ((M + B + 1 : ℕ) : ℤ) = (p : ℤ) ^ R * A := by exact_mod_cast hA
      rw [h3] at h2
      rw [show M + (B + 1) = M + B + 1 by ring]
      linear_combination -h2
  have hY : ((p : ℤ) ^ R) ∣ (M : ℤ) * ((M + B).choose B : ℤ) := by
    cases M with
    | zero => simp
    | succ M =>
      have h := Nat.add_one_mul_choose_eq (M + B) M
      refine ⟨A * ((M + B).choose M : ℤ), ?_⟩
      have h2 : ((M + B + 1 : ℕ) : ℤ) * ((M + B).choose M : ℤ)
          = ((M + B + 1).choose (M + 1) : ℤ) * ((M + 1 : ℕ) : ℤ) := by exact_mod_cast h
      have h3 : ((M + B + 1 : ℕ) : ℤ) = (p : ℤ) ^ R * A := by
        rw [show M + B + 1 = M + 1 + B by ring]; exact_mod_cast hA
      have h4 : (M + 1 + B).choose B = (M + B + 1).choose (M + 1) := by
        rw [show M + B + 1 = M + 1 + B by ring, Nat.choose_symm_add]
      rw [h3] at h2
      rw [h4]
      linear_combination -h2
  have hZ : ((p : ℤ) ^ R) ∣ ((M + B : ℕ) : ℤ) := ⟨A, by exact_mod_cast hA⟩
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  obtain ⟨z, hz⟩ := hZ
  generalize ((M + B).choose B : ℤ) = c at *
  refine ⟨T x y * (x * y * z) * q, ?_⟩
  have e : ((B0 : ℤ) * Q p B 0 ^ 6) * (T (B : ℤ) M *
      (((p * (M + B)).choose (p * B) : ℤ) ^ 6 - c ^ 6))
      = (p : ℤ) ^ 3 * (((B : ℤ) * c) ^ 4 + ((B : ℤ) * c) ^ 2 * ((M : ℤ) * c) ^ 2 + ((M : ℤ) * c) ^ 4)
        * (((B : ℤ) * c) * ((M : ℤ) * c)) * ((M + B : ℕ) : ℤ) * q := by
    unfold T
    linear_combination ((B : ℤ) ^ 4 + (B : ℤ) ^ 2 * (M : ℤ) ^ 2 + (M : ℤ) ^ 4) * hq
  rw [e, hx, hy, hz]
  unfold T
  ring

lemma mult_term (p K M R : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpos : 0 < M + K)
    (hR : p ^ R ∣ M + K) :
    ((p : ℤ) ^ (7 * R + 3)) ∣ T (K : ℤ) M *
      (((p * (M + K)).choose (p * K) : ℤ) ^ 6 - ((M + K).choose K : ℤ) ^ 6) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  obtain ⟨b, B0, hB0, hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hK.ne' p hp.ne_one
  obtain ⟨d, D0, hD0, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM.ne' p hp.ne_one
  rcases le_total b d with h | h
  · have hdv : p ^ b ∣ M := by rw [hd]; exact Dvd.dvd.mul_right (pow_dvd_pow p h) _
    have := mult_term_aux p b B0 M R hp hp2 hB0 hdv (by rw [← hb]; exact hpos) (by rw [← hb]; exact hR)
    rw [← hb] at this
    exact this
  · have hdv : p ^ d ∣ K := by rw [hb]; exact Dvd.dvd.mul_right (pow_dvd_pow p h) _
    have := mult_term_aux p d D0 K R hp hp2 hD0 hdv (by rw [← hd]; omega)
      (by rw [← hd, add_comm]; exact hR)
    rw [← hd] at this
    have e1 : (p * (K + M)).choose (p * M) = (p * (M + K)).choose (p * K) := by
      rw [Nat.mul_add, Nat.mul_add, add_comm (p * M), Nat.choose_symm_add]
    have e2 : (K + M).choose M = (M + K).choose K := by
      rw [add_comm M K, Nat.choose_symm_add]
    rw [e1, e2] at this
    have e3 : T (M : ℤ) K = T (K : ℤ) M := by unfold T; ring
    rw [e3] at this
    exact this

/-- W N = Sum_K C(N,K)^6 T(K, N-K). -/
def W (N : ℕ) : ℤ := ∑ K ∈ range (N + 1), (N.choose K : ℤ) ^ 6 * T K ((N : ℤ) - K)

lemma W_congr (p R n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hn : 0 < n) :
    ((p : ℤ) ^ (7 * (R + 1))) ∣ W (p ^ (R + 1) * n) - (p : ℤ) ^ 4 * W (p ^ R * n) := by
  have hu := unit_part p (R + 1) n hp hp2 hn
  have hN : p ^ (R + 1) * n = p * (p ^ R * n) := by ring
  have hL : 0 < p ^ R * n := Nat.mul_pos (pow_pos hp.pos R) hn
  have hR : p ^ R ∣ p ^ R * n := dvd_mul_right _ _
  generalize p ^ R * n = L at *
  rw [hN] at hu ⊢
  have h1 : W (p * L) = (∑ k ∈ range (p * L), if p ∣ k + 1 then 0 else
        ((p * L).choose (k + 1) : ℤ) ^ 6 * T ((k + 1 : ℕ) : ℤ) ((p * L : ℕ) - (k + 1 : ℕ)))
      + ∑ K ∈ range (L + 1), ((p * L).choose (p * K) : ℤ) ^ 6 * ((p : ℤ) ^ 4 * T K ((L : ℤ) - K)) := by
    unfold W
    rw [sum_range_succ', sum_range_succ' (n := L), ← add_assoc]
    congr 1
    · have e : ∀ k ∈ range (p * L), ((p * L).choose (k + 1) : ℤ) ^ 6
          * T ((k + 1 : ℕ) : ℤ) (((p * L : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))
          = (if p ∣ k + 1 then 0 else ((p * L).choose (k + 1) : ℤ) ^ 6
              * T ((k + 1 : ℕ) : ℤ) (((p * L : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)))
            + (if p ∣ k + 1 then ((p * L).choose (k + 1) : ℤ) ^ 6
              * T ((k + 1 : ℕ) : ℤ) (((p * L : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) else 0) := by
        intro k _; split_ifs <;> ring
      rw [sum_congr rfl e, sum_add_distrib]
      congr 1
      rw [← sum_filter]
      symm
      refine sum_bij (fun K _ => p * (K + 1) - 1) ?_ ?_ ?_ ?_
      · intro K hK
        have h2 : p * (K + 1) ≤ p * L := Nat.mul_le_mul_left _ (mem_range.1 hK)
        have h3 : 0 < p * (K + 1) := Nat.mul_pos hp.pos (Nat.succ_pos _)
        simp only [mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        rw [Nat.sub_add_cancel h3]; exact dvd_mul_right _ _
      · intro K1 _ K2 _ h
        have h3 : 0 < p * (K1 + 1) := Nat.mul_pos hp.pos (Nat.succ_pos _)
        have h4 : 0 < p * (K2 + 1) := Nat.mul_pos hp.pos (Nat.succ_pos _)
        have h5 : p * (K1 + 1) = p * (K2 + 1) := by omega
        have := Nat.eq_of_mul_eq_mul_left hp.pos h5; omega
      · intro k hk
        simp only [mem_filter, mem_range] at hk
        obtain ⟨m, hm⟩ := hk.2
        have hm0 : m ≠ 0 := by rintro rfl; simp at hm
        have hmL : m ≤ L := by
          have h6 : p * m ≤ p * L := by rw [← hm]; exact hk.1
          exact Nat.le_of_mul_le_mul_left h6 hp.pos
        refine ⟨m - 1, mem_range.2 (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), ← hm]; rfl
      · intro K hK
        have h3 : 0 < p * (K + 1) := Nat.mul_pos hp.pos (Nat.succ_pos _)
        simp only [Nat.sub_add_cancel h3]
        unfold T; push_cast; ring
    · rw [Nat.mul_zero, Nat.choose_zero_right]; unfold T; push_cast; ring
  rw [h1, add_sub_assoc]
  refine dvd_add hu ?_
  unfold W
  rw [mul_sum, ← sum_sub_distrib]
  refine dvd_sum (fun K hK => ?_)
  obtain ⟨M, rfl⟩ : ∃ M, L = M + K := ⟨L - K, by have := mem_range.1 hK; omega⟩
  have h := mult_term p K M R hp hp2 hL hR
  have h2 := mul_dvd_mul_left ((p : ℤ) ^ 4) h
  rw [← pow_add, show 4 + (7 * R + 3) = 7 * (R + 1) by ring] at h2
  have e : (((M + K : ℕ) : ℤ) - (K : ℤ)) = M := by push_cast; ring
  rw [e]
  convert h2 using 1
  ring


/-- Luschny's formula with the weight written out, over the integers. -/
def Asum (n : ℕ) : ℤ := ∑ k ∈ range (n + 1),
  ((n.choose k : ℤ) ^ 6 + (n.choose k : ℤ) ^ 5 * n.choose (k + 1)
    + (n.choose k : ℤ) ^ 4 * (n.choose (k + 1) : ℤ) ^ 2
    + (n.choose k : ℤ) ^ 3 * (n.choose (k + 1) : ℤ) ^ 3
    + (n.choose k : ℤ) ^ 2 * (n.choose (k + 1) : ℤ) ^ 4
    + n.choose k * (n.choose (k + 1) : ℤ) ^ 5)

/-- The unsymmetrised weight. -/
def P (x y : ℤ) : ℤ := x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 + x * y ^ 5

lemma Asum_W (n : ℕ) : 2 * ((n + 1 : ℕ) : ℤ) ^ 4 * Asum n = W (n + 1) := by
  have hN : ((n + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h1 : ((n + 1 : ℕ) : ℤ) ^ 6 * Asum n
      = ∑ K ∈ range (n + 1 + 1), ((n + 1).choose K : ℤ) ^ 6 * P K (((n + 1 : ℕ) : ℤ) - K) := by
    rw [sum_range_succ' (n := n + 1)]
    unfold Asum
    rw [mul_sum]
    have h0 : ((n + 1).choose 0 : ℤ) ^ 6 * P ((0 : ℕ) : ℤ) (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) = 0 := by
      unfold P; push_cast; ring
    rw [h0, add_zero]
    refine sum_congr rfl (fun k hk => ?_)
    have a1 : ((n + 1 : ℕ) : ℤ) * (n.choose k : ℤ) = ((n + 1).choose (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    have a2 : (n.choose (k + 1) : ℤ) * ((n + 1 : ℕ) : ℤ)
        = ((n + 1).choose (k + 1) : ℤ) * (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
      have h := Nat.choose_mul_succ_eq n (k + 1)
      have h2 := congrArg (fun x : ℕ => (x : ℤ)) h
      simp only [Nat.cast_mul] at h2
      rw [Nat.cast_sub (by have := mem_range.1 hk; omega)] at h2
      exact h2
    generalize ((n + 1 : ℕ) : ℤ) = N at *
    generalize ((n + 1).choose (k + 1) : ℤ) = C at *
    generalize ((k + 1 : ℕ) : ℤ) = K at *
    generalize (n.choose k : ℤ) = x at *
    generalize (n.choose (k + 1) : ℤ) = y at *
    have a3 : N * y = C * (N - K) := by linear_combination a2
    calc N ^ 6 * (x ^ 6 + x ^ 5 * y + x ^ 4 * y ^ 2 + x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 + x * y ^ 5)
        = P (N * x) (N * y) := by unfold P; ring
      _ = C ^ 6 * P K (N - K) := by rw [a1, a3]; unfold P; ring
  have h2 : ∑ K ∈ range (n + 1 + 1), ((n + 1).choose K : ℤ) ^ 6 * P K (((n + 1 : ℕ) : ℤ) - K)
      = ∑ K ∈ range (n + 1 + 1), ((n + 1).choose K : ℤ) ^ 6 * P (((n + 1 : ℕ) : ℤ) - K) K := by
    rw [← sum_range_reflect]
    refine sum_congr rfl (fun K hK => ?_)
    have hK2 : K ≤ n + 1 := by have := mem_range.1 hK; omega
    rw [show n + 1 + 1 - 1 - K = n + 1 - K by omega, Nat.choose_symm hK2, Nat.cast_sub hK2]
    congr 2; ring
  have h3 : ((n + 1 : ℕ) : ℤ) ^ 2 * (2 * ((n + 1 : ℕ) : ℤ) ^ 4 * Asum n)
      = ((n + 1 : ℕ) : ℤ) ^ 2 * W (n + 1) := by
    have h4 : ((n + 1 : ℕ) : ℤ) ^ 2 * W (n + 1)
        = ∑ K ∈ range (n + 1 + 1), ((n + 1).choose K : ℤ) ^ 6 * P K (((n + 1 : ℕ) : ℤ) - K)
        + ∑ K ∈ range (n + 1 + 1), ((n + 1).choose K : ℤ) ^ 6 * P (((n + 1 : ℕ) : ℤ) - K) K := by
      unfold W
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun K _ => ?_)
      unfold P T; ring
    rw [h4, ← h2, ← h1]; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hN) h3

theorem Asum_congr (p n r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    ((p : ℤ) ^ (3 * r)) ∣ Asum (n * p ^ r - 1) - Asum (n * p ^ (r - 1) - 1) := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) p hp.ne_one
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have e1 : p ^ a * m * p ^ (s + 1) = p ^ (a + s + 1) * m := by ring
  have e2 : p ^ a * m * p ^ (s + 1 - 1) = p ^ (a + s) * m := by
    rw [Nat.add_sub_cancel]; ring
  rw [e1, e2]
  have hW := W_congr p (a + s) m hp hp2 hm0
  have p1 : 0 < p ^ (a + s + 1) * m := Nat.mul_pos (pow_pos hp.pos _) hm0
  have p2 : 0 < p ^ (a + s) * m := Nat.mul_pos (pow_pos hp.pos _) hm0
  have h1 := Asum_W (p ^ (a + s + 1) * m - 1)
  have h2 := Asum_W (p ^ (a + s) * m - 1)
  rw [Nat.sub_add_cancel p1] at h1
  rw [Nat.sub_add_cancel p2] at h2
  rw [← h1, ← h2] at hW
  generalize Asum (p ^ (a + s + 1) * m - 1) = A1 at *
  generalize Asum (p ^ (a + s) * m - 1) = A2 at *
  have hpz : ((p : ℤ) ^ (4 * (a + s + 1))) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have e3 : 2 * ((p ^ (a + s + 1) * m : ℕ) : ℤ) ^ 4 * A1
      - (p : ℤ) ^ 4 * (2 * ((p ^ (a + s) * m : ℕ) : ℤ) ^ 4 * A2)
      = (p : ℤ) ^ (4 * (a + s + 1)) * ((2 * m ^ 4 : ℕ) * (A1 - A2)) := by push_cast; ring
  rw [e3, show 7 * (a + s + 1) = 4 * (a + s + 1) + 3 * (a + s + 1) by ring, pow_add] at hW
  have h3 := (mul_dvd_mul_iff_left hpz).1 hW
  have hcop : IsCoprime ((p : ℤ) ^ (3 * (a + s + 1))) ((2 * m ^ 4 : ℕ) : ℤ) := by
    refine IsCoprime.pow_left ?_
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.mul_right ?_ (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm))
    exact (Nat.coprime_primes hp Nat.prime_two).2 hp2
  exact (pow_dvd_pow _ (by omega)).trans (hcop.dvd_of_dvd_mul_left h3)

end A198258c2

namespace OMA.A198258Proof

open OMA.S_oeis_a198258_c2

/-- Peter Luschny's weight `h(n, k)`, as in the earlier edition. -/
def h (n k : ℕ) : ℚ :=
  if (1 + 2 * (k : ℤ) - (n : ℤ)) ≠ 0 then
    ((1 + (k : ℚ)) * (1 - (((n : ℚ) - (k : ℚ)) / (1 + (k : ℚ))) ^ 6)) /
      (1 + 2 * (k : ℚ) - (n : ℚ))
  else
    6

/-! ### Part 1: 8-state automaton representation and structural theorem for meanders -/

/-- The 8 directed states `(isL, dir)` where `true` = `L`, `false` = `R`, and `dir : ZMod 6`. -/
private abbrev State := Bool × ZMod 6

private def startState : State := (true, 0)

/-- Next state given current state `v` and transition bit `flip : Bool`:
- `flip = false` (same letter): `L_d ↦ L_{d+1}`, `R_d ↦ R_{d-1}`
- `flip = true` (change letter): `L_d ↦ R_d`, `R_d ↦ L_d`. -/
private def nextState : State → Bool → State
  | (true, d),  false => (true, d + 1)
  | (true, d),  true  => (false, d)
  | (false, d), false => (false, d - 1)
  | (false, d), true  => (true, d)

private lemma nextState_fst (v : State) (b : Bool) : (nextState v b).1 = xor v.1 b := by
  rcases v with ⟨_ | _, d⟩ <;> cases b <;> rfl

/-- State visited by word `S` at step `i`. -/
private def st {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (i : Fin (6 * (n + 1))) : State :=
  (S i, dirAt S i.1)

private lemma st_zero {n : ℕ} {S : Fin (6 * (n + 1)) → Bool} (h0 : S ⟨0, by omega⟩ = true) :
    st S ⟨0, by omega⟩ = startState := by
  simp only [st, startState, dirAt, Prod.mk.injEq, and_true]
  exact h0

private lemma st_succ {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) {i : ℕ} (hi : i + 1 < 6 * (n + 1)) :
    st S ⟨i + 1, hi⟩ = nextState (st S ⟨i, by omega⟩) (xor (S ⟨i, by omega⟩) (S ⟨i + 1, hi⟩)) := by
  unfold st
  conv_lhs => unfold dirAt
  rw [dif_pos hi]
  cases h1 : S ⟨i, by omega⟩ <;> cases h2 : S ⟨i + 1, hi⟩ <;> simp [nextState, h1, h2]

/-- Number of visits to `(true, d)` and `(false, d)`. -/
private def cntState {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) : ℕ :=
  (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v)).card

private lemma cntState_add_dir {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (d : ZMod 6) :
    cntState S (true, d) + cntState S (false, d) =
      (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => dirAt S i.1 = d)).card := by
  unfold cntState
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, st, Prod.mk.injEq]
    cases S i <;> simp
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, st, Prod.mk.injEq] at h1 h2
    rw [h1.2.1] at h2; cases h2.2.1

/-- Key group-transition characterization:
`nextState v b ∈ {(true, c), (false, c - 1)} ↔ v ∈ {(true, c - 1), (false, c)}`. -/
private lemma nextState_mem_group_iff (v : State) (b : Bool) (c : ZMod 6) :
    (nextState v b = (true, c) ∨ nextState v b = (false, c - 1)) ↔
    (v = (true, c - 1) ∨ v = (false, c)) := by
  rcases v with ⟨_ | _, d⟩ <;> cases b <;> fin_cases d <;> fin_cases c <;> decide

/-- Structural theorem for meanders:
every meander has equal number `k + 1` of `L`s in every direction `d : ZMod 6`,
and ends at either `(true, 5)` or `(false, 0)` (so adding one step closes back to `(true, 0)`). -/
private lemma meander_structure {n : ℕ} {S : Fin (6 * (n + 1)) → Bool} (hM : IsMeander n S) :
    (∀ d : ZMod 6, cntState S (true, d) = cntState S (true, 0)) ∧
    1 ≤ cntState S (true, 0) ∧ cntState S (true, 0) ≤ n + 1 ∧
    (st S ⟨6 * (n + 1) - 1, by omega⟩ = (true, 5) ∨
     st S ⟨6 * (n + 1) - 1, by omega⟩ = (false, 0)) := by
  have hsum : ∀ d : ZMod 6, cntState S (true, d) + cntState S (false, d) = n + 1 := fun d => by
    rw [cntState_add_dir, hM.2 d]
  have hge1 : 1 ≤ cntState S (true, 0) := by
    have hst0 : st S ⟨0, by omega⟩ = (true, 0) := st_zero hM.1
    exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst0⟩⟩
  have hle : cntState S (true, 0) ≤ n + 1 := by have := hsum 0; omega
  -- For every c : ZMod 6, double-count steps i ∈ Fin (4*(n+1) - 1) entering G c = {(true, c), (false, c-1)}
  have hbal : ∀ c : ZMod 6,
      cntState S (true, c) = cntState S (true, c - 1) ∧
      ((c = 0) ↔ (st S ⟨6 * (n + 1) - 1, by omega⟩ = (true, c - 1) ∨
                   st S ⟨6 * (n + 1) - 1, by omega⟩ = (false, c))) := by
    intro c
    let L := 6 * (n + 1)
    let P_in : State → Prop := fun v => v = (true, c) ∨ v = (false, c - 1)
    let P_out : State → Prop := fun v => v = (true, c - 1) ∨ v = (false, c)
    have hstep_iff : ∀ i : Fin (L - 1), P_in (st S ⟨i.1 + 1, by omega⟩) ↔ P_out (st S ⟨i.1, by omega⟩) := by
      intro i
      rw [st_succ S (by omega)]
      exact nextState_mem_group_iff _ _ c
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin (L - 1) => P_in (st S ⟨i.1 + 1, by omega⟩))).card =
        (Finset.univ.filter (fun i : Fin (L - 1) => P_out (st S ⟨i.1, by omega⟩))).card := by
      congr 1; ext i; simp [hstep_iff i]
    -- Relate LHS to cntState S (true, c) + cntState S (false, c - 1) - 1_{c = 0}
    have hLHS :
        (Finset.univ.filter (fun i : Fin (L - 1) => P_in (st S ⟨i.1 + 1, by omega⟩))).card +
        (if c = 0 then 1 else 0) =
        cntState S (true, c) + cntState S (false, c - 1) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin L => st S i = (true, c)))
          (Finset.univ.filter (fun i : Fin L => st S i = (false, c - 1))) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hunion :
          (Finset.univ.filter (fun i : Fin L => st S i = (true, c))) ∪
          (Finset.univ.filter (fun i : Fin L => st S i = (false, c - 1))) =
          Finset.univ.filter (fun i : Fin L => P_in (st S i)) := by
        ext i; simp [P_in]
      rw [cntState, cntState, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hsplit : (Finset.univ : Finset (Fin L)) =
          insert ⟨0, by omega⟩
            ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => ⟨i.1 + 1, by omega⟩)) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hx : x.1 = 0
        · exact Or.inl (Fin.ext hx)
        · exact Or.inr ⟨⟨x.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [hsplit, Finset.filter_insert]
      have hnotmem : (⟨0, by omega⟩ : Fin L) ∉
          ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => (⟨i.1 + 1, by omega⟩ : Fin L))).filter
            (fun i => P_in (st S i)) := by
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
        rintro ⟨i, hi⟩ _; have := congrArg Fin.val hi; dsimp at this; omega
      have hinj : Function.Injective (fun i : Fin (L - 1) => (⟨i.1 + 1, by omega⟩ : Fin L)) := by
        intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      have himg : (((Finset.univ : Finset (Fin (L - 1))).image
            (fun i : Fin (L - 1) => (⟨i.1 + 1, by omega⟩ : Fin L))).filter
            (fun i => P_in (st S i))).card =
          (Finset.univ.filter (fun i : Fin (L - 1) => P_in (st S ⟨i.1 + 1, by omega⟩))).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      have h0iff : P_in (st S ⟨0, by omega⟩) ↔ c = 0 := by
        rw [st_zero hM.1]; simp [P_in, startState, eq_comm]
      by_cases hc : c = 0
      · rw [if_pos (h0iff.mpr hc), if_pos hc, Finset.card_insert_of_notMem hnotmem, himg]
      · rw [if_neg (fun h => hc (h0iff.mp h)), if_neg hc, himg, add_zero]
    -- Relate RHS to cntState S (true, c - 1) + cntState S (false, c) - 1_{P_out (st S last)}
    have hRHS :
        (Finset.univ.filter (fun i : Fin (L - 1) => P_out (st S ⟨i.1, by omega⟩))).card +
        (if P_out (st S ⟨L - 1, by omega⟩) then 1 else 0) =
        cntState S (true, c - 1) + cntState S (false, c) := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : Fin L => st S i = (true, c - 1)))
          (Finset.univ.filter (fun i : Fin L => st S i = (false, c))) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hunion :
          (Finset.univ.filter (fun i : Fin L => st S i = (true, c - 1))) ∪
          (Finset.univ.filter (fun i : Fin L => st S i = (false, c))) =
          Finset.univ.filter (fun i : Fin L => P_out (st S i)) := by
        ext i; simp [P_out]
      rw [cntState, cntState, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hsplit : (Finset.univ : Finset (Fin L)) =
          insert ⟨L - 1, by omega⟩
            ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => ⟨i.1, by omega⟩)) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
        by_cases hx : x.1 < L - 1
        · exact Or.inr ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
        · exact Or.inl (Fin.ext (by have := x.2; dsimp; omega))
      rw [hsplit, Finset.filter_insert]
      have hnotmem : (⟨L - 1, by omega⟩ : Fin L) ∉
          ((Finset.univ : Finset (Fin (L - 1))).image (fun i : Fin (L - 1) => (⟨i.1, by omega⟩ : Fin L))).filter
            (fun i => P_out (st S i)) := by
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
        rintro ⟨i, hi⟩ _; have := congrArg Fin.val hi; dsimp at this; omega
      have hinj : Function.Injective (fun i : Fin (L - 1) => (⟨i.1, by omega⟩ : Fin L)) := by
        intro a b hab; exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      have himg : (((Finset.univ : Finset (Fin (L - 1))).image
            (fun i : Fin (L - 1) => (⟨i.1, by omega⟩ : Fin L))).filter
            (fun i => P_out (st S i))).card =
          (Finset.univ.filter (fun i : Fin (L - 1) => P_out (st S ⟨i.1, by omega⟩))).card := by
        rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      by_cases hp : P_out (st S ⟨L - 1, by omega⟩)
      · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem hnotmem, himg]
      · rw [if_neg hp, if_neg hp, himg, add_zero]
    have hs1 := hsum c
    have hs2 := hsum (c - 1)
    by_cases hc : c = 0 <;> by_cases hp : P_out (st S ⟨L - 1, by omega⟩)
    · rw [if_pos hc] at hLHS; rw [if_pos hp] at hRHS
      refine ⟨by omega, ?_⟩
      dsimp only [P_out, L] at hp
      exact ⟨fun _ => hp, fun _ => hc⟩
    · rw [if_pos hc] at hLHS; rw [if_neg hp] at hRHS; omega
    · rw [if_neg hc] at hLHS; rw [if_pos hp] at hRHS; omega
    · rw [if_neg hc] at hLHS; rw [if_neg hp] at hRHS
      refine ⟨by omega, ?_⟩
      dsimp only [P_out, L] at hp
      exact ⟨fun h => absurd h hc, fun h => absurd h hp⟩
  refine ⟨?_, hge1, hle, ?_⟩
  · intro d
    have h1 := (hbal 1).1
    have h2 := (hbal 2).1
    have h3 := (hbal 3).1
    have h4 := (hbal 4).1
    have h5 := (hbal 5).1
    rw [show (1 : ZMod 6) - 1 = 0 by decide] at h1
    rw [show (2 : ZMod 6) - 1 = 1 by decide] at h2
    rw [show (3 : ZMod 6) - 1 = 2 by decide] at h3
    rw [show (4 : ZMod 6) - 1 = 3 by decide] at h4
    rw [show (5 : ZMod 6) - 1 = 4 by decide] at h5
    fin_cases d
    · rfl
    · exact h1
    · exact h2.trans h1
    · exact h3.trans (h2.trans h1)
    · exact h4.trans (h3.trans (h2.trans h1))
    · exact h5.trans (h4.trans (h3.trans (h2.trans h1)))
  · have h0 := (hbal 0).2.mp rfl
    simpa [show (0 : ZMod 6) - 1 = 5 by decide] using h0

/-! ### Part 2: Case `k = n` (all `L`s) has count 1 -/

private lemma card_meander_all_L (n : ℕ) :
    (Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
      IsMeander n S ∧ cntState S (true, 0) = n + 1)).card = 1 := by
  have huniq : Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
      IsMeander n S ∧ cntState S (true, 0) = n + 1) = {fun _ => true} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hM, hx0⟩
      have hst := meander_structure hM
      funext i
      by_contra hne
      have hfalse : S i = false := by cases h : S i <;> simp_all
      have hy0 : cntState S (false, dirAt S i.1) = 0 := by
        have h1 := cntState_add_dir S (dirAt S i.1)
        rw [hM.2 (dirAt S i.1), hst.1 (dirAt S i.1), hx0] at h1
        omega
      have hpos : 0 < cntState S (false, dirAt S i.1) :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [st, hfalse]⟩⟩
      omega
    · rintro rfl
      have hdir : ∀ i : ℕ, i < 6 * (n + 1) → dirAt (fun _ : Fin (6 * (n + 1)) => true) i = (i : ZMod 6) := by
        intro i
        induction i with
        | zero => intro _; simp [dirAt]
        | succ i ih =>
          intro hi
          unfold dirAt
          rw [dif_pos hi, ih (by omega)]
          simp [Nat.cast_add]
      have hcard_d : ∀ d : ZMod 6,
          (Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
            dirAt (fun _ : Fin (6 * (n + 1)) => true) i.1 = d)).card = n + 1 := by
        intro d
        have hbij : Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
            dirAt (fun _ : Fin (6 * (n + 1)) => true) i.1 = d) =
            (Finset.univ : Finset (Fin (n + 1))).image
              (fun q : Fin (n + 1) => ⟨6 * q.1 + d.val, by have := q.2; have := d.val_lt; omega⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hdir i.1 i.2]
          constructor
          · intro h
            refine ⟨⟨i.1 / 6, by omega⟩, Fin.ext ?_⟩
            have hmod : i.1 % 6 = d.val := by
              have h1 : ((i.1 : ZMod 6).val) = d.val := congrArg ZMod.val h
              rwa [ZMod.val_natCast] at h1
            dsimp; omega
          · rintro ⟨q, rfl⟩
            dsimp
            have h1 : ((6 * q.1 + d.val : ℕ) : ZMod 6) = (d.val : ZMod 6) := by
              push_cast
              have h6 : (6 : ZMod 6) = 0 := by decide
              rw [h6, zero_mul, zero_add]
            rw [h1, ZMod.natCast_zmod_val]
        rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
          have := congrArg Fin.val hab; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
      refine ⟨⟨rfl, hcard_d⟩, ?_⟩
      unfold cntState
      have heq : Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st (fun _ => true) i = (true, 0)) =
          Finset.univ.filter (fun i : Fin (6 * (n + 1)) => dirAt (fun _ : Fin (6 * (n + 1)) => true) i.1 = 0) := by
        ext i; simp [st]
      rw [heq, hcard_d 0]
  rw [huniq, Finset.card_singleton]

/-! ### Part 3: Arborescences and BEST bijection for fixed `0 ≤ k < n` -/

/-- Out-degree of each state in a meander with `k + 1` visits to each `L_d` and `n - k` to each `R_d`. -/
private def deg (n k : ℕ) : State → ℕ
  | (true, _)  => k + 1
  | (false, _) => n - k

private lemma deg_pos {n k : ℕ} (hk : k < n) (v : State) : 1 ≤ deg n k v := by
  rcases v with ⟨_ | _, d⟩ <;> simp only [deg] <;> omega

private lemma sum_deg {n k : ℕ} (hk : k < n) : ∑ v : State, deg n k v = 6 * (n + 1) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, deg, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  omega

/-- The 11 non-root states encoded as `Fin 11`:
`0..4` = `(true, 1..5)`, `5..10` = `(false, 0..5)`. -/
private def nonRootState : Fin 11 → State
  | ⟨0, _⟩  => (true, 1)
  | ⟨1, _⟩  => (true, 2)
  | ⟨2, _⟩  => (true, 3)
  | ⟨3, _⟩  => (true, 4)
  | ⟨4, _⟩  => (true, 5)
  | ⟨5, _⟩  => (false, 0)
  | ⟨6, _⟩  => (false, 1)
  | ⟨7, _⟩  => (false, 2)
  | ⟨8, _⟩  => (false, 3)
  | ⟨9, _⟩  => (false, 4)
  | ⟨10, _⟩ => (false, 5)

/-- Functional step map on `State` induced by an 11-bit last-exit choice `T : Fin 11 → Bool`. -/
private def stepT (T : Fin 11 → Bool) : State → State
  | (true, d) =>
    if d = 0 then startState
    else if d = 1 then nextState (true, 1) (T 0)
    else if d = 2 then nextState (true, 2) (T 1)
    else if d = 3 then nextState (true, 3) (T 2)
    else if d = 4 then nextState (true, 4) (T 3)
    else nextState (true, 5) (T 4)
  | (false, d) =>
    if d = 0 then nextState (false, 0) (T 5)
    else if d = 1 then nextState (false, 1) (T 6)
    else if d = 2 then nextState (false, 2) (T 7)
    else if d = 3 then nextState (false, 3) (T 8)
    else if d = 4 then nextState (false, 4) (T 9)
    else nextState (false, 5) (T 10)

private def isArb (T : Fin 11 → Bool) : Bool :=
  decide (∀ v : State, (stepT T)^[12] v = startState)

private lemma isArb_iff (T : Fin 11 → Bool) :
    isArb T = true ↔ ∀ v : State, (stepT T)^[12] v = startState :=
  decide_eq_true_iff

private def cntTrue {m : ℕ} (f : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => f j = true)).card

/-- Last-exit 7-bit choice extracted from a full local exit profile `P`. -/
private def lastExits {n k : ℕ} (hk : k < n) (P : ∀ v : State, Fin (deg n k v) → Bool) :
    Fin 11 → Bool :=
  fun i => P (nonRootState i) ⟨deg n k (nonRootState i) - 1, by have := deg_pos hk (nonRootState i); omega⟩

/-- Local exit stack profile for `(n, k)` (`k < n`):
at each state `v`, a list of `deg n k v` exit bits satisfying flow balance and arborescence. -/
private def IsValidStack {n k : ℕ} (hk : k < n) (P : ∀ v : State, Fin (deg n k v) → Bool) : Prop :=
  (∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) ∧
  isArb (lastExits hk P) = true

private instance {n k : ℕ} (hk : k < n) (P : ∀ v : State, Fin (deg n k v) → Bool) :
    Decidable (IsValidStack hk P) := by
  unfold IsValidStack; infer_instance

/-- Closing transition bit at step `i` of a meander `S` (wraps last step back to `(true, 0)`). -/
private def closeBit {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (i : Fin (6 * (n + 1))) : Bool :=
  if h : i.1 + 1 < 6 * (n + 1) then
    xor (S i) (S ⟨i.1 + 1, h⟩)
  else
    xor (S i) true

private lemma nextState_closeBit {n : ℕ} {S : Fin (6 * (n + 1)) → Bool} (hM : IsMeander n S)
    (i : Fin (6 * (n + 1))) :
    nextState (st S i) (closeBit S i) =
      if h : i.1 + 1 < 6 * (n + 1) then st S ⟨i.1 + 1, h⟩ else startState := by
  unfold closeBit
  split_ifs with h
  · exact (st_succ S h).symm
  · have hlast : i = ⟨6 * (n + 1) - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
    rw [hlast]
    have hend := (meander_structure hM).2.2.2
    rcases hend with h1 | h2
    · rw [h1]; have hS : S ⟨6 * (n + 1) - 1, by omega⟩ = true := congrArg Prod.fst h1
      rw [hS]; decide
    · rw [h2]; have hS : S ⟨6 * (n + 1) - 1, by omega⟩ = false := congrArg Prod.fst h2
      rw [hS]; decide

/-- Sorted list of visit indices to state `v` in a word `S`. -/
private def visitList {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) : List (Fin (6 * (n + 1))) :=
  (List.finRange (6 * (n + 1))).filter (fun i => decide (st S i = v))

private lemma visitList_sorted {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) :
    (visitList S v).Pairwise (· < ·) := by
  unfold visitList
  exact List.Pairwise.filter _ (List.pairwise_lt_finRange (6 * (n + 1)))

private lemma visitList_length {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) :
    (visitList S v).length = cntState S v := by
  unfold cntState
  rw [← List.toFinset_card_of_nodup ((visitList_sorted S v).imp ne_of_lt)]
  congr 1; ext i
  simp [visitList, List.mem_finRange]

private lemma mem_visitList {n : ℕ} (S : Fin (6 * (n + 1)) → Bool) (v : State) (i : Fin (6 * (n + 1))) :
    i ∈ visitList S v ↔ st S i = v := by
  simp [visitList, List.mem_finRange]

/-- Forward map: extract the local exit stack profile from a meander `S` with `cntState S (true, 0) = k + 1`. -/
private def meanderToStack {n k : ℕ} (hk : k < n) (S : Fin (6 * (n + 1)) → Bool)
    (hdeg : ∀ v : State, cntState S v = deg n k v) :
    ∀ v : State, Fin (deg n k v) → Bool :=
  fun v j =>
    closeBit S ((visitList S v)[j.1]'(by rw [visitList_length, hdeg v]; exact j.2))

/-- Helper: every element of a strictly increasing list is ≤ its last element. -/
private lemma list_le_last_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ (l : List α) (hl : l.Pairwise (· < ·)) (hpos : 0 < l.length) (x : α),
      x ∈ l → x ≤ l[l.length - 1] := by
  intro l
  induction l with
  | nil => intro _ hpos; simp at hpos
  | cons a tl ih =>
    intro hl hpos x hx
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hx
      subst hx; simp
    | cons b tl' =>
      rw [List.pairwise_cons] at hl
      simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
      rcases List.mem_cons.mp hx with rfl | hmem
      · have hlt := hl.1 (b :: tl')[(b :: tl').length - 1] (List.getElem_mem _)
        exact le_of_lt hlt
      · exact ih hl.2 (by simp) x hmem

private lemma cntState_eq_deg {n k : ℕ} {S : Fin (6 * (n + 1)) → Bool}
    (hM : IsMeander n S) (hx0 : cntState S (true, 0) = k + 1) :
    ∀ v : State, cntState S v = deg n k v := by
  have hst := meander_structure hM
  rintro ⟨_ | _, d⟩
  · have hsum := cntState_add_dir S d
    rw [hM.2 d, hst.1 d, hx0] at hsum
    simp only [deg]; omega
  · rw [hst.1 d, hx0]; rfl

private lemma zmod6_cases (d : ZMod 6) :
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
  revert d; decide

/-- General step-map equality for `lastExits` of any stack profile `P`. -/
private lemma stepT_lastExits_eq_general {n k : ℕ} (hk : k < n)
    (P : ∀ v : State, Fin (deg n k v) → Bool) (v : State) (hv : v ≠ startState) :
    stepT (lastExits hk P) v =
      nextState v (P v ⟨deg n k v - 1, by have := deg_pos hk v; omega⟩) := by
  rcases v with ⟨_ | _, d⟩
  · rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  · rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hv
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl]
    · dsimp only [stepT, lastExits, nonRootState]; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]

/-- The forward map `meanderToStack` always produces a valid stack profile! -/
private lemma meanderToStack_valid {n k : ℕ} (hk : k < n) {S : Fin (6 * (n + 1)) → Bool}
    (hM : IsMeander n S) (hx0 : cntState S (true, 0) = k + 1) :
    IsValidStack hk (meanderToStack hk S (cntState_eq_deg hM hx0)) := by
  have hdeg := cntState_eq_deg hM hx0
  let P := meanderToStack hk S hdeg
  constructor
  · -- Flow balance: cntTrue (P (false, d)) = cntTrue (P (true, d - 1))
    -- Express cntTrue (P v) as #{i | st S i = v ∧ closeBit S i = true}
    have hcnt_eq : ∀ v : State, cntTrue (P v) =
        (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v ∧ closeBit S i = true)).card := by
      intro v
      unfold cntTrue P meanderToStack
      refine Finset.card_bij (fun j _ => (visitList S v)[j.1]'(by rw [visitList_length, hdeg v]; exact j.2)) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨(mem_visitList S v _).mp (List.getElem_mem _), hj⟩
      · intro j₁ _ j₂ _ heq
        have hnd : (visitList S v).Nodup := (visitList_sorted S v).imp ne_of_lt
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hmem := (mem_visitList S v i).mpr hi.1
        rcases List.getElem_of_mem hmem with ⟨idx, hidx, hget⟩
        refine ⟨⟨idx, by rw [visitList_length, hdeg v] at hidx; exact hidx⟩, ?_, hget⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hget, hi.2]
    have hcnt_false : ∀ v : State,
        (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v ∧ closeBit S i = false)).card +
        cntTrue (P v) = deg n k v := by
      intro v
      rw [hcnt_eq v, ← Finset.card_union_of_disjoint]
      · have hu : Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v ∧ closeBit S i = false) ∪
            Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v ∧ closeBit S i = true) =
            Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = v) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases closeBit S i <;> simp
        rw [hu]; exact hdeg v
      · rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2.2] at h2; cases h2.2.2
    -- In the closed walk, #{i | nextState (st S i) (closeBit S i) = (true, d)} = cntState S (true, d) = k + 1
    intro d
    let nxt : Fin (6 * (n + 1)) → Fin (6 * (n + 1)) :=
      fun i => if h : i.1 + 1 < 6 * (n + 1) then ⟨i.1 + 1, h⟩ else ⟨0, by omega⟩
    have hnxt_bij : Function.Bijective nxt := by
      refine ⟨fun a b hab => ?_, fun j => ?_⟩
      · simp only [nxt] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
        · have := congrArg Fin.val hab; dsimp at this; omega
        · have := congrArg Fin.val hab; dsimp at this; omega
        · exact Fin.ext (by have := a.2; have := b.2; omega)
      · by_cases hj : j.1 = 0
        · refine ⟨⟨6 * (n + 1) - 1, by omega⟩, ?_⟩
          simp only [nxt, show ¬(6 * (n + 1) - 1 + 1 < 6 * (n + 1)) by omega, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
          simp only [nxt, show j.1 - 1 + 1 < 6 * (n + 1) by have := j.2; omega, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
    have hst_nxt : ∀ i : Fin (6 * (n + 1)), st S (nxt i) = nextState (st S i) (closeBit S i) := by
      intro i
      rw [nextState_closeBit hM i]
      simp only [nxt]
      split_ifs with h
      · rfl
      · exact st_zero hM.1
    have hin_card : (Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
        nextState (st S i) (closeBit S i) = (true, d))).card = k + 1 := by
      have h1 : (Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
          nextState (st S i) (closeBit S i) = (true, d))).card =
          (Finset.univ.filter (fun j : Fin (6 * (n + 1)) => st S j = (true, d))).card := by
        refine Finset.card_bij (fun i _ => nxt i) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [hst_nxt i]; exact hi
        · intro a _ b _ h; exact hnxt_bij.1 h
        · intro j hj; rcases hnxt_bij.2 j with ⟨i, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨i, by rw [← hst_nxt i]; exact hj, rfl⟩
      rw [h1]; exact hdeg (true, d)
    have hpre : Finset.univ.filter (fun i : Fin (6 * (n + 1)) =>
        nextState (st S i) (closeBit S i) = (true, d)) =
        Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = (true, d - 1) ∧ closeBit S i = false) ∪
        Finset.univ.filter (fun i : Fin (6 * (n + 1)) => st S i = (false, d) ∧ closeBit S i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hst_i : st S i with ⟨_ | _, e⟩ <;> cases hcb : closeBit S i <;>
        simp [nextState]
      constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring
    rw [hpre, Finset.card_union_of_disjoint] at hin_card
    · rw [← hcnt_eq (false, d)] at hin_card
      have hcf := hcnt_false (true, d - 1)
      simp only [deg] at hcf
      exact Nat.add_left_cancel (hin_card.trans hcf.symm)
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2.1] at h2; cases h2.2.1
  · -- Arborescence: lastVisit strictly increases along stepT until startState!
    rw [isArb_iff]
    let lastIdx : State → ℕ := fun v =>
      ((visitList S v)[deg n k v - 1]'(by rw [visitList_length, hdeg v]; have := deg_pos hk v; omega)).1
    have hinc : ∀ v : State, v ≠ startState →
        stepT (lastExits hk P) v = startState ∨ lastIdx v < lastIdx (stepT (lastExits hk P) v) := by
      intro v hv
      rw [stepT_lastExits_eq_general hk P v hv]
      set i : Fin (6 * (n + 1)) :=
        (visitList S v)[deg n k v - 1]'(by rw [visitList_length, hdeg v]; have := deg_pos hk v; omega)
      have hst_i : st S i = v := (mem_visitList S v i).mp (List.getElem_mem _)
      have hcb : P v ⟨deg n k v - 1, by have := deg_pos hk v; omega⟩ = closeBit S i := rfl
      rw [hcb, ← hst_i, nextState_closeBit hM i]
      split_ifs with hlt
      · right
        set w := st S ⟨i.1 + 1, hlt⟩
        have hmem_w : (⟨i.1 + 1, hlt⟩ : Fin (6 * (n + 1))) ∈ visitList S w :=
          (mem_visitList S w _).mpr rfl
        have hle := list_le_last_of_pairwise_lt (visitList S w) (visitList_sorted S w)
          (by rw [visitList_length, hdeg w]; exact deg_pos hk w) _ hmem_w
        have hlen_w : (visitList S w).length - 1 = deg n k w - 1 := by rw [visitList_length, hdeg w]
        have hle' : i.1 + 1 ≤ lastIdx w := by
          have h1 : i.1 + 1 ≤ ((visitList S w)[(visitList S w).length - 1]'(by rw [visitList_length, hdeg w]; have := deg_pos hk w; omega)).1 :=
            Fin.le_def.mp hle
          simpa only [lastIdx, hlen_w] using h1
        have hlv : lastIdx (st S i) = i.1 := by rw [hst_i]
        rw [hlv]
        omega
      · left; rfl
    -- Show every v reaches startState in <= 8 steps (by Pigeonhole on 8 states + strict monotonicity of lastIdx!)
    have hstep_root : stepT (lastExits hk P) startState = startState := by
      simp [stepT, startState]
    have hiter_root : ∀ m : ℕ, (stepT (lastExits hk P))^[m] startState = startState := by
      intro m; induction m with | zero => rfl | succ m ih => simp [Function.iterate_succ_apply', ih, hstep_root]
    intro v
    by_contra hne12
    -- Then for all j <= 8, (stepT)^[j] v ≠ startState
    have hall_ne : ∀ j ≤ 12, (stepT (lastExits hk P))^[j] v ≠ startState := by
      intro j hj heq
      have : (stepT (lastExits hk P))^[12] v = startState := by
        rw [show (12 : ℕ) = (12 - j) + j by omega, Function.iterate_add_apply, heq, hiter_root]
      exact hne12 this
    -- Therefore lastIdx ((stepT)^[j] v) is strictly increasing on j ∈ Fin 13, so all 9 states are distinct!
    have hmono : ∀ j < 12,
        lastIdx ((stepT (lastExits hk P))^[j] v) < lastIdx ((stepT (lastExits hk P))^[j + 1] v) := by
      intro j hj
      rw [Function.iterate_succ_apply']
      rcases hinc _ (hall_ne j (by omega)) with h0 | hlt
      · exact absurd h0 (by simpa [Function.iterate_succ_apply'] using hall_ne (j + 1) (by omega))
      · exact hlt
    have hinj : Function.Injective (fun j : Fin 13 => (stepT (lastExits hk P))^[j.1] v) := by
      have hsm : StrictMono (fun j : Fin 13 => lastIdx ((stepT (lastExits hk P))^[j.1] v)) := by
        intro a b hab
        have hlt_nat : ∀ d : ℕ, a.1 + d + 1 ≤ 12 →
            lastIdx ((stepT (lastExits hk P))^[a.1] v) <
            lastIdx ((stepT (lastExits hk P))^[a.1 + d + 1] v) := by
          intro d
          induction d with
          | zero => intro h8; exact hmono a.1 (by omega)
          | succ d ih =>
            intro h8
            exact lt_trans (ih (by omega)) (hmono (a.1 + d + 1) (by omega))
        have h := hlt_nat (b.1 - a.1 - 1) (by have := b.2; omega)
        have heq : a.1 + (b.1 - a.1 - 1) + 1 = b.1 := by omega
        rwa [heq] at h
      intro a b hab
      exact hsm.injective (congrArg lastIdx hab)
    have hcard := Fintype.card_le_of_injective _ hinj
    have hcard12 : Fintype.card State = 12 := by decide
    simp only [Fintype.card_fin, hcard12] at hcard
    omega

/-- Greedy walk simulator for a local exit profile `P`:
returns `(currentState, pointers)` after `t` steps from `startState`. -/
private def simStep {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (st_ptr : State × (State → ℕ)) : State × (State → ℕ) :=
  let v := st_ptr.1
  let ptr := st_ptr.2
  if h : ptr v < deg n k v then
    (nextState v (P v ⟨ptr v, h⟩), Function.update ptr v (ptr v + 1))
  else
    st_ptr

private def simWalk {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool) :
    ℕ → State × (State → ℕ)
  | 0 => (startState, fun _ => 0)
  | t + 1 => simStep P (simWalk P t)

/-- Number of edges from `u` to `w` used among the first `m` entries of `P u`. -/
private def edgeUsed {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (u w : State) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin (deg n k u) => j.1 < m ∧ nextState u (P u j) = w)).card

private def inUsed {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (ptr : State → ℕ) (w : State) : ℕ :=
  ∑ u : State, edgeUsed P u w (ptr u)

/-- Total incoming edges to `w` in a flow-balanced stack profile equals `deg n k w`. -/
private lemma inTotal_eq_deg {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hbal : ∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) (w : State) :
    inUsed P (fun u => deg n k u) w = deg n k w := by
  have hfalse : ∀ v : State,
      (Finset.univ.filter (fun j : Fin (deg n k v) => P v j = false)).card + cntTrue (P v) = deg n k v := by
    intro v
    unfold cntTrue
    rw [← Finset.card_union_of_disjoint]
    · have hu : Finset.univ.filter (fun j : Fin (deg n k v) => P v j = false) ∪
          Finset.univ.filter (fun j : Fin (deg n k v) => P v j = true) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases P v j <;> simp
      rw [hu, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
  have hedge_lt : ∀ u : State, edgeUsed P u w (deg n k u) =
      (Finset.univ.filter (fun j : Fin (deg n k u) => nextState u (P u j) = w)).card := by
    intro u; unfold edgeUsed; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]; intro _; exact j.2
  unfold inUsed
  simp_rw [hedge_lt]
  rcases w with ⟨_ | _, d⟩
  · -- w = (false, d): incoming from (false, d + 1) with bit false, and (true, d) with bit true
    have hsplit : ∑ u : State, (Finset.univ.filter (fun j : Fin (deg n k u) => nextState u (P u j) = (false, d))).card =
        (Finset.univ.filter (fun j : Fin (deg n k (false, d + 1)) => P (false, d + 1) j = false)).card +
        (Finset.univ.filter (fun j : Fin (deg n k (true, d)) => P (true, d) j = true)).card := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      congr 1
      · rw [Finset.sum_eq_single (d + 1)]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (false, d + 1) j <;> simp [nextState]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (false, e) j <;> simp only [nextState, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, not_false_eq_true]
          intro h; exact he (by rw [← h]; ring)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single d]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (true, d) j <;> simp [nextState]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (true, e) j <;> simp only [nextState, Prod.mk.injEq, true_and, Bool.true_eq_false, false_and, not_false_eq_true]
          intro h; exact he h
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    have h1 := hfalse (false, d + 1)
    have h2 := hbal (d + 1)
    have hsub : d + 1 - 1 = d := by ring
    rw [hsub] at h2
    simp only [deg] at h1 ⊢
    change _ + cntTrue (P (true, d)) = n - k
    rw [← h2]
    exact h1
  · -- w = (true, d): incoming from (true, d - 1) with bit false, and (false, d) with bit true
    have hsplit : ∑ u : State, (Finset.univ.filter (fun j : Fin (deg n k u) => nextState u (P u j) = (true, d))).card =
        (Finset.univ.filter (fun j : Fin (deg n k (true, d - 1)) => P (true, d - 1) j = false)).card +
        (Finset.univ.filter (fun j : Fin (deg n k (false, d)) => P (false, d) j = true)).card := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      congr 1
      · rw [Finset.sum_eq_single (d - 1)]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (true, d - 1) j <;> simp [nextState]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (true, e) j <;> simp only [nextState, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, not_false_eq_true]
          intro h; exact he (by rw [← h]; ring)
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single d]
        · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases P (false, d) j <;> simp [nextState]
        · intro e _ he
          apply Finset.card_eq_zero.mpr; rw [Finset.filter_eq_empty_iff]; intro j _
          cases P (false, e) j <;> simp only [nextState, Prod.mk.injEq, true_and, Bool.false_eq_true, false_and, not_false_eq_true]
          intro h; exact he h
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit]
    have h1 := hfalse (true, d - 1)
    have h2 := hbal d
    simp only [deg] at h1 ⊢
    change _ + cntTrue (P (false, d)) = k + 1
    rw [h2]
    exact h1

private lemma edgeUsed_mono {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (u w : State) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    edgeUsed P u w m₁ ≤ edgeUsed P u w m₂ := by
  unfold edgeUsed
  exact Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨by omega, hj.2⟩

private lemma edgeUsed_succ {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool)
    (u w : State) {m : ℕ} (hm : m < deg n k u) :
    edgeUsed P u w (m + 1) = edgeUsed P u w m + if nextState u (P u ⟨m, hm⟩) = w then 1 else 0 := by
  unfold edgeUsed
  have hset : Finset.univ.filter (fun j : Fin (deg n k u) => j.1 < m + 1 ∧ nextState u (P u j) = w) =
      if nextState u (P u ⟨m, hm⟩) = w then
        insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin (deg n k u) => j.1 < m ∧ nextState u (P u j) = w))
      else
        Finset.univ.filter (fun j : Fin (deg n k u) => j.1 < m ∧ nextState u (P u j) = w) := by
    split_ifs with hnext
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hjm : j.1 = m
        · exact Or.inl hjm
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (hjm | ⟨h1, h2⟩)
        · have hj : j = ⟨m, hm⟩ := Fin.ext hjm
          subst hj; exact ⟨by omega, hnext⟩
        · exact ⟨by omega, h2⟩
    · ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hge
        have hj : j = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        rw [hj] at h2; exact hnext h2
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [hset]
  split_ifs with hnext
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

/-- Key invariant of `simWalk P t` for any valid stack profile `P` and `t ≤ 6 * (n + 1)`:
it NEVER gets stuck before `6 * (n + 1)`, maintains pointer balance, and finishes at `startState`
with every pointer equal to `deg n k v`. -/
private lemma simWalk_invariant {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) :
    ∀ t : ℕ, t ≤ 6 * (n + 1) →
      let cur := (simWalk P t).1
      let ptr := (simWalk P t).2
      (∀ v : State, ptr v ≤ deg n k v) ∧
      (∑ v : State, ptr v = t) ∧
      (∀ w : State, inUsed P ptr w + (if w = startState then 1 else 0) =
        ptr w + (if w = cur then 1 else 0)) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun v => Nat.zero_le _, by simp [simWalk], fun w => ?_⟩
    simp only [simWalk, inUsed, edgeUsed, Nat.not_lt_zero, false_and, Finset.filter_false,
      Finset.card_empty, Finset.sum_const_zero, zero_add]
    rfl
  | succ t ih =>
    intro ht
    obtain ⟨hle, hsum, hbal_w⟩ := ih (by omega)
    set cur := (simWalk P t).1
    set ptr := (simWalk P t).2
    -- Prove ptr cur < deg n k cur!
    have hlt_cur : ptr cur < deg n k cur := by
      by_contra hge
      have heq_cur : ptr cur = deg n k cur := le_antisymm (hle cur) (by omega)
      by_cases hroot : cur = startState
      · -- If cur = startState and ptr startState = deg startState, arborescence forces ALL ptr v = deg v!
        have hall_full : ∀ m : ℕ, ∀ v : State, (stepT (lastExits hk P))^[m] v = startState →
            ptr v = deg n k v := by
          intro m
          induction m with
          | zero => intro v hv; simp at hv; rw [hv, ← hroot]; exact heq_cur
          | succ m ihm =>
            intro v hv
            by_cases hv0 : v = startState
            · rw [hv0, ← hroot]; exact heq_cur
            · set w := stepT (lastExits hk P) v
              have hw_full : ptr w = deg n k w := ihm w (by simpa [Function.iterate_succ_apply] using hv)
              have hin_w : inUsed P ptr w = deg n k w := by
                have hb := hbal_w w
                rw [hroot, hw_full] at hb; omega
              have htot_w := inTotal_eq_deg hk hP.1 w
              have heq_in : ∑ u : State, edgeUsed P u w (ptr u) =
                  ∑ u : State, edgeUsed P u w (deg n k u) := by
                rw [← inUsed, ← inUsed, hin_w, htot_w]
              have hle_each : ∀ u ∈ (Finset.univ : Finset State),
                  edgeUsed P u w (ptr u) ≤ edgeUsed P u w (deg n k u) :=
                fun u _ => edgeUsed_mono P u w (hle u)
              have heq_v : edgeUsed P v w (ptr v) = edgeUsed P v w (deg n k v) :=
                (Finset.sum_eq_sum_iff_of_le hle_each).mp heq_in v (Finset.mem_univ v)
              -- Show that stepT (lastExits hk P) v = nextState v (P v (deg v - 1))
              have hstep_v : w = nextState v (P v ⟨deg n k v - 1, by have := deg_pos hk v; omega⟩) :=
                stepT_lastExits_eq_general hk P v hv0
              -- Since the last entry deg v - 1 goes to w, if ptr v < deg v then edgeUsed P v w (ptr v) < edgeUsed P v w (deg v)!
              by_contra hne_v
              have hlt_v : ptr v < deg n k v := lt_of_le_of_ne (hle v) hne_v
              have h1 : edgeUsed P v w (ptr v) ≤ edgeUsed P v w (deg n k v - 1) :=
                edgeUsed_mono P v w (by omega)
              have h2 : edgeUsed P v w (deg n k v) = edgeUsed P v w (deg n k v - 1) + 1 := by
                have hpos := deg_pos hk v
                have hrew : deg n k v = (deg n k v - 1) + 1 := by omega
                conv_lhs => rw [hrew]
                rw [edgeUsed_succ P v w (by omega)]
                simp [hstep_v]
              omega
        have hall : ∀ v : State, ptr v = deg n k v := fun v =>
          hall_full 12 v ((isArb_iff _).mp hP.2 v)
        have hsum_full : ∑ v : State, ptr v = 6 * (n + 1) := by
          simp_rw [hall]; exact sum_deg hk
        omega
      · -- If cur ≠ startState, inUsed P ptr cur ≤ deg n k cur = ptr cur, contradicting hbal_w cur!
        have hb := hbal_w cur
        rw [if_neg hroot, if_pos rfl, add_zero] at hb
        have hin_le : inUsed P ptr cur ≤ deg n k cur := by
          rw [← inTotal_eq_deg hk hP.1 cur]
          exact Finset.sum_le_sum fun u _ => edgeUsed_mono P u cur (hle u)
        omega
    -- Now unfold simWalk (t + 1) = simStep P (cur, ptr) with dif_pos hlt_cur!
    have hstep_eq : simWalk P (t + 1) =
        (nextState cur (P cur ⟨ptr cur, hlt_cur⟩), Function.update ptr cur (ptr cur + 1)) := by
      simp only [simWalk, simStep, cur, ptr, dif_pos hlt_cur]
    rw [hstep_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro v
      by_cases hv : v = cur
      · subst hv; simp; omega
      · simp [hv]; exact hle v
    · rw [Finset.sum_update_of_mem (Finset.mem_univ cur), Finset.sdiff_singleton_eq_erase]
      have h1 := Finset.add_sum_erase Finset.univ ptr (Finset.mem_univ cur)
      rw [hsum] at h1
      omega
    · intro w
      dsimp only
      have hin_upd : inUsed P (Function.update ptr cur (ptr cur + 1)) w =
          inUsed P ptr w + if nextState cur (P cur ⟨ptr cur, hlt_cur⟩) = w then 1 else 0 := by
        unfold inUsed
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ cur),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ cur)]
        simp only [Function.update_self]
        rw [edgeUsed_succ P cur w hlt_cur]
        have hrest : ∑ x ∈ Finset.univ.erase cur, edgeUsed P x w (Function.update ptr cur (ptr cur + 1) x) =
            ∑ x ∈ Finset.univ.erase cur, edgeUsed P x w (ptr x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
        rw [hrest]; omega
      rw [hin_upd]
      have hb := hbal_w w
      set nxt := nextState cur (P cur ⟨ptr cur, hlt_cur⟩)
      by_cases hw1 : w = cur <;> by_cases hw2 : w = nxt
      · rw [hw1] at hb hw2 ⊢
        rw [if_pos rfl] at hb
        rw [Function.update_self, if_pos hw2, if_pos hw2.symm]; omega
      · rw [hw1] at hb hw2 ⊢
        rw [if_pos rfl] at hb
        rw [Function.update_self, if_neg hw2, if_neg (Ne.symm hw2)]; omega
      · rw [if_neg hw1] at hb
        rw [Function.update_of_ne hw1, if_pos hw2, if_pos hw2.symm]; omega
      · rw [if_neg hw1] at hb
        rw [Function.update_of_ne hw1, if_neg hw2, if_neg (Ne.symm hw2)]; omega

/-- Backward map: build a meander word `S` from a valid stack profile `P`. -/
private def stackToMeander {n k : ℕ} (P : ∀ v : State, Fin (deg n k v) → Bool) :
    Fin (6 * (n + 1)) → Bool :=
  fun i => (simWalk P i.1).1.1

private lemma simWalk_step_eq {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) {t : ℕ} (ht : t < 6 * (n + 1)) :
    ∃ hlt : (simWalk P t).2 (simWalk P t).1 < deg n k (simWalk P t).1,
      simWalk P (t + 1) =
        (nextState (simWalk P t).1 (P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt⟩),
         Function.update (simWalk P t).2 (simWalk P t).1 ((simWalk P t).2 (simWalk P t).1 + 1)) := by
  have hinv := simWalk_invariant hk hP t (by omega)
  have hinv1 := simWalk_invariant hk hP (t + 1) (by omega)
  have hlt : (simWalk P t).2 (simWalk P t).1 < deg n k (simWalk P t).1 := by
    by_contra hge
    have hsame : simWalk P (t + 1) = simWalk P t := by
      simp [simWalk, simStep, hge]
    have hs0 := hinv.2.1
    have hs1 := hinv1.2.1
    rw [hsame] at hs1
    omega
  exact ⟨hlt, by simp [simWalk, simStep, dif_pos hlt]⟩

/-- The state sequence of `stackToMeander P` matches `(simWalk P i.1).1`! -/
private lemma st_stackToMeander {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) (i : Fin (6 * (n + 1))) :
    st (stackToMeander P) i = (simWalk P i.1).1 := by
  rcases i with ⟨t, ht⟩
  induction t with
  | zero => simp [st, stackToMeander, dirAt, simWalk, startState]
  | succ t ih =>
    rw [st_succ (stackToMeander P) ht, ih (by omega)]
    obtain ⟨hlt, hstep⟩ := simWalk_step_eq hk hP (by omega : t < 6 * (n + 1))
    have hfst : (stackToMeander P ⟨t + 1, ht⟩) =
        xor (simWalk P t).1.1 (P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt⟩) := by
      simp only [stackToMeander, hstep, nextState_fst]
    have hxor : xor (stackToMeander P ⟨t, by omega⟩) (stackToMeander P ⟨t + 1, ht⟩) =
        P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt⟩ := by
      rw [hfst]; simp only [stackToMeander]
      cases (simWalk P t).1.1 <;> cases P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt⟩ <;> rfl
    rw [hxor, hstep]

/-- At step `t ≤ 4*(n+1)`, `ptr v` equals the number of visits to `v` strictly before `t`. -/
private lemma simWalk_ptr_eq_visits {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) (t : ℕ) (ht : t ≤ 6 * (n + 1)) (v : State) :
    (simWalk P t).2 v = (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => i.1 < t ∧ (simWalk P i.1).1 = v)).card := by
  induction t with
  | zero => simp [simWalk]
  | succ t ih =>
    obtain ⟨hlt, hstep⟩ := simWalk_step_eq hk hP (by omega : t < 6 * (n + 1))
    rw [hstep]
    have hset : Finset.univ.filter (fun i : Fin (6 * (n + 1)) => i.1 < t + 1 ∧ (simWalk P i.1).1 = v) =
        if (simWalk P t).1 = v then
          insert ⟨t, by omega⟩ (Finset.univ.filter (fun i : Fin (6 * (n + 1)) => i.1 < t ∧ (simWalk P i.1).1 = v))
        else
          Finset.univ.filter (fun i : Fin (6 * (n + 1)) => i.1 < t ∧ (simWalk P i.1).1 = v) := by
      split_ifs with hv
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hit : i.1 = t
          · exact Or.inl hit
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (hit | ⟨h1, h2⟩)
          · have hi_eq : i = ⟨t, by omega⟩ := Fin.ext hit; rw [hi_eq]; exact ⟨by omega, hv⟩
          · exact ⟨by omega, h2⟩
      · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          by_contra hge
          have hi_eq : i = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq] at h2; exact hv h2
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [hset]
    dsimp only
    by_cases hv : (simWalk P t).1 = v
    · rw [if_pos hv, Finset.card_insert_of_notMem (by simp), ← ih (by omega), ← hv, Function.update_self]
    · rw [if_neg hv, Function.update_of_ne (Ne.symm hv), ih (by omega)]

/-- `stackToMeander P` produces a valid meander with `cntState = deg` and is a right-inverse of `meanderToStack`. -/
private lemma stackToMeander_valid {n k : ℕ} (hk : k < n) {P : ∀ v : State, Fin (deg n k v) → Bool}
    (hP : IsValidStack hk P) :
    IsMeander n (stackToMeander P) ∧ cntState (stackToMeander P) (true, 0) = k + 1 := by
  have hinv := simWalk_invariant hk hP (6 * (n + 1)) le_rfl
  have hall_full : ∀ v : State, (simWalk P (6 * (n + 1))).2 v = deg n k v := by
    intro v
    have hsum_eq : ∑ u : State, (simWalk P (6 * (n + 1))).2 u = ∑ u : State, deg n k u := by
      rw [hinv.2.1, sum_deg hk]
    exact (Finset.sum_eq_sum_iff_of_le (fun u _ => hinv.1 u)).mp hsum_eq v (Finset.mem_univ v)
  have hcnt : ∀ v : State, cntState (stackToMeander P) v = deg n k v := by
    intro v
    rw [← hall_full v, simWalk_ptr_eq_visits hk hP (6 * (n + 1)) le_rfl v]
    unfold cntState
    congr 1; ext i
    simp [st_stackToMeander hk hP i, i.2]
  refine ⟨⟨by simp [stackToMeander, simWalk, startState], fun d => ?_⟩, by simpa [deg] using hcnt (true, 0)⟩
  rw [← cntState_add_dir, hcnt (true, d), hcnt (false, d)]
  simp only [deg]; omega

/-- Helper: cardinality of `{r : Fin m | r.1 < j}` equals `j` when `j ≤ m`. -/
private lemma card_fin_lt {m j : ℕ} (hj : j ≤ m) :
    (Finset.univ.filter (fun r : Fin m => r.1 < j)).card = j := by
  have hbij : Finset.univ.filter (fun r : Fin m => r.1 < j) =
      (Finset.univ : Finset (Fin j)).image (fun x : Fin j => ⟨x.1, by have := x.2; omega⟩) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨⟨r.1, h⟩, Fin.ext rfl⟩, fun ⟨x, heq⟩ => by rw [← heq]; exact x.2⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
    have := congrArg Fin.val hab; dsimp at this; exact this)), Finset.card_univ, Fintype.card_fin]

/-- Helper: in a strictly sorted list `l`, if `l[j] = x`, then the number of elements `< x` in `l` is `j`. -/
private lemma visitList_getElem_of_count {n k : ℕ} {S : Fin (6 * (n + 1)) → Bool}
    (hdeg : ∀ v : State, cntState S v = deg n k v) (v : State)
    (i : Fin (6 * (n + 1))) (hi : st S i = v) :
    let j := (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ st S idx = v)).card
    ∃ hj : j < deg n k v,
      (visitList S v)[j]'(by rw [visitList_length, hdeg v]; exact hj) = i := by
  have hmem : i ∈ visitList S v := (mem_visitList S v i).mpr hi
  rcases List.getElem_of_mem hmem with ⟨r, hr, hget⟩
  have hr_deg : r < deg n k v := by rw [visitList_length, hdeg v] at hr; exact hr
  have hcard : (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ st S idx = v)).card = r := by
    have hbij : (Finset.univ.filter (fun q : Fin (deg n k v) => q.1 < r)).card =
        (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ st S idx = v)).card := by
      refine Finset.card_bij
        (fun q _ => (visitList S v)[q.1]'(by rw [visitList_length, hdeg v]; exact q.2)) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        refine ⟨?_, (mem_visitList S v _).mp (List.getElem_mem _)⟩
        rw [← hget]
        exact (List.pairwise_iff_getElem.mp (visitList_sorted S v)) q.1 r
          (by rw [visitList_length, hdeg v]; exact q.2) hr hq
      · intro q₁ _ q₂ _ heq
        have hnd : (visitList S v).Nodup := (visitList_sorted S v).imp ne_of_lt
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        have hmem_idx : idx ∈ visitList S v := (mem_visitList S v idx).mpr hidx.2
        rcases List.getElem_of_mem hmem_idx with ⟨q, hq, hqget⟩
        refine ⟨⟨q, by rw [visitList_length, hdeg v] at hq; exact hq⟩, ?_, hqget⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        have hle : r ≤ q := by omega
        rcases eq_or_lt_of_le hle with rfl | hlt
        · rw [hget] at hqget; rw [hqget] at hidx; exact lt_irrefl _ hidx.1
        · have hgt := (List.pairwise_iff_getElem.mp (visitList_sorted S v)) r q hr hq hlt
          rw [hget, hqget] at hgt
          exact not_lt_of_gt hgt hidx.1
    rw [← hbij, card_fin_lt (le_of_lt hr_deg)]
  refine ⟨by rw [hcard]; exact hr_deg, ?_⟩
  simp only [hcard, hget]

/-- Round-trip 1: `meanderToStack (stackToMeander P) = P`. -/
private lemma meanderToStack_stackToMeander {n k : ℕ} (hk : k < n)
    {P : ∀ v : State, Fin (deg n k v) → Bool} (hP : IsValidStack hk P) :
    meanderToStack hk (stackToMeander P)
      (cntState_eq_deg (stackToMeander_valid hk hP).1 (stackToMeander_valid hk hP).2) = P := by
  have hval := stackToMeander_valid hk hP
  have hdeg := cntState_eq_deg hval.1 hval.2
  funext v j
  unfold meanderToStack
  set i := (visitList (stackToMeander P) v)[j.1]'(by rw [visitList_length, hdeg v]; exact j.2)
  have hi_st : st (stackToMeander P) i = v := (mem_visitList _ v i).mp (List.getElem_mem _)
  have hi_sim : (simWalk P i.1).1 = v := by rw [← st_stackToMeander hk hP i]; exact hi_st
  have hptr_eq : (simWalk P i.1).2 v = j.1 := by
    rw [simWalk_ptr_eq_visits hk hP i.1 (le_of_lt i.2) v]
    have hfilt : Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ (simWalk P idx.1).1 = v) =
        Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < i.1 ∧ st (stackToMeander P) idx = v) := by
      ext idx; simp [st_stackToMeander hk hP idx]
    rw [hfilt]
    obtain ⟨hj', hget'⟩ := visitList_getElem_of_count hdeg v i hi_st
    have hnd : (visitList (stackToMeander P) v).Nodup := (visitList_sorted _ v).imp ne_of_lt
    exact (List.Nodup.getElem_inj_iff hnd).mp hget'
  obtain ⟨hlt, hstep⟩ := simWalk_step_eq hk hP i.2
  have hbit_eq : P (simWalk P i.1).1 ⟨(simWalk P i.1).2 (simWalk P i.1).1, hlt⟩ = P v j := by
    clear hstep
    have h1 : (simWalk P i.1).1 = v := hi_sim
    revert hlt
    rw [h1]
    intro hlt
    have hfin : (⟨(simWalk P i.1).2 v, hlt⟩ : Fin (deg n k v)) = j := Fin.ext hptr_eq
    rw [hfin]
  unfold closeBit
  split_ifs with hlt_i
  · have hnext_fst : stackToMeander P ⟨i.1 + 1, hlt_i⟩ = xor v.1 (P v j) := by
      dsimp only [stackToMeander]
      rw [hstep]
      dsimp only
      rw [hbit_eq, hi_sim, nextState_fst]
    have hcur_fst : stackToMeander P i = v.1 := by
      simp only [stackToMeander, hi_sim]
    rw [hcur_fst, hnext_fst]
    cases v.1 <;> cases P v j <;> rfl
  · -- Last step: (simWalk P (6 * (n + 1))).1 = startState = (true, 0)
    have hlast_idx : i.1 + 1 = 6 * (n + 1) := by have := i.2; omega
    have hinv_end := simWalk_invariant hk hP (6 * (n + 1)) le_rfl
    have hall_full : ∀ u : State, (simWalk P (6 * (n + 1))).2 u = deg n k u := by
      intro u
      have hsum_eq : ∑ w : State, (simWalk P (6 * (n + 1))).2 w = ∑ w : State, deg n k w := by
        rw [hinv_end.2.1, sum_deg hk]
      exact (Finset.sum_eq_sum_iff_of_le (fun w _ => hinv_end.1 w)).mp hsum_eq u (Finset.mem_univ u)
    have hend_root : (simWalk P (6 * (n + 1))).1 = startState := by
      have hb := hinv_end.2.2 startState
      have hin : inUsed P (simWalk P (6 * (n + 1))).2 startState = deg n k startState := by
        have hfn : (simWalk P (6 * (n + 1))).2 = fun u => deg n k u := funext hall_full
        rw [hfn]; exact inTotal_eq_deg hk hP.1 startState
      rw [hin, hall_full startState, if_pos rfl] at hb
      by_contra hne
      rw [if_neg (Ne.symm hne)] at hb; omega
    have hstep_end : nextState v (P v j) = startState := by
      have h1 : (simWalk P (i.1 + 1)).1 = startState := by rw [hlast_idx]; exact hend_root
      rw [hstep] at h1
      dsimp only at h1
      rw [hbit_eq, hi_sim] at h1
      exact h1
    have hfst : xor v.1 (P v j) = true := by
      have := congrArg Prod.fst hstep_end
      simpa [nextState_fst, startState] using this
    have hcur_fst : stackToMeander P i = v.1 := by simp only [stackToMeander, hi_sim]
    rw [hcur_fst]
    cases h1 : v.1 <;> cases h2 : P v j <;> simp_all

/-- Round-trip 2: `stackToMeander (meanderToStack S) = S`. -/
private lemma stackToMeander_meanderToStack {n k : ℕ} (hk : k < n) {S : Fin (6 * (n + 1)) → Bool}
    (hM : IsMeander n S) (hx0 : cntState S (true, 0) = k + 1) :
    stackToMeander (meanderToStack hk S (cntState_eq_deg hM hx0)) = S := by
  have hdeg := cntState_eq_deg hM hx0
  let P := meanderToStack hk S hdeg
  have hsim : ∀ t : ℕ, t ≤ 6 * (n + 1) →
      (simWalk P t).1 = (if h : t < 6 * (n + 1) then st S ⟨t, h⟩ else startState) ∧
      ∀ v : State, (simWalk P t).2 v =
        (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t ∧ st S idx = v)).card := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨?_, fun v => by simp [simWalk]⟩
      simp only [simWalk, show (0 : ℕ) < 6 * (n + 1) by omega, ↓reduceDIte]
      exact (st_zero hM.1).symm
    | succ t ih =>
      intro ht
      obtain ⟨hcur, hptr⟩ := ih (by omega)
      have ht_lt : t < 6 * (n + 1) := by omega
      rw [dif_pos ht_lt] at hcur
      set v := st S ⟨t, ht_lt⟩
      obtain ⟨hj_lt, hget⟩ := visitList_getElem_of_count hdeg v ⟨t, ht_lt⟩ rfl
      have hptr_v : (simWalk P t).2 v =
          (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t ∧ st S idx = v)).card := hptr v
      have hlt_cur : (simWalk P t).2 (simWalk P t).1 < deg n k (simWalk P t).1 := by
        rw [hcur, hptr_v]; exact hj_lt
      have hbit : P (simWalk P t).1 ⟨(simWalk P t).2 (simWalk P t).1, hlt_cur⟩ = closeBit S ⟨t, ht_lt⟩ := by
        have h1 : (simWalk P t).1 = v := hcur
        revert hlt_cur
        rw [h1]
        intro hlt_cur
        change closeBit S ((visitList S v)[(simWalk P t).2 v]'(by rw [visitList_length, hdeg v]; exact hlt_cur)) =
          closeBit S ⟨t, ht_lt⟩
        congr 1
        simp only [hptr_v]
        exact hget
      have hstep : simWalk P (t + 1) =
          (nextState v (closeBit S ⟨t, ht_lt⟩),
           Function.update (simWalk P t).2 v ((simWalk P t).2 v + 1)) := by
        rw [simWalk, simStep, dif_pos hlt_cur, hbit, hcur]
      rw [hstep]
      refine ⟨?_, ?_⟩
      · exact nextState_closeBit hM ⟨t, ht_lt⟩
      · intro w
        dsimp only
        have hset : Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t + 1 ∧ st S idx = w) =
            if v = w then
              insert ⟨t, ht_lt⟩ (Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t ∧ st S idx = w))
            else
              Finset.univ.filter (fun idx : Fin (6 * (n + 1)) => idx.1 < t ∧ st S idx = w) := by
          split_ifs with hvw
          · ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hit : idx.1 = t
              · exact Or.inl hit
              · exact Or.inr ⟨by omega, h2⟩
            · rintro (hit | ⟨h1, h2⟩)
              · have hidx : idx = ⟨t, ht_lt⟩ := Fin.ext hit; rw [hidx]; exact ⟨by omega, hvw⟩
              · exact ⟨by omega, h2⟩
          · ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, h2⟩
              by_contra hge
              have hidx : idx = ⟨t, ht_lt⟩ := Fin.ext (by dsimp; omega)
              rw [hidx] at h2; exact hvw h2
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        rw [hset]
        by_cases hvw : v = w
        · rw [if_pos hvw, ← hvw, Function.update_self, Finset.card_insert_of_notMem (by simp), hptr v]
        · rw [if_neg hvw, Function.update_of_ne (Ne.symm hvw), hptr w]
  funext i
  unfold stackToMeander
  have h1 := (hsim i.1 (le_of_lt i.2)).1
  rw [dif_pos i.2] at h1
  rw [h1]; rfl

/-- Exact cardinality bijection between meanders with `cntState (true, 0) = k + 1` and `IsValidStack hk`. -/
private lemma card_meander_k_eq_validStack {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
      IsMeander n S ∧ cntState S (true, 0) = k + 1)).card =
    (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool => IsValidStack hk P)).card := by
  refine Finset.card_bij
    (fun S hS => meanderToStack hk S (cntState_eq_deg (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2))
    ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact meanderToStack_valid hk hS.1 hS.2
  · intro S₁ hS₁ S₂ hS₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    have h1 := stackToMeander_meanderToStack hk hS₁.1 hS₁.2
    have h2 := stackToMeander_meanderToStack hk hS₂.1 hS₂.2
    rw [← h1, ← h2, heq]
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    have hval := stackToMeander_valid hk hP
    refine ⟨stackToMeander P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, ?_⟩
    exact meanderToStack_stackToMeander hk hP

/-! ### Part 4: Counting `IsValidStack` via Vandermonde and the 32 arborescences -/

/-- Shifted binomial coefficient: number of `f : Fin (m + 1) → Bool` with `f last = bit`
and `cntTrue f = r`. -/
private def chooseShift (m r : ℕ) (bit : Bool) : ℕ :=
  if bit then (if 1 ≤ r then Nat.choose m (r - 1) else 0) else Nat.choose m r

private lemma card_fin_bool_cntTrue (m r : ℕ) :
    (Finset.univ.filter (fun f : Fin m → Bool => cntTrue f = r)).card = Nat.choose m r := by
  have hbij : (Finset.univ.filter (fun f : Fin m → Bool => cntTrue f = r)).card =
      (Finset.powersetCard r (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij (fun f _ => Finset.univ.filter (fun j => f j = true)) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hf⟩
    · intro f₁ _ f₂ _ heq
      funext j
      have hiff : f₁ j = true ↔ f₂ j = true := by
        have := Finset.ext_iff.mp heq j
        simpa using this
      cases h1 : f₁ j <;> cases h2 : f₂ j <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun j => decide (j ∈ s), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold cntTrue
        have heq : Finset.univ.filter (fun j : Fin m => decide (j ∈ s) = true) = s := by
          ext j; simp
        rw [heq, hs.2]
      · ext j; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_fin_bool_cntTrue_last (m r : ℕ) (bit : Bool) :
    (Finset.univ.filter (fun f : Fin (m + 1) → Bool =>
      cntTrue f = r ∧ f ⟨m, by omega⟩ = bit)).card = chooseShift m r bit := by
  unfold chooseShift
  let drop : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun f j => f ⟨j.1, by omega⟩
  let addBit : (Fin m → Bool) → (Fin (m + 1) → Bool) :=
    fun g j => if h : j.1 < m then g ⟨j.1, h⟩ else bit
  have hcnt_rel : ∀ f : Fin (m + 1) → Bool,
      cntTrue f = cntTrue (drop f) + if f ⟨m, by omega⟩ = true then 1 else 0 := by
    intro f
    unfold cntTrue
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        insert ⟨m, by omega⟩ ((Finset.univ : Finset (Fin m)).image (fun j : Fin m => ⟨j.1, by omega⟩)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      by_cases hj : j.1 < m
      · exact Or.inr ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
      · exact Or.inl (Fin.ext (by have := j.2; dsimp; omega))
    rw [huniv, Finset.filter_insert]
    have hnotmem : (⟨m, by omega⟩ : Fin (m + 1)) ∉
        ((Finset.univ : Finset (Fin m)).image (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 1)))).filter
          (fun j => f j = true) := by
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_and]
      rintro ⟨j, hj⟩ _; have := congrArg Fin.val hj; dsimp at this; omega
    have hinj : Function.Injective (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 1))) :=
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
    have himg : (((Finset.univ : Finset (Fin m)).image (fun j : Fin m => (⟨j.1, by omega⟩ : Fin (m + 1)))).filter
          (fun j => f j = true)).card = (Finset.univ.filter (fun j : Fin m => drop f j = true)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
    split_ifs with hlast
    · rw [Finset.card_insert_of_notMem hnotmem, himg]
    · rw [himg, add_zero]
  cases bit with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← card_fin_bool_cntTrue m r]
    refine Finset.card_bij (fun f _ => drop f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      have := hcnt_rel f; rw [hf.2] at this; simp at this; omega
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      funext j
      by_cases hj : j.1 < m
      · exact congrFun heq ⟨j.1, hj⟩
      · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
        rw [hj_eq, hf₁.2, hf₂.2]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨addBit g, ?_, by funext j; simp [drop, addBit, j.2]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlast : addBit g ⟨m, by omega⟩ = false := by simp [addBit]
      have hdrop : drop (addBit g) = g := by funext j; simp [drop, addBit, j.2]
      have := hcnt_rel (addBit g); rw [hlast, hdrop] at this; simp at this
      exact ⟨by omega, hlast⟩
  | true =>
    simp only [↓reduceIte]
    by_cases hr : 1 ≤ r
    · rw [if_pos hr, ← card_fin_bool_cntTrue m (r - 1)]
      refine Finset.card_bij (fun f _ => drop f) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        have := hcnt_rel f; rw [hf.2] at this; simp at this; omega
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        funext j
        by_cases hj : j.1 < m
        · exact congrFun heq ⟨j.1, hj⟩
        · have hj_eq : j = ⟨m, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
          rw [hj_eq, hf₁.2, hf₂.2]
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨addBit g, ?_, by funext j; simp [drop, addBit, j.2]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlast : addBit g ⟨m, by omega⟩ = true := by simp [addBit]
        have hdrop : drop (addBit g) = g := by funext j; simp [drop, addBit, j.2]
        have := hcnt_rel (addBit g); rw [hlast, hdrop] at this; simp at this
        exact ⟨by omega, hlast⟩
    · rw [if_neg hr, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _ ⟨hc, hl⟩
      have := hcnt_rel f; rw [hl] at this; simp at this; omega

/-- Vandermonde convolution for `chooseShift`:
`∑ r ∈ range (A + 2), chooseShift A r bit1 * chooseShift B r bit2`. -/
private lemma sum_chooseShift_mul (A B : ℕ) (bit1 bit2 : Bool) :
    ∑ r ∈ Finset.range (A + 2), chooseShift A r bit1 * chooseShift B r bit2 =
      match bit1, bit2 with
      | false, false => Nat.choose (A + B) A
      | false, true  => if 1 ≤ A then Nat.choose (A + B) (A - 1) else 0
      | true,  false => Nat.choose (A + B) (A + 1)
      | true,  true  => Nat.choose (A + B) A := by
  have hvand : ∀ s : ℕ, ∑ i ∈ Finset.range (s + 1), Nat.choose A i * Nat.choose B (s - i) =
      Nat.choose (A + B) s := fun s => by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose A i * Nat.choose B j)]
  have hsum_eq : ∑ r ∈ Finset.range (A + 1), Nat.choose A r * Nat.choose B r = Nat.choose (A + B) A := by
    rw [← hvand A]
    refine Finset.sum_bij (fun r _ => A - r) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
    · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    · intro j hj; exact ⟨A - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩
    · intro r hr
      have hrA : r ≤ A := by have := Finset.mem_range.mp hr; omega
      rw [Nat.choose_symm hrA, Nat.sub_sub_self hrA]
  cases bit1 <;> cases bit2
  · -- false, false
    simp only [chooseShift, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_mul, add_zero]
    exact hsum_eq
  · -- false, true
    simp only [chooseShift, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega), zero_mul, add_zero]
    by_cases hA : 1 ≤ A
    · rw [if_pos hA]
      rw [Finset.sum_range_succ' (fun r => Nat.choose A r * if 1 ≤ r then Nat.choose B (r - 1) else 0) A]
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero,
        show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => by omega, Nat.add_sub_cancel]
      rw [← hvand (A - 1), show A - 1 + 1 = A by omega]
      refine Finset.sum_bij (fun j _ => A - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
      · intro i hi; exact ⟨A - 1 - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
          by have := Finset.mem_range.mp hi; omega⟩
      · intro j hj
        have hjA : j + 1 ≤ A := by have := Finset.mem_range.mp hj; omega
        have hsub1 : A - (j + 1) = A - 1 - j := by omega
        have hsub2 : A - 1 - (A - 1 - j) = j := by omega
        rw [← Nat.choose_symm hjA, hsub1, hsub2]
    · rw [if_neg hA]
      have hA0 : A = 0 := by omega
      subst hA0; simp
  · -- true, false
    simp only [chooseShift, Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_range_succ' (fun r => (if 1 ≤ r then Nat.choose A (r - 1) else 0) * Nat.choose B r) (A + 1)]
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
      show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => by omega, Nat.add_sub_cancel]
    conv_rhs => rw [← hvand (A + 1), Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (show A < A + 1 by omega), zero_mul, add_zero]
    refine Finset.sum_bij (fun j _ => A - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro a ha b hb h; have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega
    · intro i hi; exact ⟨A - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by have := Finset.mem_range.mp hi; omega⟩
    · intro j hj
      have hjA : j ≤ A := by have := Finset.mem_range.mp hj; omega
      have hsub : A + 1 - (A - j) = j + 1 := by omega
      rw [Nat.choose_symm hjA, hsub]
  · -- true, true
    simp only [chooseShift, ↓reduceIte]
    rw [Finset.sum_range_succ' (fun r => (if 1 ≤ r then Nat.choose A (r - 1) else 0) * (if 1 ≤ r then Nat.choose B (r - 1) else 0)) (A + 1)]
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, zero_mul, add_zero,
      show ∀ x : ℕ, 1 ≤ x + 1 from fun _ => by omega, Nat.add_sub_cancel]
    exact hsum_eq

/-- Difference index of two bits `a, b : Bool` in `Fin 3`. -/
private def diffIdx (a b : Bool) : Fin 3 :=
  match a, b with
  | false, true  => 0
  | false, false => 1
  | true,  true  => 1
  | true,  false => 2

private def c3 (x y z : ℕ) : Fin 3 → ℕ
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y
  | ⟨2, _⟩ => z

private def polyTermT (T : Fin 11 → Bool) (x y z : ℕ) : ℕ :=
  (if T 6 then x + y else y + z) *
  c3 x y z (diffIdx (T 0) (T 7)) *
  c3 x y z (diffIdx (T 1) (T 8)) *
  c3 x y z (diffIdx (T 2) (T 9)) *
  c3 x y z (diffIdx (T 3) (T 10)) *
  c3 x y z (diffIdx (T 4) (T 5))

/-- Explicit 6-family characterization of 12-state arborescences (`Fin 6` index `b`):
- `b = 0`: `T 5 = true`, `T 6 = T 7 = T 8 = T 9 = T 10 = false` (`T 0..T 4` free)
- `b = 1`: `T 6 = true`, `T 0 = T 1 = T 2 = T 3 = T 4 = false` (`T 5, T 7..T 10` free)
- `b = 2`: `T 6 = false`, `T 7 = true`, `T 1 = T 2 = T 3 = T 4 = false` (`T 0, T 5, T 8..T 10` free)
- `b = 3`: `T 6 = T 7 = false`, `T 8 = true`, `T 2 = T 3 = T 4 = false` (`T 0..T 1, T 5, T 9..T 10` free)
- `b = 4`: `T 6 = T 7 = T 8 = false`, `T 9 = true`, `T 3 = T 4 = false` (`T 0..T 2, T 5, T 10` free)
- `b = 5`: `T 6 = T 7 = T 8 = T 9 = false`, `T 10 = true`, `T 4 = false` (`T 0..T 3, T 5` free). -/
private def InFam (b : Fin 6) (T : Fin 11 → Bool) : Prop :=
  match b.1 with
  | 0 => T 5 = true ∧ T 6 = false ∧ T 7 = false ∧ T 8 = false ∧ T 9 = false ∧ T 10 = false
  | 1 => T 6 = true ∧ T 0 = false ∧ T 1 = false ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false
  | 2 => T 6 = false ∧ T 7 = true ∧ T 1 = false ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false
  | 3 => T 6 = false ∧ T 7 = false ∧ T 8 = true ∧ T 2 = false ∧ T 3 = false ∧ T 4 = false
  | 4 => T 6 = false ∧ T 7 = false ∧ T 8 = false ∧ T 9 = true ∧ T 3 = false ∧ T 4 = false
  | _ => T 6 = false ∧ T 7 = false ∧ T 8 = false ∧ T 9 = false ∧ T 10 = true ∧ T 4 = false

private instance (b : Fin 6) (T : Fin 11 → Bool) : Decidable (InFam b T) := by
  unfold InFam; split <;> infer_instance

private lemma stepT_root (T : Fin 11 → Bool) : stepT T startState = startState := by
  simp [stepT, startState]

private lemma iter_eq_start_of_rank {T : Fin 11 → Bool} (rank : State → ℕ)
    (h0 : rank startState = 0)
    (hbound : ∀ v : State, rank v ≤ 12)
    (hdec : ∀ v : State, v ≠ startState → rank (stepT T v) < rank v) :
    ∀ v : State, (stepT T)^[12] v = startState := by
  have hiter_le : ∀ k : ℕ, ∀ v : State,
      (stepT T)^[k] v = startState ∨ rank ((stepT T)^[k] v) + k ≤ rank v := by
    intro k
    induction k with
    | zero => intro v; right; simp
    | succ k ih =>
      intro v
      rcases ih v with hroot | hle
      · left; rw [Function.iterate_succ_apply', hroot, stepT_root]
      · by_cases hcur : (stepT T)^[k] v = startState
        · left; rw [Function.iterate_succ_apply', hcur, stepT_root]
        · right
          rw [Function.iterate_succ_apply']
          have hlt := hdec _ hcur
          omega
  intro v
  rcases hiter_le 12 v with hroot | hle
  · exact hroot
  · have hb := hbound v
    have hr0 : rank ((stepT T)^[12] v) = 0 := by omega
    by_contra hne
    have hlt := hdec _ hne
    omega

private lemma not_arb_of_closed {T : Fin 11 → Bool} (S : State → Prop) (v0 : State)
    (hv0 : S v0) (hnot : ¬ S startState)
    (hclosed : ∀ v : State, S v → S (stepT T v)) :
    isArb T ≠ true := by
  intro harb
  have h12 := (isArb_iff T).mp harb v0
  have hiter : ∀ k : ℕ, S ((stepT T)^[k] v0) := by
    intro k
    induction k with
    | zero => exact hv0
    | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  have := hiter 12
  rw [h12] at this
  exact hnot this

private lemma stepT_eval (T : Fin 11 → Bool) :
    stepT T (true, 0) = (true, 0) ∧
    stepT T (true, 1) = (if T 0 then (false, 1) else (true, 2)) ∧
    stepT T (true, 2) = (if T 1 then (false, 2) else (true, 3)) ∧
    stepT T (true, 3) = (if T 2 then (false, 3) else (true, 4)) ∧
    stepT T (true, 4) = (if T 3 then (false, 4) else (true, 5)) ∧
    stepT T (true, 5) = (if T 4 then (false, 5) else (true, 0)) ∧
    stepT T (false, 0) = (if T 5 then (true, 0) else (false, 5)) ∧
    stepT T (false, 1) = (if T 6 then (true, 1) else (false, 0)) ∧
    stepT T (false, 2) = (if T 7 then (true, 2) else (false, 1)) ∧
    stepT T (false, 3) = (if T 8 then (true, 3) else (false, 2)) ∧
    stepT T (false, 4) = (if T 9 then (true, 4) else (false, 3)) ∧
    stepT T (false, 5) = (if T 10 then (true, 5) else (false, 4)) := by
  refine ⟨by simp [stepT, startState], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (dsimp only [stepT]; try rw [if_neg (by decide)]; try rw [if_neg (by decide)];
     try rw [if_neg (by decide)]; try rw [if_neg (by decide)]; try rw [if_neg (by decide)];
     try rw [if_pos rfl]) <;>
    cases T _ <;> decide

private lemma isArb_iff_exists_inFam (T : Fin 11 → Bool) :
    isArb T = true ↔ ∃ b : Fin 6, InFam b T := by
  decide +revert +kernel

private lemma inFam_disjoint {b1 b2 : Fin 6} (hne : b1 ≠ b2) (T : Fin 11 → Bool) :
    ¬ (InFam b1 T ∧ InFam b2 T) := by
  fin_cases b1 <;> fin_cases b2 <;> simp_all [InFam]

private lemma sum_bool_prod5 (f0 f1 f2 f3 f4 : Bool → ℕ) :
    ∑ u : Bool × Bool × Bool × Bool × Bool,
      f0 u.1 * f1 u.2.1 * f2 u.2.2.1 * f3 (u.2.2).2.1 * f4 (u.2.2).2.2 =
    (f0 false + f0 true) * (f1 false + f1 true) * (f2 false + f2 true) *
      (f3 false + f3 true) * (f4 false + f4 true) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma sum_inFam_polyTerm (b : Fin 6) (x y z : ℕ) :
    ∑ T ∈ Finset.univ.filter (InFam b), polyTermT T x y z =
      match b.1 with
      | 0 => (x + y) * (y + z) ^ 5
      | 1 => (x + y) ^ 6
      | 2 => (x + y) ^ 5 * (y + z)
      | 3 => (x + y) ^ 4 * (y + z) ^ 2
      | 4 => (x + y) ^ 3 * (y + z) ^ 3
      | _ => (x + y) ^ 2 * (y + z) ^ 4 := by
  fin_cases b
  · -- b = 0: free bits T 0..4
    change ∑ T ∈ Finset.univ.filter (InFam 0), polyTermT T x y z = (x + y) * (y + z) ^ 5
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 0), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 false) * c3 x y z (diffIdx u.2.1 false) *
            c3 x y z (diffIdx u.2.2.1 false) * c3 x y z (diffIdx (u.2.2).2.1 false) *
            c3 x y z (diffIdx (u.2.2).2.2 true)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 1, T 2, T 3, T 4))
        (fun u i => match i.1 with
          | 0 => u.1 | 1 => u.2.1 | 2 => u.2.2.1 | 3 => (u.2.2).2.1 | 4 => (u.2.2).2.2
          | 5 => true | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 1: free bits T 7, 8, 9, 10, 5
    change ∑ T ∈ Finset.univ.filter (InFam 1), polyTermT T x y z = (x + y) ^ 6
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 1), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (x + y) * (c3 x y z (diffIdx false u.1) * c3 x y z (diffIdx false u.2.1) *
            c3 x y z (diffIdx false u.2.2.1) * c3 x y z (diffIdx false (u.2.2).2.1) *
            c3 x y z (diffIdx false (u.2.2).2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 7, T 8, T 9, T 10, T 5))
        (fun u i => match i.1 with
          | 5 => (u.2.2).2.2 | 6 => true | 7 => u.1 | 8 => u.2.1 | 9 => u.2.2.1 | 10 => (u.2.2).2.1
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 2: free bits T 0, 8, 9, 10, 5
    change ∑ T ∈ Finset.univ.filter (InFam 2), polyTermT T x y z = (x + y) ^ 5 * (y + z)
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 2), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 true) * c3 x y z (diffIdx false u.2.1) *
            c3 x y z (diffIdx false u.2.2.1) * c3 x y z (diffIdx false (u.2.2).2.1) *
            c3 x y z (diffIdx false (u.2.2).2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 8, T 9, T 10, T 5))
        (fun u i => match i.1 with
          | 0 => u.1 | 5 => (u.2.2).2.2 | 7 => true | 8 => u.2.1 | 9 => u.2.2.1 | 10 => (u.2.2).2.1
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 3: free bits T 0, 1, 9, 10, 5
    change ∑ T ∈ Finset.univ.filter (InFam 3), polyTermT T x y z = (x + y) ^ 4 * (y + z) ^ 2
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 3), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 false) * c3 x y z (diffIdx u.2.1 true) *
            c3 x y z (diffIdx false u.2.2.1) * c3 x y z (diffIdx false (u.2.2).2.1) *
            c3 x y z (diffIdx false (u.2.2).2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 1, T 9, T 10, T 5))
        (fun u i => match i.1 with
          | 0 => u.1 | 1 => u.2.1 | 5 => (u.2.2).2.2 | 8 => true | 9 => u.2.2.1 | 10 => (u.2.2).2.1
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 4: free bits T 0, 1, 2, 10, 5
    change ∑ T ∈ Finset.univ.filter (InFam 4), polyTermT T x y z = (x + y) ^ 3 * (y + z) ^ 3
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 4), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 false) * c3 x y z (diffIdx u.2.1 false) *
            c3 x y z (diffIdx u.2.2.1 true) * c3 x y z (diffIdx false (u.2.2).2.1) *
            c3 x y z (diffIdx false (u.2.2).2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 1, T 2, T 10, T 5))
        (fun u i => match i.1 with
          | 0 => u.1 | 1 => u.2.1 | 2 => u.2.2.1 | 5 => (u.2.2).2.2 | 9 => true | 10 => (u.2.2).2.1
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring
  · -- b = 5: free bits T 0, 1, 2, 3, 5
    change ∑ T ∈ Finset.univ.filter (InFam 5), polyTermT T x y z = (x + y) ^ 2 * (y + z) ^ 4
    have hbij : ∑ T ∈ Finset.univ.filter (InFam 5), polyTermT T x y z =
        ∑ u : Bool × Bool × Bool × Bool × Bool,
          (y + z) * (c3 x y z (diffIdx u.1 false) * c3 x y z (diffIdx u.2.1 false) *
            c3 x y z (diffIdx u.2.2.1 false) * c3 x y z (diffIdx (u.2.2).2.1 true) *
            c3 x y z (diffIdx false (u.2.2).2.2)) := by
      refine Finset.sum_nbij'
        (fun T => (T 0, T 1, T 2, T 3, T 5))
        (fun u i => match i.1 with
          | 0 => u.1 | 1 => u.2.1 | 2 => u.2.2.1 | 3 => (u.2.2).2.1 | 5 => (u.2.2).2.2 | 10 => true
          | _ => false) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _; simp [InFam]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        funext i; fin_cases i <;> simp [h1, h2, h3, h4, h5, h6]
      · intro u _; rcases u with ⟨u0, u1, u2, u3, u4⟩; rfl
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InFam] at hT
        rcases hT with ⟨h1, h2, h3, h4, h5, h6⟩
        simp only [polyTermT, h1, h2, h3, h4, h5, h6,
          Bool.false_eq_true, ↓reduceIte]
        ring
    rw [hbij, ← Finset.mul_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, diffIdx, c3]; ring

/-- Pure algebraic collapse of the 192-arborescence sum (zero bitmask `decide`!). -/
private lemma sum_arbs_polyTerm (x y z : ℕ) :
    ∑ T ∈ Finset.univ.filter (fun T : Fin 11 → Bool => isArb T = true), polyTermT T x y z =
      (x + y) ^ 6 + (x + y) ^ 5 * (y + z) + (x + y) ^ 4 * (y + z) ^ 2 +
      (x + y) ^ 3 * (y + z) ^ 3 + (x + y) ^ 2 * (y + z) ^ 4 + (x + y) * (y + z) ^ 5 := by
  have hbi : Finset.univ.filter (fun T : Fin 11 → Bool => isArb T = true) =
      (Finset.univ : Finset (Fin 6)).biUnion (fun b => Finset.univ.filter (InFam b)) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact isArb_iff_exists_inFam T
  rw [hbi, Finset.sum_biUnion]
  · simp_rw [sum_inFam_polyTerm]
    rw [Fin.sum_univ_six]
    change (x + y) * (y + z) ^ 5 + (x + y) ^ 6 + (x + y) ^ 5 * (y + z) +
      (x + y) ^ 4 * (y + z) ^ 2 + (x + y) ^ 3 * (y + z) ^ 3 + (x + y) ^ 2 * (y + z) ^ 4 = _
    ring
  · intro b1 _ b2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact inFam_disjoint hne T ⟨h1, h2⟩

private lemma card_fin_bool_cntTrue_last' {N : ℕ} (hN : 1 ≤ N) (r : ℕ) (bit : Bool) :
    (Finset.univ.filter (fun f : Fin N → Bool =>
      cntTrue f = r ∧ f ⟨N - 1, by omega⟩ = bit)).card = chooseShift (N - 1) r bit := by
  cases N with
  | zero => omega
  | succ m => exact card_fin_bool_cntTrue_last m r bit

private lemma zmod6_prod (f : ZMod 6 → ℕ) :
    ∏ d : ZMod 6, f d = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 := by
  rw [show (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

private lemma card_validStack_eq {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool => IsValidStack hk P)).card =
      (Nat.choose n k) ^ 6 + (Nat.choose n k) ^ 5 * Nat.choose n (k + 1) +
      (Nat.choose n k) ^ 4 * (Nat.choose n (k + 1)) ^ 2 +
      (Nat.choose n k) ^ 3 * (Nat.choose n (k + 1)) ^ 3 +
      (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 4 +
      Nat.choose n k * (Nat.choose n (k + 1)) ^ 5 := by
  let Arbs := Finset.univ.filter (fun T : Fin 11 → Bool => isArb T = true)
  have hpartT : (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool => IsValidStack hk P)).card =
      ∑ T ∈ Arbs,
        (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
          (∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) ∧
          lastExits hk P = T)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Arbs]
      unfold IsValidStack
      exact ⟨fun ⟨h1, h2⟩ => ⟨lastExits hk P, h2, h1, rfl⟩,
             fun ⟨T, hT, h1, h2⟩ => ⟨h1, by rw [h2]; exact hT⟩⟩
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro P h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  rw [hpartT]
  have hfixedT : ∀ T ∈ Arbs,
      (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
        (∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) ∧
        lastExits hk P = T)).card =
      polyTermT T (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0)
        (Nat.choose (n - 1) k) (Nat.choose (n - 1) (k + 1)) := by
    intro T _
    let bOf : (∀ v : State, Fin (deg n k v) → Bool) → (ZMod 6 → Fin (k + 2)) :=
      fun P d => ⟨cntTrue (P (true, d)), by
        have hle : cntTrue (P (true, d)) ≤ k + 1 := by
          unfold cntTrue
          calc (Finset.univ.filter (fun j : Fin (deg n k (true, d)) => P (true, d) j = true)).card
              ≤ (Finset.univ : Finset (Fin (deg n k (true, d)))).card := Finset.card_le_card (Finset.filter_subset _ _)
            _ = k + 1 := by rw [Finset.card_univ, Fintype.card_fin]; rfl
        omega⟩
    have hpartB : (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
          (∀ d : ZMod 6, cntTrue (P (false, d)) = cntTrue (P (true, d - 1))) ∧
          lastExits hk P = T)).card =
        ∑ b : ZMod 6 → Fin (k + 2),
          (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
            (∀ d : ZMod 6, cntTrue (P (true, d)) = (b d).1) ∧
            (∀ d : ZMod 6, cntTrue (P (false, d)) = (b (d - 1)).1) ∧
            lastExits hk P = T)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · rintro ⟨hbal, hT⟩
          exact ⟨bOf P, fun _ => rfl, fun d => hbal d, hT⟩
        · rintro ⟨b, h1, h2, hT⟩
          exact ⟨fun d => (h2 d).trans (h1 (d - 1)).symm, hT⟩
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro P h1 h2
        simp only [Finset.mem_filter] at h1 h2
        apply hne; funext d; apply Fin.ext
        exact (h1.2.1 d).symm.trans (h2.2.1 d)
    rw [hpartB]
    have hprod_b : ∀ b : ZMod 6 → Fin (k + 2),
        (Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
          (∀ d : ZMod 6, cntTrue (P (true, d)) = (b d).1) ∧
          (∀ d : ZMod 6, cntTrue (P (false, d)) = (b (d - 1)).1) ∧
          lastExits hk P = T)).card =
        (Nat.choose (k + 1) (b 0).1 * chooseShift (n - k - 1) (b 0).1 (T 6)) *
        (chooseShift k (b 1).1 (T 0) * chooseShift (n - k - 1) (b 1).1 (T 7)) *
        (chooseShift k (b 2).1 (T 1) * chooseShift (n - k - 1) (b 2).1 (T 8)) *
        (chooseShift k (b 3).1 (T 2) * chooseShift (n - k - 1) (b 3).1 (T 9)) *
        (chooseShift k (b 4).1 (T 3) * chooseShift (n - k - 1) (b 4).1 (T 10)) *
        (chooseShift k (b 5).1 (T 4) * chooseShift (n - k - 1) (b 5).1 (T 5)) := by
      intro b
      let slice : ∀ v : State, Finset (Fin (deg n k v) → Bool)
        | (true, d) =>
          if d = 0 then Finset.univ.filter (fun f => cntTrue f = (b 0).1)
          else if d = 1 then Finset.univ.filter (fun f => cntTrue f = (b 1).1 ∧ f ⟨k, by simp [deg]⟩ = T 0)
          else if d = 2 then Finset.univ.filter (fun f => cntTrue f = (b 2).1 ∧ f ⟨k, by simp [deg]⟩ = T 1)
          else if d = 3 then Finset.univ.filter (fun f => cntTrue f = (b 3).1 ∧ f ⟨k, by simp [deg]⟩ = T 2)
          else if d = 4 then Finset.univ.filter (fun f => cntTrue f = (b 4).1 ∧ f ⟨k, by simp [deg]⟩ = T 3)
          else Finset.univ.filter (fun f => cntTrue f = (b 5).1 ∧ f ⟨k, by simp [deg]⟩ = T 4)
        | (false, d) =>
          if d = 0 then Finset.univ.filter (fun f => cntTrue f = (b 5).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 5)
          else if d = 1 then Finset.univ.filter (fun f => cntTrue f = (b 0).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 6)
          else if d = 2 then Finset.univ.filter (fun f => cntTrue f = (b 1).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 7)
          else if d = 3 then Finset.univ.filter (fun f => cntTrue f = (b 2).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 8)
          else if d = 4 then Finset.univ.filter (fun f => cntTrue f = (b 3).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 9)
          else Finset.univ.filter (fun f => cntTrue f = (b 4).1 ∧ f ⟨n - k - 1, by simp [deg]; omega⟩ = T 10)
      have hne : (1 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 1 ∧
          (3 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 1 ∧ (3 : ZMod 6) ≠ 2 ∧
          (4 : ZMod 6) ≠ 0 ∧ (4 : ZMod 6) ≠ 1 ∧ (4 : ZMod 6) ≠ 2 ∧ (4 : ZMod 6) ≠ 3 ∧
          (5 : ZMod 6) ≠ 0 ∧ (5 : ZMod 6) ≠ 1 ∧ (5 : ZMod 6) ≠ 2 ∧ (5 : ZMod 6) ≠ 3 ∧ (5 : ZMod 6) ≠ 4 := by
        decide
      have hpi : Finset.univ.filter (fun P : ∀ v : State, Fin (deg n k v) → Bool =>
            (∀ d : ZMod 6, cntTrue (P (true, d)) = (b d).1) ∧
            (∀ d : ZMod 6, cntTrue (P (false, d)) = (b (d - 1)).1) ∧
            lastExits hk P = T) = Fintype.piFinset slice := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨h1, h2, hT⟩ ⟨_ | _, d⟩
          · rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (0 : ZMod 6) - 1 = 5 by decide] using h2 0,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 5⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (1 : ZMod 6) - 1 = 0 by decide] using h2 1,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 6⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (2 : ZMod 6) - 1 = 1 by decide] using h2 2,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 7⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (3 : ZMod 6) - 1 = 2 by decide] using h2 3,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 8⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (4 : ZMod 6) - 1 = 3 by decide] using h2 4,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 9⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨by simpa [show (5 : ZMod 6) - 1 = 4 by decide] using h2 5,
                     by simpa [lastExits, nonRootState, deg] using congrFun hT 10⟩
          · rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1 0
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 1, by simpa [lastExits, nonRootState, deg] using congrFun hT 0⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 2, by simpa [lastExits, nonRootState, deg] using congrFun hT 1⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 3, by simpa [lastExits, nonRootState, deg] using congrFun hT 2⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 4, by simpa [lastExits, nonRootState, deg] using congrFun hT 3⟩
            · simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨h1 5, by simpa [lastExits, nonRootState, deg] using congrFun hT 4⟩
        · intro h
          have ht0 := h (true, 0); simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht0
          have ht1 := h (true, 1); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht1
          have ht2 := h (true, 2); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht2
          have ht3 := h (true, 3); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht3
          have ht4 := h (true, 4); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht4
          have ht5 := h (true, 5); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at ht5
          have hf0 := h (false, 0); simp only [slice, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf0
          have hf1 := h (false, 1); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf1
          have hf2 := h (false, 2); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf2
          have hf3 := h (false, 3); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf3
          have hf4 := h (false, 4); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf4
          have hf5 := h (false, 5); simp only [slice, hne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hf5
          refine ⟨?_, ?_, ?_⟩
          · intro d
            rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
            · exact ht0
            · exact ht1.1
            · exact ht2.1
            · exact ht3.1
            · exact ht4.1
            · exact ht5.1
          · intro d
            rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
            · rw [show (0 : ZMod 6) - 1 = 5 by decide]; exact hf0.1
            · rw [show (1 : ZMod 6) - 1 = 0 by decide]; exact hf1.1
            · rw [show (2 : ZMod 6) - 1 = 1 by decide]; exact hf2.1
            · rw [show (3 : ZMod 6) - 1 = 2 by decide]; exact hf3.1
            · rw [show (4 : ZMod 6) - 1 = 3 by decide]; exact hf4.1
            · rw [show (5 : ZMod 6) - 1 = 4 by decide]; exact hf5.1
          · funext i; fin_cases i
            · exact ht1.2
            · exact ht2.2
            · exact ht3.2
            · exact ht4.2
            · exact ht5.2
            · exact hf0.2
            · exact hf1.2
            · exact hf2.2
            · exact hf3.2
            · exact hf4.2
            · exact hf5.2
      rw [hpi, Fintype.card_piFinset, Fintype.prod_prod_type, Fintype.prod_bool, zmod6_prod, zmod6_prod]
      have cL0 : (slice (true, 0)).card = Nat.choose (k + 1) (b 0).1 := by
        simp only [slice, ↓reduceIte]; exact card_fin_bool_cntTrue (k + 1) (b 0).1
      have cL1 : (slice (true, 1)).card = chooseShift k (b 1).1 (T 0) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 1).1 (T 0)
      have cL2 : (slice (true, 2)).card = chooseShift k (b 2).1 (T 1) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 2).1 (T 1)
      have cL3 : (slice (true, 3)).card = chooseShift k (b 3).1 (T 2) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 3).1 (T 2)
      have cL4 : (slice (true, 4)).card = chooseShift k (b 4).1 (T 3) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 4).1 (T 3)
      have cL5 : (slice (true, 5)).card = chooseShift k (b 5).1 (T 4) := by
        simp only [slice, hne, ↓reduceIte]; exact card_fin_bool_cntTrue_last k (b 5).1 (T 4)
      have cR0 : (slice (false, 0)).card = chooseShift (n - k - 1) (b 5).1 (T 5) := by
        simp only [slice, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 5).1 (T 5)
      have cR1 : (slice (false, 1)).card = chooseShift (n - k - 1) (b 0).1 (T 6) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 0).1 (T 6)
      have cR2 : (slice (false, 2)).card = chooseShift (n - k - 1) (b 1).1 (T 7) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 1).1 (T 7)
      have cR3 : (slice (false, 3)).card = chooseShift (n - k - 1) (b 2).1 (T 8) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 2).1 (T 8)
      have cR4 : (slice (false, 4)).card = chooseShift (n - k - 1) (b 3).1 (T 9) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 3).1 (T 9)
      have cR5 : (slice (false, 5)).card = chooseShift (n - k - 1) (b 4).1 (T 10) := by
        simp only [slice, hne, ↓reduceIte, deg]; exact card_fin_bool_cntTrue_last' (by omega) (b 4).1 (T 10)
      rw [cL0, cL1, cL2, cL3, cL4, cL5, cR0, cR1, cR2, cR3, cR4, cR5]
      ring
    simp_rw [hprod_b]
    let F : ZMod 6 → Fin (k + 2) → ℕ
      | d, r =>
        if d = 0 then Nat.choose (k + 1) r.1 * chooseShift (n - k - 1) r.1 (T 6)
        else if d = 1 then chooseShift k r.1 (T 0) * chooseShift (n - k - 1) r.1 (T 7)
        else if d = 2 then chooseShift k r.1 (T 1) * chooseShift (n - k - 1) r.1 (T 8)
        else if d = 3 then chooseShift k r.1 (T 2) * chooseShift (n - k - 1) r.1 (T 9)
        else if d = 4 then chooseShift k r.1 (T 3) * chooseShift (n - k - 1) r.1 (T 10)
        else chooseShift k r.1 (T 4) * chooseShift (n - k - 1) r.1 (T 5)
    have hne : (1 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 1 ∧
        (3 : ZMod 6) ≠ 0 ∧ (3 : ZMod 6) ≠ 1 ∧ (3 : ZMod 6) ≠ 2 ∧
        (4 : ZMod 6) ≠ 0 ∧ (4 : ZMod 6) ≠ 1 ∧ (4 : ZMod 6) ≠ 2 ∧ (4 : ZMod 6) ≠ 3 ∧
        (5 : ZMod 6) ≠ 0 ∧ (5 : ZMod 6) ≠ 1 ∧ (5 : ZMod 6) ≠ 2 ∧ (5 : ZMod 6) ≠ 3 ∧ (5 : ZMod 6) ≠ 4 := by
      decide
    have hfac : ∑ b : ZMod 6 → Fin (k + 2),
        (Nat.choose (k + 1) (b 0).1 * chooseShift (n - k - 1) (b 0).1 (T 6)) *
        (chooseShift k (b 1).1 (T 0) * chooseShift (n - k - 1) (b 1).1 (T 7)) *
        (chooseShift k (b 2).1 (T 1) * chooseShift (n - k - 1) (b 2).1 (T 8)) *
        (chooseShift k (b 3).1 (T 2) * chooseShift (n - k - 1) (b 3).1 (T 9)) *
        (chooseShift k (b 4).1 (T 3) * chooseShift (n - k - 1) (b 4).1 (T 10)) *
        (chooseShift k (b 5).1 (T 4) * chooseShift (n - k - 1) (b 5).1 (T 5)) =
        ∏ d : ZMod 6, ∑ r : Fin (k + 2), F d r := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [zmod6_prod]
      simp only [F, ↓reduceIte, hne]
    rw [hfac, zmod6_prod]
    simp only [F, ↓reduceIte, hne]
    have hsum0 : ∑ r : Fin (k + 2), Nat.choose (k + 1) r.1 * chooseShift (n - k - 1) r.1 (T 6) =
        if T 6 then (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0) + Nat.choose (n - 1) k
        else Nat.choose (n - 1) k + Nat.choose (n - 1) (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun r => Nat.choose (k + 1) r * chooseShift (n - k - 1) r (T 6))]
      have hpad : ∑ r ∈ Finset.range (k + 2), Nat.choose (k + 1) r * chooseShift (n - k - 1) r (T 6) =
          ∑ r ∈ Finset.range (k + 1 + 2), chooseShift (k + 1) r false * chooseShift (n - k - 1) r (T 6) := by
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [chooseShift, Bool.false_eq_true, ↓reduceIte,
          Nat.choose_eq_zero_of_lt (show k + 1 < k + 2 by omega), zero_mul, add_zero]
      rw [hpad, sum_chooseShift_mul]
      have hadd : k + 1 + (n - k - 1) = n := by omega
      cases hT6 : T 6
      · simp only [hT6, Bool.false_eq_true, ↓reduceIte, hadd]
        have hch := Nat.choose_succ_succ (n - 1) k
        rw [show (n - 1).succ = n by omega] at hch
        exact hch
      · simp only [hT6, ↓reduceIte, hadd, show 1 ≤ k + 1 by omega, Nat.add_sub_cancel]
        by_cases hk1 : 1 ≤ k
        · rw [if_pos hk1]
          have hch := Nat.choose_succ_succ (n - 1) (k - 1)
          rw [show (n - 1).succ = n by omega, show (k - 1).succ = k by omega] at hch
          omega
        · rw [if_neg hk1]
          have hk0 : k = 0 := by omega
          rw [hk0]; simp
    have hsumD : ∀ (a b : Bool),
        ∑ r : Fin (k + 2), chooseShift k r.1 a * chooseShift (n - k - 1) r.1 b =
        c3 (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0)
           (Nat.choose (n - 1) k) (Nat.choose (n - 1) (k + 1)) (diffIdx a b) := by
      intro a b
      rw [Fin.sum_univ_eq_sum_range (fun r => chooseShift k r a * chooseShift (n - k - 1) r b)]
      rw [sum_chooseShift_mul]
      have hadd : k + (n - k - 1) = n - 1 := by omega
      rw [hadd]
      cases a <;> cases b <;> simp [diffIdx, c3]
    rw [hsum0, hsumD (T 0) (T 7), hsumD (T 1) (T 8), hsumD (T 2) (T 9),
        hsumD (T 3) (T 10), hsumD (T 4) (T 5)]
    rfl
  rw [Finset.sum_congr rfl hfixedT, sum_arbs_polyTerm]
  have hA : (if 1 ≤ k then Nat.choose (n - 1) (k - 1) else 0) + Nat.choose (n - 1) k = Nat.choose n k := by
    by_cases hk1 : 1 ≤ k
    · rw [if_pos hk1]
      have hch := Nat.choose_succ_succ (n - 1) (k - 1)
      rw [show (n - 1).succ = n by omega, show (k - 1).succ = k by omega] at hch
      omega
    · rw [if_neg hk1]
      have hk0 : k = 0 := by omega
      rw [hk0]; simp
  have hB : Nat.choose (n - 1) k + Nat.choose (n - 1) (k + 1) = Nat.choose n (k + 1) := by
    have hch := Nat.choose_succ_succ (n - 1) k
    rw [show (n - 1).succ = n by omega] at hch
    exact hch.symm
  rw [hA, hB]

/-! ### Part 5: Matching Peter Luschny's formula in `ℚ` -/

private lemma term_eq_luschny (n k : ℕ) (hk : k ≤ n) :
    (((Nat.choose n k) ^ 6 + (Nat.choose n k) ^ 5 * Nat.choose n (k + 1) +
      (Nat.choose n k) ^ 4 * (Nat.choose n (k + 1)) ^ 2 +
      (Nat.choose n k) ^ 3 * (Nat.choose n (k + 1)) ^ 3 +
      (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 4 +
      Nat.choose n k * (Nat.choose n (k + 1)) ^ 5 : ℕ) : ℚ) =
    h n k * ((Nat.choose n k : ℚ) ^ 6) := by
  have hratio : (Nat.choose n (k + 1) : ℚ) =
      (((n : ℚ) - (k : ℚ)) / (1 + (k : ℚ))) * (Nat.choose n k : ℚ) := by
    have hnat : (k + 1) * Nat.choose n (k + 1) = (n - k) * Nat.choose n k := by
      simpa [mul_comm] using Nat.choose_succ_right_eq n k
    have hQ : ((k : ℚ) + 1) * (Nat.choose n (k + 1) : ℚ) =
        ((n : ℚ) - (k : ℚ)) * (Nat.choose n k : ℚ) := by
      have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk
      have hcast : (((k + 1) * Nat.choose n (k + 1) : ℕ) : ℚ) =
          (((n - k) * Nat.choose n k : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hcast
      rw [hsub] at hcast
      linarith
    have hne : (1 + (k : ℚ)) ≠ 0 := by positivity
    field_simp [hne]
    linarith
  set r : ℚ := ((n : ℚ) - (k : ℚ)) / (1 + (k : ℚ))
  set C : ℚ := (Nat.choose n k : ℚ)
  have hLHS :
      (((Nat.choose n k) ^ 6 + (Nat.choose n k) ^ 5 * Nat.choose n (k + 1) +
        (Nat.choose n k) ^ 4 * (Nat.choose n (k + 1)) ^ 2 +
        (Nat.choose n k) ^ 3 * (Nat.choose n (k + 1)) ^ 3 +
        (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 4 +
        Nat.choose n k * (Nat.choose n (k + 1)) ^ 5 : ℕ) : ℚ) =
      (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) * C ^ 6 := by
    push_cast
    rw [hratio]
    ring
  rw [hLHS]
  unfold h
  by_cases hden : (1 + 2 * (k : ℤ) - (n : ℤ)) ≠ 0
  · rw [if_pos hden]
    have hdenQ : (1 + 2 * (k : ℚ) - (n : ℚ)) ≠ 0 := by
      intro hz
      apply hden
      have : ((1 + 2 * (k : ℤ) - (n : ℤ) : ℤ) : ℚ) = 0 := by push_cast; exact hz
      exact_mod_cast this
    have hk1 : (1 + (k : ℚ)) ≠ 0 := by positivity
    have hgeom : (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) * (1 - r) = 1 - r ^ 6 := by ring
    have h1mr : 1 - r = (1 + 2 * (k : ℚ) - (n : ℚ)) / (1 + (k : ℚ)) := by
      dsimp only [r]; field_simp [hk1]; ring
    have hfac : 1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5 =
        ((1 + (k : ℚ)) * (1 - r ^ 6)) / (1 + 2 * (k : ℚ) - (n : ℚ)) := by
      rw [eq_div_iff hdenQ]
      have : (1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) * (1 + 2 * (k : ℚ) - (n : ℚ)) =
          (1 + (k : ℚ)) * ((1 + r + r ^ 2 + r ^ 3 + r ^ 4 + r ^ 5) * (1 - r)) := by
        rw [h1mr]; field_simp [hk1]
      rw [this, hgeom]
    rw [hfac]
  · rw [if_neg hden]
    push Not at hden
    have hr1 : r = 1 := by
      dsimp only [r]
      have hk1 : (1 + (k : ℚ)) ≠ 0 := by positivity
      have heqQ : (n : ℚ) - (k : ℚ) = 1 + (k : ℚ) := by
        have : (n : ℤ) - (k : ℤ) = 1 + (k : ℤ) := by omega
        exact_mod_cast this
      rw [heqQ, div_self hk1]
    rw [hr1]; ring

theorem solve :
    ∀ n : ℕ, (a198258 n : ℚ) = ∑ k ∈ Finset.range (n + 1), h n k * ((Nat.choose n k : ℚ) ^ 6) := by
  intro n
  unfold a198258
  have hpart : (Finset.univ.filter (IsMeander n)).card =
      ∑ k ∈ Finset.range (n + 1),
        (Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
          IsMeander n S ∧ cntState S (true, 0) = k + 1)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · intro hM
        have hst := meander_structure hM
        exact ⟨cntState S (true, 0) - 1, by omega, hM, by omega⟩
      · rintro ⟨_, _, hM, _⟩; exact hM
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro S h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.sum_range_succ, card_meander_all_L n]
  have hlt : ∑ k ∈ Finset.range n,
      (Finset.univ.filter (fun S : Fin (6 * (n + 1)) → Bool =>
        IsMeander n S ∧ cntState S (true, 0) = k + 1)).card =
      ∑ k ∈ Finset.range n,
        ((Nat.choose n k) ^ 6 + (Nat.choose n k) ^ 5 * Nat.choose n (k + 1) +
         (Nat.choose n k) ^ 4 * (Nat.choose n (k + 1)) ^ 2 +
         (Nat.choose n k) ^ 3 * (Nat.choose n (k + 1)) ^ 3 +
         (Nat.choose n k) ^ 2 * (Nat.choose n (k + 1)) ^ 4 +
         Nat.choose n k * (Nat.choose n (k + 1)) ^ 5) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [card_meander_k_eq_validStack hkn, card_validStack_eq hkn]
  rw [hlt]
  rw [Finset.sum_range_succ]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    simpa using term_eq_luschny n k (le_of_lt hkn)
  · have hlast := term_eq_luschny n n le_rfl
    simp only [Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
      one_pow, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
      mul_zero, add_zero, Nat.cast_one] at hlast
    simpa [Nat.choose_self] using hlast

/-- The formula with the weight written out (the only lines added to this part). -/
theorem solve_int (n : ℕ) : (a198258 n : ℤ) = _root_.A198258c2.Asum n := by
  have h1 : ((a198258 n : ℤ) : ℚ) = ((_root_.A198258c2.Asum n : ℤ) : ℚ) := by
    push_cast
    rw [solve n]
    unfold _root_.A198258c2.Asum
    push_cast
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [← term_eq_luschny n k (by have := Finset.mem_range.1 hk; omega)]
    push_cast; ring
  exact_mod_cast h1

end OMA.A198258Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a198258_c2.main := by
  intro p n r hp hp3 hn hr
  rw [OMA.A198258Proof.solve_int, OMA.A198258Proof.solve_int]
  exact (Int.modEq_iff_dvd.2 (A198258c2.Asum_congr p n r hp (by omega) hn hr)).symm
