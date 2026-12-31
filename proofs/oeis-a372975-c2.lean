import OMAStatements.S_oeis_a372975_c2

open OMA.S_oeis_a372975_c2

namespace OMA.P_oeis_a372975_c2

noncomputable def b (n : ℕ) : ℕ := (terms n).headD 0
abbrev weight (x : ℕ) := x.primeFactors.card
def eligible (n x : ℕ) : Prop :=
  0 < x ∧ x ∉ terms n ∧ 1 < Nat.gcd x (b n) ∧ weight x ≠ weight (b n)

lemma b_step (n : ℕ) : b (n + 1) = sInf {x | eligible n x} := rfl

lemma below_sum {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

lemma gcd_large {p x y : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hx₀ : 0 < x) : 1 < x.gcd y :=
  hp.one_lt.trans_le (Nat.le_of_dvd
    (Nat.gcd_pos_of_pos_left _ hx₀)
    (Nat.dvd_gcd hx hy))

lemma large_of_weight {p : ℕ} (hp : p.Prime) (B w : ℕ) :
    ∃ x > B, p ∣ x ∧ weight x ≠ w := by
  by_cases h : w = 1
  · obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (max B p + 1)
    have hpq : p ≠ q := by omega
    have hB : B < q := by omega
    have hcard : weight (p * q) = 2 := by
      simp [weight, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp, hq, hpq]
    exact ⟨p * q, hB.trans_le (by nlinarith [hp.one_lt]), dvd_mul_right p q, by omega⟩
  · refine ⟨p ^ (B + 1), ?_, dvd_pow_self _ (by omega), ?_⟩
    · exact (Nat.lt_succ_self B).trans (Nat.lt_pow_self hp.one_lt)
    · simpa [weight, Nat.primeFactors_pow_succ, hp] using Ne.symm h

lemma step_eligible (n : ℕ) (h : 1 < b n) : eligible n (b (n + 1)) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  obtain ⟨x, hB, hpx, hw⟩ := large_of_weight hp (terms n).sum (weight (b n))
  have hx : 0 < x := by omega
  rw [b_step]
  exact Nat.sInf_mem (s := {x | eligible n x})
    ⟨x, show eligible n x from ⟨hx, fun hm => (not_le_of_gt hB) (below_sum hm),
      gcd_large hp hpx hd hx, hw⟩⟩

lemma step_spec (n : ℕ) : 1 < b n ∧ eligible n (b (n + 1)) := by
  induction n with
  | zero =>
    have h : 1 < b 0 := by decide
    exact ⟨h, step_eligible 0 h⟩
  | succ n ih =>
    have h := ih.2.2.2.1.trans_le (Nat.gcd_le_left _ ih.2.1)
    exact ⟨h, step_eligible (n + 1) h⟩

lemma history (n x : ℕ) : x ∈ terms n ↔ x = 1 ∨ ∃ j ≤ n, b j = x := by
  induction n with
  | zero => simp [terms, b, eq_comm, or_comm]
  | succ n ih =>
    change x ∈ b (n + 1) :: terms n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | h | ⟨j, hj, rfl⟩)
      · exact Or.inr ⟨n + 1, le_rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, rfl⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inr (Or.inl h)
      · rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨j, by omega, h⟩)

lemma injective_b : Function.Injective b := by
  suffices ∀ i j, i < j → b i ≠ b j by
    intro i j h
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact False.elim (this i j h' h)
    · rfl
    · exact False.elim (this j i h' h.symm)
  intro i j hij heq
  cases j with
  | zero => omega
  | succ j =>
    exact (step_spec j).2.2.1 ((history j _).2 (Or.inr ⟨i, by omega, heq⟩))

lemma above (x : ℕ) : ∃ N, ∀ n ≥ N, x < b n := by
  induction x with
  | zero => exact ⟨0, fun n _ => (step_spec n).1.trans_le' (by decide)⟩
  | succ x ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ j, b j = x + 1
    · obtain ⟨j, hj⟩ := h
      refine ⟨max N (j + 1), fun n hn => ?_⟩
      have hl := hN n (le_trans (le_max_left _ _) hn)
      have hne : n ≠ j := by omega
      have hd : b n ≠ x + 1 := fun he => hne (injective_b (he.trans hj.symm))
      omega
    · refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      have : b n ≠ x + 1 := fun he => h ⟨n, he⟩
      omega

def Missing (x : ℕ) : Prop := 1 < x ∧ ∀ n, b n ≠ x
def FiniteDivisor (p : ℕ) : Prop := ∃ N, ∀ n ≥ N, ¬ p ∣ b n

lemma missing_weight {x p : ℕ} (hx : Missing x) (hp : p.Prime) (hd : p ∣ x) :
    ∃ N, ∀ n ≥ N, p ∣ b n → weight (b n) = weight x := by
  obtain ⟨N, hN⟩ := above x
  refine ⟨N, fun n hn hpn => ?_⟩
  by_contra hw
  have hx₀ : 0 < x := by have := hx.1; omega
  have hm : x ∉ terms n := by
    rw [history]
    rintro (rfl | ⟨j, _, hj⟩)
    · exact (lt_irrefl 1) hx.1
    · exact hx.2 j hj
  have hle : b (n + 1) ≤ x := by
    rw [b_step]
    exact Nat.sInf_le (show eligible n x from ⟨hx₀, hm, gcd_large hp hd hpn hx₀, Ne.symm hw⟩)
  exact (not_le_of_gt (hN (n + 1) (by omega))) hle

lemma missing_finite {x p : ℕ} (hx : Missing x) (hp : p.Prime) (hd : p ∣ x) :
    FiniteDivisor p := by
  obtain ⟨N, hN⟩ := missing_weight hx hp hd
  obtain ⟨y, hy, hpy, hw⟩ := large_of_weight hp ((terms N).sum + 1) (weight x)
  have hm : Missing y := by
    refine ⟨by omega, fun n hn => ?_⟩
    by_cases h : N ≤ n
    · exact hw (hn ▸ hN n h (hn.symm ▸ hpy))
    · have := below_sum ((history N y).2 (Or.inr ⟨n, by omega, hn⟩))
      omega
  obtain ⟨M, hM⟩ := missing_weight hm hp hpy
  exact ⟨max M N, fun n hn hd => hw
    ((hM n (le_trans (le_max_left _ _) hn) hd).symm.trans
      (hN n (le_trans (le_max_right _ _) hn) hd))⟩

lemma all_finite {x p : ℕ} (hx : Missing x) (hp : p.Prime) (hd : p ∣ x) :
    ∀ q, q.Prime → FiniteDivisor q := by
  intro q hq
  obtain ⟨N, hN⟩ := missing_finite hx hp hd
  let y := p * (q * ((terms N).sum + 2))
  have hpy : p ∣ y := dvd_mul_right _ _
  have hqy : q ∣ y := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hy : (terms N).sum + 1 < y := by
    dsimp [y]
    have hmul (k z : ℕ) (hk : 1 ≤ k) : z ≤ k * z := by
      simpa using Nat.mul_le_mul_right z hk
    calc
      (terms N).sum + 1 < (terms N).sum + 2 := Nat.lt_succ_self _
      _ ≤ q * ((terms N).sum + 2) := hmul q _ hq.one_lt.le
      _ ≤ p * (q * ((terms N).sum + 2)) := hmul p _ hp.one_lt.le
  apply missing_finite _ hq hqy
  refine ⟨by omega, fun n hn => ?_⟩
  by_cases h : N ≤ n
  · exact hN n h (hn.symm ▸ hpy)
  · have := below_sum ((history N y).2 (Or.inr ⟨n, by omega, hn⟩))
    omega

lemma rough (hf : ∀ q, q.Prime → FiniteDivisor q) (B : ℕ) :
    ∃ M, ∀ n ≥ M, ∀ q ≤ B, q.Prime → ¬ q ∣ b n := by
  induction B with
  | zero => exact ⟨0, fun n _ q h hq => by have := hq.one_lt; omega⟩
  | succ B ih =>
    obtain ⟨M, hM⟩ := ih
    by_cases h : (B + 1).Prime
    · obtain ⟨N, hN⟩ := hf _ h
      refine ⟨max M N, fun n hn q hq hp => ?_⟩
      rcases Nat.eq_or_lt_of_le hq with rfl | hq
      · exact hN n (le_trans (le_max_right _ _) hn)
      · exact hM n (le_trans (le_max_left _ _) hn) q (by omega) hp
    · exact ⟨M, fun n hn q hq hp => hM n hn q (by
        by_contra! h'
        exact h ((show q = B + 1 by omega) ▸ hp)) hp⟩

lemma all_finite_false (hf : ∀ q, q.Prime → FiniteDivisor q) : False := by
  have h₂ : Nat.Prime 2 := by decide
  have h₃ : Nat.Prime 3 := by decide
  obtain ⟨N, hN⟩ := hf 2 h₂
  obtain ⟨M, hM⟩ := rough hf (max 6 (terms N).sum)
  have prime_next : ∀ n ≥ M, (b (n + 1)).Prime := by
    intro n hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (step_spec n).2.2.2.1)
    have hd₁ := hd.trans (Nat.gcd_dvd_left _ _)
    have hd₂ := hd.trans (Nat.gcd_dvd_right _ _)
    have hlarge : max 6 (terms N).sum < p := by
      by_contra! h
      exact hM n hn p h hp hd₂
    have hp₆ : 6 < p := (le_max_left _ _).trans_lt hlarge
    have hs : (terms N).sum < p := (le_max_right _ _).trans_lt hlarge
    have ht : ∀ k, 1 < k → 2 ∣ k → k * p ∉ terms n := by
      intro k hk hk₂ hm
      have hkp : p ≤ k * p := by nlinarith [hp.one_lt]
      rcases (history n _).1 hm with he | ⟨j, _, hj⟩
      · omega
      · by_cases h : N ≤ j
        · exact hN j h (hj.symm ▸ dvd_mul_of_dvd_left hk₂ p)
        · have := below_sum ((history N _).2 (Or.inr ⟨j, by omega, hj⟩))
          omega
    have candidate : ∀ k, 1 < k → 2 ∣ k → weight (k * p) ≠ weight (b n) →
        b (n + 1) ≤ k * p := by
      intro k hk hk₂ hw
      have hpos : 0 < k * p := Nat.mul_pos (by omega) hp.pos
      rw [b_step]
      exact Nat.sInf_le (show eligible n (k * p) from
        ⟨hpos, ht k hk hk₂, gcd_large hp (dvd_mul_left p k) hd₂ hpos, hw⟩)
    have hbound : b (n + 1) ≤ 6 * p := by
      by_cases h : weight (b n) = 2
      · apply candidate 6 (by decide) (by decide)
        have hcard : weight (6 * p) = 3 := by
          have hp₂ : 2 ≠ p := by omega
          have hp₃ : 3 ≠ p := by omega
          change (6 * p).primeFactors.card = 3
          rw [Nat.primeFactors_mul (show (6 : ℕ) ≠ 0 by decide) hp.ne_zero,
            show (6 : ℕ) = 2 * 3 by decide, Nat.primeFactors_mul h₂.ne_zero h₃.ne_zero]
          simp [h₂, h₃, hp, hp₂, hp₃]
        omega
      · have hcard : weight (2 * p) = 2 := by
          have hp₂ : 2 ≠ p := by omega
          change (2 * p).primeFactors.card = 2
          simp [Nat.primeFactors_mul h₂.ne_zero hp.ne_zero, h₂, hp, hp₂]
        have := candidate 2 (by decide) (by decide) (by omega)
        omega
    obtain ⟨k, hk⟩ := hd₁
    have hk₀ : k ≠ 0 := by
      intro h
      have := (step_spec (n + 1)).1
      simp [h] at hk
      omega
    have hk₆ : k ≤ 6 := by nlinarith [hp.one_lt]
    have hk₁ : k = 1 := by
      by_contra h
      obtain ⟨q, hq, hdq⟩ := Nat.exists_prime_and_dvd h
      exact hM (n + 1) (by omega) q
        (le_trans (Nat.le_of_dvd (by omega) hdq) (by omega)) hq
        (hk ▸ dvd_mul_of_dvd_right hdq p)
    simpa [hk, hk₁] using hp
  have h₁ := (prime_next M le_rfl).primeFactors
  have h₂' := (prime_next (M + 1) (by omega)).primeFactors
  exact (step_spec (M + 1)).2.2.2.2 (by simp [weight, h₁, h₂'])

lemma appears (x : ℕ) (hx : 1 < x) : ∃ n, b n = x := by
  by_contra! h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hx)
  exact all_finite_false (all_finite ⟨hx, h⟩ hp hd)

lemma len (n : ℕ) : (terms n).length = n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih, Nat.add_assoc]

lemma a_one : a 1 = 1 := by simp [a, terms, List.getD]

lemma a_step (n : ℕ) : a (n + 2) = b n := by
  rw [a, if_neg (by omega)]
  change ((b (n + 2) :: b (n + 1) :: terms n).reverse).getD (n + 2 - 1) 0 = _
  simp only [List.reverse_cons]
  have hl : ((terms n).reverse ++ [b (n + 1)]).length = n + 3 := by simp [len]
  rw [List.getD_append _ _ _ _ (by omega)]
  rw [List.getD_append _ _ _ _ (by simp [len])]
  cases n with
  | zero => rfl
  | succ n =>
    change ((b (n + 1) :: terms n).reverse).getD (n + 1 + 2 - 1) 0 = _
    rw [List.reverse_cons, List.getD_append_right]
    · simp [len, List.getD]
    · simp [len]

end OMA.P_oeis_a372975_c2

open OMA.P_oeis_a372975_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a372975_c2.main := by
  have split_pos : ∀ n : ℕ, 1 ≤ n → n = 1 ∨ ∃ k, n = k + 2 := by
    intro n hn
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases split_pos n hn with rfl | ⟨k, rfl⟩
    · simp [a_one]
    · rw [Set.mem_ofPred_eq, a_step]
      exact (step_spec k).1.le
  · intro n hn m hm h
    rcases split_pos n hn with rfl | ⟨j, rfl⟩ <;>
      rcases split_pos m hm with rfl | ⟨k, rfl⟩
    · rfl
    · rw [a_one, a_step] at h
      have := (step_spec k).1
      omega
    · rw [a_one, a_step] at h
      have := (step_spec j).1
      omega
    · simp only [a_step] at h
      rw [injective_b h]
  · intro x hx
    change 1 ≤ x at hx
    by_cases h : x = 1
    · exact ⟨1, by simp, a_one.trans h.symm⟩
    · obtain ⟨k, hk⟩ := appears x (by omega)
      exact ⟨k + 2, by simp, (a_step k).trans hk⟩
