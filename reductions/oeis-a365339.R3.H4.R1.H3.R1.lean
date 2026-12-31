import OMAReductions.R_oeis_a365339_R3_H4_R1

-- Reduction oeis-a365339.R3.H4.R1.H3.R1 of step oeis-a365339.R3.H4.R1.H3
-- Credit: @cubeysoft

namespace OMA.R_oeis_a365339_R3_H4_R1_H3_R1

open Finset OMA.R_oeis_a365339_R3_H4_R1

/- For w = N-p+1, the deficit bounds the cofactor of every prime divisor
by w. Up to w³ < 6p², a composite cofactor forces a cube, since otherwise
the deficit for n = am is at least m + a(a-1) for the least prime a.
The inequality 4(m+t)³ ≥ 27tm² then rules out this case. -/

/-- In the transition range count explicit prime products and at most one cube. -/
def H1 : Prop := ∀ p N : ℕ, 5000000000 < p → p < N → N < 2*p →
  p^2 ≤ (N-p+1)^3 → (N-p+1)^3 < 6*p^2 →
  ∀ (C : Finset ℕ) (t : ℕ → ℕ), C ⊆ Ioc p N → N ∈ C →
  (∀ n ∈ C, (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a*b ∧
    t n = if a = b then a*(a-1) else (a-1)*(b-1)) ∨
    (∃ a : ℕ, a.Prime ∧ n = a^3 ∧ t n = a^2*(a-1))) →
  (∀ a b : ℕ, a^3 ∈ C → b^3 ∈ C → a = b) →
  (∀ n ∈ C, p ≤ t n + 1) → (∃ n ∈ C, t n + 1 = p) →
  MonotoneOn t (C : Set ℕ) →
  (∀ x : ℕ, p < x → x < N → 1 + (if x.Prime then 1 else 0) ≤
    (C.filter (fun n => x < n ∧ t n + 1 < x)).card) →
  C.card + Nat.primeCounting p ≤ Nat.primeCounting N

/-- In the wider range every prime divisor is strictly above p / w. -/
def H2 : Prop := ∀ p N : ℕ, 5000000000 < p → p < N → N < 2*p →
  6*p^2 ≤ (N-p+1)^3 →
  ∀ C : Finset ℕ, C ⊆ Ioc p N → N ∈ C →
  (∀ n ∈ C, ¬ Nat.Prime n) →
  (∀ n ∈ C, ∀ q : ℕ, q.Prime → q ∣ n → p < q*(N-p+1)) →
  (∀ n ∈ C, p ≤ n.totient + 1) → (∃ n ∈ C, n.totient + 1 = p) →
  MonotoneOn Nat.totient (C : Set ℕ) →
  (∀ x : ℕ, p < x → x < N → 1 + (if x.Prime then 1 else 0) ≤
    (C.filter (fun n => x < n ∧ n.totient + 1 < x)).card) →
  C.card + Nat.primeCounting p ≤ Nat.primeCounting N

lemma amgm {m a w : ℕ} (ha : 9 ≤ a) (hw : m + (a-1)*a ≤ w) :
    6*(a*m)^2 ≤ w^3 := by
  let t := (a-1)*a
  have h : 24*a^2 ≤ 27*t := by
    dsimp [t]
    nlinarith [Nat.sub_add_cancel (show 1 ≤ a by omega)]
  have hh : 27*t*m^2 ≤ 4*(m+t)^3 := by
    zify
    nlinarith only [mul_nonneg (sq_nonneg ((m : ℤ) - 2*t))
      (show (0 : ℤ) ≤ 4*m+t by positivity)]
  change m + t ≤ w at hw
  nlinarith only [Nat.mul_le_mul_right (m^2) h, hh, Nat.pow_le_pow_left hw 3]

lemma square_bound {a n : ℕ} (ha : a = n.minFac) {m : ℕ} (hm : m ∣ n)
    (h : 1 < m) (hc : ¬ m.Prime) : a^2 ≤ m := by
  have hle := Nat.minFac_le_of_dvd (Nat.minFac_prime (ne_of_gt h)).two_le
    ((Nat.minFac_dvd m).trans hm)
  rw [ha]
  exact (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hc)

theorem pairs_or_cubes {n w : ℕ} (hn : 3072 < n) (hc : ¬ n.Prime)
    (hd : n ≤ n.totient + w) (hw : w^3 < 6*n^2) :
    (∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a*b) ∨
    (∃ a : ℕ, a.Prime ∧ n = a^3) := by
  let a := n.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  obtain ⟨m, he⟩ : a ∣ n := Nat.minFac_dvd n
  have hm : 1 < m := by
    have hlt : a < n := (Nat.not_prime_iff_minFac_lt (by omega)).mp hc
    by_contra! h
    exact (not_le_of_gt hlt) (he.le.trans (by simpa using Nat.mul_le_mul_left a h))
  by_cases hmp : m.Prime
  · exact Or.inl ⟨a,m,ha,hmp,he⟩
  have hmle : m ≤ w := by
    have h := prime_factor_deficit ha m
    rw [← he] at h
    omega
  rw [he] at hw hd
  have hmub : m < 6*a^2 := by
    by_contra! h
    apply not_le_of_gt hw
    calc
      _ = 6*a^2 * m^2 := by ring
      _ ≤ m*m^2 := Nat.mul_le_mul_right _ h
      _ = m^3 := by ring
      _ ≤ w^3 := Nat.pow_le_pow_left hmle _
  have ha9 : 9 ≤ a := by
    by_contra! h
    have h8 : a ≤ 8 := by omega
    have hh := Nat.pow_le_pow_left h8 2
    have hmul := Nat.mul_le_mul h8 (show m ≤ 384 by omega)
    omega
  have md : m ∣ n := ⟨a, he.trans (Nat.mul_comm _ _)⟩
  have hsq : a^2 ≤ m := square_bound rfl md hm hmp
  right
  by_cases h : a ∣ m
  · obtain ⟨k,hk⟩ := h
    have hka : a ≤ k := by
      rw [pow_two,hk] at hsq
      exact Nat.le_of_mul_le_mul_left hsq ha.pos
    by_cases hkk : a = k
    · exact ⟨a,ha,by rw [he,hk,← hkk]; ring⟩
    have hk1 : 1 < k := by omega
    have hkp : k.Prime := by
      by_contra hkc
      have kd : k ∣ n := dvd_trans (show k ∣ m from ⟨a,hk.trans (Nat.mul_comm _ _)⟩) md
      have hsk : a^2 ≤ k := square_bound rfl kd hk1 hkc
      have hm6 := Nat.mul_le_mul (show 6 ≤ a by omega) hsk
      omega
    rw [Nat.totient_mul_of_prime_of_dvd ha (show a ∣ m from ⟨k,hk⟩), hk,
        Nat.totient_mul ((Nat.coprime_primes ha hkp).mpr hkk), Nat.totient_prime ha,
        Nat.totient_prime hkp] at hd
    have ee : a*((a-1)*(k-1)) + a*k + (a-1)*a = a*(a*k) := by
      zify [show 1 ≤ a by omega, show 1 ≤ k by omega]
      ring
    exact False.elim (not_le_of_gt hw (amgm ha9 (by omega)))
  · have hf : m.totient + a ≤ m := by
      have hb := Nat.minFac_prime (ne_of_gt hm)
      obtain ⟨k,hk⟩ := Nat.minFac_dvd m
      have kl : 1 < k := by
        have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hmp
        by_contra! hh
        exact (not_le_of_gt hlt) (hk.le.trans (by simpa using Nat.mul_le_mul_left m.minFac hh))
      have kd : k ∣ n := dvd_trans (show k ∣ m from ⟨m.minFac,hk.trans (Nat.mul_comm _ _)⟩) md
      have ak : a ≤ k := Nat.minFac_le_of_dvd kl kd
      have hf := prime_factor_deficit hb k
      rw [← hk] at hf
      omega
    rw [Nat.totient_mul_of_prime_of_not_dvd ha h] at hd
    have mul := Nat.mul_le_mul_left (a-1) hf
    rw [Nat.mul_add] at mul
    have ee : (a-1)*m + m = a*m := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha.pos]
    exact False.elim (not_le_of_gt hw (amgm ha9 (by omega)))


theorem cube_unique {p N a b : ℕ} (h : (N-p+1)^3 < 6*p^2)
    (ha : p < a^3) (hab : a < b) (hb : b^3 ≤ N) : False := by
  have hs : 2*a^2 ≤ N-p+1 := by
    have le := Nat.pow_le_pow_left (show a+1 ≤ b by omega) 3
    have : a^3+2*a^2 ≤ N := by nlinarith
    omega
  have he : 6*p^2 ≤ (2*a^2)^3 := by
    nlinarith only [Nat.pow_le_pow_left ha.le 2, Nat.zero_le (a^6)]
  exact not_le_of_gt h (he.trans (Nat.pow_le_pow_left hs 3))

theorem main : H1 → H2 → OMA.R_oeis_a365339_R3_H4_R1.H3 := by
  intro transition wide p N hp hlt hN lower C sub last comp floor att mono cross
  have deficit (n : ℕ) (hn : n ∈ C) : n ≤ n.totient + (N-p+1) := by
    have hi := (mem_Ioc.mp (sub hn)).2
    have hf := floor n hn
    omega
  by_cases h : (N-p+1)^3 < 6*p^2
  · refine transition p N hp hlt hN lower h C Nat.totient sub last ?_ ?_ floor att mono cross
    · intro n hn
      have lo := (mem_Ioc.mp (sub hn)).1
      have hw := h.trans_le (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left lo.le 2))
      rcases pairs_or_cubes (by omega) (comp n hn) (deficit n hn) hw with
        ⟨a,b,ha,hb,e⟩ | ⟨a,ha,e⟩
      · exact Or.inl ⟨a,b,ha,hb,e,by rw [e, pair_score ha hb]⟩
      · exact Or.inr ⟨a,ha,e,by rw [e, Nat.totient_prime_pow ha (by decide)]⟩
    · intro a b ha hb
      obtain ⟨la,ua⟩ := mem_Ioc.mp (sub ha)
      obtain ⟨lb,ub⟩ := mem_Ioc.mp (sub hb)
      rcases lt_trichotomy a b with lt | eq | gt
      · exact (cube_unique h la lt ub).elim
      · exact eq
      · exact (cube_unique h lb gt ua).elim
  · refine wide p N hp hlt hN (le_of_not_gt h) C sub last comp ?_ floor att mono cross
    intro n hn q hq hd
    obtain ⟨m,he⟩ := hd
    have hs := prime_factor_deficit hq m
    rw [← he] at hs
    have hf := deficit n hn
    have lo := (mem_Ioc.mp (sub hn)).1
    exact (lo.trans_eq he).trans_le (Nat.mul_le_mul_left q (by omega))

end OMA.R_oeis_a365339_R3_H4_R1_H3_R1
