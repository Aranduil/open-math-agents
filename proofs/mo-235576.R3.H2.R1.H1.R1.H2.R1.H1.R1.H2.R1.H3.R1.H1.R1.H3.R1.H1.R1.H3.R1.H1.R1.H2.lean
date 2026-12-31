import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

/-!
# Splitting `p1 = 103, p2 = 109` by `p3` in `ω(m) = 6`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2` into `113..131`, `137..149`, `151..163`, `167..197` (with tail `p3 ≥ 199` eliminated).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma elim_upper_m6 {m p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4) (hq5 : 1 < q5) (hq6 : 1 < q6)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4) (hle5 : q5 ≤ p5) (hle6 : q6 ≤ p6)
    (hrat : 26 * (q1 * q2 * q3 * q4 * q5 * q6) <
      27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 := hm_ge hp4 (by rw [hpf]; simp)
  have he5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 := hm_ge hp6 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := m.factorization p5) hp5 hq5 hle5
  have hu6 := up_mono (e := m.factorization p6) hp6 hq6 hle6
  have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma omega6_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩


private lemma g_109_113 {q : ℕ} (hq : q.Prime) : q ≤ 109 ∨ 113 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_131_137 {q : ℕ} (hq : q.Prime) : q ≤ 131 ∨ 137 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_149_151 {q : ℕ} (hq : q.Prime) : q ≤ 149 ∨ 151 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_163_167 {q : ℕ} (hq : q.Prime) : q ≤ 163 ∨ 167 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_197_199 {q : ℕ} (hq : q.Prime) : q ≤ 197 ∨ 199 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma g_223_227 {q : ℕ} (hq : q.Prime) : q ≤ 223 ∨ 227 ≤ q := by
  by_contra h; rcases not_or.mp h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)


/-- Subcase `p1 = 103, p2 = 109, 113 ≤ p3 ≤ 131` in `ω(m) = 6`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 ≤ p) →
    103 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 < p → 109 ≤ p) →
    109 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 109 < p → 113 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 109 < p ∧ p ≤ 131) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `p1 = 103, p2 = 109, 137 ≤ p3 ≤ 149` in `ω(m) = 6`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 ≤ p) →
    103 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 < p → 109 ≤ p) →
    109 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 109 < p → 137 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 109 < p ∧ p ≤ 149) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `p1 = 103, p2 = 109, 151 ≤ p3 ≤ 163` in `ω(m) = 6`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 ≤ p) →
    103 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 < p → 109 ≤ p) →
    109 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 109 < p → 151 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 109 < p ∧ p ≤ 163) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `p1 = 103, p2 = 109, 167 ≤ p3 ≤ 197` in `ω(m) = 6`. -/
def H4 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 ≤ p) →
    103 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 103 < p → 109 ≤ p) →
    109 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → 109 < p → 167 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 109 < p ∧ p ≤ 197) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro sub1 sub2 sub3 sub4 m hodd hc6 hge hp1d hgt1 hle_old hm3 hm7 h841 h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd
    rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 103 := by
    have hm1 := hmem_p (by norm_num) hp1d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    have hle : p1 ≤ 103 := by rcases hm1 with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge p1 hp1 h1d)
  subst hp1_eq
  have hp2_lo : 109 ≤ p2 := hgt1 p2 hp2 h2d h12
  have hp2_hi : p2 ≤ 109 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle_old
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, hgtq, hqhi, h23, h34, h45, h56]
  have hp2_eq : p2 = 109 := le_antisymm hp2_hi hp2_lo
  subst hp2_eq
  have hge_lift3 : ∀ lo : ℕ, lo ≤ p3 → ∀ q : ℕ, q.Prime → q ∣ m → 109 < q → lo ≤ q := by
    intro lo hlo q hqp hqd hgt
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, hgt, hlo, h34, h45, h56]
  by_cases hcut : 199 ≤ p3
  · have h4 : 211 ≤ p4 := (g_199_211 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt hcut h34))
    have h5 : 223 ≤ p5 := (g_211_223 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4 h45))
    have h6 : 227 ≤ p6 := (g_223_227 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5 h56))
    exact elim_upper_m6 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl hcut h4 h5 h6 (by norm_num)
  · have hp3_hi_all : p3 ≤ 197 := (g_197_199 hp3).resolve_right hcut
    have hp3_1 : 113 ≤ p3 := (g_109_113 hp3).resolve_left (not_le_of_gt h23)
    by_cases hc1 : p3 ≤ 131
    · exact sub1 m hodd hc6 hge hp1d hgt1 h2d (hge_lift3 113 hp3_1) ⟨p3, hp3, h3d, h23, hc1⟩
        hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp3_2 : 137 ≤ p3 := (g_131_137 hp3).resolve_left hc1
      by_cases hc2 : p3 ≤ 149
      · exact sub2 m hodd hc6 hge hp1d hgt1 h2d (hge_lift3 137 hp3_2) ⟨p3, hp3, h3d, h23, hc2⟩
          hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · have hp3_3 : 151 ≤ p3 := (g_149_151 hp3).resolve_left hc2
        by_cases hc3 : p3 ≤ 163
        · exact sub3 m hodd hc6 hge hp1d hgt1 h2d (hge_lift3 151 hp3_3) ⟨p3, hp3, h3d, h23, hc3⟩
            hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
        · have hp3_4 : 167 ≤ p3 := (g_163_167 hp3).resolve_left hc3
          exact sub4 m hodd hc6 hge hp1d hgt1 h2d (hge_lift3 167 hp3_4) ⟨p3, hp3, h3d, h23, hp3_hi_all⟩
            hm3 hm7 h841 h6889 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1

section
namespace OmaMo235576Part0

-- Source: reductions/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H2.R1.lean

/-
# Elimination of `mo-235576` leaf `H1.R1.H3.R1.H1.R1.H2.R1.H1` via mod-12 quadratic reciprocity and O(1) `p6` window

Since `26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2`, every prime factor `q ∣ sigma 1 (m ^ 2)` satisfies
`(9 * m) ^ 2 ≡ 3 (mod q)`, so `q % 12 = 1 ∨ q % 12 = 11` by quadratic reciprocity, hence every
divisor `sigma 1 (p ^ (2 * e))` satisfies `sigma 1 (p ^ (2 * e)) % 12 ∈ {1, 11}` and avoids
`{5, 7, 17, 19, 29, 31, 41, 43, 67}`. Together with `SCALE = 10 ^ 20` fixed-point bounds,
an O(1) `[p_lo, p_hi]` window for `p6`, and recursive exponent splitting `e = ec` vs `e > ec`,
all prime 6-tuples in this leaf are eliminated by `decide +kernel`.
-/

namespace MO235576Mod12_H1_R1_H3_R1_H1_R1_H2_R1_H1

open ArithmeticFunction Finset

private def SCALE : ℕ := 10 ^ 20

private lemma scale_pos : 0 < SCALE := by decide

private lemma le_sigma_self (n : ℕ) (hn : n ≠ 0) : n ≤ sigma 1 n := by
  simpa [sigma_one_apply] using
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)

private def ubStep (U num den : ℕ) : ℕ := (U * num + den - 1) / den
private def lbStep (L num den : ℕ) : ℕ := (L * num) / den

private lemma ubStep_spec {U SA A s a num den : ℕ}
    (hU : SA * SCALE ≤ U * A) (hs : s * den ≤ num * a) (hden : 0 < den) :
    (SA * s) * SCALE ≤ ubStep U num den * (A * a) := by
  have h1 : (SA * s) * SCALE * den ≤ (U * num) * (A * a) := by
    calc (SA * s) * SCALE * den
        = (SA * SCALE) * (s * den) := by ring
      _ ≤ (U * A) * (num * a) := Nat.mul_le_mul hU hs
      _ = (U * num) * (A * a) := by ring
  have h2 : U * num ≤ ubStep U num den * den := by
    unfold ubStep
    have hdiv := Nat.div_add_mod (U * num + den - 1) den
    have hmod := Nat.mod_lt (U * num + den - 1) hden
    have hmul : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den := mul_comm _ _
    omega
  have h3 : (SA * s) * SCALE * den ≤ (ubStep U num den * (A * a)) * den := by
    calc (SA * s) * SCALE * den
        ≤ (U * num) * (A * a) := h1
      _ ≤ (ubStep U num den * den) * (A * a) := Nat.mul_le_mul_right _ h2
      _ = (ubStep U num den * (A * a)) * den := by ring
  exact Nat.le_of_mul_le_mul_right h3 hden

private lemma lbStep_spec {L SA A s a num den : ℕ}
    (hL : L * A ≤ SA * SCALE) (hs : num * a ≤ s * den) (hden : 0 < den) :
    lbStep L num den * (A * a) ≤ (SA * s) * SCALE := by
  have h1 : lbStep L num den * den ≤ L * num := by
    unfold lbStep; rw [mul_comm]; exact Nat.mul_div_le (L * num) den
  have h2 : lbStep L num den * (A * a) * den ≤ (SA * s) * SCALE * den := by
    calc lbStep L num den * (A * a) * den
        = (lbStep L num den * den) * (A * a) := by ring
      _ ≤ (L * num) * (A * a) := Nat.mul_le_mul_right _ h1
      _ = (L * A) * (num * a) := by ring
      _ ≤ (SA * SCALE) * (s * den) := Nat.mul_le_mul hL hs
      _ = (SA * s) * SCALE * den := by ring
  exact Nat.le_of_mul_le_mul_right h2 hden

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (∑ i ∈ range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
    induction k with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, add_right_comm, ih]
      zify [hp1]; ring
  rw [pow_succ'] at hgeom
  omega

private lemma sigma_prime_pow_mul_sub_le_of_ge {p q k : ℕ} (hp : p.Prime)
    (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigma 1 (p ^ k) * (q - 1) ≤ q * p ^ k := by
  have h1 := sigma_prime_pow_mul_sub_le p k hp
  have hqp' : p * (q - 1) ≤ q * (p - 1) := by
    zify [hp.one_le, (show 1 ≤ q by omega)]; nlinarith
  have h4 : sigma 1 (p ^ k) * (q - 1) * p ≤ (q * p ^ k) * p := by
    calc sigma 1 (p ^ k) * (q - 1) * p
        = sigma 1 (p ^ k) * (p * (q - 1)) := by ring
      _ ≤ sigma 1 (p ^ k) * (q * (p - 1)) := Nat.mul_le_mul_left _ hqp'
      _ = (sigma 1 (p ^ k) * (p - 1)) * q := by ring
      _ ≤ (p * p ^ k) * q := Nat.mul_le_mul_right _ h1
      _ = (q * p ^ k) * p := by ring
  exact Nat.le_of_mul_le_mul_right h4 hp.pos

private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPow p e * p * p + p + 1

private lemma sigmaPow_eq (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * e)) = sigmaPow p e := by
  rw [sigma_one_apply_prime_pow hp]
  have hshift : ∀ n : ℕ, (∑ i ∈ range (n + 1), p ^ i) * p * p + p + 1 =
      ∑ i ∈ range (n + 3), p ^ i := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_succ]; ring
    | succ k ih =>
      have hl : (∑ i ∈ range (k + 1 + 1), p ^ i) * p * p + p + 1 =
          ((∑ i ∈ range (k + 1), p ^ i) * p * p + p + 1) + p ^ (k + 1) * p * p := by
        rw [Finset.sum_range_succ]; ring
      have hr : ∑ i ∈ range (k + 1 + 3), p ^ i =
          (∑ i ∈ range (k + 3), p ^ i) + p ^ (k + 3) := Finset.sum_range_succ _ _
      have hp3 : p ^ (k + 1) * p * p = p ^ (k + 3) := by ring
      rw [hl, ih, hr, hp3]
  induction e with
  | zero => simp [sigmaPow]
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 = (2 * k) + 3 := by omega
    rw [hsplit, ← hshift (2 * k), ih]
    rfl

private lemma sigmaPow_mono_le {p k e : ℕ} (hp : p.Prime) (hke : k ≤ e) :
    sigmaPow p k * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * p ^ (2 * k) := by
  rw [sigmaPow_eq p e hp]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hke
  clear hke
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : sigmaPow p (k + d) * p * p ≤ sigmaPow p (k + d + 1) := by
      simp only [sigmaPow]; omega
    calc sigmaPow p k * p ^ (2 * (k + (d + 1)))
        = (sigmaPow p k * p ^ (2 * (k + d))) * p * p := by
          have : 2 * (k + (d + 1)) = 2 * (k + d) + 2 := by omega
          rw [this, pow_add]; ring
      _ ≤ (sigmaPow p (k + d) * p ^ (2 * k)) * p * p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
      _ = (sigmaPow p (k + d) * p * p) * p ^ (2 * k) := by ring
      _ ≤ sigmaPow p (k + d + 1) * p ^ (2 * k) := Nat.mul_le_mul_right _ hstep

private lemma sigma_prime_pow_lower_of_le {p q e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpq : p ≤ q) :
    (q * q + q + 1) * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * (q * q) := by
  have h1 : sigmaPow p 1 * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * p ^ (2 * 1) :=
    sigmaPow_mono_le hp he
  have hsp1 : sigmaPow p 1 = p * p + p + 1 := by simp [sigmaPow]
  rw [hsp1] at h1
  have hcomp : (q * q + q + 1) * (p * p) ≤ (p * p + p + 1) * (q * q) := by
    have : (p * p + p + 1) * (q * q) = (q * q + q + 1) * (p * p) + (q - p) * (p * q + p + q) := by
      zify [hpq]; ring
    omega
  have hp2 : 0 < p ^ (2 * 1) := pow_pos hp.pos _
  have h3 : (q * q + q + 1) * p ^ (2 * e) * p ^ (2 * 1) ≤
      sigma 1 (p ^ (2 * e)) * (q * q) * p ^ (2 * 1) := by
    calc (q * q + q + 1) * p ^ (2 * e) * p ^ (2 * 1)
        = ((q * q + q + 1) * (p * p)) * p ^ (2 * e) := by ring
      _ ≤ ((p * p + p + 1) * (q * q)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hcomp
      _ = ((p * p + p + 1) * p ^ (2 * e)) * (q * q) := by ring
      _ ≤ (sigma 1 (p ^ (2 * e)) * p ^ (2 * 1)) * (q * q) := Nat.mul_le_mul_right _ h1
      _ = sigma 1 (p ^ (2 * e)) * (q * q) * p ^ (2 * 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 hp2

private lemma zmod3_two_not_sq : ∀ y : ZMod 3, (2 : ZMod 3) ≠ y * y := by decide

-- Mod-12 quadratic reciprocity lemma: every prime q | sigma 1 (m^2) has q % 12 = 1 or 11.
private lemma prime_mod12_of_isSquare_three {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hsq : IsSquare (3 : ZMod q)) : q % 12 = 1 ∨ q % 12 = 11 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3ne : ((3 : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0)
    have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hd
    have := hq.two_le
    omega
  have hleg : legendreSym q 3 = 1 := by
    rw [legendreSym.eq_one_iff q h3ne]
    simpa using hsq
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)
      exact hq2 this.symm
    · exact h1
  have hq3_ne : q % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp (Nat.dvd_of_mod_eq_zero h0)
    exact hq3 this.symm
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h4 | h4
  · have hqr := legendreSym.quadratic_reciprocity_one_mod_four h4 (show (3 : ℕ) ≠ 2 by decide)
    simp only [Nat.cast_ofNat] at hqr
    rw [hleg] at hqr
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod3 with hm3 | hm3
    · left; omega
    · exfalso
      have hl : legendreSym 3 (q : ℤ) = legendreSym 3 2 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        simp only [Nat.cast_ofNat]
        have : (q : ℤ) % 3 = 2 := by omega
        rw [this]
      have hl2 : legendreSym 3 2 = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        intro ⟨x, hx⟩
        exact zmod3_two_not_sq x (by simpa using hx)
      rw [hl, hl2] at hqr
      norm_num at hqr
  · have hqr := legendreSym.quadratic_reciprocity_three_mod_four h4 (show (3 : ℕ) % 4 = 3 by decide)
    simp only [Nat.cast_ofNat] at hqr
    rw [hleg] at hqr
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod3 with hm3 | hm3
    · exfalso
      have hl : legendreSym 3 (q : ℤ) = legendreSym 3 1 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        simp only [Nat.cast_ofNat]
        have : (q : ℤ) % 3 = 1 := by omega
        rw [this]
      have hl1 : legendreSym 3 1 = 1 := legendreSym.at_one 3
      rw [hl, hl1] at hqr
      norm_num at hqr
    · right; omega

private lemma dvd_sigma_mod12 {m d : ℕ} (hm_odd : Odd m) (hm0 : m ≠ 0)
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) (h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hd : d ∣ sigma 1 (m ^ 2)) : d % 12 = 1 ∨ d % 12 = 11 := by
  have hm2_ge : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (m ^ 2) (by omega)
  have h26 : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
  have hsig_odd : sigma 1 (m ^ 2) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hm_odd
    have hm2_odd : m ^ 2 % 2 = 1 := by rw [hk]; ring_nf; omega
    obtain ⟨t, ht⟩ := h4
    omega
  have hsig_pos : 0 < sigma 1 (m ^ 2) := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hsig_pos
  have hprime_mod12 : ∀ q : ℕ, q.Prime → q ∣ sigma 1 (m ^ 2) → q % 12 = 1 ∨ q % 12 = 11 := by
    intro q hq hqd
    have hq2 : q ≠ 2 := by
      rintro rfl; obtain ⟨t, ht⟩ := hqd; omega
    have hq3 : q ≠ 3 := by
      rintro rfl; exact hs3 hqd
    have hsq : IsSquare (3 : ZMod q) := by
      refine ⟨(9 * m : ZMod q), ?_⟩
      have hnat : (9 * m) ^ 2 = 78 * sigma 1 (m ^ 2) + 3 := by
        calc (9 * m) ^ 2 = 3 * (27 * m ^ 2) := by ring
          _ = 3 * (26 * sigma 1 (m ^ 2) + 1) := by rw [← h26]
          _ = 78 * sigma 1 (m ^ 2) + 3 := by ring
      have hcast : ((9 * m : ℕ) : ZMod q) * ((9 * m : ℕ) : ZMod q) =
          ((78 * sigma 1 (m ^ 2) + 3 : ℕ) : ZMod q) := by
        rw [← sq, ← Nat.cast_pow, hnat]
      have h0 : (sigma 1 (m ^ 2) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
      push_cast [h0] at hcast
      simpa using hcast.symm
    exact prime_mod12_of_isSquare_three hq hq2 hq3 hsq
  -- Strong induction on d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd1
    · left; decide
    · have hq : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hqd : d.minFac ∣ d := Nat.minFac_dvd d
      have hq_sig : d.minFac ∣ sigma 1 (m ^ 2) := dvd_trans hqd hd
      have hqm := hprime_mod12 d.minFac hq hq_sig
      obtain ⟨k, hk⟩ := hqd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      have hk_lt : k < d := by
        have h2 := hq.two_le
        nlinarith
      have hkd : k ∣ sigma 1 (m ^ 2) := dvd_trans ⟨d.minFac, by linarith [hk]⟩ hd
      have hkm := ih k hk_lt hkd hk_pos
      rw [hk, Nat.mul_mod]
      rcases hqm with h1 | h1 <;> rcases hkm with h2 | h2 <;> simp [h1, h2]

private def eAllowed (p e : ℕ) : Bool :=
  let s := sigmaPow p e
  (s % 12 == 1 || s % 12 == 11) &&
    s % 5 != 0 && s % 7 != 0 && s % 17 != 0 && s % 19 != 0 &&
    s % 29 != 0 && s % 31 != 0 && s % 41 != 0 && s % 43 != 0 && s % 67 != 0

private def nextAllowed (p e0 : ℕ) : ℕ :=
  if eAllowed p e0 then e0
  else if eAllowed p (e0 + 1) then e0 + 1
  else if eAllowed p (e0 + 2) then e0 + 2
  else if eAllowed p (e0 + 3) then e0 + 3
  else if eAllowed p (e0 + 4) then e0 + 4
  else if eAllowed p (e0 + 5) then e0 + 5
  else e0 + 6

private lemma nextAllowed_le {p e0 e : ℕ} (hle : e0 ≤ e) (hok : eAllowed p e = true) :
    nextAllowed p e0 ≤ e := by
  unfold nextAllowed
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact hle
  · by_contra hlt; have : e = e0 := by omega
    subst this; exact h0 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 := by omega
    rcases this with rfl | rfl
    · exact h0 hok
    · exact h1 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 ∨ e = e0 + 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
    · exact h4 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 ∨ e = e0 + 4 ∨ e = e0 + 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
    · exact h4 hok
    · exact h5 hok

private lemma eAllowed_of_dvd {m p : ℕ} (hm_odd : Odd m) (hm0 : m ≠ 0) (hp : p.Prime)
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) (hs5 : ¬ 5 ∣ sigma 1 (m ^ 2))
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs17 : ¬ 17 ∣ sigma 1 (m ^ 2))
    (hs19 : ¬ 19 ∣ sigma 1 (m ^ 2)) (hs29 : ¬ 29 ∣ sigma 1 (m ^ 2))
    (hs31 : ¬ 31 ∣ sigma 1 (m ^ 2)) (hs41 : ¬ 41 ∣ sigma 1 (m ^ 2))
    (hs43 : ¬ 43 ∣ sigma 1 (m ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2))
    (h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hdvd : sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2)) :
    eAllowed p (m.factorization p) = true := by
  have hs_eq : sigmaPow p (m.factorization p) = sigma 1 (p ^ (2 * m.factorization p)) :=
    (sigmaPow_eq p _ hp).symm
  have h12 := dvd_sigma_mod12 hm_odd hm0 hs3 h4 heq hdvd
  have hnot : ∀ r : ℕ, ¬ r ∣ sigma 1 (m ^ 2) → sigmaPow p (m.factorization p) % r ≠ 0 := by
    intro r hnr h0
    exact hnr (dvd_trans (by rw [← hs_eq]; exact Nat.dvd_of_mod_eq_zero h0) hdvd)
  have h5 := hnot 5 hs5
  have h7 := hnot 7 hs7
  have h17 := hnot 17 hs17
  have h19 := hnot 19 hs19
  have h29 := hnot 29 hs29
  have h31 := hnot 31 hs31
  have h41 := hnot 41 hs41
  have h43 := hnot 43 hs43
  have h67 := hnot 67 hs67
  rw [← hs_eq] at h12
  unfold eAllowed
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h5⟩, h7⟩, h17⟩, h19⟩, h29⟩, h31⟩, h41⟩, h43⟩, h67⟩

private def hasDivOdd (n d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivOdd n (d + 2) f

private lemma hasDivOdd_false_of_prime {n d fuel : ℕ} (hn : n.Prime) (hd : 2 ≤ d) :
    hasDivOdd n d fuel = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold hasDivOdd
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hn.eq_one_or_self_of_dvd d hdiv with h | h
      · omega
      · subst h; nlinarith
    · exact ih (by omega)

private def isPrimeOdd (n : ℕ) : Bool :=
  if n < 3 then false
  else if n % 2 == 0 then false
  else !hasDivOdd n 3 (n / 2 + 1)

private lemma isPrimeOdd_of_prime {n : ℕ} (hn : n.Prime) (h3 : 3 ≤ n) (hodd : n % 2 = 1) :
    isPrimeOdd n = true := by
  unfold isPrimeOdd
  have h1 : ¬ n < 3 := by omega
  have h2 : ¬ (n % 2 == 0) := by simp [hodd]
  rw [if_neg h1, if_neg h2, hasDivOdd_false_of_prime hn (by decide)]
  rfl

private lemma false_of_bounds {m U L : ℕ} (hm_gt : SCALE < m ^ 2)
    (hU : sigma 1 (m ^ 2) * SCALE ≤ U * m ^ 2)
    (hL : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hbad : 27 * SCALE ≤ 26 * L ∨ 26 * U < 27 * SCALE) : False := by
  have hm2_ge : 1 ≤ m ^ 2 := by have := scale_pos; omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (m ^ 2) (by omega)
  have h26 : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
  rcases hbad with hLbad | hUbad
  · have h1 : 27 * SCALE * m ^ 2 ≤ 26 * sigma 1 (m ^ 2) * SCALE := by
      calc 27 * SCALE * m ^ 2
          ≤ (26 * L) * m ^ 2 := Nat.mul_le_mul_right _ hLbad
        _ = 26 * (L * m ^ 2) := by ring
        _ ≤ 26 * (sigma 1 (m ^ 2) * SCALE) := Nat.mul_le_mul_left _ hL
        _ = 26 * sigma 1 (m ^ 2) * SCALE := by ring
    have h2 : 26 * sigma 1 (m ^ 2) * SCALE + SCALE = 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + SCALE
          = (26 * sigma 1 (m ^ 2) + 1) * SCALE := by ring
        _ = (27 * m ^ 2) * SCALE := by rw [h26]
        _ = 27 * SCALE * m ^ 2 := by ring
    have := scale_pos
    omega
  · have hUle : 26 * U + 1 ≤ 27 * SCALE := hUbad
    have h1 : 26 * sigma 1 (m ^ 2) * SCALE + m ^ 2 ≤ 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + m ^ 2
          = 26 * (sigma 1 (m ^ 2) * SCALE) + m ^ 2 := by ring
        _ ≤ 26 * (U * m ^ 2) + m ^ 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hU) _
        _ = (26 * U + 1) * m ^ 2 := by ring
        _ ≤ (27 * SCALE) * m ^ 2 := Nat.mul_le_mul_right _ hUle
    have h2 : 26 * sigma 1 (m ^ 2) * SCALE + SCALE = 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + SCALE
          = (26 * sigma 1 (m ^ 2) + 1) * SCALE := by ring
        _ = (27 * m ^ 2) * SCALE := by rw [h26]
        _ = 27 * SCALE * m ^ 2 := by ring
    omega

-- O(1) p6 window checker!
private def findHi (U q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 => if 26 * ubStep U q (q - 1) < 27 * SCALE then q else findHi U (q + 1) f

private def findLo (L prev q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 =>
    if q ≤ prev then prev
    else if 27 * SCALE ≤ 26 * lbStep L (q * q + q + 1) (q * q) then q
    else findLo L prev (q - 1) f

private def checkP6At (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow q ec
    let den := q ^ (2 * ec)
    if 27 * SCALE ≤ 26 * lbStep L sp den then true
    else if 26 * ubStep U sp den < 27 * SCALE then
      checkP6At q f (nextAllowed q (ec + 1)) U L
    else false

private lemma false_of_checkP6At {m A5 SA5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp6 : p6.Prime)
    (he6_ge : ec ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU5 : SA5 * SCALE ≤ U * A5) (hL5 : L * A5 ≤ SA5 * SCALE)
    (hm2 : m ^ 2 = A5 * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA5 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP6At p6 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP6At] at hchk
  | succ f ih =>
    simp only [checkP6At] at hchk
    have hden_pos : 0 < p6 ^ (2 * ec) := pow_pos hp6.pos _
    split_ifs at hchk with hLbad hUbad
    · have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_ge) hden_pos
      rw [← hm2, ← hsig] at hL6
      have hU6 := ubStep_spec hU5 (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
        (by have := hp6.two_le; omega)
      rw [← hm2, ← hsig] at hU6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inl hLbad)
    · rcases eq_or_lt_of_le he6_ge with he_eq | hgt
      · have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_ge) hden_pos
        have hsp : sigma 1 (p6 ^ (2 * m.factorization p6)) * p6 ^ (2 * ec) ≤ sigmaPow p6 ec * p6 ^ (2 * m.factorization p6) := by
          rw [← he_eq, sigmaPow_eq p6 ec hp6]
        have hU6 := ubStep_spec hU5 hsp hden_pos
        rw [← hm2, ← hsig] at hL6 hU6
        exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hUbad)
      · exact ih (nextAllowed_le hgt he6_ok) hchk

private def checkP6Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, q, p_hi, U, L =>
    if q ≥ p_hi then true
    else if !isPrimeOdd q then checkP6Loop f (q + 2) p_hi U L
    else checkP6At q 3 (nextAllowed q 1) U L && checkP6Loop f (q + 2) p_hi U L

private lemma checkP6Loop_sound {fuel q p_hi U L p6 : ℕ}
    (hchk : checkP6Loop fuel q p_hi U L = true) (hq_odd : q % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hqp : q ≤ p6) (hp6_lt : p6 < p_hi) (hp6_pr : isPrimeOdd p6 = true) :
    checkP6At p6 3 (nextAllowed p6 1) U L = true := by
  induction fuel generalizing q with
  | zero => simp [checkP6Loop] at hchk
  | succ f ih =>
    unfold checkP6Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hqp with rfl | hlt
      · simp [hp6_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP6 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 1) ((27 * SCALE) / D_u)
    let p_hi := findHi U p_hi0 8
    let D_l := 27 * SCALE - 26 * L
    let p_lo0 := max prev_p ((26 * L) / D_l)
    let p_lo := findLo L prev_p p_lo0 8
    if !(26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE) then false
    else if p_lo > prev_p && !(27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo)) then false
    else if p_lo + 1 ≥ p_hi then true
    else
      let q0 := if (p_lo + 1) % 2 == 1 then p_lo + 1 else p_lo + 2
      checkP6Loop (p_hi - q0 + 1) q0 p_hi U L

private lemma false_of_checkP6 {m A5 SA5 prev_p p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp6 : p6.Prime) (hp6_odd : p6 % 2 = 1) (h56 : prev_p < p6)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU5 : SA5 * SCALE ≤ U * A5) (hL5 : L * A5 ≤ SA5 * SCALE)
    (hm2 : m ^ 2 = A5 * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA5 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP6 prev_p U L = true) : False := by
  unfold checkP6 at hchk
  have hp6_ge3 : 3 ≤ p6 := by omega
  have hsig_p6_ge : p6 ^ (2 * m.factorization p6) ≤ sigma 1 (p6 ^ (2 * m.factorization p6)) :=
    le_sigma_self _ (pow_ne_zero _ hp6.ne_zero)
  have hU6_gen := ubStep_spec hU5 (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL5bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A5 * p6 ^ (2 * m.factorization p6))
          = (L * A5) * p6 ^ (2 * m.factorization p6) := by ring
        _ ≤ (SA5 * SCALE) * sigma 1 (p6 ^ (2 * m.factorization p6)) :=
            Nat.mul_le_mul hL5 hsig_p6_ge
        _ = (SA5 * sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL5bad)
  rw [if_neg hL5bad] at hchk
  by_cases hU5bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU5bad] at hchk; simp at hchk
  rw [if_neg hU5bad] at hchk
  dsimp only at hchk
  set p_hi := findHi U (max (prev_p + 1) (27 * SCALE / (27 * SCALE - 26 * U))) 8
  set p_lo := findLo L prev_p (max prev_p (26 * L / (27 * SCALE - 26 * L))) 8
  have hphi_ge : prev_p + 1 ≤ p_hi := by
    have haux : ∀ (U q f : ℕ), q ≤ findHi U q f := by
      intro U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHi; split_ifs
        · exact le_rfl
        · exact le_trans (Nat.le_succ q) (ih (q + 1))
    exact le_trans (le_max_left _ _) (haux _ _ _)
  have hplo_ge : prev_p ≤ p_lo := by
    have haux : ∀ (L prev q f : ℕ), prev ≤ q → prev ≤ findLo L prev q f := by
      intro L prev q f hle
      induction f generalizing q with
      | zero => exact hle
      | succ f ih =>
        unfold findLo; split_ifs with h1 h2
        · exact le_rfl
        · exact hle
        · exact ih (q - 1) (by omega)
    exact haux _ _ _ _ (le_max_left _ _)
  by_cases hphi_ok : 26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE
  · have h1 : (!decide (26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hplo_bad : (decide (p_lo > prev_p) && !decide (27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo))) = true
    · rw [if_pos hplo_bad] at hchk; simp at hchk
    rw [if_neg hplo_bad] at hchk
    have hplo_impl : prev_p < p_lo → 27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo) := by
      intro hgt
      by_contra hnot
      apply hplo_bad
      simp [hgt, hnot]
    rcases le_or_gt p_hi p6 with hge_hi | hlt_hi
    · have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 (by omega) hge_hi) (by omega)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · rcases le_or_gt p6 p_lo with hle_lo | hgt_lo
      · have hplo_ok := hplo_impl (by omega)
        have hL6 := lbStep_spec hL5 (sigma_prime_pow_lower_of_le hp6 he6_1 hle_lo)
          (Nat.mul_pos (by omega) (by omega))
        rw [← hm2, ← hsig] at hL6
        exact false_of_bounds hm_gt hU6_gen hL6 heq (Or.inl hplo_ok)
      · have hngap : ¬ (p_lo + 1 ≥ p_hi) := by omega
        rw [if_neg hngap] at hchk
        set q0 := if (p_lo + 1) % 2 == 1 then p_lo + 1 else p_lo + 2
        have hq0_odd : q0 % 2 = 1 := by
          simp only [q0]; split_ifs with h
          · simpa using h
          · simp at h; omega
        have hq0_le : q0 ≤ p6 := by
          simp only [q0]; split_ifs with h
          · omega
          · simp at h; omega
        have hAt := checkP6Loop_sound hchk hq0_odd hp6_odd hq0_le hlt_hi
          (isPrimeOdd_of_prime hp6 hp6_ge3 hp6_odd)
        exact false_of_checkP6At hm_gt hp6 (nextAllowed_le he6_1 he6_ok) he6_ok
          hU5 hL5 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p5 loop with recursive exponent splitting!
private def ubPow (U p : ℕ) : ℕ → ℕ
  | 0 => U
  | k + 1 => ubPow (ubStep U p (p - 1)) p k

private def checkP5At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP6 p U_gen L_ge then true
    else
      checkP6 p (ubStep U sp den) L_ge &&
      checkP5At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP5At {m A4 SA4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp6_odd : p6 % 2 = 1) (h56 : p5 < p6)
    (he5_ge : ec ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU4 : SA4 * SCALE ≤ U * A4) (hL4 : L * A4 ≤ SA4 * SCALE)
    (hm2 : m ^ 2 = A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP5At p5 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP5At] at hchk
  | succ f ih =>
    simp only [checkP5At] at hchk
    have hden_pos : 0 < p5 ^ (2 * ec) := pow_pos hp5.pos _
    have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU5 := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
        (by have := hp5.two_le; omega)
      exact false_of_checkP6 hm_gt hp5.two_le hp6 hp6_odd h56 he6_1 he6_ok hU5 hL5 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he5_ge with he_eq | hgt
      · have hsp : sigma 1 (p5 ^ (2 * m.factorization p5)) * p5 ^ (2 * ec) ≤ sigmaPow p5 ec * p5 ^ (2 * m.factorization p5) := by
          rw [← he_eq, sigmaPow_eq p5 ec hp5]
        have hU5 := ubStep_spec hU4 hsp hden_pos
        exact false_of_checkP6 hm_gt hp5.two_le hp6 hp6_odd h56 he6_1 he6_ok
          hU5 hL5 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he5_ok) hchk.2

private def checkP5Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP5Loop f (p + 2) p_hi U L
    else checkP5At p 3 (nextAllowed p 1) U L && checkP5Loop f (p + 2) p_hi U L

private lemma checkP5Loop_sound {fuel p p_hi U L p5 : ℕ}
    (hchk : checkP5Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp5_odd : p5 % 2 = 1)
    (hpp : p ≤ p5) (hp5_lt : p5 < p_hi) (hp5_pr : isPrimeOdd p5 = true) :
    checkP5At p5 3 (nextAllowed p5 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP5Loop] at hchk
  | succ f ih =>
    unfold checkP5Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp5_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def findHiK (k U q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 => if 26 * ubPow U q k < 27 * SCALE then q else findHiK k U (q + 2) f

private def checkP5 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((54 * SCALE) / D_u + 2)
    let p_hi := findHiK 2 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 2 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP5Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP5 {m A4 SA4 prev_p p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h45 : prev_p < p5) (h56 : p5 < p6)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU4 : SA4 * SCALE ≤ U * A4) (hL4 : L * A4 ≤ SA4 * SCALE)
    (hm2 : m ^ 2 = A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP5 prev_p U L = true) : False := by
  unfold checkP5 at hchk
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU5_gen := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL4bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
          = (L * A4) * (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA4 * SCALE) * (sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL4 (Nat.mul_le_mul hsig5 hsig6)
        _ = (SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL4bad)
  rw [if_neg hL4bad] at hchk
  by_cases hU4bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU4bad] at hchk; simp at hchk
  rw [if_neg hU4bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (54 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 2 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 2 < 27 * SCALE
  · have h1 : (!decide (26 * ubPow U p_hi 2 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p5 with hge_hi | hlt_hi
    · have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge hge_hi) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge (le_trans hge_hi (le_of_lt h56))) (by omega)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p5 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp5_ge3 : 3 ≤ p5 := by omega
      have hAt := checkP5Loop_sound hchk hp0_odd hp5_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp5 hp5_ge3 hp5_odd)
      exact false_of_checkP5At hm_gt hp5 hp6 hp6_odd h56
        (nextAllowed_le he5_1 he5_ok) he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubPow U p_hi 2 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p4 loop with recursive exponent splitting!
private def checkP4At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP5 p U_gen L_ge then true
    else
      checkP5 p (ubStep U sp den) L_ge &&
      checkP4At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP4At {m A3 SA3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4_ge : ec ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU3 : SA3 * SCALE ≤ U * A3) (hL3 : L * A3 ≤ SA3 * SCALE)
    (hm2 : m ^ 2 = A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP4At p4 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP4At] at hchk
  | succ f ih =>
    simp only [checkP4At] at hchk
    have hden_pos : 0 < p4 ^ (2 * ec) := pow_pos hp4.pos _
    have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU4 := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
        (by have := hp4.two_le; omega)
      exact false_of_checkP5 hm_gt hp4.two_le hp5 hp6 hp5_odd hp6_odd h45 h56
        he5_1 he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he4_ge with he_eq | hgt
      · have hsp : sigma 1 (p4 ^ (2 * m.factorization p4)) * p4 ^ (2 * ec) ≤ sigmaPow p4 ec * p4 ^ (2 * m.factorization p4) := by
          rw [← he_eq, sigmaPow_eq p4 ec hp4]
        have hU4 := ubStep_spec hU3 hsp hden_pos
        exact false_of_checkP5 hm_gt hp4.two_le hp5 hp6 hp5_odd hp6_odd h45 h56
          he5_1 he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he4_ok) hchk.2

private def checkP4Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP4Loop f (p + 2) p_hi U L
    else checkP4At p 3 (nextAllowed p 1) U L && checkP4Loop f (p + 2) p_hi U L

private lemma checkP4Loop_sound {fuel p p_hi U L p4 : ℕ}
    (hchk : checkP4Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (hpp : p ≤ p4) (hp4_lt : p4 < p_hi) (hp4_pr : isPrimeOdd p4 = true) :
    checkP4At p4 3 (nextAllowed p4 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP4Loop] at hchk
  | succ f ih =>
    unfold checkP4Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp4_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP4 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((81 * SCALE) / D_u + 2)
    let p_hi := findHiK 3 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 3 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP4Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP4 {m A3 SA3 prev_p p4 p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h34 : prev_p < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU3 : SA3 * SCALE ≤ U * A3) (hL3 : L * A3 ≤ SA3 * SCALE)
    (hm2 : m ^ 2 = A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP4 prev_p U L = true) : False := by
  unfold checkP4 at hchk
  have hsig4 := le_sigma_self (p4 ^ (2 * m.factorization p4)) (pow_ne_zero _ hp4.ne_zero)
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU4_gen := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
    (by have := hp4.two_le; omega)
  have hU5_gen := ubStep_spec hU4_gen (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL3bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
              p6 ^ (2 * m.factorization p6))
          = (L * A3) * (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
              p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA3 * SCALE) * (sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL3 (Nat.mul_le_mul (Nat.mul_le_mul hsig4 hsig5) hsig6)
        _ = (SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL3bad)
  rw [if_neg hL3bad] at hchk
  by_cases hU3bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU3bad] at hchk; simp at hchk
  rw [if_neg hU3bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (81 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 3 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 3 < 27 * SCALE
  · have h1 : (!decide (26 * ubPow U p_hi 3 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p4 with hge_hi | hlt_hi
    · have hU4 := ubStep_spec hU3
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p4) hp4 hphi_ge hge_hi) (by omega)
      have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge (le_trans hge_hi (le_of_lt h45))) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h45 h56)))) (by omega)
      have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_1) (pow_pos hp4.pos _)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p4 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp4_ge3 : 3 ≤ p4 := by omega
      have hAt := checkP4Loop_sound hchk hp0_odd hp4_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp4 hp4_ge3 hp4_odd)
      exact false_of_checkP4At hm_gt hp4 hp5 hp6 hp5_odd hp6_odd h45 h56
        (nextAllowed_le he4_1 he4_ok) he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubPow U p_hi 3 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p3At / p3 loop for (p1, p2) or (p1, p2, p3 in [a, b]) leaves!
private def checkP3At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP4 p U_gen L_ge then true
    else
      checkP4 p (ubStep U sp den) L_ge &&
      checkP3At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP3At {m A2 SA2 p3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3_ge : ec ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU2 : SA2 * SCALE ≤ U * A2) (hL2 : L * A2 ≤ SA2 * SCALE)
    (hm2 : m ^ 2 = A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP3At p3 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP3At] at hchk
  | succ f ih =>
    simp only [checkP3At] at hchk
    have hden_pos : 0 < p3 ^ (2 * ec) := pow_pos hp3.pos _
    have hL3 := lbStep_spec hL2 (sigmaPow_mono_le hp3 he3_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le p3 (2 * m.factorization p3) hp3)
        (by have := hp3.two_le; omega)
      exact false_of_checkP4 hm_gt hp3.two_le hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he3_ge with he_eq | hgt
      · have hsp : sigma 1 (p3 ^ (2 * m.factorization p3)) * p3 ^ (2 * ec) ≤ sigmaPow p3 ec * p3 ^ (2 * m.factorization p3) := by
          rw [← he_eq, sigmaPow_eq p3 ec hp3]
        have hU3 := ubStep_spec hU2 hsp hden_pos
        exact false_of_checkP4 hm_gt hp3.two_le hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
          he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he3_ok) hchk.2

private def checkP3Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP3Loop f (p + 2) p_hi U L
    else checkP3At p 3 (nextAllowed p 1) U L && checkP3Loop f (p + 2) p_hi U L

private lemma checkP3Loop_sound {fuel p p_hi U L p3 : ℕ}
    (hchk : checkP3Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp3_odd : p3 % 2 = 1)
    (hpp : p ≤ p3) (hp3_lt : p3 < p_hi) (hp3_pr : isPrimeOdd p3 = true) :
    checkP3At p3 3 (nextAllowed p3 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP3Loop] at hchk
  | succ f ih =>
    unfold checkP3Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp3_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP3 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((108 * SCALE) / D_u + 2)
    let p_hi := findHiK 4 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 4 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP3Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP3 {m A2 SA2 prev_p p3 p4 p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : prev_p < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU2 : SA2 * SCALE ≤ U * A2) (hL2 : L * A2 ≤ SA2 * SCALE)
    (hm2 : m ^ 2 = A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP3 prev_p U L = true) : False := by
  unfold checkP3 at hchk
  have hsig3 := le_sigma_self (p3 ^ (2 * m.factorization p3)) (pow_ne_zero _ hp3.ne_zero)
  have hsig4 := le_sigma_self (p4 ^ (2 * m.factorization p4)) (pow_ne_zero _ hp4.ne_zero)
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU3_gen := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le p3 (2 * m.factorization p3) hp3)
    (by have := hp3.two_le; omega)
  have hU4_gen := ubStep_spec hU3_gen (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
    (by have := hp4.two_le; omega)
  have hU5_gen := ubStep_spec hU4_gen (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL2bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
              p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
          = (L * A2) * (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
              p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA2 * SCALE) * (sigma 1 (p3 ^ (2 * m.factorization p3)) *
              sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsig3 hsig4) hsig5) hsig6)
        _ = (SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
              sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL2bad)
  rw [if_neg hL2bad] at hchk
  by_cases hU2bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU2bad] at hchk; simp at hchk
  rw [if_neg hU2bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (108 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 4 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 4 < 27 * SCALE
  · have hphi_neg : (!decide (26 * ubPow U p_hi 4 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [hphi_neg] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p3 with hge_hi | hlt_hi
    · have hU3 := ubStep_spec hU2
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p3) hp3 hphi_ge hge_hi) (by omega)
      have hU4 := ubStep_spec hU3
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p4) hp4 hphi_ge (le_trans hge_hi (le_of_lt h34))) (by omega)
      have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h34 h45)))) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h34 (lt_trans h45 h56))))) (by omega)
      have hL3 := lbStep_spec hL2 (sigmaPow_mono_le hp3 he3_1) (pow_pos hp3.pos _)
      have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_1) (pow_pos hp4.pos _)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p3 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp3_ge3 : 3 ≤ p3 := by omega
      have hAt := checkP3Loop_sound hchk hp0_odd hp3_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
      exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hAt
  · have hphi_pos : (!decide (26 * ubPow U p_hi 4 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [hphi_pos] at hchk; simp at hchk

-- p2At / p1At wrappers for clean 1-line top-level dispatch!
private def checkP2At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP3 p U_gen L_ge then true
    else
      checkP3 p (ubStep U sp den) L_ge &&
      checkP2At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP2At {m A1 SA1 p2 p3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2_ge : ec ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU1 : SA1 * SCALE ≤ U * A1) (hL1 : L * A1 ≤ SA1 * SCALE)
    (hm2 : m ^ 2 = A1 * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
      p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA1 * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP2At p2 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP2At] at hchk
  | succ f ih =>
    simp only [checkP2At] at hchk
    have hden_pos : 0 < p2 ^ (2 * ec) := pow_pos hp2.pos _
    have hL2 := lbStep_spec hL1 (sigmaPow_mono_le hp2 he2_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le p2 (2 * m.factorization p2) hp2)
        (by have := hp2.two_le; omega)
      exact false_of_checkP3 hm_gt hp2.two_le hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        h23 h34 h45 h56 he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he2_ge with he_eq | hgt
      · have hsp : sigma 1 (p2 ^ (2 * m.factorization p2)) * p2 ^ (2 * ec) ≤ sigmaPow p2 ec * p2 ^ (2 * m.factorization p2) := by
          rw [← he_eq, sigmaPow_eq p2 ec hp2]
        have hU2 := ubStep_spec hU1 hsp hden_pos
        exact false_of_checkP3 hm_gt hp2.two_le hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          h23 h34 h45 h56 he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU2 hL2 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he2_ok) hchk.2

private def checkP2P3Range (p2 lo hi : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p2 ec
    let den := p2 ^ (2 * ec)
    let U_gen := ubStep U p2 (p2 - 1)
    let L_ge := lbStep L sp den
    let q0 := if lo % 2 == 1 then lo else lo + 1
    if checkP3Loop (hi + 1 - q0 + 1) q0 (hi + 1) U_gen L_ge then true
    else
      checkP3Loop (hi + 1 - q0 + 1) q0 (hi + 1) (ubStep U sp den) L_ge &&
      checkP2P3Range p2 lo hi f (nextAllowed p2 (ec + 1)) U L

private lemma false_of_checkP2P3Range {m A1 SA1 p2 p3 p4 p5 p6 lo hi fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hlo : lo ≤ p3) (hhi : p3 ≤ hi) (hp3_ge3 : 3 ≤ p3)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2_ge : ec ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU1 : SA1 * SCALE ≤ U * A1) (hL1 : L * A1 ≤ SA1 * SCALE)
    (hm2 : m ^ 2 = A1 * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
      p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA1 * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP2P3Range p2 lo hi fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP2P3Range] at hchk
  | succ f ih =>
    simp only [checkP2P3Range] at hchk
    have hden_pos : 0 < p2 ^ (2 * ec) := pow_pos hp2.pos _
    have hL2 := lbStep_spec hL1 (sigmaPow_mono_le hp2 he2_ge) hden_pos
    set q0 := if lo % 2 == 1 then lo else lo + 1
    have hq0_odd : q0 % 2 = 1 := by
      simp only [q0]; split_ifs with h
      · simpa using h
      · simp at h; omega
    have hq0_le : q0 ≤ p3 := by
      simp only [q0]; split_ifs with h
      · omega
      · simp at h; omega
    split_ifs at hchk with hgen
    · have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le p2 (2 * m.factorization p2) hp2)
        (by have := hp2.two_le; omega)
      have hAt := checkP3Loop_sound hgen hq0_odd hp3_odd hq0_le (by omega)
        (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
      exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hAt
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he2_ge with he_eq | hgt
      · have hsp : sigma 1 (p2 ^ (2 * m.factorization p2)) * p2 ^ (2 * ec) ≤ sigmaPow p2 ec * p2 ^ (2 * m.factorization p2) := by
          rw [← he_eq, sigmaPow_eq p2 ec hp2]
        have hU2 := ubStep_spec hU1 hsp hden_pos
        have hAt := checkP3Loop_sound hchk.1 hq0_odd hp3_odd hq0_le (by omega)
          (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
        exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
          (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU2 hL2 hm2 hsig heq hAt
      · exact ih (nextAllowed_le hgt he2_ok) hchk.2

private def checkP1P2 (p1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, ec =>
    let sp := sigmaPow p1 ec
    let den := p1 ^ (2 * ec)
    let U_gen := ubStep SCALE p1 (p1 - 1)
    let L_ge := lbStep SCALE sp den
    if checkP2At p2 3 (nextAllowed p2 1) U_gen L_ge then true
    else
      checkP2At p2 3 (nextAllowed p2 1) (ubStep SCALE sp den) L_ge &&
      checkP1P2 p1 p2 f (nextAllowed p1 (ec + 1))

private lemma false_of_checkP1P2 {m p1 p2 p3 p4 p5 p6 fuel ec : ℕ}
    (hm_gt : SCALE < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_ge : ec ≤ m.factorization p1) (he1_ok : eAllowed p1 (m.factorization p1) = true)
    (he2_1 : 1 ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP1P2 p1 p2 fuel ec = true) : False := by
  have hU0 : 1 * SCALE ≤ SCALE * 1 := by simp
  have hL0 : SCALE * 1 ≤ 1 * SCALE := by simp
  induction fuel generalizing ec with
  | zero => simp [checkP1P2] at hchk
  | succ f ih =>
    simp only [checkP1P2] at hchk
    have hden_pos : 0 < p1 ^ (2 * ec) := pow_pos hp1.pos _
    have hL1 := lbStep_spec hL0 (sigmaPow_mono_le hp1 he1_ge) hden_pos
    simp only [one_mul] at hL1
    split_ifs at hchk with hgen
    · have hU1 := ubStep_spec hU0 (sigma_prime_pow_mul_sub_le p1 (2 * m.factorization p1) hp1)
        (by have := hp1.two_le; omega)
      simp only [one_mul] at hU1
      exact false_of_checkP2At hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        h23 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
        he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU1 hL1 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he1_ge with he_eq | hgt
      · have hsp : sigma 1 (p1 ^ (2 * m.factorization p1)) * p1 ^ (2 * ec) ≤ sigmaPow p1 ec * p1 ^ (2 * m.factorization p1) := by
          rw [← he_eq, sigmaPow_eq p1 ec hp1]
        have hU1 := ubStep_spec hU0 hsp hden_pos
        simp only [one_mul] at hU1
        exact false_of_checkP2At hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          h23 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
          he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU1 hL1 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he1_ok) hchk.2

private def checkP1P2P3Range (p1 p2 lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, ec =>
    let sp := sigmaPow p1 ec
    let den := p1 ^ (2 * ec)
    let U_gen := ubStep SCALE p1 (p1 - 1)
    let L_ge := lbStep SCALE sp den
    if checkP2P3Range p2 lo hi 3 (nextAllowed p2 1) U_gen L_ge then true
    else
      checkP2P3Range p2 lo hi 3 (nextAllowed p2 1) (ubStep SCALE sp den) L_ge &&
      checkP1P2P3Range p1 p2 lo hi f (nextAllowed p1 (ec + 1))

private lemma false_of_checkP1P2P3Range {m p1 p2 p3 p4 p5 p6 lo hi fuel ec : ℕ}
    (hm_gt : SCALE < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hlo : lo ≤ p3) (hhi : p3 ≤ hi) (hp3_ge3 : 3 ≤ p3)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_ge : ec ≤ m.factorization p1) (he1_ok : eAllowed p1 (m.factorization p1) = true)
    (he2_1 : 1 ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP1P2P3Range p1 p2 lo hi fuel ec = true) : False := by
  have hU0 : 1 * SCALE ≤ SCALE * 1 := by simp
  have hL0 : SCALE * 1 ≤ 1 * SCALE := by simp
  induction fuel generalizing ec with
  | zero => simp [checkP1P2P3Range] at hchk
  | succ f ih =>
    simp only [checkP1P2P3Range] at hchk
    have hden_pos : 0 < p1 ^ (2 * ec) := pow_pos hp1.pos _
    have hL1 := lbStep_spec hL0 (sigmaPow_mono_le hp1 he1_ge) hden_pos
    simp only [one_mul] at hL1
    split_ifs at hchk with hgen
    · have hU1 := ubStep_spec hU0 (sigma_prime_pow_mul_sub_le p1 (2 * m.factorization p1) hp1)
        (by have := hp1.two_le; omega)
      simp only [one_mul] at hU1
      exact false_of_checkP2P3Range hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        hlo hhi hp3_ge3 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
        he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU1 hL1 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he1_ge with he_eq | hgt
      · have hsp : sigma 1 (p1 ^ (2 * m.factorization p1)) * p1 ^ (2 * ec) ≤ sigmaPow p1 ec * p1 ^ (2 * m.factorization p1) := by
          rw [← he_eq, sigmaPow_eq p1 ec hp1]
        have hU1 := ubStep_spec hU0 hsp hden_pos
        simp only [one_mul] at hU1
        exact false_of_checkP2P3Range hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          hlo hhi hp3_ge3 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
          he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU1 hL1 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he1_ok) hchk.2

-- Extract the 6 sorted prime factors of m and factorize m^2 and sigma 1 (m^2).
private lemma six_sorted_primes {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      m.primeFactors = {p1, p2, p3, p4, p5, p6} ∧
      m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
      sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
        sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
        sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
        sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  let L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by simp [L, hcard]
  have hnd : L.Pairwise (· ≠ ·) := m.primeFactors.sort_nodup (· ≤ ·)
  have hst : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hstrict : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hst hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hst i j hi hj hij) (hnd i j hi hj hij)
  have hex6 : ∃ p1 p2 p3 p4 p5 p6 : ℕ, L = [p1, p2, p3, p4, p5, p6] := by
    match hL : L with
    | [p1, p2, p3, p4, p5, p6] => exact ⟨p1, p2, p3, p4, p5, p6, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen
  rcases hex6 with ⟨p1, p2, p3, p4, p5, p6, hL⟩
  rw [hL] at hstrict
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hstrict
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, _⟩ := hstrict
  have hmem : ∀ p, p ∈ m.primeFactors ↔ p ∈ [p1, p2, p3, p4, p5, p6] := by
    intro p; rw [← hL]; exact (Finset.mem_sort (· ≤ ·)).symm
  have hset : m.primeFactors = {p1, p2, p3, p4, p5, p6} := by
    ext p; rw [hmem]; simp
  have hpr : ∀ p ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), p.Prime := by
    intro p hp; rw [← hset] at hp; exact Nat.prime_of_mem_primeFactors hp
  have hp1 : p1.Prime := hpr p1 (by simp)
  have hp2 : p2.Prime := hpr p2 (by simp)
  have hp3 : p3.Prime := hpr p3 (by simp)
  have hp4 : p4.Prime := hpr p4 (by simp)
  have hp5 : p5.Prime := hpr p5 (by simp)
  have hp6 : p6.Prime := hpr p6 (by simp)
  have hm_prod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    have := Nat.prod_factorization_pow_eq_self hm0
    simpa [Finsupp.prod, Nat.support_factorization] using this.symm
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 * p3 ^ m.factorization p3 *
      p4 ^ m.factorization p4 * p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    conv_lhs => rw [hm_prod, hset]
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    ring
  have hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm 2]
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b →
      Nat.Coprime (a ^ (2 * m.factorization a)) (b ^ (2 * m.factorization b)) := by
    intro a b ha hb hab
    exact ((Nat.coprime_primes ha hb).mpr (ne_of_lt hab)).pow _ _
  have hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
    rw [hm2]
    have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    have c12 := hcop p1 p2 hp1 hp2 h12
    have c123 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2))
        (p3 ^ (2 * m.factorization p3)) :=
      (hcop p1 p3 hp1 hp3 h13).mul_left (hcop p2 p3 hp2 hp3 h23)
    have c1234 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
      ((hcop p1 p4 hp1 hp4 h14).mul_left (hcop p2 p4 hp2 hp4 h24)).mul_left
        (hcop p3 p4 hp3 hp4 h34)
    have c12345 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4))
        (p5 ^ (2 * m.factorization p5)) :=
      (((hcop p1 p5 hp1 hp5 h15).mul_left (hcop p2 p5 hp2 hp5 h25)).mul_left
        (hcop p3 p5 hp3 hp5 h35)).mul_left (hcop p4 p5 hp4 hp5 h45)
    have c123456 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
      ((((hcop p1 p6 hp1 hp6 h16).mul_left (hcop p2 p6 hp2 hp6 h26)).mul_left
        (hcop p3 p6 hp3 hp6 h36)).mul_left (hcop p4 p6 hp4 hp6 h46)).mul_left
        (hcop p5 p6 hp5 hp6 h56)
    rw [hmul.map_mul_of_coprime c123456, hmul.map_mul_of_coprime c12345,
      hmul.map_mul_of_coprime c1234, hmul.map_mul_of_coprime c123, hmul.map_mul_of_coprime c12]
  exact ⟨p1, p2, p3, p4, p5, p6, hp1, hp2, hp3, hp4, hp5, hp6, h12, h23, h34, h45, h56,
    hset, hm2, hsig⟩


private lemma h_chk : checkP1P2P3Range 103 109 113 131 3 (nextAllowed 103 1) = true := by decide +kernel

private lemma solution_impl : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro m hm_odd hcard hge1 h1d hge2 h2d hge3 hex3 _ _ _ _ _ hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 _ hs67 _ h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_odd
  obtain ⟨p1, p2, p3, p4, p5, p6, hp1, hp2, hp3, hp4, hp5, hp6,
    h12, h23, h34, h45, h56, hset, hm2, hsig⟩ := six_sorted_primes hm0 hcard
  have hp1_eq : p1 = 103 := by
    have h1mem : 103 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h1d, hm0⟩
    rw [hset] at h1mem
    have h1ge : 103 ≤ p1 := hge1 p1 hp1 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
    omega
  subst hp1_eq
  have hp2_eq : p2 = 109 := by
    have h2mem : 109 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h2d, hm0⟩
    rw [hset] at h2mem
    have h2ge : 109 ≤ p2 := hge2 p2 hp2 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)) h12
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2mem
    omega
  subst hp2_eq
  have hp3_lo : 113 ≤ p3 := hge3 p3 hp3 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)) h23
  have hp3_hi : p3 ≤ 131 := by
    obtain ⟨q, hq, hqd, hqgt, hqle⟩ := hex3
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hm0⟩
    rw [hset] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    omega
  have hp3_odd : p3 % 2 = 1 := Nat.odd_iff.mp (hp3.odd_of_ne_two (by omega))
  have hp4_odd : p4 % 2 = 1 := Nat.odd_iff.mp (hp4.odd_of_ne_two (by omega))
  have hp5_odd : p5 % 2 = 1 := Nat.odd_iff.mp (hp5.odd_of_ne_two (by omega))
  have hp6_odd : p6 % 2 = 1 := Nat.odd_iff.mp (hp6.odd_of_ne_two (by omega))
  have he_pos : ∀ p ∈ m.primeFactors, 1 ≤ m.factorization p := fun p hp =>
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization])))
  have he1_1 : 1 ≤ m.factorization 103 := he_pos 103 (by rw [hset]; simp)
  have he2_1 : 1 ≤ m.factorization 109 := he_pos 109 (by rw [hset]; simp)
  have he3_1 : 1 ≤ m.factorization p3 := he_pos p3 (by rw [hset]; simp)
  have he4_1 : 1 ≤ m.factorization p4 := he_pos p4 (by rw [hset]; simp)
  have he5_1 : 1 ≤ m.factorization p5 := he_pos p5 (by rw [hset]; simp)
  have he6_1 : 1 ≤ m.factorization p6 := he_pos p6 (by rw [hset]; simp)
  have hd1 : sigma 1 (103 ^ (2 * m.factorization 103)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  have hd2 : sigma 1 (109 ^ (2 * m.factorization 109)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  have hd3 : sigma 1 (p3 ^ (2 * m.factorization p3)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have hd4 : sigma 1 (p4 ^ (2 * m.factorization p4)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd5 : sigma 1 (p5 ^ (2 * m.factorization p5)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd6 : sigma 1 (p6 ^ (2 * m.factorization p6)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_left _ _
  have he1_ok := eAllowed_of_dvd hm_odd hm0 hp1 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd1
  have he2_ok := eAllowed_of_dvd hm_odd hm0 hp2 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd2
  have he3_ok := eAllowed_of_dvd hm_odd hm0 hp3 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd3
  have he4_ok := eAllowed_of_dvd hm_odd hm0 hp4 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd4
  have he5_ok := eAllowed_of_dvd hm_odd hm0 hp5 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd5
  have he6_ok := eAllowed_of_dvd hm_odd hm0 hp6 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd6
  have hm_gt : SCALE < m ^ 2 := by
    have hpow : ∀ q e : ℕ, 1 ≤ e → 100 ≤ q → 100 ^ 2 ≤ q ^ (2 * e) := by
      intro q e he hq
      exact le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 := hpow 103 (m.factorization 103) he1_1 (by omega)
    have h2 := hpow 109 (m.factorization 109) he2_1 (by omega)
    have h3 := hpow p3 (m.factorization p3) he3_1 (by omega)
    have h4p := hpow p4 (m.factorization p4) he4_1 (by omega)
    have h5p := hpow p5 (m.factorization p5) he5_1 (by omega)
    have h6p := hpow p6 (m.factorization p6) he6_1 (by omega)
    rw [hm2]
    have hmul : (100 ^ 2) ^ 6 ≤ 103 ^ (2 * m.factorization 103) *
        109 ^ (2 * m.factorization 109) * p3 ^ (2 * m.factorization p3) *
        p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
        p6 ^ (2 * m.factorization p6) := by
      have : (100 ^ 2) ^ 6 = 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 h2) h3) h4p) h5p) h6p
    have hsc : SCALE < (100 ^ 2) ^ 6 := by decide
    omega
  exact false_of_checkP1P2P3Range hm_gt hp1 hp2 hp3 hp4 hp5 hp6
    hp3_odd hp4_odd hp5_odd hp6_odd hp3_lo hp3_hi (by omega) h34 h45 h56
    (nextAllowed_le he1_1 he1_ok) he1_ok he2_1 he2_ok he3_1 he3_ok
    he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hm2 hsig heq h_chk

end MO235576Mod12_H1_R1_H3_R1_H1_R1_H2_R1_H1

theorem omaChildProof0 : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := MO235576Mod12_H1_R1_H3_R1_H1_R1_H2_R1_H1.solution_impl

end OmaMo235576Part0

end

section
namespace OmaMo235576Part1

-- Source: reductions/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H2.R1.lean

/-
# Elimination of `mo-235576` leaf `H1.R1.H3.R1.H1.R1.H2.R1.H2` via mod-12 quadratic reciprocity and O(1) `p6` window

Since `26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2`, every prime factor `q ∣ sigma 1 (m ^ 2)` satisfies
`(9 * m) ^ 2 ≡ 3 (mod q)`, so `q % 12 = 1 ∨ q % 12 = 11` by quadratic reciprocity, hence every
divisor `sigma 1 (p ^ (2 * e))` satisfies `sigma 1 (p ^ (2 * e)) % 12 ∈ {1, 11}` and avoids
`{5, 7, 17, 19, 29, 31, 41, 43, 67}`. Together with `SCALE = 10 ^ 20` fixed-point bounds,
an O(1) `[p_lo, p_hi]` window for `p6`, and recursive exponent splitting `e = ec` vs `e > ec`,
all prime 6-tuples in this leaf are eliminated by `decide +kernel`.
-/

namespace MO235576Mod12_H1_R1_H3_R1_H1_R1_H2_R1_H2

open ArithmeticFunction Finset

private def SCALE : ℕ := 10 ^ 20

private lemma scale_pos : 0 < SCALE := by decide

private lemma le_sigma_self (n : ℕ) (hn : n ≠ 0) : n ≤ sigma 1 n := by
  simpa [sigma_one_apply] using
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)

private def ubStep (U num den : ℕ) : ℕ := (U * num + den - 1) / den
private def lbStep (L num den : ℕ) : ℕ := (L * num) / den

private lemma ubStep_spec {U SA A s a num den : ℕ}
    (hU : SA * SCALE ≤ U * A) (hs : s * den ≤ num * a) (hden : 0 < den) :
    (SA * s) * SCALE ≤ ubStep U num den * (A * a) := by
  have h1 : (SA * s) * SCALE * den ≤ (U * num) * (A * a) := by
    calc (SA * s) * SCALE * den
        = (SA * SCALE) * (s * den) := by ring
      _ ≤ (U * A) * (num * a) := Nat.mul_le_mul hU hs
      _ = (U * num) * (A * a) := by ring
  have h2 : U * num ≤ ubStep U num den * den := by
    unfold ubStep
    have hdiv := Nat.div_add_mod (U * num + den - 1) den
    have hmod := Nat.mod_lt (U * num + den - 1) hden
    have hmul : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den := mul_comm _ _
    omega
  have h3 : (SA * s) * SCALE * den ≤ (ubStep U num den * (A * a)) * den := by
    calc (SA * s) * SCALE * den
        ≤ (U * num) * (A * a) := h1
      _ ≤ (ubStep U num den * den) * (A * a) := Nat.mul_le_mul_right _ h2
      _ = (ubStep U num den * (A * a)) * den := by ring
  exact Nat.le_of_mul_le_mul_right h3 hden

private lemma lbStep_spec {L SA A s a num den : ℕ}
    (hL : L * A ≤ SA * SCALE) (hs : num * a ≤ s * den) (hden : 0 < den) :
    lbStep L num den * (A * a) ≤ (SA * s) * SCALE := by
  have h1 : lbStep L num den * den ≤ L * num := by
    unfold lbStep; rw [mul_comm]; exact Nat.mul_div_le (L * num) den
  have h2 : lbStep L num den * (A * a) * den ≤ (SA * s) * SCALE * den := by
    calc lbStep L num den * (A * a) * den
        = (lbStep L num den * den) * (A * a) := by ring
      _ ≤ (L * num) * (A * a) := Nat.mul_le_mul_right _ h1
      _ = (L * A) * (num * a) := by ring
      _ ≤ (SA * SCALE) * (s * den) := Nat.mul_le_mul hL hs
      _ = (SA * s) * SCALE * den := by ring
  exact Nat.le_of_mul_le_mul_right h2 hden

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  rw [sigma_one_apply_prime_pow hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (∑ i ∈ range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
    induction k with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, add_right_comm, ih]
      zify [hp1]; ring
  rw [pow_succ'] at hgeom
  omega

private lemma sigma_prime_pow_mul_sub_le_of_ge {p q k : ℕ} (hp : p.Prime)
    (hq : 2 ≤ q) (hqp : q ≤ p) :
    sigma 1 (p ^ k) * (q - 1) ≤ q * p ^ k := by
  have h1 := sigma_prime_pow_mul_sub_le p k hp
  have hqp' : p * (q - 1) ≤ q * (p - 1) := by
    zify [hp.one_le, (show 1 ≤ q by omega)]; nlinarith
  have h4 : sigma 1 (p ^ k) * (q - 1) * p ≤ (q * p ^ k) * p := by
    calc sigma 1 (p ^ k) * (q - 1) * p
        = sigma 1 (p ^ k) * (p * (q - 1)) := by ring
      _ ≤ sigma 1 (p ^ k) * (q * (p - 1)) := Nat.mul_le_mul_left _ hqp'
      _ = (sigma 1 (p ^ k) * (p - 1)) * q := by ring
      _ ≤ (p * p ^ k) * q := Nat.mul_le_mul_right _ h1
      _ = (q * p ^ k) * p := by ring
  exact Nat.le_of_mul_le_mul_right h4 hp.pos

private def sigmaPow (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPow p e * p * p + p + 1

private lemma sigmaPow_eq (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * e)) = sigmaPow p e := by
  rw [sigma_one_apply_prime_pow hp]
  have hshift : ∀ n : ℕ, (∑ i ∈ range (n + 1), p ^ i) * p * p + p + 1 =
      ∑ i ∈ range (n + 3), p ^ i := by
    intro n
    induction n with
    | zero => simp [Finset.sum_range_succ]; ring
    | succ k ih =>
      have hl : (∑ i ∈ range (k + 1 + 1), p ^ i) * p * p + p + 1 =
          ((∑ i ∈ range (k + 1), p ^ i) * p * p + p + 1) + p ^ (k + 1) * p * p := by
        rw [Finset.sum_range_succ]; ring
      have hr : ∑ i ∈ range (k + 1 + 3), p ^ i =
          (∑ i ∈ range (k + 3), p ^ i) + p ^ (k + 3) := Finset.sum_range_succ _ _
      have hp3 : p ^ (k + 1) * p * p = p ^ (k + 3) := by ring
      rw [hl, ih, hr, hp3]
  induction e with
  | zero => simp [sigmaPow]
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 = (2 * k) + 3 := by omega
    rw [hsplit, ← hshift (2 * k), ih]
    rfl

private lemma sigmaPow_mono_le {p k e : ℕ} (hp : p.Prime) (hke : k ≤ e) :
    sigmaPow p k * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * p ^ (2 * k) := by
  rw [sigmaPow_eq p e hp]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hke
  clear hke
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : sigmaPow p (k + d) * p * p ≤ sigmaPow p (k + d + 1) := by
      simp only [sigmaPow]; omega
    calc sigmaPow p k * p ^ (2 * (k + (d + 1)))
        = (sigmaPow p k * p ^ (2 * (k + d))) * p * p := by
          have : 2 * (k + (d + 1)) = 2 * (k + d) + 2 := by omega
          rw [this, pow_add]; ring
      _ ≤ (sigmaPow p (k + d) * p ^ (2 * k)) * p * p :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ih)
      _ = (sigmaPow p (k + d) * p * p) * p ^ (2 * k) := by ring
      _ ≤ sigmaPow p (k + d + 1) * p ^ (2 * k) := Nat.mul_le_mul_right _ hstep

private lemma sigma_prime_pow_lower_of_le {p q e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hpq : p ≤ q) :
    (q * q + q + 1) * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * (q * q) := by
  have h1 : sigmaPow p 1 * p ^ (2 * e) ≤ sigma 1 (p ^ (2 * e)) * p ^ (2 * 1) :=
    sigmaPow_mono_le hp he
  have hsp1 : sigmaPow p 1 = p * p + p + 1 := by simp [sigmaPow]
  rw [hsp1] at h1
  have hcomp : (q * q + q + 1) * (p * p) ≤ (p * p + p + 1) * (q * q) := by
    have : (p * p + p + 1) * (q * q) = (q * q + q + 1) * (p * p) + (q - p) * (p * q + p + q) := by
      zify [hpq]; ring
    omega
  have hp2 : 0 < p ^ (2 * 1) := pow_pos hp.pos _
  have h3 : (q * q + q + 1) * p ^ (2 * e) * p ^ (2 * 1) ≤
      sigma 1 (p ^ (2 * e)) * (q * q) * p ^ (2 * 1) := by
    calc (q * q + q + 1) * p ^ (2 * e) * p ^ (2 * 1)
        = ((q * q + q + 1) * (p * p)) * p ^ (2 * e) := by ring
      _ ≤ ((p * p + p + 1) * (q * q)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hcomp
      _ = ((p * p + p + 1) * p ^ (2 * e)) * (q * q) := by ring
      _ ≤ (sigma 1 (p ^ (2 * e)) * p ^ (2 * 1)) * (q * q) := Nat.mul_le_mul_right _ h1
      _ = sigma 1 (p ^ (2 * e)) * (q * q) * p ^ (2 * 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 hp2

private lemma zmod3_two_not_sq : ∀ y : ZMod 3, (2 : ZMod 3) ≠ y * y := by decide

-- Mod-12 quadratic reciprocity lemma: every prime q | sigma 1 (m^2) has q % 12 = 1 or 11.
private lemma prime_mod12_of_isSquare_three {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hsq : IsSquare (3 : ZMod q)) : q % 12 = 1 ∨ q % 12 = 11 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3ne : ((3 : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0)
    have hle : q ≤ 3 := Nat.le_of_dvd (by decide) hd
    have := hq.two_le
    omega
  have hleg : legendreSym q 3 = 1 := by
    rw [legendreSym.eq_one_iff q h3ne]
    simpa using hsq
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · exfalso; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)
      exact hq2 this.symm
    · exact h1
  have hq3_ne : q % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp (Nat.dvd_of_mod_eq_zero h0)
    exact hq3 this.symm
  rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with h4 | h4
  · have hqr := legendreSym.quadratic_reciprocity_one_mod_four h4 (show (3 : ℕ) ≠ 2 by decide)
    simp only [Nat.cast_ofNat] at hqr
    rw [hleg] at hqr
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod3 with hm3 | hm3
    · left; omega
    · exfalso
      have hl : legendreSym 3 (q : ℤ) = legendreSym 3 2 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        simp only [Nat.cast_ofNat]
        have : (q : ℤ) % 3 = 2 := by omega
        rw [this]
      have hl2 : legendreSym 3 2 = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        intro ⟨x, hx⟩
        exact zmod3_two_not_sq x (by simpa using hx)
      rw [hl, hl2] at hqr
      norm_num at hqr
  · have hqr := legendreSym.quadratic_reciprocity_three_mod_four h4 (show (3 : ℕ) % 4 = 3 by decide)
    simp only [Nat.cast_ofNat] at hqr
    rw [hleg] at hqr
    have hmod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hmod3 with hm3 | hm3
    · exfalso
      have hl : legendreSym 3 (q : ℤ) = legendreSym 3 1 := by
        rw [legendreSym.mod 3 (q : ℤ)]
        simp only [Nat.cast_ofNat]
        have : (q : ℤ) % 3 = 1 := by omega
        rw [this]
      have hl1 : legendreSym 3 1 = 1 := legendreSym.at_one 3
      rw [hl, hl1] at hqr
      norm_num at hqr
    · right; omega

private lemma dvd_sigma_mod12 {m d : ℕ} (hm_odd : Odd m) (hm0 : m ≠ 0)
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) (h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hd : d ∣ sigma 1 (m ^ 2)) : d % 12 = 1 ∨ d % 12 = 11 := by
  have hm2_ge : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (m ^ 2) (by omega)
  have h26 : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
  have hsig_odd : sigma 1 (m ^ 2) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hm_odd
    have hm2_odd : m ^ 2 % 2 = 1 := by rw [hk]; ring_nf; omega
    obtain ⟨t, ht⟩ := h4
    omega
  have hsig_pos : 0 < sigma 1 (m ^ 2) := by omega
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hsig_pos
  have hprime_mod12 : ∀ q : ℕ, q.Prime → q ∣ sigma 1 (m ^ 2) → q % 12 = 1 ∨ q % 12 = 11 := by
    intro q hq hqd
    have hq2 : q ≠ 2 := by
      rintro rfl; obtain ⟨t, ht⟩ := hqd; omega
    have hq3 : q ≠ 3 := by
      rintro rfl; exact hs3 hqd
    have hsq : IsSquare (3 : ZMod q) := by
      refine ⟨(9 * m : ZMod q), ?_⟩
      have hnat : (9 * m) ^ 2 = 78 * sigma 1 (m ^ 2) + 3 := by
        calc (9 * m) ^ 2 = 3 * (27 * m ^ 2) := by ring
          _ = 3 * (26 * sigma 1 (m ^ 2) + 1) := by rw [← h26]
          _ = 78 * sigma 1 (m ^ 2) + 3 := by ring
      have hcast : ((9 * m : ℕ) : ZMod q) * ((9 * m : ℕ) : ZMod q) =
          ((78 * sigma 1 (m ^ 2) + 3 : ℕ) : ZMod q) := by
        rw [← sq, ← Nat.cast_pow, hnat]
      have h0 : (sigma 1 (m ^ 2) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
      push_cast [h0] at hcast
      simpa using hcast.symm
    exact prime_mod12_of_isSquare_three hq hq2 hq3 hsq
  -- Strong induction on d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with rfl | hd1
    · left; decide
    · have hq : d.minFac.Prime := Nat.minFac_prime (by omega)
      have hqd : d.minFac ∣ d := Nat.minFac_dvd d
      have hq_sig : d.minFac ∣ sigma 1 (m ^ 2) := dvd_trans hqd hd
      have hqm := hprime_mod12 d.minFac hq hq_sig
      obtain ⟨k, hk⟩ := hqd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      have hk_lt : k < d := by
        have h2 := hq.two_le
        nlinarith
      have hkd : k ∣ sigma 1 (m ^ 2) := dvd_trans ⟨d.minFac, by linarith [hk]⟩ hd
      have hkm := ih k hk_lt hkd hk_pos
      rw [hk, Nat.mul_mod]
      rcases hqm with h1 | h1 <;> rcases hkm with h2 | h2 <;> simp [h1, h2]

private def eAllowed (p e : ℕ) : Bool :=
  let s := sigmaPow p e
  (s % 12 == 1 || s % 12 == 11) &&
    s % 5 != 0 && s % 7 != 0 && s % 17 != 0 && s % 19 != 0 &&
    s % 29 != 0 && s % 31 != 0 && s % 41 != 0 && s % 43 != 0 && s % 67 != 0

private def nextAllowed (p e0 : ℕ) : ℕ :=
  if eAllowed p e0 then e0
  else if eAllowed p (e0 + 1) then e0 + 1
  else if eAllowed p (e0 + 2) then e0 + 2
  else if eAllowed p (e0 + 3) then e0 + 3
  else if eAllowed p (e0 + 4) then e0 + 4
  else if eAllowed p (e0 + 5) then e0 + 5
  else e0 + 6

private lemma nextAllowed_le {p e0 e : ℕ} (hle : e0 ≤ e) (hok : eAllowed p e = true) :
    nextAllowed p e0 ≤ e := by
  unfold nextAllowed
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact hle
  · by_contra hlt; have : e = e0 := by omega
    subst this; exact h0 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 := by omega
    rcases this with rfl | rfl
    · exact h0 hok
    · exact h1 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 ∨ e = e0 + 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
    · exact h4 hok
  · by_contra hlt
    have : e = e0 ∨ e = e0 + 1 ∨ e = e0 + 2 ∨ e = e0 + 3 ∨ e = e0 + 4 ∨ e = e0 + 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0 hok
    · exact h1 hok
    · exact h2 hok
    · exact h3 hok
    · exact h4 hok
    · exact h5 hok

private lemma eAllowed_of_dvd {m p : ℕ} (hm_odd : Odd m) (hm0 : m ≠ 0) (hp : p.Prime)
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) (hs5 : ¬ 5 ∣ sigma 1 (m ^ 2))
    (hs7 : ¬ 7 ∣ sigma 1 (m ^ 2)) (hs17 : ¬ 17 ∣ sigma 1 (m ^ 2))
    (hs19 : ¬ 19 ∣ sigma 1 (m ^ 2)) (hs29 : ¬ 29 ∣ sigma 1 (m ^ 2))
    (hs31 : ¬ 31 ∣ sigma 1 (m ^ 2)) (hs41 : ¬ 41 ∣ sigma 1 (m ^ 2))
    (hs43 : ¬ 43 ∣ sigma 1 (m ^ 2)) (hs67 : ¬ 67 ∣ sigma 1 (m ^ 2))
    (h4 : 4 ∣ sigma 1 (m ^ 2) - m ^ 2)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hdvd : sigma 1 (p ^ (2 * m.factorization p)) ∣ sigma 1 (m ^ 2)) :
    eAllowed p (m.factorization p) = true := by
  have hs_eq : sigmaPow p (m.factorization p) = sigma 1 (p ^ (2 * m.factorization p)) :=
    (sigmaPow_eq p _ hp).symm
  have h12 := dvd_sigma_mod12 hm_odd hm0 hs3 h4 heq hdvd
  have hnot : ∀ r : ℕ, ¬ r ∣ sigma 1 (m ^ 2) → sigmaPow p (m.factorization p) % r ≠ 0 := by
    intro r hnr h0
    exact hnr (dvd_trans (by rw [← hs_eq]; exact Nat.dvd_of_mod_eq_zero h0) hdvd)
  have h5 := hnot 5 hs5
  have h7 := hnot 7 hs7
  have h17 := hnot 17 hs17
  have h19 := hnot 19 hs19
  have h29 := hnot 29 hs29
  have h31 := hnot 31 hs31
  have h41 := hnot 41 hs41
  have h43 := hnot 43 hs43
  have h67 := hnot 67 hs67
  rw [← hs_eq] at h12
  unfold eAllowed
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h5⟩, h7⟩, h17⟩, h19⟩, h29⟩, h31⟩, h41⟩, h43⟩, h67⟩

private def hasDivOdd (n d : ℕ) : ℕ → Bool
  | 0 => false
  | f + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivOdd n (d + 2) f

private lemma hasDivOdd_false_of_prime {n d fuel : ℕ} (hn : n.Prime) (hd : 2 ≤ d) :
    hasDivOdd n d fuel = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ f ih =>
    unfold hasDivOdd
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hn.eq_one_or_self_of_dvd d hdiv with h | h
      · omega
      · subst h; nlinarith
    · exact ih (by omega)

private def isPrimeOdd (n : ℕ) : Bool :=
  if n < 3 then false
  else if n % 2 == 0 then false
  else !hasDivOdd n 3 (n / 2 + 1)

private lemma isPrimeOdd_of_prime {n : ℕ} (hn : n.Prime) (h3 : 3 ≤ n) (hodd : n % 2 = 1) :
    isPrimeOdd n = true := by
  unfold isPrimeOdd
  have h1 : ¬ n < 3 := by omega
  have h2 : ¬ (n % 2 == 0) := by simp [hodd]
  rw [if_neg h1, if_neg h2, hasDivOdd_false_of_prime hn (by decide)]
  rfl

private lemma false_of_bounds {m U L : ℕ} (hm_gt : SCALE < m ^ 2)
    (hU : sigma 1 (m ^ 2) * SCALE ≤ U * m ^ 2)
    (hL : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hbad : 27 * SCALE ≤ 26 * L ∨ 26 * U < 27 * SCALE) : False := by
  have hm2_ge : 1 ≤ m ^ 2 := by have := scale_pos; omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := le_sigma_self (m ^ 2) (by omega)
  have h26 : 26 * sigma 1 (m ^ 2) + 1 = 27 * m ^ 2 := by omega
  rcases hbad with hLbad | hUbad
  · have h1 : 27 * SCALE * m ^ 2 ≤ 26 * sigma 1 (m ^ 2) * SCALE := by
      calc 27 * SCALE * m ^ 2
          ≤ (26 * L) * m ^ 2 := Nat.mul_le_mul_right _ hLbad
        _ = 26 * (L * m ^ 2) := by ring
        _ ≤ 26 * (sigma 1 (m ^ 2) * SCALE) := Nat.mul_le_mul_left _ hL
        _ = 26 * sigma 1 (m ^ 2) * SCALE := by ring
    have h2 : 26 * sigma 1 (m ^ 2) * SCALE + SCALE = 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + SCALE
          = (26 * sigma 1 (m ^ 2) + 1) * SCALE := by ring
        _ = (27 * m ^ 2) * SCALE := by rw [h26]
        _ = 27 * SCALE * m ^ 2 := by ring
    have := scale_pos
    omega
  · have hUle : 26 * U + 1 ≤ 27 * SCALE := hUbad
    have h1 : 26 * sigma 1 (m ^ 2) * SCALE + m ^ 2 ≤ 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + m ^ 2
          = 26 * (sigma 1 (m ^ 2) * SCALE) + m ^ 2 := by ring
        _ ≤ 26 * (U * m ^ 2) + m ^ 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hU) _
        _ = (26 * U + 1) * m ^ 2 := by ring
        _ ≤ (27 * SCALE) * m ^ 2 := Nat.mul_le_mul_right _ hUle
    have h2 : 26 * sigma 1 (m ^ 2) * SCALE + SCALE = 27 * SCALE * m ^ 2 := by
      calc 26 * sigma 1 (m ^ 2) * SCALE + SCALE
          = (26 * sigma 1 (m ^ 2) + 1) * SCALE := by ring
        _ = (27 * m ^ 2) * SCALE := by rw [h26]
        _ = 27 * SCALE * m ^ 2 := by ring
    omega

-- O(1) p6 window checker!
private def findHi (U q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 => if 26 * ubStep U q (q - 1) < 27 * SCALE then q else findHi U (q + 1) f

private def findLo (L prev q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 =>
    if q ≤ prev then prev
    else if 27 * SCALE ≤ 26 * lbStep L (q * q + q + 1) (q * q) then q
    else findLo L prev (q - 1) f

private def checkP6At (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow q ec
    let den := q ^ (2 * ec)
    if 27 * SCALE ≤ 26 * lbStep L sp den then true
    else if 26 * ubStep U sp den < 27 * SCALE then
      checkP6At q f (nextAllowed q (ec + 1)) U L
    else false

private lemma false_of_checkP6At {m A5 SA5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp6 : p6.Prime)
    (he6_ge : ec ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU5 : SA5 * SCALE ≤ U * A5) (hL5 : L * A5 ≤ SA5 * SCALE)
    (hm2 : m ^ 2 = A5 * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA5 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP6At p6 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP6At] at hchk
  | succ f ih =>
    simp only [checkP6At] at hchk
    have hden_pos : 0 < p6 ^ (2 * ec) := pow_pos hp6.pos _
    split_ifs at hchk with hLbad hUbad
    · have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_ge) hden_pos
      rw [← hm2, ← hsig] at hL6
      have hU6 := ubStep_spec hU5 (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
        (by have := hp6.two_le; omega)
      rw [← hm2, ← hsig] at hU6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inl hLbad)
    · rcases eq_or_lt_of_le he6_ge with he_eq | hgt
      · have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_ge) hden_pos
        have hsp : sigma 1 (p6 ^ (2 * m.factorization p6)) * p6 ^ (2 * ec) ≤ sigmaPow p6 ec * p6 ^ (2 * m.factorization p6) := by
          rw [← he_eq, sigmaPow_eq p6 ec hp6]
        have hU6 := ubStep_spec hU5 hsp hden_pos
        rw [← hm2, ← hsig] at hL6 hU6
        exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hUbad)
      · exact ih (nextAllowed_le hgt he6_ok) hchk

private def checkP6Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, q, p_hi, U, L =>
    if q ≥ p_hi then true
    else if !isPrimeOdd q then checkP6Loop f (q + 2) p_hi U L
    else checkP6At q 3 (nextAllowed q 1) U L && checkP6Loop f (q + 2) p_hi U L

private lemma checkP6Loop_sound {fuel q p_hi U L p6 : ℕ}
    (hchk : checkP6Loop fuel q p_hi U L = true) (hq_odd : q % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hqp : q ≤ p6) (hp6_lt : p6 < p_hi) (hp6_pr : isPrimeOdd p6 = true) :
    checkP6At p6 3 (nextAllowed p6 1) U L = true := by
  induction fuel generalizing q with
  | zero => simp [checkP6Loop] at hchk
  | succ f ih =>
    unfold checkP6Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hqp with rfl | hlt
      · simp [hp6_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP6 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 1) ((27 * SCALE) / D_u)
    let p_hi := findHi U p_hi0 8
    let D_l := 27 * SCALE - 26 * L
    let p_lo0 := max prev_p ((26 * L) / D_l)
    let p_lo := findLo L prev_p p_lo0 8
    if !(26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE) then false
    else if p_lo > prev_p && !(27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo)) then false
    else if p_lo + 1 ≥ p_hi then true
    else
      let q0 := if (p_lo + 1) % 2 == 1 then p_lo + 1 else p_lo + 2
      checkP6Loop (p_hi - q0 + 1) q0 p_hi U L

private lemma false_of_checkP6 {m A5 SA5 prev_p p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp6 : p6.Prime) (hp6_odd : p6 % 2 = 1) (h56 : prev_p < p6)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU5 : SA5 * SCALE ≤ U * A5) (hL5 : L * A5 ≤ SA5 * SCALE)
    (hm2 : m ^ 2 = A5 * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA5 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP6 prev_p U L = true) : False := by
  unfold checkP6 at hchk
  have hp6_ge3 : 3 ≤ p6 := by omega
  have hsig_p6_ge : p6 ^ (2 * m.factorization p6) ≤ sigma 1 (p6 ^ (2 * m.factorization p6)) :=
    le_sigma_self _ (pow_ne_zero _ hp6.ne_zero)
  have hU6_gen := ubStep_spec hU5 (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL5bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A5 * p6 ^ (2 * m.factorization p6))
          = (L * A5) * p6 ^ (2 * m.factorization p6) := by ring
        _ ≤ (SA5 * SCALE) * sigma 1 (p6 ^ (2 * m.factorization p6)) :=
            Nat.mul_le_mul hL5 hsig_p6_ge
        _ = (SA5 * sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL5bad)
  rw [if_neg hL5bad] at hchk
  by_cases hU5bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU5bad] at hchk; simp at hchk
  rw [if_neg hU5bad] at hchk
  dsimp only at hchk
  set p_hi := findHi U (max (prev_p + 1) (27 * SCALE / (27 * SCALE - 26 * U))) 8
  set p_lo := findLo L prev_p (max prev_p (26 * L / (27 * SCALE - 26 * L))) 8
  have hphi_ge : prev_p + 1 ≤ p_hi := by
    have haux : ∀ (U q f : ℕ), q ≤ findHi U q f := by
      intro U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHi; split_ifs
        · exact le_rfl
        · exact le_trans (Nat.le_succ q) (ih (q + 1))
    exact le_trans (le_max_left _ _) (haux _ _ _)
  have hplo_ge : prev_p ≤ p_lo := by
    have haux : ∀ (L prev q f : ℕ), prev ≤ q → prev ≤ findLo L prev q f := by
      intro L prev q f hle
      induction f generalizing q with
      | zero => exact hle
      | succ f ih =>
        unfold findLo; split_ifs with h1 h2
        · exact le_rfl
        · exact hle
        · exact ih (q - 1) (by omega)
    exact haux _ _ _ _ (le_max_left _ _)
  by_cases hphi_ok : 26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE
  · have h1 : (!decide (26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hplo_bad : (decide (p_lo > prev_p) && !decide (27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo))) = true
    · rw [if_pos hplo_bad] at hchk; simp at hchk
    rw [if_neg hplo_bad] at hchk
    have hplo_impl : prev_p < p_lo → 27 * SCALE ≤ 26 * lbStep L (p_lo * p_lo + p_lo + 1) (p_lo * p_lo) := by
      intro hgt
      by_contra hnot
      apply hplo_bad
      simp [hgt, hnot]
    rcases le_or_gt p_hi p6 with hge_hi | hlt_hi
    · have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 (by omega) hge_hi) (by omega)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · rcases le_or_gt p6 p_lo with hle_lo | hgt_lo
      · have hplo_ok := hplo_impl (by omega)
        have hL6 := lbStep_spec hL5 (sigma_prime_pow_lower_of_le hp6 he6_1 hle_lo)
          (Nat.mul_pos (by omega) (by omega))
        rw [← hm2, ← hsig] at hL6
        exact false_of_bounds hm_gt hU6_gen hL6 heq (Or.inl hplo_ok)
      · have hngap : ¬ (p_lo + 1 ≥ p_hi) := by omega
        rw [if_neg hngap] at hchk
        set q0 := if (p_lo + 1) % 2 == 1 then p_lo + 1 else p_lo + 2
        have hq0_odd : q0 % 2 = 1 := by
          simp only [q0]; split_ifs with h
          · simpa using h
          · simp at h; omega
        have hq0_le : q0 ≤ p6 := by
          simp only [q0]; split_ifs with h
          · omega
          · simp at h; omega
        have hAt := checkP6Loop_sound hchk hq0_odd hp6_odd hq0_le hlt_hi
          (isPrimeOdd_of_prime hp6 hp6_ge3 hp6_odd)
        exact false_of_checkP6At hm_gt hp6 (nextAllowed_le he6_1 he6_ok) he6_ok
          hU5 hL5 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubStep U p_hi (p_hi - 1) < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p5 loop with recursive exponent splitting!
private def ubPow (U p : ℕ) : ℕ → ℕ
  | 0 => U
  | k + 1 => ubPow (ubStep U p (p - 1)) p k

private def checkP5At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP6 p U_gen L_ge then true
    else
      checkP6 p (ubStep U sp den) L_ge &&
      checkP5At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP5At {m A4 SA4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp6_odd : p6 % 2 = 1) (h56 : p5 < p6)
    (he5_ge : ec ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU4 : SA4 * SCALE ≤ U * A4) (hL4 : L * A4 ≤ SA4 * SCALE)
    (hm2 : m ^ 2 = A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP5At p5 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP5At] at hchk
  | succ f ih =>
    simp only [checkP5At] at hchk
    have hden_pos : 0 < p5 ^ (2 * ec) := pow_pos hp5.pos _
    have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU5 := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
        (by have := hp5.two_le; omega)
      exact false_of_checkP6 hm_gt hp5.two_le hp6 hp6_odd h56 he6_1 he6_ok hU5 hL5 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he5_ge with he_eq | hgt
      · have hsp : sigma 1 (p5 ^ (2 * m.factorization p5)) * p5 ^ (2 * ec) ≤ sigmaPow p5 ec * p5 ^ (2 * m.factorization p5) := by
          rw [← he_eq, sigmaPow_eq p5 ec hp5]
        have hU5 := ubStep_spec hU4 hsp hden_pos
        exact false_of_checkP6 hm_gt hp5.two_le hp6 hp6_odd h56 he6_1 he6_ok
          hU5 hL5 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he5_ok) hchk.2

private def checkP5Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP5Loop f (p + 2) p_hi U L
    else checkP5At p 3 (nextAllowed p 1) U L && checkP5Loop f (p + 2) p_hi U L

private lemma checkP5Loop_sound {fuel p p_hi U L p5 : ℕ}
    (hchk : checkP5Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp5_odd : p5 % 2 = 1)
    (hpp : p ≤ p5) (hp5_lt : p5 < p_hi) (hp5_pr : isPrimeOdd p5 = true) :
    checkP5At p5 3 (nextAllowed p5 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP5Loop] at hchk
  | succ f ih =>
    unfold checkP5Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp5_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def findHiK (k U q : ℕ) : ℕ → ℕ
  | 0 => q
  | f + 1 => if 26 * ubPow U q k < 27 * SCALE then q else findHiK k U (q + 2) f

private def checkP5 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((54 * SCALE) / D_u + 2)
    let p_hi := findHiK 2 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 2 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP5Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP5 {m A4 SA4 prev_p p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h45 : prev_p < p5) (h56 : p5 < p6)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU4 : SA4 * SCALE ≤ U * A4) (hL4 : L * A4 ≤ SA4 * SCALE)
    (hm2 : m ^ 2 = A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP5 prev_p U L = true) : False := by
  unfold checkP5 at hchk
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU5_gen := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL4bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A4 * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
          = (L * A4) * (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA4 * SCALE) * (sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL4 (Nat.mul_le_mul hsig5 hsig6)
        _ = (SA4 * sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL4bad)
  rw [if_neg hL4bad] at hchk
  by_cases hU4bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU4bad] at hchk; simp at hchk
  rw [if_neg hU4bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (54 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 2 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 2 < 27 * SCALE
  · have h1 : (!decide (26 * ubPow U p_hi 2 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p5 with hge_hi | hlt_hi
    · have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge hge_hi) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge (le_trans hge_hi (le_of_lt h56))) (by omega)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p5 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp5_ge3 : 3 ≤ p5 := by omega
      have hAt := checkP5Loop_sound hchk hp0_odd hp5_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp5 hp5_ge3 hp5_odd)
      exact false_of_checkP5At hm_gt hp5 hp6 hp6_odd h56
        (nextAllowed_le he5_1 he5_ok) he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubPow U p_hi 2 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p4 loop with recursive exponent splitting!
private def checkP4At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP5 p U_gen L_ge then true
    else
      checkP5 p (ubStep U sp den) L_ge &&
      checkP4At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP4At {m A3 SA3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4_ge : ec ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU3 : SA3 * SCALE ≤ U * A3) (hL3 : L * A3 ≤ SA3 * SCALE)
    (hm2 : m ^ 2 = A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP4At p4 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP4At] at hchk
  | succ f ih =>
    simp only [checkP4At] at hchk
    have hden_pos : 0 < p4 ^ (2 * ec) := pow_pos hp4.pos _
    have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU4 := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
        (by have := hp4.two_le; omega)
      exact false_of_checkP5 hm_gt hp4.two_le hp5 hp6 hp5_odd hp6_odd h45 h56
        he5_1 he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he4_ge with he_eq | hgt
      · have hsp : sigma 1 (p4 ^ (2 * m.factorization p4)) * p4 ^ (2 * ec) ≤ sigmaPow p4 ec * p4 ^ (2 * m.factorization p4) := by
          rw [← he_eq, sigmaPow_eq p4 ec hp4]
        have hU4 := ubStep_spec hU3 hsp hden_pos
        exact false_of_checkP5 hm_gt hp4.two_le hp5 hp6 hp5_odd hp6_odd h45 h56
          he5_1 he5_ok he6_1 he6_ok hU4 hL4 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he4_ok) hchk.2

private def checkP4Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP4Loop f (p + 2) p_hi U L
    else checkP4At p 3 (nextAllowed p 1) U L && checkP4Loop f (p + 2) p_hi U L

private lemma checkP4Loop_sound {fuel p p_hi U L p4 : ℕ}
    (hchk : checkP4Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (hpp : p ≤ p4) (hp4_lt : p4 < p_hi) (hp4_pr : isPrimeOdd p4 = true) :
    checkP4At p4 3 (nextAllowed p4 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP4Loop] at hchk
  | succ f ih =>
    unfold checkP4Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp4_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP4 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((81 * SCALE) / D_u + 2)
    let p_hi := findHiK 3 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 3 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP4Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP4 {m A3 SA3 prev_p p4 p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h34 : prev_p < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU3 : SA3 * SCALE ≤ U * A3) (hL3 : L * A3 ≤ SA3 * SCALE)
    (hm2 : m ^ 2 = A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP4 prev_p U L = true) : False := by
  unfold checkP4 at hchk
  have hsig4 := le_sigma_self (p4 ^ (2 * m.factorization p4)) (pow_ne_zero _ hp4.ne_zero)
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU4_gen := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
    (by have := hp4.two_le; omega)
  have hU5_gen := ubStep_spec hU4_gen (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL3bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A3 * p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
              p6 ^ (2 * m.factorization p6))
          = (L * A3) * (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
              p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA3 * SCALE) * (sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL3 (Nat.mul_le_mul (Nat.mul_le_mul hsig4 hsig5) hsig6)
        _ = (SA3 * sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL3bad)
  rw [if_neg hL3bad] at hchk
  by_cases hU3bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU3bad] at hchk; simp at hchk
  rw [if_neg hU3bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (81 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 3 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 3 < 27 * SCALE
  · have h1 : (!decide (26 * ubPow U p_hi 3 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [h1] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p4 with hge_hi | hlt_hi
    · have hU4 := ubStep_spec hU3
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p4) hp4 hphi_ge hge_hi) (by omega)
      have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge (le_trans hge_hi (le_of_lt h45))) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h45 h56)))) (by omega)
      have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_1) (pow_pos hp4.pos _)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p4 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp4_ge3 : 3 ≤ p4 := by omega
      have hAt := checkP4Loop_sound hchk hp0_odd hp4_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp4 hp4_ge3 hp4_odd)
      exact false_of_checkP4At hm_gt hp4 hp5 hp6 hp5_odd hp6_odd h45 h56
        (nextAllowed_le he4_1 he4_ok) he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hAt
  · have h1 : (!decide (26 * ubPow U p_hi 3 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [h1] at hchk; simp at hchk

-- p3At / p3 loop for (p1, p2) or (p1, p2, p3 in [a, b]) leaves!
private def checkP3At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP4 p U_gen L_ge then true
    else
      checkP4 p (ubStep U sp den) L_ge &&
      checkP3At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP3At {m A2 SA2 p3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3_ge : ec ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU2 : SA2 * SCALE ≤ U * A2) (hL2 : L * A2 ≤ SA2 * SCALE)
    (hm2 : m ^ 2 = A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP3At p3 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP3At] at hchk
  | succ f ih =>
    simp only [checkP3At] at hchk
    have hden_pos : 0 < p3 ^ (2 * ec) := pow_pos hp3.pos _
    have hL3 := lbStep_spec hL2 (sigmaPow_mono_le hp3 he3_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le p3 (2 * m.factorization p3) hp3)
        (by have := hp3.two_le; omega)
      exact false_of_checkP4 hm_gt hp3.two_le hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he3_ge with he_eq | hgt
      · have hsp : sigma 1 (p3 ^ (2 * m.factorization p3)) * p3 ^ (2 * ec) ≤ sigmaPow p3 ec * p3 ^ (2 * m.factorization p3) := by
          rw [← he_eq, sigmaPow_eq p3 ec hp3]
        have hU3 := ubStep_spec hU2 hsp hden_pos
        exact false_of_checkP4 hm_gt hp3.two_le hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
          he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hU3 hL3 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he3_ok) hchk.2

private def checkP3Loop : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, p, p_hi, U, L =>
    if p ≥ p_hi then true
    else if !isPrimeOdd p then checkP3Loop f (p + 2) p_hi U L
    else checkP3At p 3 (nextAllowed p 1) U L && checkP3Loop f (p + 2) p_hi U L

private lemma checkP3Loop_sound {fuel p p_hi U L p3 : ℕ}
    (hchk : checkP3Loop fuel p p_hi U L = true) (hp_odd : p % 2 = 1) (hp3_odd : p3 % 2 = 1)
    (hpp : p ≤ p3) (hp3_lt : p3 < p_hi) (hp3_pr : isPrimeOdd p3 = true) :
    checkP3At p3 3 (nextAllowed p3 1) U L = true := by
  induction fuel generalizing p with
  | zero => simp [checkP3Loop] at hchk
  | succ f ih =>
    unfold checkP3Loop at hchk
    split_ifs at hchk with hge hnp
    · omega
    · rcases eq_or_lt_of_le hpp with rfl | hlt
      · simp [hp3_pr] at hnp
      · exact ih hchk (by omega) (by omega)
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le hpp with rfl | hlt
      · exact hchk.1
      · exact ih hchk.2 (by omega) (by omega)

private def checkP3 (prev_p U L : ℕ) : Bool :=
  if 27 * SCALE ≤ 26 * L then true
  else if 27 * SCALE ≤ 26 * U then false
  else
    let D_u := 27 * SCALE - 26 * U
    let p_hi0 := max (prev_p + 2) ((108 * SCALE) / D_u + 2)
    let p_hi := findHiK 4 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
    if !(26 * ubPow U p_hi 4 < 27 * SCALE) then false
    else
      let p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      checkP3Loop (p_hi - p0 + 1) p0 p_hi U L

private lemma false_of_checkP3 {m A2 SA2 prev_p p3 p4 p5 p6 U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hprev : 2 ≤ prev_p)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : prev_p < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU2 : SA2 * SCALE ≤ U * A2) (hL2 : L * A2 ≤ SA2 * SCALE)
    (hm2 : m ^ 2 = A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP3 prev_p U L = true) : False := by
  unfold checkP3 at hchk
  have hsig3 := le_sigma_self (p3 ^ (2 * m.factorization p3)) (pow_ne_zero _ hp3.ne_zero)
  have hsig4 := le_sigma_self (p4 ^ (2 * m.factorization p4)) (pow_ne_zero _ hp4.ne_zero)
  have hsig5 := le_sigma_self (p5 ^ (2 * m.factorization p5)) (pow_ne_zero _ hp5.ne_zero)
  have hsig6 := le_sigma_self (p6 ^ (2 * m.factorization p6)) (pow_ne_zero _ hp6.ne_zero)
  have hU3_gen := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le p3 (2 * m.factorization p3) hp3)
    (by have := hp3.two_le; omega)
  have hU4_gen := ubStep_spec hU3_gen (sigma_prime_pow_mul_sub_le p4 (2 * m.factorization p4) hp4)
    (by have := hp4.two_le; omega)
  have hU5_gen := ubStep_spec hU4_gen (sigma_prime_pow_mul_sub_le p5 (2 * m.factorization p5) hp5)
    (by have := hp5.two_le; omega)
  have hU6_gen := ubStep_spec hU5_gen (sigma_prime_pow_mul_sub_le p6 (2 * m.factorization p6) hp6)
    (by have := hp6.two_le; omega)
  rw [← hm2, ← hsig] at hU6_gen
  by_cases hL2bad : 27 * SCALE ≤ 26 * L
  · have hL6_triv : L * m ^ 2 ≤ sigma 1 (m ^ 2) * SCALE := by
      rw [hsig, hm2]
      calc L * (A2 * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
              p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
          = (L * A2) * (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
              p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) := by ring
        _ ≤ (SA2 * SCALE) * (sigma 1 (p3 ^ (2 * m.factorization p3)) *
              sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) :=
            Nat.mul_le_mul hL2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsig3 hsig4) hsig5) hsig6)
        _ = (SA2 * sigma 1 (p3 ^ (2 * m.factorization p3)) *
              sigma 1 (p4 ^ (2 * m.factorization p4)) *
              sigma 1 (p5 ^ (2 * m.factorization p5)) *
              sigma 1 (p6 ^ (2 * m.factorization p6))) * SCALE := by ring
    exact false_of_bounds hm_gt hU6_gen hL6_triv heq (Or.inl hL2bad)
  rw [if_neg hL2bad] at hchk
  by_cases hU2bad : 27 * SCALE ≤ 26 * U
  · rw [if_pos hU2bad] at hchk; simp at hchk
  rw [if_neg hU2bad] at hchk
  dsimp only at hchk
  set p_hi0 := max (prev_p + 2) (108 * SCALE / (27 * SCALE - 26 * U) + 2)
  set p_hi := findHiK 4 U (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) 20
  have hphi_ge : 2 ≤ p_hi := by
    have haux : ∀ (k U q f : ℕ), q ≤ findHiK k U q f := by
      intro k U q f
      induction f generalizing q with
      | zero => exact le_rfl
      | succ f ih =>
        unfold findHiK; split_ifs
        · exact le_rfl
        · exact le_trans (by omega) (ih (q + 2))
    have h1 : prev_p + 2 ≤ p_hi0 := le_max_left _ _
    have h2 : p_hi0 ≤ (if p_hi0 % 2 == 1 then p_hi0 else p_hi0 + 1) := by split_ifs <;> omega
    exact le_trans (by omega) (le_trans h2 (haux _ _ _ _))
  by_cases hphi_ok : 26 * ubPow U p_hi 4 < 27 * SCALE
  · have hphi_neg : (!decide (26 * ubPow U p_hi 4 < 27 * SCALE)) = false := by simp [hphi_ok]
    rw [hphi_neg] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rcases le_or_gt p_hi p3 with hge_hi | hlt_hi
    · have hU3 := ubStep_spec hU2
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p3) hp3 hphi_ge hge_hi) (by omega)
      have hU4 := ubStep_spec hU3
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p4) hp4 hphi_ge (le_trans hge_hi (le_of_lt h34))) (by omega)
      have hU5 := ubStep_spec hU4
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p5) hp5 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h34 h45)))) (by omega)
      have hU6 := ubStep_spec hU5
        (sigma_prime_pow_mul_sub_le_of_ge (k := 2 * m.factorization p6) hp6 hphi_ge
          (le_trans hge_hi (le_of_lt (lt_trans h34 (lt_trans h45 h56))))) (by omega)
      have hL3 := lbStep_spec hL2 (sigmaPow_mono_le hp3 he3_1) (pow_pos hp3.pos _)
      have hL4 := lbStep_spec hL3 (sigmaPow_mono_le hp4 he4_1) (pow_pos hp4.pos _)
      have hL5 := lbStep_spec hL4 (sigmaPow_mono_le hp5 he5_1) (pow_pos hp5.pos _)
      have hL6 := lbStep_spec hL5 (sigmaPow_mono_le hp6 he6_1) (pow_pos hp6.pos _)
      rw [← hm2, ← hsig] at hU6 hL6
      exact false_of_bounds hm_gt hU6 hL6 heq (Or.inr hphi_ok)
    · set p0 := if (prev_p + 1) % 2 == 1 then prev_p + 1 else prev_p + 2
      have hp0_odd : p0 % 2 = 1 := by
        simp only [p0]; split_ifs with h
        · simpa using h
        · simp at h; omega
      have hp0_le : p0 ≤ p3 := by
        simp only [p0]; split_ifs with h
        · omega
        · simp at h; omega
      have hp3_ge3 : 3 ≤ p3 := by omega
      have hAt := checkP3Loop_sound hchk hp0_odd hp3_odd hp0_le hlt_hi
        (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
      exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hAt
  · have hphi_pos : (!decide (26 * ubPow U p_hi 4 < 27 * SCALE)) = true := by simp [hphi_ok]
    rw [hphi_pos] at hchk; simp at hchk

-- p2At / p1At wrappers for clean 1-line top-level dispatch!
private def checkP2At (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p ec
    let den := p ^ (2 * ec)
    let U_gen := ubStep U p (p - 1)
    let L_ge := lbStep L sp den
    if checkP3 p U_gen L_ge then true
    else
      checkP3 p (ubStep U sp den) L_ge &&
      checkP2At p f (nextAllowed p (ec + 1)) U L

private lemma false_of_checkP2At {m A1 SA1 p2 p3 p4 p5 p6 fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2_ge : ec ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU1 : SA1 * SCALE ≤ U * A1) (hL1 : L * A1 ≤ SA1 * SCALE)
    (hm2 : m ^ 2 = A1 * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
      p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA1 * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP2At p2 fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP2At] at hchk
  | succ f ih =>
    simp only [checkP2At] at hchk
    have hden_pos : 0 < p2 ^ (2 * ec) := pow_pos hp2.pos _
    have hL2 := lbStep_spec hL1 (sigmaPow_mono_le hp2 he2_ge) hden_pos
    split_ifs at hchk with hgen
    · have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le p2 (2 * m.factorization p2) hp2)
        (by have := hp2.two_le; omega)
      exact false_of_checkP3 hm_gt hp2.two_le hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        h23 h34 h45 h56 he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he2_ge with he_eq | hgt
      · have hsp : sigma 1 (p2 ^ (2 * m.factorization p2)) * p2 ^ (2 * ec) ≤ sigmaPow p2 ec * p2 ^ (2 * m.factorization p2) := by
          rw [← he_eq, sigmaPow_eq p2 ec hp2]
        have hU2 := ubStep_spec hU1 hsp hden_pos
        exact false_of_checkP3 hm_gt hp2.two_le hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          h23 h34 h45 h56 he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU2 hL2 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he2_ok) hchk.2

private def checkP2P3Range (p2 lo hi : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, ec, U, L =>
    let sp := sigmaPow p2 ec
    let den := p2 ^ (2 * ec)
    let U_gen := ubStep U p2 (p2 - 1)
    let L_ge := lbStep L sp den
    let q0 := if lo % 2 == 1 then lo else lo + 1
    if checkP3Loop (hi + 1 - q0 + 1) q0 (hi + 1) U_gen L_ge then true
    else
      checkP3Loop (hi + 1 - q0 + 1) q0 (hi + 1) (ubStep U sp den) L_ge &&
      checkP2P3Range p2 lo hi f (nextAllowed p2 (ec + 1)) U L

private lemma false_of_checkP2P3Range {m A1 SA1 p2 p3 p4 p5 p6 lo hi fuel ec U L : ℕ}
    (hm_gt : SCALE < m ^ 2) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hlo : lo ≤ p3) (hhi : p3 ≤ hi) (hp3_ge3 : 3 ≤ p3)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he2_ge : ec ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hU1 : SA1 * SCALE ≤ U * A1) (hL1 : L * A1 ≤ SA1 * SCALE)
    (hm2 : m ^ 2 = A1 * p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) *
      p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
      p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = SA1 * sigma 1 (p2 ^ (2 * m.factorization p2)) *
      sigma 1 (p3 ^ (2 * m.factorization p3)) * sigma 1 (p4 ^ (2 * m.factorization p4)) *
      sigma 1 (p5 ^ (2 * m.factorization p5)) * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP2P3Range p2 lo hi fuel ec U L = true) : False := by
  induction fuel generalizing ec with
  | zero => simp [checkP2P3Range] at hchk
  | succ f ih =>
    simp only [checkP2P3Range] at hchk
    have hden_pos : 0 < p2 ^ (2 * ec) := pow_pos hp2.pos _
    have hL2 := lbStep_spec hL1 (sigmaPow_mono_le hp2 he2_ge) hden_pos
    set q0 := if lo % 2 == 1 then lo else lo + 1
    have hq0_odd : q0 % 2 = 1 := by
      simp only [q0]; split_ifs with h
      · simpa using h
      · simp at h; omega
    have hq0_le : q0 ≤ p3 := by
      simp only [q0]; split_ifs with h
      · omega
      · simp at h; omega
    split_ifs at hchk with hgen
    · have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le p2 (2 * m.factorization p2) hp2)
        (by have := hp2.two_le; omega)
      have hAt := checkP3Loop_sound hgen hq0_odd hp3_odd hq0_le (by omega)
        (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
      exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
        (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU2 hL2 hm2 hsig heq hAt
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he2_ge with he_eq | hgt
      · have hsp : sigma 1 (p2 ^ (2 * m.factorization p2)) * p2 ^ (2 * ec) ≤ sigmaPow p2 ec * p2 ^ (2 * m.factorization p2) := by
          rw [← he_eq, sigmaPow_eq p2 ec hp2]
        have hU2 := ubStep_spec hU1 hsp hden_pos
        have hAt := checkP3Loop_sound hchk.1 hq0_odd hp3_odd hq0_le (by omega)
          (isPrimeOdd_of_prime hp3 hp3_ge3 hp3_odd)
        exact false_of_checkP3At hm_gt hp3 hp4 hp5 hp6 hp4_odd hp5_odd hp6_odd h34 h45 h56
          (nextAllowed_le he3_1 he3_ok) he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU2 hL2 hm2 hsig heq hAt
      · exact ih (nextAllowed_le hgt he2_ok) hchk.2

private def checkP1P2 (p1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, ec =>
    let sp := sigmaPow p1 ec
    let den := p1 ^ (2 * ec)
    let U_gen := ubStep SCALE p1 (p1 - 1)
    let L_ge := lbStep SCALE sp den
    if checkP2At p2 3 (nextAllowed p2 1) U_gen L_ge then true
    else
      checkP2At p2 3 (nextAllowed p2 1) (ubStep SCALE sp den) L_ge &&
      checkP1P2 p1 p2 f (nextAllowed p1 (ec + 1))

private lemma false_of_checkP1P2 {m p1 p2 p3 p4 p5 p6 fuel ec : ℕ}
    (hm_gt : SCALE < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_ge : ec ≤ m.factorization p1) (he1_ok : eAllowed p1 (m.factorization p1) = true)
    (he2_1 : 1 ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP1P2 p1 p2 fuel ec = true) : False := by
  have hU0 : 1 * SCALE ≤ SCALE * 1 := by simp
  have hL0 : SCALE * 1 ≤ 1 * SCALE := by simp
  induction fuel generalizing ec with
  | zero => simp [checkP1P2] at hchk
  | succ f ih =>
    simp only [checkP1P2] at hchk
    have hden_pos : 0 < p1 ^ (2 * ec) := pow_pos hp1.pos _
    have hL1 := lbStep_spec hL0 (sigmaPow_mono_le hp1 he1_ge) hden_pos
    simp only [one_mul] at hL1
    split_ifs at hchk with hgen
    · have hU1 := ubStep_spec hU0 (sigma_prime_pow_mul_sub_le p1 (2 * m.factorization p1) hp1)
        (by have := hp1.two_le; omega)
      simp only [one_mul] at hU1
      exact false_of_checkP2At hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        h23 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
        he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU1 hL1 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he1_ge with he_eq | hgt
      · have hsp : sigma 1 (p1 ^ (2 * m.factorization p1)) * p1 ^ (2 * ec) ≤ sigmaPow p1 ec * p1 ^ (2 * m.factorization p1) := by
          rw [← he_eq, sigmaPow_eq p1 ec hp1]
        have hU1 := ubStep_spec hU0 hsp hden_pos
        simp only [one_mul] at hU1
        exact false_of_checkP2At hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          h23 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
          he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU1 hL1 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he1_ok) hchk.2

private def checkP1P2P3Range (p1 p2 lo hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, ec =>
    let sp := sigmaPow p1 ec
    let den := p1 ^ (2 * ec)
    let U_gen := ubStep SCALE p1 (p1 - 1)
    let L_ge := lbStep SCALE sp den
    if checkP2P3Range p2 lo hi 3 (nextAllowed p2 1) U_gen L_ge then true
    else
      checkP2P3Range p2 lo hi 3 (nextAllowed p2 1) (ubStep SCALE sp den) L_ge &&
      checkP1P2P3Range p1 p2 lo hi f (nextAllowed p1 (ec + 1))

private lemma false_of_checkP1P2P3Range {m p1 p2 p3 p4 p5 p6 lo hi fuel ec : ℕ}
    (hm_gt : SCALE < m ^ 2)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1) (hp5_odd : p5 % 2 = 1) (hp6_odd : p6 % 2 = 1)
    (hlo : lo ≤ p3) (hhi : p3 ≤ hi) (hp3_ge3 : 3 ≤ p3)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he1_ge : ec ≤ m.factorization p1) (he1_ok : eAllowed p1 (m.factorization p1) = true)
    (he2_1 : 1 ≤ m.factorization p2) (he2_ok : eAllowed p2 (m.factorization p2) = true)
    (he3_1 : 1 ≤ m.factorization p3) (he3_ok : eAllowed p3 (m.factorization p3) = true)
    (he4_1 : 1 ≤ m.factorization p4) (he4_ok : eAllowed p4 (m.factorization p4) = true)
    (he5_1 : 1 ≤ m.factorization p5) (he5_ok : eAllowed p5 (m.factorization p5) = true)
    (he6_1 : 1 ≤ m.factorization p6) (he6_ok : eAllowed p6 (m.factorization p6) = true)
    (hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hchk : checkP1P2P3Range p1 p2 lo hi fuel ec = true) : False := by
  have hU0 : 1 * SCALE ≤ SCALE * 1 := by simp
  have hL0 : SCALE * 1 ≤ 1 * SCALE := by simp
  induction fuel generalizing ec with
  | zero => simp [checkP1P2P3Range] at hchk
  | succ f ih =>
    simp only [checkP1P2P3Range] at hchk
    have hden_pos : 0 < p1 ^ (2 * ec) := pow_pos hp1.pos _
    have hL1 := lbStep_spec hL0 (sigmaPow_mono_le hp1 he1_ge) hden_pos
    simp only [one_mul] at hL1
    split_ifs at hchk with hgen
    · have hU1 := ubStep_spec hU0 (sigma_prime_pow_mul_sub_le p1 (2 * m.factorization p1) hp1)
        (by have := hp1.two_le; omega)
      simp only [one_mul] at hU1
      exact false_of_checkP2P3Range hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
        hlo hhi hp3_ge3 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
        he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
        hU1 hL1 hm2 hsig heq hgen
    · simp only [Bool.and_eq_true] at hchk
      rcases eq_or_lt_of_le he1_ge with he_eq | hgt
      · have hsp : sigma 1 (p1 ^ (2 * m.factorization p1)) * p1 ^ (2 * ec) ≤ sigmaPow p1 ec * p1 ^ (2 * m.factorization p1) := by
          rw [← he_eq, sigmaPow_eq p1 ec hp1]
        have hU1 := ubStep_spec hU0 hsp hden_pos
        simp only [one_mul] at hU1
        exact false_of_checkP2P3Range hm_gt hp2 hp3 hp4 hp5 hp6 hp3_odd hp4_odd hp5_odd hp6_odd
          hlo hhi hp3_ge3 h34 h45 h56 (nextAllowed_le he2_1 he2_ok) he2_ok
          he3_1 he3_ok he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok
          hU1 hL1 hm2 hsig heq hchk.1
      · exact ih (nextAllowed_le hgt he1_ok) hchk.2

-- Extract the 6 sorted prime factors of m and factorize m^2 and sigma 1 (m^2).
private lemma six_sorted_primes {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      m.primeFactors = {p1, p2, p3, p4, p5, p6} ∧
      m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
      sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
        sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
        sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
        sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  let L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by simp [L, hcard]
  have hnd : L.Pairwise (· ≠ ·) := m.primeFactors.sort_nodup (· ≤ ·)
  have hst : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hstrict : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hst hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hst i j hi hj hij) (hnd i j hi hj hij)
  have hex6 : ∃ p1 p2 p3 p4 p5 p6 : ℕ, L = [p1, p2, p3, p4, p5, p6] := by
    match hL : L with
    | [p1, p2, p3, p4, p5, p6] => exact ⟨p1, p2, p3, p4, p5, p6, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hlen
  rcases hex6 with ⟨p1, p2, p3, p4, p5, p6, hL⟩
  rw [hL] at hstrict
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hstrict
  obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, _⟩ := hstrict
  have hmem : ∀ p, p ∈ m.primeFactors ↔ p ∈ [p1, p2, p3, p4, p5, p6] := by
    intro p; rw [← hL]; exact (Finset.mem_sort (· ≤ ·)).symm
  have hset : m.primeFactors = {p1, p2, p3, p4, p5, p6} := by
    ext p; rw [hmem]; simp
  have hpr : ∀ p ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), p.Prime := by
    intro p hp; rw [← hset] at hp; exact Nat.prime_of_mem_primeFactors hp
  have hp1 : p1.Prime := hpr p1 (by simp)
  have hp2 : p2.Prime := hpr p2 (by simp)
  have hp3 : p3.Prime := hpr p3 (by simp)
  have hp4 : p4.Prime := hpr p4 (by simp)
  have hp5 : p5.Prime := hpr p5 (by simp)
  have hp6 : p6.Prime := hpr p6 (by simp)
  have hm_prod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    have := Nat.prod_factorization_pow_eq_self hm0
    simpa [Finsupp.prod, Nat.support_factorization] using this.symm
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 * p3 ^ m.factorization p3 *
      p4 ^ m.factorization p4 * p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    conv_lhs => rw [hm_prod, hset]
    rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_singleton]
    ring
  have hm2 : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm 2]
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a < b →
      Nat.Coprime (a ^ (2 * m.factorization a)) (b ^ (2 * m.factorization b)) := by
    intro a b ha hb hab
    exact ((Nat.coprime_primes ha hb).mpr (ne_of_lt hab)).pow _ _
  have hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
    rw [hm2]
    have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    have c12 := hcop p1 p2 hp1 hp2 h12
    have c123 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2))
        (p3 ^ (2 * m.factorization p3)) :=
      (hcop p1 p3 hp1 hp3 h13).mul_left (hcop p2 p3 hp2 hp3 h23)
    have c1234 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3)) (p4 ^ (2 * m.factorization p4)) :=
      ((hcop p1 p4 hp1 hp4 h14).mul_left (hcop p2 p4 hp2 hp4 h24)).mul_left
        (hcop p3 p4 hp3 hp4 h34)
    have c12345 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4))
        (p5 ^ (2 * m.factorization p5)) :=
      (((hcop p1 p5 hp1 hp5 h15).mul_left (hcop p2 p5 hp2 hp5 h25)).mul_left
        (hcop p3 p5 hp3 hp5 h35)).mul_left (hcop p4 p5 hp4 hp5 h45)
    have c123456 : Nat.Coprime (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
      ((((hcop p1 p6 hp1 hp6 h16).mul_left (hcop p2 p6 hp2 hp6 h26)).mul_left
        (hcop p3 p6 hp3 hp6 h36)).mul_left (hcop p4 p6 hp4 hp6 h46)).mul_left
        (hcop p5 p6 hp5 hp6 h56)
    rw [hmul.map_mul_of_coprime c123456, hmul.map_mul_of_coprime c12345,
      hmul.map_mul_of_coprime c1234, hmul.map_mul_of_coprime c123, hmul.map_mul_of_coprime c12]
  exact ⟨p1, p2, p3, p4, p5, p6, hp1, hp2, hp3, hp4, hp5, hp6, h12, h23, h34, h45, h56,
    hset, hm2, hsig⟩


private lemma h_chk : checkP1P2P3Range 103 109 137 149 3 (nextAllowed 103 1) = true := by decide +kernel

private lemma solution_impl : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro m hm_odd hcard hge1 h1d hge2 h2d hge3 hex3 _ _ _ _ _ hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 _ hs67 _ h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm_odd
  obtain ⟨p1, p2, p3, p4, p5, p6, hp1, hp2, hp3, hp4, hp5, hp6,
    h12, h23, h34, h45, h56, hset, hm2, hsig⟩ := six_sorted_primes hm0 hcard
  have hp1_eq : p1 = 103 := by
    have h1mem : 103 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h1d, hm0⟩
    rw [hset] at h1mem
    have h1ge : 103 ≤ p1 := hge1 p1 hp1 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem
    omega
  subst hp1_eq
  have hp2_eq : p2 = 109 := by
    have h2mem : 109 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h2d, hm0⟩
    rw [hset] at h2mem
    have h2ge : 109 ≤ p2 := hge2 p2 hp2 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)) h12
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2mem
    omega
  subst hp2_eq
  have hp3_lo : 137 ≤ p3 := hge3 p3 hp3 (Nat.dvd_of_mem_primeFactors (by rw [hset]; simp)) h23
  have hp3_hi : p3 ≤ 149 := by
    obtain ⟨q, hq, hqd, hqgt, hqle⟩ := hex3
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hm0⟩
    rw [hset] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    omega
  have hp3_odd : p3 % 2 = 1 := Nat.odd_iff.mp (hp3.odd_of_ne_two (by omega))
  have hp4_odd : p4 % 2 = 1 := Nat.odd_iff.mp (hp4.odd_of_ne_two (by omega))
  have hp5_odd : p5 % 2 = 1 := Nat.odd_iff.mp (hp5.odd_of_ne_two (by omega))
  have hp6_odd : p6 % 2 = 1 := Nat.odd_iff.mp (hp6.odd_of_ne_two (by omega))
  have he_pos : ∀ p ∈ m.primeFactors, 1 ≤ m.factorization p := fun p hp =>
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization])))
  have he1_1 : 1 ≤ m.factorization 103 := he_pos 103 (by rw [hset]; simp)
  have he2_1 : 1 ≤ m.factorization 109 := he_pos 109 (by rw [hset]; simp)
  have he3_1 : 1 ≤ m.factorization p3 := he_pos p3 (by rw [hset]; simp)
  have he4_1 : 1 ≤ m.factorization p4 := he_pos p4 (by rw [hset]; simp)
  have he5_1 : 1 ≤ m.factorization p5 := he_pos p5 (by rw [hset]; simp)
  have he6_1 : 1 ≤ m.factorization p6 := he_pos p6 (by rw [hset]; simp)
  have hd1 : sigma 1 (103 ^ (2 * m.factorization 103)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  have hd2 : sigma 1 (109 ^ (2 * m.factorization 109)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  have hd3 : sigma 1 (p3 ^ (2 * m.factorization p3)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have hd4 : sigma 1 (p4 ^ (2 * m.factorization p4)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd5 : sigma 1 (p5 ^ (2 * m.factorization p5)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd6 : sigma 1 (p6 ^ (2 * m.factorization p6)) ∣ sigma 1 (m ^ 2) := by
    rw [hsig]; exact dvd_mul_left _ _
  have he1_ok := eAllowed_of_dvd hm_odd hm0 hp1 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd1
  have he2_ok := eAllowed_of_dvd hm_odd hm0 hp2 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd2
  have he3_ok := eAllowed_of_dvd hm_odd hm0 hp3 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd3
  have he4_ok := eAllowed_of_dvd hm_odd hm0 hp4 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd4
  have he5_ok := eAllowed_of_dvd hm_odd hm0 hp5 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd5
  have he6_ok := eAllowed_of_dvd hm_odd hm0 hp6 hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs67 h4 heq hd6
  have hm_gt : SCALE < m ^ 2 := by
    have hpow : ∀ q e : ℕ, 1 ≤ e → 100 ≤ q → 100 ^ 2 ≤ q ^ (2 * e) := by
      intro q e he hq
      exact le_trans (Nat.pow_le_pow_left hq 2) (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 := hpow 103 (m.factorization 103) he1_1 (by omega)
    have h2 := hpow 109 (m.factorization 109) he2_1 (by omega)
    have h3 := hpow p3 (m.factorization p3) he3_1 (by omega)
    have h4p := hpow p4 (m.factorization p4) he4_1 (by omega)
    have h5p := hpow p5 (m.factorization p5) he5_1 (by omega)
    have h6p := hpow p6 (m.factorization p6) he6_1 (by omega)
    rw [hm2]
    have hmul : (100 ^ 2) ^ 6 ≤ 103 ^ (2 * m.factorization 103) *
        109 ^ (2 * m.factorization 109) * p3 ^ (2 * m.factorization p3) *
        p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
        p6 ^ (2 * m.factorization p6) := by
      have : (100 ^ 2) ^ 6 = 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 * 100 ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul h1 h2) h3) h4p) h5p) h6p
    have hsc : SCALE < (100 ^ 2) ^ 6 := by decide
    omega
  exact false_of_checkP1P2P3Range hm_gt hp1 hp2 hp3 hp4 hp5 hp6
    hp3_odd hp4_odd hp5_odd hp6_odd hp3_lo hp3_hi (by omega) h34 h45 h56
    (nextAllowed_le he1_1 he1_ok) he1_ok he2_1 he2_ok he3_1 he3_ok
    he4_1 he4_ok he5_1 he5_ok he6_1 he6_ok hm2 hsig heq h_chk

end MO235576Mod12_H1_R1_H3_R1_H1_R1_H2_R1_H2

theorem omaChildProof1 : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := MO235576Mod12_H1_R1_H3_R1_H1_R1_H2_R1_H2.solution_impl

end OmaMo235576Part1

end

section
namespace OmaMo235576Part2

-- Credit: @longvvy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean

/-!
# Eliminating `p1 = 103, p2 = 109, 151 ≤ p3 ≤ 163` in `ω(m) = 6`

Proof of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3` adapting the kernel-verified fixed-point interval arithmetic
engine (`B = 10^12`) with `expGe2Mod` (`p % 3 = 1 ∨ p % 7 ∈ {2, 4}`) upgraded into `checkP6Loop`.
-/

open ArithmeticFunction

private abbrev B : ℕ := 1000000000000

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_lt (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) < p * p ^ k := by
  rw [mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  have hpos : 0 < p * p ^ k := Nat.mul_pos hp.pos (pow_pos hp.pos k)
  omega

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) ≤ p * p ^ k :=
  (sigma_prime_pow_mul_sub_lt p k hp).le

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_prime_pow_mul_sub_le p (2 * e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha := mul_sub_one_sigma_prime_pow p a hp
  have hb := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma prime_pow_sigma_lb {p e a v : ℕ} (hp : p.Prime) (hae : a ≤ e)
    (hv : (p - 1) * v = p ^ (2 * a + 1) - 1) :
    v * p ^ (2 * e) ≤ p ^ (2 * a) * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_prime_pow_mono p (2 * a) (2 * e) hp (by omega)
  rw [sigma_prime_pow_val p (2 * a) v hp hv] at h
  linarith only [h]

private lemma prime_pow_sigma_lower2 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  zify [hp1, hp3]; ring

private lemma prime_pow_sigma_lower4 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p hp.pos
  zify [hp1, hp5]; ring

private lemma prime_pow_sigma_lower6 {p e : ℕ} (hp : p.Prime) (he : 3 ≤ e) :
    (p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤
      p ^ 6 * sigma 1 (p ^ (2 * e)) := by
  refine prime_pow_sigma_lb hp he ?_
  have hp1 : 1 ≤ p := hp.one_le
  have hp7 : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p hp.pos
  zify [hp1, hp7]; ring

private lemma prime_pow_sigma_ub1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  have hval : sigma 1 (p ^ (2 * 1)) = p ^ 2 + p + 1 := by
    refine sigma_prime_pow_val p 2 _ hp ?_
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
    zify [hp1, hp3]; ring
  rw [hval, mul_comm]

private lemma quad_ratio_mono {p u : ℕ} (hpu : p ≤ u) :
    (u ^ 2 + u + 1) * p ^ 2 ≤ u ^ 2 * (p ^ 2 + p + 1) := by
  have hA : u * p ^ 2 ≤ u ^ 2 * p := by
    calc u * p ^ 2 = (u * p) * p := by ring
      _ ≤ (u * p) * u := Nat.mul_le_mul_left _ hpu
      _ = u ^ 2 * p := by ring
  have hB : p ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hpu 2
  linarith only [hA, hB]

private def lbStep (L num den : ℕ) : ℕ := (L * num) / den

private def ubStep (U num den : ℕ) : ℕ := (U * num + den - 1) / den

private lemma lbStep_spec {L A SA num den X SX : ℕ}
    (hL : L * A ≤ B * SA) (hX : num * X ≤ den * SX) (hden : 0 < den) :
    lbStep L num den * (A * X) ≤ B * (SA * SX) := by
  have hdiv : lbStep L num den * den ≤ L * num := Nat.div_mul_le_self (L * num) den
  have hmul : lbStep L num den * (A * X) * den ≤ B * (SA * SX) * den := by
    calc lbStep L num den * (A * X) * den
        = (lbStep L num den * den) * (A * X) := by ring
      _ ≤ (L * num) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = (L * A) * (num * X) := by ring
      _ ≤ (B * SA) * (den * SX) := Nat.mul_le_mul hL hX
      _ = B * (SA * SX) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hden

private lemma ubStep_spec {U A SA num den X SX : ℕ}
    (hU : B * SA ≤ U * A) (hX : den * SX ≤ num * X) (hden : 0 < den) :
    B * (SA * SX) ≤ ubStep U num den * (A * X) := by
  have hdiv : U * num ≤ ubStep U num den * den := by
    unfold ubStep
    have hdm := Nat.div_add_mod (U * num + den - 1) den
    have hlt := Nat.mod_lt (U * num + den - 1) hden
    have hcomm : den * ((U * num + den - 1) / den) = ((U * num + den - 1) / den) * den :=
      mul_comm _ _
    omega
  have hmul : B * (SA * SX) * den ≤ ubStep U num den * (A * X) * den := by
    calc B * (SA * SX) * den
        = (B * SA) * (den * SX) := by ring
      _ ≤ (U * A) * (num * X) := Nat.mul_le_mul hU hX
      _ = (U * num) * (A * X) := by ring
      _ ≤ (ubStep U num den * den) * (A * X) := Nat.mul_le_mul_right _ hdiv
      _ = ubStep U num den * (A * X) * den := by ring
  exact Nat.le_of_mul_le_mul_right hmul hden

private lemma elim_lower27 {m N D : ℕ} (hm0 : m ≠ 0) (hD : 0 < D)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by omega
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [heq]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma upper_ratio_of_strict {m M N : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM_lt : M < m ^ 2)
    (hbound : M * sigma 1 (m ^ 2) < N * m ^ 2) :
    27 * M ≤ 26 * N := by
  have h27m : 1 ≤ 27 * m ^ 2 := by
    have := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0); omega
  have h1 : M * (27 * m ^ 2 - 1) < 26 * N * m ^ 2 := by
    calc M * (27 * m ^ 2 - 1) = M * (26 * sigma 1 (m ^ 2)) := by rw [heq]
      _ = 26 * (M * sigma 1 (m ^ 2)) := by ring
      _ < 26 * (N * m ^ 2) := Nat.mul_lt_mul_of_pos_left hbound (by decide)
      _ = 26 * N * m ^ 2 := by ring
  by_contra hbad
  have hge : 26 * N + 1 ≤ 27 * M := by omega
  have hge_m : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * M * m ^ 2 := by
    have := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [this]
  have hdiff : M * (27 * m ^ 2 - 1) + M = 27 * M * m ^ 2 := by
    zify [h27m]; ring
  linarith only [h1, hge_m, hdiff, hM_lt]

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def smallDivs : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private def expGe2Mod (p : ℕ) : Bool :=
  (p % 3 == 1) || (p % 7 == 2) || (p % 7 == 4)

private def allOdd (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, lo => if lo < hi then f lo else true
  | d + 1, lo =>
    if hi ≤ lo then true
    else allOdd f hi d lo && allOdd f hi d (lo + 2 ^ (d + 1))

private lemma of_allOdd {f : ℕ → Bool} {hi : ℕ} :
    ∀ (d lo p : ℕ), allOdd f hi d lo = true →
      lo ≤ p → p < lo + 2 ^ (d + 1) → lo % 2 = p % 2 → p < hi →
      f p = true := by
  intro d
  induction d with
  | zero =>
    intro lo p h hlo hpow hpar hhi
    have heq : p = lo := by omega
    subst heq
    simp only [allOdd, hhi, ↓reduceIte] at h
    exact h
  | succ d ih =>
    intro lo p h hlo hpow hpar hhi
    have hnot : ¬ hi ≤ lo := by omega
    simp only [allOdd, hnot, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hlt : p < lo + 2 ^ (d + 1)
    · exact ih lo p h.1 hlo hlt hpar hhi
    · have hpow' : p < (lo + 2 ^ (d + 1)) + 2 ^ (d + 1) := by
        have : 2 ^ (d + 1 + 1) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
        omega
      have hpar' : (lo + 2 ^ (d + 1)) % 2 = p % 2 := by
        have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      exact ih (lo + 2 ^ (d + 1)) p h.2 (by omega) hpow' hpar' hhi

private def checkP6Loop (L p5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u ≤ p5 then true
    else if decide (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) then true
    else (hasSmallDiv u smallDivs ||
      (expGe2Mod u && decide (27 * B * u ^ 4 ≤ 26 * L * (u ^ 4 + u ^ 3 + u ^ 2 + u + 1)))) &&
      checkP6Loop L p5 fuel (u - 2)

private lemma false_of_checkP6Loop {L p5 p6 e6 : ℕ}
    (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 2)
    (hlo4 : 2 ≤ e6 → 26 * L * (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 4) :
    ∀ (fuel u : ℕ), p6 ≤ u → u % 2 = 1 → checkP6Loop L p5 fuel u = true → False := by
  intro fuel
  induction fuel with
  | zero => intro u _ _ h; simp [checkP6Loop] at h
  | succ fuel ih =>
    intro u hpu huo hchk
    unfold checkP6Loop at hchk
    have hnotle : ¬ u ≤ p5 := by omega
    simp only [hnotle, ↓reduceIte] at hchk
    have hfail : ¬ (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) := by
      apply not_le_of_gt
      have hq := quad_ratio_mono hpu
      have h1 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 ≤ 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by
        calc 26 * L * (u ^ 2 + u + 1) * p6 ^ 2
            = (26 * L) * ((u ^ 2 + u + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * L) * (u ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 := by ring
      have h2 : 26 * L * (p6 ^ 2 + p6 + 1) * u ^ 2 < 27 * B * p6 ^ 2 * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hpu) 2)
      have h3 : 26 * L * (u ^ 2 + u + 1) * p6 ^ 2 < 27 * B * u ^ 2 * p6 ^ 2 := by
        have : 27 * B * p6 ^ 2 * u ^ 2 = 27 * B * u ^ 2 * p6 ^ 2 := by ring
        exact lt_of_le_of_lt h1 (this ▸ h2)
      exact Nat.lt_of_mul_lt_mul_right h3
    have hfail' : decide (27 * B * u ^ 2 ≤ 26 * L * (u ^ 2 + u + 1)) = false :=
      decide_eq_false hfail
    rw [hfail'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hchk
    have hne : p6 ≠ u := by
      intro hequ
      subst hequ
      rcases hchk.1 with hdiv | ⟨hmod, hle4⟩
      · exact not_prime_of_hasSmallDiv hdiv smallDivs_ge2 hp6
      · exact absurd hle4 (not_le_of_gt (hlo4 (hge2_6 hmod)))
    have h2u : 2 < u := by have := hp6.two_le; omega
    exact ih (u - 2) (by omega) (by omega) hchk.2

private def checkP6 (U L p5 : ℕ) : Bool :=
  if decide (27 * B ≤ 26 * L) then true
  else if decide (27 * B ≤ 26 * U) then false
  else
    let hi := (27 * B) / (27 * B - 26 * U)
    let u := if hi % 2 == 0 then hi - 1 else hi
    checkP6Loop L p5 16 u

private lemma false_of_checkP6 {m A SA p5 p6 e6 U L : ℕ}
    (hm0 : m ≠ 0) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6) (he6 : 1 ≤ e6)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU : B * SA ≤ U * A) (hL : L * A ≤ B * SA)
    (hm2 : m ^ 2 = A * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = SA * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP6 U L p5 = true) : False := by
  unfold checkP6 at hchk
  by_cases hlb_imm : 27 * B ≤ 26 * L
  · have hself : p6 ^ (2 * e6) ≤ sigma 1 (p6 ^ (2 * e6)) :=
      self_le_sigma_one (pow_ne_zero _ hp6.ne_zero)
    have hcomb : L * m ^ 2 ≤ B * sigma 1 (m ^ 2) := by
      calc L * m ^ 2 = (L * A) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ (B * SA) * sigma 1 (p6 ^ (2 * e6)) := Nat.mul_le_mul hL hself
        _ = B * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (by decide) heq hcomb hlb_imm
  have hlb_imm' : decide (27 * B ≤ 26 * L) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U
  · simp [hub_bad] at hchk
  have hub_bad' : decide (27 * B ≤ 26 * U) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hApos : 0 < A := by omega
  have hUpos : 0 < U := by
    by_contra h0
    have hU0 : U = 0 := by omega
    rw [hU0, zero_mul] at hU
    have hSApos : 0 < SA := by
      have hm2pos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm0) 2
      have hsigpos : 0 < sigma 1 (m ^ 2) :=
        lt_of_lt_of_le hm2pos (self_le_sigma_one (pow_ne_zero 2 hm0))
      rw [hsig] at hsigpos
      exact Nat.pos_of_mul_pos_right hsigpos
    have : 0 < B * SA := Nat.mul_pos (by decide) hSApos
    omega
  have hstrict : (B * (p6 - 1)) * sigma 1 (m ^ 2) < (U * p6) * m ^ 2 := by
    have hlt6 := sigma_prime_pow_mul_sub_lt p6 (2 * e6) hp6
    calc (B * (p6 - 1)) * sigma 1 (m ^ 2)
        = (B * SA) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
      _ ≤ (U * A) * ((p6 - 1) * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul_right _ hU
      _ < (U * A) * (p6 * p6 ^ (2 * e6)) :=
          Nat.mul_lt_mul_of_pos_left hlt6 (Nat.mul_pos hUpos hApos)
      _ = (U * p6) * m ^ 2 := by rw [hm2]; ring
  have hMlt : B * (p6 - 1) < m ^ 2 := by
    have h6le : p6 - 1 ≤ p6 ^ (2 * e6) :=
      le_trans (Nat.sub_le p6 1) (Nat.le_self_pow (by omega) p6)
    rw [hm2]
    exact Nat.mul_lt_mul_of_lt_of_le hBA h6le (pow_pos hp6.pos _)
  have hup : 27 * B * (p6 - 1) ≤ 26 * U * p6 := by
    have := upper_ratio_of_strict hm0 heq hMlt hstrict
    linarith only [this]
  have hden_pos : 0 < 27 * B - 26 * U := by omega
  have hmul : (27 * B - 26 * U) * p6 ≤ 27 * B := by
    have hp6_1 : 1 ≤ p6 := hp6.one_le
    have hgt : 26 * U ≤ 27 * B := by omega
    zify [hp6_1, hgt] at hup ⊢
    nlinarith only [hup]
  set hi := (27 * B) / (27 * B - 26 * U)
  have hp6_hi : p6 ≤ hi := (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if hi % 2 == 0 then hi - 1 else hi
  have hp6_u : p6 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp6_hi
  have hu_odd : u % 2 = 1 := by
    have : 2 ≤ hi := le_trans hp6.two_le hp6_hi
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · simp only [beq_iff_eq] at hev; omega
  have hlo : 26 * L * (p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 2 := by
    by_contra hge
    have hl6 := prime_pow_sigma_lower2 hp6 he6
    have hcomb : (L * (p6 ^ 2 + p6 + 1)) * m ^ 2 ≤ (B * p6 ^ 2) * sigma 1 (m ^ 2) := by
      calc (L * (p6 ^ 2 + p6 + 1)) * m ^ 2
          = (L * A) * ((p6 ^ 2 + p6 + 1) * p6 ^ (2 * e6)) := by rw [hm2]; ring
        _ ≤ (B * SA) * (p6 ^ 2 * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul hL hl6
        _ = (B * p6 ^ 2) * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (Nat.mul_pos (by decide) (pow_pos hp6.pos 2)) heq hcomb
      (by linarith only [Nat.le_of_not_lt hge])
  have hlo4 : 2 ≤ e6 → 26 * L * (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1) < 27 * B * p6 ^ 4 := by
    intro he6_2
    by_contra hge
    have hl6 := prime_pow_sigma_lower4 hp6 he6_2
    have hcomb : (L * (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1)) * m ^ 2 ≤ (B * p6 ^ 4) * sigma 1 (m ^ 2) := by
      calc (L * (p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1)) * m ^ 2
          = (L * A) * ((p6 ^ 4 + p6 ^ 3 + p6 ^ 2 + p6 + 1) * p6 ^ (2 * e6)) := by rw [hm2]; ring
        _ ≤ (B * SA) * (p6 ^ 4 * sigma 1 (p6 ^ (2 * e6))) := Nat.mul_le_mul hL hl6
        _ = (B * p6 ^ 4) * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (Nat.mul_pos (by decide) (pow_pos hp6.pos 4)) heq hcomb
      (by linarith only [Nat.le_of_not_lt hge])
  exact false_of_checkP6Loop hp6 hp6o h56 hge2_6 hlo hlo4 16 u hp6_u hu_odd hchk

private def p5Elim (U4 L4 p5 : ℕ) : Bool :=
  if hasSmallDiv p5 smallDivs then true
  else
    let s1 := p5 ^ 2 + p5 + 1
    let k1 := p5 ^ 2
    let s2 := p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1
    let k2 := p5 ^ 4
    let U5 := ubStep U4 p5 (p5 - 1)
    if expGe2Mod p5 then
      checkP6 U5 (lbStep L4 s2 k2) p5
    else
      let L5 := lbStep L4 s1 k1
      if checkP6 U5 L5 p5 then true
      else
        checkP6 (ubStep U4 s1 k1) L5 p5 &&
        checkP6 U5 (lbStep L4 s2 k2) p5

private lemma false_of_p5Elim {m A SA p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp6o : p6 % 2 = 1)
    (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU4 : B * SA ≤ U4 * A) (hL4 : L4 * A ≤ B * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p5Elim U4 L4 p5 = true) : False := by
  unfold p5Elim at hchk
  by_cases hdiv : hasSmallDiv p5 smallDivs = true
  · exact absurd hp5 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p5 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hBA5 : B < A * p5 ^ (2 * e5) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp5.pos _))
  have hp5_sub_pos : 0 < p5 - 1 := by have := hp5.two_le; omega
  have hU5_gen := ubStep_spec hU4 (sigma_prime_pow_mul_sub_le p5 (2 * e5) hp5) hp5_sub_pos
  by_cases hmod : expGe2Mod p5 = true
  · rw [hmod] at hchk
    simp only [↓reduceIte] at hchk
    have he5_2 := hge2_5 hmod
    have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 hp5 he5_2) (pow_pos hp5.pos 4)
    exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hge2_6 hBA5 hU5_gen hL5_2 hm2 hsig heq hchk
  · have hmod' : expGe2Mod p5 = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL5_1 := lbStep_spec hL4 (prime_pow_sigma_lower2 hp5 he5) (pow_pos hp5.pos 2)
    by_cases hfast : checkP6 (ubStep U4 p5 (p5 - 1))
        (lbStep L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = true
    · exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hge2_6 hBA5 hU5_gen hL5_1 hm2 hsig heq hfast
    have hfast' : checkP6 (ubStep U4 p5 (p5 - 1))
        (lbStep L4 (p5 ^ 2 + p5 + 1) (p5 ^ 2)) p5 = false := Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he5_1 : e5 = 1
    · have hU5_1 := ubStep_spec hU4 (prime_pow_sigma_ub1 hp5 he5_1) (pow_pos hp5.pos 2)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hge2_6 hBA5 hU5_1 hL5_1 hm2 hsig heq hchk.1
    · have he5_2 : 2 ≤ e5 := by omega
      have hL5_2 := lbStep_spec hL4 (prime_pow_sigma_lower4 hp5 he5_2) (pow_pos hp5.pos 4)
      exact false_of_checkP6 hm0 hp6 hp6o h56 he6 hge2_6 hBA5 hU5_gen hL5_2 hm2 hsig heq hchk.2

private def checkP5Range (U4 L4 p4 : ℕ) : Bool :=
  if decide (27 * B ≤ 26 * L4) then true
  else if decide (27 * B ≤ 26 * U4) then false
  else
    let h := 27 * B - 26 * U4
    let M0 := max (p4 + 2) ((52 * U4) / h + 2)
    let M1 := if M0 % 2 == 0 then M0 + 1 else M0
    let M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * B * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
    decide (2 ≤ M) &&
    decide (26 * U4 * M * (M + 2) < 27 * B * (M - 1) * (M + 1)) &&
    decide (M ≤ p4 + 2 + 2 ^ 10) &&
    allOdd (p5Elim U4 L4) M 9 (p4 + 2)

private lemma false_of_checkP5Range {m A SA p4 p5 p6 e5 e6 U4 L4 : ℕ}
    (hm0 : m ≠ 0) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU4 : B * SA ≤ U4 * A) (hL4 : L4 * A ≤ B * SA)
    (hm2 : m ^ 2 = (A * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) = (SA * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : checkP5Range U4 L4 p4 = true) : False := by
  unfold checkP5Range at hchk
  by_cases hlb_imm : 27 * B ≤ 26 * L4
  · have h5 := self_le_sigma_one (pow_ne_zero (2 * e5) hp5.ne_zero)
    have h6 := self_le_sigma_one (pow_ne_zero (2 * e6) hp6.ne_zero)
    have hcomb : L4 * m ^ 2 ≤ B * sigma 1 (m ^ 2) := by
      calc L4 * m ^ 2 = ((L4 * A) * p5 ^ (2 * e5)) * p6 ^ (2 * e6) := by rw [hm2]; ring
        _ ≤ ((B * SA) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hL4 h5) h6
        _ = B * sigma 1 (m ^ 2) := by rw [hsig]; ring
    exact elim_lower27 hm0 (by decide) heq hcomb hlb_imm
  have hlb_imm' : decide (27 * B ≤ 26 * L4) = false := decide_eq_false hlb_imm
  rw [hlb_imm'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hub_bad : 27 * B ≤ 26 * U4
  · simp [hub_bad] at hchk
  have hub_bad' : decide (27 * B ≤ 26 * U4) = false := decide_eq_false hub_bad
  rw [hub_bad'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  set h := 27 * B - 26 * U4
  set M0 := max (p4 + 2) ((52 * U4) / h + 2)
  set M1 := if M0 % 2 == 0 then M0 + 1 else M0
  set M := if decide (26 * U4 * M1 * (M1 + 2) < 27 * B * (M1 - 1) * (M1 + 1)) then M1 else M1 + 2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hM2, hMub⟩, hMcov⟩, hall⟩
  have hp5_lt : p5 < M := by
    by_contra hge
    have hp5M : M ≤ p5 := by omega
    have hp6M : M + 2 ≤ p6 := by omega
    have hu5 := up_mono (e := e5) hp5 (by omega) hp5M
    have hu6 := up_mono (e := e6) hp6 (by omega) hp6M
    have hU : (B * (M - 1) * (M + 1)) * sigma 1 (m ^ 2) ≤ (U4 * M * (M + 2)) * m ^ 2 := by
      calc (B * (M - 1) * (M + 1)) * sigma 1 (m ^ 2)
          = ((B * SA) * ((M - 1) * sigma 1 (p5 ^ (2 * e5)))) *
              ((M + 1) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ ((U4 * A) * (M * p5 ^ (2 * e5))) * ((M + 2) * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hU4 hu5) hu6
        _ = (U4 * M * (M + 2)) * m ^ 2 := by rw [hm2]; ring
    have hDm : B * (M - 1) * (M + 1) < m ^ 2 := by
      have h5le : M - 1 ≤ p5 ^ (2 * e5) :=
        le_trans (le_trans (Nat.sub_le M 1) hp5M) (Nat.le_self_pow (by omega) p5)
      have h6le : M + 1 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le hBA h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_upper27 hm0 heq hDm hU (by linarith only [hMub])
  have helim := of_allOdd 9 (p4 + 2) p5 hall (by omega)
    (lt_of_lt_of_le hp5_lt hMcov) (by omega) hp5_lt
  exact false_of_p5Elim hm0 hp5 hp6 hp6o h56 he5 he6 hge2_5 hge2_6 hBA hU4 hL4 hm2 hsig heq helim

private def p4Elim (U3 L3 p4 : ℕ) : Bool :=
  if hasSmallDiv p4 smallDivs then true
  else
    let s1 := p4 ^ 2 + p4 + 1
    let k1 := p4 ^ 2
    let s2 := p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1
    let k2 := p4 ^ 4
    let U4 := ubStep U3 p4 (p4 - 1)
    if expGe2Mod p4 then
      checkP5Range U4 (lbStep L3 s2 k2) p4
    else
      let L4 := lbStep L3 s1 k1
      if checkP5Range U4 L4 p4 then true
      else
        checkP5Range (ubStep U3 s1 k1) L4 p4 &&
        checkP5Range U4 (lbStep L3 s2 k2) p4

private lemma false_of_p4Elim {m A SA p4 p5 p6 e4 e5 e6 U3 L3 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h45 : p4 < p5) (h56 : p5 < p6) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU3 : B * SA ≤ U3 * A) (hL3 : L3 * A ≤ B * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hchk : p4Elim U3 L3 p4 = true) : False := by
  unfold p4Elim at hchk
  by_cases hdiv : hasSmallDiv p4 smallDivs = true
  · exact absurd hp4 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p4 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hBA4 : B < A * p4 ^ (2 * e4) :=
    lt_of_lt_of_le hBA (Nat.le_mul_of_pos_right A (pow_pos hp4.pos _))
  have hp4_sub_pos : 0 < p4 - 1 := by have := hp4.two_le; omega
  have hU4_gen := ubStep_spec hU3 (sigma_prime_pow_mul_sub_le p4 (2 * e4) hp4) hp4_sub_pos
  by_cases hmod : expGe2Mod p4 = true
  · rw [hmod] at hchk
    simp only [↓reduceIte] at hchk
    have he4_2 := hge2_4 hmod
    have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
    exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hge2_6
      hBA4 hU4_gen hL4_2 hm2 hsig heq hchk
  · have hmod' : expGe2Mod p4 = false := Bool.eq_false_iff.mpr hmod
    rw [hmod'] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have hL4_1 := lbStep_spec hL3 (prime_pow_sigma_lower2 hp4 he4) (pow_pos hp4.pos 2)
    by_cases hfast : checkP5Range (ubStep U3 p4 (p4 - 1))
        (lbStep L3 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = true
    · exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hge2_6
        hBA4 hU4_gen hL4_1 hm2 hsig heq hfast
    have hfast' : checkP5Range (ubStep U3 p4 (p4 - 1))
        (lbStep L3 (p4 ^ 2 + p4 + 1) (p4 ^ 2)) p4 = false := Bool.eq_false_iff.mpr hfast
    simp only [hfast', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases he4_1 : e4 = 1
    · have hU4_1 := ubStep_spec hU3 (prime_pow_sigma_ub1 hp4 he4_1) (pow_pos hp4.pos 2)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hge2_6
        hBA4 hU4_1 hL4_1 hm2 hsig heq hchk.1
    · have he4_2 : 2 ≤ e4 := by omega
      have hL4_2 := lbStep_spec hL3 (prime_pow_sigma_lower4 hp4 he4_2) (pow_pos hp4.pos 4)
      exact false_of_checkP5Range hm0 hp5 hp6 hp4o hp5o hp6o h45 h56 he5 he6 hge2_5 hge2_6
        hBA4 hU4_gen hL4_2 hm2 hsig heq hchk.2

private def checkP4Range (p3 M4 U3 L3 : ℕ) : Bool :=
  allOdd (p4Elim U3 L3) M4 7 (p3 + 2)

private lemma false_of_checkP4Range {m A SA p3 p4 p5 p6 e4 e5 e6 M4 U3 L3 : ℕ}
    (hm0 : m ≠ 0) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hp3o : p3 % 2 = 1) (hp4o : p4 % 2 = 1) (hp5o : p5 % 2 = 1) (hp6o : p6 % 2 = 1)
    (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (he4 : 1 ≤ e4) (he5 : 1 ≤ e5) (he6 : 1 ≤ e6)
    (hge2_4 : expGe2Mod p4 = true → 2 ≤ e4)
    (hge2_5 : expGe2Mod p5 = true → 2 ≤ e5)
    (hge2_6 : expGe2Mod p6 = true → 2 ≤ e6)
    (hBA : B < A)
    (hU3 : B * SA ≤ U3 * A) (hL3 : L3 * A ≤ B * SA)
    (hm2 : m ^ 2 = ((A * p4 ^ (2 * e4)) * p5 ^ (2 * e5)) * p6 ^ (2 * e6))
    (hsig : sigma 1 (m ^ 2) =
      ((SA * sigma 1 (p4 ^ (2 * e4))) * sigma 1 (p5 ^ (2 * e5))) * sigma 1 (p6 ^ (2 * e6)))
    (heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1)
    (hM4_ge : 2 ≤ M4) (hM4_cov : M4 ≤ p3 + 2 + 2 ^ 8)
    (hMub : 26 * U3 * M4 * (M4 + 2) * (M4 + 4) < 27 * B * (M4 - 1) * (M4 + 1) * (M4 + 3))
    (hchk : checkP4Range p3 M4 U3 L3 = true) : False := by
  have hp4_lt : p4 < M4 := by
    by_contra hge
    have hp4M : M4 ≤ p4 := by omega
    have hp5M : M4 + 2 ≤ p5 := by omega
    have hp6M : M4 + 4 ≤ p6 := by omega
    have hu4 := up_mono (e := e4) hp4 (by omega) hp4M
    have hu5 := up_mono (e := e5) hp5 (by omega) hp5M
    have hu6 := up_mono (e := e6) hp6 (by omega) hp6M
    have hU : (B * (M4 - 1) * (M4 + 1) * (M4 + 3)) * sigma 1 (m ^ 2) ≤
        (U3 * M4 * (M4 + 2) * (M4 + 4)) * m ^ 2 := by
      calc (B * (M4 - 1) * (M4 + 1) * (M4 + 3)) * sigma 1 (m ^ 2)
          = (((B * SA) * ((M4 - 1) * sigma 1 (p4 ^ (2 * e4)))) *
              ((M4 + 1) * sigma 1 (p5 ^ (2 * e5)))) *
              ((M4 + 3) * sigma 1 (p6 ^ (2 * e6))) := by rw [hsig]; ring
        _ ≤ (((U3 * A) * (M4 * p4 ^ (2 * e4))) * ((M4 + 2) * p5 ^ (2 * e5))) *
              ((M4 + 4) * p6 ^ (2 * e6)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hU3 hu4) hu5) hu6
        _ = (U3 * M4 * (M4 + 2) * (M4 + 4)) * m ^ 2 := by rw [hm2]; ring
    have hDm : B * (M4 - 1) * (M4 + 1) * (M4 + 3) < m ^ 2 := by
      have h4le : M4 - 1 ≤ p4 ^ (2 * e4) :=
        le_trans (le_trans (Nat.sub_le M4 1) hp4M) (Nat.le_self_pow (by omega) p4)
      have h5le : M4 + 1 ≤ p5 ^ (2 * e5) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p5)
      have h6le : M4 + 3 ≤ p6 ^ (2 * e6) :=
        le_trans (by omega) (Nat.le_self_pow (by omega) p6)
      rw [hm2]
      exact Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le hBA h4le (pow_pos hp4.pos _))
          h5le (pow_pos hp5.pos _))
        h6le (pow_pos hp6.pos _)
    exact elim_upper27 hm0 heq hDm hU (by linarith only [hMub])
  have helim := of_allOdd 7 (p3 + 2) p4 hchk (by omega) (lt_of_lt_of_le hp4_lt hM4_cov)
    (by omega) hp4_lt
  exact false_of_p4Elim hm0 hp4 hp5 hp6 hp4o hp5o hp6o h45 h56 he4 he5 he6
    hge2_4 hge2_5 hge2_6 hBA hU3 hL3 hm2 hsig heq helim

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = ((((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = ((((sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2))) * sigma 1 (p3 ^ (2 * m.factorization p3))) *
      sigma 1 (p4 ^ (2 * m.factorization p4))) * sigma 1 (p5 ^ (2 * m.factorization p5))) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = ((((p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2)) *
      p3 ^ (2 * m.factorization p3)) * p4 ^ (2 * m.factorization p4)) *
      p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45
  have h16 := h15.trans h56; have h24 := h23.trans h34; have h25 := h24.trans h45
  have h26 := h25.trans h56; have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma omega6_decompose {m : ℕ} (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma h_chk_151 : checkP4Range 151 247 1025948317600 1025948317429 = true := by decide +kernel
private lemma h_chk_157 : checkP4Range 157 241 1025686996072 1025686995903 = true := by decide +kernel
private lemma h_chk_163 : checkP4Range 163 237 1025445031695 1025445031528 = true := by decide +kernel

private lemma p3_cases {p : ℕ} (hp : p.Prime) (hlo : 151 ≤ p) (hhi : p ≤ 163) :
    p = 151 ∨ p = 157 ∨ p = 163 := by
  interval_cases p <;> first | (simp; done) | exact absurd hp (by norm_num)

theorem omaChildProof2 :
    OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro m hodd hc6 hge1 h1d_h hge2 h2d_h hge3 hle3 hm3 hm7 _h841 _h6889 _hs_e
    _hs3 _hs5 _hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq_raw
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := by omega
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have heq : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, h27m, hsig_ge] at heq_raw ⊢
    linarith only [heq_raw]
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hc6
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp4_o := hodd_p hp4 h4d
  have hp5_o := hodd_p hp5 h5d
  have hp6_o := hodd_p hp6 h6d
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 103 := by
    have hm1' := hmem_p (by norm_num) h1d_h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1'
    have hle : p1 ≤ 103 := by
      rcases hm1' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge1 p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 109 := by
    have hlo : 109 ≤ p2 := hge2 p2 hp2 h2d h12
    have hm2' := hmem_p (by norm_num) h2d_h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
    have hhi : p2 ≤ 109 := by
      rcases hm2' with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hhi hlo
  subst hp2_eq
  have hp3_lo : 151 ≤ p3 := hge3 p3 hp3 h3d h23
  have hp3_hi : p3 ≤ 163 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle3
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, h23, hgtq, hqhi, h34, h45, h56]
  have hp3_cases : p3 = 151 ∨ p3 = 157 ∨ p3 = 163 := p3_cases hp3 hp3_lo hp3_hi
  obtain ⟨hm2, hsig⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he_ge1 : ∀ {p : ℕ}, p.Prime → p ∣ m → 1 ≤ m.factorization p := fun hp hd =>
    (hp.dvd_iff_one_le_factorization hm0).mp hd
  have he4_1 := he_ge1 hp4 h4d
  have he5_1 := he_ge1 hp5 h5d
  have he6_1 := he_ge1 hp6 h6d
  have he1_2 : 2 ≤ m.factorization 103 :=
    (hp1.pow_dvd_iff_le_factorization hm0).mp (hm3 103 hp1 h1d (by decide))
  have he2_2 : 2 ≤ m.factorization 109 :=
    (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 109 hp2 h2d (by decide))
  have hge2_p : ∀ {p : ℕ}, p.Prime → p ∣ m → expGe2Mod p = true → 2 ≤ m.factorization p := by
    intro p hp hd hmod
    simp only [expGe2Mod, Bool.or_eq_true, beq_iff_eq] at hmod
    have hsq : p ^ 2 ∣ m := by
      rcases hmod with (h3 | h72) | h74
      · exact hm3 p hp hd h3
      · exact hm7 p hp hd (Or.inl h72)
      · exact hm7 p hp hd (Or.inr h74)
    exact (hp.pow_dvd_iff_le_factorization hm0).mp hsq
  have hge2_4 := hge2_p hp4 h4d
  have hge2_5 := hge2_p hp5 h5d
  have hge2_6 := hge2_p hp6 h6d
  have h0 : B * 1 ≤ B * 1 := le_rfl
  have hU1 := ubStep_spec h0 (sigma_prime_pow_mul_sub_le 103 (2 * m.factorization 103) hp1) (by decide)
  have hL1 := lbStep_spec h0 (prime_pow_sigma_lower4 hp1 he1_2) (by decide)
  have hU1_eq : ubStep B 103 (103 - 1) = 1009803921569 := by decide
  have hL1_eq : lbStep B (103 ^ 4 + 103 ^ 3 + 103 ^ 2 + 103 + 1) (103 ^ 4) = 1009803921481 := by decide
  rw [hU1_eq] at hU1; rw [hL1_eq] at hL1
  have hU2 := ubStep_spec hU1 (sigma_prime_pow_mul_sub_le 109 (2 * m.factorization 109) hp2) (by decide)
  have hL2 := lbStep_spec hL1 (prime_pow_sigma_lower4 hp2 he2_2) (by decide)
  have hU2_eq : ubStep 1009803921569 109 (109 - 1) = 1019153957880 := by decide
  have hL2_eq : lbStep 1009803921481 (109 ^ 4 + 109 ^ 3 + 109 ^ 2 + 109 + 1) (109 ^ 4) = 1019153957724 := by decide
  rw [hU2_eq] at hU2; rw [hL2_eq] at hL2
  set A0 := (103 ^ (2 * m.factorization 103) * 109 ^ (2 * m.factorization 109)) *
    p3 ^ (2 * m.factorization p3)
  set SA0 := (sigma 1 (103 ^ (2 * m.factorization 103)) *
    sigma 1 (109 ^ (2 * m.factorization 109))) * sigma 1 (p3 ^ (2 * m.factorization p3))
  have hBA0 : B < A0 := by
    have h1 : 103 ^ 4 ≤ 103 ^ (2 * m.factorization 103) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 109 ^ 4 ≤ 109 ^ (2 * m.factorization 109) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 1 ≤ p3 ^ (2 * m.factorization p3) := Nat.one_le_pow _ _ hp3.pos
    have hprod : (103 ^ 4 * 109 ^ 4) * 1 ≤ A0 :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hB_lt : B < (103 ^ 4 * 109 ^ 4) * 1 := by norm_num
    exact lt_of_lt_of_le hB_lt hprod
  rcases hp3_cases with rfl | rfl | rfl
  · have he3_2 : 2 ≤ m.factorization 151 := hge2_p hp3 h3d (by decide)
    have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 151 (2 * m.factorization 151) hp3) (by decide)
    have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
    have hU3_eq : ubStep 1019153957880 151 (151 - 1) = 1025948317600 := by decide
    have hL3_eq : lbStep 1019153957724 (151 ^ 4 + 151 ^ 3 + 151 ^ 2 + 151 + 1) (151 ^ 4) = 1025948317429 := by decide
    rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
    exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
      he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
      (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
      hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_151
  · have he3_2 : 2 ≤ m.factorization 157 := hge2_p hp3 h3d (by decide)
    have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 157 (2 * m.factorization 157) hp3) (by decide)
    have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
    have hU3_eq : ubStep 1019153957880 157 (157 - 1) = 1025686996072 := by decide
    have hL3_eq : lbStep 1019153957724 (157 ^ 4 + 157 ^ 3 + 157 ^ 2 + 157 + 1) (157 ^ 4) = 1025686995903 := by decide
    rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
    exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
      he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
      (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
      hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_157
  · have he3_2 : 2 ≤ m.factorization 163 := hge2_p hp3 h3d (by decide)
    have hU3 := ubStep_spec hU2 (sigma_prime_pow_mul_sub_le 163 (2 * m.factorization 163) hp3) (by decide)
    have hL3 := lbStep_spec hL2 (prime_pow_sigma_lower4 hp3 he3_2) (by decide)
    have hU3_eq : ubStep 1019153957880 163 (163 - 1) = 1025445031695 := by decide
    have hL3_eq : lbStep 1019153957724 (163 ^ 4 + 163 ^ 3 + 163 ^ 2 + 163 + 1) (163 ^ 4) = 1025445031528 := by decide
    rw [hU3_eq] at hU3; rw [hL3_eq] at hL3
    exact false_of_checkP4Range hm0 hp4 hp5 hp6 (by decide) hp4_o hp5_o hp6_o h34 h45 h56
      he4_1 he5_1 he6_1 hge2_4 hge2_5 hge2_6 hBA0
      (by simpa [A0, SA0, one_mul] using hU3) (by simpa [A0, SA0, one_mul] using hL3)
      hm2 hsig heq (by decide) (by decide) (by norm_num) h_chk_163

end OmaMo235576Part2

end

section
namespace OmaMo235576Part3

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H2.R1.H4` (`ω(m) = 6, p1 = 103, p2 = 109, 167 ≤ p3 ≤ 197`)

Eliminates `p1 = 103, p2 = 109, 167 ≤ p3 ≤ 197` in `ω(m) = 6` completely.
-/

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma elim_upper_m6 {m p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4) (hq5 : 1 < q5) (hq6 : 1 < q6)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4) (hle5 : q5 ≤ p5) (hle6 : q6 ≤ p6)
    (hrat : 26 * (q1 * q2 * q3 * q4 * q5 * q6) <
      27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 := hm_ge hp4 (by rw [hpf]; simp)
  have he5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 := hm_ge hp6 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := m.factorization p5) hp5 hq5 hle5
  have hu6 := up_mono (e := m.factorization p6) hp6 hq6 hle6
  have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma omega6_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma zmul_step {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = (((((a * b) % q : ℕ) : ZMod q))) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

private lemma dvd_sigma_of_factorization_eq {m p q k : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hfa : m.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (m ^ 2) := by
  let r := m / p ^ k
  have hmr : m = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hm0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hmsq : m ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hmr]; ring
  rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma sigma_p2e_lower {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_mono {p e N : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpN : p ≤ N) :
    (N ^ 2 + N + 1) * p ^ (2 * e) ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hpow : (1 + p + p ^ 2) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    simpa [Nat.zero_add, pow_zero, pow_one, add_assoc] using h
  have hineq : (N ^ 2 + N + 1) * p ^ 2 ≤ N ^ 2 * (1 + p + p ^ 2) := by
    have a1 : N * p ^ 2 ≤ N ^ 2 * p := by
      calc N * p ^ 2 = (N * p) * p := by ring
        _ ≤ (N * N) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left N hpN)
        _ = N ^ 2 * p := by ring
    have a2 : p ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hpN 2
    linarith only [a1, a2]
  have hmul : (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2 ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2
        = ((N ^ 2 + N + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (N ^ 2 * (1 + p + p ^ 2)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hineq
      _ = N ^ 2 * ((1 + p + p ^ 2) * p ^ (2 * e)) := by ring
      _ ≤ N ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hpow
      _ = N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
    zify [h27m] at h27 ⊢; linarith only [h27]
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma close_lo_m6 {m p1 p2 p3 p4 p5 p6 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 n6 d6 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5) (hd6 : 0 < d6)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hl6 : n6 * p6 ^ (2 * m.factorization p6) ≤ d6 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (hrat : 27 * (d1 * d2 * d3 * d4 * d5 * d6) ≤ 26 * (n1 * n2 * n3 * n4 * n5 * n6)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
  rw [← hmsq, ← hs0] at hL
  have hD : 0 < d1 * d2 * d3 * d4 * d5 * d6 := by positivity
  exact elim_lower27 hD heq hm0 hL hrat

private lemma close_mono6_u {m p1 p2 p3 p4 p5 p6 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 un1 ud1 un2 ud2 un3 ud3 un4 ud4 un5 ud5 : ℕ}
    (Nlo Mup : ℕ) (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1) ∧ ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2) ∧ ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3) ∧ ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hu4 : ud4 * sigma 1 (p4 ^ (2 * m.factorization p4)) ≤ un4 * p4 ^ (2 * m.factorization p4) ∧ ud4 ≤ p4 ^ (2 * m.factorization p4))
    (hu5 : ud5 * sigma 1 (p5 ^ (2 * m.factorization p5)) ≤ un5 * p5 ^ (2 * m.factorization p5) ∧ ud5 ≤ p5 ^ (2 * m.factorization p5))
    (hsplit : p6 ≤ Nlo ∨ Mup ≤ p6)
    (hrat_lo : 27 * (d1 * d2 * d3 * d4 * d5 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * n4 * n5 * (Nlo ^ 2 + Nlo + 1)))
    (hrat_up : 26 * (un1 * un2 * un3 * un4 * un5 * Mup) < 27 * (ud1 * ud2 * ud3 * ud4 * ud5 * (Mup - 1))) : False := by
  have he6 : 1 ≤ m.factorization p6 :=
    (hp6.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  rcases hsplit with hlo | hup
  · have hl6 := lo_mono (N := Nlo) hp6 he6 hlo
    have hN0 : 0 < Nlo := lt_of_lt_of_le hp6.pos hlo
    have hd6 : 0 < Nlo ^ 2 := by positivity
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      hd1 hd2 hd3 hd4 hd5 hd6 hl1 hl2 hl3 hl4 hl5 hl6 hrat_lo
  · obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
    have hu6 := up_mono (e := m.factorization p6) hp6 hM1 hup
    have hU := up_step (up_step (up_step (up_step (up_step hu1.1 hu2.1) hu3.1) hu4.1) hu5.1) hu6
    rw [← hmsq, ← hs0] at hU
    have h6p : Mup - 1 < p6 ^ (2 * m.factorization p6) :=
      lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
        (le_trans hup (Nat.le_self_pow (by linarith only [he6]) p6))
    have h15 : ud1 * ud2 * ud3 * ud4 * ud5 ≤
        p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu1.2 hu2.2) hu3.2) hu4.2) hu5.2
    have _ := hp1.pos; have _ := hp2.pos; have _ := hp3.pos; have _ := hp4.pos; have _ := hp5.pos
    have hpos : 0 < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5) := by positivity
    have hDm : ud1 * ud2 * ud3 * ud4 * ud5 * (Mup - 1) < m ^ 2 := by
      rw [hmsq]
      calc ud1 * ud2 * ud3 * ud4 * ud5 * (Mup - 1)
          ≤ (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
             p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
             p5 ^ (2 * m.factorization p5)) * (Mup - 1) := Nat.mul_le_mul_right _ h15
        _ < (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
             p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
             p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) := Nat.mul_lt_mul_of_pos_left h6p hpos
    exact elim_upper27 heq hm0 hDm hU hrat_up

private lemma triv_lo {m p : ℕ} (hp : p.Prime) :
    1 * p ^ (2 * m.factorization p) ≤ 1 * sigma 1 (p ^ (2 * m.factorization p)) := by
  simp only [one_mul]
  exact self_le_sigma_one (pow_ne_zero _ hp.ne_zero)

private lemma up_std {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p - 1) * sigma 1 (p ^ (2 * m.factorization p)) ≤ p * p ^ (2 * m.factorization p) ∧
    (p - 1) ≤ p ^ (2 * m.factorization p) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  refine ⟨sigma_p2e_upper hp, le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by linarith only [he1]) p)⟩

private lemma up_eq {m p e num : ℕ} (ha : m.factorization p = e)
    (hsig : sigma 1 (p ^ (2 * e)) = num) :
    (p ^ (2 * e)) * sigma 1 (p ^ (2 * m.factorization p)) ≤ num * p ^ (2 * m.factorization p) ∧
    (p ^ (2 * e)) ≤ p ^ (2 * m.factorization p) := by
  rw [ha, hsig]; exact ⟨by ring_nf; exact le_rfl, le_rfl⟩

private lemma close_up6 {m p1 p2 p3 p4 p5 p6 un1 ud1 un2 ud2 un3 ud3 un4 ud4 un5 ud5 un6 ud6 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1) ∧ ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2) ∧ ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3) ∧ ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hu4 : ud4 * sigma 1 (p4 ^ (2 * m.factorization p4)) ≤ un4 * p4 ^ (2 * m.factorization p4) ∧ ud4 ≤ p4 ^ (2 * m.factorization p4))
    (hu5 : ud5 * sigma 1 (p5 ^ (2 * m.factorization p5)) ≤ un5 * p5 ^ (2 * m.factorization p5) ∧ ud5 ≤ p5 ^ (2 * m.factorization p5))
    (hu6 : ud6 * sigma 1 (p6 ^ (2 * m.factorization p6)) ≤ un6 * p6 ^ (2 * m.factorization p6) ∧ ud6 ≤ p6 ^ (2 * m.factorization p6))
    (hrat : 26 * (un1 * un2 * un3 * un4 * un5 * un6) + 1 < 27 * (ud1 * ud2 * ud3 * ud4 * ud5 * ud6)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hU := up_step (up_step (up_step (up_step (up_step hu1.1 hu2.1) hu3.1) hu4.1) hu5.1) hu6.1
  rw [← hmsq, ← hs0] at hU
  have hD : ud1 * ud2 * ud3 * ud4 * ud5 * ud6 ≤ m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu1.2 hu2.2) hu3.2) hu4.2) hu5.2) hu6.2
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  set ud_n : ℕ := ud1 * ud2 * ud3 * ud4 * ud5 * ud6
  set un_n : ℕ := un1 * un2 * un3 * un4 * un5 * un6
  set ud : ℤ := (ud_n : ℤ)
  set un : ℤ := (un_n : ℤ)
  set M : ℤ := (m ^ 2 : ℤ)
  set S : ℤ := (sigma 1 (m ^ 2) : ℤ)
  have hU_z : ud * S ≤ un * M := by dsimp only [ud, un, M, S]; exact_mod_cast hU
  have hD_z : ud ≤ M := by dsimp only [ud, M]; exact_mod_cast hD
  have hm1_z : (1 : ℤ) ≤ M := by dsimp only [M]; exact_mod_cast hm1
  have hrat_z : 26 * un + 2 ≤ 27 * ud := by
    dsimp only [ud, un]; exact_mod_cast (Nat.succ_le_of_lt hrat)
  have heq_z : 26 * (S - M) = M - 1 := by zify [hm1, hsig_ge] at heq; exact heq
  have h_a : ud * (27 * M - 1) ≤ (26 * un) * M := by
    have h26 : 26 * (ud * S) ≤ 26 * (un * M) := by linarith only [hU_z]
    have h26s : 26 * S = 27 * M - 1 := by linarith only [heq_z]
    calc ud * (27 * M - 1) = ud * (26 * S) := by rw [h26s]
      _ = 26 * (ud * S) := by ring
      _ ≤ 26 * (un * M) := h26
      _ = (26 * un) * M := by ring
  have h_b : (26 * un + 2) * M ≤ (27 * ud) * M :=
    Int.mul_le_mul_of_nonneg_right hrat_z (by linarith only [hm1_z])
  have h_a2 : 27 * (ud * M) - ud ≤ (26 * un) * M := by
    linarith only [h_a, show ud * (27 * M - 1) = 27 * (ud * M) - ud by ring]
  have h_b2 : (26 * un) * M + 2 * M ≤ 27 * (ud * M) := by
    linarith only [h_b, show (26 * un + 2) * M = (26 * un) * M + 2 * M by ring,
      show (27 * ud) * M = 27 * (ud * M) by ring]
  linarith only [h_a2, h_b2, hD_z, hm1_z]

private lemma euler_bad_79 : (3 : ZMod 79) ^ ((79 - 1) / 2) ≠ 1 := by
  have : NeZero 79 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 79) ^ 2 = (9 : ZMod 79) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 79 = 9)
  have p_4 : (3 : ZMod 79) ^ 4 = (2 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 4 = (3 : ZMod 79) ^ 2 * (3 : ZMod 79) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 79 = 2)
  have p_8 : (3 : ZMod 79) ^ 8 = (4 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 8 = (3 : ZMod 79) ^ 4 * (3 : ZMod 79) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (2 * 2) % 79 = 4)
  have p_16 : (3 : ZMod 79) ^ 16 = (16 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 16 = (3 : ZMod 79) ^ 8 * (3 : ZMod 79) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (4 * 4) % 79 = 16)
  have p_32 : (3 : ZMod 79) ^ 32 = (19 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 32 = (3 : ZMod 79) ^ 16 * (3 : ZMod 79) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (16 * 16) % 79 = 19)
  have hval : (3 : ZMod 79) ^ ((79 - 1) / 2) = (78 : ZMod 79) := by
    have hexp : (79 - 1) / 2 = 1 + 2 + 4 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 79) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [show (3 : ZMod 79) * (9 : ZMod 79) = (27 : ZMod 79) from zmul_step (by norm_num : (3 * 9) % 79 = 27)]
    rw [show (27 : ZMod 79) * (2 : ZMod 79) = (54 : ZMod 79) from zmul_step (by norm_num : (27 * 2) % 79 = 54)]
    exact zmul_step (by norm_num : (54 * 19) % 79 = 78)
  intro h; rw [hval] at h
  change ((78 : ℕ) : ZMod 79) = ((1 : ℕ) : ZMod 79) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_113 : (3 : ZMod 113) ^ ((113 - 1) / 2) ≠ 1 := by
  have : NeZero 113 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 113) ^ 2 = (9 : ZMod 113) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 113 = 9)
  have p_4 : (3 : ZMod 113) ^ 4 = (81 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 4 = (3 : ZMod 113) ^ 2 * (3 : ZMod 113) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 113 = 81)
  have p_8 : (3 : ZMod 113) ^ 8 = (7 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 8 = (3 : ZMod 113) ^ 4 * (3 : ZMod 113) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 113 = 7)
  have p_16 : (3 : ZMod 113) ^ 16 = (49 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 16 = (3 : ZMod 113) ^ 8 * (3 : ZMod 113) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (7 * 7) % 113 = 49)
  have p_32 : (3 : ZMod 113) ^ 32 = (28 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 32 = (3 : ZMod 113) ^ 16 * (3 : ZMod 113) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (49 * 49) % 113 = 28)
  have hval : (3 : ZMod 113) ^ ((113 - 1) / 2) = (112 : ZMod 113) := by
    have hexp : (113 - 1) / 2 = 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 113) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (7 : ZMod 113) * (49 : ZMod 113) = (4 : ZMod 113) from zmul_step (by norm_num : (7 * 49) % 113 = 4)]
    exact zmul_step (by norm_num : (4 * 28) % 113 = 112)
  intro h; rw [hval] at h
  change ((112 : ℕ) : ZMod 113) = ((1 : ℕ) : ZMod 113) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_127 : (3 : ZMod 127) ^ ((127 - 1) / 2) ≠ 1 := by
  have : NeZero 127 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 127) ^ 2 = (9 : ZMod 127) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 127 = 9)
  have p_4 : (3 : ZMod 127) ^ 4 = (81 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 4 = (3 : ZMod 127) ^ 2 * (3 : ZMod 127) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 127 = 81)
  have p_8 : (3 : ZMod 127) ^ 8 = (84 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 8 = (3 : ZMod 127) ^ 4 * (3 : ZMod 127) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 127 = 84)
  have p_16 : (3 : ZMod 127) ^ 16 = (71 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 16 = (3 : ZMod 127) ^ 8 * (3 : ZMod 127) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (84 * 84) % 127 = 71)
  have p_32 : (3 : ZMod 127) ^ 32 = (88 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 32 = (3 : ZMod 127) ^ 16 * (3 : ZMod 127) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (71 * 71) % 127 = 88)
  have hval : (3 : ZMod 127) ^ ((127 - 1) / 2) = (126 : ZMod 127) := by
    have hexp : (127 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 127) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (3 : ZMod 127) * (9 : ZMod 127) = (27 : ZMod 127) from zmul_step (by norm_num : (3 * 9) % 127 = 27)]
    rw [show (27 : ZMod 127) * (81 : ZMod 127) = (28 : ZMod 127) from zmul_step (by norm_num : (27 * 81) % 127 = 28)]
    rw [show (28 : ZMod 127) * (84 : ZMod 127) = (66 : ZMod 127) from zmul_step (by norm_num : (28 * 84) % 127 = 66)]
    rw [show (66 : ZMod 127) * (71 : ZMod 127) = (114 : ZMod 127) from zmul_step (by norm_num : (66 * 71) % 127 = 114)]
    exact zmul_step (by norm_num : (114 * 88) % 127 = 126)
  intro h; rw [hval] at h
  change ((126 : ℕ) : ZMod 127) = ((1 : ℕ) : ZMod 127) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_151 : (3 : ZMod 151) ^ ((151 - 1) / 2) ≠ 1 := by
  have : NeZero 151 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 151) ^ 2 = (9 : ZMod 151) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 151 = 9)
  have p_4 : (3 : ZMod 151) ^ 4 = (81 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 4 = (3 : ZMod 151) ^ 2 * (3 : ZMod 151) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 151 = 81)
  have p_8 : (3 : ZMod 151) ^ 8 = (68 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 8 = (3 : ZMod 151) ^ 4 * (3 : ZMod 151) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 151 = 68)
  have p_16 : (3 : ZMod 151) ^ 16 = (94 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 16 = (3 : ZMod 151) ^ 8 * (3 : ZMod 151) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (68 * 68) % 151 = 94)
  have p_32 : (3 : ZMod 151) ^ 32 = (78 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 32 = (3 : ZMod 151) ^ 16 * (3 : ZMod 151) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (94 * 94) % 151 = 78)
  have p_64 : (3 : ZMod 151) ^ 64 = (44 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 64 = (3 : ZMod 151) ^ 32 * (3 : ZMod 151) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (78 * 78) % 151 = 44)
  have hval : (3 : ZMod 151) ^ ((151 - 1) / 2) = (150 : ZMod 151) := by
    have hexp : (151 - 1) / 2 = 1 + 2 + 8 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 151) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_64]
    rw [show (3 : ZMod 151) * (9 : ZMod 151) = (27 : ZMod 151) from zmul_step (by norm_num : (3 * 9) % 151 = 27)]
    rw [show (27 : ZMod 151) * (68 : ZMod 151) = (24 : ZMod 151) from zmul_step (by norm_num : (27 * 68) % 151 = 24)]
    exact zmul_step (by norm_num : (24 * 44) % 151 = 150)
  intro h; rw [hval] at h
  change ((150 : ℕ) : ZMod 151) = ((1 : ℕ) : ZMod 151) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_197 : (3 : ZMod 197) ^ ((197 - 1) / 2) ≠ 1 := by
  have : NeZero 197 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 197) ^ 2 = (9 : ZMod 197) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 197 = 9)
  have p_4 : (3 : ZMod 197) ^ 4 = (81 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 4 = (3 : ZMod 197) ^ 2 * (3 : ZMod 197) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 197 = 81)
  have p_8 : (3 : ZMod 197) ^ 8 = (60 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 8 = (3 : ZMod 197) ^ 4 * (3 : ZMod 197) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 197 = 60)
  have p_16 : (3 : ZMod 197) ^ 16 = (54 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 16 = (3 : ZMod 197) ^ 8 * (3 : ZMod 197) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (60 * 60) % 197 = 54)
  have p_32 : (3 : ZMod 197) ^ 32 = (158 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 32 = (3 : ZMod 197) ^ 16 * (3 : ZMod 197) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (54 * 54) % 197 = 158)
  have p_64 : (3 : ZMod 197) ^ 64 = (142 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 64 = (3 : ZMod 197) ^ 32 * (3 : ZMod 197) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (158 * 158) % 197 = 142)
  have hval : (3 : ZMod 197) ^ ((197 - 1) / 2) = (196 : ZMod 197) := by
    have hexp : (197 - 1) / 2 = 2 + 32 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 197) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_32]
    rw [p_64]
    rw [show (9 : ZMod 197) * (158 : ZMod 197) = (43 : ZMod 197) from zmul_step (by norm_num : (9 * 158) % 197 = 43)]
    exact zmul_step (by norm_num : (43 * 142) % 197 = 196)
  intro h; rw [hval] at h
  change ((196 : ℕ) : ZMod 197) = ((1 : ℕ) : ZMod 197) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private abbrev HBads (m : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (m ^ 2) ∧ ¬ 5 ∣ sigma 1 (m ^ 2) ∧ ¬ 7 ∣ sigma 1 (m ^ 2) ∧ ¬ 17 ∣ sigma 1 (m ^ 2) ∧ ¬ 19 ∣ sigma 1 (m ^ 2) ∧ ¬ 29 ∣ sigma 1 (m ^ 2) ∧ ¬ 31 ∣ sigma 1 (m ^ 2) ∧ ¬ 41 ∣ sigma 1 (m ^ 2) ∧ ¬ 43 ∣ sigma 1 (m ^ 2) ∧ ¬ 53 ∣ sigma 1 (m ^ 2) ∧ ¬ 67 ∣ sigma 1 (m ^ 2)

private structure Ctx (m : ℕ) : Prop where
  hm0 : m ≠ 0
  hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m
  hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m
  heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1
  hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)
  hb : HBads m

private lemma g1 {m p : ℕ} (hx : Ctx m) (hd : p ∣ m) (hp : p.Prime) : 1 ≤ m.factorization p :=
  (hp.dvd_iff_one_le_factorization hx.hm0).mp hd
private lemma g3 {m p : ℕ} (hx : Ctx m) (hd : p ∣ m) (hp : p.Prime) (h : p % 3 = 1) : 2 ≤ m.factorization p :=
  (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm3 p hp hd h)
private lemma g7 {m p : ℕ} (hx : Ctx m) (hd : p ∣ m) (hp : p.Prime) (h : p % 7 = 2 ∨ p % 7 = 4) : 2 ≤ m.factorization p :=
  (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm7 p hp hd h)

private lemma sb {m p k q : ℕ} (hx : Ctx m) (hp : p.Prime) (hk : k ≤ m.factorization p)
    (hq : ¬ q ∣ sigma 1 (m ^ 2)) (hd : q ∣ sigma 1 (p ^ (2 * k))) : k + 1 ≤ m.factorization p := by
  by_contra hlt
  exact hq (dvd_sigma_of_factorization_eq hx.hm0 hp (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hk) hd)

private lemma se {m p k q : ℕ} (hx : Ctx m) (hp : p.Prime) (hk : k ≤ m.factorization p)
    (hq : q.Prime) (hq3 : 3 < q) (heb : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) (hd : q ∣ sigma 1 (p ^ (2 * k))) :
    k + 1 ≤ m.factorization p :=
  sb hx hp hk (hx.hs_e q hq hq3 heb) hd

private lemma gp_167_173 {q : ℕ} (hq : q.Prime) : q ≤ 167 ∨ 173 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_173_179 {q : ℕ} (hq : q.Prime) : q ≤ 173 ∨ 179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_179_181 {q : ℕ} (hq : q.Prime) : q ≤ 179 ∨ 181 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_181_191 {q : ℕ} (hq : q.Prime) : q ≤ 181 ∨ 191 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_191_193 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ 193 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_193_197 {q : ℕ} (hq : q.Prime) : q ≤ 193 ∨ 197 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_197_199 {q : ℕ} (hq : q.Prime) : q ≤ 197 ∨ 199 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_223_227 {q : ℕ} (hq : q.Prime) : q ≤ 223 ∨ 227 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_227_229 {q : ℕ} (hq : q.Prime) : q ≤ 227 ∨ 229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_229_233 {q : ℕ} (hq : q.Prime) : q ≤ 229 ∨ 233 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_239_241 {q : ℕ} (hq : q.Prime) : q ≤ 239 ∨ 241 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_241_251 {q : ℕ} (hq : q.Prime) : q ≤ 241 ∨ 251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_263_269 {q : ℕ} (hq : q.Prime) : q ≤ 263 ∨ 269 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_269_271 {q : ℕ} (hq : q.Prime) : q ≤ 269 ∨ 271 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_271_277 {q : ℕ} (hq : q.Prime) : q ≤ 271 ∨ 277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_277_281 {q : ℕ} (hq : q.Prime) : q ≤ 277 ∨ 281 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_281_283 {q : ℕ} (hq : q.Prime) : q ≤ 281 ∨ 283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_293_307 {q : ℕ} (hq : q.Prime) : q ≤ 293 ∨ 307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_307_311 {q : ℕ} (hq : q.Prime) : q ≤ 307 ∨ 311 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_311_313 {q : ℕ} (hq : q.Prime) : q ≤ 311 ∨ 313 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_313_317 {q : ℕ} (hq : q.Prime) : q ≤ 313 ∨ 317 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_317_331 {q : ℕ} (hq : q.Prime) : q ≤ 317 ∨ 331 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_331_337 {q : ℕ} (hq : q.Prime) : q ≤ 331 ∨ 337 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_337_347 {q : ℕ} (hq : q.Prime) : q ≤ 337 ∨ 347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_347_349 {q : ℕ} (hq : q.Prime) : q ≤ 347 ∨ 349 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_349_353 {q : ℕ} (hq : q.Prime) : q ≤ 349 ∨ 353 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_353_359 {q : ℕ} (hq : q.Prime) : q ≤ 353 ∨ 359 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_359_367 {q : ℕ} (hq : q.Prime) : q ≤ 359 ∨ 367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_367_373 {q : ℕ} (hq : q.Prime) : q ≤ 367 ∨ 373 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_373_379 {q : ℕ} (hq : q.Prime) : q ≤ 373 ∨ 379 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_379_383 {q : ℕ} (hq : q.Prime) : q ≤ 379 ∨ 383 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_383_389 {q : ℕ} (hq : q.Prime) : q ≤ 383 ∨ 389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_389_397 {q : ℕ} (hq : q.Prime) : q ≤ 389 ∨ 397 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_401_409 {q : ℕ} (hq : q.Prime) : q ≤ 401 ∨ 409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_409_419 {q : ℕ} (hq : q.Prime) : q ≤ 409 ∨ 419 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_421_431 {q : ℕ} (hq : q.Prime) : q ≤ 421 ∨ 431 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_431_433 {q : ℕ} (hq : q.Prime) : q ≤ 431 ∨ 433 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_439_443 {q : ℕ} (hq : q.Prime) : q ≤ 439 ∨ 443 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_443_449 {q : ℕ} (hq : q.Prime) : q ≤ 443 ∨ 449 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_449_457 {q : ℕ} (hq : q.Prime) : q ≤ 449 ∨ 457 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_457_461 {q : ℕ} (hq : q.Prime) : q ≤ 457 ∨ 461 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_467_479 {q : ℕ} (hq : q.Prime) : q ≤ 467 ∨ 479 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_479_487 {q : ℕ} (hq : q.Prime) : q ≤ 479 ∨ 487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_491_499 {q : ℕ} (hq : q.Prime) : q ≤ 491 ∨ 499 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_503_509 {q : ℕ} (hq : q.Prime) : q ≤ 503 ∨ 509 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_509_521 {q : ℕ} (hq : q.Prime) : q ≤ 509 ∨ 521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_523_541 {q : ℕ} (hq : q.Prime) : q ≤ 523 ∨ 541 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_547_557 {q : ℕ} (hq : q.Prime) : q ≤ 547 ∨ 557 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_563_569 {q : ℕ} (hq : q.Prime) : q ≤ 563 ∨ 569 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_577_587 {q : ℕ} (hq : q.Prime) : q ≤ 577 ∨ 587 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_617_619 {q : ℕ} (hq : q.Prime) : q ≤ 617 ∨ 619 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_701_709 {q : ℕ} (hq : q.Prime) : q ≤ 701 ∨ 709 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_733_739 {q : ℕ} (hq : q.Prime) : q ≤ 733 ∨ 739 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma sp_1 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 1)) = (p^2+p+1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_2 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 2)) = (p^4+p^3+p^2+p+1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_3 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 3)) = (p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_4 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 4)) = (p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_5 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 5)) = (p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_6 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 6)) = (p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_7 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 7)) = (p^14 + p^13 + p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma lo_of_ge_1 {m p : ℕ} (hp : p.Prime) (he : 1 ≤ m.factorization p) :
    (p^2+p+1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_2 {m p : ℕ} (hp : p.Prime) (he : 2 ≤ m.factorization p) :
    (p^4+p^3+p^2+p+1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_3 {m p : ℕ} (hp : p.Prime) (he : 3 ≤ m.factorization p) :
    (p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 6 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_5 {m p : ℕ} (hp : p.Prime) (he : 5 ≤ m.factorization p) :
    (p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 10 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_8 {m p : ℕ} (hp : p.Prime) (he : 8 ≤ m.factorization p) :
    (p^16 + p^15 + p^14 + p^13 + p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 16 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma ge_103_2 {m : ℕ} (hx : Ctx m) (hd : 103 ∣ m) : 2 ≤ m.factorization 103 := by
  have hp : Nat.Prime 103 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_109_5 {m : ℕ} (hx : Ctx m) (hd : 109 ∣ m) : 5 ≤ m.factorization 109 := by
  have hp : Nat.Prime 109 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_113 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_167_1 {m : ℕ} (hx : Ctx m) (hd : 167 ∣ m) : 1 ≤ m.factorization 167 := by
  have hp : Nat.Prime 167 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma ge_173_1 {m : ℕ} (hx : Ctx m) (hd : 173 ∣ m) : 1 ≤ m.factorization 173 := by
  have hp : Nat.Prime 173 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma ge_179_2 {m : ℕ} (hx : Ctx m) (hd : 179 ∣ m) : 2 ≤ m.factorization 179 := by
  have hp : Nat.Prime 179 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  exact he2

private lemma ge_181_5 {m : ℕ} (hx : Ctx m) (hd : 181 ∣ m) : 5 ≤ m.factorization 181 := by
  have hp : Nat.Prime 181 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_191_5 {m : ℕ} (hx : Ctx m) (hd : 191 ∣ m) : 5 ≤ m.factorization 191 := by
  have hp : Nat.Prime 191 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_127 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_193_2 {m : ℕ} (hx : Ctx m) (hd : 193 ∣ m) : 2 ≤ m.factorization 193 := by
  have hp : Nat.Prime 193 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_197_2 {m : ℕ} (hx : Ctx m) (hd : 197 ∣ m) : 2 ≤ m.factorization 197 := by
  have hp : Nat.Prime 197 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  exact he2

private lemma ge_199_2 {m : ℕ} (hx : Ctx m) (hd : 199 ∣ m) : 2 ≤ m.factorization 199 := by
  have hp : Nat.Prime 199 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_211_5 {m : ℕ} (hx : Ctx m) (hd : 211 ∣ m) : 5 ≤ m.factorization 211 := by
  have hp : Nat.Prime 211 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_223_8 {m : ℕ} (hx : Ctx m) (hd : 223 ∣ m) : 8 ≤ m.factorization 223 := by
  have hp : Nat.Prime 223 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have he6 := sb hx hp he5 hx.hb.2.2.2.2.2.2.2.2.2.2 (by rw [sp_5 hp]; norm_num)
  have he7 := se hx hp he6 (by norm_num) (by norm_num) euler_bad_79 (by rw [sp_6 hp]; norm_num)
  have he8 := sb hx hp he7 hx.hb.1 (by rw [sp_7 hp]; norm_num)
  exact he8

private lemma ge_227_1 {m : ℕ} (hx : Ctx m) (hd : 227 ∣ m) : 1 ≤ m.factorization 227 := by
  have hp : Nat.Prime 227 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma ge_229_2 {m : ℕ} (hx : Ctx m) (hd : 229 ∣ m) : 2 ≤ m.factorization 229 := by
  have hp : Nat.Prime 229 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_233_5 {m : ℕ} (hx : Ctx m) (hd : 233 ∣ m) : 5 ≤ m.factorization 233 := by
  have hp : Nat.Prime 233 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_197 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_239_2 {m : ℕ} (hx : Ctx m) (hd : 239 ∣ m) : 2 ≤ m.factorization 239 := by
  have hp : Nat.Prime 239 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  exact he2

private lemma ge_241_3 {m : ℕ} (hx : Ctx m) (hd : 241 ∣ m) : 3 ≤ m.factorization 241 := by
  have hp : Nat.Prime 241 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  exact he3

private lemma ge_251_3 {m : ℕ} (hx : Ctx m) (hd : 251 ∣ m) : 3 ≤ m.factorization 251 := by
  have hp : Nat.Prime 251 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  exact he3

private lemma ge_257_1 {m : ℕ} (hx : Ctx m) (hd : 257 ∣ m) : 1 ≤ m.factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma ge_263_2 {m : ℕ} (hx : Ctx m) (hd : 263 ∣ m) : 2 ≤ m.factorization 263 := by
  have hp : Nat.Prime 263 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  exact he2

private lemma ge_269_2 {m : ℕ} (hx : Ctx m) (hd : 269 ∣ m) : 2 ≤ m.factorization 269 := by
  have hp : Nat.Prime 269 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := se hx hp he1 (by norm_num) (by norm_num) euler_bad_151 (by rw [sp_1 hp]; norm_num)
  exact he2

private lemma ge_271_3 {m : ℕ} (hx : Ctx m) (hd : 271 ∣ m) : 3 ≤ m.factorization 271 := by
  have hp : Nat.Prime 271 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  exact he3

private lemma ge_277_2 {m : ℕ} (hx : Ctx m) (hd : 277 ∣ m) : 2 ≤ m.factorization 277 := by
  have hp : Nat.Prime 277 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_281_1 {m : ℕ} (hx : Ctx m) (hd : 281 ∣ m) : 1 ≤ m.factorization 281 := by
  have hp : Nat.Prime 281 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma d_103_109_167_173 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 173) (h45 : 173 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 173 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 173, p5, p6}) : False := by
  have he4 := ge_173_1 hx h4d
  by_cases h5_cut : 283 ≤ p5
  · have h6_cut : 293 ≤ p6 := (gp_283_293 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_173_179 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_281_283 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_181 : p5 ≤ 181
        ·
          by_cases hs_p5_179 : p5 ≤ 179
          ·
            have hp_eq_p5 : p5 = 179 := le_antisymm hs_p5_179 hp5_lo
            subst hp_eq_p5
            have he5 := ge_179_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 733 739 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_733_739 hp6) (by norm_num) (by norm_num)
          · have hr_p5_181 : 181 ≤ p5 := (gp_179_181 hp5).resolve_left hs_p5_179
            have hp_eq_p5 : p5 = 181 := le_antisymm hs_p5_181 hr_p5_181
            subst hp_eq_p5
            have he5 := ge_181_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 701 709 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_701_709 hp6) (by norm_num) (by norm_num)
        · have hr_p5_191 : 191 ≤ p5 := (gp_181_191 hp5).resolve_left hs_p5_181
          by_cases hs_p5_191 : p5 ≤ 191
          ·
            have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hr_p5_191
            subst hp_eq_p5
            have he5 := ge_191_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 577 587 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_577_587 hp6) (by norm_num) (by norm_num)
          · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
            by_cases hs_p5_193 : p5 ≤ 193
            ·
              have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
              subst hp_eq_p5
              have he5 := ge_193_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 563 569 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_563_569 hp6) (by norm_num) (by norm_num)
            · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
              have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
              subst hp_eq_p5
              have he5 := ge_197_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 523 541 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_523_541 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          by_cases hs_p5_199 : p5 ≤ 199
          ·
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 509 521 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_509_521 hp6) (by norm_num) (by norm_num)
          · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 449 457 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_449_457 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 401 409 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_401_409 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            by_cases hs_p5_227 : p5 ≤ 227
            ·
              have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
              subst hp_eq_p5
              have he5 := ge_227_1 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_1 (by norm_num) he5)
              exact close_mono6_u 389 397 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_389_397 hp6) (by norm_num) (by norm_num)
            · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
              have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
              subst hp_eq_p5
              have he5 := ge_229_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 383 389 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_383_389 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_257 : p5 ≤ 257
      ·
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 373 379 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_373_379 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 353 359 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_353_359 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            by_cases hs_p5_251 : p5 ≤ 251
            ·
              have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
              subst hp_eq_p5
              have he5 := ge_251_3 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_3 (by norm_num) he5)
              exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
            · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
              have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
              subst hp_eq_p5
              have he5 := ge_257_1 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_1 (by norm_num) he5)
              exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
      · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
        by_cases hs_p5_269 : p5 ≤ 269
        ·
          by_cases hs_p5_263 : p5 ≤ 263
          ·
            have hp_eq_p5 : p5 = 263 := le_antisymm hs_p5_263 hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
          · have hr_p5_269 : 269 ≤ p5 := (gp_263_269 hp5).resolve_left hs_p5_263
            have hp_eq_p5 : p5 = 269 := le_antisymm hs_p5_269 hr_p5_269
            subst hp_eq_p5
            have he5 := ge_269_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
        · have hr_p5_271 : 271 ≤ p5 := (gp_269_271 hp5).resolve_left hs_p5_269
          by_cases hs_p5_271 : p5 ≤ 271
          ·
            have hp_eq_p5 : p5 = 271 := le_antisymm hs_p5_271 hr_p5_271
            subst hp_eq_p5
            have he5 := ge_271_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_277 : 277 ≤ p5 := (gp_271_277 hp5).resolve_left hs_p5_271
            by_cases hs_p5_277 : p5 ≤ 277
            ·
              have hp_eq_p5 : p5 = 277 := le_antisymm hs_p5_277 hr_p5_277
              subst hp_eq_p5
              have he5 := ge_277_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
            · have hr_p5_281 : 281 ≤ p5 := (gp_277_281 hp5).resolve_left hs_p5_277
              have hp_eq_p5 : p5 = 281 := le_antisymm hp5_hi hr_p5_281
              subst hp_eq_p5
              have he5 := ge_281_1 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_1 (by norm_num) he5)
              exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_179 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 179) (h45 : 179 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 179 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 179, p5, p6}) : False := by
  have he4 := ge_179_2 hx h4d
  by_cases h5_cut : 281 ≤ p5
  · have h6_cut : 283 ≤ p6 := (gp_281_283 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_179_181 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_277_281 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_191 : p5 ≤ 191
        ·
          by_cases hs_p5_181 : p5 ≤ 181
          ·
            have hp_eq_p5 : p5 = 181 := le_antisymm hs_p5_181 hp5_lo
            subst hp_eq_p5
            have he5 := ge_181_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 617 619 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_617_619 hp6) (by norm_num) (by norm_num)
          · have hr_p5_191 : 191 ≤ p5 := (gp_181_191 hp5).resolve_left hs_p5_181
            have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hr_p5_191
            subst hp_eq_p5
            have he5 := ge_191_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 523 541 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_523_541 hp6) (by norm_num) (by norm_num)
        · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
          by_cases hs_p5_193 : p5 ≤ 193
          ·
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 509 521 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_509_521 hp6) (by norm_num) (by norm_num)
          · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 479 487 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_479_487 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          by_cases hs_p5_199 : p5 ≤ 199
          ·
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 467 479 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_467_479 hp6) (by norm_num) (by norm_num)
          · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 409 419 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_409_419 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 373 379 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_373_379 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            by_cases hs_p5_227 : p5 ≤ 227
            ·
              have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
              subst hp_eq_p5
              have he5 := ge_227_1 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
              have hl5 := (lo_of_ge_1 (by norm_num) he5)
              exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
            · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
              have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
              subst hp_eq_p5
              have he5 := ge_229_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_251 : p5 ≤ 251
      ·
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 349 353 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_349_353 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
      · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
        by_cases hs_p5_263 : p5 ≤ 263
        ·
          by_cases hs_p5_257 : p5 ≤ 257
          ·
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
          · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
            have hp_eq_p5 : p5 = 263 := le_antisymm hs_p5_263 hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_269 : 269 ≤ p5 := (gp_263_269 hp5).resolve_left hs_p5_263
          by_cases hs_p5_269 : p5 ≤ 269
          ·
            have hp_eq_p5 : p5 = 269 := le_antisymm hs_p5_269 hr_p5_269
            subst hp_eq_p5
            have he5 := ge_269_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
          · have hr_p5_271 : 271 ≤ p5 := (gp_269_271 hp5).resolve_left hs_p5_269
            by_cases hs_p5_271 : p5 ≤ 271
            ·
              have hp_eq_p5 : p5 = 271 := le_antisymm hs_p5_271 hr_p5_271
              subst hp_eq_p5
              have he5 := ge_271_3 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
              have hl5 := (lo_of_ge_3 (by norm_num) he5)
              exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
            · have hr_p5_277 : 277 ≤ p5 := (gp_271_277 hp5).resolve_left hs_p5_271
              have hp_eq_p5 : p5 = 277 := le_antisymm hp5_hi hr_p5_277
              subst hp_eq_p5
              have he5 := ge_277_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_181 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 181) (h45 : 181 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 181, p5, p6}) : False := by
  have he4 := ge_181_5 hx h4d
  by_cases h5_cut : 277 ≤ p5
  · have h6_cut : 281 ≤ p6 := (gp_277_281 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_181_191 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_271_277 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          by_cases hs_p5_191 : p5 ≤ 191
          ·
            have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hp5_lo
            subst hp_eq_p5
            have he5 := ge_191_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 503 509 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_503_509 hp6) (by norm_num) (by norm_num)
          · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 491 499 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_491_499 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          by_cases hs_p5_197 : p5 ≤ 197
          ·
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 467 479 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_467_479 hp6) (by norm_num) (by norm_num)
          · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 457 461 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_457_461 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 401 409 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_401_409 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 367 373 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_367_373 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          by_cases hs_p5_227 : p5 ≤ 227
          ·
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 353 359 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_353_359 hp6) (by norm_num) (by norm_num)
          · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 349 353 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_349_353 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_251 : p5 ≤ 251
      ·
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
      · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
        by_cases hs_p5_263 : p5 ≤ 263
        ·
          by_cases hs_p5_257 : p5 ≤ 257
          ·
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
            have hp_eq_p5 : p5 = 263 := le_antisymm hs_p5_263 hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_269 : 269 ≤ p5 := (gp_263_269 hp5).resolve_left hs_p5_263
          by_cases hs_p5_269 : p5 ≤ 269
          ·
            have hp_eq_p5 : p5 = 269 := le_antisymm hs_p5_269 hr_p5_269
            subst hp_eq_p5
            have he5 := ge_269_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
          · have hr_p5_271 : 271 ≤ p5 := (gp_269_271 hp5).resolve_left hs_p5_269
            have hp_eq_p5 : p5 = 271 := le_antisymm hp5_hi hr_p5_271
            subst hp_eq_p5
            have he5 := ge_271_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_191 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 191) (h45 : 191 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 191, p5, p6}) : False := by
  have he4 := ge_191_5 hx h4d
  by_cases h5_cut : 269 ≤ p5
  · have h6_cut : 271 ≤ p6 := (gp_269_271 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_191_193 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_263_269 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hp5_lo
          subst hp_eq_p5
          have he5 := ge_193_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 431 433 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_431_433 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          by_cases hs_p5_197 : p5 ≤ 197
          ·
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 409 419 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_409_419 hp6) (by norm_num) (by norm_num)
          · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 401 409 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_401_409 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 311 313 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_311_313 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_251 : p5 ≤ 251
        ·
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
          by_cases hs_p5_257 : p5 ≤ 257
          ·
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
          · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
            have hp_eq_p5 : p5 = 263 := le_antisymm hp5_hi hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 263 ≤ p5
  · have h6_cut : 269 ≤ p6 := (gp_263_269 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_257_263 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 401 409 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_401_409 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 389 397 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_389_397 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 353 359 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_353_359 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_241 : p5 ≤ 241
        ·
          have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
          by_cases hs_p5_251 : p5 ≤ 251
          ·
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
          · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
            have hp_eq_p5 : p5 = 257 := le_antisymm hp5_hi hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 263 ≤ p5
  · have h6_cut : 269 ≤ p6 := (gp_263_269 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_257_263 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 379 383 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_379_383 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          by_cases hs_p5_227 : p5 ≤ 227
          ·
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
          · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_241 : p5 ≤ 241
        ·
          have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
          by_cases hs_p5_251 : p5 ≤ 251
          ·
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
          · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
            have hp_eq_p5 : p5 = 257 := le_antisymm hp5_hi hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 257 ≤ p5
  · have h6_cut : 263 ≤ p6 := (gp_257_263 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_251_257 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_241 : p5 ≤ 241
        ·
          have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
          have hp_eq_p5 : p5 = 251 := le_antisymm hp5_hi hr_p5_251
          subst hp_eq_p5
          have he5 := ge_251_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_223 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 223) (h45 : 223 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 223 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 223, p5, p6}) : False := by
  have he4 := ge_223_8 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_223_227 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hp5_lo
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
        subst hp_eq_p5
        have he5 := ge_239_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_227 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 227) (h45 : 227 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 227 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 227, p5, p6}) : False := by
  have he4 := ge_227_1 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_227_229 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hp5_lo
      subst hp_eq_p5
      have he5 := ge_229_2 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
      have hl5 := (lo_of_ge_2 (by norm_num) he5)
      exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
        subst hp_eq_p5
        have he5 := ge_239_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_229 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 229) (h45 : 229 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 229 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 229, p5, p6}) : False := by
  have he4 := ge_229_2 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_229_233 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hp5_lo
    subst hp_eq_p5
    have he5 := ge_233_5 hx h5d
    have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
    have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
    have hl5 := (lo_of_ge_5 (by norm_num) he5)
    exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_167 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 167, p4, p5, p6}) : False := by
  have he3 := ge_167_1 hx h3d
  by_cases h4_cut : 233 ≤ p4
  · have h5_cut : 239 ≤ p5 := (gp_233_239 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_167_173 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_229_233 hp4).resolve_right h4_cut
    by_cases hs_p4_193 : p4 ≤ 193
    ·
      by_cases hs_p4_179 : p4 ≤ 179
      ·
        by_cases hs_p4_173 : p4 ≤ 173
        ·
          have hp_eq_p4 : p4 = 173 := le_antisymm hs_p4_173 hp4_lo
          subst hp_eq_p4
          exact d_103_109_167_173 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_179 : 179 ≤ p4 := (gp_173_179 hp4).resolve_left hs_p4_173
          have hp_eq_p4 : p4 = 179 := le_antisymm hs_p4_179 hr_p4_179
          subst hp_eq_p4
          exact d_103_109_167_179 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_181 : 181 ≤ p4 := (gp_179_181 hp4).resolve_left hs_p4_179
        by_cases hs_p4_181 : p4 ≤ 181
        ·
          have hp_eq_p4 : p4 = 181 := le_antisymm hs_p4_181 hr_p4_181
          subst hp_eq_p4
          exact d_103_109_167_181 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_191 : 191 ≤ p4 := (gp_181_191 hp4).resolve_left hs_p4_181
          by_cases hs_p4_191 : p4 ≤ 191
          ·
            have hp_eq_p4 : p4 = 191 := le_antisymm hs_p4_191 hr_p4_191
            subst hp_eq_p4
            exact d_103_109_167_191 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
          · have hr_p4_193 : 193 ≤ p4 := (gp_191_193 hp4).resolve_left hs_p4_191
            have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hr_p4_193
            subst hp_eq_p4
            exact d_103_109_167_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
      by_cases hs_p4_211 : p4 ≤ 211
      ·
        by_cases hs_p4_197 : p4 ≤ 197
        ·
          have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
          subst hp_eq_p4
          exact d_103_109_167_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
          by_cases hs_p4_199 : p4 ≤ 199
          ·
            have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
            subst hp_eq_p4
            exact d_103_109_167_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
          · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
            have hp_eq_p4 : p4 = 211 := le_antisymm hs_p4_211 hr_p4_211
            subst hp_eq_p4
            exact d_103_109_167_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_223 : 223 ≤ p4 := (gp_211_223 hp4).resolve_left hs_p4_211
        by_cases hs_p4_223 : p4 ≤ 223
        ·
          have hp_eq_p4 : p4 = 223 := le_antisymm hs_p4_223 hr_p4_223
          subst hp_eq_p4
          exact d_103_109_167_223 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_227 : 227 ≤ p4 := (gp_223_227 hp4).resolve_left hs_p4_223
          by_cases hs_p4_227 : p4 ≤ 227
          ·
            have hp_eq_p4 : p4 = 227 := le_antisymm hs_p4_227 hr_p4_227
            subst hp_eq_p4
            exact d_103_109_167_227 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
          · have hr_p4_229 : 229 ≤ p4 := (gp_227_229 hp4).resolve_left hs_p4_227
            have hp_eq_p4 : p4 = 229 := le_antisymm hp4_hi hr_p4_229
            subst hp_eq_p4
            exact d_103_109_167_229 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_173_179 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 179) (h45 : 179 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 179 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 179, p5, p6}) : False := by
  have he4 := ge_179_2 hx h4d
  by_cases h5_cut : 271 ≤ p5
  · have h6_cut : 277 ≤ p6 := (gp_271_277 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_179_181 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_269_271 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_191 : p5 ≤ 191
        ·
          by_cases hs_p5_181 : p5 ≤ 181
          ·
            have hp_eq_p5 : p5 = 181 := le_antisymm hs_p5_181 hp5_lo
            subst hp_eq_p5
            have he5 := ge_181_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 547 557 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_547_557 hp6) (by norm_num) (by norm_num)
          · have hr_p5_191 : 191 ≤ p5 := (gp_181_191 hp5).resolve_left hs_p5_181
            have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hr_p5_191
            subst hp_eq_p5
            have he5 := ge_191_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 467 479 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_467_479 hp6) (by norm_num) (by norm_num)
        · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
          by_cases hs_p5_193 : p5 ≤ 193
          ·
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 457 461 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_457_461 hp6) (by norm_num) (by norm_num)
          · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 439 443 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_439_443 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          by_cases hs_p5_199 : p5 ≤ 199
          ·
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 421 431 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_421_431 hp6) (by norm_num) (by norm_num)
          · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 379 383 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_379_383 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 347 349 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_347_349 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_241 : p5 ≤ 241
      ·
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          by_cases hs_p5_229 : p5 ≤ 229
          ·
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
          · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 311 313 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_311_313 hp6) (by norm_num) (by norm_num)
      · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
        by_cases hs_p5_257 : p5 ≤ 257
        ·
          by_cases hs_p5_251 : p5 ≤ 251
          ·
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
          by_cases hs_p5_263 : p5 ≤ 263
          ·
            have hp_eq_p5 : p5 = 263 := le_antisymm hs_p5_263 hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
          · have hr_p5_269 : 269 ≤ p5 := (gp_263_269 hp5).resolve_left hs_p5_263
            have hp_eq_p5 : p5 = 269 := le_antisymm hp5_hi hr_p5_269
            subst hp_eq_p5
            have he5 := ge_269_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_181 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 181) (h45 : 181 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 181, p5, p6}) : False := by
  have he4 := ge_181_5 hx h4d
  by_cases h5_cut : 269 ≤ p5
  · have h6_cut : 271 ≤ p6 := (gp_269_271 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_181_191 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_263_269 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_191 : p5 ≤ 191
        ·
          have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hp5_lo
          subst hp_eq_p5
          have he5 := ge_191_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 457 461 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_457_461 hp6) (by norm_num) (by norm_num)
        · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
          by_cases hs_p5_193 : p5 ≤ 193
          ·
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 443 449 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_443_449 hp6) (by norm_num) (by norm_num)
          · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 421 431 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_421_431 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          by_cases hs_p5_199 : p5 ≤ 199
          ·
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 409 419 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_409_419 hp6) (by norm_num) (by norm_num)
          · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 373 379 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_373_379 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_251 : p5 ≤ 251
        ·
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
          by_cases hs_p5_257 : p5 ≤ 257
          ·
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
          · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
            have hp_eq_p5 : p5 = 263 := le_antisymm hp5_hi hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_191 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 191) (h45 : 191 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 191, p5, p6}) : False := by
  have he4 := ge_191_5 hx h4d
  by_cases h5_cut : 257 ≤ p5
  · have h6_cut : 263 ≤ p6 := (gp_257_263 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_191_193 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_251_257 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hp5_lo
          subst hp_eq_p5
          have he5 := ge_193_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 389 397 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_389_397 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 379 383 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_379_383 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 373 379 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_373_379 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          by_cases hs_p5_229 : p5 ≤ 229
          ·
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hp5_hi hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 257 ≤ p5
  · have h6_cut : 263 ≤ p6 := (gp_257_263 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_251_257 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 367 373 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_367_373 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hp5_hi hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 257 ≤ p5
  · have h6_cut : 263 ≤ p6 := (gp_257_263 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_251_257 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 349 353 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_349_353 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hp5_hi hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_223 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 223) (h45 : 223 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 223 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 223, p5, p6}) : False := by
  have he4 := ge_223_8 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_223_227 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hp5_lo
      subst hp_eq_p5
      have he5 := ge_227_1 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
      have hl5 := (lo_of_ge_1 (by norm_num) he5)
      exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_227 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 227) (h45 : 227 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 227 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 227, p5, p6}) : False := by
  have he4 := ge_227_1 hx h4d
  by_cases h5_cut : 233 ≤ p5
  · have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_227_229 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_229_233 hp5).resolve_right h5_cut
    have hp_eq_p5 : p5 = 229 := le_antisymm hp5_hi hp5_lo
    subst hp_eq_p5
    have he5 := ge_229_2 hx h5d
    have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
    have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
    have hl5 := (lo_of_ge_2 (by norm_num) he5)
    exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_173 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 173, p4, p5, p6}) : False := by
  have he3 := ge_173_1 hx h3d
  by_cases h4_cut : 229 ≤ p4
  · have h5_cut : 233 ≤ p5 := (gp_229_233 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_173_179 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_227_229 hp4).resolve_right h4_cut
    by_cases hs_p4_193 : p4 ≤ 193
    ·
      by_cases hs_p4_181 : p4 ≤ 181
      ·
        by_cases hs_p4_179 : p4 ≤ 179
        ·
          have hp_eq_p4 : p4 = 179 := le_antisymm hs_p4_179 hp4_lo
          subst hp_eq_p4
          exact d_103_109_173_179 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_181 : 181 ≤ p4 := (gp_179_181 hp4).resolve_left hs_p4_179
          have hp_eq_p4 : p4 = 181 := le_antisymm hs_p4_181 hr_p4_181
          subst hp_eq_p4
          exact d_103_109_173_181 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_191 : 191 ≤ p4 := (gp_181_191 hp4).resolve_left hs_p4_181
        by_cases hs_p4_191 : p4 ≤ 191
        ·
          have hp_eq_p4 : p4 = 191 := le_antisymm hs_p4_191 hr_p4_191
          subst hp_eq_p4
          exact d_103_109_173_191 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_193 : 193 ≤ p4 := (gp_191_193 hp4).resolve_left hs_p4_191
          have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hr_p4_193
          subst hp_eq_p4
          exact d_103_109_173_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        by_cases hs_p4_197 : p4 ≤ 197
        ·
          have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
          subst hp_eq_p4
          exact d_103_109_173_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
          have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
          subst hp_eq_p4
          exact d_103_109_173_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        by_cases hs_p4_211 : p4 ≤ 211
        ·
          have hp_eq_p4 : p4 = 211 := le_antisymm hs_p4_211 hr_p4_211
          subst hp_eq_p4
          exact d_103_109_173_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_223 : 223 ≤ p4 := (gp_211_223 hp4).resolve_left hs_p4_211
          by_cases hs_p4_223 : p4 ≤ 223
          ·
            have hp_eq_p4 : p4 = 223 := le_antisymm hs_p4_223 hr_p4_223
            subst hp_eq_p4
            exact d_103_109_173_223 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
          · have hr_p4_227 : 227 ≤ p4 := (gp_223_227 hp4).resolve_left hs_p4_223
            have hp_eq_p4 : p4 = 227 := le_antisymm hp4_hi hr_p4_227
            subst hp_eq_p4
            exact d_103_109_173_227 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_179_181 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 181) (h45 : 181 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 181, p5, p6}) : False := by
  have he4 := ge_181_5 hx h4d
  by_cases h5_cut : 263 ≤ p5
  · have h6_cut : 269 ≤ p6 := (gp_263_269 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_181_191 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_257_263 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_191 : p5 ≤ 191
        ·
          have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hp5_lo
          subst hp_eq_p5
          have he5 := ge_191_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 421 431 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_421_431 hp6) (by norm_num) (by norm_num)
        · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
          by_cases hs_p5_193 : p5 ≤ 193
          ·
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 409 419 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_409_419 hp6) (by norm_num) (by norm_num)
          · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 389 397 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_389_397 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 383 389 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_383_389 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 347 349 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_347_349 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 311 313 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_311_313 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          by_cases hs_p5_229 : p5 ≤ 229
          ·
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
          · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_241 : p5 ≤ 241
        ·
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
          by_cases hs_p5_251 : p5 ≤ 251
          ·
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
          · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
            have hp_eq_p5 : p5 = 257 := le_antisymm hp5_hi hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_191 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 191) (h45 : 191 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 191, p5, p6}) : False := by
  have he4 := ge_191_5 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_191_193 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hp5_lo
          subst hp_eq_p5
          have he5 := ge_193_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 367 373 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_367_373 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 353 359 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_353_359 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 347 349 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_347_349 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 347 349 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_347_349 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 311 313 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_311_313 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_223 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 223) (h45 : 223 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 223 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 223, p5, p6}) : False := by
  have he4 := ge_223_8 hx h4d
  by_cases h5_cut : 233 ≤ p5
  · have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_223_227 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_229_233 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hp5_lo
      subst hp_eq_p5
      have he5 := ge_227_1 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
      have hl5 := (lo_of_ge_1 (by norm_num) he5)
      exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      have hp_eq_p5 : p5 = 229 := le_antisymm hp5_hi hr_p5_229
      subst hp_eq_p5
      have he5 := ge_229_2 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
      have hl5 := (lo_of_ge_2 (by norm_num) he5)
      exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_179 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 179, p4, p5, p6}) : False := by
  have he3 := ge_179_2 hx h3d
  by_cases h4_cut : 227 ≤ p4
  · have h5_cut : 229 ≤ p5 := (gp_227_229 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 233 ≤ p6 := (gp_229_233 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_179_181 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_223_227 hp4).resolve_right h4_cut
    by_cases hs_p4_193 : p4 ≤ 193
    ·
      by_cases hs_p4_181 : p4 ≤ 181
      ·
        have hp_eq_p4 : p4 = 181 := le_antisymm hs_p4_181 hp4_lo
        subst hp_eq_p4
        exact d_103_109_179_181 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_191 : 191 ≤ p4 := (gp_181_191 hp4).resolve_left hs_p4_181
        by_cases hs_p4_191 : p4 ≤ 191
        ·
          have hp_eq_p4 : p4 = 191 := le_antisymm hs_p4_191 hr_p4_191
          subst hp_eq_p4
          exact d_103_109_179_191 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_193 : 193 ≤ p4 := (gp_191_193 hp4).resolve_left hs_p4_191
          have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hr_p4_193
          subst hp_eq_p4
          exact d_103_109_179_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        by_cases hs_p4_197 : p4 ≤ 197
        ·
          have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
          subst hp_eq_p4
          exact d_103_109_179_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
          have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
          subst hp_eq_p4
          exact d_103_109_179_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        by_cases hs_p4_211 : p4 ≤ 211
        ·
          have hp_eq_p4 : p4 = 211 := le_antisymm hs_p4_211 hr_p4_211
          subst hp_eq_p4
          exact d_103_109_179_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_223 : 223 ≤ p4 := (gp_211_223 hp4).resolve_left hs_p4_211
          have hp_eq_p4 : p4 = 223 := le_antisymm hp4_hi hr_p4_223
          subst hp_eq_p4
          exact d_103_109_179_223 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_181_191 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 191) (h45 : 191 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 191, p5, p6}) : False := by
  have he4 := ge_191_5 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_191_193 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hp5_lo
          subst hp_eq_p5
          have he5 := ge_193_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_223 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 223) (h45 : 223 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 223 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 223, p5, p6}) : False := by
  have he4 := ge_223_8 hx h4d
  by_cases h5_cut : 229 ≤ p5
  · have h6_cut : 233 ≤ p6 := (gp_229_233 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_223_227 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_227_229 hp5).resolve_right h5_cut
    have hp_eq_p5 : p5 = 227 := le_antisymm hp5_hi hp5_lo
    subst hp_eq_p5
    have he5 := ge_227_1 hx h5d
    have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
    have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
    have hl5 := (lo_of_ge_1 (by norm_num) he5)
    exact close_mono6_u 229 233 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_229_233 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_181 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 181, p4, p5, p6}) : False := by
  have he3 := ge_181_5 hx h3d
  by_cases h4_cut : 227 ≤ p4
  · have h5_cut : 229 ≤ p5 := (gp_227_229 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 233 ≤ p6 := (gp_229_233 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_181_191 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_223_227 hp4).resolve_right h4_cut
    by_cases hs_p4_197 : p4 ≤ 197
    ·
      by_cases hs_p4_191 : p4 ≤ 191
      ·
        have hp_eq_p4 : p4 = 191 := le_antisymm hs_p4_191 hp4_lo
        subst hp_eq_p4
        exact d_103_109_181_191 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_193 : 193 ≤ p4 := (gp_191_193 hp4).resolve_left hs_p4_191
        by_cases hs_p4_193 : p4 ≤ 193
        ·
          have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hr_p4_193
          subst hp_eq_p4
          exact d_103_109_181_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
          have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
          subst hp_eq_p4
          exact d_103_109_181_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
        subst hp_eq_p4
        exact d_103_109_181_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        by_cases hs_p4_211 : p4 ≤ 211
        ·
          have hp_eq_p4 : p4 = 211 := le_antisymm hs_p4_211 hr_p4_211
          subst hp_eq_p4
          exact d_103_109_181_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_223 : 223 ≤ p4 := (gp_211_223 hp4).resolve_left hs_p4_211
          have hp_eq_p4 : p4 = 223 := le_antisymm hp4_hi hr_p4_223
          subst hp_eq_p4
          exact d_103_109_181_223 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_191_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 191)
    (hpf : m.primeFactors = {103, 109, 191, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_191_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 191)
    (hpf : m.primeFactors = {103, 109, 191, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
        subst hp_eq_p5
        have he5 := ge_199_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_191_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 191)
    (hpf : m.primeFactors = {103, 109, 191, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_191_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 191)
    (hpf : m.primeFactors = {103, 109, 191, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 229 ≤ p5
  · have h6_cut : 233 ≤ p6 := (gp_229_233 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_227_229 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
      subst hp_eq_p5
      have he5 := ge_223_8 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
      have hl5 := (lo_of_ge_8 (by norm_num) he5)
      exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      have hp_eq_p5 : p5 = 227 := le_antisymm hp5_hi hr_p5_227
      subst hp_eq_p5
      have he5 := ge_227_1 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
      have hl5 := (lo_of_ge_1 (by norm_num) he5)
      exact close_mono6_u 229 233 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_229_233 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_191 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 191, p4, p5, p6}) : False := by
  have he3 := ge_191_5 hx h3d
  by_cases h4_cut : 223 ≤ p4
  · have h5_cut : 227 ≤ p5 := (gp_223_227 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 229 ≤ p6 := (gp_227_229 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_191_193 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_211_223 hp4).resolve_right h4_cut
    by_cases hs_p4_197 : p4 ≤ 197
    ·
      by_cases hs_p4_193 : p4 ≤ 193
      ·
        have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hp4_lo
        subst hp_eq_p4
        exact d_103_109_191_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
        have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
        subst hp_eq_p4
        exact d_103_109_191_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
        subst hp_eq_p4
        exact d_103_109_191_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        have hp_eq_p4 : p4 = 211 := le_antisymm hp4_hi hr_p4_211
        subst hp_eq_p4
        exact d_103_109_191_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_193_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 193) (h34 : 193 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 193 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 193)
    (hpf : m.primeFactors = {103, 109, 193, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
        subst hp_eq_p5
        have he5 := ge_199_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_193_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 193) (h34 : 193 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 193 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 193)
    (hpf : m.primeFactors = {103, 109, 193, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 233 ≤ p5
  · have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_229_233 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        have hp_eq_p5 : p5 = 229 := le_antisymm hp5_hi hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_193_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 193) (h34 : 193 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 193 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 193)
    (hpf : m.primeFactors = {103, 109, 193, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 227 ≤ p5
  · have h6_cut : 229 ≤ p6 := (gp_227_229 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_223_227 hp5).resolve_right h5_cut
    have hp_eq_p5 : p5 = 223 := le_antisymm hp5_hi hp5_lo
    subst hp_eq_p5
    have he5 := ge_223_8 hx h5d
    have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
    have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
    have hl5 := (lo_of_ge_8 (by norm_num) he5)
    exact close_mono6_u 229 233 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_229_233 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_193 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 193) (h34 : 193 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 193 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 193, p4, p5, p6}) : False := by
  have he3 := ge_193_2 hx h3d
  by_cases h4_cut : 223 ≤ p4
  · have h5_cut : 227 ≤ p5 := (gp_223_227 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 229 ≤ p6 := (gp_227_229 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_193_197 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_211_223 hp4).resolve_right h4_cut
    by_cases hs_p4_197 : p4 ≤ 197
    ·
      have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hp4_lo
      subst hp_eq_p4
      exact d_103_109_193_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
        subst hp_eq_p4
        exact d_103_109_193_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        have hp_eq_p4 : p4 = 211 := le_antisymm hp4_hi hr_p4_211
        subst hp_eq_p4
        exact d_103_109_193_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_197_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 197) (h34 : 197 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 197 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 197)
    (hpf : m.primeFactors = {103, 109, 197, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 233 ≤ p5
  · have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_229_233 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        have hp_eq_p5 : p5 = 229 := le_antisymm hp5_hi hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_197 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 197) (h34 : 197 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 197 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 197, p4, p5, p6}) : False := by
  have he3 := ge_197_2 hx h3d
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 223 ≤ p5 := (gp_211_223 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 227 ≤ p6 := (gp_223_227 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_197_199 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_199_211 hp4).resolve_right h4_cut
    have hp_eq_p4 : p4 = 199 := le_antisymm hp4_hi hp4_lo
    subst hp_eq_p4
    exact d_103_109_197_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

theorem omaChildProof3 : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro m hodd hc6 hge hp1d hgt1 hp2d hgt2 hle_old hm3 hm7 _h841 _h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 _h13 _h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 103 := by
    have hm1 := hmem_p (by norm_num) hp1d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    have hle : p1 ≤ 103 := by rcases hm1 with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 109 := by
    have hm2 := hmem_p (by norm_num) hp2d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    have hle : p2 ≤ 109 := by
      rcases hm2 with h | h | h | h | h | h
      · exfalso; linarith only [h, h12]
      · exact le_of_eq h.symm
      · linarith only [h, h23]
      · linarith only [h, h23, h34]
      · linarith only [h, h23, h34, h45]
      · linarith only [h, h23, h34, h45, h56]
    exact le_antisymm hle (hgt1 p2 hp2 h2d h12)
  subst hp2_eq
  have hp3_lo : 167 ≤ p3 := hgt2 p3 hp3 h3d h23
  have hp3_hi : p3 ≤ 197 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle_old
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, hgtq, hqhi, h34, h45, h56]
  have hbads : HBads m := ⟨hs3, hs5, hs7, hs17, hs19, hs29, hs31, hs41, hs43, hs53, hs67⟩
  have hx : Ctx m := ⟨hm0, hm3, hm7, heq, hs_e, hbads⟩
  have he1 := ge_103_2 hx h1d
  have he2 := ge_109_5 hx h2d
  by_cases hs_p3_179 : p3 ≤ 179
  ·
    by_cases hs_p3_167 : p3 ≤ 167
    ·
      have hp_eq_p3 : p3 = 167 := le_antisymm hs_p3_167 hp3_lo
      subst hp_eq_p3
      exact c_103_109_167 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
    · have hr_p3_173 : 173 ≤ p3 := (gp_167_173 hp3).resolve_left hs_p3_167
      by_cases hs_p3_173 : p3 ≤ 173
      ·
        have hp_eq_p3 : p3 = 173 := le_antisymm hs_p3_173 hr_p3_173
        subst hp_eq_p3
        exact c_103_109_173 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
      · have hr_p3_179 : 179 ≤ p3 := (gp_173_179 hp3).resolve_left hs_p3_173
        have hp_eq_p3 : p3 = 179 := le_antisymm hs_p3_179 hr_p3_179
        subst hp_eq_p3
        exact c_103_109_179 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
  · have hr_p3_181 : 181 ≤ p3 := (gp_179_181 hp3).resolve_left hs_p3_179
    by_cases hs_p3_191 : p3 ≤ 191
    ·
      by_cases hs_p3_181 : p3 ≤ 181
      ·
        have hp_eq_p3 : p3 = 181 := le_antisymm hs_p3_181 hr_p3_181
        subst hp_eq_p3
        exact c_103_109_181 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
      · have hr_p3_191 : 191 ≤ p3 := (gp_181_191 hp3).resolve_left hs_p3_181
        have hp_eq_p3 : p3 = 191 := le_antisymm hs_p3_191 hr_p3_191
        subst hp_eq_p3
        exact c_103_109_191 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
    · have hr_p3_193 : 193 ≤ p3 := (gp_191_193 hp3).resolve_left hs_p3_191
      by_cases hs_p3_193 : p3 ≤ 193
      ·
        have hp_eq_p3 : p3 = 193 := le_antisymm hs_p3_193 hr_p3_193
        subst hp_eq_p3
        exact c_103_109_193 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
      · have hr_p3_197 : 197 ≤ p3 := (gp_193_197 hp3).resolve_left hs_p3_193
        have hp_eq_p3 : p3 = 197 := le_antisymm hp3_hi hr_p3_197
        subst hp_eq_p3
        exact c_103_109_197 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf

end OmaMo235576Part3

end

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 :=
  OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.main OmaMo235576Part0.omaChildProof0 OmaMo235576Part1.omaChildProof1 OmaMo235576Part2.omaChildProof2 OmaMo235576Part3.omaChildProof3
