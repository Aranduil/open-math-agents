import FormalConjectures.ErdosProblems.«456»

open Nat Erdos456 Finset Filter

namespace OMA.R_Erdos456_erdos_456_parts_iii_R3

def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ E : ℕ → ℝ,
    (∀ q : ℕ, 0 ≤ E q) ∧
    (∀ q ∈ Icc 1 ⌊(N : ℝ)^((49995:ℝ)/100000)⌋₊, ∀ a : ℕ, a.Coprime q →
      |(((range (N+2)).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card:ℝ) -
        (primeCounting (N+1):ℝ) / q.totient| ≤ E q) ∧
    Real.log N ^ k * (∑ q ∈ Icc 1 ⌊(N:ℝ)^((49995:ℝ)/100000)⌋₊, E q) ≤ N

def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, (999999:ℝ)/1000000 * (N / Real.log N) ≤
    (primeCounting (2*N+1):ℝ) - primeCounting (N+1)

def H3 : Prop :=
  ∃ K : ℕ, ∃ᶠ X : ℕ in atTop, ∃ (R : ℕ) (c : ℕ → ℕ → ℝ),
    let D := Icc 1 ⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊
    let U := Ioc X (2*X)
    let w := fun n : ℕ => ∑ d ∈ D, ∑ b ∈ range d, if n ≡ b [MOD d] then c d b else 0
    (∀ n ∈ U, 0 < w n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
    ((36:ℝ)^105 * 2 * 105^2 * (∑ n ∈ U, max (w n) 0 ^ 2) < (R:ℝ)*X) ∧
    (∀ i ∈ Icc 1 105, let A : ℕ := 36^i
      (∑ d ∈ D, (∑ b ∈ range d, |c d b|)^2 *
        (1 + (X:ℝ)/d + (A:ℝ)*X / (A*d).totient)) ≤ Real.log X ^ K * X / 210) ∧
    (∀ Y : ℕ → ℝ, (∀ i ∈ Icc 1 105, let A : ℕ := 36^i
        (99999:ℝ)/100000 * (A*(X:ℝ) / Real.log X) ≤ Y i ∧ Y i ≤ (A:ℝ)*X) →
      (∑ n ∈ U, max (w n) 0) + 2*X ≤
        ∑ i ∈ Icc 1 105, ∑ d ∈ D, ∑ b ∈ range d, c d b *
          (if (36^i*b+1).Coprime (36^i*d) then Y i / (36^i*d).totient else 0))

def H4 : Prop :=
  ( ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ E : ℕ → ℝ,
    (∀ q : ℕ, 0 ≤ E q) ∧
    (∀ q ∈ Icc 1 ⌊(N : ℝ)^((49995:ℝ)/100000)⌋₊, ∀ a : ℕ, a.Coprime q →
      |(((range (N+2)).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card:ℝ) -
        (primeCounting (N+1):ℝ) / q.totient| ≤ E q) ∧
    Real.log N ^ k * (∑ q ∈ Icc 1 ⌊(N:ℝ)^((49995:ℝ)/100000)⌋₊, E q) ≤ N ) →
  ( ∀ᶠ N : ℕ in atTop, (999999:ℝ)/1000000 * (N / Real.log N) ≤
    (primeCounting (2*N+1):ℝ) - primeCounting (N+1) ) →
  ( ∃ K : ℕ, ∃ᶠ X : ℕ in atTop, ∃ (R : ℕ) (c : ℕ → ℕ → ℝ),
    let D := Icc 1 ⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊
    let U := Ioc X (2*X)
    let w := fun n : ℕ => ∑ d ∈ D, ∑ b ∈ range d, if n ≡ b [MOD d] then c d b else 0
    (∀ n ∈ U, 0 < w n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
    ((36:ℝ)^105 * 2 * 105^2 * (∑ n ∈ U, max (w n) 0 ^ 2) < (R:ℝ)*X) ∧
    (∀ i ∈ Icc 1 105, let A : ℕ := 36^i
      (∑ d ∈ D, (∑ b ∈ range d, |c d b|)^2 *
        (1 + (X:ℝ)/d + (A:ℝ)*X / (A*d).totient)) ≤ Real.log X ^ K * X / 210) ∧
    (∀ Y : ℕ → ℝ, (∀ i ∈ Icc 1 105, let A : ℕ := 36^i
        (99999:ℝ)/100000 * (A*(X:ℝ) / Real.log X) ≤ Y i ∧ Y i ≤ (A:ℝ)*X) →
      (∑ n ∈ U, max (w n) 0) + 2*X ≤
        ∑ i ∈ Icc 1 105, ∑ d ∈ D, ∑ b ∈ range d, c d b *
          (if (36^i*b+1).Coprime (36^i*d) then Y i / (36^i*d).totient else 0)) ) →
  ∀ B : ℕ, ∃ (X R : ℕ) (T : Finset ℕ), B < X ∧ 36 ^ 105 * (2 * X) < T.card * R ∧
    ∀ n ∈ T, X < n ∧ n ≤ 2 * X ∧
      (∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
      ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 105 ∧
        Nat.Prime (36 ^ i * n + 1) ∧ Nat.Prime (36 ^ j * n + 1)


lemma spec {d q : ℕ} (h : m d = q) (hq : q.Prime) : d ∣ q - 1 := by
  have hs : {k : ℕ | 0 < k ∧ d ∣ k.totient}.Nonempty := by
    by_contra hem
    have he := Set.not_nonempty_iff_eq_empty.mp hem
    unfold m at h
    rw [he, Nat.sInf_empty] at h
    exact hq.ne_zero h.symm
  have ht : d ∣ (m d).totient := (Nat.sInf_mem hs).2
  rwa [h, Nat.totient_prime hq] at ht

lemma pred_eq {q : ℕ} (hq : q.Prime) (hq' : 2 < q) : m (q - 1) = q := by
  have hm : q ∈ {k : ℕ | 0 < k ∧ q - 1 ∣ k.totient} :=
    ⟨hq.pos, by rw [Nat.totient_prime hq]⟩
  refine le_antisymm (Nat.sInf_le hm) ?_
  have ht : 0 < m (q - 1) ∧ q - 1 ∣ (m (q - 1)).totient := Nat.sInf_mem ⟨q, hm⟩
  have hl := Nat.le_of_dvd (Nat.totient_pos.mpr ht.1) ht.2
  have hu := Nat.totient_le (m (q - 1))
  have := Nat.totient_lt (m (q - 1)) (by omega)
  omega


lemma no_cover {n q k r : ℕ} (h : m n = q) (hk : q - 1 = n * k)
    (hr : r ∣ k) (hrp : r.Prime) (hc : (∃ u : ℕ, 0 < u ∧ u < q ∧ r * u.totient = q - 1)) : False := by
  obtain ⟨u, hu, hlt, he⟩ := hc
  obtain ⟨a, rfl⟩ := hr
  have hd : n ∣ u.totient := by
    refine ⟨a, mul_left_cancel₀ hrp.ne_zero ?_⟩
    rw [he, hk, mul_left_comm]
  have hm : m n ≤ u := Nat.sInf_le ⟨hu, hd⟩
  omega

lemma reduce_to_count
    (sieve : ∀ L : ℕ, ∃ (S : Finset ℕ) (R : ℕ), S.Nonempty ∧
      ∀ q ∈ S, L < q ∧ 2 < q ∧ q.Prime ∧ q - 1 < S.card * R ∧
        (∃ u : ℕ, 0 < u ∧ u < q ∧ 2 * u.totient = q - 1) ∧ (∃ u : ℕ, 0 < u ∧ u < q ∧ 3 * u.totient = q - 1) ∧
        ∀ r : ℕ, r.Prime → r ∣ q - 1 → r = 2 ∨ r = 3 ∨ R ≤ r) :
    type_of% @Erdos456.erdos_456.parts.iii := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨L, hb⟩
  obtain ⟨S, R, hne, hS⟩ := sieve L
  have hsub : S ⊆ (Finset.range S.card).image m := by
    intro q hq
    obtain ⟨hl, h2, hp, hsize, hc2, hc3, rough⟩ := hS q hq
    by_contra he
    have unique : ∀ n, m n = q ↔ n = q - 1 := by
      intro n
      refine ⟨fun h => ?_, fun e => e.symm ▸ pred_eq hp h2⟩
      have hn : S.card ≤ n := le_of_not_gt fun hn =>
        he (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, h⟩)
      obtain ⟨k, hk⟩ := spec h hp
      by_cases hk1 : k = 1
      · simpa [hk1] using hk.symm
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hk1
      have hdq : r ∣ q - 1 := hk.symm ▸ dvd_mul_of_dvd_right hd n
      rcases rough r hr hdq with rfl | rfl | hbig
      · exact (no_cover h hk hd hr hc2).elim
      · exact (no_cover h hk hd hr hc3).elim
      · have hk0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ (by omega : 0 < q - 1))
        have hh := Nat.mul_le_mul hn (hbig.trans (Nat.le_of_dvd hk0 hd))
        omega
    exact (not_le.mpr hl) (hb (show q ∈ {q : ℕ | q.Prime ∧ ∀ n, m n = q ↔ n = q - 1} from
      ⟨hp, unique⟩))
  have hzero : m 0 = 0 := by
    have hz : {k : ℕ | 0 < k ∧ 0 ∣ k.totient} = ∅ := by
      ext k
      simp [Nat.totient_eq_zero]
      omega
    unfold m
    rw [hz, Nat.sInf_empty]
  have hmem : 0 ∈ (Finset.range S.card).image m :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Finset.card_pos.mpr hne), hzero⟩
  have hss : S ⊂ (Finset.range S.card).image m :=
    ⟨hsub, fun h => (hS 0 (h hmem)).2.2.1.ne_zero rfl⟩
  have hh := lt_of_lt_of_le (Finset.card_lt_card hss) Finset.card_image_le
  simp at hh



lemma scale_cover {q t h r : ℕ} (ht : t.Prime) (hb : 36 ^ h < t)
    (hqt : q - 1 = 36 ^ h * (t - 1)) (hs : (∃ c : ℕ, 0 < c ∧ c < 36 ^ h ∧ r * c.totient = 36 ^ h)) : (∃ u : ℕ, 0 < u ∧ u < q ∧ r * u.totient = q - 1) := by
  obtain ⟨c, hc, hsmall, he⟩ := hs
  refine ⟨t * c, Nat.mul_pos ht.pos hc, ?_, ?_⟩
  · have h1 := Nat.mul_le_mul_left t hsmall
    rw [Nat.mul_succ] at h1
    have h2 : 36 ^ h * (t - 1) = t * 36 ^ h - 36 ^ h := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
    omega
  · rw [Nat.totient_mul_of_prime_of_not_dvd ht (Nat.not_dvd_of_pos_of_lt hc
      (hsmall.trans hb)), hqt, ← he, mul_assoc, mul_comm (t - 1)]

-- 采用 Turturean 的 36 次幂构造。对指数差 1 到 104 分别选择
-- p − 1 = 2^a * 3^b 的素数，再用 3 的幂补齐剩余的三进赋值。
set_option maxHeartbeats 4000000 in
private lemma prime7 : Nat.Prime 7 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime37 : Nat.Prime 37 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime73 : Nat.Prime 73 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime577 : Nat.Prime 577 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime769 : Nat.Prime 769 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1297 : Nat.Prime 1297 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime2593 : Nat.Prime 2593 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime10369 : Nat.Prime 10369 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime12289 : Nat.Prime 12289 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime18433 : Nat.Prime 18433 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime65537 : Nat.Prime 65537 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime147457 : Nat.Prime 147457 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime331777 : Nat.Prime 331777 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime746497 : Nat.Prime 746497 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime786433 : Nat.Prime 786433 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime995329 : Nat.Prime 995329 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1179649 : Nat.Prime 1179649 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1492993 : Nat.Prime 1492993 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1769473 : Nat.Prime 1769473 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime1990657 : Nat.Prime 1990657 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime2654209 : Nat.Prime 2654209 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime5308417 : Nat.Prime 5308417 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime14155777 : Nat.Prime 14155777 := by norm_num
set_option maxHeartbeats 4000000 in
private lemma prime28311553 : Nat.Prime 28311553 := by norm_num

set_option maxHeartbeats 15000000 in
lemma scales (h : ℕ) (h0 : 0 < h) (h1 : h ≤ 104) : (∃ c : ℕ, 0 < c ∧ c < 36 ^ h ∧ 2 * c.totient = 36 ^ h) ∧ (∃ c : ℕ, 0 < c ∧ c < 36 ^ h ∧ 3 * c.totient = 36 ^ h) := by
  interval_cases h
  · constructor
    · refine ⟨3 ^ 3, by decide, by decide, ?_⟩
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨7 * (3 ^ 1), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime7 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨37 * (3 ^ 3), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime37 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨73 * (3 ^ 2), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime73 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨1297 * (3 ^ 3), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1297 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨2593 * (3 ^ 2), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2593 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨577 * (3 ^ 7), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime577 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨10369 * (3 ^ 4), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime10369 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨769 * (3 ^ 10), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime769 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨2593 * (1297 * (3 ^ 2)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2593 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1297 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨746497 * (3 ^ 7), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1492993 * (3 ^ 6), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨995329 * (3 ^ 10), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1990657 * (3 ^ 9), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨147457 * (3 ^ 15), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨2654209 * (3 ^ 12), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (3 ^ 15), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1179649 * (3 ^ 16), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨786433 * (3 ^ 20), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (3 ^ 17), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (3 ^ 20), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1492993 * (746497 * (3 ^ 10)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨995329 * (746497 * (3 ^ 14)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨995329 * (1492993 * (3 ^ 13)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨1990657 * (1492993 * (3 ^ 16)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1990657 * (995329 * (3 ^ 16)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨2654209 * (1492993 * (3 ^ 19)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨5308417 * (1492993 * (3 ^ 18)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨2654209 * (1990657 * (3 ^ 22)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨5308417 * (1990657 * (3 ^ 21)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (1492993 * (3 ^ 24)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨5308417 * (2654209 * (3 ^ 24)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (1990657 * (3 ^ 27)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1990657 * (3 ^ 26)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (2654209 * (3 ^ 30)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (3 ^ 29)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (3 ^ 32)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (3 ^ 33)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (786433 * (3 ^ 37)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (3 ^ 34)), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (1990657 * (1492993 * (3 ^ 28))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨1179649 * (1990657 * (1492993 * (3 ^ 29))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (2654209 * (1492993 * (3 ^ 31))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (1990657 * (1492993 * (3 ^ 30))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (2654209 * (1990657 * (3 ^ 34))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨5308417 * (1769473 * (1990657 * (3 ^ 34))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (5308417 * (1492993 * (3 ^ 36))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (2654209 * (1990657 * (3 ^ 36))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (5308417 * (1990657 * (3 ^ 39))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (1990657 * (3 ^ 38))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (5308417 * (2654209 * (3 ^ 42))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (2654209 * (3 ^ 41))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1990657 * (3 ^ 44))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (5308417 * (3 ^ 45))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (2654209 * (3 ^ 47))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (3 ^ 46))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (3 ^ 51))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (3 ^ 51))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (2654209 * (1990657 * (1492993 * (3 ^ 43)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (1990657 * (1492993 * (3 ^ 42)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 47)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (2654209 * (1492993 * (3 ^ 45)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (2654209 * (1492993 * (3 ^ 48)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (2654209 * (1990657 * (3 ^ 48)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (2654209 * (1990657 * (3 ^ 51)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (1769473 * (1990657 * (3 ^ 51)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (5308417 * (1769473 * (2654209 * (3 ^ 55)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (2654209 * (1990657 * (3 ^ 53)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1990657 * (3 ^ 56)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (5308417 * (1769473 * (3 ^ 58)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (2654209 * (3 ^ 59)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (3 ^ 59)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (3 ^ 63)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (3 ^ 63)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (3 ^ 68)))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (2654209 * (1990657 * (1492993 * (3 ^ 54))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 58))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (1769473 * (2654209 * (1492993 * (3 ^ 58))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (2654209 * (1990657 * (1492993 * (3 ^ 60))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 61))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 64))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (2654209 * (1492993 * (3 ^ 62))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (1492993 * (3 ^ 66))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (2654209 * (1990657 * (3 ^ 65))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (1990657 * (3 ^ 69))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1990657 * (3 ^ 69))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (2654209 * (3 ^ 72))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (3 ^ 72))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (3 ^ 76))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (3 ^ 76))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (3 ^ 80))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 67)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 72)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 71)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (2654209 * (1990657 * (1492993 * (3 ^ 72)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 72)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 78)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (2654209 * (1492993 * (3 ^ 75)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (1492993 * (3 ^ 79)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 78)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (1990657 * (3 ^ 82)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (3 ^ 82)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (3 ^ 88)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (3 ^ 85)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (2654209 * (3 ^ 89)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (3 ^ 89)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (3 ^ 93)))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 81))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 84))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (3 ^ 84))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 85))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (1990657 * (1492993 * (3 ^ 85))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (1492993 * (3 ^ 89))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (3 ^ 89))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1492993 * (3 ^ 92))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (3 ^ 92))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 95))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 95))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (1990657 * (3 ^ 99))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (1990657 * (3 ^ 99))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (147457 * (3 ^ 105))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (3 ^ 102))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (3 ^ 109))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 92)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (1492993 * (3 ^ 96)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 98)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (1492993 * (3 ^ 99)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 98)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (3 ^ 102)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (3 ^ 102)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (1990657 * (995329 * (3 ^ 106)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (3 ^ 106)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1492993 * (3 ^ 109)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (3 ^ 109)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (3 ^ 112)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (3 ^ 114)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (3 ^ 121)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (3 ^ 118)))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 108))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 105))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 109))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 109))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (1492993 * (3 ^ 113))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (746497 * (3 ^ 113))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (1492993 * (3 ^ 116))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (3 ^ 115))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (3 ^ 119))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (995329 * (3 ^ 121))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (3 ^ 124))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (3 ^ 127))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (3 ^ 128))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (3 ^ 130))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (1990657 * (995329 * (1492993 * (746497 * (3 ^ 117)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 117)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (1492993 * (746497 * (3 ^ 120)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (1492993 * (746497 * (3 ^ 119)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (746497 * (3 ^ 123)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (3 ^ 122)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (331777 * (3 ^ 127)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (995329 * (331777 * (3 ^ 129)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (3 ^ 131)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (3 ^ 134)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (3 ^ 135)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (3 ^ 137)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (3 ^ 140)))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 125))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 128))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (1492993 * (746497 * (3 ^ 126))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (331777 * (746497 * (3 ^ 131))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 130))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (3 ^ 136))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (1492993 * (3 ^ 134))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (3 ^ 139))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (331777 * (3 ^ 142))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (331777 * (3 ^ 143))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (331777 * (3 ^ 145))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (3 ^ 147))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 133)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 137)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 134)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 140)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (1492993 * (746497 * (3 ^ 138)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (746497 * (3 ^ 143)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 142)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 149)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 146)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (3 ^ 152)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (1492993 * (3 ^ 150)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (3 ^ 155)))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 145))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 148))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 145))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 149))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 146))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 153))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 150))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (746497 * (3 ^ 156))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (1492993 * (746497 * (3 ^ 154))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (746497 * (3 ^ 159))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (3 ^ 158))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (12289 * (3 ^ 166))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime12289 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 155)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 156)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 156)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (2654209 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 157)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (147457 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 160)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
  · constructor
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (1990657 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 161)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1990657 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl
    · refine ⟨28311553 * (14155777 * (786433 * (1179649 * (5308417 * (1769473 * (65537 * (2654209 * (147457 * (995329 * (331777 * (1492993 * (18433 * (746497 * (3 ^ 163)))))))))))))), by decide, by decide, ?_⟩
      rw [Nat.totient_mul_of_prime_of_not_dvd prime28311553 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime14155777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime786433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1179649 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime5308417 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1769473 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime65537 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime2654209 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime147457 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime995329 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime331777 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime1492993 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime18433 (by decide)]
      rw [Nat.totient_mul_of_prime_of_not_dvd prime746497 (by decide)]
      rw [Nat.totient_prime_pow Nat.prime_three (by decide)]
      rfl

lemma of_prime_pairs
    (pairs : ∀ L : ℕ, ∃ (S : Finset ℕ) (R : ℕ), S.Nonempty ∧
      ∀ q ∈ S, L < q ∧ 2 < q ∧ q.Prime ∧ q - 1 < S.card * R ∧
        (∃ t h : ℕ, t.Prime ∧ 0 < h ∧ h ≤ 104 ∧ 36 ^ h < t ∧
          q - 1 = 36 ^ h * (t - 1)) ∧
        ∀ r : ℕ, r.Prime → r ∣ q - 1 → r = 2 ∨ r = 3 ∨ R ≤ r) :
    type_of% @Erdos456.erdos_456.parts.iii := by
  apply reduce_to_count
  intro L
  obtain ⟨S, R, hne, hs⟩ := pairs L
  refine ⟨S, R, hne, ?_⟩
  intro q hq
  obtain ⟨hl, hq2, hp, hsize, ⟨t, h, ht, h0, h1, hb, he⟩, rough⟩ := hs q hq
  obtain ⟨hs2, hs3⟩ := scales h h0 h1
  exact ⟨hl, hq2, hp, hsize, scale_cover ht hb he hs2, scale_cover ht hb he hs3, rough⟩

lemma diff_level {X n v i j : ℕ} (hn : n ≤ 2 * X) (hv : X < v) (h : i < j) :
    36 ^ i * n < 36 ^ j * v := by
  calc
    36 ^ i * n < 36 ^ i * (36 * v) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 36 ^ (i + 1) * v := by rw [pow_succ, mul_assoc]
    _ ≤ 36 ^ j * v :=
      Nat.mul_le_mul_right v (Nat.pow_le_pow_right (by decide) h)

lemma rough_form {n R j r : ℕ} (hr : r.Prime) (hd : r ∣ 36 ^ j * n)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → R ≤ p) : r = 2 ∨ r = 3 ∨ R ≤ r := by
  rcases hr.dvd_mul.mp hd with h | h
  · have hr36 : r ∣ (2 * 3) ^ 2 := hr.dvd_of_dvd_pow h
    rcases hr.dvd_mul.mp (hr.dvd_of_dvd_pow hr36) with h2 | h3
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3))
  · exact Or.inr (Or.inr (rough r hr h))

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos456.erdos_456.parts.iii := by
  intro h1 h2 h3 h4
  have hs := h4 h1 h2 h3
  apply of_prime_pairs
  intro L
  obtain ⟨X, R, T, hX, hcard, hT⟩ := hs (L + 36 ^ 104)
  have hlevels : ∀ n ∈ T, ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 105 ∧
      Nat.Prime (36 ^ i * n + 1) ∧ Nat.Prime (36 ^ j * n + 1) :=
    fun n hn => (hT n hn).2.2.2
  choose! i j hij using hlevels
  let Q (n : ℕ) := 36 ^ j n * n + 1
  have hinj : Set.InjOn Q (T : Set ℕ) := by
    intro n hn v hv he
    have h1 := hT n hn
    have h2 := hT v hv
    have heq : 36 ^ j n * n = 36 ^ j v * v := Nat.add_right_cancel he
    rcases lt_trichotomy (j n) (j v) with h | h | h
    · exact ((diff_level h1.2.1 h2.1 h).ne heq).elim
    · rw [h] at heq
      exact Nat.eq_of_mul_eq_mul_left (by positivity) heq
    · exact ((diff_level h2.2.1 h1.1 h).ne heq.symm).elim
  have hne : T.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hcard
    simp at hcard
  refine ⟨T.image Q, R, hne.image Q, ?_⟩
  intro q hq
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨hi, hij', hj, hp, hq'⟩ := hij n hn
  obtain ⟨hx, hu, rough, _⟩ := hT n hn
  have hlo (a : ℕ) : n ≤ 36 ^ a * n :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hjn := hlo (j n)
  have hin := hlo (i n)
  have hsize := lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 36) hj) hu) hcard
  dsimp only [Q]
  rw [Finset.card_image_of_injOn hinj, Nat.add_sub_cancel]
  refine ⟨by omega, by omega, hq', hsize, ?_, fun r hr hd => rough_form hr hd rough⟩
  refine ⟨36 ^ i n * n + 1, j n - i n, hp, by omega, by omega, ?_, ?_⟩
  · have hh : 36 ^ (j n - i n) ≤ 36 ^ 104 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hij'.le]

end OMA.R_Erdos456_erdos_456_parts_iii_R3
