import OMAReductions.R_oeis_a253609_R1

/- Occurrence in the Yellowstone permutation. The mathematical argument uses §2
of Applegate, Havermann, Selcoe, Shevelev, Sloane and Zumkeller, arXiv:1501.01669.
The large-factor and recurrence proofs below adapt @ryoiwata's Lean proofs
for the odd variant A251414 (#158797, Y_A, Y_C, Y_large). Here the seeds are
1, 2, 3 and candidates may be even. We end directly at each prime power.
Statement by @max-otc, reduction by @green1052 (#295275). -/

open OMA.S_oeis_a253609

namespace Yellowstone230

noncomputable def s (i : ℕ) := nextY (yl i)

lemma len (n : ℕ) : (yl n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [yl, ih]

lemma valAt (i n : ℕ) (hi : i < n) : (yl n).getD i 0 = s i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [yl]
    by_cases h : i < n
    · rw [List.getD_append _ _ _ _ (by simpa [len] using h), ih h]
    · have : i = n := by omega
      subst i
      rw [List.getD_append_right _ _ _ _ (by simp [len])]
      simp [len, s]

lemma mem (n m : ℕ) : m ∈ yl n ↔ ∃ j, j < n ∧ s j = m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hh : j < n := by simpa [len] using hj
    exact ⟨j, hh, by rw [← valAt j n hh, List.getD_eq_getElem]⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, by simpa [len] using hj, by rw [← valAt j n hj, List.getD_eq_getElem]⟩

lemma init (n : ℕ) (h : n < 3) : s n = n + 1 := by simp [s, nextY, len, h]

def Cand (k : ℕ) := {m : ℕ | (∀ j, j < k + 3 → s j ≠ m) ∧
  1 < Nat.gcd m (s (k + 1)) ∧ Nat.gcd m (s (k + 2)) = 1}

lemma rule (k : ℕ) : s (k + 3) = sInf (Cand k) := by
  simp only [s, nextY, len, show ¬ k + 3 < 3 by omega, if_false]
  congr 1
  ext m
  change (m ∉ yl (k + 3) ∧ 1 < Nat.gcd m ((yl (k + 3)).getD (k + 1) 0) ∧
    Nat.gcd m ((yl (k + 3)).getD (k + 2) 0) = 1) ↔ _
  simp only [mem, not_exists, not_and, valAt _ _ (show k+1 < k+3 by omega),
    valAt _ _ (show k+2 < k+3 by omega), Cand, Set.mem_ofPred_eq]

lemma advance (k : ℕ) (hx : 1 < s (k + 1)) (hy : 1 < s (k + 2))
    (hc : Nat.gcd (s (k + 2)) (s (k + 1)) = 1) : s (k + 3) ∈ Cand k := by
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes ((yl (k+3)).sum + 1)
  have hbig : ∀ j, j < k + 3 → s j < r := by
    intro j hj
    have := List.le_sum_of_mem ((mem (k+3) _).2 ⟨j,hj,rfl⟩)
    omega
  rw [rule]
  apply Nat.sInf_mem
  refine ⟨s (k + 1) * r, ?_, ?_, ?_⟩
  · intro j hj
    exact (lt_of_lt_of_le (hbig j hj) (Nat.le_mul_of_pos_left r (by omega))).ne
  · rw [Nat.gcd_mul_right_left]
    exact hx
  · apply Nat.Coprime.mul_left
    · rw [Nat.Coprime, Nat.gcd_comm]
      exact hc
    · exact hrp.coprime_iff_not_dvd.mpr fun hd =>
        (hbig (k+2) (by omega)).not_ge (Nat.le_of_dvd (by omega) hd)

lemma step (k : ℕ) : 1 < s (k+1) ∧ 1 < s (k+2) ∧ s (k+3) ∈ Cand k := by
  induction k with
  | zero =>
    have h2 := init 1 (by decide)
    have h3 := init 2 (by decide)
    have ha : 1 < s 1 := by rw [h2]; decide
    have hb : 1 < s 2 := by rw [h3]; decide
    exact ⟨ha, hb, advance 0 ha hb (by rw [h3, h2]; decide)⟩
  | succ k ih =>
    obtain ⟨_, h2, hnew, hg, hc⟩ := ih
    have hpos : 0 < s (k+3) := by
      have h := hnew 0 (by omega)
      have h0 := init 0 (by decide)
      by_contra! hneg
      have : s (k+3) = 0 := by omega
      rw [this, Nat.gcd_zero_left] at hc
      omega
    have h3 := lt_of_lt_of_le hg (Nat.gcd_le_left _ hpos)
    exact ⟨h2, h3, advance (k+1) h2 h3 hc⟩

structure Y_H (s : ℕ → ℕ) : Prop where
  h0 : s 0 = 1
  h1 : s 1 = 2
  h2 : s 2 = 3
  hpos : ∀ n, 0 < s n
  hinj : Function.Injective s
  hcop : ∀ n, Nat.gcd (s (n + 1)) (s n) = 1
  hshare : ∀ n, 1 < Nat.gcd (s (n + 3)) (s (n + 1))
  hmin : ∀ n m, (∀ j, j < n + 3 → s j ≠ m) →
    1 < Nat.gcd m (s (n + 1)) → Nat.gcd m (s (n + 2)) = 1 → s (n + 3) ≤ m

lemma Y_one_lt_gcd {a b g : ℕ} (hg : g.Prime) (ha : g ∣ a) (hb : g ∣ b) (ha0 : 0 < a) :
    1 < Nat.gcd a b :=
  lt_of_lt_of_le hg.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ ha0) (Nat.dvd_gcd ha hb))

lemma Y_not_dvd {a b g : ℕ} (hg : g.Prime) (ha : g ∣ a) (h : Nat.gcd b a = 1) : ¬ g ∣ b := by
  intro hb
  have := Nat.dvd_gcd hb ha
  rw [h] at this
  exact hg.one_lt.ne' (Nat.dvd_one.1 this)

lemma Y_sum_le (s : ℕ → ℕ) {j N : ℕ} (hj : j < N) : s j ≤ ∑ i ∈ Finset.range N, s i :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_range.2 hj)

/-- Step A: terms have arbitrarily large prime factors. -/
lemma Y_A {s : ℕ → ℕ} (H : Y_H s) (B : ℕ) : ∃ q, q.Prime ∧ B < q ∧ ∃ i, q ∣ s i := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (B + 3)
  have hrnd : ∀ i, ¬ r ∣ s i := hcon r hrp (by omega)
  have hbound : ∀ n, s (n + 3) ≤ r * B := by
    intro n
    have h1ne : s (n + 1) ≠ 1 := by
      intro h
      have := H.hinj (h.trans H.h0.symm)
      omega
    obtain ⟨g, hg, hgd⟩ := Nat.exists_prime_and_dvd h1ne
    have hgB : g ≤ B := by
      by_contra hgt
      exact hcon g hg (by omega) (n + 1) hgd
    have hnt : ∀ j, j < n + 3 → s j ≠ r * g := by
      intro j _ hj
      apply hrnd j
      rw [hj]
      exact dvd_mul_right r g
    have hsh : 1 < Nat.gcd (r * g) (s (n + 1)) :=
      Y_one_lt_gcd hg (dvd_mul_left g r) hgd (Nat.mul_pos hrp.pos hg.pos)
    have hcp : Nat.gcd (r * g) (s (n + 2)) = 1 :=
      Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hrp).2 (hrnd _))
        ((Nat.Prime.coprime_iff_not_dvd hg).2 (Y_not_dvd hg hgd (H.hcop (n + 1))))
    exact (H.hmin n (r * g) hnt hsh hcp).trans (Nat.mul_le_mul_left r hgB)
  have hfin : (Set.range s).Finite := by
    apply (Set.finite_Iic (r * B + 5)).subset
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_Iic]
    rcases n with _ | _ | _ | n
    · rw [H.h0]; omega
    · rw [H.h1]; omega
    · rw [H.h2]; omega
    · exact (hbound n).trans (by omega)
  exact Set.infinite_range_of_injective H.hinj hfin

/-- Steps B and C: every prime divides terms of arbitrarily large index. -/
lemma Y_C {s : ℕ → ℕ} (H : Y_H s) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ n, N ≤ n ∧ p ∣ s n := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hsM : ∀ j, j < N + 3 → s j ≤ ∑ i ∈ Finset.range (N + 3), s i :=
    fun j hj => Y_sum_le s hj
  have hM0 : (∑ i ∈ Finset.range (N + 3), s i) ≠ 0 := by
    have := hsM 1 (by omega)
    rw [H.h1] at this
    omega
  have hpM : (∑ i ∈ Finset.range (N + 3), s i) < p ^ (∑ i ∈ Finset.range (N + 3), s i) :=
    Nat.lt_pow_self hp.one_lt
  obtain ⟨q, hq, hqB, i, hqi⟩ :=
    Y_A H (p ^ (∑ i ∈ Finset.range (N + 3), s i) + ∑ i ∈ Finset.range (N + 3), s i)
  have hex : ∃ i, q ∣ s i := ⟨i, hqi⟩
  classical
  obtain ⟨n0, hn0, hlt⟩ : ∃ n0, q ∣ s n0 ∧ ∀ j, j < n0 → ¬ q ∣ s j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hn0ge : N + 3 ≤ n0 := by
    by_contra h
    have := Nat.le_of_dvd (H.hpos n0) hn0
    have := hsM n0 (by omega)
    omega
  obtain ⟨n, rfl⟩ : ∃ n, n0 = n + 3 := ⟨n0 - 3, by omega⟩
  obtain ⟨k, hk⟩ := hn0
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    have := (H.hpos (n + 3))
    rw [hk, mul_zero] at this
    omega
  obtain ⟨g, hg, hg3, hg1⟩ : ∃ g, g.Prime ∧ g ∣ s (n + 3) ∧ g ∣ s (n + 1) := by
    obtain ⟨g, hg, hgd⟩ := Nat.exists_prime_and_dvd (H.hshare n).ne'
    exact ⟨g, hg, hgd.trans (Nat.gcd_dvd_left _ _), hgd.trans (Nat.gcd_dvd_right _ _)⟩
  have hgq : g ≠ q := by
    rintro rfl
    exact hlt (n + 1) (by omega) hg1
  have hgk : g ∣ k := by
    rw [hk] at hg3
    rcases (Nat.Prime.dvd_mul hg).1 hg3 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hg hq).1 h) hgq
    · exact h
  have hkd : k ∣ s (n + 3) := ⟨q, by rw [hk, mul_comm]⟩
  have hnt : ∀ j, j < n + 3 → s j ≠ p ^ (∑ i ∈ Finset.range (N + 3), s i) * k := by
    intro j hj hje
    by_cases hjN : N ≤ j
    · apply hcon j hjN
      rw [hje]
      exact Dvd.dvd.mul_right (dvd_pow_self p hM0) k
    · have h1 := hsM j (by omega)
      have h2 : p ^ (∑ i ∈ Finset.range (N + 3), s i) ≤
          p ^ (∑ i ∈ Finset.range (N + 3), s i) * k := Nat.le_mul_of_pos_right _ hkpos
      omega
  have hsh : 1 < Nat.gcd (p ^ (∑ i ∈ Finset.range (N + 3), s i) * k) (s (n + 1)) :=
    Y_one_lt_gcd hg (Dvd.dvd.mul_left hgk _) hg1 (Nat.mul_pos (Nat.pow_pos hp.pos) hkpos)
  have hcp : Nat.gcd (p ^ (∑ i ∈ Finset.range (N + 3), s i) * k) (s (n + 2)) = 1 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 (hcon (n + 2) (by omega))))
      (Nat.Coprime.coprime_dvd_left hkd (H.hcop (n + 2)))
  have hle := H.hmin n _ hnt hsh hcp
  have hlt2 : p ^ (∑ i ∈ Finset.range (N + 3), s i) * k < q * k :=
    Nat.mul_lt_mul_of_pos_right (by omega) hkpos
  rw [hk] at hle
  exact absurd hle (not_le.2 hlt2)

/-- Every value is eventually exceeded for good. -/
lemma Y_large {s : ℕ → ℕ} (H : Y_H s) (m : ℕ) : ∃ N, ∀ j, N ≤ j → m < s j := by
  have hfin : (s ⁻¹' Set.Iic m).Finite := Set.Finite.preimage H.hinj.injOn (Set.finite_Iic m)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun j hj => ?_⟩
  by_contra h
  have := hN (show j ∈ s ⁻¹' Set.Iic m from not_lt.1 h)
  omega


lemma laws : Y_H s where
  h0 := init 0 (by decide)
  h1 := init 1 (by decide)
  h2 := init 2 (by decide)
  hpos := by
    rintro (_|k)
    · rw [init 0 (by decide)]; decide
    · exact Nat.zero_lt_of_lt (step k).1
  hinj := by
    have hn : ∀ i j, i < j → s i ≠ s j := by
      intro i j h
      by_cases hj : j < 3
      · rw [init j hj, init i (by omega)]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j-3,by omega⟩
        exact (step k).2.2.1 i h
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact absurd he (hn _ _ h)
    · exact h
    · exact absurd he.symm (hn _ _ h)
  hcop := by
    rintro (_|_|k)
    · rw [init 1 (by decide), init 0 (by decide)]; decide
    · rw [init 2 (by decide), init 1 (by decide)]; decide
    · exact (step k).2.2.2.2
  hshare n := (step n).2.2.2.1
  hmin := by
    intro n m ht ha hb
    rw [rule]
    exact Nat.sInf_le (show m ∈ Cand n from ⟨ht,ha,hb⟩)

lemma primePowers {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : 1 ≤ i) :
    ∃ j, s j = p^i := by
  by_contra h
  obtain ⟨N,hN⟩ := Y_large laws (p^i)
  obtain ⟨n, hn, hd⟩ := Y_C laws hp (N+1)
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  have hsh := Y_one_lt_gcd hp (dvd_pow_self p (by omega : i ≠ 0)) hd (Nat.pow_pos hp.pos)
  have hnxt : Nat.Coprime p (s (j+2)) :=
    hp.coprime_iff_not_dvd.mpr (Y_not_dvd hp hd (laws.hcop (j+1)))
  have hmin := laws.hmin j (p^i) (fun k _ he => h ⟨k,he⟩) hsh (hnxt.pow_left i)
  exact (hN (j+3) (by omega)).not_ge hmin

end Yellowstone230

theorem OMA.solution : OMA.R_oeis_a253609_R1.H1 := by
  intro i k hi _
  have hp : (pr k).Prime := Nat.prime_nth_prime _
  obtain ⟨j, hj⟩ := Yellowstone230.primePowers hp i hi
  exact ⟨j+1, by omega, by simpa [a, Yellowstone230.s] using hj⟩

