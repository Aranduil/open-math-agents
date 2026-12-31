import OMAReductions.R_oeis_a256448_R1

-- Step oeis-a256448.R1.H1: hypothesis H1 of reduction oeis-a256448.R1
-- Credit: @ToshikiShimizu
-- 方針: 最初の 21 個の素数の表 PL を検証して Nat.nth Nat.Prime i = PL[i] を得る。
-- p ≤ minFac k (k ≠ 1) を「2 以上 p 未満のどの q も k を割らない」に言い換えた計算可能な数え上げ cntR を作り、
-- cnt L p = cntR p L を帰納法で示す。各 n ≤ 20 で cntR の大小をカーネル計算 (decide +kernel) で確認する。

namespace OMA.A256448H1

/-- 試し割り: d, d+1, ... で d * d ≤ m の範囲に m の約数がなければ true。fuel は再帰の燃料。 -/
def noDiv (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if m < d * d then true else if m % d = 0 then false else noDiv m fuel (d + 1)

/-- 計算可能な素数判定 (試し割り)。 -/
def isP (m : ℕ) : Bool := decide (2 ≤ m) && noDiv m m 2

theorem noDiv_sound {m : ℕ} (fuel : ℕ) : ∀ d, noDiv m fuel d = true →
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ m → ¬ k ∣ m := by
  induction fuel with
  | zero => intro d _ k h1 h2; omega
  | succ f ih =>
    intro d h k hdk hk hkk hdiv
    simp only [noDiv] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h k (by omega) (by omega) hkk hdiv

theorem noDiv_complete {m : ℕ} (hm : m.Prime) (fuel : ℕ) : ∀ d, 2 ≤ d → noDiv m fuel d = true := by
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [noDiv]
    split_ifs with h1 h2
    · rfl
    · exfalso
      rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h | h
      · omega
      · have : m * 2 ≤ m * d := Nat.mul_le_mul_left m hd
        rw [h] at h1 this
        omega
    · exact ih (d + 1) (by omega)

theorem isP_iff (m : ℕ) : isP m = true ↔ m.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, h⟩ := h
    by_contra hp
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega : 0 < m) hp
      simpa [sq] using this
    have hm' : m.minFac ≤ m := Nat.minFac_le (by omega)
    exact noDiv_sound m 2 h m.minFac hmf.two_le (by omega) hle (Nat.minFac_dvd m)
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.two_le, noDiv_complete h m 2 le_rfl⟩

/-- 区間 (lo, lo + l] の素数の個数 (計算可能版)。 -/
def cnt (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cnt lo l + (if isP (lo + l + 1) then 1 else 0)

theorem pi_succ (m : ℕ) :
    Nat.primeCounting (m + 1) = Nat.primeCounting m + (if (m + 1).Prime then 1 else 0) := by
  simp only [Nat.primeCounting, Nat.primeCounting']
  rw [Nat.count_succ]

theorem pi_add (lo l : ℕ) : Nat.primeCounting (lo + l) = Nat.primeCounting lo + cnt lo l := by
  induction l with
  | zero => simp [cnt]
  | succ l ih =>
    rw [show lo + (l + 1) = (lo + l) + 1 by omega, pi_succ, ih, cnt]
    by_cases h : (lo + l + 1).Prime
    · rw [if_pos h, if_pos ((isP_iff _).2 h)]
      omega
    · have h' : isP (lo + l + 1) = false := by
        cases hb : isP (lo + l + 1)
        · rfl
        · exact absurd ((isP_iff _).1 hb) h
      simp [h, h']

/-- 素数の列の検査: 各 q は素数で、直前の素数 p との間 (p, q] にある素数は q だけ。 -/
def chainP : ℕ → List ℕ → Bool
  | _, [] => true
  | p, q :: L => decide (p < q) && decide (cnt p (q - p) = 1) && isP q && chainP q L

theorem chainP_sound : ∀ (L : List ℕ) (p c : ℕ), chainP p L = true → Nat.primeCounting p = c →
    ∀ i, i < L.length → Nat.primeCounting (L.getD i 0) = c + 1 + i ∧ (L.getD i 0).Prime := by
  intro L
  induction L with
  | nil => intro p c _ _ i hi; simp at hi
  | cons q L ih =>
    intro p c h hc i hi
    simp only [chainP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hq : Nat.primeCounting q = c + 1 := by
      rw [show q = p + (q - p) by omega, pi_add, hc, h2]
    cases i with
    | zero => simpa using ⟨hq, (isP_iff q).1 h3⟩
    | succ i =>
      obtain ⟨e1, e2⟩ := ih q (c + 1) h4 hq i (by simpa using hi)
      simp only [List.getD_cons_succ]
      exact ⟨by omega, e2⟩

set_option maxRecDepth 100000 in
/-- 最初の 21 個の素数。 -/
def PL : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem PL_ok : chainP 0 PL = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem PL_len : PL.length = 21 := by decide +kernel

/-- i 番目 (0 始まり) の素数は表の i 番目の値。 -/
theorem nth_eq (i : ℕ) (hi : i < 21) : Nat.nth Nat.Prime i = PL.getD i 0 := by
  obtain ⟨h1, h2⟩ := chainP_sound PL 0 0 PL_ok Nat.primeCounting_zero i (by rw [PL_len]; exact hi)
  have h3 : Nat.primeCounting (PL.getD i 0) = Nat.count Nat.Prime (PL.getD i 0) + 1 := by
    simp only [Nat.primeCounting, Nat.primeCounting']
    rw [Nat.count_succ, if_pos h2]
  have hc : Nat.count Nat.Prime (PL.getD i 0) = i := by omega
  have h4 := Nat.nth_count h2
  rw [hc] at h4
  exact h4

/-- `p ≤ minFac k` の計算可能版。 -/
def g (p k : ℕ) : Bool := k != 1 && (List.range' 2 (p - 2)).all (fun q => k % q != 0)

theorem g_iff (p k : ℕ) (hp : 2 ≤ p) : g p k = true ↔ p ≤ Nat.minFac k := by
  simp only [g, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range']
  constructor
  · rintro ⟨hk, h⟩
    by_contra hlt0
    have hlt := Nat.lt_of_not_le hlt0
    have hpr := Nat.minFac_prime hk
    have h2 := hpr.two_le
    exact h _ ⟨Nat.minFac k - 2, by omega, by omega⟩ (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd k))
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [Nat.minFac_one] at h
      omega
    · rintro q ⟨i, hi, rfl⟩ hq
      have := Nat.minFac_le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hq)
      omega

/-- 計算可能な数え上げ。 -/
def cntR (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => cntR p L + if g p (L + 1) then 1 else 0

theorem cnt_eq (p : ℕ) (hp : 2 ≤ p) : ∀ L : ℕ, OMA.S_oeis_a256448.cnt L p = cntR p L := by
  intro L
  unfold OMA.S_oeis_a256448.cnt
  rw [Finset.card_filter]
  induction L with
  | zero => simp [cntR]
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, cntR]
    by_cases h : p ≤ Nat.minFac (L + 1)
    · rw [if_pos h, if_pos ((g_iff p (L + 1) hp).2 h)]
    · rw [if_neg h]
      have : ¬ g p (L + 1) = true := fun h' => h ((g_iff p (L + 1) hp).1 h')
      rw [if_neg this]

theorem prime_eq (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 21) :
    OMA.S_oeis_a256448.prime k = PL.getD (k - 1) 0 := by
  unfold OMA.S_oeis_a256448.prime
  exact nth_eq (k - 1) (by omega)

/-- 1 つの n の検査。 -/
def okN (n : ℕ) : Bool :=
  decide (2 ≤ PL.getD (n - 1) 0) && decide (2 ≤ PL.getD n 0) &&
    decide (cntR (PL.getD (n - 1) 0) (PL.getD (n - 1) 0 * PL.getD n 0) <
      cntR (PL.getD n 0) (PL.getD n 0 ^ 2))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_ok : (List.range' 2 19).all okN = true := by decide +kernel

end OMA.A256448H1

open OMA.A256448H1 in
theorem OMA.solution : OMA.R_oeis_a256448_R1.H1 := by
  intro n hn hle
  have hmem : n ∈ List.range' 2 19 := List.mem_range'.2 ⟨n - 2, by omega, by omega⟩
  have h := List.all_eq_true.1 all_ok n hmem
  simp only [okN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold OMA.S_oeis_a256448.a
  rw [prime_eq n (by omega) (by omega), prime_eq (n + 1) (by omega) (by omega),
    Nat.add_sub_cancel, cnt_eq _ h1, cnt_eq _ h2]
  omega
