import OMAStatements.S_mo_224351_c2

open OMA.S_mo_224351_c2

private theorem cOutside (n k : ℕ) (h : n / 2 < k) : c n k = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases k with
    | zero => omega
    | succ k => simp [c, h]

private theorem cStep (n k : ℕ) :
    c (n + 1) (k + 1) = (k + 2) * c n (k + 1) + (n - 2 * k) * c n k := by
  by_cases h : (n + 1) / 2 < k + 1
  · have h₁ : n / 2 < k + 1 := by omega
    have h₂ : n - 2 * k = 0 := by omega
    simp [c, h, cOutside n (k + 1) h₁, h₂]
  · have he : n + 1 - 2 * (k + 1) + 1 = n - 2 * k := by omega
    simp only [c, if_neg h, he]

private theorem fullSum (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), c n k * 2 ^ (n - k) = (n + 1).factorial := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 1 ≤ n
    · have hc : c n 0 = 1 := by
        cases n with
        | zero => omega
        | succ n => rfl
      let f (k : ℕ) := (k + 1) * c n k * 2 ^ (n + 1 - k)
      have hs : (∑ k ∈ Finset.range (n + 1), f (k + 1)) + f 0 =
          ∑ k ∈ Finset.range (n + 1), f k := by
        rw [← Finset.sum_range_succ' f, Finset.sum_range_succ f]
        have hz : c n (n + 1) = 0 := cOutside _ _ (by omega)
        simp [f, hz]
      have hf (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
          f k = 2 * (k + 1) * (c n k * 2 ^ (n - k)) := by
        have he : n + 1 - k = n - k + 1 := by
          have := Finset.mem_range.mp hk
          omega
        simp only [f, he, pow_succ]
        ring
      calc
        _ = (∑ k ∈ Finset.range (n + 1),
              (f (k + 1) + (n - 2 * k) * (c n k * 2 ^ (n - k)))) + f 0 := by
          rw [Finset.sum_range_succ']
          congr 1
          · apply Finset.sum_congr rfl
            intro k hk
            simp only [cStep, f, Nat.add_sub_add_right]
            ring
          · simp [f, hc, c]
        _ = ∑ k ∈ Finset.range (n + 1),
              (f k + (n - 2 * k) * (c n k * 2 ^ (n - k))) := by
          simp only [Finset.sum_add_distrib]
          rw [add_right_comm, hs]
        _ = ∑ k ∈ Finset.range (n + 1), (n + 2) * (c n k * 2 ^ (n - k)) := by
          apply Finset.sum_congr rfl
          intro k hk
          by_cases hout : n / 2 < k
          · simp [hf k hk, cOutside n k hout]
          · rw [hf k hk, ← add_mul]
            have he : 2 * (k + 1) + (n - 2 * k) = n + 2 := by omega
            rw [he]
        _ = _ := by rw [← Finset.mul_sum, ih hn', Nat.factorial_succ (n + 1)]
    · have : n = 0 := by omega
      subst n
      simp [Finset.sum_range_succ, c, Nat.factorial]

private theorem weightedFact (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n / 2 + 1), c n k * 2 ^ (n - k) = (n + 1).factorial := by
  rw [← fullSum n hn]
  apply Finset.sum_subset
  · apply Finset.range_mono
    omega
  · intro k hk h
    have hh : n / 2 < k := by
      simp only [Finset.mem_range] at h
      omega
    simp [cOutside n k hh]

private theorem oddStep (m : ℕ) :
    oddDoubleFact (m + 1) = oddDoubleFact m * (2 * m + 1) := by
  exact Finset.prod_range_succ _ _

private theorem oddFact (m : ℕ) : 2 ^ m * m.factorial * oddDoubleFact m = (2 * m).factorial := by
  induction m with
  | zero => simp [oddDoubleFact]
  | succ m ih =>
    have he : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [he, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), ← ih,
      pow_succ, Nat.factorial_succ, oddStep]
    ring

private theorem oddShift (a b : ℕ) :
    2 ^ b * oddDoubleFact a ≤ 2 * oddDoubleFact (a + b) := by
  induction b with
  | zero => simp; omega
  | succ b ih =>
    by_cases h : a + b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a
      subst b
      simp [oddStep, oddDoubleFact]
    · rw [pow_succ, Nat.add_succ, oddStep]
      calc
        _ = (2 ^ b * oddDoubleFact a) * 2 := by ring
        _ ≤ (2 * oddDoubleFact (a + b)) * 2 := Nat.mul_le_mul_right _ ih
        _ ≤ (2 * oddDoubleFact (a + b)) * (2 * (a + b) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring

private theorem oddBound (m : ℕ) : oddDoubleFact m ≤ 2 ^ m * m.factorial := by
  induction m with
  | zero => simp [oddDoubleFact]
  | succ m ih =>
    rw [oddStep, pow_succ, Nat.factorial_succ]
    calc
      _ ≤ (2 ^ m * m.factorial) * (2 * m + 1) := Nat.mul_le_mul_right _ ih
      _ ≤ (2 ^ m * m.factorial) * (2 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_224351_c2.main := by
  refine ⟨weightedFact, oddFact, ?_, ?_⟩
  · intro p hp
    have hf : ∑ k ∈ Finset.range (p + 1), c (2 * p) k * 2 ^ (2 * p - k) =
        (2 * p + 1).factorial := by
      have he : (2 * p) / 2 = p := by omega
      simpa only [he] using weightedFact (2 * p) (by omega)
    rw [← hf, weightedSum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkp : k ≤ p := by have := Finset.mem_range.mp hk; omega
    have he : 2 * p - k + k = p + p := by omega
    have hpow : 4 ^ p = 2 ^ (2 * p - k) * 2 ^ k := by
      rw [← pow_add, he, pow_add]
      simpa using (mul_pow (2 : ℕ) 2 p)
    rw [hpow]
    calc
      _ = (c (2 * p) k * 2 ^ (2 * p - k)) * (2 ^ k * oddDoubleFact (p - k)) := by ring
      _ ≤ (c (2 * p) k * 2 ^ (2 * p - k)) * (2 * oddDoubleFact p) :=
        Nat.mul_le_mul_left _ (by simpa [Nat.sub_add_cancel hkp] using oddShift (p - k) k)
      _ = _ := by ring
  · intro p hp
    have hf : ∑ k ∈ Finset.range (p + 1), c (2 * p) k * 2 ^ (2 * p - k) =
        (2 * p + 1).factorial := by
      have he : (2 * p) / 2 = p := by omega
      simpa only [he] using weightedFact (2 * p) (by omega)
    constructor
    · have hc : c (2 * p) 0 = 1 := by
        have he : 2 * p = (2 * p - 1) + 1 := by omega
        rw [he]
        rfl
      simpa [weightedSum, hc] using
        (Finset.single_le_sum (f := fun k => c (2 * p) k * oddDoubleFact (p - k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ p)))
    · rw [← hf, weightedSum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hkp : k ≤ p := by have := Finset.mem_range.mp hk; omega
      have he : p + (p - k) = 2 * p - k := by omega
      calc
        _ ≤ 2 ^ p * (c (2 * p) k * (2 ^ (p - k) * (p - k).factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (oddBound _))
        _ ≤ 2 ^ p * (c (2 * p) k * (2 ^ (p - k) * p.factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.sub_le _ _))))
        _ = _ := by rw [← he, pow_add]; ring
