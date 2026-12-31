import OMAStatements.S_oeis_a397434

open Finset OMA.S_oeis_a397434

private def S (k t : ℕ) : ℕ := ∑ m ∈ range (k + 1), if t ≤ m then k.choose m else 0

private lemma luc (x y : ℕ) : x.choose y % 2 = ((x % 2).choose (y % 2) * (x / 2).choose (y / 2)) % 2 :=
  letI := Fact.mk Nat.prime_two; Choose.choose_modEq_choose_mod_mul_choose_div_nat

private lemma l00 (c b : ℕ) : (2 * c).choose (2 * b) % 2 = c.choose b % 2 := by rw [luc]; simp
private lemma l10 (c b : ℕ) : (2 * c + 1).choose (2 * b) % 2 = c.choose b % 2 := by rw [luc]; simp [Nat.add_div, Nat.add_mod]
private lemma l01 (c b : ℕ) : (2 * c).choose (2 * b + 1) % 2 = 0 := by rw [luc]; simp [Nat.add_mod]
private lemma l11 (c b : ℕ) : (2 * c + 1).choose (2 * b + 1) % 2 = c.choose b % 2 := by rw [luc]; simp [Nat.add_div, Nat.add_mod]

theorem OMA.solution : type_of% @OMA.S_oeis_a397434.main := by
  have Spar : ∀ k t, S (k + 1) (t + 1) % 2 = k.choose t % 2 := fun k t => by
    have hsp : S k t = k.choose t + S k (t + 1) := by
      unfold S
      rw [sum_congr rfl fun m _ => show (if t ≤ m then k.choose m else 0) =
          (if t = m then k.choose m else 0) + (if t + 1 ≤ m then k.choose m else 0) by split_ifs <;> omega,
        sum_add_distrib, sum_ite_eq]
      split_ifs with h
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by simp at h; omega)]
    have hsh : (∑ m ∈ range (k + 1), if t ≤ m then k.choose (m + 1) else 0) = S k (t + 1) := by
      unfold S
      rw [sum_range_succ' (fun m => if t + 1 ≤ m then k.choose m else 0), sum_range_succ]
      simp only [show ¬(t + 1 ≤ 0) by omega, if_false, add_zero]
      rw [Nat.choose_eq_zero_of_lt (by omega : k < k + 1)]; simp
    have h1 : S (k + 1) (t + 1) = S k t + ∑ m ∈ range (k + 1), if t ≤ m then k.choose (m + 1) else 0 := by
      unfold S
      rw [sum_range_succ' (fun m => if t + 1 ≤ m then (k + 1).choose m else 0)]
      simp only [show ¬(t + 1 ≤ 0) by omega, if_false, add_zero]
      rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_
      by_cases h : t ≤ m <;> simp [h, Nat.choose_succ_succ']
    rw [h1, hsh, hsp]; omega
  have m2 : ∀ n, 1 ≤ n → monomials n = ∑ i ∈ range n, n.choose (i + 1) * (i.choose ((n + 1) / 2 - 1) % 2) := fun n hn => by
    have meq : monomials n = ∑ k ∈ range (n + 1), n.choose k * (S k ((n + 1) / 2) % 2) := by
      unfold monomials
      have ceq : ∀ (t : ℕ) (s : Finset (Fin n)), coefficient t s = S s.card t % 2 := fun t s => by
        unfold coefficient S; rw [sum_powerset_apply_card (fun m => if t ≤ m then 1 else 0)]; simp [mul_ite]
      simp_rw [ceq]; rw [sum_powerset_apply_card (fun m => S m ((n + 1) / 2) % 2)]; simp
    rw [meq, sum_range_succ']
    obtain ⟨t, ht⟩ : ∃ t, (n + 1) / 2 = t + 1 := ⟨(n + 1) / 2 - 1, by omega⟩
    rw [ht, show S 0 (t + 1) = 0 by simp [S]]
    simp only [Nat.zero_mod, mul_zero, add_zero, Spar, show t + 1 - 1 = t by omega]
  have mK : ∀ n K, 1 ≤ n → n ≤ 2 * K → monomials n =
      ∑ c ∈ range K, (n.choose (2 * c + 1) * ((2 * c).choose ((n + 1) / 2 - 1) % 2) +
        n.choose (2 * c + 2) * ((2 * c + 1).choose ((n + 1) / 2 - 1) % 2)) := fun n K hn hK => by
    have er : ∀ d, (∑ i ∈ range (n + d), n.choose (i + 1) * (i.choose ((n + 1) / 2 - 1) % 2)) =
        ∑ i ∈ range n, n.choose (i + 1) * (i.choose ((n + 1) / 2 - 1) % 2) := fun d => by
      induction d with
      | zero => rfl
      | succ d ih => rw [← add_assoc, sum_range_succ, ih, Nat.choose_eq_zero_of_lt (by omega : n < n + d + 1)]; simp
    have ps : ∀ (f : ℕ → ℕ) (M : ℕ), (∑ i ∈ range (2 * M), f i) = ∑ c ∈ range M, (f (2 * c) + f (2 * c + 1)) := fun f M => by
      induction M with
      | zero => simp
      | succ M ih => rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
    rw [m2 n hn, ← er (2 * K - n), show n + (2 * K - n) = 2 * K by omega, ps]
  have cA : ∀ r, monomials (2 * r + 1) < monomials (2 * r + 2) := fun r => by
    rw [m2 _ (by omega), m2 _ (by omega), sum_range_succ _ (2 * r + 1)]
    simp only [show (2 * r + 1 + 1) / 2 - 1 = r by omega, show (2 * r + 2 + 1) / 2 - 1 = r by omega]
    refine lt_of_lt_of_le (sum_lt_sum (fun i _ => Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))) ?_) (Nat.le_add_right _ _)
    refine ⟨r, by simp; omega, ?_⟩
    simp only [Nat.choose_self, Nat.one_mod, mul_one]; rw [Nat.choose_succ_succ' (2 * r + 1) r]
    have : 0 < (2 * r + 1).choose r := Nat.choose_pos (by omega); omega
  intro n hn
  obtain ⟨q, hq⟩ : ∃ q, n = 4 * q + n % 4 := ⟨n / 4, by omega⟩
  have h4 : n % 4 < 4 := Nat.mod_lt _ (by omega)
  interval_cases h : n % 4
  · obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
    rw [hq, show 4 * (b + 1) + 0 = 4 * b + 4 by ring, show 4 * b + 4 + 1 = 4 * b + 5 by ring]
    suffices monomials (4 * b + 4) < monomials (4 * b + 5) by simp; omega
    set K := 2 * b + 3; set N := 4 * b + 4; set w : ℕ → ℕ := fun c => c.choose (b + 1) % 2
    rw [mK (4 * b + 4) K (by omega) (by omega), mK (4 * b + 5) K (by omega) (by omega)]
    simp only [show (4 * b + 4 + 1) / 2 - 1 = 2 * b + 1 by omega, show (4 * b + 5 + 1) / 2 - 1 = 2 * b + 2 by omega,
      show 2 * b + 2 = 2 * (b + 1) by ring, l00, l10, l01, l11]
    have hR : ∀ c, (4 * b + 5).choose (2 * c + 1) * w c + (4 * b + 5).choose (2 * c + 2) * w c =
        (N.choose (2 * c) + N.choose (2 * c + 2)) * w c + 2 * (N.choose (2 * c + 1) * w c) := fun c => by
      rw [show 4 * b + 5 = N + 1 by omega, Nat.choose_succ_succ' N (2 * c), Nat.choose_succ_succ' N (2 * c + 1)]; ring
    have hL : ∀ c, N.choose (2 * c + 1) * 0 + N.choose (2 * c + 2) * (c.choose b % 2) ≤
        N.choose (2 * c + 2) * w c + N.choose (2 * (c + 1)) * w (c + 1) := fun c => by
      have hp : (c + 1).choose (b + 1) = c.choose b + c.choose (b + 1) := Nat.choose_succ_succ' c b
      have : c.choose b % 2 ≤ w c + w (c + 1) := by simp only [w, hp]; omega
      rw [show 2 * (c + 1) = 2 * c + 2 by ring]; nlinarith [Nat.zero_le (N.choose (2 * c + 2))]
    have hsh : (∑ c ∈ range K, N.choose (2 * (c + 1)) * w (c + 1)) ≤ ∑ c ∈ range K, N.choose (2 * c) * w c := by
      have := sum_range_succ' (fun c => N.choose (2 * c) * w c) K
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : N < 2 * K)] at this
      simp only [zero_mul, add_zero] at this; rw [this]; exact Nat.le_add_right _ _
    have hS : (∑ c ∈ range K, (N.choose (2 * c + 1) * 0 + N.choose (2 * c + 2) * (c.choose b % 2))) ≤
        ∑ c ∈ range K, (N.choose (2 * c) + N.choose (2 * c + 2)) * w c :=
      (sum_le_sum fun c _ => hL c).trans <| (sum_add_distrib.le.trans (Nat.add_le_add_left hsh _)).trans
        (by rw [← sum_add_distrib]; exact (sum_congr rfl fun c _ => by ring).le)
    have hpos : 0 < ∑ c ∈ range K, 2 * (N.choose (2 * c + 1) * w c) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨b + 1, by simp [K]; omega, by
        have : w (b + 1) = 1 := by simp [w]
        rw [this]; have : 0 < N.choose (2 * (b + 1) + 1) := Nat.choose_pos (by omega); omega⟩
    exact (hS.trans_lt (Nat.lt_add_of_pos_right hpos)).trans_eq
      (by rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => (hR c).symm)
  · have := cA (2 * q)
    rw [hq, show 4 * q + 1 = 2 * (2 * q) + 1 by ring, show 2 * (2 * q) + 1 + 1 = 2 * (2 * q) + 2 by ring]; simp; omega
  · rw [hq, show 4 * q + 2 + 1 = 4 * q + 3 by ring]
    refine iff_of_true ?_ rfl
    rw [mK (4 * q + 2) (2 * q + 2) (by omega) (by omega), mK (4 * q + 3) (2 * q + 2) (by omega) (by omega)]
    simp only [show (4 * q + 2 + 1) / 2 - 1 = 2 * q by omega, show (4 * q + 3 + 1) / 2 - 1 = 2 * q + 1 by omega, l00, l10, l01, l11]
    exact sum_congr rfl fun c _ => by rw [Nat.choose_succ_succ' (4 * q + 2) (2 * c + 1)]; ring
  · have := cA (2 * q + 1)
    rw [hq, show 4 * q + 3 = 2 * (2 * q + 1) + 1 by ring, show 2 * (2 * q + 1) + 1 + 1 = 2 * (2 * q + 1) + 2 by ring]; simp; omega
