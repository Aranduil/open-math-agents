import OMAStatements.S_oeis_a103225

open OMA.S_oeis_a103225 Finset

private def x (i : ℕ) : ℤ := i - (6202 : ℤ)
private def ht (i : ℕ) : ℕ := (38477208 - x i ^ 2).toNat.sqrt
private def ws : ℕ → ℕ
  | 0 => 0
  | n + 1 => ws n + (2 * ht n + 1)

private def pt : (Σ _ : ℕ, ℤ) ↪ GaussianInt := ⟨fun p => ⟨x p.1, p.2⟩, by
  rintro ⟨i, y⟩ ⟨j, z⟩ e
  have hr : (i : ℤ) - 6202 = j - 6202 := congrArg Zsqrtd.re e
  have hi : y = z := congrArg Zsqrtd.im e
  obtain rfl : i = j := by omega
  cases hi; rfl⟩

private noncomputable def disc : Finset GaussianInt := ((range 12405).sigma fun i => Icc (-(ht i : ℤ)) (ht i)).map pt

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a103225.main) := by
  intro h
  have col {i : ℕ} (hi : i < 12405) (y : ℤ) : (-(ht i : ℤ) ≤ y ∧ y ≤ ht i) ↔ x i ^ 2 + y ^ 2 < 6203 ^ 2 := by
    have hx : -6202 ≤ x i ∧ x i ≤ 6202 := by dsimp [x]; omega
    have hr : 0 ≤ 38477208 - x i ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ x i + 6202 by omega) (show 0 ≤ 6202 - x i by omega)]
    rw [← abs_le, ← Int.natCast_natAbs, Nat.cast_le, ht, Nat.le_sqrt']
    have : ((y.natAbs ^ 2 : ℕ) : ℤ) = y ^ 2 := by simp
    omega
  have mdisc (z : GaussianInt) : z ∈ disc ↔ z.norm < 6203 ^ 2 := by
    simp only [disc, mem_map, mem_sigma, mem_range, mem_Icc]; constructor
    · rintro ⟨⟨i, y⟩, ⟨hi, hy⟩, rfl⟩; change x i * x i - (-1) * y * y < (6203 : ℤ) ^ 2; nlinarith only [(col hi y).mp hy]
    · intro hz
      have hxy : z.re ^ 2 + z.im ^ 2 < 6203 ^ 2 := by simpa [Zsqrtd.norm, sq] using hz
      have hx : |z.re| < 6203 := (sq_lt_sq.mp (show z.re ^ 2 < (6203 : ℤ) ^ 2 by nlinarith [sq_nonneg z.im])).trans_le (by norm_num)
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hx
      let i := (z.re + 6202).toNat
      have hi : i < 12405 := by dsimp [i]; omega
      have he : x i = z.re := by dsimp [x, i]; omega
      exact ⟨⟨i, z.im⟩, ⟨hi, (col hi z.im).mpr (by simpa [he] using hxy)⟩, Zsqrtd.ext he rfl⟩
  have cdisc : disc.card = 120879729 := by
    have sw : ∀ n, (∑ i ∈ range n, (2 * ht i + 1)) = ws n := fun n => by
      induction n with | zero => simp [ws] | succ n ih => rw [sum_range_succ, ih, ws]
    have wd (i : ℕ) : (Icc (-(ht i : ℤ)) (ht i)).card = 2 * ht i + 1 := by rw [Int.card_Icc]; omega
    simp only [disc, card_map, card_sigma, wd, sw]
    set_option maxRecDepth 150000 in decide +kernel
  have pr : Prime (6203 : GaussianInt) := by
    have : Fact (Nat.Prime 6203) := ⟨by norm_num⟩
    exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 6203 (by decide)
  have ec : ∀ (s : Finset GaussianInt), (∀ z, z ∈ s ↔ z.norm < (6203 : ℤ) ^ 2) → a 6203 = s.card - 1 := fun s ms => by
    have hs : {z : GaussianInt | z.norm < (6203 : ℤ) ^ 2 ∧ IsCoprime (6203 : GaussianInt) z} = (↑(s.erase 0) : Set GaussianInt) := by
      ext z; simp only [Set.mem_ofPred_eq, mem_coe, mem_erase, ms]
      refine ⟨fun ⟨hz, c⟩ => ⟨fun e => pr.not_isUnit (isCoprime_zero_right.mp (e ▸ c)), hz⟩, fun ⟨hn0, hz⟩ => ⟨hz, pr.coprime_iff_not_dvd.mpr fun ⟨w, hw⟩ => ?_⟩⟩
      have hw0 : w ≠ 0 := fun e => by simp [e] at hw; exact hn0 hw
      have := GaussianInt.norm_pos.mpr hw0
      have hpN : (6203 : GaussianInt).norm = 38477209 := by simpa only [Nat.cast_ofNat] using (show ((6203 : ℕ) : GaussianInt).norm = 38477209 by rw [Zsqrtd.norm_natCast]; norm_num)
      rw [hw, Zsqrtd.norm_mul, hpN] at hz; omega
    have h0 : (0 : GaussianInt) ∈ s := (ms 0).mpr (by rw [Zsqrtd.norm_zero]; decide)
    unfold a; simp only [Nat.cast_ofNat]
    rw [hs, Set.ncard_coe_finset, card_erase_of_mem h0]
  have hu := h 6203 (by decide)
  rw [ec disc mdisc, cdisc] at hu; norm_num at hu; linarith only [hu, Real.pi_lt_d20]
