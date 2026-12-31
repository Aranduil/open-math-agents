import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2_H1_R1_H1_R1

namespace OMA.Proof_PartitionParity_H2

open PowerSeries PowerSeries.WithPiTopology

private lemma one_le_reducedForm_ncard {D : ℕ} (hD : 1 < D) (h23 : D % 24 = 23) :
    1 ≤ {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.ncard := by
  have hfin : {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.Finite := by
    refine ((Set.finite_Icc (0 : ℤ) D).prod
      ((Set.finite_Icc (-(D : ℤ)) D).prod (Set.finite_Icc (0 : ℤ) D))).subset ?_
    rintro ⟨a, b, c⟩ ⟨hdisc, hba, hac, _, _⟩
    have ha0 : 0 ≤ a := le_trans (abs_nonneg b) hba
    have ha_pos : 0 < a := by
      rcases lt_or_eq_of_le ha0 with h | h
      · exact h
      · subst h
        have hb0 : b = 0 := by simpa using abs_nonpos_iff.mp hba
        subst hb0
        simp at hdisc
        omega
    have hbsq : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg ha0])
    have hac2 : a ^ 2 ≤ a * c := by nlinarith
    have h4ac : 4 * a * c = (D : ℤ) + b ^ 2 := by linarith
    have ha_le : a ≤ D := by nlinarith
    have hc_le : c ≤ D := by nlinarith
    have hb_lo : -(D : ℤ) ≤ b := by have := neg_abs_le b; linarith
    have hb_hi : b ≤ D := by have := le_abs_self b; linarith
    exact ⟨⟨ha0, ha_le⟩, ⟨hb_lo, hb_hi⟩, ⟨le_trans ha0 hac, hc_le⟩⟩
  have hne : {p : ℤ × ℤ × ℤ | PartitionParity.IsReducedForm D p.1 p.2.1 p.2.2}.Nonempty := by
    refine ⟨(1, 1, (((D + 1) / 4 : ℕ) : ℤ)), ?_, ?_, ?_, ?_, ?_⟩
    · dsimp
      have h4 : 4 * ((D + 1) / 4) = D + 1 := by omega
      have h4z : (4 : ℤ) * (((D + 1) / 4 : ℕ) : ℤ) = (D : ℤ) + 1 := by exact_mod_cast h4
      linarith
    · dsimp; norm_num
    · dsimp
      have : 1 ≤ (D + 1) / 4 := by omega
      exact_mod_cast this
    · dsimp; simp
    · dsimp; intro _; norm_num
  exact hne.ncard_pos hfin

private def gP (j : ℕ) : ℕ := j * (3 * j - 1) / 2
private def gN (j : ℕ) : ℕ := j * (3 * j + 1) / 2

private lemma gP_eq {j : ℕ} (hj : j ≤ 27) : gP j = pentagonal (j : ℤ) := by
  interval_cases j <;> decide

private lemma gN_eq {j : ℕ} (hj : j ≤ 27) : gN j = pentagonal (-(j : ℤ)) := by
  interval_cases j <;> decide

private lemma gf :
    PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) * pentagonalSeries ℤ = 1 := by
  have h1 : PowerSeries.mk (fun n => (Nat.partitionNumber n : ℤ)) =
      PowerSeries.mk (fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) := by
    ext n
    simp [Nat.partitionNumber, Nat.Partition.restricted]
  rw [h1, Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (fun _ => True),
    ← tprod_one_sub_X_pow ℤ,
    ← (Nat.Partition.multipliable_powerSeriesMk_card_restricted ℤ (fun _ => True)).tprod_mul
      (multipliable_one_sub_X_pow ℤ)]
  simp only [↓reduceIte, pow_mul]
  conv in fun b ↦ _ =>
    ext b
    rw [tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)]
  exact tprod_one

private def toZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma toZ2_xor (a b : Bool) : toZ2 (xor a b) = toZ2 a + toZ2 b := by
  cases a <;> cases b <;> decide

private def pentSumZ2 (f : ℕ → ZMod 2) (n : ℕ) : ℕ → ZMod 2
  | 0 => 0
  | k + 1 =>
    let j := k + 1
    let t1 : ZMod 2 := if gP j ≤ n then f (n - gP j) else 0
    let t2 : ZMod 2 := if gN j ≤ n then f (n - gN j) else 0
    pentSumZ2 f n k + t1 + t2

private lemma pentSumZ2_eq_finset (f : ℕ → ZMod 2) (n m : ℕ) :
    pentSumZ2 f n m = ∑ k ∈ Finset.range m,
      ((if gP (k + 1) ≤ n then f (n - gP (k + 1)) else 0) +
       (if gN (k + 1) ≤ n then f (n - gN (k + 1)) else 0)) := by
  induction m with
  | zero => simp [pentSumZ2]
  | succ m ih =>
    rw [pentSumZ2, ih, Finset.sum_range_succ, add_assoc]

private lemma pentSumZ2_congr {f g : ℕ → ZMod 2} {n m : ℕ}
    (hfg : ∀ x < n, f x = g x) : pentSumZ2 f n m = pentSumZ2 g n m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [pentSumZ2]
    have hgP : 0 < gP (k + 1) := by
      unfold gP
      have h1 : 2 ≤ 3 * (k + 1) - 1 := by omega
      have h2 : 2 ≤ (k + 1) * (3 * (k + 1) - 1) :=
        calc 2 = 1 * 2 := by norm_num
          _ ≤ (k + 1) * (3 * (k + 1) - 1) := Nat.mul_le_mul (by omega) h1
      omega
    have hgN : 0 < gN (k + 1) := by
      unfold gN
      have : 2 ≤ (k + 1) * (3 * (k + 1) + 1) := by nlinarith
      omega
    have ht1 : (if gP (k + 1) ≤ n then f (n - gP (k + 1)) else 0) =
        (if gP (k + 1) ≤ n then g (n - gP (k + 1)) else 0) := by
      split_ifs with h1
      · exact hfg _ (by omega)
      · rfl
    have ht2 : (if gN (k + 1) ≤ n then f (n - gN (k + 1)) else 0) =
        (if gN (k + 1) ≤ n then g (n - gN (k + 1)) else 0) := by
      split_ifs with h2
      · exact hfg _ (by omega)
      · rfl
    rw [ih, ht1, ht2]

private lemma negOnePow_cast_zmod2 (k : ℤ) : ((Int.negOnePow k : ℤ) : ZMod 2) = 1 := by
  rcases Int.even_or_odd k with h | h
  · rw [Int.negOnePow_even _ h]; rfl
  · rw [Int.negOnePow_odd _ h]; decide

private lemma pent_bound {k : ℤ} {n : ℕ} (hk : pentagonal k ≤ n) (hn : n ≤ 1084) :
    k ∈ Finset.Icc (-27 : ℤ) 27 := by
  have h : (pentagonal k : ℤ) ≤ 1084 := by exact_mod_cast hk.trans hn
  have eq := two_mul_natCast_pentagonal k
  apply Finset.mem_Icc.mpr
  constructor <;> by_contra! bad
  · nlinarith [sq_nonneg (k + 27)]
  · nlinarith [sq_nonneg (k - 27)]

private lemma sum_Icc_symm (M : ℕ) (F : ℤ → ZMod 2) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, F k =
      F 0 + ∑ j ∈ Finset.range M, (F ((j + 1 : ℕ) : ℤ) + F (-((j + 1 : ℕ) : ℤ))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [h1, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

private lemma p_rec_zmod2 {n : ℕ} (hpos : 0 < n) (hle : n ≤ 1084) :
    (Nat.partitionNumber n : ZMod 2) +
      pentSumZ2 (fun x => (Nat.partitionNumber x : ZMod 2)) n 27 = 0 := by
  have h := congrArg (coeff n) gf
  rw [PowerSeries.coeff_one, if_neg (by omega), mul_comm, PowerSeries.coeff_mul] at h
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff x.1 (pentagonalSeries ℤ) * coeff x.2 (PowerSeries.mk fun m => (Nat.partitionNumber m : ℤ)) =
      ∑ k ∈ Finset.Icc (-27 : ℤ) 27,
        if pentagonal k ≤ n then (Int.negOnePow k : ℤ) * (Nat.partitionNumber (n - pentagonal k) : ℤ) else 0 := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_of_injOn (fun k => (pentagonal k, n - pentagonal k))
    · intro a _ b _ heq
      exact pentagonal_injective (congrArg Prod.fst heq)
    · intro k hk
      simp at hk ⊢
      omega
    · rintro ⟨i, j⟩ hij hne
      refine mul_eq_zero_of_left (coeff_pentagonalSeries_eq_zero ℤ ?_) _
      rintro ⟨k, rfl⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      exact hne ⟨k, Finset.mem_filter.2 ⟨pent_bound (by omega) hle, by omega⟩,
        Prod.ext rfl (by dsimp; omega)⟩
    · intro k _
      simp only [coeff_pentagonalSeries_pentagonal, coeff_mk, Int.cast_id]
  rw [hsum] at h
  have hz : ((∑ k ∈ Finset.Icc (-27 : ℤ) 27,
      if pentagonal k ≤ n then (Int.negOnePow k : ℤ) * (Nat.partitionNumber (n - pentagonal k) : ℤ) else 0 : ℤ) : ZMod 2) = 0 := by
    rw [h]; rfl
  rw [Int.cast_sum] at hz
  have hcast : ∀ k : ℤ,
      ((if pentagonal k ≤ n then (Int.negOnePow k : ℤ) * (Nat.partitionNumber (n - pentagonal k) : ℤ) else 0 : ℤ) : ZMod 2) =
      if pentagonal k ≤ n then (Nat.partitionNumber (n - pentagonal k) : ZMod 2) else 0 := by
    intro k
    split_ifs
    · rw [Int.cast_mul, negOnePow_cast_zmod2, one_mul, Int.cast_natCast]
    · rfl
  simp_rw [hcast] at hz
  rw [show (-27 : ℤ) = -((27 : ℕ) : ℤ) by rfl, show (27 : ℤ) = ((27 : ℕ) : ℤ) by rfl,
    sum_Icc_symm 27] at hz
  have h0 : (if pentagonal 0 ≤ n then (Nat.partitionNumber (n - pentagonal 0) : ZMod 2) else 0) =
      (Nat.partitionNumber n : ZMod 2) := by
    have hp0 : pentagonal 0 = 0 := by decide
    simp [hp0]
  rw [h0] at hz
  have htail : ∑ j ∈ Finset.range 27,
      ((if pentagonal ((j + 1 : ℕ) : ℤ) ≤ n then (Nat.partitionNumber (n - pentagonal ((j + 1 : ℕ) : ℤ)) : ZMod 2) else 0) +
       (if pentagonal (-((j + 1 : ℕ) : ℤ)) ≤ n then (Nat.partitionNumber (n - pentagonal (-((j + 1 : ℕ) : ℤ))) : ZMod 2) else 0)) =
      pentSumZ2 (fun x => (Nat.partitionNumber x : ZMod 2)) n 27 := by
    rw [pentSumZ2_eq_finset]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj27 : j + 1 ≤ 27 := by have := Finset.mem_range.mp hj; omega
    rw [← gP_eq hj27, ← gN_eq hj27]
  rw [htail] at hz
  exact hz

private def xorPent (mask n : ℕ) : ℕ → Bool
  | 0 => mask.testBit n
  | k + 1 =>
    let j := k + 1
    let b1 := if gP j ≤ n then mask.testBit (n - gP j) else false
    let b2 := if gN j ≤ n then mask.testBit (n - gN j) else false
    xor (xor (xorPent mask n k) b1) b2

private lemma toZ2_xorPent (mask n m : ℕ) :
    toZ2 (xorPent mask n m) = toZ2 (mask.testBit n) + pentSumZ2 (fun x => toZ2 (mask.testBit x)) n m := by
  induction m with
  | zero => simp [xorPent, pentSumZ2]
  | succ k ih =>
    simp only [xorPent, pentSumZ2, toZ2_xor, ih]
    have h1 : toZ2 (if gP (k + 1) ≤ n then mask.testBit (n - gP (k + 1)) else false) =
        if gP (k + 1) ≤ n then toZ2 (mask.testBit (n - gP (k + 1))) else 0 := by
      split_ifs <;> rfl
    have h2 : toZ2 (if gN (k + 1) ≤ n then mask.testBit (n - gN (k + 1)) else false) =
        if gN (k + 1) ≤ n then toZ2 (mask.testBit (n - gN (k + 1))) else 0 := by
      split_ifs <;> rfl
    rw [h1, h2]
    ring

private def mask1084 : ℕ :=
  242547063996392238009315181789980914436597531277156045801555619171460715249493408498200554595871219331193989110471478883876982639088406227393904505266340334590478694804361768278263416763582012211938854456598995207853026551864340586665945911833738934189100045351973872865963950940341856293435008361302023879748028932683107627259

private def checkXor : ℕ → ℕ → Bool
  | _, 0 => true
  | start, cnt + 1 => !xorPent mask1084 start 27 && checkXor (start + 1) cnt

private lemma checkXor_1 : checkXor 1 362 = true := by decide +kernel
private lemma checkXor_2 : checkXor 363 362 = true := by decide +kernel
private lemma checkXor_3 : checkXor 725 360 = true := by decide +kernel

private lemma checkXor_sound {start cnt : ℕ} (h : checkXor start cnt = true) :
    ∀ j < cnt, xorPent mask1084 (start + j) 27 = false := by
  induction cnt generalizing start with
  | zero => intro j hj; omega
  | succ cnt ih =>
    simp only [checkXor, Bool.and_eq_true, Bool.not_eq_true'] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have h1 := ih h.2 j (by omega)
      have heq : start + 1 + j = start + (j + 1) := by omega
      exact Eq.mp (congrArg (fun x => xorPent mask1084 x 27 = false) heq) h1

private lemma checkXor_mem {start cnt n : ℕ} (h : checkXor start cnt = true)
    (hlo : start ≤ n) (hhi : n < start + cnt) : xorPent mask1084 n 27 = false := by
  have h1 := checkXor_sound h (n - start) (by omega)
  have heq : start + (n - start) = n := by omega
  exact Eq.mp (congrArg (fun x => xorPent mask1084 x 27 = false) heq) h1

private lemma mask1084_eq (n : ℕ) (hle : n ≤ 1084) :
    (Nat.partitionNumber n : ZMod 2) = toZ2 (mask1084.testBit n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Nat.partitionNumber_zero]; decide
    · have hp := p_rec_zmod2 hpos hle
      have hx : xorPent mask1084 n 27 = false := by
        if h1 : n ≤ 362 then
          exact checkXor_mem checkXor_1 (by omega) (by omega)
        else if h2 : n ≤ 724 then
          exact checkXor_mem checkXor_2 (by omega) (by omega)
        else
          exact checkXor_mem checkXor_3 (by omega) (by omega)
      have hxz : toZ2 (mask1084.testBit n) + pentSumZ2 (fun x => toZ2 (mask1084.testBit x)) n 27 = 0 := by
        rw [← toZ2_xorPent, hx]; rfl
      have hcongr : pentSumZ2 (fun x => (Nat.partitionNumber x : ZMod 2)) n 27 =
          pentSumZ2 (fun x => toZ2 (mask1084.testBit x)) n 27 :=
        pentSumZ2_congr (fun x hx => ih x hx (by omega))
      rw [hcongr] at hp
      exact add_right_cancel (hp.trans hxz.symm)

private lemma odd_of_mask {n : ℕ} (hle : n ≤ 1084) (hb : mask1084.testBit n = true) :
    Odd (Nat.partitionNumber n) := by
  have hz : (Nat.partitionNumber n : ZMod 2) = 1 := by
    rw [mask1084_eq n hle, hb]; rfl
  rw [Nat.odd_iff]
  have hne : Nat.partitionNumber n % 2 ≠ 0 := by
    intro h0
    have : (Nat.partitionNumber n : ZMod 2) = 0 := by
      rw [← ZMod.natCast_mod, h0]; rfl
    rw [this] at hz
    exact absurd hz (by decide)
  omega

theorem solve_H2 : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro D hlo hhi _ h23
  have hnc := one_le_reducedForm_ncard (by omega) h23
  have hD : D = 167 ∨ D = 191 ∨ D = 215 ∨ D = 239 ∨ D = 263 ∨ D = 287 := by omega
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by omega, odd_of_mask (by decide) (by decide)⟩
  · exact ⟨5, by decide, by omega, odd_of_mask (by decide) (by decide)⟩
  · exact ⟨11, by decide, by omega, odd_of_mask (by decide) (by decide)⟩
  · exact ⟨5, by decide, by omega, odd_of_mask (by decide) (by decide)⟩
  · exact ⟨7, by decide, by omega, odd_of_mask (by decide) (by decide)⟩
  · exact ⟨1, by decide, by omega, odd_of_mask (by decide) (by decide)⟩

end OMA.Proof_PartitionParity_H2

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R2_H1_R1_H1_R1.H2 :=
  OMA.Proof_PartitionParity_H2.solve_H2
