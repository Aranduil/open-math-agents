import OMAReductions.R_Erdos456_erdos_456_parts_iii_R3_H3_R1

open Finset

-- 三个关于约数配对的引理改编自 open-math-agents 的 Bombieri–Vinogradov 证明。
namespace PrimeFactorMoment
theorem divisorSigma_pair_inj (Q : Nat) :
    Set.InjOn (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2))
      (Finset.sigma (Finset.Icc 1 Q) Nat.divisors : Set (Sigma (fun _ : Nat => Nat))) := by
  intro p hp q hq h
  have hDivisor : p.2 = q.2 := congrArg Prod.fst h
  have hQuotient : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd h
  have hpDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2
  have hqDvd := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hq).2
  have hLevel : p.1 = q.1 := by
    calc
      p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hpDvd).symm
      _ = q.2 * (q.1 / q.2) := by rw [hQuotient, hDivisor]
      _ = q.1 := Nat.mul_div_cancel' hqDvd
  exact Sigma.ext hLevel (heq_of_eq hDivisor)

theorem divisorSigma_pair_mem_product {Q : Nat} (p : Sigma (fun _ : Nat => Nat))
    (hp : (Finset.sigma (Finset.Icc 1 Q) Nat.divisors :
      Set (Sigma (fun _ : Nat => Nat))) p) :
    ((Finset.Icc 1 Q).product (Finset.Icc 1 Q) : Set (Prod Nat Nat))
      (Prod.mk p.2 (p.1 / p.2)) := by
  have hData := Finset.mem_sigma.mp hp
  have hRange := Finset.mem_Icc.mp hData.1
  have hLevelPos := Nat.lt_of_lt_of_le Nat.zero_lt_one hRange.1
  have hDvd := Nat.dvd_of_mem_divisors hData.2
  have hDivisorPos := Nat.pos_of_mem_divisors hData.2
  have hDivisorLe := Nat.le_of_dvd hLevelPos hDvd
  exact Finset.mem_product.mpr (And.intro
    (Finset.mem_Icc.mpr (And.intro (Nat.succ_le_iff.mpr hDivisorPos)
      (hDivisorLe.trans hRange.2)))
    (Finset.mem_Icc.mpr (And.intro
      (Nat.succ_le_iff.mpr (Nat.div_pos hDivisorLe hDivisorPos))
      ((Nat.div_le_self p.1 p.2).trans hRange.2))))

theorem sum_divisors_le_sum_product (Q : Nat) (h g : Nat -> Nat -> Real)
    (hBound : forall n d : Nat, (Finset.Icc 1 Q : Set Nat) n ->
      (n.divisors : Set Nat) d -> h n d <= g d (n / d))
    (hNonneg : forall a b : Nat, (Finset.Icc 1 Q : Set Nat) a ->
      (Finset.Icc 1 Q : Set Nat) b -> 0 <= g a b) :
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) <=
      Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n => Finset.sum n.divisors (h n)) =
        Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
          (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2) :=
      (Finset.sum_sigma (Finset.Icc 1 Q) Nat.divisors
        (fun p : Sigma (fun _ : Nat => Nat) => h p.1 p.2)).symm
    _ <= Finset.sum (Finset.sigma (Finset.Icc 1 Q) Nat.divisors)
        (fun p : Sigma (fun _ : Nat => Nat) => g p.2 (p.1 / p.2)) :=
      Finset.sum_le_sum (fun p hp =>
        hBound p.1 p.2 (Finset.mem_sigma.mp hp).1 (Finset.mem_sigma.mp hp).2)
    _ = Finset.sum ((Finset.sigma (Finset.Icc 1 Q) Nat.divisors).image
        (fun p : Sigma (fun _ : Nat => Nat) => Prod.mk p.2 (p.1 / p.2)))
        (fun z => g z.1 z.2) :=
      (Finset.sum_image (f := fun z : Prod Nat Nat => g z.1 z.2) (divisorSigma_pair_inj Q)).symm
    _ <= Finset.sum ((Finset.Icc 1 Q).product (Finset.Icc 1 Q))
        (fun z => g z.1 z.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.image_subset_iff.mpr (fun p hp => divisorSigma_pair_mem_product p hp))
        (fun z hz _ => hNonneg z.1 z.2 (Finset.mem_product.mp hz).1
          (Finset.mem_product.mp hz).2)
    _ = Finset.sum (Finset.Icc 1 Q) (fun a => Finset.sum (Finset.Icc 1 Q) (g a)) :=
      Finset.sum_product (Finset.Icc 1 Q) (Finset.Icc 1 Q) (fun z : Prod Nat Nat => g z.1 z.2)


lemma point (k n : ℕ) (hn : n ≠ 0) :
    ((k:ℝ)+1)^n.primeFactors.card ≤ ∑ d ∈ n.divisors, (k:ℝ)^d.primeFactors.card := by
  let P (s : Finset ℕ) := ∏ p ∈ s, p
  have he (s : Finset ℕ) (hs : s ∈ n.primeFactors.powerset) : (P s).primeFactors = s :=
    Nat.primeFactors_prod fun p hp => (Nat.mem_primeFactors.mp (mem_powerset.mp hs hp)).1
  have hi : Set.InjOn P (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s hs t ht h
    rw [← he s hs, h, he t ht]
  have hsub : n.primeFactors.powerset.image P ⊆ n.divisors := by
    apply image_subset_iff.mpr
    intro s hs
    refine Nat.mem_divisors.mpr ⟨?_,hn⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hs))
      (Nat.prod_primeFactors_dvd n)
  rw [← prod_const, prod_add_one (f := fun _ => (k:ℝ))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (f := fun d => (k:ℝ)^d.primeFactors.card)
    (fun _ _ _ => by positivity))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl (fun s hs => by rw [he s hs, prod_const]))

end PrimeFactorMoment

open PrimeFactorMoment

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1.H1 := by
  intro k N
  have hu : (∑ n ∈ Icc 1 N, 1 / (n:ℝ)) ≤ 1 + Real.log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      using harmonic_le_one_add_log N
  induction k with
  | zero =>
    refine le_trans (b := ∑ n ∈ Icc 1 N, if n = 1 then (1:ℝ) else 0) (sum_le_sum ?_) ?_
    · intro n hn
      by_cases h : n = 1
      · simp [h]
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
      have hp' : 0 < n.primeFactors.card := card_pos.mpr ⟨p,
        Nat.mem_primeFactors.mpr ⟨hp,hd,ne_of_gt (mem_Icc.mp hn).1⟩⟩
      simp [h,zero_pow hp'.ne']
    · simp only [sum_ite_eq', pow_zero]
      split <;> norm_num
  | succ k ih =>
    push_cast
    have he := sum_divisors_le_sum_product N (fun n d => (k:ℝ)^d.primeFactors.card / n)
      (fun d b => ((k:ℝ)^d.primeFactors.card / d) * (1 / (b:ℝ))) (by
        intro n d _ hd
        rw [div_mul_div_comm, mul_one, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)])
      (fun _ _ _ _ => by positivity)
    simp_rw [← mul_sum] at he
    rw [← sum_mul] at he
    rw [pow_succ]
    refine le_trans (sum_le_sum ?_) (he.trans (mul_le_mul ih hu (by positivity)
      (pow_nonneg (le_trans (by positivity) hu) _)))
    intro n hn
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (point k n (ne_of_gt (mem_Icc.mp hn).1)) (by positivity)
