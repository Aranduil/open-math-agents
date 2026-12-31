import OMAStatements.S_mo_424483_c2
import Mathlib

namespace OMA.P_mo_424483_c2

open scoped BigOperators
open Finset

private lemma card_Ioc_dvd (a b d : ℕ) (hd : 0 < d) (_hab : a ≤ b) :
    ((Ioc a b).filter (fun i => d ∣ i)).card = b / d - a / d := by
  have hbij : ((Ioc a b).filter (fun i => d ∣ i)).card = (Ioc (a / d) (b / d)).card := by
    refine Finset.card_bij (fun i _ => i / d) ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_Ioc] at hi
      obtain ⟨⟨hai, hib⟩, c, rfl⟩ := hi
      simp only [mem_Ioc]
      rw [Nat.mul_div_cancel_left c hd]
      constructor
      · by_contra hle; push Not at hle
        have : c * d ≤ a := (Nat.le_div_iff_mul_le hd).mp hle
        linarith
      · exact (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    · intro i1 hi1 i2 hi2 heq
      simp only [mem_filter] at hi1 hi2
      have h1 := Nat.mul_div_cancel' hi1.2
      have h2 := Nat.mul_div_cancel' hi2.2
      rw [← h1, ← h2, heq]
    · intro c hc
      simp only [mem_Ioc] at hc
      refine ⟨d * c, ?_, Nat.mul_div_cancel_left c hd⟩
      simp only [mem_filter, mem_Ioc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d c⟩
      · have := (Nat.div_lt_iff_lt_mul hd).mp hc.1; linarith
      · have := (Nat.le_div_iff_mul_le hd).mp hc.2; linarith
  rw [hbij, Nat.card_Ioc]

private lemma sum_moebius_divisors_eq (m : ℕ) :
    ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then 1 else 0 := by
  have h := congrArg (fun g : ArithmeticFunction ℤ => g m)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simp only [ArithmeticFunction.one_apply] at h
  exact h

private lemma gcd_indicator_eq (i k : ℕ) (hk : 0 < k) :
    (if Nat.gcd i k = 1 then (1 : ℤ) else 0) =
      ∑ d ∈ k.divisors, if d ∣ i then ArithmeticFunction.moebius d else 0 := by
  have hpos : 0 < Nat.gcd i k := Nat.gcd_pos_of_pos_right i hk
  rw [← sum_moebius_divisors_eq (Nat.gcd i k), ← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨hdi, hdk⟩, _⟩; exact ⟨⟨hdk, hk.ne'⟩, hdi⟩
  · rintro ⟨⟨hdk, _⟩, hdi⟩; exact ⟨⟨hdi, hdk⟩, hpos.ne'⟩

private lemma mobius_decomp_k (n j : ℕ) (hj : 1 ≤ j) (_hjn : j ≤ n) :
    (OMA.S_mo_424483_c2.f n : ℤ) =
      (((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card : ℤ) +
      ∑ k ∈ Icc 1 j, ∑ d ∈ k.divisors, ArithmeticFunction.moebius d *
        ((n / (k * d) : ℕ) - (n / ((k + 1) * d) : ℕ) : ℤ) := by
  have hpart : (OMA.S_mo_424483_c2.f n : ℤ) =
      (((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card : ℤ) +
      ∑ k ∈ Icc 1 j, (((Ioc (n / (k + 1)) (n / k)).filter fun i => Nat.gcd i k = 1).card : ℤ) := by
    have hsplit : (Icc 1 n).filter (fun i => Nat.gcd i (n / i) = 1) =
        ((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1) ∪
        ((Icc 1 j).biUnion fun k => (Ioc (n / (k + 1)) (n / k)).filter fun i => Nat.gcd i k = 1) := by
      ext i
      simp only [mem_filter, mem_Icc, mem_union, mem_biUnion, mem_Ioc]
      constructor
      · rintro ⟨⟨hi1, hin⟩, hg⟩
        by_cases hle : i ≤ n / (j + 1)
        · left; exact ⟨⟨hi1, hle⟩, hg⟩
        · right
          have hq_pos : 1 ≤ n / i := Nat.div_pos hin (by omega)
          have hq_le : n / i ≤ j := by
            by_contra hgt; push Not at hgt
            have : (j + 1) * i ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (by omega : j + 1 ≤ n / i)
            have : i ≤ n / (j + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
            exact hle this
          refine ⟨n / i, ⟨hq_pos, hq_le⟩, ⟨?_, ?_⟩, hg⟩
          · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
              have := Nat.lt_div_mul_add (a := n) (b := i) (by omega)
              linarith [Nat.mul_comm (n / i + 1) i])
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by
              have := Nat.div_mul_le_self n i
              linarith [Nat.mul_comm (n / i) i])
      · rintro (⟨⟨hi1, hle⟩, hg⟩ | ⟨k, ⟨hk1, hkj⟩, ⟨hgt, hle⟩, hg⟩)
        · refine ⟨⟨hi1, hle.trans (Nat.div_le_self n _)⟩, hg⟩
        · have hq : n / i = k := by
            have h1 : n < i * (k + 1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mp hgt
            have h2 : i * k ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hle
            have hi_pos : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
            have hge : k ≤ n / i := (Nat.le_div_iff_mul_le hi_pos).mpr (by rw [mul_comm]; exact h2)
            have hlt : n / i < k + 1 := (Nat.div_lt_iff_lt_mul hi_pos).mpr (by rw [mul_comm]; exact h1)
            omega
          have hi1 : 1 ≤ i := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt)
          have hin : i ≤ n := hle.trans (Nat.div_le_self n k)
          exact ⟨⟨hi1, hin⟩, by rwa [hq]⟩
    have hdisj_LR : Disjoint
        ((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1)
        ((Icc 1 j).biUnion fun k => (Ioc (n / (k + 1)) (n / k)).filter fun i => Nat.gcd i k = 1) := by
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      simp only [mem_filter, mem_Icc, mem_biUnion, mem_Ioc] at hi1 hi2
      obtain ⟨k, ⟨_, hkj⟩, ⟨hgt, _⟩, _⟩ := hi2
      have hle' : n / (j + 1) ≤ n / (k + 1) := Nat.div_le_div_left (by omega) (by omega)
      omega
    have hdisj_k : (↑(Icc 1 j) : Set ℕ).PairwiseDisjoint
        (fun k => (Ioc (n / (k + 1)) (n / k)).filter fun i => Nat.gcd i k = 1) := by
      intro k1 hk1 k2 hk2 hne
      simp only [mem_coe, mem_Icc] at hk1 hk2
      refine Finset.disjoint_left.mpr fun i hi1 hi2 => ?_
      simp only [mem_filter, mem_Ioc] at hi1 hi2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : n / k2 ≤ n / (k1 + 1) := Nat.div_le_div_left (by omega) (by omega)
        omega
      · have : n / k1 ≤ n / (k2 + 1) := Nat.div_le_div_left (by omega) (by omega)
        omega
    unfold OMA.S_mo_424483_c2.f
    rw [hsplit, Finset.card_union_of_disjoint hdisj_LR, Finset.card_biUnion hdisj_k]
    push_cast; rfl
  rw [hpart]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_pos : 0 < k := by simp only [mem_Icc] at hk; omega
  calc (((Ioc (n / (k + 1)) (n / k)).filter fun i => Nat.gcd i k = 1).card : ℤ)
      = ∑ i ∈ Ioc (n / (k + 1)) (n / k), if Nat.gcd i k = 1 then (1 : ℤ) else 0 := by
        rw [Finset.sum_boole]
    _ = ∑ i ∈ Ioc (n / (k + 1)) (n / k),
          ∑ d ∈ k.divisors, if d ∣ i then ArithmeticFunction.moebius d else 0 := by
        refine Finset.sum_congr rfl fun i _ => gcd_indicator_eq i k hk_pos
    _ = ∑ d ∈ k.divisors,
          ∑ i ∈ Ioc (n / (k + 1)) (n / k), if d ∣ i then ArithmeticFunction.moebius d else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ k.divisors, ArithmeticFunction.moebius d *
          ((n / (k * d) : ℕ) - (n / ((k + 1) * d) : ℕ) : ℤ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
          card_Ioc_dvd (n / (k + 1)) (n / k) d hd_pos (Nat.div_le_div_left (by omega) hk_pos),
          Nat.cast_sub (Nat.div_le_div_right (Nat.div_le_div_left (by omega) hk_pos)),
          Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

private lemma sum_moebius_div_eq_totient (k : ℕ) (hk : 0 < k) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
      (Nat.totient k : ℝ) / (k : ℝ) := by
  have hZ : ∑ d ∈ k.divisors, ArithmeticFunction.moebius d * ((k / d : ℕ) : ℤ) =
      (Nat.totient k : ℤ) := by
    have hsum : ∀ m : ℕ, 0 < m →
        ∑ d ∈ m.divisors, (Nat.totient d : ℤ) = (m : ℤ) := fun m _ => by
      exact_mod_cast Nat.sum_totient m
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun d => (Nat.totient d : ℤ)) (g := fun d => (d : ℤ))).mp hsum k hk
    have hanti : ∑ d ∈ k.divisors, ArithmeticFunction.moebius d * ((k / d : ℕ) : ℤ) =
        ∑ x ∈ k.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (x.2 : ℤ) := by
      refine Finset.sum_bij (fun d _ => (d, k / d)) ?_ ?_ ?_ ?_
      · intro d hd
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), hk.ne'⟩
      · intro d1 _ d2 _ h; exact congrArg Prod.fst h
      · intro ⟨a, b⟩ hab
        obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hab
        have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; exact hk.ne' hmul.symm
        refine ⟨a, Nat.mem_divisors.mpr ⟨⟨b, hmul.symm⟩, hk.ne'⟩, Prod.ext rfl ?_⟩
        rw [← hmul, Nat.mul_div_cancel_left b ha_pos]
      · intro _ _; rfl
    rw [hanti]; simpa using hinv
  have hR : (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) * ((k / d : ℕ) : ℝ)) =
      (Nat.totient k : ℝ) := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) hZ
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [eq_div_iff hk_ne, Finset.sum_mul, ← hR]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hkd : ((k / d : ℕ) : ℝ) = (k : ℝ) / (d : ℝ) := by
    rw [eq_div_iff hd_ne]
    exact_mod_cast Nat.div_mul_cancel hdvd
  rw [hkd]; ring

private lemma abs_moebius_le_one (d : ℕ) : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  have h : |ArithmeticFunction.moebius d| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
  exact_mod_cast h

private lemma summable_term :
    Summable (fun x : ℕ => (Nat.totient (x + 1) : ℝ) / (((x + 1 : ℕ) : ℝ) ^ 2 * ((x + 2 : ℕ) : ℝ))) := by
  refine summable_of_sum_range_le (c := 1) (fun x => by positivity) fun m => ?_
  have hle : ∀ x : ℕ,
      (Nat.totient (x + 1) : ℝ) / (((x + 1 : ℕ) : ℝ) ^ 2 * ((x + 2 : ℕ) : ℝ)) ≤
      1 / ((x + 1 : ℕ) : ℝ) - 1 / ((x + 2 : ℕ) : ℝ) := by
    intro x
    have hphi : (Nat.totient (x + 1) : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_le (x + 1)
    have h1 : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((x + 2 : ℕ) : ℝ) := by positivity
    have hdiff : 1 / ((x + 1 : ℕ) : ℝ) - 1 / ((x + 2 : ℕ) : ℝ) =
        1 / (((x + 1 : ℕ) : ℝ) * ((x + 2 : ℕ) : ℝ)) := by
      field_simp [h1.ne', h2.ne']; push_cast; ring
    rw [hdiff]
    calc (Nat.totient (x + 1) : ℝ) / (((x + 1 : ℕ) : ℝ) ^ 2 * ((x + 2 : ℕ) : ℝ))
        ≤ ((x + 1 : ℕ) : ℝ) / (((x + 1 : ℕ) : ℝ) ^ 2 * ((x + 2 : ℕ) : ℝ)) := by
          gcongr
      _ = 1 / (((x + 1 : ℕ) : ℝ) * ((x + 2 : ℕ) : ℝ)) := by
          field_simp [h1.ne', h2.ne']
  calc ∑ x ∈ range m, (Nat.totient (x + 1) : ℝ) / (((x + 1 : ℕ) : ℝ) ^ 2 * ((x + 2 : ℕ) : ℝ))
      ≤ ∑ x ∈ range m, (1 / ((x + 1 : ℕ) : ℝ) - 1 / ((x + 2 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun x _ => hle x
    _ = 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    _ ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
        linarith

private lemma tendsto_density :
    Filter.Tendsto (fun n : ℕ => (OMA.S_mo_424483_c2.f n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (∑' x : ℕ, (Nat.totient (x + 1) : ℝ) / (((x + 1 : ℕ) : ℝ) ^ 2 * ((x + 2 : ℕ) : ℝ)))) := by
  let term : ℕ → ℝ := fun x =>
    (Nat.totient (x + 1) : ℝ) / (((x + 1 : ℕ) : ℝ) ^ 2 * ((x + 2 : ℕ) : ℝ))
  let jseq : ℕ → ℕ := fun n => Nat.sqrt (Nat.sqrt n)
  have hj_tendsto : Filter.Tendsto jseq Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B => Filter.eventually_atTop.mpr ⟨(B * B) * (B * B), fun n hn => ?_⟩
    have h1 : B * B ≤ Nat.sqrt n := Nat.le_sqrt.mpr hn
    exact Nat.le_sqrt.mpr h1
  have hmain_lim : Filter.Tendsto (fun n => ∑ x ∈ range (jseq n), term x) Filter.atTop
      (nhds (∑' x, term x)) :=
    (summable_term.hasSum.tendsto_sum_nat).comp hj_tendsto
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      |(OMA.S_mo_424483_c2.f n : ℝ) / (n : ℝ) - ∑ x ∈ range (jseq n), term x| ≤
        2 / (jseq n : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    set j := jseq n
    have hj_pos : 1 ≤ j := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
    have hj2_le : j * j ≤ Nat.sqrt n := by simpa [sq] using Nat.sqrt_le' (Nat.sqrt n)
    have hj4_le : (j * j) * (j * j) ≤ n := (Nat.mul_le_mul hj2_le hj2_le).trans (by simpa [sq] using Nat.sqrt_le' n)
    have hjn : j ≤ n := by
      have : j ≤ j * j := Nat.le_mul_self j
      have : j * j ≤ (j * j) * (j * j) := Nat.le_mul_self (j * j)
      omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdecomp_R : (OMA.S_mo_424483_c2.f n : ℝ) =
        (((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card : ℝ) +
        ∑ k ∈ Icc 1 j, ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (((n / (k * d) : ℕ) : ℝ) - ((n / ((k + 1) * d) : ℕ) : ℝ)) := by
      exact_mod_cast mobius_decomp_k n j hj_pos hjn
    have hsum_main_eq :
        ∑ k ∈ Icc 1 j, ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
          ((n : ℝ) / ((k * d : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ)) =
        (n : ℝ) * ∑ x ∈ range j, term x := by
      have hterm_k : ∀ k ∈ Icc 1 j,
          ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
            ((n : ℝ) / ((k * d : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ)) =
          (n : ℝ) * ((Nat.totient k : ℝ) / ((k : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ))) := by
        intro k hk
        have hk_pos : 0 < k := by simp only [mem_Icc] at hk; omega
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
        have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        calc ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
                ((n : ℝ) / ((k * d : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ))
            = (n : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
              push_cast; field_simp [hk_ne, hk1_ne, hd_ne]; ring
          _ = (n : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((Nat.totient k : ℝ) / (k : ℝ)) := by
              rw [sum_moebius_div_eq_totient k hk_pos]
          _ = (n : ℝ) * ((Nat.totient k : ℝ) / ((k : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ))) := by
              field_simp [hk_ne, hk1_ne]
      rw [Finset.sum_congr rfl hterm_k, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [mem_Icc] at hk1 hk2; omega
      · intro x hx; simp only [mem_range] at hx; exact ⟨x + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [mem_Icc] at hk
        simp only [term, show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega]
    have hdiff_eq : (OMA.S_mo_424483_c2.f n : ℝ) - (n : ℝ) * ∑ x ∈ range j, term x =
        (((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card : ℝ) +
        ∑ k ∈ Icc 1 j, ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
          ((((n / (k * d) : ℕ) : ℝ) - (n : ℝ) / ((k * d : ℕ) : ℝ)) -
           (((n / ((k + 1) * d) : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ))) := by
      rw [hdecomp_R, ← hsum_main_eq]
      have : ∀ k ∈ Icc 1 j,
          (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
            (((n / (k * d) : ℕ) : ℝ) - ((n / ((k + 1) * d) : ℕ) : ℝ))) -
          (∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
            ((n : ℝ) / ((k * d : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ))) =
          ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
            ((((n / (k * d) : ℕ) : ℝ) - (n : ℝ) / ((k * d : ℕ) : ℝ)) -
             (((n / ((k + 1) * d) : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ))) := by
        intro k _; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
      linarith [Finset.sum_congr rfl this, Finset.sum_sub_distrib
        (s := Icc 1 j)
        (f := fun k => ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (((n / (k * d) : ℕ) : ℝ) - ((n / ((k + 1) * d) : ℕ) : ℝ)))
        (g := fun k => ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
          ((n : ℝ) / ((k * d : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ)))]
    have hfloor_err : ∀ a b : ℕ, 0 < b → -1 ≤ ((a / b : ℕ) : ℝ) - (a : ℝ) / (b : ℝ) ∧
        ((a / b : ℕ) : ℝ) - (a : ℝ) / (b : ℝ) ≤ 0 := by
      intro a b hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have h1 : (b : ℝ) * ((a / b : ℕ) : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast Nat.mul_div_le a b
      have h2 : (a : ℝ) < (b : ℝ) * ((a / b : ℕ) : ℝ) + (b : ℝ) := by
        have := Nat.lt_div_mul_add (a := a) (b := b) hb
        have : a < b * (a / b) + b := by linarith [Nat.mul_comm (a / b) b]
        exact_mod_cast this
      constructor
      · have : (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ hb_pos]; linarith
        linarith
      · rw [sub_nonpos, le_div_iff₀ hb_pos]; linarith
    have hpart1_bd : |(((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card : ℝ)| ≤
        (n : ℝ) / (j : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      have hc : ((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card ≤ n / (j + 1) := by
        refine (Finset.card_filter_le _ _).trans ?_
        simp
      have hle1 : ((n / (j + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((j + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self n (j + 1)
      calc (((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card : ℝ)
          ≤ ((n / (j + 1) : ℕ) : ℝ) := by exact_mod_cast hc
        _ ≤ (n : ℝ) / ((j + 1 : ℕ) : ℝ) := hle1
        _ ≤ (n : ℝ) / (j : ℝ) := by gcongr; exact_mod_cast (by omega : j ≤ j + 1)
    have hpart2_bd :
        |∑ k ∈ Icc 1 j, ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
          ((((n / (k * d) : ℕ) : ℝ) - (n : ℝ) / ((k * d : ℕ) : ℝ)) -
           (((n / ((k + 1) * d) : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ)))| ≤
        (n : ℝ) / (j : ℝ) := by
      have hstep : ∀ k ∈ Icc 1 j,
          |∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
            ((((n / (k * d) : ℕ) : ℝ) - (n : ℝ) / ((k * d : ℕ) : ℝ)) -
             (((n / ((k + 1) * d) : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ)))| ≤ (j : ℝ) := by
        intro k hk
        simp only [mem_Icc] at hk
        calc _ ≤ ∑ d ∈ k.divisors, |(ArithmeticFunction.moebius d : ℝ) *
                ((((n / (k * d) : ℕ) : ℝ) - (n : ℝ) / ((k * d : ℕ) : ℝ)) -
                 (((n / ((k + 1) * d) : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ)))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ k.divisors, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
              have he1 := hfloor_err n (k * d) (by nlinarith)
              have he2 := hfloor_err n ((k + 1) * d) (by nlinarith)
              have hdiff_abs : |(((n / (k * d) : ℕ) : ℝ) - (n : ℝ) / ((k * d : ℕ) : ℝ)) -
                  (((n / ((k + 1) * d) : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ))| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith
              rw [abs_mul]
              exact mul_le_one₀ (abs_moebius_le_one d) (abs_nonneg _) hdiff_abs
          _ = (k.divisors.card : ℝ) := by simp
          _ ≤ (j : ℝ) := by
              have hsub : k.divisors ⊆ Icc 1 k := fun d hd =>
                mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
              exact_mod_cast (Finset.card_le_card hsub).trans (by simp; omega)
      calc _ ≤ ∑ k ∈ Icc 1 j, |∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
                ((((n / (k * d) : ℕ) : ℝ) - (n : ℝ) / ((k * d : ℕ) : ℝ)) -
                 (((n / ((k + 1) * d) : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ)))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Icc 1 j, (j : ℝ) := Finset.sum_le_sum hstep
        _ = (j : ℝ) * (j : ℝ) := by simp
        _ ≤ (n : ℝ) / (j : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            have h3 : j * j * j ≤ (j * j) * (j * j) := by
              have : j ≤ j * j := Nat.le_mul_self j
              exact Nat.mul_le_mul_left (j * j) this
            exact_mod_cast h3.trans hj4_le
    have hnum_bd : |(OMA.S_mo_424483_c2.f n : ℝ) - (n : ℝ) * ∑ x ∈ range j, term x| ≤
        2 * (n : ℝ) / (j : ℝ) := by
      rw [hdiff_eq]
      calc _ ≤ |(((Icc 1 (n / (j + 1))).filter fun i => Nat.gcd i (n / i) = 1).card : ℝ)| +
              |∑ k ∈ Icc 1 j, ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℝ) *
                ((((n / (k * d) : ℕ) : ℝ) - (n : ℝ) / ((k * d : ℕ) : ℝ)) -
                 (((n / ((k + 1) * d) : ℕ) : ℝ) - (n : ℝ) / (((k + 1) * d : ℕ) : ℝ)))| :=
            abs_add_le _ _
        _ ≤ (n : ℝ) / (j : ℝ) + (n : ℝ) / (j : ℝ) := add_le_add hpart1_bd hpart2_bd
        _ = 2 * (n : ℝ) / (j : ℝ) := by ring
    calc |(OMA.S_mo_424483_c2.f n : ℝ) / (n : ℝ) - ∑ x ∈ range j, term x|
        = |(OMA.S_mo_424483_c2.f n : ℝ) - (n : ℝ) * ∑ x ∈ range j, term x| / (n : ℝ) := by
          rw [show (OMA.S_mo_424483_c2.f n : ℝ) / (n : ℝ) - ∑ x ∈ range j, term x =
              ((OMA.S_mo_424483_c2.f n : ℝ) - (n : ℝ) * ∑ x ∈ range j, term x) / (n : ℝ) by
            field_simp [hn_pos.ne'], abs_div, abs_of_pos hn_pos]
      _ ≤ (2 * (n : ℝ) / (j : ℝ)) / (n : ℝ) := by gcongr
      _ = 2 / (j : ℝ) := by field_simp [hn_pos.ne']
  have hzero : Filter.Tendsto (fun n => 2 / (jseq n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hj_tendsto)
  have hdiff_zero : Filter.Tendsto (fun n => (OMA.S_mo_424483_c2.f n : ℝ) / (n : ℝ) - ∑ x ∈ range (jseq n), term x)
      Filter.atTop (nhds 0) :=
    squeeze_zero_norm' hbound hzero
  have h := hdiff_zero.add hmain_lim
  simp only [sub_add_cancel, zero_add] at h
  dsimp only [term] at h
  push_cast at h ⊢
  exact h

end OMA.P_mo_424483_c2

theorem OMA.solution : type_of% @OMA.S_mo_424483_c2.main := by
  constructor
  · intro n j hj hjn
    open Finset OMA.P_mo_424483_c2 in
    rw [mobius_decomp_k n j hj hjn]
    congr 1
    calc ∑ k ∈ Icc 1 j, ∑ d ∈ k.divisors, ArithmeticFunction.moebius d *
            ((n / (k * d) : ℕ) - (n / ((k + 1) * d) : ℕ) : ℤ)
        = ∑ kd ∈ (Icc 1 j).sigma (fun k => k.divisors),
            ArithmeticFunction.moebius kd.2 *
              ((n / (kd.1 * kd.2) : ℕ) - (n / ((kd.1 + 1) * kd.2) : ℕ) : ℤ) := by
          rw [Finset.sum_sigma']
      _ = ∑ dx ∈ (Icc 1 j).sigma (fun d => Icc 1 (j / d)),
            ArithmeticFunction.moebius dx.1 *
              ((n / (dx.2 * dx.1 * dx.1) : ℕ) - (n / ((dx.2 * dx.1 + 1) * dx.1) : ℕ) : ℤ) := by
          refine Finset.sum_bij (fun kd _ => ⟨kd.2, kd.1 / kd.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨k, d⟩ h
            simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h ⊢
            obtain ⟨⟨hk1, hkj⟩, hdvd, _⟩ := h
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
            refine ⟨⟨hd_pos, (Nat.le_of_dvd (by omega) hdvd).trans hkj⟩, ?_, ?_⟩
            · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
            · exact Nat.div_le_div_right hkj
          · intro ⟨k1, d1⟩ h1 ⟨k2, d2⟩ h2 heq
            simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at h1 h2
            simp only [Sigma.mk.inj_iff] at heq
            have hd : d1 = d2 := heq.1
            subst hd
            have hq : k1 / d1 = k2 / d1 := by simpa using heq.2
            have hk1 := Nat.mul_div_cancel' h1.2.1
            have hk2 := Nat.mul_div_cancel' h2.2.1
            exact Sigma.ext (by rw [← hk1, ← hk2, hq]) (heq_of_eq rfl)
          · intro ⟨d, x⟩ h
            simp only [mem_sigma, mem_Icc] at h
            obtain ⟨⟨hd1, hdj⟩, hx1, hxd⟩ := h
            refine ⟨⟨x * d, d⟩, ?_, ?_⟩
            · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
              refine ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega)).mp hxd⟩, dvd_mul_left d x, by nlinarith⟩
            · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel x (by omega)))
          · intro ⟨k, d⟩ h
            simp only [mem_sigma, Nat.mem_divisors] at h
            have hk : k / d * d = k := Nat.div_mul_cancel h.2.1
            dsimp only
            rw [hk]
      _ = ∑ d ∈ Icc 1 j, ArithmeticFunction.moebius d *
            ∑ x ∈ Icc 1 (j / d),
              ((n / (x * d * d) : ℕ) - (n / ((x * d + 1) * d) : ℕ) : ℤ) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
  · exact OMA.P_mo_424483_c2.tendsto_density
