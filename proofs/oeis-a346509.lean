import OMAStatements.S_oeis_a346509
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OMA.P_oeis_a346509

open OMA.S_oeis_a346509 Filter Topology

open ArithmeticFunction.vonMangoldt in
lemma not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / n else 0) := by
  intro hs
  -- Multiplying the series by x-1 gives a termwise zero limit. At primes
  -- use log u ≤ u, applied to u = n^(x-1), to dominate it by the reciprocal.
  let f (x : ℝ) (n : ℕ) := (x-1)*(residueClass a n/(n:ℝ)^x)
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hi : ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Set.Ioc 1 2 := Ioc_mem_nhdsGT (by norm_num)
  have lim : Tendsto (fun x => ∑' n, f x n) (𝓝[>] 1) (𝓝 0) := by
    suffices e : Tendsto (fun x => ∑' n, f x n) (𝓝[>] 1) (𝓝 (∑' _n : ℕ, (0:ℝ))) by simpa using e
    refine tendsto_tsum_of_dominated_convergence
      ((summable_residueClass_non_primes_div a).add hs) ?_ ?_
    · intro n
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · simp [f,residueClass_apply_zero]
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      have e := (hx.sub_const 1).mul ((tendsto_const_nhds (x:=residueClass a n)).div
        ((tendsto_const_nhds (x:=(n:ℝ))).rpow hx (.inl hn'.ne')) (by positivity))
      simpa [f] using e
    filter_upwards [hi] with x h n
    have x1 := h.1
    have nn := residueClass_nonneg a n
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f x n by unfold f; positivity)]
    unfold f
    by_cases hp : n.Prime
    · rw [if_pos hp,zero_div,zero_add]
      by_cases hm : (n:ZMod q)=a
      · rw [if_pos ⟨hp,hm⟩]
        have hn : (0:ℝ)<n := by exact_mod_cast hp.pos
        have e : (x-1)*Real.log n ≤ (n:ℝ)^(x-1) := by
          rw [← Real.log_rpow hn]
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn (x-1))]
        have r : (n:ℝ)^x=(n:ℝ)^(x-1)*n := by
          conv_lhs => rw [show x=x-1+1 by ring]
          rw [Real.rpow_add hn,Real.rpow_one]
        have l : residueClass a n=Real.log n := by
          simp [residueClass,hm,ArithmeticFunction.vonMangoldt_apply_prime hp]
        rw [l,r,← mul_div_assoc,div_le_div_iff₀ (by positivity) hn,one_mul]
        exact mul_le_mul_of_nonneg_right e hn.le
      · simp [residueClass,hm]
    · rw [if_neg hp,if_neg (fun h => hp h.1),add_zero]
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · simp [residueClass_apply_zero]
      have hpow : (n:ℝ) ≤ (n:ℝ)^x := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n) x1.le
      exact (mul_le_of_le_one_left (by positivity) (by linarith [h.2] : x-1≤1)).trans
        (div_le_div_of_nonneg_left nn (by positivity) hpow)
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have e : Tendsto (fun x => (∑' n, f x n) + (x-1)*C) (𝓝[>] 1) (𝓝 0) := by
    simpa using lim.add ((hx.sub_const 1).mul_const C)
  have pos : 0 < (q.totient:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))
  refine pos.not_ge (ge_of_tendsto e ?_)
  filter_upwards [hi] with x h
  have p := sub_pos.mpr h.1
  simp only [f,tsum_mul_left]
  have u := mul_le_mul_of_nonneg_left (hC h) p.le
  rw [mul_sub,← mul_div_assoc,mul_div_cancel_left₀ _ p.ne'] at u
  linarith

lemma exists_finset_prod_lt (d : ℕ) (hd : d.Coprime 10) (hdlt : d < 10) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 10 = d) ∧
      ∏ p ∈ P, (1 - (1 : ℝ) / p) < δ := by
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod 10) = (d : ZMod 10) then (1 : ℝ) / (n : ℝ) else 0
  have hunit : IsUnit (d : ZMod 10) := (ZMod.isUnit_iff_coprime d 10).mpr hd
  have hns : ¬ Summable f := not_summable_prime_recip_mod hunit
  have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by dsimp only [f]; split_ifs <;> positivity)).mp hns
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (Real.log (1 / δ))).exists
  let P := (Finset.range N).filter (fun n => n.Prime ∧ n % 10 = d)
  refine ⟨P, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  have hsum_eq : ∑ p ∈ P, (1 : ℝ) / p = ∑ n ∈ Finset.range N, f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f]
    have hiff : (n : ZMod 10) = (d : ZMod 10) ↔ n % 10 = d := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hdlt]
    simp [hiff]
  have hprod_le : ∏ p ∈ P, (1 - (1 : ℝ) / p) ≤ Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le
      have : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
    · linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
  have hexp_lt : Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) < δ := by
    rw [← Real.exp_log hδ]
    apply Real.exp_lt_exp.mpr
    rw [hsum_eq]
    have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    linarith
  exact hprod_le.trans_lt hexp_lt

-- A single period of the coprime residues. We can discard the
-- last-digit restriction entirely in the upper bound for exceptions.
lemma thin (L N M U : ℕ) (hM : 0<M) (hu : M≤U) (hn : N≤20*U)
    (ε : ℝ) (hφ : (M.totient:ℝ)/M<ε/21) :
    (((Finset.Ico L (L+N)).filter M.Coprime).card:ℝ) < ε*U := by
  have count := Nat.Ico_filter_coprime_le L N hM.ne'
  have h : ((Finset.Ico L (L+N)).filter M.Coprime).card*M ≤ M.totient*(21*U) := by
    apply (Nat.mul_le_mul_right _ count).trans
    rw [mul_assoc,add_mul,one_mul]
    exact Nat.mul_le_mul_left _ (by have := Nat.div_mul_le_self N M; omega)
  apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ)<M)).mp
  calc
    _ ≤ (M.totient:ℝ)*(21*U) := by exact_mod_cast h
    _ < (ε/21*M)*(21*U) := mul_lt_mul_of_pos_right
      ((div_lt_iff₀ (by positivity)).mp hφ) (by have : 0<U := hM.trans_le hu; positivity)
    _ = _ := by ring

theorem main_proof :
    Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) atTop (nhds (10 : ℝ)) := by
  have hdens : Tendsto (fun n : ℕ => (a n : ℝ) / (9 * (10 : ℝ) ^ (n - 2))) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨P, hP, hprod⟩ := exists_finset_prod_lt 1 (by decide) (by decide) (ε / 21) (by linarith)
    let M := ∏ p ∈ P, p
    have hM : 0<M := Finset.prod_pos fun p hp => (hP p hp).1.pos
    have hφ : (M.totient:ℝ)/M < ε/21 := by
      have e := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors M)
      rw [show M.primeFactors=P from Nat.primeFactors_prod (fun p hp => (hP p hp).1)] at e
      push_cast at e
      rw [e,mul_div_cancel_left₀ _ (by positivity)]
      simpa only [one_div] using hprod
    refine ⟨M+2,fun n hn => ?_⟩
    let k := 10^(n-2)
    have hk : M<k := lt_of_le_of_lt (by omega : M≤n-2) (Nat.lt_pow_self (by decide))
    have lo : 10^(n-1)=10*k := by
      unfold k
      rw [show n-1=1+(n-2) by omega,pow_add] <;> rfl
    have hi : 10^n=100*k := by
      unfold k
      nth_rw 1 [show n=2+(n-2) by omega]
      rw [pow_add] <;> rfl
    let _ := Classical.decPred IsProdGt1End1
    let All := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun m => m % 10 = 1)
    let Good := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter IsProdGt1End1
    let Bad := (Finset.Ico (10^(n-1)) (10^n)).filter M.Coprime
    have hGood_sub : Good ⊆ All := fun m hm => by
      rcases Finset.mem_filter.mp hm with ⟨hmI, x, y, _, _, hx, hy, rfl⟩
      exact Finset.mem_filter.mpr ⟨hmI, by rw [Nat.mul_mod, hx, hy]⟩
    have hGood_ge : All.card ≤ Good.card + Bad.card := by
      have hsub : All ⊆ Good ∪ Bad := fun m hm => by
        by_cases hbad : ∀ p ∈ P, ¬ p ∣ m
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,
            Nat.coprime_prod_left_iff.mpr fun p hp => (hP p hp).1.coprime_iff_not_dvd.mpr (hbad p hp)⟩)
        · push Not at hbad
          rcases hbad with ⟨p, hp, hpm⟩
          rcases Finset.mem_filter.mp hm with ⟨hmI, hm1⟩
          obtain ⟨y, hy⟩ := hpm
          have hp_le : p≤M := Nat.le_of_dvd hM (Finset.dvd_prod_of_mem _ hp)
          have hp_lt : p < 10^(n-1) := by omega
          have hm_ge : 10 ^ (n - 1) ≤ m := (Finset.mem_Ico.mp hmI).1
          have hy1 : 1 < y := by nlinarith
          have hp10 : p % 10 = 1 := (hP p hp).2
          have hy10 : y % 10 = 1 := by
            have : (p * y) % 10 = 1 := by rwa [← hy]
            rw [Nat.mul_mod, hp10, one_mul, Nat.mod_mod] at this
            exact this
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmI, p, y, (hP p hp).1.one_lt, hy1, hp10, hy10, hy⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have size : All.card = 9*k := by
      symm
      rw [← Finset.card_range (9*k)]
      refine Finset.card_bij (fun j _ => 10^(n-1)+10*j+1) ?_ ?_ ?_
      · intro j hj
        simp only [All,Finset.mem_filter,Finset.mem_Ico,Finset.mem_range] at *
        omega
      · intro j _ t _ h
        omega
      · intro m hm
        simp only [All,Finset.mem_filter,Finset.mem_Ico] at hm
        exact ⟨m/10-1*k,Finset.mem_range.mpr (by omega),by omega⟩
    have err : (Bad.card:ℝ)<ε*(9*(10:ℝ)^(n-2)) := by
      have t := thin (10^(n-1)) (90*k) M (9*k) hM (by omega) (by omega) ε hφ
      rw [show 10^(n-1)+90*k=10^n by omega] at t
      simpa only [k,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using t
    have lower : 9*(10:ℝ)^(n-2) ≤ a n + (Bad.card:ℝ) := by
      change _ ≤ (Good.card:ℝ)+_
      rw [size] at hGood_ge
      exact_mod_cast hGood_ge
    have upper : (a n:ℝ) ≤ 9*(10:ℝ)^(n-2) := by
      change (Good.card:ℝ) ≤ _
      exact_mod_cast (Finset.card_le_card hGood_sub).trans_eq size
    rw [Real.dist_eq,abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
      linarith
    · have h : (a n:ℝ)/(9*(10:ℝ)^(n-2)) ≤ 1 := (div_le_one (by positivity)).mpr upper
      linarith
  have hratio := (hdens.div (hdens.comp (tendsto_sub_atTop_nat 1)) one_ne_zero).const_mul (10 : ℝ)
  rw [div_one,mul_one] at hratio
  refine hratio.congr' (eventually_atTop.mpr ⟨3, fun n hn => ?_⟩)
  have hpow : (10 : ℝ) ^ (n - 2) = 10 * (10 : ℝ) ^ (n - 3) := by
    rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]
  simp only [Pi.div_apply,Function.comp_apply,show n-1-2=n-3 by omega,hpow]
  have h10ne : (10 : ℝ) ^ (n - 3) ≠ 0 := by positivity
  field_simp

end OMA.P_oeis_a346509

theorem OMA.solution : type_of% @OMA.S_oeis_a346509.main := OMA.P_oeis_a346509.main_proof
