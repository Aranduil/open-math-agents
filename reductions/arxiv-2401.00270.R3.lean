import OMAStatements.S_arxiv_2401_00270
import Mathlib

/- 
改编自 Félix Doublet 发起的 bcc-primes（OpenAI Codex，GPT-6），版本 e5375e40。
包含 Scott D. Hughes 的 chowla-shifted-primes-lean v1.0.0 的改编。
Copyright 2026 Scott D. Hughes. Apache License 2.0.
https://github.com/FelixDou/bcc-primes
合并数学依赖，裁剪无关结论，适配 Lean 4.33.1。
-/
namespace OMA.R_arxiv_2401_00270_R3
open Finset Filter
open scoped Classical
private noncomputable def sPart (Z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Z), p ^ n.factorization p
private noncomputable def rPart (Z : ℝ) (n : ℕ) : ℕ := n / sPart Z n
open Complex in
private def Adm (x κ M : ℝ) (α : ℤ → ℂ) : Prop :=
  ∃ (v M1 M2 : ℝ) (g0 : ℕ → ℂ), |v| ≤ x ∧ M ≤ M1 ∧ M1 ≤ M2 ∧ M2 ≤ 2 * M ∧ (∀ n : ℕ, ‖g0 n‖ ≤ 1) ∧
    ∀ m : ℤ, α m =
      if M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2 then
        (m : ℂ) ^ ((v : ℂ) * I) * g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) *
          ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ) *
          (if x ^ (1 / 5 : ℝ) < (rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat : ℝ) then 1 else 0)
      else 0
private noncomputable def EngSum (K : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (ν : ℤ) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ) : ℂ :=
  ∑ a : (i : Fin K) → {p : ℕ // p ∈ (P i).filter Nat.Prime}, (∏ r ∈ (∏ i, (a i).val).primeFactors, ξ r) *
    ∑ m ∈ Finset.Icc (1 : ℤ) ⌊2 * M⌋, ∑ kk ∈ Finset.Icc (1 : ℤ) ⌊2 * N⌋,
      if ((∏ i, (a i).val : ℕ) : ℤ) ∣ m * kk + ν then γ ((m * kk + ν) / ((∏ i, (a i).val : ℕ) : ℤ)) * α m * β kk else 0
private def EngineBody : Prop :=
  ∀ (c κ θ C D cX : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ C → 0 < D → 0 < cX →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (K : ℕ) (P : Fin K → Finset ℕ) (w : Fin K → ℝ) (_ : K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
          (∀ i : Fin K, P i = (Finset.range (⌊Real.exp (c * w i)⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ Real.exp (w i) < (p : ℝ))) →
          (∀ i j : Fin K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * w i ≤ w j) →
          (∀ i : Fin K, Cflat * Real.log (Real.log x) ≤ w i) →
          (∀ i : Fin K, c * w i ≤ Real.log x ^ θ) →
          x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
          (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
          Adm x κ M α →
          (∀ s : ℤ, β s ≠ 0 → N < (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
            ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
          (∀ s : ℤ, ‖β s‖ ≤ Real.log x ^ C) →
          ‖EngSum K P w ν M N γ ξ α β‖ ≤ Ch * x * Real.log x ^ (-D)
private def ZAt (δ C0 c C x0 : ℝ) : Prop :=
  ∀ x : ℝ, x0 ≤ x → ∀ N u a b : ℝ, x ^ δ ≤ N → 1 ≤ |u| → |u| ≤ x ^ C0 → N ≤ a → b ≤ 2 * N →
    ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ ≤ C * (N / |u| + N ^ (1 - c))
private def ZBody : Prop :=
  ∀ δ C0 : ℝ, 0 < δ → 0 < C0 → ∃ c C x0 : ℝ, 0 < c ∧ ZAt δ C0 c C x0
open Complex in
private def MsttBody : Prop :=
  ∀ α A : ℝ, 0 < α → α ≤ 1 → 0 < A → ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ A →
    ∀ t : ℝ, |t| ≤ X → ∀ a b : ℝ, X ^ α ≤ a → b ≤ 2 * X ^ α →
      ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l / (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        K * X ^ (α / 2) * Real.log X ^ (-A)
private def MuPNT : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ C * x * Real.log x ^ (-A)
private def Comparison : Prop :=
  ∃ (N : ℕ) (B C : ℝ), ∀ᶠ x : ℝ in atTop, ∀ (S T : ℕ → Prop) [DecidablePred S] [DecidablePred T],
    let t (i : Fin (N+1)) := Real.log x ^ (1 / 10 : ℝ) * (16 : ℝ) ^ i.val
    let P (i : Fin (N+1)) := (range (⌊Real.exp (2 * t i)⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ Real.exp (t i) < (q : ℝ))
    let w := Real.log x ^ max B 1
    let M (n : ℕ) := (∏ r ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (r : ℝ) / ((r : ℝ) - 1)) *
      (if ∀ r ∈ n.primeFactors, w < (r : ℝ) then 1 else 0)
    let d (a h : ℕ) := ((a * h : ℕ) : ℤ) - 2
    let Q (a : ℕ) := (Icc 1 (⌊2*x⌋₊ + 2)).filter (fun h : ℕ =>
      h.Prime ∧ T h ∧ x < (d a h : ℝ) ∧ (d a h : ℝ) ≤ 2*x)
    (∑ u : (i : Fin (N+1)) → {q : ℕ // q ∈ P i},
      if ∀ i, S (u i).val then
        let a := ∏ i, (u i).val
        ∑ h ∈ Q a, (M (d a h).toNat -
          (if (d a h).toNat.Prime then Real.log ((d a h).toNat : ℝ) else 0))
      else 0) ≤ C * x / Real.log x ^ 2
private def LowerSieve : Prop :=
  ∀ (N : ℕ) (B : ℝ), ∃ m : ℝ, 0 < m ∧ ∀ᶠ x : ℝ in atTop,
    let t (i : Fin (N+1)) := Real.log x ^ (1 / 10 : ℝ) * (16 : ℝ) ^ i.val
    let P (i : Fin (N+1)) := (range (⌊Real.exp (2 * t i)⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ Real.exp (t i) < (q : ℝ))
    let w := Real.log x ^ max B 1
    let M (n : ℕ) := (∏ r ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (r : ℝ) / ((r : ℝ) - 1)) *
      (if ∀ r ∈ n.primeFactors, w < (r : ℝ) then 1 else 0)
    let d (a h : ℕ) := ((a * h : ℕ) : ℤ) - 2
    let Q (a : ℕ) := (Icc 1 (⌊2*x⌋₊ + 2)).filter (fun h : ℕ =>
      h.Prime ∧ h % 4 = 3 ∧ x < (d a h : ℝ) ∧ (d a h : ℝ) ≤ 2*x)
    ∀ u : (i : Fin (N+1)) → {q : ℕ // q ∈ P i},
      let a := ∏ i, (u i).val
      m * x / ((a : ℝ) * Real.log x) ≤ ∑ h ∈ Q a, M (d a h).toNat
private def Harmonic : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
    c ≤ ∑ q ∈ (range (⌊Real.exp (2*t)⌋₊ + 1)).filter
      (fun q : ℕ => q.Prime ∧ Real.exp t < (q : ℝ)),
      if q % 4 = 3 then (1 : ℝ) / q else 0

/-- 从双线性估计和 Möbius 和的界推出带有素数筛选条件的比较式。 -/
def H1 : Prop := EngineBody → MuPNT → Comparison
/-- 筛法模型的下界及各素数区间上的调和质量。 -/
def H2 : Prop := LowerSieve ∧ Harmonic
/-- 用幂和与带特征的 Möbius 和控制双线性型。 -/
def H3 : Prop := ZBody → MsttBody → EngineBody
/-- 幂和、带特征的 Möbius 和与 Mertens 函数的估计。 -/
def H4 : Prop := ZBody ∧ MsttBody ∧ MuPNT
lemma tuple_mass {K : ℕ} (P : Fin K → Finset ℕ) :
    (∑ u : (i : Fin K) → {q : ℕ // q ∈ P i},
      if ∀ i, (u i).val % 4 = 3 then (1 : ℝ) / (↑(∏ i, (u i).val) : ℝ) else 0) =
      ∏ i, ∑ q ∈ P i, if q % 4 = 3 then (1 : ℝ) / q else 0 := by
  let f (i : Fin K) (q : {q : ℕ // q ∈ P i}) : ℝ :=
    if q.val % 4 = 3 then 1 / (q.val : ℝ) else 0
  calc
    _ = ∑ u : (i : Fin K) → {q : ℕ // q ∈ P i}, ∏ i, f i (u i) := by
      apply sum_congr rfl
      intro u _
      unfold f
      rw [Fintype.prod_ite_zero, prod_div_distrib, prod_const_one, Nat.cast_prod]
      split_ifs <;> rfl
    _ = ∏ i, ∑ q, f i q := (Fintype.prod_sum f).symm
    _ = _ := by
      apply prod_congr rfl
      intro i _
      exact sum_coe_sort (P i) (fun q : ℕ => if q % 4 = 3 then (1 : ℝ) / q else 0)
lemma factors_ok {K : ℕ} (u : Fin K → ℕ) (hp : ∀ i, (u i).Prime)
    (hu : ∀ i, u i % 4 = 3) {h : ℕ} (hh : h.Prime) (hh3 : h % 4 = 3) :
    ∀ q ∈ ((∏ i, u i) * h).primeFactors, q % 4 = 3 := by
  intro q hq
  obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases hq'.dvd_mul.mp hd with ha | hb
  · obtain ⟨i, _, hi⟩ := (hq'.prime.dvd_finsetProd_iff u).mp ha
    rw [(Nat.prime_dvd_prime_iff_eq hq' (hp i)).mp hi]
    exact hu i
  · rw [(Nat.prime_dvd_prime_iff_eq hq' hh).mp hb]
    exact hh3
lemma no_hits {K : ℕ} {P : Fin K → Finset ℕ}
    (hp : ∀ i, ∀ q ∈ P i, q.Prime)
    {x : ℝ} {b : ℕ} (hbx : (b : ℝ) < x)
    (hn : ¬ ∃ p : ℕ, (p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3) ∧ b < p)
    (u : (i : Fin K) → {q : ℕ // q ∈ P i}) (hu : ∀ i, (u i).val % 4 = 3)
    {h : ℕ} (hh : h.Prime) (hh3 : h % 4 = 3)
    (hx : x < (((((∏ i, (u i).val) * h : ℕ) : ℤ) - 2 : ℤ) : ℝ)) :
    ¬ (((((∏ i, (u i).val) * h : ℕ) : ℤ) - 2 : ℤ).toNat).Prime := by
  let a : ℕ := ∏ i, (u i).val
  have hv : (b : ℤ) < ((a * h : ℕ) : ℤ) - 2 := by exact_mod_cast hbx.trans hx
  intro hprime
  apply hn
  refine ⟨(((a * h : ℕ) : ℤ) - 2).toNat, ⟨hprime, ?_⟩, by omega⟩
  rw [show (((a * h : ℕ) : ℤ) - 2).toNat + 2 = a * h by omega]
  exact factors_ok (fun i => (u i).val) (fun i => hp i _ (u i).property) hu hh hh3
lemma saving {m d x L C : ℝ} (hm : 0 < m) (hd : 0 < d) (hx : 0 < x)
    (hl : 0 < L) (h : C / (m * d) < L) :
    C * x / L ^ 2 < m * x / L * d := by
  have h' := (div_lt_iff₀ (mul_pos hm hd)).mp h
  have hv := mul_lt_mul_of_pos_right h' hx
  field_simp
  nlinarith
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_arxiv_2401_00270.main := by
  intro hcmp hlower hbil han
  obtain ⟨h2,h3⟩ := hlower
  have h1 := hcmp (hbil han.1 han.2.1) han.2.2
  obtain ⟨N, B, C, hcmp⟩ := h1
  obtain ⟨m, hm, hmodel⟩ := h2 N B
  obtain ⟨c, hc, hband⟩ := h3
  apply Set.infinite_of_forall_exists_gt
  intro b
  by_contra hfinite
  let W (x : ℝ) (i : Fin (N+1)) := Real.log x ^ (1 / 10 : ℝ) * (16 : ℝ) ^ i.val
  let F (v : ℝ) := (range (⌊Real.exp (2*v)⌋₊ + 1)).filter
    (fun q : ℕ => q.Prime ∧ Real.exp v < (q : ℝ))
  have hev : ∀ᶠ x : ℝ in atTop, ∀ i : Fin (N+1),
      c ≤ ∑ q ∈ F (W x i), if q % 4 = 3 then (1 : ℝ)/q else 0 := by
    apply eventually_all.mpr
    intro i
    have hw : Tendsto (fun x => W x i) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 10)).comp
        Real.tendsto_log_atTop).atTop_mul_const (by positivity : (0:ℝ) < 16 ^ i.val)
    exact hw.eventually hband
  obtain ⟨x, he, hlower, ht, hbx, hx, hbig⟩ :=
    (hcmp.and (hmodel.and (hev.and ((eventually_gt_atTop (b : ℝ)).and
      ((eventually_gt_atTop (1 : ℝ)).and
        (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (C / (m * c ^ (N+1)))))))))).exists
  have hx0 : 0 < x := by linarith
  have hL := Real.log_pos hx
  let P (i : Fin (N+1)) := F (W x i)
  have hp : ∀ i, ∀ q ∈ P i, q.Prime := fun _ _ h => (mem_filter.mp h).2.1
  let d (a h : ℕ) := ((a * h : ℕ) : ℤ) - 2
  let Q (a : ℕ) := (Icc 1 (⌊2*x⌋₊ + 2)).filter (fun h : ℕ =>
      h.Prime ∧ h % 4 = 3 ∧ x < (d a h : ℝ) ∧ (d a h : ℝ) ≤ 2*x)
  let w := Real.log x ^ max B 1
  let M (n : ℕ) := (∏ r ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (r : ℝ) / ((r : ℝ) - 1)) *
    (if ∀ r ∈ n.primeFactors, w < (r : ℝ) then 1 else 0)
  have hprod : c ^ (N+1) ≤
      ∏ i, ∑ q ∈ P i, if q % 4 = 3 then (1 : ℝ) / q else 0 := by
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod (s := (univ : Finset (Fin (N+1)))) (fun _ _ => hc.le)
        (fun i _ => ht i))
  apply (saving hm (pow_pos hc (N+1)) hx0 hL hbig).not_ge
  calc
    _ ≤ m * x / Real.log x *
        (∑ u : (i : Fin (N+1)) → {q : ℕ // q ∈ P i},
          if ∀ i, (u i).val % 4 = 3 then (1 : ℝ) / (↑(∏ i, (u i).val) : ℝ) else 0) := by
      rw [tuple_mass]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ (∑ u : (i : Fin (N+1)) → {q : ℕ // q ∈ P i},
        if ∀ i, (u i).val % 4 = 3 then
          let a := ∏ i, (u i).val
          ∑ h ∈ Q a, (M (d a h).toNat -
            (if (d a h).toNat.Prime then Real.log ((d a h).toNat : ℝ) else 0))
        else 0) := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro u _
      by_cases hu : ∀ i, (u i).val % 4 = 3
      · rw [if_pos hu, if_pos hu]
        let a := ∏ i, (u i).val
        calc
          _ = m * x / ((a : ℝ) * Real.log x) := by
            dsimp only [a]
            rw [div_mul_div_comm, mul_one, mul_comm (Real.log x)]
          _ ≤ ∑ h ∈ Q a, M (d a h).toNat := hlower u
          _ ≤ _ := by
            apply sum_le_sum
            intro h hh
            obtain ⟨_, hh', hh3, hx', _⟩ := mem_filter.mp hh
            have hnp : ¬ (d a h).toNat.Prime := no_hits hp hbx hfinite u hu hh' hh3 hx'
            rw [if_neg hnp, sub_zero]
      · rw [if_neg hu, if_neg hu, mul_zero]
    _ ≤ _ := he (fun q => q % 4 = 3) (fun q => q % 4 = 3)
end OMA.R_arxiv_2401_00270_R3
