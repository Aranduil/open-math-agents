import OMAReductions.R_arxiv_2609_28509_R1_H3_R1
import Mathlib

open scoped BigOperators Topology

namespace OMA_Arxiv2609_R1_H3_R1_H1

open OMA.S_arxiv_2609_28509

private abbrev TailSet (r : ℕ) := {A : Finset ℕ // ∀ i ∈ A, r < i}

private lemma real_one_sub_pow_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) (hm : 1 ≤ m) :
    0 < 1 - q ^ m := by
  have h1 : q ^ m < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  linarith

private lemma real_hasProd_tail (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) :
    ∃ P : ℝ, 0 < P ∧ HasProd (fun k : ℕ => 1 - q ^ (r + 1 + k)) P := by
  have hsum_geom : Summable (fun k : ℕ => q ^ (r + 1 + k) / (1 - q)) := by
    have h0 : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0.le hq1
    have h1 : (fun k : ℕ => q ^ (r + 1 + k) / (1 - q)) =
        (fun k : ℕ => (q ^ (r + 1) / (1 - q)) * q ^ k) := by
      funext k
      rw [pow_add]
      ring
    rw [h1]
    exact h0.mul_left _
  have hsum_log : Summable (fun k : ℕ => Real.log (1 - q ^ (r + 1 + k))) := by
    refine Summable.of_norm_bounded hsum_geom (fun k => ?_)
    have hpos : 0 < 1 - q ^ (r + 1 + k) := real_one_sub_pow_pos hq0 hq1 _ (by omega)
    have hle1 : 1 - q ^ (r + 1 + k) ≤ 1 := by
      have : 0 ≤ q ^ (r + 1 + k) := pow_nonneg hq0.le _
      linarith
    have hlog_nonpos : Real.log (1 - q ^ (r + 1 + k)) ≤ 0 := Real.log_nonpos hpos.le hle1
    rw [Real.norm_eq_abs, abs_of_nonpos hlog_nonpos, ← Real.log_inv]
    have h1 : Real.log (1 - q ^ (r + 1 + k))⁻¹ ≤ (1 - q ^ (r + 1 + k))⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have h2 : (1 - q ^ (r + 1 + k))⁻¹ - 1 = q ^ (r + 1 + k) / (1 - q ^ (r + 1 + k)) := by
      field_simp [hpos.ne']
      ring
    have h3 : q ^ (r + 1 + k) / (1 - q ^ (r + 1 + k)) ≤ q ^ (r + 1 + k) / (1 - q) := by
      have hpow : q ^ (r + 1 + k) ≤ q := by
        simpa [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le (show 1 ≤ r + 1 + k by omega)
      exact div_le_div_of_nonneg_left (pow_nonneg hq0.le _) (by linarith) (by linarith)
    linarith
  refine ⟨Real.exp (∑' k : ℕ, Real.log (1 - q ^ (r + 1 + k))), Real.exp_pos _, ?_⟩
  have hprod := hsum_log.hasSum.rexp
  convert hprod using 1
  funext k
  exact (Real.exp_log (real_one_sub_pow_pos hq0 hq1 _ (by omega))).symm

private lemma real_tprod_split (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) :
    (∏' n : ℕ, (1 - q ^ (n + 1))) =
      (∏ j ∈ Finset.range r, (1 - q ^ (j + 1))) * (∏' k : ℕ, (1 - q ^ (r + 1 + k))) := by
  obtain ⟨P₀, _, h0⟩ := real_hasProd_tail q hq0 hq1 0
  obtain ⟨Pr, _, hr⟩ := real_hasProd_tail q hq0 hq1 r
  have hfun0 : (fun k : ℕ => 1 - q ^ (0 + 1 + k)) = (fun n : ℕ => 1 - q ^ (n + 1)) := by
    funext n; congr 2; omega
  rw [hfun0] at h0
  rw [h0.tprod_eq, hr.tprod_eq]
  have hlim1 : Filter.Tendsto (fun N => ∏ n ∈ Finset.range (N + r), (1 - q ^ (n + 1)))
      Filter.atTop (𝓝 P₀) :=
    h0.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat r)
  have hlim2 : Filter.Tendsto
      (fun N => (∏ j ∈ Finset.range r, (1 - q ^ (j + 1))) *
        (∏ k ∈ Finset.range N, (1 - q ^ (r + 1 + k))))
      Filter.atTop (𝓝 ((∏ j ∈ Finset.range r, (1 - q ^ (j + 1))) * Pr)) :=
    hr.tendsto_prod_nat.const_mul _
  have heq : (fun N => ∏ n ∈ Finset.range (N + r), (1 - q ^ (n + 1))) =
      (fun N => (∏ j ∈ Finset.range r, (1 - q ^ (j + 1))) *
        (∏ k ∈ Finset.range N, (1 - q ^ (r + 1 + k)))) := by
    funext N
    rw [add_comm N r, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 2
    omega
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

private def tailFinset (r N : ℕ) : Finset (TailSet r) :=
  (Finset.Ioc r (r + N)).powerset.attach.map
    ⟨fun (s : ↥(Finset.Ioc r (r + N)).powerset) =>
        ⟨s.1, fun i hi => (Finset.mem_Ioc.mp (Finset.mem_powerset.mp s.2 hi)).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun x : TailSet r => x.1) h)⟩

private lemma sum_tailFinset (c q : ℝ) (r N : ℕ) :
    ∑ A ∈ tailFinset r N, c ^ A.1.card * q ^ (∑ i ∈ A.1, i) =
      ∏ k ∈ Finset.range N, (1 + c * q ^ (r + 1 + k)) := by
  dsimp only [tailFinset]
  rw [Finset.sum_map]
  change ∑ s ∈ (Finset.Ioc r (r + N)).powerset.attach, c ^ s.1.card * q ^ (∑ i ∈ s.1, i) = _
  rw [Finset.sum_attach (Finset.Ioc r (r + N)).powerset
    (fun A => c ^ A.card * q ^ (∑ i ∈ A, i))]
  have hprod : ∏ i ∈ Finset.Ioc r (r + N), (1 + c * q ^ i) =
      ∑ A ∈ (Finset.Ioc r (r + N)).powerset, ∏ i ∈ A, (c * q ^ i) := by
    rw [Finset.prod_one_add]
  have hterms : ∑ A ∈ (Finset.Ioc r (r + N)).powerset, c ^ A.card * q ^ (∑ i ∈ A, i) =
      ∑ A ∈ (Finset.Ioc r (r + N)).powerset, ∏ i ∈ A, (c * q ^ i) := by
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  rw [hterms, ← hprod]
  refine Finset.prod_bij (fun i _ => i - (r + 1)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ioc] at hi
    rw [Finset.mem_range]
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    rw [Finset.mem_Ioc] at hi₁ hi₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨r + 1 + k, ?_, by omega⟩
    rw [Finset.mem_Ioc]
    omega
  · intro i hi
    rw [Finset.mem_Ioc] at hi
    have hidx : r + 1 + (i - (r + 1)) = i := by omega
    rw [hidx]

private lemma tailSet_summable_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) :
    Summable (fun A : TailSet r => q ^ (∑ i ∈ A.1, i)) ∧
      ∑' A : TailSet r, q ^ (∑ i ∈ A.1, i) ≤ Real.exp (1 / (1 - q)) := by
  have hbd : ∀ F : Finset (TailSet r),
      ∑ A ∈ F, q ^ (∑ i ∈ A.1, i) ≤ Real.exp (1 / (1 - q)) := by
    intro F
    let N : ℕ := F.sup (fun A => A.1.sup id)
    have hsub : F ⊆ tailFinset r N := by
      intro A hA
      unfold tailFinset
      rw [Finset.mem_map]
      have hAp : A.1 ∈ (Finset.Ioc r (r + N)).powerset := by
        rw [Finset.mem_powerset]
        intro i hi
        rw [Finset.mem_Ioc]
        refine ⟨A.2 i hi, ?_⟩
        have h1 : i ≤ A.1.sup id := Finset.le_sup (f := id) hi
        have h2 : A.1.sup id ≤ N := Finset.le_sup (f := fun A : TailSet r => A.1.sup id) hA
        omega
      exact ⟨⟨A.1, hAp⟩, Finset.mem_attach _ _, rfl⟩
    calc ∑ A ∈ F, q ^ (∑ i ∈ A.1, i)
        ≤ ∑ A ∈ tailFinset r N, q ^ (∑ i ∈ A.1, i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq0.le _)
      _ = ∑ A ∈ tailFinset r N, (1 : ℝ) ^ A.1.card * q ^ (∑ i ∈ A.1, i) := by simp
      _ = ∏ k ∈ Finset.range N, (1 + 1 * q ^ (r + 1 + k)) := sum_tailFinset 1 q r N
      _ ≤ ∏ k ∈ Finset.range N, Real.exp (q ^ (r + 1 + k)) := by
          refine Finset.prod_le_prod (fun k _ => by positivity) (fun k _ => ?_)
          rw [one_mul, add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ k ∈ Finset.range N, q ^ (r + 1 + k)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / (1 - q)) := by
          apply Real.exp_le_exp.mpr
          have h1 : ∑ k ∈ Finset.range N, q ^ (r + 1 + k) ≤ ∑ k ∈ Finset.range N, q ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
          have h2 : ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
            rw [geom_sum_eq hq1.ne]
            have hpos : 0 < 1 - q := by linarith
            have hne1 : q - 1 ≠ 0 := by linarith
            have heq : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
              field_simp [hne1, hpos.ne']
              ring
            rw [heq]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le N]) hpos.le
          exact h1.trans h2
  have hsum : Summable (fun A : TailSet r => q ^ (∑ i ∈ A.1, i)) :=
    summable_of_sum_le (fun _ => pow_nonneg hq0.le _) hbd
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbd⟩

private lemma euler_tail_hasSum (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) :
    HasSum (fun A : TailSet r => (-1 : ℝ) ^ A.1.card * q ^ (∑ i ∈ A.1, i))
      (∏' k : ℕ, (1 - q ^ (r + 1 + k))) := by
  have hnorm : Summable (fun A : TailSet r => ‖(-1 : ℝ) ^ A.1.card * q ^ (∑ i ∈ A.1, i)‖) := by
    have h1 := (tailSet_summable_bound q hq0 hq1 r).1
    convert h1 using 1
    funext A
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (pow_nonneg hq0.le _)]
  have hsum : Summable (fun A : TailSet r => (-1 : ℝ) ^ A.1.card * q ^ (∑ i ∈ A.1, i)) :=
    Summable.of_norm hnorm
  have htend_fin : Filter.Tendsto (tailFinset r) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro F
    refine ⟨F.sup (fun A => A.1.sup id), fun N hN A hA => ?_⟩
    unfold tailFinset
    rw [Finset.mem_map]
    have hAp : A.1 ∈ (Finset.Ioc r (r + N)).powerset := by
      rw [Finset.mem_powerset]
      intro i hi
      rw [Finset.mem_Ioc]
      refine ⟨A.2 i hi, ?_⟩
      have h1 : i ≤ A.1.sup id := Finset.le_sup (f := id) hi
      have h2 : A.1.sup id ≤ F.sup (fun A => A.1.sup id) :=
        Finset.le_sup (f := fun A : TailSet r => A.1.sup id) hA
      omega
    exact ⟨⟨A.1, hAp⟩, Finset.mem_attach _ _, rfl⟩
  have hlim1 : Filter.Tendsto
      (fun N => ∑ A ∈ tailFinset r N, (-1 : ℝ) ^ A.1.card * q ^ (∑ i ∈ A.1, i))
      Filter.atTop (𝓝 (∑' A : TailSet r, (-1 : ℝ) ^ A.1.card * q ^ (∑ i ∈ A.1, i))) :=
    hsum.hasSum.comp htend_fin
  have hlim2 : Filter.Tendsto
      (fun N => ∏ k ∈ Finset.range N, (1 - q ^ (r + 1 + k)))
      Filter.atTop (𝓝 (∏' k : ℕ, (1 - q ^ (r + 1 + k)))) := by
    obtain ⟨P, _, hP⟩ := real_hasProd_tail q hq0 hq1 r
    rw [hP.tprod_eq]
    exact hP.tendsto_prod_nat
  have heq_fn : (fun N => ∑ A ∈ tailFinset r N, (-1 : ℝ) ^ A.1.card * q ^ (∑ i ∈ A.1, i)) =
      (fun N => ∏ k ∈ Finset.range N, (1 - q ^ (r + 1 + k))) := by
    funext N
    rw [sum_tailFinset (-1) q r N]
    refine Finset.prod_congr rfl fun k _ => by ring
  rw [heq_fn] at hlim1
  rw [← tendsto_nhds_unique hlim1 hlim2]
  exact hsum.hasSum

private abbrev Idx := Σ rs : ℕ × ℕ, TailSet rs.1 × TailSet rs.2

private def deg (a b t : ℕ) (p : Idx) : ℕ :=
  t + 3 * p.1.1 ^ 2 + 31 * p.1.1 * p.1.2 + 93 * p.1.2 ^ 2 + a * p.1.1 + b * p.1.2 +
    (∑ i ∈ p.2.1.1, i) + 31 * (∑ j ∈ p.2.2.1, j)

private def termR (a b t : ℕ) (x : ℝ) (p : Idx) : ℝ :=
  (-1 : ℝ) ^ (p.2.1.1.card + p.2.2.1.card) * x ^ (deg a b t p)

private def tailPow (q : ℝ) (r : ℕ) (A : TailSet r) : ℝ := q ^ (∑ i ∈ A.1, i)

private lemma summable_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) :=
  (summable_prod_of_nonneg fun _ => mul_nonneg (hf0 _) (hg0 _)).2
    ⟨fun a => hg.mul_left (f a), by simpa only [tsum_mul_left] using hf.mul_right (∑' b, g b)⟩

private lemma summable_termR (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (a b t : ℕ) :
    Summable (termR a b t x) := by
  have hx31_0 : 0 < x ^ 31 := pow_pos hx0 31
  have hx31_1 : x ^ 31 < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  refine Summable.of_norm ?_
  have hnorm_eq : (fun p : Idx => ‖termR a b t x p‖) =
      (fun p : Idx => x ^ (t + 3 * p.1.1 ^ 2 + 31 * p.1.1 * p.1.2 + 93 * p.1.2 ^ 2 +
        a * p.1.1 + b * p.1.2) * (tailPow x p.1.1 p.2.1 * tailPow (x ^ 31) p.1.2 p.2.2)) := by
    funext ⟨⟨r, s⟩, ⟨A, B⟩⟩
    unfold termR deg tailPow
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (pow_nonneg hx0.le _)]
    rw [pow_add, pow_add, pow_mul, mul_assoc]
  rw [hnorm_eq]
  have hnonneg : ∀ p : Idx, 0 ≤ x ^ (t + 3 * p.1.1 ^ 2 + 31 * p.1.1 * p.1.2 + 93 * p.1.2 ^ 2 +
      a * p.1.1 + b * p.1.2) * (tailPow x p.1.1 p.2.1 * tailPow (x ^ 31) p.1.2 p.2.2) :=
    fun _ => mul_nonneg (pow_nonneg hx0.le _) (mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg hx31_0.le _))
  rw [summable_sigma_of_nonneg hnonneg]
  refine ⟨fun rs => ?_, ?_⟩
  · have hA : Summable (tailPow x rs.1) := (tailSet_summable_bound x hx0 hx1 rs.1).1
    have hB : Summable (tailPow (x ^ 31) rs.2) := (tailSet_summable_bound (x ^ 31) hx31_0 hx31_1 rs.2).1
    have hAB : Summable (fun AB : TailSet rs.1 × TailSet rs.2 =>
        tailPow x rs.1 AB.1 * tailPow (x ^ 31) rs.2 AB.2) :=
      summable_mul_nonneg hA hB (fun _ => pow_nonneg hx0.le _) (fun _ => pow_nonneg hx31_0.le _)
    exact hAB.mul_left (x ^ (t + 3 * rs.1 ^ 2 + 31 * rs.1 * rs.2 + 93 * rs.2 ^ 2 + a * rs.1 + b * rs.2))
  · let C : ℝ := Real.exp (1 / (1 - x)) * Real.exp (1 / (1 - x ^ 31))
    have hgeom : Summable (fun rs : ℕ × ℕ => (x ^ rs.1 * x ^ rs.2) * C) := by
      have hg := summable_geometric_of_lt_one hx0.le hx1
      exact (summable_mul_nonneg hg hg (fun _ => pow_nonneg hx0.le _)
        (fun _ => pow_nonneg hx0.le _)).mul_right C
    refine Summable.of_nonneg_of_le
      (fun rs => tsum_nonneg (fun _ => mul_nonneg (pow_nonneg hx0.le _)
        (mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg hx31_0.le _))))
      (fun ⟨r, s⟩ => ?_) hgeom
    dsimp only
    rw [tsum_mul_left]
    have hA := tailSet_summable_bound x hx0 hx1 r
    have hB := tailSet_summable_bound (x ^ 31) hx31_0 hx31_1 s
    have hA' : Summable (tailPow x r) := hA.1
    have hB' : Summable (tailPow (x ^ 31) s) := hB.1
    have hAB : (∑' AB : TailSet r × TailSet s,
        tailPow x r AB.1 * tailPow (x ^ 31) s AB.2) =
        (∑' A : TailSet r, tailPow x r A) *
        (∑' B : TailSet s, tailPow (x ^ 31) s B) :=
      (hA'.tsum_mul_tsum hB' (summable_mul_nonneg hA' hB'
        (fun _ => pow_nonneg hx0.le _) (fun _ => pow_nonneg hx31_0.le _))).symm
    rw [hAB]
    have hdeg_ge : r + s ≤ t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s := by
      have hr : r ≤ r ^ 2 := Nat.le_self_pow (by omega) r
      have hs : s ≤ s ^ 2 := Nat.le_self_pow (by omega) s
      nlinarith
    have hpow_le : x ^ (t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s) ≤
        x ^ r * x ^ s := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one hx0.le hx1.le hdeg_ge
    have hprod_le : (∑' A : TailSet r, tailPow x r A) *
        (∑' B : TailSet s, tailPow (x ^ 31) s B) ≤ C :=
      mul_le_mul hA.2 hB.2 (tsum_nonneg fun _ => pow_nonneg hx31_0.le _) (Real.exp_pos _).le
    exact mul_le_mul hpow_le hprod_le
      (mul_nonneg (tsum_nonneg fun _ => pow_nonneg hx0.le _)
        (tsum_nonneg fun _ => pow_nonneg hx31_0.le _))
      (mul_nonneg (pow_nonneg hx0.le _) (pow_nonneg hx0.le _))

private abbrev RawTuple := Σ _ : ℕ, Σ _ : ℕ, Σ _ : Finset ℕ, Finset ℕ

private def rawBox (n : ℕ) : Finset RawTuple :=
  (Finset.range (n + 1)).sigma fun r =>
    (Finset.range (n + 1)).sigma fun s =>
      (Finset.Ioc r n).powerset.sigma fun _ =>
        (Finset.Ioc s n).powerset

private def rawToIdx {n : ℕ} (q : {q : RawTuple // q ∈ rawBox n}) : Idx :=
  have hmem := q.2
  have hA : ∀ i ∈ q.1.2.2.1, q.1.1 < i := by
    intro i hi
    simp only [rawBox, Finset.mem_sigma, Finset.mem_powerset] at hmem
    exact (Finset.mem_Ioc.mp (hmem.2.2.1 hi)).1
  have hB : ∀ j ∈ q.1.2.2.2, q.1.2.1 < j := by
    intro j hj
    simp only [rawBox, Finset.mem_sigma, Finset.mem_powerset] at hmem
    exact (Finset.mem_Ioc.mp (hmem.2.2.2 hj)).1
  ⟨(q.1.1, q.1.2.1), (⟨q.1.2.2.1, hA⟩, ⟨q.1.2.2.2, hB⟩)⟩

private lemma rawToIdx_injective (n : ℕ) : Function.Injective (rawToIdx (n := n)) := by
  rintro ⟨⟨r₁, s₁, A₁, B₁⟩, h₁⟩ ⟨⟨r₂, s₂, A₂, B₂⟩, h₂⟩ heq
  have hr : r₁ = r₂ := congrArg (fun p : Idx => p.1.1) heq
  have hs : s₁ = s₂ := congrArg (fun p : Idx => p.1.2) heq
  have hA : A₁ = A₂ := congrArg (fun p : Idx => p.2.1.1) heq
  have hB : B₁ = B₂ := congrArg (fun p : Idx => p.2.2.1) heq
  subst hr hs hA hB
  rfl

private def tailCountDef (a b t n : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
    ∑ A ∈ (Finset.Ioc r n).powerset, ∑ B ∈ (Finset.Ioc s n).powerset,
      if t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s +
          (∑ i ∈ A, i) + 31 * (∑ j ∈ B, j) = n
      then (-1 : ℤ) ^ (A.card + B.card) else 0

private lemma hasSum_fiber_deg (a b t n : ℕ) (x : ℝ) :
    HasSum (fun p : {p : Idx // deg a b t p = n} => termR a b t x p.1)
      ((tailCountDef a b t n : ℝ) * x ^ n) := by
  let boxIdx : Finset Idx := (rawBox n).attach.map ⟨rawToIdx, rawToIdx_injective n⟩
  let filtBox : Finset Idx := boxIdx.filter (fun p => deg a b t p = n)
  let S : Finset {p : Idx // deg a b t p = n} :=
    filtBox.attach.map
      ⟨fun (q : ↥filtBox) => ⟨q.1, (Finset.mem_filter.mp q.2).2⟩,
       fun q₁ q₂ h => Subtype.ext (congrArg (fun u : {p : Idx // deg a b t p = n} => u.1) h)⟩
  have hsupp : ∀ p : {p : Idx // deg a b t p = n}, p ∉ S → termR a b t x p.1 = 0 := by
    rintro ⟨⟨⟨r, s⟩, ⟨A, B⟩⟩, hp⟩ hnot
    exfalso
    apply hnot
    have hr : r < n + 1 := by
      unfold deg at hp
      dsimp only at hp
      have hr2 : r ≤ r ^ 2 := Nat.le_self_pow (by omega) r
      have h3r : 3 * r ^ 2 ≤ n := by omega
      omega
    have hs : s < n + 1 := by
      unfold deg at hp
      dsimp only at hp
      have hs2 : s ≤ s ^ 2 := Nat.le_self_pow (by omega) s
      have h93s : 93 * s ^ 2 ≤ n := by omega
      omega
    have hA : A.1 ∈ (Finset.Ioc r n).powerset := by
      rw [Finset.mem_powerset]
      intro i hi
      rw [Finset.mem_Ioc]
      have hle : i ≤ ∑ k ∈ A.1, k := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hi
      unfold deg at hp
      dsimp only at hp
      exact ⟨A.2 i hi, by omega⟩
    have hB : B.1 ∈ (Finset.Ioc s n).powerset := by
      rw [Finset.mem_powerset]
      intro j hj
      rw [Finset.mem_Ioc]
      have hle : j ≤ ∑ k ∈ B.1, k := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hj
      unfold deg at hp
      dsimp only at hp
      exact ⟨B.2 j hj, by omega⟩
    have hraw : (⟨r, s, A.1, B.1⟩ : RawTuple) ∈ rawBox n := by
      simp only [rawBox, Finset.mem_sigma, Finset.mem_range]
      exact ⟨hr, hs, hA, hB⟩
    have hmem_box : (⟨(r, s), (A, B)⟩ : Idx) ∈ boxIdx := by
      simp only [boxIdx, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk]
      exact ⟨⟨⟨r, s, A.1, B.1⟩, hraw⟩, trivial, rfl⟩
    have hmem_filt : (⟨(r, s), (A, B)⟩ : Idx) ∈ boxIdx.filter (fun p => deg a b t p = n) :=
      Finset.mem_filter.mpr ⟨hmem_box, hp⟩
    simp only [S, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk]
    exact ⟨⟨⟨(r, s), (A, B)⟩, hmem_filt⟩, trivial, rfl⟩
  have hsumS : ∑ p ∈ S, termR a b t x p.1 = (tailCountDef a b t n : ℝ) * x ^ n := by
    dsimp only [S]
    rw [Finset.sum_map]
    change ∑ q ∈ filtBox.attach, termR a b t x q.1 = _
    rw [Finset.sum_attach filtBox (fun p => termR a b t x p)]
    dsimp only [filtBox]
    rw [Finset.sum_filter]
    dsimp only [boxIdx]
    rw [Finset.sum_map]
    change ∑ q ∈ (rawBox n).attach, (if deg a b t (rawToIdx q) = n then termR a b t x (rawToIdx q) else 0) = _
    have hraw_eq : ∑ q ∈ (rawBox n).attach,
        (if deg a b t (rawToIdx q) = n then termR a b t x (rawToIdx q) else 0) =
        ∑ q ∈ rawBox n,
          (if t + 3 * q.1 ^ 2 + 31 * q.1 * q.2.1 + 93 * q.2.1 ^ 2 + a * q.1 + b * q.2.1 +
              (∑ i ∈ q.2.2.1, i) + 31 * (∑ j ∈ q.2.2.2, j) = n
           then ((-1 : ℤ) ^ (q.2.2.1.card + q.2.2.2.card) : ℝ) * x ^ n else 0) := by
      rw [← Finset.sum_attach (rawBox n)]
      refine Finset.sum_congr rfl fun ⟨⟨r, s, A, B⟩, hq⟩ _ => ?_
      change (if t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s +
            (∑ i ∈ A, i) + 31 * (∑ j ∈ B, j) = n
          then (-1 : ℝ) ^ (A.card + B.card) *
            x ^ (t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s +
              (∑ i ∈ A, i) + 31 * (∑ j ∈ B, j)) else 0) =
        (if t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s +
            (∑ i ∈ A, i) + 31 * (∑ j ∈ B, j) = n
          then ((-1 : ℤ) ^ (A.card + B.card) : ℝ) * x ^ n else 0)
      split_ifs with h
      · rw [h]
        push_cast
        rfl
      · rfl
    rw [hraw_eq]
    simp only [rawBox, Finset.sum_sigma]
    unfold tailCountDef
    simp only [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun A _ =>
          Finset.sum_congr rfl fun B _ => ?_
    split_ifs <;> simp
  rw [← hsumS]
  exact hasSum_sum_of_ne_finset_zero hsupp

end OMA_Arxiv2609_R1_H3_R1_H1

theorem OMA.solution : OMA.R_arxiv_2609_28509_R1_H3_R1.H1 := by
  open OMA.S_arxiv_2609_28509 OMA_Arxiv2609_R1_H3_R1_H1 in
  intro x hx0 hx1 a b t
  have hx31_0 : 0 < x ^ 31 := pow_pos hx0 31
  have hx31_1 : x ^ 31 < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  let factorR : ℝ :=
    (∏' n : ℕ, (1 - x ^ (n + 1))) * (∏' n : ℕ, (1 - (x ^ 31) ^ (n + 1)))
  let qPochR (step n : ℕ) : ℝ :=
    ∏ j ∈ Finset.range n, (1 - x ^ (step * (j + 1)))
  let nahmTermR (rs : ℕ × ℕ) : ℝ :=
    x ^ (3 * rs.1 ^ 2 + 31 * rs.1 * rs.2 + 93 * rs.2 ^ 2 + a * rs.1 + b * rs.2) /
      (qPochR 1 rs.1 * qPochR 31 rs.2)
  have hsumIdx : Summable (termR a b t x) := summable_termR x hx0 hx1 a b t
  set L : ℝ := ∑' p : Idx, termR a b t x p with hL_def
  have hhasL : HasSum (termR a b t x) L := hsumIdx.hasSum
  have hhas_deg : HasSum (fun n : ℕ => (tailCountDef a b t n : ℝ) * x ^ n) L := by
    have hreidx : HasSum (fun s : Σ n : ℕ, {p : Idx // deg a b t p = n} =>
        termR a b t x s.2.1) L := by
      have h1 := (Equiv.sigmaFiberEquiv (deg a b t)).hasSum_iff (f := termR a b t x) (a := L)
      exact h1.mpr hhasL
    exact hreidx.sigma (fun n => hasSum_fiber_deg a b t n x)
  have hrs_fiber : ∀ rs : ℕ × ℕ,
      HasSum (fun AB : TailSet rs.1 × TailSet rs.2 => termR a b t x ⟨rs, AB⟩)
        (factorR * (x ^ t * nahmTermR rs)) := by
    intro ⟨r, s⟩
    have hA := euler_tail_hasSum x hx0 hx1 r
    have hB := euler_tail_hasSum (x ^ 31) hx31_0 hx31_1 s
    have hA_norm : Summable (tailPow x r) := (tailSet_summable_bound x hx0 hx1 r).1
    have hB_norm : Summable (tailPow (x ^ 31) s) := (tailSet_summable_bound (x ^ 31) hx31_0 hx31_1 s).1
    have hprod_sum : Summable (fun AB : TailSet r × TailSet s =>
        ((-1 : ℝ) ^ AB.1.1.card * x ^ (∑ i ∈ AB.1.1, i)) *
        ((-1 : ℝ) ^ AB.2.1.card * (x ^ 31) ^ (∑ j ∈ AB.2.1, j))) := by
      refine Summable.of_norm ?_
      have hmul := summable_mul_nonneg hA_norm hB_norm (fun _ => pow_nonneg hx0.le _) (fun _ => pow_nonneg hx31_0.le _)
      have hfn_norm : (fun AB : TailSet r × TailSet s => tailPow x r AB.1 * tailPow (x ^ 31) s AB.2) =
          (fun AB : TailSet r × TailSet s =>
            ‖((-1 : ℝ) ^ AB.1.1.card * x ^ (∑ i ∈ AB.1.1, i)) *
              ((-1 : ℝ) ^ AB.2.1.card * (x ^ 31) ^ (∑ j ∈ AB.2.1, j))‖) := by
        funext ⟨A, B⟩
        unfold tailPow
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg hx31_0.le]
      rwa [hfn_norm] at hmul
    have hAB := (hA.mul hB hprod_sum).mul_left
      (x ^ (t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s))
    have hfn : (fun AB : TailSet r × TailSet s =>
        x ^ (t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s) *
          (((-1 : ℝ) ^ AB.1.1.card * x ^ (∑ i ∈ AB.1.1, i)) *
           ((-1 : ℝ) ^ AB.2.1.card * (x ^ 31) ^ (∑ j ∈ AB.2.1, j)))) =
        (fun AB : TailSet r × TailSet s => termR a b t x ⟨(r, s), AB⟩) := by
      funext ⟨A, B⟩
      unfold termR deg
      rw [pow_add (-1 : ℝ), pow_add x, pow_add x, pow_mul]
      ring
    rw [hfn] at hAB
    have hval : x ^ (t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s) *
        ((∏' k : ℕ, (1 - x ^ (r + 1 + k))) * (∏' k : ℕ, (1 - (x ^ 31) ^ (s + 1 + k)))) =
        factorR * (x ^ t * nahmTermR (r, s)) := by
      have hsp1 := real_tprod_split x hx0 hx1 r
      have hsp2 := real_tprod_split (x ^ 31) hx31_0 hx31_1 s
      have hq1_eq : qPochR 1 r = ∏ j ∈ Finset.range r, (1 - x ^ (j + 1)) := by
        simp [qPochR]
      have hq31_eq : qPochR 31 s = ∏ j ∈ Finset.range s, (1 - (x ^ 31) ^ (j + 1)) := by
        simp [qPochR, pow_mul]
      have hq1_ne : qPochR 1 r ≠ 0 := by
        rw [hq1_eq]
        exact Finset.prod_ne_zero_iff.mpr fun j _ =>
          (real_one_sub_pow_pos hx0 hx1 (j + 1) (by omega)).ne'
      have hq31_ne : qPochR 31 s ≠ 0 := by
        rw [hq31_eq]
        exact Finset.prod_ne_zero_iff.mpr fun j _ =>
          (real_one_sub_pow_pos hx31_0 hx31_1 (j + 1) (by omega)).ne'
      dsimp only [factorR, nahmTermR]
      rw [hsp1, hsp2, ← hq1_eq, ← hq31_eq]
      have hpow : x ^ (t + 3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s) =
          x ^ t * x ^ (3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      field_simp [hq1_ne, hq31_ne]
    rwa [hval] at hAB
  have hhas_rs : HasSum (fun rs : ℕ × ℕ => factorR * (x ^ t * nahmTermR rs)) L :=
    hhasL.sigma hrs_fiber
  have hfactorR_pos : 0 < factorR := by
    obtain ⟨P1, hP1pos, hP1⟩ := real_hasProd_tail x hx0 hx1 0
    obtain ⟨P2, hP2pos, hP2⟩ := real_hasProd_tail (x ^ 31) hx31_0 hx31_1 0
    have e1 : (∏' n : ℕ, (1 - x ^ (n + 1))) = P1 := by
      have : (fun n : ℕ => 1 - x ^ (n + 1)) = (fun k : ℕ => 1 - x ^ (0 + 1 + k)) := by
        funext n; ring_nf
      rw [this, hP1.tprod_eq]
    have e2 : (∏' n : ℕ, (1 - (x ^ 31) ^ (n + 1))) = P2 := by
      have : (fun n : ℕ => 1 - (x ^ 31) ^ (n + 1)) = (fun k : ℕ => 1 - (x ^ 31) ^ (0 + 1 + k)) := by
        funext n; ring_nf
      rw [this, hP2.tprod_eq]
    dsimp only [factorR]
    rw [e1, e2]
    exact mul_pos hP1pos hP2pos
  have hc_ne : factorR * x ^ t ≠ 0 := mul_ne_zero hfactorR_pos.ne' (pow_pos hx0 t).ne'
  have hnahm_sum : HasSum nahmTermR ((factorR * x ^ t)⁻¹ * L) := by
    have h1 := hhas_rs.mul_left (factorR * x ^ t)⁻¹
    have hfn : (fun rs : ℕ × ℕ => (factorR * x ^ t)⁻¹ * (factorR * (x ^ t * nahmTermR rs))) = nahmTermR := by
      funext rs
      rw [← mul_assoc factorR (x ^ t), ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    rwa [hfn] at h1
  have hL_eq : L = factorR * (x ^ t * ∑' rs : ℕ × ℕ, nahmTermR rs) := by
    rw [hnahm_sum.tsum_eq, ← mul_assoc, mul_inv_cancel_left₀ hc_ne]
  rw [hL_eq] at hhas_deg
  have hhasC : HasSum (fun n : ℕ => ((tailCountDef a b t n : ℝ) * x ^ n : ℂ))
      ((factorR * (x ^ t * ∑' rs : ℕ × ℕ, nahmTermR rs) : ℝ) : ℂ) := by
    have h1 := hhas_deg.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
    have hfn : (⇑Complex.ofRealHom.toAddMonoidHom ∘ fun n : ℕ => (tailCountDef a b t n : ℝ) * x ^ n) =
        (fun n : ℕ => ((tailCountDef a b t n : ℝ) * x ^ n : ℂ)) := by
      funext n; simp
    rwa [hfn] at h1
  have hfactor_cast : (factorR : ℂ) =
      (∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1))) * (∏' n : ℕ, (1 - ((x : ℂ) ^ 31) ^ (n + 1))) := by
    obtain ⟨P1, _, hP1⟩ := real_hasProd_tail x hx0 hx1 0
    obtain ⟨P2, _, hP2⟩ := real_hasProd_tail (x ^ 31) hx31_0 hx31_1 0
    have h1R : HasProd (fun n : ℕ => 1 - x ^ (n + 1)) P1 := by
      have hfn : (fun k : ℕ => 1 - x ^ (0 + 1 + k)) = (fun n : ℕ => 1 - x ^ (n + 1)) := by
        funext n; congr 2; omega
      rwa [hfn] at hP1
    have h2R : HasProd (fun n : ℕ => 1 - (x ^ 31) ^ (n + 1)) P2 := by
      have hfn : (fun k : ℕ => 1 - (x ^ 31) ^ (0 + 1 + k)) = (fun n : ℕ => 1 - (x ^ 31) ^ (n + 1)) := by
        funext n; congr 2; omega
      rwa [hfn] at hP2
    have h1C : HasProd (fun n : ℕ => 1 - (x : ℂ) ^ (n + 1)) (P1 : ℂ) := by
      have hm := h1R.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
      have hfn : (⇑Complex.ofRealHom.toMonoidHom ∘ fun n : ℕ => 1 - x ^ (n + 1)) =
          (fun n : ℕ => 1 - (x : ℂ) ^ (n + 1)) := by
        funext n; simp
      rw [hfn] at hm
      exact hm
    have h2C : HasProd (fun n : ℕ => 1 - ((x : ℂ) ^ 31) ^ (n + 1)) (P2 : ℂ) := by
      have hm := h2R.map Complex.ofRealHom.toMonoidHom Complex.continuous_ofReal
      have hfn : (⇑Complex.ofRealHom.toMonoidHom ∘ fun n : ℕ => 1 - (x ^ 31) ^ (n + 1)) =
          (fun n : ℕ => 1 - ((x : ℂ) ^ 31) ^ (n + 1)) := by
        funext n; simp
      rw [hfn] at hm
      exact hm
    dsimp only [factorR]
    rw [h1R.tprod_eq, h2R.tprod_eq, h1C.tprod_eq, h2C.tprod_eq]
    push_cast
    rfl
  have hnahm_cast : ((∑' rs : ℕ × ℕ, nahmTermR rs : ℝ) : ℂ) = nahm (x : ℂ) a b := by
    have hC := hnahm_sum.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
    have hfnC : (⇑Complex.ofRealHom.toAddMonoidHom ∘ nahmTermR) =
        (fun rs : ℕ × ℕ =>
          let (r, s) := rs
          (x : ℂ) ^ (3 * r ^ 2 + 31 * r * s + 93 * s ^ 2 + a * r + b * s) /
            (qPochhammer (x : ℂ) 1 r * qPochhammer (x : ℂ) 31 s)) := by
      funext ⟨r, s⟩
      simp [nahmTermR, qPochR, qPochhammer]
    rw [hfnC] at hC
    rw [hnahm_sum.tsum_eq]
    change Complex.ofRealHom.toAddMonoidHom ((factorR * x ^ t)⁻¹ * L) = nahm (x : ℂ) a b
    rw [← hC.tsum_eq]
    rfl
  have hfn_final : (fun n : ℕ => ((tailCountDef a b t n : ℝ) * x ^ n : ℂ)) =
      (fun n : ℕ => ((tailCountDef a b t n : ℤ) : ℂ) * (x : ℂ) ^ n) := by
    funext n
    push_cast
    rfl
  have hval_final : ((factorR * (x ^ t * ∑' rs : ℕ × ℕ, nahmTermR rs) : ℝ) : ℂ) =
      ((∏' n : ℕ, (1 - (x : ℂ) ^ (n + 1))) * (∏' n : ℕ, (1 - ((x : ℂ) ^ 31) ^ (n + 1)))) *
        ((x : ℂ) ^ t * nahm (x : ℂ) a b) := by
    rw [Complex.ofReal_mul factorR, Complex.ofReal_mul (x ^ t), Complex.ofReal_pow,
      hfactor_cast, hnahm_cast]
  rw [hfn_final, hval_final] at hhasC
  exact hhasC
