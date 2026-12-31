import OMAReductions.R_oeis_a323594_R1

-- Reduction oeis-a323594.R1.H2.R2 of step oeis-a323594.R1.H2
-- Credit: @kumagi

/-!
# Passing from the ordinary Artin lower bound to a marked density

For any fixed collection of index divisors, H1 is a pair of fixed splitting
densities. H2 concerns only the lower density for primitive root 3 with no
residue restriction. If it reaches the Euler product, removing the extra
points of the finite sieve costs asymptotically nothing for *any* mark.
No estimate uniform in a growing splitting field is required.
Both number-theoretic hypotheses remain open here.
-/

namespace OMA.R_oeis_a323594_R1_H2_R2

open OMA.S_oeis_a323594 Finset Filter
open scoped Topology Classical

/-- Fixed intersections of index divisibilities. With the mark imposed
the local density for 3 is doubled since divisibility by 3 forces the mark. -/
def H1 : Prop :=
  ∀ (b : Bool) (T : Finset Nat.Primes), Tendsto (fun N : ℕ =>
    (((range (N+1)).filter fun p => p.Prime ∧ (b = true → 3 ∣ p-1) ∧
      ∀ q ∈ T, q.val ∣ (p-1) / orderOf (3 : ZMod p)).card : ℝ) / N.primeCounting)
    atTop (𝓝 ((if b then (1/2:ℝ) else 1) *
      ∏ q ∈ T, (if b = true ∧ q.val = 3 then (1/3:ℝ)
        else 1 / ((q : ℝ) * ((q : ℝ) - 1)))))

/-- Only a one-sided lower bound, without a congruence restriction. -/
def H2 : Prop :=
  ∀ a : ℝ, a < ArtinConstant → ∀ᶠ N : ℕ in atTop,
    a ≤ (((range (N+1)).filter fun p => p.Prime ∧
      orderOf (3 : ZMod p) = p - 1).card : ℝ) / N.primeCounting

/-- Finite inclusion-exclusion in the index variable. -/
theorem exclude (S : Finset Nat.Primes) (d : ℕ → ℕ) (V : Finset ℕ) :
    ((V.filter fun p => ∀ q ∈ S, ¬ q.val ∣ d p).card : ℝ) =
      ∑ T ∈ S.powerset, (-1:ℝ)^T.card *
        ((V.filter fun p => ∀ q ∈ T, q.val ∣ d p).card : ℝ) := by
  simp_rw [← sum_boole, mul_sum]
  rw [sum_comm (s := S.powerset)]
  apply sum_congr rfl
  intro p _
  let w := fun q : Nat.Primes => if q.val ∣ d p then (1:ℝ) else 0
  have eq (q : Nat.Primes) :
      (if ¬ q.val ∣ d p then (1:ℝ) else 0) = 1 - w q := by
    by_cases h : q.val ∣ d p <;> simp [h, w]
  rw [← prod_boole]
  simp_rw [eq]
  rw [prod_sub]
  simp only [prod_const_one, mul_one, w, prod_boole]

theorem sieve (V : ℕ → Finset ℕ) (d : ℕ → ℕ) (w : Nat.Primes → ℝ) (c : ℝ)
    (joint : ∀ T : Finset Nat.Primes, Tendsto (fun N : ℕ =>
      (((V N).filter fun p => ∀ q ∈ T, q.val ∣ d p).card : ℝ) / N.primeCounting)
      atTop (𝓝 (c * ∏ q ∈ T, w q))) (S : Finset Nat.Primes) :
    Tendsto (fun N : ℕ =>
      (((V N).filter fun p => ∀ q ∈ S, ¬ q.val ∣ d p).card : ℝ) / N.primeCounting)
      atTop (𝓝 (c * ∏ q ∈ S, (1 - w q))) := by
  simp_rw [exclude, sum_div, mul_div_assoc]
  rw [prod_sub, mul_sum]
  simp only [prod_const_one, mul_one]
  apply tendsto_finsetSum
  intro T _
  rw [mul_left_comm c]
  exact (joint T).const_mul _

/-- A finite sieve overshoot is an upper bound for the error for every
mark, even one depending on the cutoff. -/
theorem cost (A B : Finset ℕ) (h : A ⊆ B) (m : ℕ → Prop) (D : ℝ) (hd : 0 ≤ D) :
    ((A.filter m).card : ℝ) / D ≤ ((B.filter m).card : ℝ) / D ∧
    ((B.filter m).card : ℝ) / D - ((A.filter m).card : ℝ) / D ≤
      (B.card : ℝ) / D - (A.card : ℝ) / D := by
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset_filter m h)) hd
  rw [← sub_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ hd
  have le := card_le_card (filter_subset_filter (fun p => ¬ m p) h)
  have ha := card_filter_add_card_filter_not (s := A) m
  have hb := card_filter_add_card_filter_not (s := B) m
  have aux : (B.filter m).card + A.card ≤ B.card + (A.filter m).card := by omega
  have real : ((B.filter m).card : ℝ) + A.card ≤ B.card + ((A.filter m).card : ℝ) := by
    exact_mod_cast aux
  linarith only [real]

theorem transfer (A : ℕ → Finset ℕ) (m : ℕ → ℕ → Prop) (L r : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (lower : ∀ a < L, ∀ᶠ N : ℕ in atTop, a ≤ ((A N).card : ℝ) / N.primeCounting)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ (B : ℕ → Finset ℕ) (P : ℝ), P < L + δ ∧
      (∀ N, A N ⊆ B N) ∧
      Tendsto (fun N => ((B N).card : ℝ) / N.primeCounting) atTop (𝓝 P) ∧
      Tendsto (fun N => (((B N).filter (m N)).card : ℝ) / N.primeCounting)
        atTop (𝓝 (r * P))) :
    Tendsto (fun N => (((A N).filter (m N)).card : ℝ) / N.primeCounting)
      atTop (𝓝 (r * L)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨B,P,hp,sub,hb,hm⟩ := approx (ε/5) (by positivity)
  have gap : r * (P - L) < ε/5 := by
    by_cases h : L ≤ P
    · nlinarith [mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr h)]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr (show P - L ≤ 0 by linarith)]
  have gap' : (1-r) * (P - L) < ε/5 := by
    by_cases h : L ≤ P
    · nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr') (show P - L ≤ 0 by linarith)]
  filter_upwards [lower (L - ε/5) (by linarith),
    hb.eventually (gt_mem_nhds (show P < P + ε/5 by linarith)),
    hm.eventually (Ioo_mem_nhds (show r*P - ε/5 < r*P by linarith)
      (show r*P < r*P + ε/5 by linarith))] with N ha ht hv
  obtain ⟨lo, hi⟩ := hv
  obtain ⟨h₁, h₂⟩ := cost _ _ (sub N) (m N) N.primeCounting (by positivity)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A finite upper approximation is all the transfer principle needs. -/
theorem approximation (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset Nat.Primes, (⟨3, Nat.prime_three⟩ : Nat.Primes) ∈ S ∧
      ∏ q ∈ S, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))) < ArtinConstant + δ := by
  let w := fun q : Nat.Primes => 1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))
  let a : Nat.Primes := ⟨3, Nat.prime_three⟩
  by_cases h : Multipliable w
  · have lim : Tendsto (fun S : Finset Nat.Primes => ∏ q ∈ S, w q)
        atTop (𝓝 ArtinConstant) := h.hasProd
    obtain ⟨S, sub, lt⟩ := ((eventually_ge_atTop ({a} : Finset Nat.Primes)).and
      (lim.eventually (gt_mem_nhds (show ArtinConstant < ArtinConstant + δ by linarith)))).exists
    exact ⟨S, sub (mem_singleton_self _), lt⟩
  · have eq : ArtinConstant = 1 := tprod_eq_one_of_not_multipliable h
    refine ⟨{a}, mem_singleton_self _, ?_⟩
    rw [prod_singleton, eq]
    change 1 - 1 / ((↑(3 : ℕ) : ℝ) * ((↑(3 : ℕ) : ℝ) - 1)) < _
    norm_num
    linarith

theorem local_factor (S : Finset Nat.Primes) (h : (⟨3, Nat.prime_three⟩ : Nat.Primes) ∈ S) :
    (1/2 : ℝ) * (∏ q ∈ S, (1 - if q.val = 3 then (1/3 : ℝ)
      else 1 / ((q : ℝ) * ((q : ℝ) - 1)))) =
    (2/5 : ℝ) * ∏ q ∈ S, (1 - 1 / ((q : ℝ) * ((q : ℝ) - 1))) := by
  let a : Nat.Primes := ⟨3, Nat.prime_three⟩
  let w := fun q : Nat.Primes => 1 / ((q : ℝ) * ((q : ℝ) - 1))
  have same : (∏ q ∈ S.erase a, (1 - if q.val = 3 then 1/3 else w q)) =
      ∏ q ∈ S.erase a, (1 - w q) := by
    apply prod_congr rfl
    intro q hq
    rw [if_neg (show q.val ≠ 3 from fun he => (mem_erase.mp hq).1 (Subtype.ext he))]
  change 1/2 * (∏ q ∈ S, (1 - if q.val = 3 then 1/3 else w q)) =
    2/5 * ∏ q ∈ S, (1 - w q)
  rw [← S.prod_erase_mul _ h, ← S.prod_erase_mul (fun q => 1 - w q) h, same]
  norm_num [w]
  ring

theorem term_mark (p : ℕ) :
    IsTerm p ↔ (p.Prime ∧ orderOf (3 : ZMod p) = p - 1) ∧ 3 ∣ p-1 := by
  unfold IsTerm
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    have ep : (27 : ZMod p) = (3 : ZMod p) ^ 3 := by norm_num
    rw [ep, orderOf_pow' _ (by decide : (3:ℕ) ≠ 0)]
    have pp := hp.two_le
    by_cases h : orderOf (3 : ZMod p) = p - 1
    · rw [h]
      by_cases div : 3 ∣ p-1
      · have lt : (p-1) / 3 < p-1 := Nat.div_lt_self (by omega) (by decide)
        simp [hp, div, Nat.gcd_eq_right_iff_dvd.mpr div, lt.ne]
      · have g := (Nat.prime_three.coprime_iff_not_dvd.mpr div).symm.gcd_eq_one
        simp [div, g]
    · simp [h]
  · simp [hp]

theorem density (joint : H1) (lower : H2) :
    Tendsto (fun N : ℕ => (count N : ℝ) / N.primeCounting) atTop
      (𝓝 ((2 / 5 : ℝ) * ArtinConstant)) := by
  let A := fun N : ℕ => (range (N+1)).filter fun p =>
    p.Prime ∧ orderOf (3 : ZMod p) = p-1
  let m := fun p : ℕ => 3 ∣ p-1
  let _ : DecidablePred m := fun _ => Classical.propDecidable _
  have cnt (N : ℕ) : count N = ((A N).filter m).card := by
    unfold count A
    rw [filter_filter]
    congr 1
    exact filter_congr fun p _ => term_mark p
  simp_rw [cnt]
  refine transfer A (fun _ => m) ArtinConstant (2/5) (by norm_num) (by norm_num) lower ?_
  intro δ hδ
  obtain ⟨S, ha, lt⟩ := approximation δ hδ
  let d := fun p : ℕ => (p-1) / orderOf (3 : ZMod p)
  let ok := fun p : ℕ => ∀ q ∈ S, ¬ q.val ∣ d p
  let B := fun N : ℕ => (range (N+1)).filter fun p => p.Prime ∧ ok p
  let V := fun (b : Bool) (N : ℕ) => (range (N+1)).filter fun p =>
    p.Prime ∧ (b = true → m p)
  let w := fun (b : Bool) (q : Nat.Primes) => if b = true ∧ q.val = 3 then (1/3:ℝ)
    else 1 / ((q : ℝ) * ((q : ℝ) - 1))
  have calcS (b : Bool) := sieve (V b) d (w b) (if b then 1/2 else 1) (by
    intro T
    refine (joint b T).congr' (Eventually.of_forall fun N => ?_)
    dsimp only
    congr 3
    ext p
    simp only [V, mem_filter, and_assoc, m, d]) S
  refine ⟨B, _, lt, ?_, ?_, ?_⟩
  · intro N p hp
    obtain ⟨rangeP, prime, ord⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨rangeP, prime, ?_⟩
    intro q _ hq
    have big := prime.two_le
    unfold d at hq
    rw [ord, Nat.div_self (by omega)] at hq
    exact q.property.not_dvd_one hq
  · have he (N) : (V false N).filter ok = B N := by
      simp [V, B, filter_filter]
    have hs := calcS false
    change Tendsto (fun N : ℕ => (((V false N).filter ok).card : ℝ) / N.primeCounting)
      _ _ at hs
    simpa [he, w] using hs
  · have he (N) : (V true N).filter ok = (B N).filter m := by
      simp [V, B, filter_filter, and_assoc, and_comm, and_left_comm]
    have hs := calcS true
    change Tendsto (fun N : ℕ => (((V true N).filter ok).card : ℝ) / N.primeCounting)
      _ _ at hs
    rw [← local_factor S ha]
    simpa [he, w] using hs

theorem main : H1 → H2 → OMA.R_oeis_a323594_R1.H2 := by
  intro h₁ h₂
  exact (density h₁ h₂).comp (tendsto_add_atTop_nat 8)

end OMA.R_oeis_a323594_R1_H2_R2
