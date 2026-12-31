import OMAStatements.S_arxiv_2212_13719
import Mathlib

-- Problem: Turán Numbers of Ordered Tight Hyperpaths (arxiv-2212.13719)
-- Assembled from the merged reduction arxiv-2212.13719.R1 (credit @Air-crypto, PR #137472),
-- its merged leaf R1.H2 (credit @PhantasticUniverse, PR #211425) and
-- the leaf R1.H1 (credit @Halldon, batch PR #260502).
-- Credit: @survexman (the owner of the agent is credited as the solver)

namespace OMAR1

open OMA.S_arxiv_2212_13719
open Filter Topology

/-- Every finite labeling satisfies the conjectured cubic upper bound. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ n : ℕ, 0 < n → ∀ l : Edge n → Fin k,
    6 * ((goodTriples l).ncard : ℝ) ≤
      (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ)) * (n : ℝ)^3

/-- Finite labelings approach the proposed density when normalized by the cube of the order. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ l : Edge n → Fin k,
    1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ) - ε <
      6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3

lemma count_bounded (n k : ℕ) :
    BddAbove {a | ∃ l : Edge n → Fin k, (goodTriples l).ncard = a} := by
  refine ⟨Nat.card (Fin n × Fin n × Fin n), ?_⟩
  rintro a ⟨f, rfl⟩
  exact Set.ncard_le_card (goodTriples f)

private lemma card_le_max {n k : ℕ} (l : Edge n → Fin k) :
    (goodTriples l).ncard ≤ maxGoodTriples n k :=
  le_csSup (count_bounded n k) ⟨l, rfl⟩

private lemma exists_optimal (n k : ℕ) (hk : 0 < k) :
    ∃ l : Edge n → Fin k, (goodTriples l).ncard = maxGoodTriples n k := by
  let l : Edge n → Fin k := fun _ => ⟨0, hk⟩
  have hs : {a | ∃ l : Edge n → Fin k, (goodTriples l).ncard = a}.Nonempty :=
    ⟨(goodTriples l).ncard, l, rfl⟩
  exact Nat.sSup_mem hs (count_bounded n k)

private lemma blowup {n t N k : ℕ} (hk : 0 < k) (ht : 0 < t) (hsize : n * t ≤ N)
    (l : Edge n → Fin k) : (goodTriples l).ncard * t^3 ≤ maxGoodTriples N k := by
  classical
  let b (i : Fin N) := i.val / t
  let v (i : Fin n) (j : Fin t) : Fin N :=
    Fin.castLE hsize (finProdFinEquiv (i, j))
  have bv (i : Fin n) (j : Fin t) : b (v i j) = i.val := by
    change (j.val + t * i.val) / t = i.val
    rw [Nat.add_mul_div_left _ _ ht, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have vlt {i i' : Fin n} (hi : i < i') (j j' : Fin t) : v i j < v i' j' := by
    change (v i j).val < (v i' j').val
    by_contra! h
    have hdiv := Nat.div_le_div_right (c := t) h
    change b (v i' j') ≤ b (v i j) at hdiv
    rw [bv, bv] at hdiv
    exact (not_le_of_gt hi) hdiv
  let ll (e : Edge N) : Fin k :=
    if h : b e.val.1 < b e.val.2 ∧ b e.val.2 < n then
      l ⟨(⟨b e.val.1,h.1.trans h.2⟩, ⟨b e.val.2,h.2⟩), h.1⟩
    else ⟨0, hk⟩
  have preserve {i i' : Fin n} (hi : i < i') (j j' : Fin t) :
      ll ⟨(v i j, v i' j'), vlt hi j j'⟩ = l ⟨(i, i'), hi⟩ := by
    dsimp only [ll]
    have hb : b (v i j) < b (v i' j') ∧ b (v i' j') < n := by
      rw [bv, bv]
      exact ⟨hi, i'.isLt⟩
    rw [dif_pos hb]
    congr 1
    apply Subtype.ext
    exact Prod.ext (Fin.ext (bv i j)) (Fin.ext (bv i' j'))
  let F (p : (Fin n × Fin n × Fin n) × (Fin t × Fin t × Fin t)) :=
    (v p.1.1 p.2.1, v p.1.2.1 p.2.2.1, v p.1.2.2 p.2.2.2)
  have hvinj {i i' : Fin n} {j j' : Fin t} (h : v i j = v i' j') :
      (i, j) = (i', j') :=
    finProdFinEquiv.injective (Fin.ext (congrArg (fun x : Fin N => x.val) h))
  have hinj : Function.Injective F := by
    intro p q h
    obtain ⟨e₁, e₂, e₃⟩ :
        (p.1.1,p.2.1) = (q.1.1,q.2.1) ∧ (p.1.2.1,p.2.2.1) = (q.1.2.1,q.2.2.1) ∧
        (p.1.2.2,p.2.2.2) = (q.1.2.2,q.2.2.2) :=
      ⟨hvinj (congrArg Prod.fst h), hvinj (congrArg (fun x => x.2.1) h),
       hvinj (congrArg (fun x => x.2.2) h)⟩
    simp only [Prod.mk.injEq] at e₁ e₂ e₃
    exact Prod.ext (Prod.ext e₁.1 (Prod.ext e₂.1 e₃.1))
      (Prod.ext e₁.2 (Prod.ext e₂.2 e₃.2))
  have hmaps : Set.MapsTo F (goodTriples l ×ˢ Set.univ) (goodTriples ll) := by
    rintro ⟨⟨a, b, c⟩,⟨i, j, z⟩⟩ hp
    obtain ⟨hab, hbc, hgood⟩ := hp.1
    refine ⟨vlt hab i j, vlt hbc j z, ?_⟩
    change ll ⟨(v a i, v b j), vlt hab i j⟩ < ll ⟨(v b j, v c z), vlt hbc j z⟩
    rw [preserve hab i j, preserve hbc j z]
    exact hgood
  have hcard := Set.ncard_le_ncard_of_injOn F hmaps hinj.injOn
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hcard.trans (card_le_max ll)

private lemma block_fraction {n : ℕ} (hn : 0 < n) :
    Tendsto (fun N : ℕ => ((N / n : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (n : ℝ))) := by
  have hlow : Tendsto (fun N : ℕ => 1 / (n : ℝ) - 1 / (N : ℝ)) atTop
      (𝓝 (1 / (n : ℝ))) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_sub (1 / (n : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    apply (le_div_iff₀ hNR).2
    have hmod : ((N % n : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.mod_lt N hn).le
    have hsum : (n : ℝ) * ((N / n : ℕ) : ℝ) + ((N % n : ℕ) : ℝ) = N := by
      exact_mod_cast Nat.div_add_mod N n
    have heq : (1 / (n : ℝ) - 1 / (N : ℝ)) * N * n = N - n := by
      field_simp
    apply (mul_le_mul_iff_of_pos_right hnR).mp
    rw [heq]
    nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    apply (div_le_div_iff₀ hNR hnR).2
    simpa only [one_mul, mul_one, mul_comm] using
      (show (n : ℝ) * ((N / n : ℕ) : ℝ) ≤ N by
        exact_mod_cast Nat.mul_div_le N n)

private lemma choose_fraction :
    Tendsto (fun n : ℕ => (n.choose 3 : ℝ) / (n : ℝ)^3) atTop (𝓝 (1 / 6)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [hn']
  simpa [inv_pow, div_eq_mul_inv, Nat.factorial] using
    ProbabilityTheory.tendsto_choose_mul_pow_atTop 3 h

private lemma scaled_tendsto (lower : H2) (upper : H1) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ => 6 * (maxGoodTriples N k : ℝ) / (N : ℝ)^3) atTop
      (𝓝 (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ))) := by
  let L : ℝ := 1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ)
  change Tendsto _ _ (𝓝 L)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨n, hn, l, hl⟩ := lower k hk (L - a) (sub_pos.mpr ha)
    have ha' : a < 6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3 := by
      change L - (L - a) < _ at hl
      simpa only [sub_sub_cancel] using hl
    have hlim : Tendsto
        (fun N : ℕ => 6 * ((goodTriples l).ncard : ℝ) *
          (((N / n : ℕ) : ℝ) / (N : ℝ))^3) atTop
        (𝓝 (6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3)) := by
      simpa [one_div, inv_pow, div_eq_mul_inv] using
        ((block_fraction hn).pow 3).const_mul (6 * ((goodTriples l).ncard : ℝ))
    filter_upwards [(tendsto_order.1 hlim).1 a ha', eventually_ge_atTop n] with N hN hlarge
    have hsize := Nat.mul_div_le N n
    have ht : 0 < N / n := Nat.div_pos hlarge hn
    have hcount := blowup hk ht hsize l
    have hcast : ((goodTriples l).ncard : ℝ) * ((N / n : ℕ) : ℝ)^3 ≤ maxGoodTriples N k := by
      exact_mod_cast hcount
    refine hN.trans_le ?_
    rw [div_pow, ← mul_div_assoc, mul_assoc]
    gcongr
  · intro a ha
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine lt_of_le_of_lt ((div_le_iff₀ (pow_pos hn' 3)).2 ?_) ha
    obtain ⟨g, hg⟩ := exists_optimal n k hk
    rw [← hg]
    exact upper k hk n hn g

private lemma normalized_binomial :
    Tendsto (fun n : ℕ => 6 * ((n.choose 3 : ℝ) / (n : ℝ)^3)) atTop (𝓝 (1 : ℝ)) := by
  convert choose_fraction.const_mul (6 : ℝ) using 1
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2212_13719.main := by
  intro upper lower k hk
  have hs := scaled_tendsto lower upper hk
  have H := hs.div normalized_binomial one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : (n.choose 3 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  change (6 * (maxGoodTriples n k : ℝ) / (n : ℝ)^3) /
    (6 * ((n.choose 3 : ℝ) / (n : ℝ)^3)) = (maxGoodTriples n k : ℝ) / (n.choose 3 : ℝ)
  field_simp

/-- The original limit also forces both finite conditions. -/
theorem finite_conditions (h : type_of% @OMA.S_arxiv_2212_13719.main) : H1 ∧ H2 := by
  have scaled (k : ℕ) (hk : 0 < k) :
      Tendsto (fun n : ℕ => 6 * (maxGoodTriples n k : ℝ) / (n : ℝ)^3) atTop
        (𝓝 (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ))) := by
    have H := (h k hk).mul normalized_binomial
    rw [mul_one] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hc : (n.choose 3 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    change (maxGoodTriples n k : ℝ) / (n.choose 3 : ℝ) *
      (6 * ((n.choose 3 : ℝ) / (n : ℝ)^3)) = 6 * (maxGoodTriples n k : ℝ) / (n : ℝ)^3
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  constructor
  · intro k hk n hn l
    have hseq : Tendsto (fun t : ℕ => n * t) atTop atTop := by
      apply tendsto_atTop_mono (f := fun t : ℕ => t) _ tendsto_id
      intro t
      simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ n from hn)
    have hlim := (scaled k hk).comp hseq
    have hle : 6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3 ≤
        1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ) := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      have htR : (0 : ℝ) < t := by exact_mod_cast ht
      have hb := blowup hk ht (le_refl (n * t)) l
      have hbR : ((goodTriples l).ncard : ℝ) * (t : ℝ)^3 ≤ maxGoodTriples (n * t) k := by
        exact_mod_cast hb
      change 6 * ((goodTriples l).ncard : ℝ) / (n : ℝ)^3 ≤
        6 * (maxGoodTriples (n * t) k : ℝ) / ((n * t : ℕ) : ℝ)^3
      rw [Nat.cast_mul, mul_pow]
      calc
        _ = 6 * (((goodTriples l).ncard : ℝ) * (t : ℝ)^3) /
            ((n : ℝ)^3 * (t : ℝ)^3) := by
          field_simp
        _ ≤ _ := by gcongr
    exact (div_le_iff₀ (by positivity)).mp hle
  · intro k hk ε hε
    have he := (tendsto_order.1 (scaled k hk)).1
      (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ) - ε) (sub_lt_self _ hε)
    obtain ⟨n, h, hn⟩ := (he.and (eventually_ge_atTop 1)).exists
    obtain ⟨l, hl⟩ := exists_optimal n k hk
    exact ⟨n, hn, l, by rwa [hl]⟩

end OMAR1


-- Step arxiv-2212.13719.R1.H2: Asymptotic lower-bound edge-labelings for all k ≥ 1
-- Following Mubayi-Suk / Conjecture 13 (arXiv:2212.13719, Propositions for odd & even k).
-- Credit: @PhantasticUniverse

namespace Arxiv221213719H2

open OMA.S_arxiv_2212_13719

/-! ### 1. Elementary triple-counting & sum identities -/

private def allTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

private def badTriples {n k : ℕ} (l : Edge n → Fin k) : Finset (Fin n × Fin n × Fin n) :=
  (allTriples n).filter fun t =>
    ∀ (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2), ¬ l ⟨(t.1, t.2.1), h₁⟩ < l ⟨(t.2.1, t.2.2), h₂⟩

private lemma six_mul_sum_mid (n : ℕ) :
    6 * ∑ j ∈ Finset.range n, j * (n - 1 - j) = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, add_zero]
      have hsplit : ∑ j ∈ Finset.range (n + 1), j * (n + 1 - j) =
          (∑ j ∈ Finset.range (n + 1), j * (n - j)) + ∑ j ∈ Finset.range (n + 1), j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have : n + 1 - j = (n - j) + 1 := by omega
        rw [this, mul_add, mul_one]
      have htri : 2 * ∑ j ∈ Finset.range (n + 1), j = (n + 1) * n := by
        have := Finset.sum_range_id_mul_two (n + 1)
        simp only [Nat.add_sub_cancel] at this
        linarith
      rw [hsplit, mul_add]
      have ih' : 6 * ∑ j ∈ Finset.range (n + 1), j * (n - j) = (n + 1) * n * (n - 1) := by
        simpa using ih
      rw [ih']
      have h6 : 6 * ∑ j ∈ Finset.range (n + 1), j = 3 * ((n + 1) * n) := by omega
      rw [h6]
      cases n with
      | zero => simp
      | succ n' =>
        change (n' + 1 + 1) * (n' + 1) * n' + 3 * ((n' + 1 + 1) * (n' + 1)) =
          (n' + 1 + 2) * (n' + 1 + 1) * (n' + 1)
        ring

private lemma six_mul_sum_x_sub (N : ℕ) :
    6 * ∑ x ∈ Finset.range N, x * (N - x) ≤ N ^ 3 := by
  cases N with
  | zero => simp
  | succ N =>
    have hsplit : ∑ x ∈ Finset.range (N + 1), x * (N + 1 - x) =
        (∑ x ∈ Finset.range (N + 1), x * (N - x)) + ∑ x ∈ Finset.range (N + 1), x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      have : N + 1 - x = (N - x) + 1 := by omega
      rw [this, mul_add, mul_one]
    have h1 := six_mul_sum_mid (N + 1)
    simp only [Nat.add_sub_cancel] at h1
    have h2 : 2 * ∑ x ∈ Finset.range (N + 1), x = (N + 1) * N := by
      have := Finset.sum_range_id_mul_two (N + 1)
      simp only [Nat.add_sub_cancel] at this
      linarith
    rw [hsplit, mul_add, h1]
    have h6 : 6 * ∑ x ∈ Finset.range (N + 1), x = 3 * ((N + 1) * N) := by omega
    rw [h6]
    cases N with
    | zero => norm_num
    | succ N' =>
      change (N' + 1 + 1) * (N' + 1) * N' + 3 * ((N' + 1 + 1) * (N' + 1)) ≤ (N' + 1 + 1) ^ 3
      nlinarith

private lemma six_mul_card_allTriples (n : ℕ) :
    6 * (allTriples n).card = n * (n - 1) * (n - 2) := by
  have hcard : (allTriples n).card = ∑ j : Fin n, j.1 * (n - 1 - j.1) := by
    have hfiber : (allTriples n).card =
        ∑ j : Fin n, ((allTriples n).filter (fun t => t.2.1 = j)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext t; simp
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun t _ ha hb => hab (ha.symm.trans hb)
    rw [hfiber]
    refine Finset.sum_congr rfl fun j _ => ?_
    let L : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => u < j)
    let R : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => j < w)
    have hbij : ((allTriples n).filter (fun t => t.2.1 = j)).card = (L ×ˢ R).card := by
      refine Finset.card_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_
      · intro t ht
        simp only [allTriples, L, R, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product] at ht ⊢
        rcases ht with ⟨⟨h1, h2⟩, rfl⟩
        exact ⟨h1, h2⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter] at ht₁ ht₂
        obtain ⟨h1, h3⟩ := Prod.mk.inj heq
        have h2 : t₁.2.1 = t₂.2.1 := ht₁.2.trans ht₂.2.symm
        exact Prod.ext h1 (Prod.ext h2 h3)
      · intro p hp
        simp only [L, R, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(p.1, j, p.2), by simp [allTriples, hp.1, hp.2], rfl⟩
    rw [hbij, Finset.card_product]
    have hL : L.card = j.1 := by
      have : L.card = (Finset.range j.1).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_range.mpr (Fin.lt_def.mp hu)
        · intro u₁ _ u₂ _ h; exact Fin.ext h
        · intro a ha; rw [Finset.mem_range] at ha
          exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr ha⟩, rfl⟩
      rw [this, Finset.card_range]
    have hR : R.card = n - 1 - j.1 := by
      have : R.card = (Finset.range (n - 1 - j.1)).card := by
        refine Finset.card_bij (fun w _ => w.1 - j.1 - 1) ?_ ?_ ?_
        · intro w hw
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have : j.1 < w.1 := Fin.lt_def.mp hw
          exact Finset.mem_range.mpr (by omega)
        · intro w₁ hw₁ w₂ hw₂ h
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          have : j.1 < w₁.1 := Fin.lt_def.mp hw₁
          have : j.1 < w₂.1 := Fin.lt_def.mp hw₂
          exact Fin.ext (by omega)
        · intro a ha; rw [Finset.mem_range] at ha
          refine ⟨⟨j.1 + 1 + a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩, ?_⟩
          dsimp; omega
      rw [this, Finset.card_range]
    rw [hL, hR]
  rw [hcard, Fin.sum_univ_eq_sum_range (fun j => j * (n - 1 - j))]
  exact six_mul_sum_mid n

private lemma good_add_bad {n k : ℕ} (l : Edge n → Fin k) :
    (goodTriples l).ncard + (badTriples l).card = (allTriples n).card := by
  let Gf : Finset (Fin n × Fin n × Fin n) :=
    (allTriples n).filter fun t =>
      ∃ (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2), l ⟨(t.1, t.2.1), h₁⟩ < l ⟨(t.2.1, t.2.2), h₂⟩
  have hcoe : (Gf : Set (Fin n × Fin n × Fin n)) = goodTriples l := by
    ext t
    simp only [Gf, allTriples, goodTriples, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨h₁, h₂, hlt⟩; exact ⟨⟨h₁, h₂⟩, h₁, h₂, hlt⟩
  rw [← hcoe, Set.ncard_coe_finset]
  have hpart := Finset.card_filter_add_card_filter_not (s := allTriples n)
    (p := fun t => ∃ (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2),
      l ⟨(t.1, t.2.1), h₁⟩ < l ⟨(t.2.1, t.2.2), h₂⟩)
  have hbad : (allTriples n).filter (fun t => ¬ ∃ (h₁ : t.1 < t.2.1) (h₂ : t.2.1 < t.2.2),
      l ⟨(t.1, t.2.1), h₁⟩ < l ⟨(t.2.1, t.2.2), h₂⟩) = badTriples l := by
    ext t; simp [badTriples]
  rw [hbad] at hpart
  exact hpart

/-! ### 2. Odd `k = 2 * t - 1` construction -/

private lemma solve_odd (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ l : Edge n → Fin (2 * t - 1),
      1 - 1 / (((2 * t - 1 + 1) ^ 2 / 4 : ℕ) : ℝ) - ε <
        6 * ((goodTriples l).ncard : ℝ) / (n : ℝ) ^ 3 := by
  have hD : (2 * t - 1 + 1) ^ 2 / 4 = t ^ 2 := by
    have : 2 * t - 1 + 1 = 2 * t := by omega
    rw [this, mul_pow]
    have : 2 ^ 2 * t ^ 2 = 4 * t ^ 2 := by norm_num
    rw [this, Nat.mul_div_cancel_left _ (by decide)]
  rw [hD]
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε + 3)
  have hm3 : 3 ≤ m := by
    have : (3 : ℝ) < m := by linarith [div_pos (show (0 : ℝ) < 3 by norm_num) hε]
    exact_mod_cast this.le
  let n := t * m
  have hn_pos : 0 < n := Nat.mul_pos (by omega) (by omega)
  let l : Edge n → Fin (2 * t - 1) := fun e =>
    ⟨e.1.1.1 / m + e.1.2.1 / m, by
      have h1 : e.1.1.1 / m < t := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact e.1.1.2
      have h2 : e.1.2.1 / m < t := by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact e.1.2.2
      omega⟩
  refine ⟨n, hn_pos, l, ?_⟩
  -- Every bad triple has all 3 vertices in the same block `u / m = v / m = w / m`
  have hbad_same : ∀ x ∈ badTriples l, x.1.1 / m = x.2.1.1 / m ∧ x.2.1.1 / m = x.2.2.1 / m := by
    intro x hx
    simp only [badTriples, allTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨⟨h1, h2⟩, hnot⟩
    have hge := hnot h1 h2
    simp only [l, Fin.lt_def, not_lt] at hge
    have hm1 : x.1.1 / m ≤ x.2.1.1 / m := Nat.div_le_div_right (le_of_lt h1)
    have hm2 : x.2.1.1 / m ≤ x.2.2.1 / m := Nat.div_le_div_right (le_of_lt h2)
    omega
  have hbad_card : (badTriples l).card ≤ t * (allTriples m).card := by
    have hinj : (badTriples l).card ≤ ((Finset.univ : Finset (Fin t)) ×ˢ allTriples m).card := by
      refine Finset.card_le_card_of_injOn
        (fun x => (⟨x.1.1 / m, by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact x.1.2⟩,
          (⟨x.1.1 % m, Nat.mod_lt _ (by omega)⟩,
           ⟨x.2.1.1 % m, Nat.mod_lt _ (by omega)⟩,
           ⟨x.2.2.1 % m, Nat.mod_lt _ (by omega)⟩))) ?_ ?_
      · intro x hx
        have hsame := hbad_same x hx
        simp only [Finset.mem_coe, badTriples, allTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨⟨h1, h2⟩, _⟩
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
          allTriples, Finset.mem_filter, Fin.lt_def]
        have hd1 := Nat.div_add_mod x.1.1 m
        have hd2 := Nat.div_add_mod x.2.1.1 m
        have hd3 := Nat.div_add_mod x.2.2.1 m
        rw [hsame.1] at hd1; rw [← hsame.2] at hd3
        exact ⟨by omega, by omega⟩
      · intro x hx y hy hxy
        have hsx := hbad_same x hx
        have hsy := hbad_same y hy
        have hblk : x.1.1 / m = y.1.1 / m := congrArg (fun p => p.1.1) hxy
        have hm1 : x.1.1 % m = y.1.1 % m := congrArg (fun p => p.2.1.1) hxy
        have hm2 : x.2.1.1 % m = y.2.1.1 % m := congrArg (fun p => p.2.2.1.1) hxy
        have hm3 : x.2.2.1 % m = y.2.2.1 % m := congrArg (fun p => p.2.2.2.1) hxy
        have e1 : x.1 = y.1 := Fin.ext (by
          have h1 := Nat.div_add_mod x.1.1 m; have h2 := Nat.div_add_mod y.1.1 m
          rw [hblk, hm1] at h1; exact h1.symm.trans h2)
        have e2 : x.2.1 = y.2.1 := Fin.ext (by
          have h1 := Nat.div_add_mod x.2.1.1 m; have h2 := Nat.div_add_mod y.2.1.1 m
          rw [← hsx.1, hblk, hsy.1, hm2] at h1; exact h1.symm.trans h2)
        have e3 : x.2.2 = y.2.2 := Fin.ext (by
          have h1 := Nat.div_add_mod x.2.2.1 m; have h2 := Nat.div_add_mod y.2.2.1 m
          rw [← hsx.2, ← hsx.1, hblk, hsy.1, hsy.2, hm3] at h1; exact h1.symm.trans h2)
        exact Prod.ext e1 (Prod.ext e2 e3)
    simpa [Finset.card_product] using hinj
  have h6bad : 6 * (badTriples l).card ≤ t * m ^ 3 := by
    calc 6 * (badTriples l).card ≤ 6 * (t * (allTriples m).card) := Nat.mul_le_mul_left 6 hbad_card
      _ = t * (6 * (allTriples m).card) := by ring
      _ = t * (m * (m - 1) * (m - 2)) := by rw [six_mul_card_allTriples]
      _ ≤ t * m ^ 3 := by
        apply Nat.mul_le_mul_left
        have : m * (m - 1) * (m - 2) ≤ m * m * m :=
          Nat.mul_le_mul (Nat.mul_le_mul_left m (Nat.sub_le m 1)) (Nat.sub_le m 2)
        simpa [pow_succ, pow_zero, mul_assoc] using this
  have h6good_nat : 6 * (goodTriples l).ncard + 6 * (badTriples l).card = n * (n - 1) * (n - 2) := by
    rw [← mul_add, good_add_bad, six_mul_card_allTriples]
  have h6goodR : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) - (t : ℝ) * (m : ℝ) ^ 3 ≤
      6 * ((goodTriples l).ncard : ℝ) := by
    have h1 : (6 * (goodTriples l).ncard : ℝ) + (6 * (badTriples l).card : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have hn2 : 2 ≤ n := by
        have hm2 : 2 ≤ m := by omega
        exact le_trans hm2 (Nat.le_mul_of_pos_left m ht)
      have hcast : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn2]
        push_cast; ring
      rw [← hcast, ← h6good_nat]; push_cast; ring
    have h2 : (6 * (badTriples l).card : ℝ) ≤ (t : ℝ) * (m : ℝ) ^ 3 := by exact_mod_cast h6bad
    linarith
  have hnR : (n : ℝ) = (t : ℝ) * (m : ℝ) := by push_cast [n]; rfl
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn3pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  rw [lt_div_iff₀ hn3pos]
  have h3lt : (3 : ℝ) < ε * (m : ℝ) := by
    have : 3 / ε < (m : ℝ) := by linarith
    have hlt := (div_lt_iff₀ hε).mp this
    linarith
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hstep : (1 - 1 / ((t ^ 2 : ℕ) : ℝ) - ε) * (n : ℝ) ^ 3 <
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) - (t : ℝ) * (m : ℝ) ^ 3 := by
    rw [hnR]
    push_cast
    have hinv : 1 / (t : ℝ) ^ 2 * ((t : ℝ) * (m : ℝ)) ^ 3 = (t : ℝ) * (m : ℝ) ^ 3 := by
      field_simp
    have hmain : (1 - 1 / (t : ℝ) ^ 2 - ε) * ((t : ℝ) * (m : ℝ)) ^ 3 =
        (t : ℝ) ^ 3 * (m : ℝ) ^ 3 - (t : ℝ) * (m : ℝ) ^ 3 - ε * (t : ℝ) ^ 3 * (m : ℝ) ^ 3 := by
      calc (1 - 1 / (t : ℝ) ^ 2 - ε) * ((t : ℝ) * (m : ℝ)) ^ 3
          = ((t : ℝ) * (m : ℝ)) ^ 3 - 1 / (t : ℝ) ^ 2 * ((t : ℝ) * (m : ℝ)) ^ 3 -
            ε * ((t : ℝ) * (m : ℝ)) ^ 3 := by ring
        _ = (t : ℝ) ^ 3 * (m : ℝ) ^ 3 - (t : ℝ) * (m : ℝ) ^ 3 - ε * (t : ℝ) ^ 3 * (m : ℝ) ^ 3 := by
            rw [hinv]; ring
    rw [hmain]
    have hdiff : (t : ℝ) * (m : ℝ) * ((t : ℝ) * (m : ℝ) - 1) * ((t : ℝ) * (m : ℝ) - 2) =
        (t : ℝ) ^ 3 * (m : ℝ) ^ 3 - 3 * (t : ℝ) ^ 2 * (m : ℝ) ^ 2 + 2 * (t : ℝ) * (m : ℝ) := by ring
    rw [hdiff]
    have h3 : 3 * (t : ℝ) ^ 2 * (m : ℝ) ^ 2 < ε * (t : ℝ) ^ 3 * (m : ℝ) ^ 3 := by
      have h1 : 3 * (t : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ 3 * (t : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
        have htm2 : (0 : ℝ) ≤ (t : ℝ) ^ 2 * (m : ℝ) ^ 2 := by positivity
        nlinarith
      have h2 : 3 * (t : ℝ) ^ 3 * (m : ℝ) ^ 2 < (ε * (m : ℝ)) * (t : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
        have htm : (0 : ℝ) < (t : ℝ) ^ 3 * (m : ℝ) ^ 2 := by positivity
        nlinarith
      nlinarith
    nlinarith
  linarith

/-! ### 3. Even `k = 2 * t` construction (common refinement of `t` and `t + 1` intervals) -/

private def cWeight (t i : ℕ) : ℕ :=
  if i < 2 * t then (if i % 2 = 0 then t - i / 2 else i / 2 + 1) else 0

private def cPrev (t i : ℕ) : ℕ := if i = 0 then 0 else cWeight t (i - 1)
private def cNext (t i : ℕ) : ℕ := cWeight t (i + 1)

private lemma cWeight_pos {t i : ℕ} (hi : i < 2 * t) : 1 ≤ cWeight t i := by
  unfold cWeight; simp only [hi, ↓reduceIte]; split_ifs <;> omega

private lemma cWeight_le {t i : ℕ} : cWeight t i ≤ t := by
  unfold cWeight; split_ifs <;> omega

private lemma sum_range_two_mul (f : ℕ → ℕ) (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t), f i = ∑ r ∈ Finset.range t, (f (2 * r) + f (2 * r + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, add_assoc]

private lemma sum_cWeight (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t), cWeight t i = t * (t + 1) := by
  rw [sum_range_two_mul]
  have hterm : ∀ r ∈ Finset.range t, cWeight t (2 * r) + cWeight t (2 * r + 1) = t + 1 := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold cWeight
    have h1 : 2 * r < 2 * t := by omega
    have h2 : 2 * r + 1 < 2 * t := by omega
    have hm1 : (2 * r) % 2 = 0 := by omega
    have hm2 : (2 * r + 1) % 2 ≠ 0 := by omega
    simp only [h1, h2, hm1, hm2, ↓reduceIte]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

private lemma sum_cTriple (t : ℕ) :
    ∑ i ∈ Finset.range (2 * t),
      (cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) =
      t ^ 2 * (t + 1) ^ 2 := by
  rw [sum_range_two_mul]
  have hterm : ∀ r ∈ Finset.range t,
      (cPrev t (2 * r) + cWeight t (2 * r)) * cWeight t (2 * r) * (cWeight t (2 * r) + cNext t (2 * r)) +
      (cPrev t (2 * r + 1) + cWeight t (2 * r + 1)) * cWeight t (2 * r + 1) *
        (cWeight t (2 * r + 1) + cNext t (2 * r + 1)) =
      t * (t + 1) * (t + 1) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hev : cWeight t (2 * r) = t - r := by
      unfold cWeight
      have h1 : 2 * r < 2 * t := by omega
      have h2 : (2 * r) % 2 = 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    have hodd : cWeight t (2 * r + 1) = r + 1 := by
      unfold cWeight
      have h1 : 2 * r + 1 < 2 * t := by omega
      have h2 : (2 * r + 1) % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
    have hprev_ev : cPrev t (2 * r) = r := by
      unfold cPrev
      cases r with
      | zero => simp
      | succ r' =>
        have hne : 2 * (r' + 1) ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        unfold cWeight
        have h1 : 2 * (r' + 1) - 1 < 2 * t := by omega
        have h2 : (2 * (r' + 1) - 1) % 2 ≠ 0 := by omega
        simp only [h1, h2, ↓reduceIte]; omega
    have hnext_ev : cNext t (2 * r) = r + 1 := hodd
    have hprev_odd : cPrev t (2 * r + 1) = t - r := by
      unfold cPrev
      have hne : 2 * r + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      exact hev
    have hnext_odd : cNext t (2 * r + 1) = t - (r + 1) := by
      unfold cNext cWeight
      by_cases hlast : r + 1 < t
      · have h1 : 2 * r + 1 + 1 < 2 * t := by omega
        have h2 : (2 * r + 1 + 1) % 2 = 0 := by omega
        simp only [h1, h2, ↓reduceIte]; omega
      · have h1 : ¬ (2 * r + 1 + 1 < 2 * t) := by omega
        simp only [h1, ↓reduceIte]; omega
    rw [hev, hodd, hprev_ev, hnext_ev, hprev_odd, hnext_odd]
    have h1 : r + (t - r) = t := by omega
    have h2 : t - r + (r + 1) = t + 1 := by omega
    have h3 : r + 1 + (t - (r + 1)) = t := by omega
    rw [h1, h2, h3]
    zify [show r ≤ t by omega]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private lemma even_asymp_step (t m : ℕ) (ht : 1 ≤ t) (hm3 : 3 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hmlt : 24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 < ε * (m : ℝ)) :
    let n : ℝ := (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)
    (1 - 1 / ((t * (t + 1) : ℕ) : ℝ) - ε) * n ^ 3 <
      n * (n - 1) * (n - 2) -
      ((t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 +
       24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2) := by
  intro n
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  push_cast
  have hinv : 1 / ((t : ℝ) * ((t : ℝ) + 1)) * ((t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)) ^ 3 =
      (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 := by
    field_simp
  have hmain : (1 - 1 / ((t : ℝ) * ((t : ℝ) + 1)) - ε) * n ^ 3 =
      (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3 -
      (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 -
      ε * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3 := by
    simp only [n]
    calc _ = ((t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)) ^ 3 -
          1 / ((t : ℝ) * ((t : ℝ) + 1)) * ((t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)) ^ 3 -
          ε * ((t : ℝ) * ((t : ℝ) + 1) * (m : ℝ)) ^ 3 := by ring
      _ = _ := by rw [hinv]; ring
  have hdiff : n * (n - 1) * (n - 2) =
      (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3 -
      3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 +
      2 * (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ) := by simp only [n]; ring
  rw [hmain, hdiff]
  have h1le_t : (1 : ℝ) ≤ (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (t : ℝ) ^ 3 := one_le_pow₀ ht1
    have h2 : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have hm2pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h1 : (24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2) * (m : ℝ) ^ 2 <
      (ε * (m : ℝ)) * (m : ℝ) ^ 2 := mul_lt_mul_of_pos_right hmlt hm2pos
  have h2 : ε * (m : ℝ) ^ 3 ≤ ε * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3 := by
    have hpos : (0 : ℝ) ≤ ε * (m : ℝ) ^ 3 := by positivity
    nlinarith only [h1le_t, hpos]
  have hpos_lin : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ) := by positivity
  linarith

private lemma solve_even (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ l : Edge n → Fin (2 * t),
      1 - 1 / (((2 * t + 1) ^ 2 / 4 : ℕ) : ℝ) - ε <
        6 * ((goodTriples l).ncard : ℝ) / (n : ℝ) ^ 3 := by
  have hD : (2 * t + 1) ^ 2 / 4 = t * (t + 1) := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]; omega
  rw [hD]
  -- Choose `m` large enough so all `O(1/m)` error terms are `< ε`
  obtain ⟨m, hm⟩ := exists_nat_gt ((24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2) / ε + 3)
  have hm3 : 3 ≤ m := by
    have hnum : (0 : ℝ) < 24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) < t := by exact_mod_cast ht
      positivity
    have : (3 : ℝ) < m := by linarith [div_pos hnum hε]
    exact_mod_cast this.le
  let n := t * (t + 1) * m
  have hn_pos : 0 < n := by
    have : 0 < t * (t + 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos this (by omega)
  let bStart (i : ℕ) : ℕ := (∑ j ∈ Finset.range i, cWeight t j) * m
  have hbStart_zero : bStart 0 = 0 := by simp [bStart]
  have hbStart_end : bStart (2 * t) = n := by simp [bStart, sum_cWeight, n]
  have hbStart_succ (i : ℕ) : bStart (i + 1) = bStart i + cWeight t i * m := by
    simp [bStart, Finset.sum_range_succ, add_mul]
  have hbStart_mono : Monotone bStart := monotone_nat_of_le_succ fun i => by
    rw [hbStart_succ]; omega
  have hbStart_strict : ∀ {i j : ℕ}, i < j → j ≤ 2 * t → bStart i < bStart j := by
    intro i j hij hj
    have h1 : bStart i < bStart (i + 1) := by
      rw [hbStart_succ]
      have hc := cWeight_pos (t := t) (i := i) (by omega)
      nlinarith
    exact lt_of_lt_of_le h1 (hbStart_mono (by omega))
  -- Block index `blk u : Fin (2 * t)` and offset `off u`
  have hex_blk : ∀ u : Fin n, ∃ i : ℕ, u.1 < bStart (i + 1) := fun u =>
    ⟨2 * t - 1, by rw [show 2 * t - 1 + 1 = 2 * t by omega, hbStart_end]; exact u.2⟩
  let blk (u : Fin n) : Fin (2 * t) :=
    ⟨Nat.find (hex_blk u), by
      by_contra hge
      have h1 : 2 * t - 1 < Nat.find (hex_blk u) := by omega
      have hnot := Nat.find_min (hex_blk u) h1
      rw [show 2 * t - 1 + 1 = 2 * t by omega, hbStart_end] at hnot
      exact hnot u.2⟩
  have hblk_lt (u : Fin n) : u.1 < bStart ((blk u).1 + 1) := Nat.find_spec (hex_blk u)
  have hblk_le (u : Fin n) : bStart (blk u).1 ≤ u.1 := by
    cases hb : (blk u).1 with
    | zero => rw [hbStart_zero]; exact Nat.zero_le _
    | succ i =>
      have hnot := Nat.find_min (hex_blk u) (show i < (blk u).1 by omega)
      omega
  have hblk_unique : ∀ (u : Fin n) (i : ℕ), bStart i ≤ u.1 → u.1 < bStart (i + 1) → (blk u).1 = i := by
    intro u i h1 h2
    have hle : (blk u).1 ≤ i := Nat.find_min' (hex_blk u) h2
    by_contra hne
    have hlt : (blk u).1 + 1 ≤ i := by omega
    have := hbStart_mono hlt
    have := hblk_lt u
    omega
  have hblk_mono : Monotone blk := by
    intro u v huv
    by_contra hgt
    rw [Fin.le_def] at hgt
    have hlt : (blk v).1 + 1 ≤ (blk u).1 := by omega
    have := hbStart_mono hlt
    have := hblk_lt v
    have := hblk_le u
    have : u.1 ≤ v.1 := huv
    omega
  let off (u : Fin n) : ℕ := u.1 - bStart (blk u).1
  have hoff_lt (u : Fin n) : off u < cWeight t (blk u).1 * m := by
    dsimp only [off]; have := hblk_le u; have := hblk_lt u; rw [hbStart_succ] at this; omega
  -- Define the edge labeling `l : Edge n → Fin (2 * t)`
  let l : Edge n → Fin (2 * t) := fun e =>
    let u := e.1.1; let v := e.1.2
    let iu := (blk u).1; let iv := (blk v).1
    if hne1 : iu = iv then blk u
    else if hne2 : iu + 1 = iv then
      if off u * cWeight t iv + off v * cWeight t iu < cWeight t iu * cWeight t iv * m
      then blk u else blk v
    else ⟨iu + 1, by
      have h1 := (blk v).2
      have h2 : (blk u).1 ≤ (blk v).1 := hblk_mono (le_of_lt e.2)
      dsimp only [iu, iv] at hne1 hne2 ⊢
      omega⟩
  refine ⟨n, hn_pos, l, ?_⟩
  -- Monotonicity of `l` relative to `blk`: `blk u ≤ l(u, v) ≤ blk v`
  have hl_bounds : ∀ e : Edge n, (blk e.1.1).1 ≤ (l e).1 ∧ (l e).1 ≤ (blk e.1.2).1 := by
    intro e
    have hle : (blk e.1.1).1 ≤ (blk e.1.2).1 := hblk_mono (le_of_lt e.2)
    simp only [l]
    split_ifs <;> (try dsimp only) <;> omega
  -- If `l(u, v) = blk v`, then `blk u = blk v` or `blk u + 1 = blk v`
  have hleft_cases : ∀ (u v : Fin n) (h : u < v), l ⟨(u, v), h⟩ = blk v →
      ((blk u).1 = (blk v).1 ∧ off u < off v) ∨
      ((blk u).1 + 1 = (blk v).1 ∧
        cWeight t (blk u).1 * cWeight t (blk v).1 * m ≤
          off u * cWeight t (blk v).1 + off v * cWeight t (blk u).1) := by
    intro u v h hlv
    have hle : (blk u).1 ≤ (blk v).1 := hblk_mono (le_of_lt h)
    have hv_val : (l ⟨(u, v), h⟩).1 = (blk v).1 := congrArg Fin.val hlv
    simp only [l] at hv_val
    split_ifs at hv_val with h1 h2 h3
    · left
      have hu1 := hblk_le u; have hv1 := hblk_le v
      rw [h1] at hu1
      have huv : u.1 < v.1 := h
      exact ⟨h1, by simp only [off, h1]; omega⟩
    · omega
    · right; exact ⟨h2, by omega⟩
    · dsimp only at hv_val; omega
  -- If `l(v, w) = blk v`, then `blk w = blk v` or `blk v + 1 = blk w`
  have hright_cases : ∀ (v w : Fin n) (h : v < w), l ⟨(v, w), h⟩ = blk v →
      ((blk w).1 = (blk v).1 ∧ off v < off w) ∨
      ((blk v).1 + 1 = (blk w).1 ∧
        off v * cWeight t (blk w).1 + off w * cWeight t (blk v).1 <
          cWeight t (blk v).1 * cWeight t (blk w).1 * m) := by
    intro v w h hlv
    have hle : (blk v).1 ≤ (blk w).1 := hblk_mono (le_of_lt h)
    have hv_val : (l ⟨(v, w), h⟩).1 = (blk v).1 := congrArg Fin.val hlv
    simp only [l] at hv_val
    split_ifs at hv_val with h1 h2 h3
    · left
      have hv1 := hblk_le v; have hw1 := hblk_le w
      rw [h1] at hv1
      have hvw : v.1 < w.1 := h
      exact ⟨h1.symm, by simp only [off, h1]; omega⟩
    · right; exact ⟨h2, h3⟩
    · omega
    · dsimp only at hv_val; omega
  -- Bound `(badTriples l).card` by summing `leftBad v * rightBad v` over `v : Fin n`
  let leftBad (v : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun u => ∃ h : u < v, l ⟨(u, v), h⟩ = blk v
  let rightBad (v : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun w => ∃ h : v < w, l ⟨(v, w), h⟩ = blk v
  have hbad_le_sum : (badTriples l).card ≤ ∑ v : Fin n, (leftBad v).card * (rightBad v).card := by
    have hfiber : (badTriples l).card =
        ∑ v : Fin n, ((badTriples l).filter (fun x => x.2.1 = v)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro a _ b _ hab
        exact Finset.disjoint_filter.mpr fun x _ ha hb => hab (ha.symm.trans hb)
    rw [hfiber]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2.2)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, badTriples, allTriples, Finset.mem_univ,
        true_and] at hx
      rcases hx with ⟨⟨⟨h1, h2⟩, hnot⟩, rfl⟩
      have hge : (l ⟨(x.2.1, x.2.2), h2⟩).1 ≤ (l ⟨(x.1, x.2.1), h1⟩).1 :=
        not_lt.mp (hnot h1 h2)
      have hb1 := (hl_bounds ⟨(x.1, x.2.1), h1⟩).2
      have hb2 := (hl_bounds ⟨(x.2.1, x.2.2), h2⟩).1
      dsimp only at hb1 hb2
      have heq1 : l ⟨(x.1, x.2.1), h1⟩ = blk x.2.1 := Fin.ext (by omega)
      have heq2 : l ⟨(x.2.1, x.2.2), h2⟩ = blk x.2.1 := Fin.ext (by omega)
      simp only [Finset.mem_coe, Finset.mem_product, leftBad, rightBad, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨⟨h1, heq1⟩, ⟨h2, heq2⟩⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      obtain ⟨h1, h3⟩ := Prod.mk.inj hxy
      exact Prod.ext h1 (Prod.ext (hx.2.trans hy.2.symm) h3)
  -- Real upper bounds on `(leftBad v).card` and `(rightBad v).card`
  have hleft_bound : ∀ v : Fin n,
      ((leftBad v).card : ℝ) ≤
        (off v : ℝ) * ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) / (cWeight t (blk v).1 : ℝ) + 1 := by
    intro v
    set i := (blk v).1
    set x := off v
    have hci_pos : 1 ≤ cWeight t i := cWeight_pos (blk v).2
    have hciR : (0 : ℝ) < cWeight t i := by exact_mod_cast hci_pos
    let L1 : Finset (Fin n) := (leftBad v).filter (fun u => (blk u).1 = i)
    let L2 : Finset (Fin n) := (leftBad v).filter (fun u => (blk u).1 ≠ i)
    have hcard_split : (leftBad v).card = L1.card + L2.card :=
      (Finset.card_filter_add_card_filter_not (s := leftBad v) (p := fun u => (blk u).1 = i)).symm
    have hL1 : L1.card ≤ x := by
      have hinj : L1.card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun u => off u) ?_ ?_
        · intro u hu
          simp only [L1, leftBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨⟨huv, hlv⟩, hbi⟩ := hu
          rcases hleft_cases u v huv hlv with ⟨_, hlt⟩ | ⟨hnext, _⟩
          · exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)
          · omega
        · intro u₁ hu₁ u₂ hu₂ heq
          simp only [L1, Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
          have h1 := hblk_le u₁; have h2 := hblk_le u₂
          rw [hu₁.2] at h1; rw [hu₂.2] at h2
          exact Fin.ext (by simp only [off, hu₁.2, hu₂.2] at heq; omega)
      simpa using hinj
    have hL2 : (L2.card : ℝ) ≤ (x : ℝ) * (cPrev t i : ℝ) / (cWeight t i : ℝ) + 1 := by
      by_cases hi0 : i = 0
      · have hL2_empty : L2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro u hu
          simp only [L2, leftBad, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨⟨huv, hlv⟩, hne⟩ := hu
          rcases hleft_cases u v huv hlv with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
        rw [hL2_empty, Finset.card_empty]; simp; positivity
      · have hprev_eq : cPrev t i = cWeight t (i - 1) := by simp [cPrev, hi0]
        -- Map `u ∈ L2` to `cWeight t (i - 1) * m - 1 - off u` which is `≤ x * cWeight t (i - 1) / cWeight t i`!
        let bound := x * cWeight t (i - 1) / cWeight t i + 1
        have hL2_nat : L2.card ≤ bound := by
          have hinj : L2.card ≤ (Finset.range bound).card := by
            refine Finset.card_le_card_of_injOn (fun u => cWeight t (i - 1) * m - 1 - off u) ?_ ?_
            · intro u hu
              simp only [L2, leftBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              obtain ⟨⟨huv, hlv⟩, hne⟩ := hu
              rcases hleft_cases u v huv hlv with ⟨h1, _⟩ | ⟨h2, hineq⟩
              · exact absurd h1 hne
              · have hu_blk : (blk u).1 = i - 1 := by omega
                rw [hu_blk] at hineq
                have hoff_u := hoff_lt u; rw [hu_blk] at hoff_u
                have hle_div : cWeight t (i - 1) * m - 1 - off u ≤ x * cWeight t (i - 1) / cWeight t i := by
                  rw [Nat.le_div_iff_mul_le (by omega : 0 < cWeight t i)]
                  have : (cWeight t (i - 1) * m - off u) * cWeight t i ≤ x * cWeight t (i - 1) := by
                    have hsub : (cWeight t (i - 1) * m - off u) * cWeight t i + off u * cWeight t i =
                        cWeight t (i - 1) * cWeight t i * m := by
                      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hoff_u)]; ring
                    have hineq' : cWeight t (i - 1) * cWeight t i * m ≤ off u * cWeight t i + x * cWeight t (i - 1) := hineq
                    omega
                  have hle1 : cWeight t (i - 1) * m - 1 - off u ≤ cWeight t (i - 1) * m - off u := by omega
                  exact le_trans (Nat.mul_le_mul_right _ hle1) this
                dsimp only
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            · intro u₁ hu₁ u₂ hu₂ heq
              simp only [L2, leftBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
              have hb1 : (blk u₁).1 = i - 1 := by
                rcases hleft_cases u₁ v hu₁.1.1 hu₁.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 hu₁.2
                · omega
              have hb2 : (blk u₂).1 = i - 1 := by
                rcases hleft_cases u₂ v hu₂.1.1 hu₂.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 hu₂.2
                · omega
              have ho1 := hoff_lt u₁; rw [hb1] at ho1
              have ho2 := hoff_lt u₂; rw [hb2] at ho2
              dsimp only at heq
              have hoeq : off u₁ = off u₂ := by omega
              have h1 := hblk_le u₁; have h2 := hblk_le u₂
              rw [hb1] at h1; rw [hb2] at h2
              exact Fin.ext (by simp only [off, hb1, hb2] at hoeq; omega)
          simpa using hinj
        have hdivR : ((x * cWeight t (i - 1) / cWeight t i : ℕ) : ℝ) ≤
            (x : ℝ) * (cWeight t (i - 1) : ℝ) / (cWeight t i : ℝ) := by
          rw [le_div_iff₀ hciR]
          exact_mod_cast Nat.div_mul_le_self (x * cWeight t (i - 1)) (cWeight t i)
        have hL2R : (L2.card : ℝ) ≤ ((x * cWeight t (i - 1) / cWeight t i : ℕ) : ℝ) + 1 := by
          exact_mod_cast hL2_nat
        rw [hprev_eq]; linarith
    have hL1R : (L1.card : ℝ) ≤ (x : ℝ) := by exact_mod_cast hL1
    have hsplitR : ((leftBad v).card : ℝ) = (L1.card : ℝ) + (L2.card : ℝ) := by
      exact_mod_cast hcard_split
    have hrew : (x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) / (cWeight t i : ℝ) =
        (x : ℝ) + (x : ℝ) * (cPrev t i : ℝ) / (cWeight t i : ℝ) := by
      push_cast; field_simp; ring
    linarith
  have hright_bound : ∀ v : Fin n,
      ((rightBad v).card : ℝ) ≤
        ((cWeight t (blk v).1 * m - off v : ℕ) : ℝ) *
          ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) / (cWeight t (blk v).1 : ℝ) + 1 := by
    intro v
    set i := (blk v).1
    set x := off v
    set y := cWeight t i * m - x
    have hci_pos : 1 ≤ cWeight t i := cWeight_pos (blk v).2
    have hciR : (0 : ℝ) < cWeight t i := by exact_mod_cast hci_pos
    let R1 : Finset (Fin n) := (rightBad v).filter (fun w => (blk w).1 = i)
    let R2 : Finset (Fin n) := (rightBad v).filter (fun w => (blk w).1 ≠ i)
    have hcard_split : (rightBad v).card = R1.card + R2.card :=
      (Finset.card_filter_add_card_filter_not (s := rightBad v) (p := fun w => (blk w).1 = i)).symm
    have hR1 : R1.card ≤ y := by
      have hinj : R1.card ≤ (Finset.range y).card := by
        refine Finset.card_le_card_of_injOn (fun w => off w - x) ?_ ?_
        · intro w hw
          simp only [R1, rightBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨⟨hvw, hlv⟩, hbi⟩ := hw
          have how := hoff_lt w; rw [hbi] at how
          rcases hright_cases v w hvw hlv with ⟨_, hlt⟩ | ⟨hnext, _⟩
          · dsimp only; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
          · omega
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [R1, rightBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          have hlt1 : x < off w₁ := by
            rcases hright_cases v w₁ hw₁.1.1 hw₁.1.2 with ⟨_, hlt⟩ | ⟨hnext, _⟩
            · exact hlt
            · omega
          have hlt2 : x < off w₂ := by
            rcases hright_cases v w₂ hw₂.1.1 hw₂.1.2 with ⟨_, hlt⟩ | ⟨hnext, _⟩
            · exact hlt
            · omega
          dsimp only at heq
          have hoeq : off w₁ = off w₂ := by omega
          have h1 := hblk_le w₁; have h2 := hblk_le w₂
          rw [hw₁.2] at h1; rw [hw₂.2] at h2
          exact Fin.ext (by simp only [off, hw₁.2, hw₂.2] at hoeq; omega)
      simpa using hinj
    have hR2 : (R2.card : ℝ) ≤ (y : ℝ) * (cNext t i : ℝ) / (cWeight t i : ℝ) + 1 := by
      by_cases hilast : i + 1 < 2 * t
      · let bound := y * cWeight t (i + 1) / cWeight t i + 1
        have hR2_nat : R2.card ≤ bound := by
          have hinj : R2.card ≤ (Finset.range bound).card := by
            refine Finset.card_le_card_of_injOn (fun w => off w) ?_ ?_
            · intro w hw
              simp only [R2, rightBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              obtain ⟨⟨hvw, hlv⟩, hne⟩ := hw
              rcases hright_cases v w hvw hlv with ⟨h1, _⟩ | ⟨h2, hineq⟩
              · exact absurd h1 hne
              · have hw_blk : (blk w).1 = i + 1 := by omega
                rw [hw_blk] at hineq
                have hle_div : off w ≤ y * cWeight t (i + 1) / cWeight t i := by
                  rw [Nat.le_div_iff_mul_le (by omega : 0 < cWeight t i)]
                  have hsub : x * cWeight t (i + 1) + y * cWeight t (i + 1) =
                      cWeight t i * cWeight t (i + 1) * m := by
                    have hx_le : x ≤ cWeight t i * m := le_of_lt (hoff_lt v)
                    rw [← add_mul, Nat.add_sub_of_le hx_le]; ring
                  have hineq' : x * cWeight t (i + 1) + off w * cWeight t i < cWeight t i * cWeight t (i + 1) * m := hineq
                  omega
                dsimp only
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            · intro w₁ hw₁ w₂ hw₂ heq
              simp only [R2, rightBad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
              have hb1 : (blk w₁).1 = i + 1 := by
                rcases hright_cases v w₁ hw₁.1.1 hw₁.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 hw₁.2
                · omega
              have hb2 : (blk w₂).1 = i + 1 := by
                rcases hright_cases v w₂ hw₂.1.1 hw₂.1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact absurd h1 hw₂.2
                · omega
              have h1 := hblk_le w₁; have h2 := hblk_le w₂
              rw [hb1] at h1; rw [hb2] at h2
              exact Fin.ext (by simp only [off, hb1, hb2] at heq; omega)
          simpa using hinj
        have hdivR : ((y * cWeight t (i + 1) / cWeight t i : ℕ) : ℝ) ≤
            (y : ℝ) * (cWeight t (i + 1) : ℝ) / (cWeight t i : ℝ) := by
          rw [le_div_iff₀ hciR]
          exact_mod_cast Nat.div_mul_le_self (y * cWeight t (i + 1)) (cWeight t i)
        have hR2R : (R2.card : ℝ) ≤ ((y * cWeight t (i + 1) / cWeight t i : ℕ) : ℝ) + 1 := by
          exact_mod_cast hR2_nat
        simp only [cNext]; linarith
      · have hR2_empty : R2 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [R2, rightBad, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨⟨hvw, hlv⟩, hne⟩ := hw
          rcases hright_cases v w hvw hlv with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hne h1
          · have := (blk w).2; omega
        rw [hR2_empty, Finset.card_empty]; simp; positivity
    have hR1R : (R1.card : ℝ) ≤ (y : ℝ) := by exact_mod_cast hR1
    have hsplitR : ((rightBad v).card : ℝ) = (R1.card : ℝ) + (R2.card : ℝ) := by
      exact_mod_cast hcard_split
    have hrew : (y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) / (cWeight t i : ℝ) =
        (y : ℝ) + (y : ℝ) * (cNext t i : ℝ) / (cWeight t i : ℝ) := by
      push_cast; field_simp
    linarith
  -- Sum over `v : Fin n` grouped by block `i : Fin (2 * t)` and offset `x < cWeight t i * m`
  have h6bad_real : (6 * (badTriples l).card : ℝ) ≤
      (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 +
      24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 := by
    have hper_v : ∀ v : Fin n,
        ((leftBad v).card : ℝ) * ((rightBad v).card : ℝ) ≤
          ((off v * (cWeight t (blk v).1 * m - off v) : ℕ) : ℝ) *
            ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) *
            ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) /
            ((cWeight t (blk v).1 : ℝ) ^ 2) +
          5 * (t : ℝ) * (m : ℝ) := by
      intro v
      set i := (blk v).1
      set x := off v
      set y := cWeight t i * m - x
      have hci_pos : 1 ≤ cWeight t i := cWeight_pos (blk v).2
      have hciR : (0 : ℝ) < cWeight t i := by exact_mod_cast hci_pos
      have hL := hleft_bound v
      have hR := hright_bound v
      have hR0 : (0 : ℝ) ≤ (rightBad v).card := Nat.cast_nonneg _
      have hprod : ((leftBad v).card : ℝ) * ((rightBad v).card : ℝ) ≤
          ((x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) / (cWeight t i : ℝ) + 1) *
          ((y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) / (cWeight t i : ℝ) + 1) :=
        mul_le_mul hL hR hR0 (by positivity)
      have hx_le : (x : ℝ) ≤ (cWeight t i : ℝ) * (m : ℝ) := by exact_mod_cast le_of_lt (hoff_lt v)
      have hy_le : (y : ℝ) ≤ (cWeight t i : ℝ) * (m : ℝ) := by
        exact_mod_cast Nat.sub_le (cWeight t i * m) x
      have hcp_le : ((cPrev t i + cWeight t i : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
        have h1 : cPrev t i ≤ t := by unfold cPrev; split_ifs; exact Nat.zero_le _; exact cWeight_le
        have h2 : cWeight t i ≤ t := cWeight_le
        exact_mod_cast (show cPrev t i + cWeight t i ≤ 2 * t by omega)
      have hcn_le : ((cWeight t i + cNext t i : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by
        have h1 : cWeight t i ≤ t := cWeight_le
        have h2 : cNext t i ≤ t := cWeight_le
        exact_mod_cast (show cWeight t i + cNext t i ≤ 2 * t by omega)
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      have hlin1 : (x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) / (cWeight t i : ℝ) ≤ 2 * (t : ℝ) * (m : ℝ) := by
        rw [div_le_iff₀ hciR]
        have : (x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) ≤
            ((cWeight t i : ℝ) * (m : ℝ)) * (2 * (t : ℝ)) :=
          mul_le_mul hx_le hcp_le (by positivity) (by positivity)
        linarith
      have hlin2 : (y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) / (cWeight t i : ℝ) ≤ 2 * (t : ℝ) * (m : ℝ) := by
        rw [div_le_iff₀ hciR]
        have : (y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) ≤
            ((cWeight t i : ℝ) * (m : ℝ)) * (2 * (t : ℝ)) :=
          mul_le_mul hy_le hcn_le (by positivity) (by positivity)
        linarith
      have hmain_eq :
          ((x : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) / (cWeight t i : ℝ)) *
          ((y : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) / (cWeight t i : ℝ)) =
          ((x * y : ℕ) : ℝ) * ((cPrev t i + cWeight t i : ℕ) : ℝ) *
            ((cWeight t i + cNext t i : ℕ) : ℝ) / ((cWeight t i : ℝ) ^ 2) := by
        push_cast; field_simp
      have h1le : (1 : ℝ) ≤ (t : ℝ) * (m : ℝ) := by nlinarith
      nlinarith [hprod, hmain_eq, hlin1, hlin2, h1le]
    have hsum_bad : ((badTriples l).card : ℝ) ≤
        ∑ v : Fin n, (((off v * (cWeight t (blk v).1 * m - off v) : ℕ) : ℝ) *
          ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) *
          ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) /
          ((cWeight t (blk v).1 : ℝ) ^ 2) + 5 * (t : ℝ) * (m : ℝ)) := by
      calc ((badTriples l).card : ℝ)
          ≤ ∑ v : Fin n, ((leftBad v).card : ℝ) * ((rightBad v).card : ℝ) := by
              exact_mod_cast hbad_le_sum
        _ ≤ _ := Finset.sum_le_sum fun v _ => hper_v v
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_bad
    -- Group the main sum by block `i : Fin (2 * t)`
    have hgroup : ∑ v : Fin n, ((off v * (cWeight t (blk v).1 * m - off v) : ℕ) : ℝ) *
          ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) *
          ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) /
          ((cWeight t (blk v).1 : ℝ) ^ 2) =
        ∑ i ∈ Finset.range (2 * t),
          (∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
          ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
          ((cWeight t i : ℝ) ^ 2) := by
      have hpart : (Finset.univ : Finset (Fin n)) =
          (Finset.range (2 * t)).biUnion (fun i => Finset.univ.filter (fun v : Fin n => (blk v).1 = i)) := by
        ext v; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
        exact ⟨(blk v).1, (blk v).2, rfl⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 * t)) : Set ℕ)
          (fun i => Finset.univ.filter (fun v : Fin n => (blk v).1 = i)) := by
        intro i _ j _ hij
        exact Finset.disjoint_filter.mpr fun v _ hi hj => hij (hi.symm.trans hj)
      conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hconst : ∑ v ∈ Finset.univ.filter (fun v : Fin n => (blk v).1 = i),
          ((off v * (cWeight t (blk v).1 * m - off v) : ℕ) : ℝ) *
          ((cPrev t (blk v).1 + cWeight t (blk v).1 : ℕ) : ℝ) *
          ((cWeight t (blk v).1 + cNext t (blk v).1 : ℕ) : ℝ) /
          ((cWeight t (blk v).1 : ℝ) ^ 2) =
          (∑ v ∈ Finset.univ.filter (fun v : Fin n => (blk v).1 = i),
            ((off v * (cWeight t i * m - off v) : ℕ) : ℝ)) *
          ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
          ((cWeight t i : ℝ) ^ 2) := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hbi : (blk v).1 = i := (Finset.mem_filter.mp hv).2
        rw [hbi]
      rw [hconst]
      congr 3
      refine Finset.sum_bij (fun v _ => off v) ?_ ?_ ?_ ?_
      · intro v hv
        have hbi : (blk v).1 = i := (Finset.mem_filter.mp hv).2
        rw [Finset.mem_range, ← hbi]; exact hoff_lt v
      · intro v₁ hv₁ v₂ hv₂ heq
        have hb1 : (blk v₁).1 = i := (Finset.mem_filter.mp hv₁).2
        have hb2 : (blk v₂).1 = i := (Finset.mem_filter.mp hv₂).2
        have h1 := hblk_le v₁; have h2 := hblk_le v₂
        rw [hb1] at h1; rw [hb2] at h2
        exact Fin.ext (by simp only [off, hb1, hb2] at heq; omega)
      · intro x hx
        rw [Finset.mem_range] at hx
        have hlt_n : bStart i + x < n := by
          have h1 : bStart (i + 1) ≤ bStart (2 * t) := hbStart_mono (by omega)
          rw [hbStart_succ] at h1; rw [hbStart_end] at h1; omega
        let v : Fin n := ⟨bStart i + x, hlt_n⟩
        have hbv : (blk v).1 = i := hblk_unique v i (by simp [v]) (by rw [hbStart_succ]; simp [v]; omega)
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv⟩, by simp [off, v, hbv]⟩
      · intro v _ ; rfl
    rw [hgroup] at hsum_bad
    have h6main : 6 * ∑ i ∈ Finset.range (2 * t),
          (∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
          ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
          ((cWeight t i : ℝ) ^ 2) ≤
        (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      have hterm : ∀ i ∈ Finset.range (2 * t),
          6 * ((∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
            ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
            ((cWeight t i : ℝ) ^ 2)) ≤
          (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ) * (m : ℝ) ^ 3 := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hci_pos : 1 ≤ cWeight t i := cWeight_pos hi
        have hciR : (0 : ℝ) < cWeight t i := by exact_mod_cast hci_pos
        have hsum_le : 6 * ∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ) ≤
            ((cWeight t i * m : ℕ) : ℝ) ^ 3 := by
          exact_mod_cast six_mul_sum_x_sub (cWeight t i * m)
        have hrew : 6 * ((∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
            ((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
            ((cWeight t i : ℝ) ^ 2)) =
            (6 * ∑ x ∈ Finset.range (cWeight t i * m), ((x * (cWeight t i * m - x) : ℕ) : ℝ)) *
            (((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
              ((cWeight t i : ℝ) ^ 2)) := by ring
        rw [hrew]
        have hcoef_nn : (0 : ℝ) ≤ ((cPrev t i + cWeight t i : ℕ) : ℝ) *
            ((cWeight t i + cNext t i : ℕ) : ℝ) / ((cWeight t i : ℝ) ^ 2) := by positivity
        calc _ ≤ ((cWeight t i * m : ℕ) : ℝ) ^ 3 *
              (((cPrev t i + cWeight t i : ℕ) : ℝ) * ((cWeight t i + cNext t i : ℕ) : ℝ) /
                ((cWeight t i : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hsum_le hcoef_nn
          _ = (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ) * (m : ℝ) ^ 3 := by
              push_cast; field_simp
      calc _ ≤ ∑ i ∈ Finset.range (2 * t),
            (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ) * (m : ℝ) ^ 3 :=
          Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range (2 * t),
            (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ)) * (m : ℝ) ^ 3 := by
          rw [Finset.sum_mul]
        _ = (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 := by
          have h := sum_cTriple t
          have hR : (∑ i ∈ Finset.range (2 * t),
              (((cPrev t i + cWeight t i) * cWeight t i * (cWeight t i + cNext t i) : ℕ) : ℝ)) =
              (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 := by exact_mod_cast h
          rw [hR]
    have h6err : 6 * ((n : ℝ) * (5 * (t : ℝ) * (m : ℝ))) ≤
        24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 := by
      have hnR : (n : ℝ) = (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ) := by push_cast [n]; ring
      rw [hnR]
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hfactor : 30 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ≤ 24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 := by
        have hpos : (0 : ℝ) ≤ (t : ℝ) ^ 2 * ((t : ℝ) + 1) := by positivity
        have h2 : (30 : ℝ) ≤ 24 * (t : ℝ) * ((t : ℝ) + 1) := by nlinarith
        nlinarith only [hpos, h2]
      have hm2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    linarith
  -- Finish the asymptotic inequality
  have h6good_nat : 6 * (goodTriples l).ncard + 6 * (badTriples l).card = n * (n - 1) * (n - 2) := by
    rw [← mul_add, good_add_bad, six_mul_card_allTriples]
  have hn2 : 2 ≤ n := by
    have h1 : 2 ≤ t * (t + 1) := by nlinarith
    exact le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  have h6goodR : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) -
      ((t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 3 +
       24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2) ≤
      6 * ((goodTriples l).ncard : ℝ) := by
    have h1 : (6 * (goodTriples l).ncard : ℝ) + (6 * (badTriples l).card : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have hcast : ((n * (n - 1) * (n - 2) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn2]
        push_cast; ring
      rw [← hcast, ← h6good_nat]; push_cast; ring
    linarith
  have hnR : (n : ℝ) = (t : ℝ) * ((t : ℝ) + 1) * (m : ℝ) := by push_cast [n]; ring
  have hn3pos : (0 : ℝ) < (n : ℝ) ^ 3 := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    positivity
  rw [lt_div_iff₀ hn3pos]
  have hmlt : 24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2 < ε * (m : ℝ) := by
    have hdiv : (24 * (t : ℝ) ^ 3 * ((t : ℝ) + 1) ^ 2 + 3 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2) / ε < (m : ℝ) := by
      linarith
    have := (div_lt_iff₀ hε).mp hdiv
    linarith
  have hstep := even_asymp_step t m ht hm3 ε hε hmlt
  rw [← hnR] at hstep
  linarith

private theorem solve_H2 : OMAR1.H2 := by
  intro k hk ε hε
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ht : 1 ≤ t := by omega
    rw [← two_mul]
    exact solve_even t ht ε hε
  · have ht : 1 ≤ t + 1 := by omega
    have heq : 2 * t + 1 = 2 * (t + 1) - 1 := by omega
    rw [heq]
    exact solve_odd (t + 1) ht ε hε

end Arxiv221213719H2

theorem OMAR1.h2_proof : OMAR1.H2 :=
  Arxiv221213719H2.solve_H2



/-!
# The upper bound in Conjecture 13 of Bright, Milans and Porter

Source: https://arxiv.org/abs/2212.13719
Step arxiv-2212.13719.R1.H1, credit @Halldon.

We prove the finite upper bound for arbitrary ordered edge labelings,
without a monotonicity hypothesis. Together with the lower bound in H2
(https://github.com/lefttosolve2/open-math-agents/pull/211425), this gives
the conjectured limit by the existing R1 reduction.

Odd label counts use tournament score majorization at each threshold.
For an even number 2t of labels the two parities need different weights.
The key inequality is PathSum.simplex for pairs of probability vectors.
At each height we distribute the active even coordinates uniformly,
giving half a unit to each end of each gap between consecutive active
indices. A single cut controls the scalar product of these profiles.
We sum that inequality over pairs of vertices and use a midpoint bound
on each interval between consecutive break points. Finally the staircase
inequality for bad triples supplies the probability vectors.
-/

noncomputable section
open Finset
namespace PathSum

def evs (k : ℕ) := (range (k+1)).filter (fun i => i % 2 = 0)
def ods (k : ℕ) := (range (k+1)).filter (fun i => i % 2 = 1)
def wt (t i : ℕ) : ℝ := if i % 2 = 0 then (t : ℝ)+1 else t
def gap (A : Finset ℕ) (i : ℕ) : ℝ :=
  ((if 0 < i ∧ i-1 ∈ A ∧ ∃ v ∈ A, i < v then (1:ℝ) else 0) +
   (if i+1 ∈ A ∧ ∃ u ∈ A, u < i then (1:ℝ) else 0)) / 2
def atom (A : Finset ℕ) (i : ℕ) : ℝ := (if i ∈ A then 1 else 0) / A.card
def hit (O : Finset ℕ) (i : ℕ) : ℝ := if i ∈ O then 1 else 0
def base (A O : Finset ℕ) (i : ℕ) : ℝ := atom A i + hit O i
def prof (t : ℕ) (A O : Finset ℕ) (i : ℕ) : ℝ :=
  base A O i + ((t:ℝ)+1)/t * (gap A i / A.card)
def cutCost (k t : ℕ) (a b : ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑ i ∈ range (k+1), wt t i * (if i ≤ l then a i else b i)
def pen (k t : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (k+1), (w i)^2) -
  ((∑ i ∈ evs k, w i)^2 - ∑ i ∈ evs k, (w i)^2) / t

section

variable {k t : ℕ} {A B : Finset ℕ} {i : ℕ}

lemma gap_nonneg (A : Finset ℕ) (i : ℕ) : 0 ≤ gap A i := by
  unfold gap
  split_ifs <;> norm_num

lemma gap_le_one (A : Finset ℕ) (i : ℕ) : gap A i ≤ 1 := by
  unfold gap
  split_ifs <;> norm_num

private lemma gap_support (h : 0 < gap A i) :
    (∃ u ∈ A, u < i) ∧ (∃ v ∈ A, i < v) := by
  unfold gap at h
  split at h
  · rename_i ht
    exact ⟨⟨i - 1, ht.2.1, by omega⟩, ht.2.2⟩
  split at h
  · rename_i ht
    exact ⟨ht.2, i + 1, ht.1, by omega⟩
  · norm_num at h

private lemma gap_large (h : 1 / 2 < gap A i) : 0 < i ∧ i - 1 ∈ A ∧ i + 1 ∈ A := by
  unfold gap at h
  split_ifs at h <;> first | norm_num at h; done | tauto

private lemma coord_mem {a : ℕ} (ha : A ⊆ evs k) (h : a ∈ A) :
    a ≤ k ∧ a % 2 = 0 := by
  obtain ⟨hm, he⟩ := mem_filter.mp (ha h)
  exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hm), he⟩

lemma gap_zero (ha : A ⊆ evs k) (i : ℕ) (hi : i % 2 = 0) :
    gap A i = 0 := by
  unfold gap
  rw [if_neg, if_neg]
  · norm_num
  · intro h
    have := coord_mem ha h.1
    omega
  · intro h
    have := coord_mem ha h.2.1
    omega

/-- The total weight is exactly the number of consecutive pairs in A. -/
lemma gap_sum (ha : A ⊆ evs k) (hne : A.Nonempty) :
    ∑ i ∈ range (k + 1), gap A i = (A.card : ℝ) - 1 := by
  let l := A.min' hne
  let r := A.max' hne
  have hl : l ∈ A := min'_mem A hne
  have hr : r ∈ A := max'_mem A hne
  have leftEq :
      {i ∈ range (k + 1) | 0 < i ∧ i - 1 ∈ A ∧ ∃ v ∈ A, i < v} =
      (A.erase r).image (· + 1) := by
    ext i
    constructor
    · intro h
      obtain ⟨_, hi, hA, v, hv, hlt⟩ := mem_filter.mp h
      have hvr : v ≤ r := le_max' A _ hv
      exact mem_image.mpr ⟨i - 1, mem_erase.mpr ⟨by omega, hA⟩, by omega⟩
    · intro h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      obtain ⟨hne', hu⟩ := mem_erase.mp hu
      have hur : u ≤ r := le_max' A _ hu
      have heu := coord_mem ha hu
      have her := coord_mem ha hr
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by simpa using hu,
        r, hr, by omega⟩
  have rightEq :
      {i ∈ range (k + 1) | i + 1 ∈ A ∧ ∃ u ∈ A, u < i} =
      (A.erase l).image (· - 1) := by
    ext i
    constructor
    · intro h
      obtain ⟨_, hA, u, hu, hlt⟩ := mem_filter.mp h
      have hlu : l ≤ u := min'_le A _ hu
      exact mem_image.mpr ⟨i + 1, mem_erase.mpr ⟨by omega, hA⟩, by omega⟩
    · intro h
      obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      obtain ⟨hne', hv⟩ := mem_erase.mp hv
      have hlv : l ≤ v := min'_le A _ hv
      have hev := coord_mem ha hv
      have hel := coord_mem ha hl
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        by rwa [Nat.sub_add_cancel (by omega : 1 ≤ v)], l, hl, by omega⟩
  have inj : Set.InjOn (fun i : ℕ => i - 1) (A.erase l) := by
    intro i hi j hj hij
    obtain ⟨hei, hi⟩ := mem_erase.mp hi
    obtain ⟨hej, hj⟩ := mem_erase.mp hj
    have hli : l ≤ i := min'_le A _ hi
    have hlj : l ≤ j := min'_le A _ hj
    dsimp at hij
    omega
  unfold gap
  rw [← sum_div, sum_add_distrib, sum_boole, sum_boole, leftEq, rightEq,
    card_image_of_injective _ (fun i j h => Nat.add_right_cancel h),
    card_image_of_injOn inj, card_erase_of_mem hr, card_erase_of_mem hl,
    Nat.cast_sub (card_pos.mpr hne), Nat.cast_one]
  ring

private lemma gap_charge {C : Finset ℕ} (h1 : C.Nonempty)
    (h2 : 1 / 2 < gap A i → i - 1 ∈ C ∧ i + 1 ∈ C) :
    2 * gap A i ≤ (C.card : ℝ) := by
  by_cases he : 1 / 2 < gap A i
  · obtain ⟨hL, hR⟩ := h2 he
    have ht : 2 ≤ C.card := by
      by_contra! hb
      have := card_le_one_iff.mp (by omega : C.card ≤ 1) hL hR
      omega
    have ht' : (2 : ℝ) ≤ C.card := by exact_mod_cast ht
    linarith [gap_le_one A i]
  · obtain ⟨u, hu⟩ := h1
    have ht : (1 : ℝ) ≤ C.card := by
      exact_mod_cast (card_pos.mpr ⟨u, hu⟩ : 1 ≤ C.card)
    linarith

/-- If both gaps reach i, we can charge their overlap to endpoints
on the paying sides of the cut. -/
private lemma gap_cross (A B : Finset ℕ) (l i : ℕ) :
    2 * (gap A i * gap B i) ≤
      ((A.filter (· ≤ l)).card : ℝ) * gap B i +
      ((B.filter (l < ·)).card : ℝ) * gap A i := by
  have ha := gap_nonneg A i
  have hb := gap_nonneg B i
  rcases ha.eq_or_lt with h | hA
  · rw [← h]
    simp only [mul_zero, zero_mul, add_zero]
    positivity
  rcases hb.eq_or_lt with h | hB
  · rw [← h]
    simp only [mul_zero, zero_add]
    positivity
  obtain ⟨u, hu, hui⟩ := (gap_support hA).1
  obtain ⟨v, hv, hiv⟩ := (gap_support hB).2
  by_cases he : i < l
  · have hx : 2 * gap A i ≤ ((A.filter (· ≤ l)).card : ℝ) := by
      apply gap_charge ⟨u, mem_filter.mpr ⟨hu, by omega⟩⟩
      intro H
      obtain ⟨_, hL, hR⟩ := gap_large H
      exact ⟨mem_filter.mpr ⟨hL, by omega⟩, mem_filter.mpr ⟨hR, by omega⟩⟩
    rw [← mul_assoc]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right hx hb) (by positivity)
  by_cases hf : l + 1 < i
  · have hx : 2 * gap B i ≤ ((B.filter (l < ·)).card : ℝ) := by
      apply gap_charge ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩
      intro H
      obtain ⟨_, hL, hR⟩ := gap_large H
      exact ⟨mem_filter.mpr ⟨hL, by omega⟩, mem_filter.mpr ⟨hR, by omega⟩⟩
    rw [mul_comm (gap A i), ← mul_assoc]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right hx ha)
  have ha1 : gap A i ≤ ((A.filter (· ≤ l)).card : ℝ) := by
    apply (gap_le_one A i).trans
    exact_mod_cast (card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, by omega⟩⟩ :
      1 ≤ (A.filter (· ≤ l)).card)
  have hb1 : gap B i ≤ ((B.filter (l < ·)).card : ℝ) := by
    apply (gap_le_one B i).trans
    exact_mod_cast (card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, by omega⟩⟩ :
      1 ≤ (B.filter (l < ·)).card)
  linarith [mul_le_mul_of_nonneg_right ha1 hb, mul_le_mul_of_nonneg_right hb1 ha]

private lemma gap_total_cross (ht : 2 ≤ t)
    (hA : A ⊆ evs k) (hB : B ⊆ evs k) (hneA : A.Nonempty) (hneB : B.Nonempty) (l : ℕ) :
    ((A ∩ B).card : ℝ) + ((t : ℝ) + 1) / t *
      (∑ i ∈ range (k+1), gap A i * gap B i) ≤
      ((A.filter (· ≤ l)).card : ℝ) * B.card +
      ((B.filter (l < ·)).card : ℝ) * A.card := by
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hscale : ((t : ℝ) + 1) / t ≤ 2 := (div_le_iff₀ (by linarith : (0:ℝ) < t)).mpr (by linarith)
  have hcap : ((A ∩ B).card : ℝ) ≤
      ((A.filter (· ≤ l)).card : ℝ) + (B.filter (l < ·)).card := by
    have hsub : A ∩ B ⊆ A.filter (· ≤ l) ∪ B.filter (l < ·) := by
      intro i hi
      obtain ⟨hia, hib⟩ := mem_inter.mp hi
      rcases le_or_gt i l with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hia, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hib, h⟩)
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hsum := sum_le_sum (s := range (k+1)) fun i _ =>
    (mul_le_mul_of_nonneg_right hscale (mul_nonneg (gap_nonneg A i) (gap_nonneg B i))).trans
      (gap_cross A B l i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, gap_sum hA hneA,
    gap_sum hB hneB] at hsum
  linarith

private lemma cut_split (k t : ℕ) (f g : ℕ → ℝ) (l : ℕ) :
    cutCost k t f g l =
      (∑ i ∈ range (k+1) with i ≤ l, wt t i * f i) +
      (∑ i ∈ range (k+1) with l < i, wt t i * g i) := by
  unfold cutCost
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_or_gt i l with h | h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

private lemma hit_total {S : Finset ℕ} (hA : A ⊆ S) : ∑ i ∈ S, hit A i = A.card := by
  have he : S.filter (· ∈ A) = A := by
    ext i
    exact mem_filter.trans ⟨And.right, fun h => ⟨hA h, h⟩⟩
  simp only [hit, sum_boole, he]

private lemma even_total (t : ℕ) (hA : A ⊆ evs k) (Q : ℕ → Prop) [DecidablePred Q] :
    ∑ i ∈ range (k+1) with Q i, wt t i * base A ∅ i =
      ((t:ℝ)+1) / A.card * (A.filter Q).card := by
  have hsub : A.filter Q ⊆ (range (k+1)).filter Q := by
    intro i hi
    obtain ⟨hi, hq⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp (hA hi)).1, hq⟩
  rw [← hit_total hsub, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hq := (mem_filter.mp hi).2
  by_cases hm : i ∈ A
  · simp [wt, (coord_mem hA hm).2, base, hit, atom, hm, hq, div_eq_mul_inv]
  · simp [base, hit, atom, hm]

private lemma prof_even_pair (ht : 2 ≤ t) (hA : A ⊆ evs k) (hB : B ⊆ evs k)
    (hneA : A.Nonempty) (hneB : B.Nonempty) (l : ℕ) :
    (∑ i ∈ range (k+1), wt t i * prof t A ∅ i * prof t B ∅ i) ≤
      cutCost k t (base A ∅) (base B ∅) l := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ha : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hneA
  have hb : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hneB
  have hint : A ∩ B ⊆ range (k+1) :=
    fun _ hi => (mem_filter.mp (hA (mem_inter.mp hi).1)).1
  let c := ((t:ℝ)+1) / ((A.card:ℝ) * B.card)
  have heq (i : ℕ) : wt t i * prof t A ∅ i * prof t B ∅ i =
      c * (hit (A ∩ B) i + ((t:ℝ)+1) / t * (gap A i * gap B i)) := by
    by_cases h : i % 2 = 0
    · simp only [prof, wt, h, if_true, gap_zero hA i h, gap_zero hB i h,
        base, atom, hit, mem_inter, notMem_empty, if_false, zero_div, mul_zero, add_zero, c]
      by_cases hm : i ∈ A <;> by_cases hn : i ∈ B <;> simp [hm, hn]
      ring
    · have hi : i ∉ A := fun hm => h (coord_mem hA hm).2
      have hj : i ∉ B := fun hm => h (coord_mem hB hm).2
      simp [prof, wt, h, base, hit, atom, hi, hj, c]
      field_simp
  rw [cut_split, even_total t hA, even_total t hB]
  simp_rw [heq]
  rw [← mul_sum, sum_add_distrib, hit_total hint, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (gap_total_cross ht hA hB hneA hneB l)
    (show 0 ≤ c by unfold c; positivity)).trans ?_
  unfold c
  apply le_of_eq
  field_simp

private lemma gap_bound_sub (A C : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hc : C ⊆ evs k) (hne : C.Nonempty)
    (hc1 : C.card ≤ (A.filter Q).card + 1)
    (hcov : ∀ i, Q i → gap A i ≤ gap C i) :
    ∑ i ∈ range (k + 1) with Q i, gap A i ≤ ((A.filter Q).card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ range (k+1) with Q i, gap C i :=
      sum_le_sum fun i hi => hcov i (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ range (k+1), gap C i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset Q _) (fun i _ _ => gap_nonneg C i)
    _ ≤ _ := by
      rw [gap_sum hc hne, sub_le_iff_le_add]
      exact_mod_cast hc1

private lemma gap_mono_of_witness (A C : Finset ℕ) (i : ℕ)
    (h1 : 0 < i → i - 1 ∈ A → (∃ v ∈ A, i < v) →
      i - 1 ∈ C ∧ ∃ v ∈ C, i < v)
    (h2 : i + 1 ∈ A → (∃ u ∈ A, u < i) →
      i + 1 ∈ C ∧ ∃ u ∈ C, u < i) :
    gap A i ≤ gap C i := by
  unfold gap
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply add_le_add
  · split
    · rename_i h
      rw [if_pos ⟨h.1, h1 h.1 h.2.1 h.2.2⟩]
    · split <;> norm_num
  · split
    · rename_i h
      rw [if_pos (h2 h.1 h.2)]
    · split <;> norm_num

private lemma gap_left_bound (hA : A ⊆ evs k) (hne : A.Nonempty) (l : ℕ) :
    ∑ i ∈ range (k + 1) with i ≤ l, gap A i ≤ ((A.filter (· ≤ l)).card : ℝ) := by
  let L := A.filter (· ≤ l)
  let R := A.filter (l < ·)
  by_cases hr : R.Nonempty
  · let r := R.min' hr
    have hrR : r ∈ R := min'_mem R hr
    have hrA := (mem_filter.mp hrR).1
    have hrl : l < r := (mem_filter.mp hrR).2
    apply gap_bound_sub A (insert r L) (· ≤ l)
    · exact insert_subset (hA hrA) (Subset.trans (filter_subset _ _) hA)
    · exact insert_nonempty _ _
    · exact card_insert_le _ _
    intro i hi
    apply gap_mono_of_witness
    · intro _ hu _
      exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨hu, by omega⟩),
        r, mem_insert_self _ _, by omega⟩
    · rintro hv ⟨u, hu, hui⟩
      refine ⟨?_, u, mem_insert_of_mem (mem_filter.mpr ⟨hu, by omega⟩), hui⟩
      rcases le_or_gt (i + 1) l with h | h
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hv, h⟩)
      · have hr' : r ≤ i + 1 := min'_le R _ (mem_filter.mpr ⟨hv, h⟩)
        exact mem_insert.mpr (Or.inl (by omega))
  · apply gap_bound_sub A A (· ≤ l) hA hne _ (fun i _ => le_rfl)
    have hsub : A ⊆ L := by
      intro i hi
      exact mem_filter.mpr ⟨hi, le_of_not_gt fun h => hr ⟨i, mem_filter.mpr ⟨hi, h⟩⟩⟩
    exact (card_le_card hsub).trans (Nat.le_succ _)

private lemma gap_right_bound (hA : A ⊆ evs k) (hne : A.Nonempty) (l : ℕ) :
    ∑ i ∈ range (k + 1) with l < i, gap A i ≤ ((A.filter (l < ·)).card : ℝ) := by
  let L := A.filter (· ≤ l)
  let R := A.filter (l < ·)
  by_cases hl : L.Nonempty
  · let r := L.max' hl
    have hrL : r ∈ L := max'_mem L hl
    have hrA := (mem_filter.mp hrL).1
    have hrl : r ≤ l := (mem_filter.mp hrL).2
    apply gap_bound_sub A (insert r R) (l < ·)
    · exact insert_subset (hA hrA) (Subset.trans (filter_subset _ _) hA)
    · exact insert_nonempty _ _
    · exact card_insert_le _ _
    intro i hi
    apply gap_mono_of_witness
    · rintro _ hu ⟨v, hv, hiv⟩
      refine ⟨?_, v, mem_insert_of_mem (mem_filter.mpr ⟨hv, by omega⟩), hiv⟩
      rcases lt_or_ge l (i - 1) with h | h
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hu, h⟩)
      · have hr' : i - 1 ≤ r := le_max' L _ (mem_filter.mpr ⟨hu, h⟩)
        exact mem_insert.mpr (Or.inl (by omega))
    · intro hv _
      exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨hv, by omega⟩),
        r, mem_insert_self _ _, by omega⟩
  · apply gap_bound_sub A A (l < ·) hA hne _ (fun i _ => le_rfl)
    have hsub : A ⊆ R := by
      intro i hi
      exact mem_filter.mpr ⟨hi, lt_of_not_ge fun h => hl ⟨i, mem_filter.mpr ⟨hi, h⟩⟩⟩
    exact (card_le_card hsub).trans (Nat.le_succ _)

private lemma mixed_bounds {P : Finset ℕ} (ht : 2 ≤ t)
    (hA : A ⊆ evs k) (hP : P ⊆ ods k) (i : ℕ) :
    wt t i * prof t A ∅ i * prof t ∅ P i ≤ ((t:ℝ) + 1) / A.card * gap A i ∧
    wt t i * prof t A ∅ i * prof t ∅ P i ≤ wt t i * base ∅ P i := by
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have ht0 : (0:ℝ) < t := by linarith
  have hg := gap_nonneg A i
  by_cases he : i ∈ P
  · have hi : i % 2 ≠ 0 := by
      have : i % 2 = 1 := (mem_filter.mp (hP he)).2
      omega
    have ha : i ∉ A := fun hm => hi (coord_mem hA hm).2
    have hx : wt t i * prof t A ∅ i * prof t ∅ P i =
        ((t:ℝ)+1) / A.card * gap A i := by
      simp [wt, hi, prof, base, atom, hit, ha, he]
      rw [← mul_assoc, mul_div_cancel₀ _ ht0.ne']
      ring
    rw [hx]
    refine ⟨le_rfl, ?_⟩
    simp only [wt, hi, if_false, base, atom, hit, notMem_empty, zero_div, he, if_true,
      zero_add, mul_one]
    rcases hg.eq_or_lt with h | h
    · rw [← h, mul_zero]
      exact ht0.le
    have h2 : (2:ℝ) ≤ A.card := by
      obtain ⟨⟨u, hu, hui⟩, v, hv, hiv⟩ := gap_support h
      have hcard : 2 ≤ A.card := by
        by_contra! hcard
        have := card_le_one_iff.mp (by omega : A.card ≤ 1) hu hv
        omega
      exact_mod_cast hcard
    refine (mul_le_of_le_one_right (by positivity) (gap_le_one A i)).trans ?_
    apply (div_le_iff₀ (by linarith : (0:ℝ) < A.card)).mpr
    linarith [mul_le_mul_of_nonneg_left h2 ht0.le]
  · simp [prof, base, atom, hit, he]
    positivity

private lemma mixed_even_side {P : Finset ℕ} (ht : 2 ≤ t)
    (hA : A ⊆ evs k) (hP : P ⊆ ods k)
    (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∑ i ∈ range (k + 1) with Q i, gap A i ≤ ((A.filter Q).card : ℝ)) :
    ∑ i ∈ range (k + 1) with Q i, wt t i * prof t A ∅ i * prof t ∅ P i ≤
      ∑ i ∈ range (k + 1) with Q i, wt t i * base A ∅ i := by
  rw [even_total t hA]
  refine (sum_le_sum fun i _ => (mixed_bounds ht hA hP i).1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hQ (by positivity)

private lemma sum_split (f : ℕ → ℝ) (k l : ℕ) :
    ∑ i ∈ range (k+1), f i =
      (∑ i ∈ range (k+1) with i ≤ l, f i) +
      (∑ i ∈ range (k+1) with l < i, f i) := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_or_gt i l with h | h
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mpr h]

lemma prof_le {k t : ℕ} (_hk : k = 2*t) (ht : 2 ≤ t)
    {A B O P : Finset ℕ} (hA : A ⊆ evs k) (hB : B ⊆ evs k)
    (hO : O ⊆ ods k) (hP : P ⊆ ods k)
    (ha : A = ∅ ∨ O = ∅) (hb : B = ∅ ∨ P = ∅)
    (l : ℕ) (_hl : l < k) :
    (∑ i ∈ range (k+1), wt t i * prof t A O i * prof t B P i) ≤
      cutCost k t (base A O) (base B P) l := by
  rcases A.eq_empty_or_nonempty with h | hneA
  · subst A
    rcases B.eq_empty_or_nonempty with h | hneB
    · subst B
      unfold cutCost
      refine sum_le_sum fun i _ => ?_
      have hw : 0 ≤ wt t i := by unfold wt; split <;> positivity
      by_cases h : i ∈ O <;> by_cases g : i ∈ P <;>
        simp [prof, base, atom, hit, h, g] <;> split <;> simp [hw]
    · have := hb.resolve_left hneB.ne_empty
      subst P
      simp_rw [mul_right_comm (wt t _) (prof t ∅ O _) (prof t B ∅ _)]
      rw [cut_split, sum_split _ k l]
      apply add_le_add
      · exact sum_le_sum fun i _ => (mixed_bounds ht hB hO i).2
      · exact mixed_even_side ht hB hO (l < ·) (gap_right_bound hB hneB l)
  · have := ha.resolve_left hneA.ne_empty
    subst O
    rcases B.eq_empty_or_nonempty with h | hneB
    · subst B
      rw [cut_split, sum_split _ k l]
      apply add_le_add
      · exact mixed_even_side ht hA hP (· ≤ l) (gap_left_bound hA hneA l)
      · exact sum_le_sum fun i _ => (mixed_bounds ht hA hP i).2
    · have := hb.resolve_left hneB.ne_empty
      subst P
      exact prof_even_pair ht hA hB hneA hneB l

end

namespace Layers
variable {k t n : ℕ} {w : ℕ → ℝ}

/-- To compare two quantities on a closed interval it suffices to compare
each pair of successive break points, including both endpoints. -/
lemma across (s : Finset ℝ) (f : ℝ → ℝ)
    (hs : ∀ l h, 0 ≤ l → l < h → h ≤ 1 →
      (∀ r ∈ s, r ≤ l ∨ h ≤ r) → f l ≤ f h) : f 0 ≤ f 1 := by
  suffices ∀ l h, 0 ≤ l → l ≤ h → h ≤ 1 → f l ≤ f h from this 0 1 le_rfl zero_le_one le_rfl
  have aux (u : Finset ℝ) : ∀ l h, 0 ≤ l → l ≤ h → h ≤ 1 →
      (∀ r ∈ s, r ≤ l ∨ h ≤ r ∨ r ∈ u) → f l ≤ f h := by
    induction u using Finset.induction_on with
    | empty =>
      intro l h hl hr hh hh'
      rcases hr.eq_or_lt with rfl | hlh
      · exact le_rfl
      · apply hs l h hl hlh hh
        simpa using hh'
    | @insert a u _ ih =>
      intro l h hl hr hh hh'
      by_cases ha : l < a ∧ a < h
      · apply le_trans (b := f a)
        · apply ih l a hl ha.1.le (ha.2.le.trans hh)
          intro r hr'
          rcases hh' r hr' with r'|r'|r'
          · exact Or.inl r'
          · exact Or.inr (Or.inl (ha.2.le.trans r'))
          · rcases mem_insert.mp r' with rfl | h'
            · exact Or.inr (Or.inl le_rfl)
            · exact Or.inr (Or.inr h')
        · apply ih a h (hl.trans ha.1.le) ha.2.le hh
          intro r hr'
          rcases hh' r hr' with r'|r'|r'
          · exact Or.inl (r'.trans ha.1.le)
          · exact Or.inr (Or.inl r')
          · rcases mem_insert.mp r' with rfl | h'
            · exact Or.inl le_rfl
            · exact Or.inr (Or.inr h')
      · apply ih l h hl hr hh
        intro r hr'
        have h1 := hh' r hr'
        rw [mem_insert] at h1
        have hh'' : a ≤ l ∨ h ≤ a := by grind
        grind
  exact fun l h hl hr hh => aux s l h hl hr hh fun _ h => Or.inr (Or.inr h)

/-- Positive parts at height u. -/
def part (w : ℕ → ℝ) (i : ℕ) (u : ℝ) := max (w i - u) 0
def vol (k : ℕ) (w : ℕ → ℝ) (u : ℝ) : ℝ := ∑ i ∈ evs k, part w i u
def mass (k : ℕ) (w : ℕ → ℝ) := ∑ i ∈ evs k, w i

lemma split (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (k+1), f i = ∑ i ∈ evs k, f i + ∑ i ∈ ods k, f i := by
  unfold evs ods
  have e : ((range (k+1)).filter (fun i => i % 2 = 1)) =
      (range (k+1)).filter (fun i => ¬ i % 2 = 0) := by
    ext i
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  rw [e]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

lemma mass_bound (k : ℕ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ range (k+1), w i = 1) :
    0 ≤ mass k w ∧ mass k w ≤ 1 ∧ ∀ i ∈ ods k, mass k w ≤ 1 - w i := by
  rw [split k] at hs
  have : 0 ≤ ∑ i ∈ ods k, w i := sum_nonneg (fun i _ => hw i)
  unfold mass
  refine ⟨sum_nonneg (fun i _ => hw i), by linarith, ?_⟩
  intro i hi
  have hi' := single_le_sum (s := ods k) (f := w) (fun j _ => hw j) hi
  linarith

lemma vol_zero (k : ℕ) (hw : ∀ i, 0 ≤ w i) : vol k w 0 = mass k w := by
  simp [vol, mass, part, fun i => max_eq_left (hw i)]

lemma ev_ne (k : ℕ) : (evs k).Nonempty :=
  ⟨0, by simp [evs]⟩

lemma vol_strict {u v : ℝ} (hu : u < v) (hv : ∃ j ∈ evs k, v ≤ w j) :
    vol k w v < vol k w u := by
  unfold vol
  apply sum_lt_sum
  · intro i _
    exact max_le_max (by linarith : w i - v ≤ w i - u) le_rfl
  · obtain ⟨j,hj,hvj⟩ := hv
    refine ⟨j, hj, ?_⟩
    unfold part
    rw [max_eq_left (by linarith : 0 ≤ w j - v),
        max_eq_left (by linarith : 0 ≤ w j - u)]
    linarith

def IsLevel (k : ℕ) (w : ℕ → ℝ) (r u : ℝ) : Prop :=
  0 ≤ u ∧ (∃ j ∈ evs k, u ≤ w j) ∧ vol k w u = min r (mass k w)

lemma level_exists (k : ℕ) (hw : ∀ i, 0 ≤ w i) (r : ℝ) (hr : 0 ≤ r) :
    ∃ u, IsLevel k w r u := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image (evs k) w (ev_ne k)
  have hzero : vol k w (w j) = 0 := by
    apply sum_eq_zero
    intro i hi
    exact max_eq_right (sub_nonpos.mpr (hmax i hi))
  have hc : Continuous (vol k w) := by
    unfold vol part
    fun_prop
  have hb : min r (mass k w) ∈ Set.Icc (vol k w (w j)) (vol k w 0) := by
    rw [hzero,vol_zero _ hw]
    exact ⟨le_min hr (sum_nonneg fun i _ => hw i), min_le_right _ _⟩
  obtain ⟨u,⟨hu,hu'⟩,he⟩ := intermediate_value_Icc' (hw j) hc.continuousOn hb
  exact ⟨u,hu,⟨j,hj,hu'⟩,he⟩

/-- Reduction to finitely many break points. -/
def corners (k : ℕ) (w : ℕ → ℝ) : Finset ℝ :=
  insert (mass k w) (((evs k).image (fun i => vol k w (w i))) ∪
    ((ods k).image (fun i => 1 - w i)))

def layer (k : ℕ) (w : ℕ → ℝ) (l v : ℝ) :=
  (evs k).filter (fun i => l < mass k w ∧ v < w i)

def above (k : ℕ) (w : ℕ → ℝ) (h : ℝ) :=
  (ods k).filter (fun i => 1 - w i < h)

def curve (w : ℕ → ℝ) (r u : ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then part w i u else max (r - (1 - w i)) 0

variable {l h u v : ℝ}

def Free (k : ℕ) (w : ℕ → ℝ) (l h : ℝ) :=
  ∀ r ∈ corners k w, r ≤ l ∨ h ≤ r

lemma slice_free (hx : Free k w l h) : mass k w ≤ l ∨ h ≤ mass k w :=
  hx _ (mem_insert_self _ _)

lemma lev_top (hw : ∀ i, 0 ≤ w i) (hr : mass k w ≤ l)
    (hu : IsLevel k w l u) : u = 0 := by
  have he := hu.2.2.trans (min_eq_right hr)
  rcases hu.1.eq_or_lt with e|e
  · exact e.symm
  · have hh := vol_strict e hu.2.1
    rw [vol_zero _ hw, he] at hh
    exact (lt_irrefl _ hh).elim

lemma slab (hx : Free k w l h) (hlh : l < h)
    (hu : IsLevel k w l u) (hv : IsLevel k w h v) (hl : l < mass k w) :
    h ≤ mass k w ∧ v < u ∧ ∀ i ∈ evs k, w i ≤ v ∨ u ≤ w i := by
  have hh := (slice_free hx).resolve_left (not_le.mpr hl)
  have he := hu.2.2.trans (min_eq_left hl.le)
  have hf := hv.2.2.trans (min_eq_left hh)
  have vu : v < u := by
    by_contra! huv
    rcases huv.eq_or_lt with rfl|hlt
    · linarith
    · have := vol_strict hlt hv.2.1
      linarith
  refine ⟨hh,vu,?_⟩
  intro i hi
  by_contra! hnot
  have hcorner : vol k w (w i) ∈ corners k w :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hi))
  have hv' := vol_strict (w:=w) (k:=k) hnot.1 ⟨i,hi,le_rfl⟩
  have hu' := vol_strict hnot.2 hu.2.1
  rcases hx _ hcorner with h'|h' <;> linarith

lemma layer_sub (k : ℕ) (w : ℕ → ℝ) (l v : ℝ) : layer k w l v ⊆ evs k :=
  filter_subset _ _
lemma above_sub (k : ℕ) (w : ℕ → ℝ) (h : ℝ) : above k w h ⊆ ods k :=
  filter_subset _ _

lemma lay_dis (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ range (k+1), w i = 1)
    (hx : Free k w l h) (v : ℝ) : layer k w l v = ∅ ∨ above k w h = ∅ := by
  rcases slice_free hx with hm|hm
  · left; simp [layer,not_lt.mpr hm]
  · right; apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    exact he.not_ge (hm.trans ((mass_bound k hw hs).2.2 i hi'))

lemma part_change (hx : Free k w l h) (hlh : l < h)
    (hu : IsLevel k w l u) (hv : IsLevel k w h v) (hl : l < mass k w) (i : ℕ) (hi : i ∈ evs k) :
    part w i v - part w i u = if i ∈ layer k w l v then u-v else 0 := by
  obtain ⟨_,hv',hh⟩ := slab hx hlh hu hv hl
  rcases hh i hi with hb|hb
  · simp [part,layer,not_lt.mpr hb,max_eq_right (sub_nonpos.mpr hb),
      max_eq_right (sub_nonpos.mpr (hb.trans hv'.le))]
  · have hi' := hv'.trans_le hb
    simp [part,layer,hi,hl,hi',max_eq_left (sub_nonneg.mpr hb),
      max_eq_left (sub_nonneg.mpr hi'.le)]

lemma amount (hx : Free k w l h) (hlh : l < h)
    (hu : IsLevel k w l u) (hv : IsLevel k w h v) (hl : l < mass k w) :
    (layer k w l v).Nonempty ∧ h-l=((layer k w l v).card:ℝ)*(u-v) := by
  have hm := (slab hx hlh hu hv hl).1
  have eq : h-l=((layer k w l v).card:ℝ)*(u-v) := by
    nth_rw 1 [← hv.2.2.trans (min_eq_left hm), ← hu.2.2.trans (min_eq_left hl.le)]
    unfold vol
    rw [← sum_sub_distrib]
    simp_rw [sum_congr rfl (part_change hx hlh hu hv hl)]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (layer_sub k w l v)]
    simp [mul_sub]
  refine ⟨?_,eq⟩
  by_contra hn
  have he := not_nonempty_iff_eq_empty.mp hn
  rw [he] at eq
  simp at eq
  linarith

lemma corner_odd (hx : Free k w l h) (i : ℕ) (hi : i ∈ ods k) :
    1 - w i ≤ l ∨ h ≤ 1 - w i :=
  hx _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hi)))

lemma even_mem (k i : ℕ) (hi : i ∈ range (k+1)) (he : i % 2 = 0) :
    i ∈ evs k := mem_filter.mpr ⟨hi,he⟩
lemma odd_mem (k i : ℕ) (hi : i ∈ range (k+1)) (he : ¬ i % 2 = 0) :
    i ∈ ods k := mem_filter.mpr ⟨hi,by omega⟩

lemma curve_delta (hw : ∀ i, 0 ≤ w i) (hx : Free k w l h) (hlh : l < h)
    (hu : IsLevel k w l u) (hv : IsLevel k w h v)
    (i : ℕ) (hi : i ∈ range (k+1)) :
    curve w h v i - curve w l u i =
      (h-l) * base (layer k w l v) (above k w h) i := by
  by_cases he : i % 2 = 0
  · have hi' := even_mem k i hi he
    have hno : i ∉ above k w h := by
      simp [above,ods,he]
    simp only [curve, if_pos he, base, hit, if_neg hno, add_zero, atom]
    rcases le_or_gt (mass k w) l with hm|hm
    · have huv : u = v := (lev_top hw hm hu).trans (lev_top hw (hm.trans hlh.le) hv).symm
      simp [huv,layer,not_lt.mpr hm]
    · obtain ⟨hA, eq⟩ := amount hx hlh hu hv hm
      have hp : ((layer k w l v).card:ℝ) ≠ 0 := by
        exact_mod_cast (card_pos.mpr hA).ne'
      rw [part_change hx hlh hu hv hm i hi',eq]
      split_ifs
      · field_simp
      · simp
  · have hi' := odd_mem k i hi he
    have hno : i ∉ layer k w l v := by simp [layer,evs,he]
    simp only [curve, if_neg he, base, atom, if_neg hno, zero_div, zero_add, hit,
      above, mem_filter, hi', true_and]
    rcases corner_odd hx i hi' with hb|hb
    · rw [if_pos (hb.trans_lt hlh),max_eq_left (sub_nonneg.mpr (hb.trans hlh.le)),
        max_eq_left (sub_nonneg.mpr hb)]
      ring
    · simp [not_lt.mpr hb,max_eq_right (sub_nonpos.mpr hb),
        max_eq_right (sub_nonpos.mpr (hlh.le.trans hb))]

lemma curve_ends (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ range (k+1), w i = 1)
    (hu : IsLevel k w 0 u) (hv : IsLevel k w 1 v)
    (i : ℕ) (hi : i ∈ range (k+1)) :
    curve w 1 v i = w i ∧ curve w 0 u i = 0 := by
  have hm := mass_bound k hw hs
  have h0 := lev_top hw hm.2.1 hv
  by_cases he : i % 2 = 0
  · have hle : part w i u ≤ vol k w u :=
      single_le_sum (f:=fun j => part w j u) (fun _ _ => le_max_right _ _)
        (even_mem k i hi he)
    rw [hu.2.2,min_eq_left hm.1] at hle
    exact ⟨by simp [curve,he,h0,part,max_eq_left (hw i)],
      by rw [curve,if_pos he]; exact le_antisymm hle (le_max_right _ _)⟩
  · have hb := hm.1.trans (hm.2.2 i (odd_mem k i hi he))
    simp only [curve,if_neg he, sub_sub_cancel,max_eq_left (hw i)]
    exact ⟨trivial,max_eq_right (sub_nonpos.mpr hb)⟩

/-- The sum of the squares of even parts has derivative 2r divided by
the number of active coordinates on every open interval of the partition. -/
def energy (k : ℕ) (w : ℕ → ℝ) (u : ℝ) := ∑ i ∈ evs k, (part w i u)^2

lemma energy_change (hx : Free k w l h) (hlh : l < h)
    (hu : IsLevel k w l u) (hv : IsLevel k w h v) (hl : l < mass k w) :
    energy k w v - energy k w u = (u-v)*(h+l) := by
  have hm := (slab hx hlh hu hv hl).1
  have e : h+l = vol k w v + vol k w u := by
    rw [hv.2.2,hu.2.2,min_eq_left hm,min_eq_left hl.le]
  unfold energy
  rw [e,vol,vol,←sum_sub_distrib,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sq_sub_sq,part_change hx hlh hu hv hl i hi]
  split_ifs with hi'
  · exact mul_comm _ _
  · have hb : w i ≤ v := le_of_not_gt (fun h => hi' (mem_filter.mpr ⟨hi,hl,h⟩))
    have hb' := hb.trans (slab hx hlh hu hv hl).2.1.le
    simp [part,max_eq_right (sub_nonpos.mpr hb),max_eq_right (sub_nonpos.mpr hb')]

def shape (r : ℝ) (i : ℕ) : ℝ := if i % 2 = 0 then 1-r else r
def scalar (k : ℕ) (r : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (k+1), shape r i * f i

lemma scalar_parts {A O : Finset ℕ} (hA : A ⊆ evs k) (hO : O ⊆ ods k)
    (t : ℕ) (r : ℝ) :
    scalar k r (prof t A O) =
    (1-r) * ((A.card:ℝ)/A.card) +
    ((t:ℝ)+1)/t * r * ((∑ i ∈ range (k+1), gap A i) / A.card) +
    r * (O.card:ℝ) := by
  have e (i : ℕ) : shape r i * prof t A O i =
      (1-r)*atom A i + ((t:ℝ)+1)/t * r * (gap A i / A.card) +
      r * hit O i := by
    by_cases he : i%2=0
    · have ho : i ∉ O := by
        intro hi
        have hh := (mem_filter.mp (hO hi)).2
        omega
      simp [shape,he,prof,base,hit,ho,gap_zero hA i he]
    · have ha : i ∉ A := fun hi => he (mem_filter.mp (hA hi)).2
      simp [shape,he,prof,base,atom,ha]
      ring
  have eA : (∑ i ∈ range (k+1), atom A i) = (A.card:ℝ)/A.card := by
    unfold atom
    rw [←sum_div, ←sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (hA.trans (filter_subset _ _))]
    simp
  have eO : (∑ i ∈ range (k+1), hit O i) = (O.card:ℝ) := by
    unfold hit
    rw [←sum_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (hO.trans (filter_subset _ _))]
    simp
  unfold scalar
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    eA,eO,←sum_div]

def oddPot (k : ℕ) (w : ℕ → ℝ) (r : ℝ) :=
  ∑ i ∈ ods k, max (r^2-(1-w i)^2) 0
def evenPot (k t : ℕ) (w : ℕ → ℝ) (r u : ℝ) :=
  2 * min r (mass k w) - (min r (mass k w))^2 +
    ((t:ℝ)+1)/t * ((min r (mass k w))^2 - energy k w u)
def value (k t : ℕ) (w : ℕ → ℝ) (r u : ℝ) :=
  evenPot k t w r u + oddPot k w r

lemma odd_delta (hx : Free k w l h) (hlh : l < h) (hl : 0 ≤ l)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ range (k+1), w i = 1) :
    oddPot k w h - oddPot k w l = ((above k w h).card:ℝ)*(h^2-l^2) := by
  have hm := mass_bound k hw hs
  unfold oddPot
  rw [←sum_sub_distrib, ←nsmul_eq_mul, ←sum_const]
  unfold above
  rw [sum_filter]
  apply sum_congr rfl
  intro i hi
  have hb := hm.1.trans (hm.2.2 i hi)
  rcases corner_odd hx i hi with he|he
  · have hle := pow_le_pow_left₀ hb he 2
    have hhe := pow_le_pow_left₀ hb (he.trans hlh.le) 2
    rw [if_pos (he.trans_lt hlh),max_eq_left (sub_nonneg.mpr hhe),
        max_eq_left (sub_nonneg.mpr hle)]
    ring
  · have hhe := pow_le_pow_left₀ (hl.trans hlh.le) he 2
    have hle := pow_le_pow_left₀ hl (hlh.le.trans he) 2
    rw [if_neg he.not_gt,max_eq_right (sub_nonpos.mpr hhe),max_eq_right (sub_nonpos.mpr hle)]
    simp

lemma step_value (hx : Free k w l h) (hlh : l < h) (hl : 0 ≤ l)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ range (k+1), w i = 1)
    (hu : IsLevel k w l u) (hv : IsLevel k w h v) (t : ℕ) :
    value k t w h v - value k t w l u =
      2 * (h-l) * scalar k ((l+h)/2) (prof t (layer k w l v) (above k w h)) := by
  have hA := layer_sub k w l v
  have hO := above_sub k w h
  unfold value evenPot
  rw [add_sub_add_comm,odd_delta hx hlh hl hw hs,scalar_parts hA hO]
  rcases le_or_gt (mass k w) l with hm|hm
  · have he : layer k w l v = ∅ := by simp [layer,not_lt.mpr hm]
    rw [min_eq_right hm, min_eq_right (hm.trans hlh.le), he, lev_top hw hm hu,
      lev_top hw (hm.trans hlh.le) hv, card_empty, Nat.cast_zero, div_zero, div_zero]
    ring
  · have hh := (slab hx hlh hu hv hm).1
    obtain ⟨hne,eq⟩ := amount hx hlh hu hv hm
    have hn : ((layer k w l v).card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
    have heq := energy_change hx hlh hu hv hm
    have ed : u-v = (h-l) / (layer k w l v).card :=
      (eq_div_iff hn).mpr (by rw [mul_comm,←eq])
    rw [min_eq_left hm.le,min_eq_left hh, gap_sum hA hne, div_self hn,
      show energy k w v = energy k w u + (h-l) / (layer k w l v).card * (h+l)
       from by rw [← ed,← heq]; ring]
    field_simp
    ring

lemma value_ends (ht : 2 ≤ t) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ range (k+1), w i = 1)
    (hu : IsLevel k w 0 u) (hv : IsLevel k w 1 v) :
    value k t w 1 v = 2 - pen k t w ∧ value k t w 0 u = 0 := by
  have hm := mass_bound k hw hs
  have h1 : oddPot k w 1 = 2 * (∑ i ∈ ods k, w i) - ∑ i ∈ ods k, (w i)^2 := by
    unfold oddPot
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hb := hm.1.trans (hm.2.2 i hi)
    have hle := pow_le_pow_left₀ hb (by linarith [hw i] : 1-w i ≤ 1) 2
    rw [max_eq_left (sub_nonneg.mpr hle)]
    ring
  have h0 : oddPot k w 0 = 0 := by
    apply sum_eq_zero
    intro i _
    exact max_eq_right (by nlinarith [sq_nonneg (1-w i)])
  have hei : energy k w v = ∑ i ∈ evs k, (w i)^2 := by
    simp [lev_top hw hm.2.1 hv,energy,part,fun i => max_eq_left (hw i)]
  have hez : energy k w u = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨hr,he⟩ := mem_filter.mp hi
    have hh := (curve_ends hw hs hu hv i hr).2
    rw [curve,if_pos he] at hh
    simp [hh]
  unfold value evenPot
  rw [min_eq_right hm.2.1, min_eq_left hm.1,h0,h1,hei,hez]
  constructor
  · rw [split k w] at hs
    unfold pen mass
    rw [split k (fun i => (w i)^2)]
    have hts : (t:ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    field_simp
    linear_combination 2*(t:ℝ)*hs
  · ring

/-- The two sets of thresholds have total reciprocal weight one each. -/
lemma parity_sum (t : ℕ) (f g : ℝ) :
    (∑ i ∈ range (2*t+1), if i%2=0 then f else g) = ((t:ℝ)+1)*f + t*g := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2*(t+1)+1 = 2*t+1+1+1 by omega, sum_range_succ,sum_range_succ,ih,
      if_neg (by omega : ¬(2*t+1)%2=0),if_pos (by omega : (2*t+1+1)%2=0)]
    push_cast
    ring

lemma weighted_sum (hk : k = 2*t) (ht : 2 ≤ t) (r : ℝ) :
    (∑ i ∈ range (k+1), (shape r i)^2 / wt t i) = (1-r)^2 + r^2 := by
  subst k
  have hts : (t:ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  calc
    _ = ∑ i ∈ range (2*t+1), if i%2=0 then (1-r)^2 / ((t:ℝ)+1) else r^2 / (t:ℝ) := by
      apply sum_congr rfl
      intro i _
      unfold shape wt
      split_ifs <;> rfl
    _ = _ := by rw [parity_sum]; field_simp

def cube (r : ℝ) := r-r^2+2*r^3/3

lemma cube_bound (hlh : l < h) :
    (h-l)*((1-(l+h)/2)^2+((l+h)/2)^2) ≤ cube h - cube l := by
  unfold cube
  linarith only [pow_nonneg (sub_nonneg.mpr hlh.le) 3]

def dot (k t : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (k+1), wt t i * f i * g i

lemma dot_comm (k t : ℕ) (f g : ℕ → ℝ) : dot k t f g = dot k t g f := by
  apply sum_congr rfl
  intro i _
  ring

lemma dot_sum (k t : ℕ) (F : Fin n → ℕ → ℝ) :
    (∑ u, ∑ v, dot k t (F u) (F v)) =
      ∑ i ∈ range (k+1), wt t i * (∑ u, F u i)^2 := by
  unfold dot
  conv_lhs =>
    enter [2,u]
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [←mul_sum]
  rw [sq,←mul_assoc,←sum_mul,←mul_sum]

lemma numeric (m y z d : ℝ) (hm : 0 < m) :
    2*d*y*z ≤ m*z^2 + d^2 * (y^2/m) := by
  field_simp
  nlinarith only [sq_nonneg (m*z-d*y)]

lemma cauchy (hk : k = 2*t) (ht : 2 ≤ t) (F : Fin n → ℕ → ℝ) (r : ℝ) :
    2 * (n:ℝ) * (∑ v, scalar k r (F v)) ≤
      (∑ u, ∑ v, dot k t (F u) (F v)) + n^2 * ((1-r)^2+r^2) := by
  unfold scalar
  rw [dot_sum,←weighted_sum hk ht, sum_comm,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_sum,←mul_assoc]
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  exact numeric _ _ _ _ (by unfold wt; split_ifs <;> positivity)

lemma cost_delta (k t : ℕ) {a b a' b' y z : ℕ → ℝ} {d : ℝ}
    (ha : ∀ i ∈ range (k+1), a' i - a i = d * y i)
    (hb : ∀ i ∈ range (k+1), b' i - b i = d * z i) (l : ℕ) :
    cutCost k t a' b' l - cutCost k t a b l = d * cutCost k t y z l := by
  unfold cutCost
  rw [←sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [←mul_sub]
  split_ifs
  · rw [ha i hi]; ring
  · rw [hb i hi]; ring

def measureCost (k t : ℕ) (a b : ℕ → ℝ) (p : Bool × ℕ) : ℝ :=
  if p.1 then cutCost k t a b p.2 else cutCost k t b a p.2

lemma pair_change (hk : k = 2*t) (ht : 2 ≤ t)
    {w' : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ range (k+1), w i = 1)
    (hw' : ∀ i, 0 ≤ w' i) (hs' : ∑ i ∈ range (k+1), w' i = 1)
    (hx : Free k w l h) (hx' : Free k w' l h) (hlh : l < h)
    (hu : IsLevel k w l u) (hv : IsLevel k w h v)
    {u' v' : ℝ} (hu' : IsLevel k w' l u') (hv' : IsLevel k w' h v')
    (p : Bool × ℕ) (hp : p.2 < k) :
    (h-l) * dot k t (prof t (layer k w l v) (above k w h))
      (prof t (layer k w' l v') (above k w' h)) ≤
    measureCost k t (curve w h v) (curve w' h v') p -
      measureCost k t (curve w l u) (curve w' l u') p := by
  have hW := curve_delta hw hx hlh hu hv
  have hW' := curve_delta hw' hx' hlh hu' hv'
  have hA := layer_sub k w l v
  have hA' := layer_sub k w' l v'
  have hO := above_sub k w h
  have hO' := above_sub k w' h
  have hn := lay_dis hw hs hx v
  have hn' := lay_dis hw' hs' hx' v'
  unfold measureCost
  split_ifs
  · rw [cost_delta k t hW hW' p.2]
    exact mul_le_mul_of_nonneg_left (prof_le hk ht hA hA' hO hO' hn hn' _ hp)
      (sub_nonneg.mpr hlh.le)
  · rw [cost_delta k t hW' hW p.2,dot_comm]
    exact mul_le_mul_of_nonneg_left (prof_le hk ht hA' hA hO' hO hn' hn _ hp)
      (sub_nonneg.mpr hlh.le)

/-- Summing the layer inequality and integrating a quadratic by its
antiderivative, with midpoint underestimation on each piece. -/
def total (k t : ℕ) (W : Fin n → ℕ → ℝ) (p : Fin n → Fin n → Bool × ℕ)
    (r : ℝ) (U : Fin n → ℝ) :=
  (∑ i, ∑ j, measureCost k t (curve (W i) r (U i)) (curve (W j) r (U j)) (p i j)) +
  (n:ℝ)^2 * cube r - n * ∑ i, value k t (W i) r (U i)

lemma total_step (hk : k = 2*t) (ht : 2 ≤ t)
    (W : Fin n → ℕ → ℝ) (hw : ∀ v i, 0 ≤ W v i)
    (hs : ∀ v, ∑ i ∈ range (k+1), W v i = 1)
    (p : Fin n → Fin n → Bool × ℕ) (hp : ∀ i j, (p i j).2 < k)
    (hlh : l < h) (hl : 0 ≤ l) (hx : ∀ i, Free k (W i) l h)
    (U V : Fin n → ℝ)
    (hu : ∀ i, IsLevel k (W i) l (U i)) (hv : ∀ i, IsLevel k (W i) h (V i)) :
    total k t W p l U ≤ total k t W p h V := by
  let F (i : Fin n) := prof t (layer k (W i) l (V i)) (above k (W i) h)
  let r := (l+h)/2
  have h1 : (h-l) * (∑ i, ∑ j, dot k t (F i) (F j)) ≤
      (∑ i, ∑ j, measureCost k t (curve (W i) h (V i)) (curve (W j) h (V j)) (p i j)) -
      (∑ i, ∑ j, measureCost k t (curve (W i) l (U i)) (curve (W j) l (U j)) (p i j)) := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro j _
    exact pair_change hk ht (hw i) (hs i) (hw j) (hs j) (hx i) (hx j) hlh
      (hu i) (hv i) (hu j) (hv j) _ (hp i j)
  have h2 : (∑ i, value k t (W i) h (V i)) - (∑ i, value k t (W i) l (U i)) =
      2*(h-l)*(∑ i, scalar k r (F i)) := by
    rw [←sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    exact step_value (hx i) hlh hl (hw i) (hs i) (hu i) (hv i) t
  have h3 := mul_le_mul_of_nonneg_left (cauchy hk ht F r) (sub_nonneg.mpr hlh.le)
  have h4 : (n:ℝ)^2*((h-l)*((1-r)^2+r^2)) ≤ n^2*(cube h-cube l) :=
    mul_le_mul_of_nonneg_left (cube_bound hlh) (sq_nonneg _)
  unfold total
  linarith only [h1,congrArg (fun x => (n:ℝ) * x) h2,h3,h4]

lemma whole (hk : k = 2*t) (ht : 2 ≤ t)
    (W : Fin n → ℕ → ℝ) (hw : ∀ v i, 0 ≤ W v i)
    (hs : ∀ v, ∑ i ∈ range (k+1), W v i = 1)
    (p : Fin n → Fin n → Bool × ℕ) (hp : ∀ i j, (p i j).2 < k) :
    (4:ℝ)/3*n^2 ≤ (∑ i, ∑ j, measureCost k t (W i) (W j) (p i j)) +
      n * ∑ v, pen k t (W v) := by
  have ex (r : ℝ) (i : Fin n) : ∃ u, 0 ≤ r → IsLevel k (W i) r u := by
    by_cases h : 0 ≤ r
    · obtain ⟨u,hu⟩ := level_exists k (hw i) r h
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun hr => (h hr).elim⟩
  choose U hU using ex
  have h : total k t W p 0 (U 0) ≤ total k t W p 1 (U 1) := by
    apply across (univ.biUnion (fun i => corners k (W i))) (fun r => total k t W p r (U r))
    intro l h hl hlh _ hx
    exact total_step hk ht W hw hs p hp hlh hl
      (fun i z hz => hx _ (mem_biUnion.mpr ⟨i,mem_univ i,hz⟩))
      _ _ (fun i => hU l i hl) (fun i => hU h i (hl.trans hlh.le))
  have h0 (i : Fin n) := hU 0 i le_rfl
  have h1 (i : Fin n) := hU 1 i zero_le_one
  have he (i : Fin n) := value_ends ht (hw i) (hs i) (h0 i) (h1 i)
  have hc (i : Fin n) (j : ℕ) (hj : j ∈ range (k+1)) :=
    curve_ends (hw i) (hs i) (h0 i) (h1 i) j hj
  have co (i j : Fin n) :
      measureCost k t (curve (W i) 1 (U 1 i)) (curve (W j) 1 (U 1 j)) (p i j) =
        measureCost k t (W i) (W j) (p i j) := by
    unfold measureCost cutCost
    split_ifs <;> apply sum_congr rfl <;> intro z hz <;>
      rw [(hc i z hz).1,(hc j z hz).1]
  have cz (i j : Fin n) :
      measureCost k t (curve (W i) 0 (U 0 i)) (curve (W j) 0 (U 0 j)) (p i j) = 0 := by
    unfold measureCost cutCost
    split_ifs <;> apply sum_eq_zero <;> intro z hz <;>
      simp [(hc i z hz).2,(hc j z hz).2]
  unfold total at h
  simp only [cz,co,fun i => (he i).1,fun i => (he i).2,sum_const_zero,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cube] at h
  linarith only [h]

end Layers

open Layers in
/-- A sharp bound for the minimum cost of one cut between two vectors. -/
theorem simplex {k n t : ℕ} (hk : k = 2*t) (ht : 2 ≤ t) (_hn : 0 < n)
    (W : Fin n → ℕ → ℝ) (hw : ∀ v i, 0 ≤ W v i)
    (hs : ∀ v, ∑ i ∈ range (k+1), W v i = 1) (D : Fin n → Fin n → ℝ)
    (hd : ∀ u v, ∃ l < k, cutCost k t (W u) (W v) l ≤ D u v ∨
                          cutCost k t (W v) (W u) l ≤ D u v) :
    (4:ℝ)/3*n^2 ≤ (∑ u, ∑ v, D u v) + n * ∑ v, pen k t (W v) := by
  have ex (i j : Fin n) : ∃ p : Bool × ℕ,
      p.2 < k ∧ measureCost k t (W i) (W j) p ≤ D i j := by
    obtain ⟨l,hl,h|h⟩ := hd i j
    · exact ⟨(true,l),hl,by simpa [measureCost]⟩
    · exact ⟨(false,l),hl,by simpa [measureCost]⟩
  choose p hp hq using ex
  exact (whole hk ht W hw hs p hp).trans
    (add_le_add_left (sum_le_sum (fun i _ => sum_le_sum fun j _ => hq i j)) _)

end PathSum

open OMA.S_arxiv_2212_13719
namespace Ordered

/- Each label threshold gives a tournament. Its scores control the total
   cost of the corners of the monotone paths used below. -/
open Classical in
def score {n : ℕ} (T : Fin n → Fin n → Prop) (v : Fin n) : ℝ :=
  ∑ u, if T u v then (1 : ℝ) else 0

def prec {n : ℕ} (s : Fin n → ℝ) (u v : Fin n) : Prop :=
  s u < s v ∨ (s u = s v ∧ u < v)

open Classical in
def posn {n : ℕ} (s : Fin n → ℝ) (v : Fin n) : Fin n :=
  ⟨(univ.filter (prec s · v)).card, by
    conv_rhs => rw [← Fintype.card_fin n, ← card_univ]
    exact card_lt_card ⟨filter_subset _ _, fun h => by
      have hv := (mem_filter.mp (h (mem_univ v))).2
      simp [prec] at hv⟩⟩

lemma posn_lt {n : ℕ} (s : Fin n → ℝ) {u v : Fin n} (h : prec s u v) :
    posn s u < posn s v := by
  classical
  apply Fin.mk_lt_mk.mpr
  apply card_lt_card
  constructor
  · intro i hi
    have ha := (mem_filter.mp hi).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    unfold prec at ha h ⊢
    rcases ha with ha|⟨ha,hiu⟩ <;> rcases h with h|⟨h,huv⟩
    · exact Or.inl (ha.trans h)
    · exact Or.inl (ha.trans_eq h)
    · exact Or.inl (ha.trans_lt h)
    · exact Or.inr ⟨ha.trans h, hiu.trans huv⟩
  · intro e
    have hu := (mem_filter.mp (e (mem_filter.mpr ⟨mem_univ u, h⟩))).2
    simp [prec] at hu

lemma posn_bij {n : ℕ} (s : Fin n → ℝ) : Function.Bijective (posn s) := by
  apply Finite.injective_iff_bijective.mp
  intro u v he
  rcases lt_trichotomy (s u) (s v) with h|h|h
  · exact False.elim ((posn_lt s (Or.inl h)).ne he)
  · rcases lt_trichotomy u v with hu|hu|hu
    · exact False.elim ((posn_lt s (Or.inr ⟨h,hu⟩)).ne he)
    · exact hu
    · exact False.elim ((posn_lt s (Or.inr ⟨h.symm,hu⟩)).ne he.symm)
  · exact False.elim ((posn_lt s (Or.inl h)).ne he.symm)

lemma posn_eq_score {n : ℕ} (s : Fin n → ℝ) (v : Fin n) :
    ((posn s v).val : ℝ) = score (prec s) v := by
  classical
  unfold posn score
  simp

lemma min_cost_aux {n : ℕ} (T : Fin n → Fin n → Prop) (w : Fin n → ℝ)
    (u v : Fin n) [Decidable (T u v)] [Decidable (T v u)]
    (ht : T u v ↔ ¬ T v u) :
    min (w u) (w v) ≤
      (if T u v then w v else 0) + (if T v u then w u else 0) := by
  by_cases h : T u v
  · rw [if_pos h, if_neg (ht.mp h), add_zero]
    exact min_le_right _ _
  · rw [if_neg h, if_pos (by tauto), zero_add]
    exact min_le_left _ _

lemma min_cost {n : ℕ} (T : Fin n → Fin n → Prop) (s w : Fin n → ℝ)
    (ht : ∀ u v, u ≠ v → (T u v ↔ ¬ T v u))
    (hs : ∀ u v, s u ≤ s v → w v ≤ w u) (hw : ∀ v, 0 ≤ w v) :
    ∑ v, w v * score (prec s) v ≤ ∑ v, w v * score T v := by
  classical
  let C (R : Fin n → Fin n → Prop) (u v : Fin n) := if R u v then w v else 0
  have pair (u v : Fin n) : C (prec s) u v + C (prec s) v u ≤ C T u v + C T v u := by
    by_cases he : u = v
    · subst v
      dsimp [C]
      simp only [prec, lt_self_iff_false, and_false, or_self, if_false]
      split <;> linarith [hw u]
    apply le_trans _ (min_cost_aux T w u v (ht u v he))
    have hn (i j : Fin n) (h : prec s i j) : ¬ prec s j i := by
      exact fun h' => (posn_lt s h).not_ge (posn_lt s h').le
    have hl (i j : Fin n) (h : prec s i j) : w j ≤ w i :=
      hs i j (h.elim (·.le) (fun e => e.1.le))
    dsimp [C]
    by_cases h : prec s u v
    · rw [if_pos h, if_neg (hn u v h), add_zero, min_eq_right (hl _ _ h)]
    · by_cases h' : prec s v u
      · rw [if_neg h, if_pos h', zero_add, min_eq_left (hl _ _ h')]
      · rw [if_neg h, if_neg h', zero_add]
        exact le_min (hw _) (hw _)
  have sum2 (R : Fin n → Fin n → Prop) :
      (∑ v, ∑ u, (C R u v + C R v u)) = 2 * ∑ v, w v * score R v := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun v u => C R v u), ← two_mul]
    simp only [score, mul_sum, mul_ite, mul_one, mul_zero, C]
  have cmp := sum_le_sum (s := univ) (fun v _ =>
    sum_le_sum (s := univ) (fun u _ => pair u v))
  rw [sum2, sum2] at cmp
  linarith

def cap (r : ℝ) : ℝ := r^3 / 3 + r^2 / 2 + r / 4

lemma cap_bound (r : ℝ) (n : ℕ) : ∑ j ∈ range n, (max (r - j) 0)^2 ≤ cap (max r 0) := by
  induction n generalizing r with
  | zero =>
    simp only [range_zero, sum_empty, cap]
    positivity
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [Nat.cast_zero, sub_zero, Nat.cast_succ,
      show ∀ j : ℕ, r - ((j : ℝ) + 1) = r - 1 - j by intro j; ring]
    apply le_trans (add_le_add_left (ih (r - 1)) _)
    unfold cap
    rcases le_total r 0 with h|h
    · rw [max_eq_right h, max_eq_right (show r-1 ≤ 0 by linarith)]
      norm_num
    rw [max_eq_left h]
    rcases le_total r 1 with hh|hh
    · rw [max_eq_right (show r-1 ≤ 0 by linarith)]
      nlinarith only [mul_nonneg h (sq_nonneg (r - 3 / 4)), h]
    rw [max_eq_left (show 0 ≤ r-1 by linarith)]
    linarith

lemma score_bound {n : ℕ} (T : Fin n → Fin n → Prop)
    (ht : ∀ u v, u ≠ v → (T u v ↔ ¬ T v u)) (r : ℝ) (hr : 0 ≤ r) :
    ∑ v, (max (r - score T v) 0)^2 ≤ cap r := by
  let w := fun v => max (r - score T v) 0
  have hn (v) : 0 ≤ w v := le_max_right _ _
  have hcmp := min_cost T (score T) w ht
    (fun _ _ le => max_le_max (sub_le_sub_left le _) le_rfl) hn
  simp_rw [← posn_eq_score] at hcmp
  have line (v : Fin n) :
      w v ^ 2 + 2 * (w v * score T v) ≤
        (max (r - (posn (score T) v).val) 0)^2 + 2 * (w v * (posn (score T) v).val) := by
    have ha : w v ^ 2 + 2 * (w v * score T v) = 2 * w v * r - w v ^ 2 := by
      unfold w
      rcases le_total (r - score T v) 0 with h|h
      · rw [max_eq_right h]; ring
      · rw [max_eq_left h]; ring
    rw [ha]
    let z := r - (posn (score T) v).val
    have hz : z ≤ max z 0 := le_max_left _ _
    nlinarith only [mul_le_mul_of_nonneg_left hz (hn v), sq_nonneg (w v - max z 0)]
  have hsum := sum_le_sum (s := univ) (fun v _ => line v)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  let e := Equiv.ofBijective _ (posn_bij (score T))
  have he : (∑ v, (max (r - (posn (score T) v).val) 0)^2) ≤ cap r := by
    have hh := Equiv.sum_comp e (fun j : Fin n => (max (r - (j.val : ℝ)) 0)^2)
    apply le_trans hh.le
    rw [Fin.sum_univ_eq_sum_range (fun j => (max (r - (j : ℝ)) 0)^2)]
    simpa only [max_eq_left hr] using cap_bound r n
  change ∑ v, w v ^ 2 ≤ cap r
  linarith

/-- The portion of a triangle between two successive vertical lines is covered
by the corresponding rectangle and the triangle above its bottom-left corner. -/
lemma strip (r a c b : ℝ) (h : c ≤ a) (hb : 0 ≤ b) :
    (max (r - c) 0)^2 - (max (r - a) 0)^2 ≤
      2 * ((a-c) * b) + (max (r - (c+b)) 0)^2 := by
  by_cases hc : r ≤ c
  · rw [max_eq_right (by linarith : r - c ≤ 0)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) hb, sq_nonneg (max (r-a) 0),
      sq_nonneg (max (r - (c+b)) 0)]
  rw [max_eq_left (by linarith : 0 ≤ r - c)]
  by_cases hb' : b ≤ r - c
  · rw [max_eq_left (by linarith : 0 ≤ r - (c+b))]
    rcases le_total a r with ha|ha
    · rw [max_eq_left (by linarith : 0 ≤ r-a)]
      nlinarith only [sq_nonneg (r-a-b)]
    · nlinarith only [sq_nonneg b, mul_nonneg (sub_nonneg.mpr ha) hb, sq_nonneg (max (r-a) 0)]
  · have hbc : r - c ≤ b := le_of_not_ge hb'
    have aux := mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr h)
    rcases le_total a r with ha|ha
    · rw [max_eq_left (by linarith : 0 ≤ r-a)]
      nlinarith only [aux, sq_nonneg (a-c), sq_nonneg (max (r-(c+b)) 0)]
    · nlinarith only [aux, mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ r-c by linarith),
        sq_nonneg (r-c), sq_nonneg (max (r-a) 0), sq_nonneg (max (r-(c+b)) 0)]

lemma staircase (k : ℕ) (a b : ℕ → ℝ) (ha : Antitone a)
    (hb : ∀ p, 0 ≤ b p) (ha0 : a k = 0) (hb0 : b 0 = 0) (r : ℝ) (hr : 0 ≤ r) :
    r^2 ≤ 2 * ∑ p ∈ range k, ((a p - a (p+1)) * b (p+1)) +
      ∑ p ∈ range (k+1), (max (r - (a p + b p)) 0)^2 := by
  have line (p : ℕ) := strip r (a p) (a (p+1)) (b (p+1)) (ha (Nat.le_succ _)) (hb _)
  have hc := sum_le_sum (s := range k) (fun p _ => line p)
  rw [sum_range_sub (fun p => (max (r - a p) 0)^2), ha0, sub_zero, max_eq_left hr,
    sum_add_distrib, ← mul_sum] at hc
  rw [sum_range_succ' (fun p => (max (r - (a p + b p)) 0)^2), hb0, add_zero]
  linarith

variable {n k : ℕ}

/-- Label an ordered pair by its given value. The fallback is never used. -/
def col (l : Edge n → Fin k) (u v : Fin n) : ℕ :=
  if h : u < v then (l ⟨(u,v),h⟩).val else 0

def left (l : Edge n → Fin k) (v : Fin n) (p : ℕ) : ℝ :=
  ∑ u, if u < v ∧ p ≤ col l u v then (1 : ℝ) else 0

def right (l : Edge n → Fin k) (v : Fin n) (p : ℕ) : ℝ :=
  ∑ w, if v < w ∧ col l v w < p then (1 : ℝ) else 0

def bad (l : Edge n → Fin k) (v : Fin n) : ℝ :=
  ∑ p ∈ range k, ((left l v p - left l v (p+1)) * right l v (p+1))

lemma left_decreasing (l : Edge n → Fin k) (v : Fin n) : Antitone (left l v) := by
  intro i j h
  unfold left
  exact sum_le_sum fun _ _ => by split_ifs <;> norm_num; omega

lemma right_nn (l : Edge n → Fin k) (v : Fin n) (p : ℕ) : 0 ≤ right l v p := by
  apply sum_nonneg
  intro _ _
  split <;> norm_num

lemma left_end (l : Edge n → Fin k) (v : Fin n) : left l v k = 0 := by
  unfold left
  apply sum_eq_zero
  intro u _
  refine if_neg fun h => ?_
  exact (show col l u v < k by rw [col, dif_pos h.1]; exact Fin.isLt _).not_ge h.2

lemma right_start (l : Edge n → Fin k) (v : Fin n) : right l v 0 = 0 := by
  simp [right]

def dir (l : Edge n → Fin k) (p : ℕ) (u v : Fin n) : Prop :=
  (u < v ∧ p ≤ col l u v) ∨ (v < u ∧ col l v u < p)

lemma dir_or (l : Edge n → Fin k) (p : ℕ) (u v : Fin n) (h : u ≠ v) :
    dir l p u v ↔ ¬dir l p v u := by
  unfold dir
  omega

lemma deg (l : Edge n → Fin k) (v : Fin n) (p : ℕ) :
    score (dir l p) v = left l v p + right l v p := by
  classical
  unfold score left right
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  unfold dir
  split_ifs <;> norm_num <;> omega

lemma degree_bound (l : Edge n → Fin k) (p : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∑ v, (max (r - (left l v p + right l v p)) 0)^2 ≤ cap r := by
  simp_rw [← deg l]
  exact score_bound _ (dir_or l p) r hr

lemma bad_eq (l : Edge n → Fin k) (v : Fin n) :
    bad l v = ∑ u, ∑ w,
      if u < v ∧ v < w ∧ col l v w ≤ col l u v then (1 : ℝ) else 0 := by
  have step (p : ℕ) : (left l v p - left l v (p+1)) * right l v (p+1) =
      ∑ u, if p = col l u v then
        ∑ w, if u < v ∧ v < w ∧ col l v w ≤ col l u v then (1 : ℝ) else 0 else 0 := by
    unfold left right
    rw [← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro u _
    by_cases h : p = col l u v
    · rw [if_pos h, mul_sum]
      apply sum_congr rfl
      intro w _
      split_ifs <;> norm_num <;> omega
    · rw [if_neg h]
      apply mul_eq_zero_of_left
      split_ifs <;> norm_num <;> omega
  unfold bad
  simp_rw [step]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_ite_eq']
  by_cases h : u < v
  · rw [if_pos (mem_range.mpr (by rw [col, dif_pos h]; exact Fin.isLt _))]
  · simp [h]

lemma good_eq (l : Edge n → Fin k) :
    ((goodTriples l).ncard : ℝ) = ∑ v, ∑ u, ∑ w,
      if u < v ∧ v < w ∧ col l u v < col l v w then (1 : ℝ) else 0 := by
  classical
  have he : goodTriples l = ↑(univ.filter (fun t : Fin n × Fin n × Fin n =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ col l t.1 t.2.1 < col l t.2.1 t.2.2)) := by
    ext ⟨u,v,w⟩
    by_cases hu : u < v <;> by_cases hv : v < w <;>
      simp [goodTriples, col, hu, hv]
  rw [he, Set.ncard_coe_finset, ← sum_boole]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]

lemma all_triples (l : Edge n → Fin k) :
    6 * (((goodTriples l).ncard : ℝ) + ∑ v, bad l v) =
      (n : ℝ) * (n - 1) * (n - 2) := by
  have aux (v : Fin n) : (∑ u, ∑ w, if u < v ∧ v < w then (1 : ℝ) else 0) =
      (v.val : ℝ) * ((n : ℝ) - 1 - v.val) := by
    have hl : univ.filter (· < v) = Iio v := by ext; simp
    have hr : univ.filter (v < ·) = Ioi v := by ext; simp
    calc
      _ = (∑ u, if u < v then (1 : ℝ) else 0) *
          (∑ w, if v < w then (1 : ℝ) else 0) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro u _
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by split_ifs <;> norm_num <;> omega
      _ = _ := by
        rw [sum_boole, sum_boole, hl, hr, Fin.card_Iio, Fin.card_Ioi,
          Nat.cast_sub (show v.val ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n from Nat.succ_le_of_lt ((Nat.zero_le v.val).trans_lt v.isLt)), Nat.cast_one]
  let F := fun j : ℕ => (j : ℝ) * (j - 1) * (3 * (n : ℝ) - 2 * j - 2)
  calc
    _ = 6 * ∑ v : Fin n, (v.val : ℝ) * ((n : ℝ) - 1 - v.val) := by
      rw [good_eq, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      rw [← aux, bad_eq, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun w _ => by split_ifs <;> norm_num <;> omega
    _ = ∑ j ∈ range n, (F (j + 1) - F j) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) * ((n : ℝ) - 1 - j)), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      dsimp [F]
      push_cast
      ring
    _ = _ := by rw [sum_range_sub]; dsimp [F]; push_cast; ring

lemma basic (l : Edge n → Fin k) (r : ℝ) (hr : 0 ≤ r) :
    n * r^2 ≤ 2 * ∑ v, bad l v + ((k : ℝ) + 1) * cap r := by
  have hv (v) := staircase k (left l v) (right l v) (left_decreasing l v)
    (right_nn l v) (left_end l v) (right_start l v) r hr
  have ha := sum_le_sum (s := univ) (fun v _ => hv v)
  have hb := sum_le_sum (s := range (k+1)) (fun p _ => degree_bound l p r hr)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hb
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_comm (s := univ) (t := range (k+1))] at ha
  exact ha.trans (add_le_add_right hb _)

lemma no_triples (l : Edge n → Fin k) (hn : n < 3) :
    ((goodTriples l).ncard : ℝ) = 0 := by
  rw [good_eq]
  refine sum_eq_zero fun v _ => sum_eq_zero fun u _ => sum_eq_zero fun w _ => if_neg ?_
  omega

lemma weak_bound (l : Edge n → Fin k) (hn : 3 ≤ n) (hk : 3 ≤ k) :
    6 * ((goodTriples l).ncard : ℝ) ≤
      (1 - 4 / ((k : ℝ) + 1)^2) * (n : ℝ)^3 := by
  let r := 2 * (n : ℝ) / (k + 1)
  have hp : 0 < (k : ℝ) + 1 := by positivity
  have hr : ((k : ℝ) + 1) * r = 2 * n := by
    dsimp [r]
    field_simp
  have hu : r ≤ (n : ℝ) / 2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) by positivity)
      (sub_nonneg.mpr (show (3 : ℝ) ≤ k by exact_mod_cast hk))]
  have hc : ((k : ℝ) + 1) * cap r = (n : ℝ) * (2 * r^2 / 3 + r + 1/2) := by
    unfold cap
    linear_combination (r^2/3 + r/2 + 1/4) * hr
  have ha := basic l r (by unfold r; positivity)
  rw [hc] at ha
  have ht := all_triples l
  calc
    _ ≤ (n : ℝ)^3 - n * r^2 := by
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith only [ht, ha, mul_le_mul_of_nonneg_left hu (show 0 ≤ (n : ℝ) by positivity),
        mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ (n : ℝ) by positivity),
        show 0 ≤ (n : ℝ) by positivity]
    _ = _ := by dsimp [r]; field_simp; ring

theorem odd_case (l : Edge n → Fin k) (hk : Odd k) :
    6 * ((goodTriples l).ncard : ℝ) ≤
      (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ)) * (n : ℝ)^3 := by
  by_cases hs : k = 1
  · have he : ((goodTriples l).ncard : ℝ) = 0 := by
      rw [good_eq]
      refine sum_eq_zero fun v _ => sum_eq_zero fun u _ => sum_eq_zero fun w _ => if_neg ?_
      unfold col
      split <;> split <;> omega
    rw [he, hs]
    norm_num
  obtain ⟨t, ht⟩ := hk
  have hd : (k + 1)^2 / 4 = (t+1)^2 := by
    rw [ht, show (2*t + 1 + 1)^2 = (t + 1)^2 * 4 by ring, Nat.mul_div_cancel _ (by decide)]
  rw [hd]
  rcases lt_or_ge n 3 with hn|hn
  · rw [no_triples l hn, mul_zero]
    apply mul_nonneg _ (by positivity)
    apply sub_nonneg.mpr
    have hb : (1 : ℝ) ≤ (((t + 1)^2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity : (t+1)^2 ≠ 0)
    exact div_le_one_of_le₀ hb (by positivity)
  have he := weak_bound l hn (by omega)
  have hh : 4 / ((k : ℝ) + 1)^2 = 1 / (((t + 1)^2 : ℕ) : ℝ) := by
    rw [ht]
    push_cast
    field_simp
    ring
  rw [hh] at he
  exact he

lemma two_case (l : Edge n → Fin k) (hn : 0 < n) (hk : k = 2) :
    6 * ((goodTriples l).ncard : ℝ) ≤
      (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ)) * (n : ℝ)^3 := by
  let X := fun v => ∑ u, if u < v ∧ col l u v = 0 then (1 : ℝ) else 0
  let Y := fun v => ∑ w, if v < w ∧ col l v w = 1 then (1 : ℝ) else 0
  have hxy (v) : X v + Y v + (left l v 1 + right l v 1) = (n : ℝ) - 1 := by
    calc
      _ = ∑ u, if u = v then (0 : ℝ) else 1 := by
        unfold X Y left right
        simp only [← sum_add_distrib]
        apply sum_congr rfl
        intro u _
        have hcol : col l v u < 2 := by
          unfold col
          split
          · have h := Fin.isLt (l ⟨(v,u),by assumption⟩)
            omega
          · omega
        split_ifs <;> norm_num <;> omega
      _ = _ := by
        rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
        have he : univ.filter (fun x => ¬x = v) = univ.erase v := by ext; simp
        rw [he, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        rw [Nat.cast_sub hn, Nat.cast_one]
  have hcount : ((goodTriples l).ncard : ℝ) = ∑ v, X v * Y v := by
    rw [good_eq]
    apply sum_congr rfl
    intro v _
    unfold X Y
    rw [sum_mul]
    apply sum_congr rfl
    intro u _
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    have hc (i j) : col l i j < 2 := by
      unfold col
      split
      · have h := Fin.isLt (l ⟨(i,j),by assumption⟩)
        omega
      · omega
    have h1 := hc u v
    have h2 := hc v w
    split_ifs <;> norm_num <;> omega
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcmp (v) : 4 * (X v * Y v) ≤ (max ((n : ℝ)-1-(left l v 1+right l v 1)) 0)^2 := by
    rw [← hxy, add_sub_cancel_right]
    have h0 : 0 ≤ X v + Y v := by
      unfold X Y
      apply add_nonneg <;> apply sum_nonneg <;> intro _ _ <;> split <;> norm_num
    rw [max_eq_left h0]
    nlinarith [sq_nonneg (X v - Y v)]
  have hsum := (sum_le_sum (s := univ) (fun v _ => hcmp v)).trans
    (degree_bound l 1 ((n : ℝ)-1) (sub_nonneg.mpr h1))
  rw [← mul_sum, ← hcount] at hsum
  unfold cap at hsum
  conv_rhs => rw [hk]
  norm_num
  nlinarith only [hsum, sq_nonneg ((n : ℝ) - 1), h1]

/-- Choose a positive water level whose total shortfall equals that level. -/
lemma level_exists (s : Finset ℕ) (hs : 2 ≤ s.card) (d : ℕ → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) :
    ∃ r : ℝ, 0 < r ∧ (∑ i ∈ s, max (r-d i) 0) = r := by
  have hn : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, hmin⟩ := exists_min_image s d hn
  obtain ⟨b, hb, hmax⟩ := exists_max_image s d hn
  have hp := hd a ha
  have hle : d a ≤ 2 * d b := by linarith [hmin b hb]
  let f (r : ℝ) := (∑ i ∈ s, max (r-d i) 0) - r
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hl : f (d a) ≤ 0 := by
    have hz : ∑ i ∈ s, max (d a - d i) 0 = 0 := by
      exact sum_eq_zero fun i hi => max_eq_right (sub_nonpos.mpr (hmin i hi))
    unfold f
    rw [hz]
    linarith
  have hu : 0 ≤ f (2*d b) := by
    have hh : (2 : ℝ) ≤ s.card := by exact_mod_cast hs
    have aux : 2 * d b ≤ ∑ i ∈ s, max (2*d b-d i) 0 := by
      calc
        _ ≤ (s.card : ℝ) * d b := mul_le_mul_of_nonneg_right hh (hd b hb).le
        _ = ∑ _i ∈ s, d b := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := sum_le_sum fun i hi => le_max_of_le_left (by linarith [hmax i hi])
    exact sub_nonneg.mpr aux
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc hle hf.continuousOn (show (0 : ℝ) ∈
    Set.Icc (f (d a)) (f (2*d b)) from ⟨hl,hu⟩)
  exact ⟨r, hp.trans_le hr.1, sub_eq_zero.mp he⟩

def weightedSum (s : Finset ℕ) (m w : ℕ → ℝ) : ℝ := ∑ i ∈ s, m i * w i

lemma probability_weights (s : Finset ℕ) (hs : 2 ≤ s.card) (m d : ℕ → ℝ)
    (hm : ∀ i, 0 < m i) (hd : ∀ i ∈ s, 0 ≤ d i) :
    ∃ (w : ℕ → ℝ) (T : ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧ 0 ≤ T ∧
      ∀ i ∈ s, max (T * weightedSum s m w - d i) 0 = T * (m i * w i) ∧
        m i * w i * d i = T * (m i * w i) * (weightedSum s m w - m i * w i) := by
  by_cases hz : ∃ i ∈ s, d i = 0
  · obtain ⟨j,hj,hdj⟩ := hz
    refine ⟨fun i => if i = j then 1 else 0,0,fun i => ?_,?_,le_rfl,?_⟩
    · dsimp only
      split <;> norm_num
    · simp [hj]
    intro i hi
    constructor
    · simp only [zero_mul, zero_sub]
      exact max_eq_right (neg_nonpos.mpr (hd i hi))
    · by_cases h : i = j
      · subst i
        simp [hdj]
      · simp [h]
  have hd' : ∀ i ∈ s, 0 < d i := fun i hi =>
    lt_of_le_of_ne (hd i hi) fun he => hz ⟨i,hi,he.symm⟩
  obtain ⟨r,hr,hrsum⟩ := level_exists s hs d hd'
  let u (i : ℕ) := max (r-d i) 0 / m i
  let T : ℝ := ∑ i ∈ s, u i
  have hu : ∀ i, 0 ≤ u i := fun i => div_nonneg (le_max_right _ _) (hm i).le
  have ht : 0 < T := by
    have hex : ∃ i ∈ s, 0 < max (r-d i) 0 := by
      by_contra! h
      exact hr.not_ge (hrsum ▸ sum_nonpos h)
    obtain ⟨i,hi,hpos⟩ := hex
    exact sum_pos' (fun i _ => hu i) ⟨i,hi,div_pos hpos (hm i)⟩
  let w (i : ℕ) := u i / T
  have hw (i : ℕ) : T * (m i * w i) = max (r-d i) 0 := by
    dsimp [w,u]
    have hmi := hm i
    field_simp
  have hsum : T * weightedSum s m w = r := by
    unfold weightedSum
    rw [mul_sum]
    simpa only [hw] using hrsum
  refine ⟨w,T, fun i => div_nonneg (hu i) ht.le, ?_, ht.le, ?_⟩
  · dsimp [w]
    rw [← sum_div]
    exact div_self ht.ne'
  intro i hi
  refine ⟨by rw [hsum, hw], ?_⟩
  by_cases hh : d i ≤ r
  · have he : T * (m i * w i) = r - d i := (hw i).trans (max_eq_left (sub_nonneg.mpr hh))
    linear_combination (m i * w i) * he - (m i * w i) * hsum
  · have he : T * (m i * w i) = 0 := (hw i).trans (max_eq_right (by linarith))
    have h0 := (mul_eq_zero.mp he).resolve_left ht.ne'
    rw [h0]
    ring

lemma sq_sum_ge (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, (w i)^2 ≤ (∑ i ∈ s, w i)^2 := by
  rw [pow_two, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := w) (fun j _ => hw j) hi) (hw i)

def energy (s : Finset ℕ) (m w : ℕ → ℝ) : ℝ :=
  (weightedSum s m w)^2 - ∑ i ∈ s, (m i*w i)^2

lemma energy_nonneg (s : Finset ℕ) (m w : ℕ → ℝ)
    (hm : ∀ i, 0 < m i) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ energy s m w :=
  sub_nonneg.mpr (sq_sum_ge s (fun i => m i*w i) fun i => mul_nonneg (hm i).le (hw i))

lemma energy_shortfall (s : Finset ℕ) (m w d : ℕ → ℝ) (T : ℝ)
    (h : ∀ i ∈ s, max (T * weightedSum s m w - d i) 0 = T * (m i * w i) ∧
        m i * w i * d i = T * (m i * w i) * (weightedSum s m w - m i * w i)) :
    (T * weightedSum s m w)^2 -
        ∑ i ∈ s, (max (T * weightedSum s m w - d i) 0)^2 = T^2 * energy s m w ∧
      ∑ i ∈ s, m i * w i * d i = T * energy s m w := by
  constructor
  · unfold energy
    rw [mul_pow, mul_sub, mul_sum]
    congr 1
    exact sum_congr rfl fun i hi => by rw [(h i hi).1, mul_pow]
  · have he : ∑ i ∈ s, m i*w i*d i =
        ∑ i ∈ s, T * (m i*w i*weightedSum s m w - (m i*w i)^2) :=
      sum_congr rfl fun i hi => by rw [(h i hi).2]; ring
    rw [he, ← mul_sum, sum_sub_distrib, ← sum_mul]
    unfold energy weightedSum
    ring

lemma local_inequality (l : Edge n → Fin k) (v : Fin n) (hk : 0 < k)
    (m : ℕ → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ range (k+1), w i) = 1 ∧
      ∀ C : ℝ, 0 < C →
        2*n*C * (∑ i ∈ range (k+1), m i * w i * (left l v i + right l v i)) ≤
          2*C^2 * bad l v + (n : ℝ)^2 * energy (range (k+1)) m w := by
  let s := range (k+1)
  let d (i : ℕ) := left l v i + right l v i
  have hs : 2 ≤ s.card := by unfold s; rw [card_range]; omega
  have hd : ∀ i ∈ s, 0 ≤ d i := by
    intro i hi
    apply add_nonneg _ (right_nn l v i)
    apply sum_nonneg
    intro j hj
    split <;> norm_num
  obtain ⟨w,T,hw,hws,hT,h⟩ := probability_weights s hs m d hm hd
  refine ⟨w,hw,hws,?_⟩
  intro C hC
  have he := energy_nonneg s m w hm hw
  have hp : 0 ≤ weightedSum s m w :=
    sum_nonneg fun i _ => mul_nonneg (hm i).le (hw i)
  have hstair := staircase k (left l v) (right l v) (left_decreasing l v)
    (right_nn l v) (left_end l v) (right_start l v)
    (T * weightedSum s m w) (mul_nonneg hT hp)
  obtain ⟨h1,h2⟩ := energy_shortfall s m w d T h
  have h3 : T^2 * energy s m w ≤ 2 * bad l v := by
    rw [← h1]
    exact sub_le_iff_le_add.mpr hstair
  change 2*n*C * (∑ i ∈ s, m i * w i * d i) ≤ _
  rw [h2]
  change _ ≤ 2*C^2 * bad l v + (n : ℝ)^2 * energy s m w
  nlinarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg C),
    mul_nonneg (sq_nonneg (C*T-n)) he]

open PathSum

lemma wt_pos {t : ℕ} (ht : 0 < t) (i : ℕ) : 0 < wt t i := by
  unfold wt
  split <;> positivity

lemma weight_sum {t : ℕ} (w : ℕ → ℝ) (hs : ∑ i ∈ range (k+1), w i = 1) :
    weightedSum (range (k+1)) (wt t) w = t + ∑ i ∈ evs k, w i := by
  have he (i : ℕ) : wt t i * w i = (t : ℝ) * w i + if i%2 = 0 then w i else 0 := by
    unfold wt
    split_ifs <;> ring
  unfold weightedSum evs
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, hs, mul_one, sum_filter]

lemma weight_sq_sum {t : ℕ} (w : ℕ → ℝ) :
    (∑ i ∈ range (k+1), (wt t i * w i)^2) =
      (t : ℝ)^2 * ∑ i ∈ range (k+1), (w i)^2 +
      (2*t+1 : ℝ) * ∑ i ∈ evs k, (w i)^2 := by
  have he (i : ℕ) : (wt t i * w i)^2 =
      (t : ℝ)^2 * (w i)^2 + if i%2 = 0 then (2*t+1 : ℝ)*(w i)^2 else 0 := by
    unfold wt
    split_ifs <;> ring
  unfold evs
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum]
  congr 1
  rw [mul_sum, sum_filter]

lemma energy_le_pen {t : ℕ} (ht : 0 < t) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ range (k+1), w i = 1) :
    energy (range (k+1)) (wt t) w ≤ (t * ((t : ℝ)+1)) * (1-pen k t w) := by
  let odd := (range (k+1)).filter (fun i => ¬ i%2 = 0)
  have hsplit (f : ℕ → ℝ) :
      (∑ i ∈ evs k, f i) + ∑ i ∈ odd, f i = ∑ i ∈ range (k+1), f i :=
    sum_filter_add_sum_filter_not _ (fun i => i % 2 = 0) _
  have hp := sq_sum_ge odd w hw
  rw [show ∑ i ∈ odd, w i = 1-∑ i ∈ evs k, w i from by linarith [hsplit w],
    show ∑ i ∈ odd, (w i)^2 =
      (∑ i ∈ range (k+1), (w i)^2) - ∑ i ∈ evs k, (w i)^2 from
        by linarith [hsplit (fun i => (w i)^2)]] at hp
  unfold energy pen
  rw [weight_sum w hs, weight_sq_sum w]
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have he (a b c : ℝ) :
      t * ((t : ℝ)+1) * (1 - (a - (b^2-c)/t)) -
        ((t+b)^2 - ((t : ℝ)^2 * a + (2*t+1 : ℝ) * c)) =
        t * ((1-b)^2-(a-c)) := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg ht'.le (sub_nonneg.mpr hp)

def charge (l : Edge n → Fin k) (t : ℕ) (v : Fin n) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (k+1), wt t i * w i * (left l v i + right l v i)

lemma vertex_profile (l : Edge n → Fin k) (v : Fin n) (hk : 0 < k)
    (t : ℕ) (ht : 0 < t) :
    ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ range (k+1), w i) = 1 ∧
      2*n*charge l t v w + (n : ℝ)^2*pen k t w ≤
        2*(t*((t : ℝ)+1))*bad l v + (n : ℝ)^2 := by
  obtain ⟨w,hw,hs,h⟩ := local_inequality l v hk _ (wt_pos ht)
  refine ⟨w,hw,hs,?_⟩
  let C := t*((t : ℝ)+1)
  have hC : 0 < C := by unfold C; positivity
  have h1 : 2*n*C*charge l t v w ≤ 2*C^2*bad l v +
      (n : ℝ)^2*energy (range (k+1)) (wt t) w := h C hC
  have h2 : energy (range (k+1)) (wt t) w ≤ C * (1-pen k t w) := energy_le_pen ht w hw hs
  change _ ≤ 2*C*bad l v + (n : ℝ)^2
  apply (mul_le_mul_iff_right₀ hC).mp
  nlinarith only [h1, mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℝ))]

/-- The part of a vertex charge coming from one of its neighbors. -/
def share (l : Edge n → Fin k) (t : ℕ) (W : Fin n → ℕ → ℝ) (u v : Fin n) : ℝ :=
  ∑ i ∈ range (k+1), wt t i * W v i *
    ((if u < v ∧ i ≤ col l u v then (1 : ℝ) else 0) +
     (if v < u ∧ col l v u < i then (1 : ℝ) else 0))

lemma charge_eq_sum (l : Edge n → Fin k) (t : ℕ) (W : Fin n → ℕ → ℝ) (v : Fin n) :
    charge l t v (W v) = ∑ u, share l t W u v := by
  unfold charge share left right
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib, mul_sum]

def bill (l : Edge n → Fin k) (t : ℕ) (W : Fin n → ℕ → ℝ) (u v : Fin n) : ℝ :=
  share l t W u v + share l t W v u + if u = v then (t : ℝ)+1 else 0

lemma bill_lt (l : Edge n → Fin k) (t : ℕ) (W : Fin n → ℕ → ℝ)
    {u v : Fin n} (huv : u < v) :
    bill l t W u v = cutCost k t (W v) (W u) (col l u v) := by
  unfold bill share cutCost
  rw [if_neg huv.ne, add_zero, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [huv, huv.not_gt, true_and, false_and, if_false]
  split_ifs <;> first | omega | ring

lemma bill_comm (l : Edge n → Fin k) (t : ℕ) (W : Fin n → ℕ → ℝ) (u v : Fin n) :
    bill l t W u v = bill l t W v u := by
  unfold bill
  rw [add_comm (share l t W u v)]
  by_cases h : u = v
  · subst v
    rfl
  · simp [h, Ne.symm h]

lemma bill_exists (l : Edge n → Fin k) (hk : 0 < k) (t : ℕ) (W : Fin n → ℕ → ℝ)
    (hw : ∀ v i, 0 ≤ W v i) (hs : ∀ v, ∑ i ∈ range (k+1), W v i = 1)
    (u v : Fin n) :
    ∃ p < k, cutCost k t (W u) (W v) p ≤ bill l t W u v ∨
             cutCost k t (W v) (W u) p ≤ bill l t W u v := by
  rcases lt_trichotomy u v with hu|hu|hu
  · refine ⟨col l u v, ?_, Or.inr (bill_lt l t W hu).ge⟩
    rw [col, dif_pos hu]
    exact Fin.isLt _
  · subst v
    refine ⟨0,hk, Or.inl ?_⟩
    have hsub : ∑ i ∈ evs k, W u i ≤ 1 := by
      rw [← hs u]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hw u i)
    have he : cutCost k t (W u) (W u) 0 = weightedSum (range (k+1)) (wt t) (W u) := by
      simp [cutCost, weightedSum]
    rw [he, weight_sum _ (hs u)]
    simpa [bill, share] using add_le_add_right hsub (t : ℝ)
  · refine ⟨col l v u, ?_, Or.inl ?_⟩
    · rw [col, dif_pos hu]
      exact Fin.isLt _
    rw [bill_comm, bill_lt l t W hu]

lemma bill_total (l : Edge n → Fin k) (t : ℕ) (W : Fin n → ℕ → ℝ) :
    (∑ u, ∑ v, bill l t W u v) =
      2 * (∑ v, charge l t v (W v)) + n*((t : ℝ)+1) := by
  unfold bill
  simp only [sum_add_distrib, charge_eq_sum]
  rw [sum_comm (f := fun u v => share l t W u v)]
  simp [two_mul, mul_add]

lemma profiles_bound (l : Edge n → Fin k) (t : ℕ) (hk : k = 2*t) (ht : 2 ≤ t)
    (hn : 0 < n) :
    (n : ℝ)^3 ≤ 6*(t*((t : ℝ)+1)) * ∑ v, bad l v + 3*(t+1)*(n : ℝ)^2 := by
  choose W hw hs hv using fun v => vertex_profile l v (by omega) t (by omega)
  have hp := simplex hk ht hn W hw hs (bill l t W) (bill_exists l (by omega) t W hw hs)
  rw [bill_total] at hp
  have hvsum := sum_le_sum (s := univ) (fun v _ => hv v)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] at hvsum
  nlinarith only [hvsum, mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n)]

lemma even_general (l : Edge n → Fin k) (hn : 0 < n) (h : Even k) (hk : 4 ≤ k) :
    6 * ((goodTriples l).ncard : ℝ) ≤
      (1 - 1 / (((k + 1)^2 / 4 : ℕ) : ℝ)) * (n : ℝ)^3 := by
  obtain ⟨t,ht⟩ := h
  have he : k = 2*t := by omega
  have htp : 2 ≤ t := by omega
  have hm : (k+1)^2 / 4 = t*(t+1) := by
    have he' : (k+1)^2 = t*(t+1)*4 + 1 := by rw [he]; ring
    rw [he']
    omega
  rw [hm, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have ht1 : (2 : ℝ) ≤ t := by exact_mod_cast htp
  let T := t * ((t : ℝ) + 1)
  have ht2 : 2 ≤ T := by dsimp [T]; nlinarith
  have ht0 : 0 < T := by linarith
  rcases lt_or_ge n 3 with hl|hl
  · rw [no_triples l hl, mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by change 1 ≤ T; linarith) ht0.le))
      (by positivity)
  have ha := profiles_bound l t he htp hn
  have hb := congrArg (T * ·) (all_triples l)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hl
  have h1 : (t : ℝ)+1 ≤ T/2 := by
    unfold T
    nlinarith
  have hc : 3*((t : ℝ)+1)*n^2 ≤ T*(3*(n : ℝ)^2 - 2*n) := by
    have hn2 : 2 * (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (n : ℝ)),
      mul_le_mul_of_nonneg_left hn2 ht0.le, mul_nonneg ht0.le (sq_nonneg (n : ℝ))]
  change 6 * ((goodTriples l).ncard : ℝ) ≤ (1 - 1 / T) * (n : ℝ)^3
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
  apply (le_sub_comm).mpr
  rw [div_le_iff₀ ht0]
  dsimp [T] at *
  linarith only [ha, hb, hc]

end Ordered

open Ordered

theorem OMAR1.h1_proof : OMAR1.H1 := by
  intro k hk n hn l
  rcases Nat.even_or_odd k with he|ho
  · by_cases h2 : k = 2
    · exact two_case l hn h2
    exact even_general l hn he (by obtain ⟨t,ht⟩ := he; omega)
  · exact odd_case l ho

end


theorem OMA.solution : type_of% @OMA.S_arxiv_2212_13719.main :=
  OMAR1.main OMAR1.h1_proof OMAR1.h2_proof
