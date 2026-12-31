import OMAStatements.S_arxiv_2301_01137
import Mathlib

-- Credit: @deetilya
-- Stability proof by @longvvy, proofs/arxiv-2301.01137.R1.H1.lean,
-- lefttosolve2/open-math-agents e4667ef74f33b175e624f4cbc5afba29a1b8942e,
-- lines 2–2460 and 3351–3926, with the namespace closed here.
-- The split halves, exceptional vertices, extra hyperedge with two candidate
-- missing pairs, link count and obstruction to universal replacement are from
-- @MattGaiser’s LeftToSolve notes of 26 December 2026, 22:13 and 22:45 UTC.

-- Credit: @longvvy

namespace GerbnerH1

open Finset SimpleGraph OMA.S_arxiv_2301_01137
open scoped Classical

/-! ### Part 1: Elementary symmetric polynomial upper bound & Zykov's theorem -/

def esym {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℝ) (s : ℕ) : ℝ :=
  ∑ t ∈ S.powersetCard s, ∏ i ∈ t, x i

lemma esym_nonneg {α : Type*} [DecidableEq α] (S : Finset α) {x : α → ℝ}
    (hx : ∀ i ∈ S, 0 ≤ x i) (s : ℕ) : 0 ≤ esym S x s :=
  sum_nonneg fun _ ht => prod_nonneg fun i hi => hx i ((mem_powersetCard.mp ht).1 hi)

lemma esym_const {α : Type*} [DecidableEq α] (S : Finset α) (c : ℝ) (s : ℕ) :
    esym S (fun _ => c) s = (S.card.choose s : ℝ) * c ^ s := by
  unfold esym
  have h : ∀ t ∈ S.powersetCard s, (∏ _i ∈ t, c) = c ^ s := fun t ht => by
    rw [prod_const, (mem_powersetCard.mp ht).2]
  rw [sum_congr rfl h, sum_const, card_powersetCard, nsmul_eq_mul]

/-- Decomposition of `esym S x s` with respect to two distinct elements `a, b ∈ S`. -/
lemma esym_split_pair {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (x : α → ℝ) (s : ℕ) (hs : 2 ≤ s) :
    esym S x s = esym (S \ {a, b}) x s
      + (x a + x b) * esym (S \ {a, b}) x (s - 1)
      + (x a * x b) * esym (S \ {a, b}) x (s - 2) := by
  let T := S \ {a, b}
  have haT : a ∉ T := by simp [T]
  have hbT : b ∉ T := by simp [T]
  let P := S.powersetCard s
  let P0 := P.filter (fun t => a ∉ t ∧ b ∉ t)
  let Pa := P.filter (fun t => a ∈ t ∧ b ∉ t)
  let Pb := P.filter (fun t => a ∉ t ∧ b ∈ t)
  let Pab := P.filter (fun t => a ∈ t ∧ b ∈ t)
  have hpart : P = P0 ∪ Pa ∪ Pb ∪ Pab := by
    ext t
    simp only [P0, Pa, Pb, Pab, mem_union, mem_filter]
    by_cases h1 : a ∈ t <;> by_cases h2 : b ∈ t <;> tauto
  have h0 : ∑ t ∈ P0, ∏ i ∈ t, x i = esym T x s := by
    unfold esym
    refine sum_congr ?_ (fun _ _ => rfl)
    ext t
    simp only [P0, P, T, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨htS, htc⟩, hat, hbt⟩
      refine ⟨fun u hu => mem_sdiff.mpr ⟨htS hu, ?_⟩, htc⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h => hat (h ▸ hu), fun h => hbt (h ▸ hu)⟩
    · rintro ⟨htT, htc⟩
      refine ⟨⟨htT.trans sdiff_subset, htc⟩, fun h => haT (htT h), fun h => hbT (htT h)⟩
  have hPa : ∑ t ∈ Pa, ∏ i ∈ t, x i = x a * esym T x (s - 1) := by
    unfold esym
    rw [mul_sum]
    refine sum_nbij (fun t => t.erase a) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Pa, P, T, mem_filter, mem_powersetCard] at ht ⊢
      refine ⟨fun u hu => mem_sdiff.mpr ⟨ht.1.1 (mem_of_mem_erase hu), ?_⟩, ?_⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne_of_mem_erase hu, fun h => ht.2.2 (h ▸ mem_of_mem_erase hu)⟩
      · rw [card_erase_of_mem ht.2.1, ht.1.2]
    · intro t1 h1 t2 h2 heq
      rw [mem_coe] at h1 h2
      simp only [Pa, mem_filter] at h1 h2
      have := congrArg (insert a) heq
      rwa [insert_erase h1.2.1, insert_erase h2.2.1] at this
    · intro u hu
      rw [mem_coe, mem_powersetCard] at hu
      refine ⟨insert a u, ?_, erase_insert (fun h => haT (hu.1 h))⟩
      rw [mem_coe]
      simp only [Pa, P, mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset ha (hu.1.trans sdiff_subset), ?_⟩, mem_insert_self _ _, ?_⟩
      · rw [card_insert_of_notMem (fun h => haT (hu.1 h)), hu.2]; omega
      · simp only [mem_insert, not_or]; exact ⟨hab.symm, fun h => hbT (hu.1 h)⟩
    · intro t ht
      simp only [Pa, mem_filter] at ht
      exact (mul_prod_erase t x ht.2.1).symm
  have hPb : ∑ t ∈ Pb, ∏ i ∈ t, x i = x b * esym T x (s - 1) := by
    unfold esym
    rw [mul_sum]
    refine sum_nbij (fun t => t.erase b) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Pb, P, T, mem_filter, mem_powersetCard] at ht ⊢
      refine ⟨fun u hu => mem_sdiff.mpr ⟨ht.1.1 (mem_of_mem_erase hu), ?_⟩, ?_⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => ht.2.1 (h ▸ mem_of_mem_erase hu), ne_of_mem_erase hu⟩
      · rw [card_erase_of_mem ht.2.2, ht.1.2]
    · intro t1 h1 t2 h2 heq
      rw [mem_coe] at h1 h2
      simp only [Pb, mem_filter] at h1 h2
      have := congrArg (insert b) heq
      rwa [insert_erase h1.2.2, insert_erase h2.2.2] at this
    · intro u hu
      rw [mem_coe, mem_powersetCard] at hu
      refine ⟨insert b u, ?_, erase_insert (fun h => hbT (hu.1 h))⟩
      rw [mem_coe]
      simp only [Pb, P, mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset hb (hu.1.trans sdiff_subset), ?_⟩, ?_, mem_insert_self _ _⟩
      · rw [card_insert_of_notMem (fun h => hbT (hu.1 h)), hu.2]; omega
      · simp only [mem_insert, not_or]; exact ⟨hab, fun h => haT (hu.1 h)⟩
    · intro t ht
      simp only [Pb, mem_filter] at ht
      exact (mul_prod_erase t x ht.2.2).symm
  have hPab : ∑ t ∈ Pab, ∏ i ∈ t, x i = x a * x b * esym T x (s - 2) := by
    unfold esym
    rw [mul_sum]
    refine sum_nbij (fun t => (t.erase a).erase b) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Pab, P, T, mem_filter, mem_powersetCard] at ht ⊢
      have hb_ea : b ∈ t.erase a := mem_erase.mpr ⟨hab.symm, ht.2.2⟩
      refine ⟨fun u hu => mem_sdiff.mpr ⟨ht.1.1 (mem_of_mem_erase (mem_of_mem_erase hu)), ?_⟩, ?_⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne_of_mem_erase (mem_of_mem_erase hu), ne_of_mem_erase hu⟩
      · rw [card_erase_of_mem hb_ea, card_erase_of_mem ht.2.1, ht.1.2]; omega
    · intro t1 h1 t2 h2 heq
      rw [mem_coe] at h1 h2
      simp only [Pab, mem_filter] at h1 h2
      have hb1 : b ∈ t1.erase a := mem_erase.mpr ⟨hab.symm, h1.2.2⟩
      have hb2 : b ∈ t2.erase a := mem_erase.mpr ⟨hab.symm, h2.2.2⟩
      have h' := congrArg (insert b) heq
      rw [insert_erase hb1, insert_erase hb2] at h'
      have h'' := congrArg (insert a) h'
      rwa [insert_erase h1.2.1, insert_erase h2.2.1] at h''
    · intro u hu
      rw [mem_coe, mem_powersetCard] at hu
      have hau : a ∉ u := fun h => haT (hu.1 h)
      have hbu : b ∉ u := fun h => hbT (hu.1 h)
      have han : a ∉ insert b u := by simp [hab, hau]
      refine ⟨insert a (insert b u), ?_, ?_⟩
      · rw [mem_coe]
        simp only [Pab, P, mem_filter, mem_powersetCard]
        refine ⟨⟨insert_subset ha (insert_subset hb (hu.1.trans sdiff_subset)), ?_⟩,
          mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
        rw [card_insert_of_notMem han, card_insert_of_notMem hbu, hu.2]; omega
      · dsimp only
        rw [erase_insert han, erase_insert hbu]
    · intro t ht
      simp only [Pab, mem_filter] at ht
      have hb_ea : b ∈ t.erase a := mem_erase.mpr ⟨hab.symm, ht.2.2⟩
      rw [← mul_prod_erase t x ht.2.1, ← mul_prod_erase (t.erase a) x hb_ea, mul_assoc]
  have hd1 : Disjoint P0 Pa := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
  have hd2 : Disjoint (P0 ∪ Pa) Pb := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [P0, Pa, Pb, mem_union, mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> exact h1.2.2 h2.2.2
  have hd3 : Disjoint (P0 ∪ Pa ∪ Pb) Pab := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [P0, Pa, Pb, Pab, mem_union, mem_filter] at h1 h2
    rcases h1 with (h1 | h1) | h1
    · exact h1.2.1 h2.2.1
    · exact h1.2.2 h2.2.2
    · exact h1.2.1 h2.2.1
  change ∑ t ∈ P, ∏ i ∈ t, x i = _
  rw [hpart, sum_union hd3, sum_union hd2, sum_union hd1, h0, hPa, hPb, hPab]
  ring

/-- Maclaurin `e_s(x) ≤ C(r, s) * (e_1(x) / r)^s` for `x ≥ 0` on `Fin r`. -/
lemma esym_le_pow {r s : ℕ} (hr : 0 < r) (hs : 2 ≤ s) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    esym univ x s ≤ (r.choose s : ℝ) * ((∑ i : Fin r, x i) / r) ^ s := by
  by_cases hsum : ∑ i : Fin r, x i = 0
  · have hzero : ∀ i : Fin r, x i = 0 := fun i =>
      le_antisymm (by
        have hle := single_le_sum (f := x) (fun j _ => hx j) (mem_univ i)
        linarith) (hx i)
    have he : esym univ x s = 0 := by
      unfold esym
      apply sum_eq_zero
      intro t ht
      have hne : t.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp ht).2]; omega)
      obtain ⟨i, hi⟩ := hne
      exact prod_eq_zero hi (hzero i)
    rw [he, hsum, zero_div, zero_pow (by omega)]
    simp
  have hsum_pos : 0 < ∑ i : Fin r, x i :=
    lt_of_le_of_ne (sum_nonneg fun i _ => hx i) (Ne.symm hsum)
  suffices hnorm : ∀ y : Fin r → ℝ, (∀ i, 0 ≤ y i) → ∑ i : Fin r, y i = 1 →
      esym univ y s ≤ (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s by
    let c := ∑ i : Fin r, x i
    let y : Fin r → ℝ := fun i => x i / c
    have hy0 : ∀ i, 0 ≤ y i := fun i => div_nonneg (hx i) hsum_pos.le
    have hy1 : ∑ i : Fin r, y i = 1 := by
      simp only [y, ← sum_div]
      exact div_self hsum_pos.ne'
    have hspec := hnorm y hy0 hy1
    have hscale : esym univ x s = c ^ s * esym univ y s := by
      unfold esym
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      have hcard : t.card = s := (mem_powersetCard.mp ht).2
      calc ∏ i ∈ t, x i = ∏ i ∈ t, (c * y i) :=
            prod_congr rfl fun i _ => (mul_div_cancel₀ (x i) hsum_pos.ne').symm
        _ = c ^ t.card * ∏ i ∈ t, y i := by rw [prod_mul_distrib, prod_const]
        _ = c ^ s * ∏ i ∈ t, y i := by rw [hcard]
    rw [hscale]
    calc c ^ s * esym univ y s ≤ c ^ s * ((r.choose s : ℝ) * (1 / (r : ℝ)) ^ s) :=
          mul_le_mul_of_nonneg_left hspec (pow_nonneg hsum_pos.le s)
      _ = (r.choose s : ℝ) * (c / r) ^ s := by
          rw [div_pow, one_pow]; ring
  intro y hy0 hy1
  let Δ : Set (Fin r → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ ∑ i : Fin r, z i = 1}
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin r => Set.Icc (0 : ℝ) 1) := by
      intro z ⟨hz0, hz1⟩ i _
      refine ⟨hz0 i, ?_⟩
      have := single_le_sum (f := z) (fun j _ => hz0 j) (mem_univ i)
      linarith
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {z : Fin r → ℝ | ∀ i, 0 ≤ z i} := by
        have heq : {z : Fin r → ℝ | ∀ i, 0 ≤ z i} = ⋂ i : Fin r, {z : Fin r → ℝ | (0 : ℝ) ≤ z i} := by
          ext z; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {z : Fin r → ℝ | ∑ i : Fin r, z i = 1} :=
        isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  have hΔ_nonempty : Δ.Nonempty := ⟨y, hy0, hy1⟩
  suffices hε : ∀ ε : ℝ, 0 < ε →
      esym univ y s - ε * ∑ i : Fin r, (y i) ^ 2 ≤ (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s by
    by_contra hlt
    push Not at hlt
    let gap := esym univ y s - (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s
    have hgap : 0 < gap := sub_pos.mpr hlt
    let S2 := ∑ i : Fin r, (y i) ^ 2
    have hS2 : 0 ≤ S2 := sum_nonneg fun i _ => sq_nonneg _
    let ε := gap / (2 * (S2 + 1))
    have hεpos : 0 < ε := by positivity
    have hspec := hε ε hεpos
    have hεS2 : ε * S2 < gap := by
      have h1 : S2 / (S2 + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc ε * S2 = (gap / 2) * (S2 / (S2 + 1)) := by dsimp only [ε]; field_simp
        _ < (gap / 2) * 1 := mul_lt_mul_of_pos_left h1 (by linarith)
        _ < gap := by linarith
    dsimp only [gap, S2] at hεS2
    linarith
  intro ε hε
  let F : (Fin r → ℝ) → ℝ := fun z => esym univ z s - ε * ∑ i : Fin r, (z i) ^ 2
  have hF_cont : ContinuousOn F Δ := by
    apply Continuous.continuousOn
    refine Continuous.sub ?_ (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).pow 2))
    exact continuous_finsetSum _ fun t _ => continuous_finsetProd _ fun i _ => continuous_apply i
  obtain ⟨z, hzΔ, hzmax⟩ := hΔ_compact.exists_isMaxOn hΔ_nonempty hF_cont
  have hz0 : ∀ i, 0 ≤ z i := hzΔ.1
  have hz1 : ∑ i : Fin r, z i = 1 := hzΔ.2
  have hall_eq : ∀ a b : Fin r, z a = z b := by
    intro a b
    by_contra hne
    have hab : a ≠ b := fun h => hne (congrArg z h)
    let avg := (z a + z b) / 2
    let z' : Fin r → ℝ := fun i => if i = a ∨ i = b then avg else z i
    have hz'Δ : z' ∈ Δ := by
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = a ∨ i = b
        · simp only [z', if_pos hi]; dsimp only [avg]; linarith [hz0 a, hz0 b]
        · simp only [z', if_neg hi]; exact hz0 i
      · have hpair : ({a, b} : Finset (Fin r)) ⊆ univ := subset_univ _
        have hsum_z : ∑ i ∈ univ \ {a, b}, z i + ∑ i ∈ ({a, b} : Finset (Fin r)), z i = 1 := by
          rw [sum_sdiff hpair]; exact hz1
        rw [← sum_sdiff hpair]
        have h1 : ∑ i ∈ univ \ {a, b}, z' i = ∑ i ∈ univ \ {a, b}, z i :=
          sum_congr rfl fun i hi => by
            have hni : ¬(i = a ∨ i = b) := by
              simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hi
              tauto
            simp [z', hni]
        rw [h1, sum_pair hab]
        rw [sum_pair hab] at hsum_z
        simp only [z', true_or, or_true, ↓reduceIte, avg]
        linarith
    have hsplit_z := esym_split_pair (mem_univ a) (mem_univ b) hab z s hs
    have hsplit_z' := esym_split_pair (mem_univ a) (mem_univ b) hab z' s hs
    have hT_eq : ∀ j, esym (univ \ {a, b}) z' j = esym (univ \ {a, b}) z j := fun j => by
      unfold esym
      refine sum_congr rfl fun t ht => prod_congr rfl fun i hi => ?_
      have hiT := (mem_powersetCard.mp ht).1 hi
      have hni : ¬(i = a ∨ i = b) := by
        simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hiT
        tauto
      simp [z', hni]
    have hes : esym univ z s ≤ esym univ z' s := by
      rw [hsplit_z, hsplit_z', hT_eq s, hT_eq (s - 1), hT_eq (s - 2)]
      have hza' : z' a = avg := by simp [z']
      have hzb' : z' b = avg := by simp [z']
      rw [hza', hzb']
      have hsum_ab : avg + avg = z a + z b := by dsimp [avg]; ring
      have hprod_le : z a * z b ≤ avg * avg := by
        dsimp [avg]; nlinarith [sq_nonneg (z a - z b)]
      have he2_nn : 0 ≤ esym (univ \ {a, b}) z (s - 2) :=
        esym_nonneg _ (fun i _ => hz0 i) _
      rw [hsum_ab]
      nlinarith
    have hsq : ∑ i : Fin r, (z' i) ^ 2 < ∑ i : Fin r, (z i) ^ 2 := by
      have hpair : ({a, b} : Finset (Fin r)) ⊆ univ := subset_univ _
      rw [← sum_sdiff hpair, ← sum_sdiff (s₁ := {a, b}) hpair]
      have h1 : ∑ i ∈ univ \ {a, b}, (z' i) ^ 2 = ∑ i ∈ univ \ {a, b}, (z i) ^ 2 :=
        sum_congr rfl fun i hi => by
          have hni : ¬(i = a ∨ i = b) := by
            simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hi
            tauto
          simp [z', hni]
      rw [h1, sum_pair hab, sum_pair hab]
      simp only [z', true_or, or_true, ↓reduceIte, avg]
      have hpos : 0 < (z a - z b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith
    have hFlt : F z < F z' := by
      dsimp only [F]
      nlinarith
    exact not_lt.mpr (hzmax hz'Δ) hFlt
  have hval : ∀ i : Fin r, z i = 1 / (r : ℝ) := by
    let i0 : Fin r := ⟨0, hr⟩
    have h1 : ∑ i : Fin r, z i = (r : ℝ) * z i0 := by
      rw [sum_congr rfl (fun i _ => hall_eq i i0), sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hzi0 : z i0 = 1 / (r : ℝ) := by
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      rw [h1] at hz1
      field_simp at hz1 ⊢
      linarith
    intro i
    rw [hall_eq i i0, hzi0]
  have hFy : F y ≤ F z := hzmax ⟨hy0, hy1⟩
  have hFz_le : F z ≤ (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s := by
    dsimp only [F]
    have h1 : esym univ z s = (r.choose s : ℝ) * (1 / (r : ℝ)) ^ s := by
      have heq : esym (univ : Finset (Fin r)) z s = esym (univ : Finset (Fin r)) (fun _ : Fin r => (1 / (r : ℝ))) s := by
        unfold esym; exact sum_congr rfl fun t _ => prod_congr rfl fun i _ => hval i
      have huc : (univ : Finset (Fin r)).card = r := by simp
      rw [heq, esym_const (univ : Finset (Fin r)), huc]
    have h2 : 0 ≤ ε * ∑ i : Fin r, (z i) ^ 2 :=
      mul_nonneg hε.le (sum_nonneg fun i _ => sq_nonneg _)
    linarith
  exact hFy.trans hFz_le

/-- Weighted clique polynomial `p_s(G, w) = ∑_{K ∈ cliqueFinset s} ∏_{v ∈ K} w v`. -/
noncomputable def weightedCliques {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (s : ℕ) : ℝ :=
  ∑ K ∈ G.cliqueFinset s, ∏ v ∈ K, w v

/-- Helper: if `supp(w)` is a clique of size `≤ r`, then `p_s(G, w) ≤ C(r, s) * ((∑ w)/r)^s`. -/
lemma zykov_weighted_of_clique_supp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ}
    (hr : 0 < r) (hs : 2 ≤ s) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hscard : (univ.filter (fun v => w v ≠ 0)).card ≤ r) :
    weightedCliques G w s ≤ (r.choose s : ℝ) * ((∑ v : V, w v) / r) ^ s := by
  let supp := univ.filter (fun v => w v ≠ 0)
  by_cases hne : supp.card = 0
  · have hzero : ∀ v : V, w v = 0 := by
      intro v
      by_contra hv
      have : v ∈ supp := mem_filter.mpr ⟨mem_univ _, hv⟩
      exact notMem_empty v (card_eq_zero.mp hne ▸ this)
    have hpw : weightedCliques G w s = 0 := by
      unfold weightedCliques
      apply sum_eq_zero
      intro K hK
      have hKne : K.Nonempty := card_pos.mp (by rw [(mem_cliqueFinset_iff.mp hK).2]; omega)
      obtain ⟨v, hv⟩ := hKne
      exact prod_eq_zero hv (hzero v)
    rw [hpw]
    have hsum_nn : 0 ≤ ∑ v : V, w v := sum_nonneg fun v _ => hw v
    positivity
  have hpos : 0 < supp.card := Nat.pos_of_ne_zero hne
  let e : Fin supp.card ≃ supp := (Fintype.equivFinOfCardEq (Fintype.card_coe supp)).symm
  let x : Fin r → ℝ := fun i =>
    if h : i.val < supp.card then w (e ⟨i.val, h⟩).val else 0
  have hx0 : ∀ i, 0 ≤ x i := fun i => by
    dsimp only [x]; split_ifs
    · exact hw _
    · exact le_rfl
  have hxsum : ∑ i : Fin r, x i = ∑ v : V, w v := by
    have h1 : ∑ v : V, w v = ∑ v ∈ supp, w v := by
      rw [← sum_subset (subset_univ supp)]
      intro v _ hv
      simp only [supp, mem_filter, mem_univ, true_and, not_not] at hv
      exact hv
    rw [h1]
    have h2 : ∑ i : Fin r, x i =
        ∑ i ∈ univ.filter (fun i : Fin r => i.val < supp.card), x i := by
      rw [← sum_subset (subset_univ _)]
      intro i _ hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [x, hi]
    rw [h2]
    refine sum_nbij (fun i => if h : i.val < supp.card then (e ⟨i.val, h⟩).val else (e ⟨0, hpos⟩).val)
      ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [dif_pos hi]
    · intro i1 h1 i2 h2 heq
      rw [mem_coe] at h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      simp only [dif_pos h1, dif_pos h2] at heq
      have hfin : (⟨i1.val, h1⟩ : Fin supp.card) = ⟨i2.val, h2⟩ := e.injective (Subtype.ext heq)
      have hval : i1.val = i2.val := by simpa using congrArg Fin.val hfin
      exact Fin.ext hval
    · intro v hv
      rw [mem_coe] at hv
      let idx := e.symm ⟨v, hv⟩
      refine ⟨⟨idx.val, idx.isLt.trans_le hscard⟩, ?_, ?_⟩
      · rw [mem_coe]; simp [idx.isLt]
      · dsimp only
        rw [dif_pos idx.isLt]
        have : (⟨idx.val, idx.isLt⟩ : Fin supp.card) = idx := Fin.ext rfl
        rw [this, Equiv.apply_symm_apply]
    · intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [x, dif_pos hi]
  -- Embed each clique K ⊆ supp into Fin r via e.symm
  let emb : supp ↪ Fin r :=
    ⟨fun v => ⟨(e.symm v).val, (e.symm v).isLt.trans_le hscard⟩,
     fun v1 v2 h => by
       have hval : (e.symm v1).val = (e.symm v2).val := by
         simpa using congrArg Fin.val h
       exact e.symm.injective (Fin.ext hval)⟩
  have hx_emb : ∀ v : supp, x (emb v) = w v.val := fun v => by
    have hlt : (emb v).val < supp.card := (e.symm v).isLt
    change (if h : (emb v).val < supp.card then w (e ⟨(emb v).val, h⟩).val else 0) = w v.val
    rw [dif_pos hlt]
    have heq_fin : (⟨(emb v).val, hlt⟩ : Fin supp.card) = e.symm v := Fin.ext rfl
    rw [heq_fin, Equiv.apply_symm_apply]
  let f : Finset V → Finset (Fin r) := fun K => (K.subtype (fun v : V => v ∈ supp)).map emb
  have hpw : weightedCliques G w s ≤ esym univ x s := by
    unfold weightedCliques esym
    have h1 : ∑ K ∈ G.cliqueFinset s, ∏ v ∈ K, w v =
        ∑ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), ∏ v ∈ K, w v := by
      rw [← sum_subset (filter_subset (fun K => K ⊆ supp) (G.cliqueFinset s))]
      intro K hK hnot
      simp only [mem_filter] at hnot
      have hns : ¬(K ⊆ supp) := fun h => hnot ⟨hK, h⟩
      rw [subset_iff] at hns
      push Not at hns
      obtain ⟨v, hvK, hvns⟩ := hns
      simp only [supp, mem_filter, mem_univ, true_and, not_not] at hvns
      exact prod_eq_zero hvK hvns
    rw [h1]
    have hf_sub : ∀ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp),
        f K ∈ (univ : Finset (Fin r)).powersetCard s := by
      intro K hK
      simp only [mem_filter, mem_cliqueFinset_iff] at hK
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      simp only [f, card_map, card_subtype,
        filter_true_of_mem (fun v hv => hK.2 hv), hK.1.2]
    have hf_inj : ∀ K1 ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp),
        ∀ K2 ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), f K1 = f K2 → K1 = K2 := by
      intro K1 h1 K2 h2 heq
      simp only [mem_filter] at h1 h2
      have hsub_eq : K1.subtype (fun v : V => v ∈ supp) = K2.subtype (fun v : V => v ∈ supp) :=
        Finset.map_injective emb heq
      ext v
      constructor <;> intro hv
      · have hvs := h1.2 hv
        have hm : (⟨v, hvs⟩ : supp) ∈ K1.subtype (fun u : V => u ∈ supp) := mem_subtype.mpr hv
        rw [hsub_eq] at hm
        exact mem_subtype.mp hm
      · have hvs := h2.2 hv
        have hm : (⟨v, hvs⟩ : supp) ∈ K2.subtype (fun u : V => u ∈ supp) := mem_subtype.mpr hv
        rw [← hsub_eq] at hm
        exact mem_subtype.mp hm
    have hf_prod : ∀ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp),
        ∏ v ∈ K, w v = ∏ i ∈ f K, x i := by
      intro K hK
      simp only [mem_filter] at hK
      simp only [f, prod_map]
      symm
      calc ∏ v ∈ K.subtype (fun u : V => u ∈ supp), x (emb v)
          = ∏ v ∈ K.subtype (fun u : V => u ∈ supp), w v.val :=
            prod_congr rfl fun v _ => hx_emb v
        _ = ∏ v ∈ K.filter (fun u : V => u ∈ supp), w v := prod_subtype_eq_prod_filter w
        _ = ∏ v ∈ K, w v := by rw [filter_true_of_mem (fun v hv => hK.2 hv)]
    have hsum_img : ∑ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), ∏ i ∈ f K, x i =
        ∑ t ∈ ((G.cliqueFinset s).filter (fun K => K ⊆ supp)).image f, ∏ i ∈ t, x i :=
      (sum_image (f := fun t => ∏ i ∈ t, x i) (g := f) fun K1 h1 K2 h2 => hf_inj K1 h1 K2 h2).symm
    calc ∑ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), ∏ v ∈ K, w v
        = ∑ K ∈ (G.cliqueFinset s).filter (fun K => K ⊆ supp), ∏ i ∈ f K, x i :=
          sum_congr rfl hf_prod
      _ = ∑ t ∈ ((G.cliqueFinset s).filter (fun K => K ⊆ supp)).image f, ∏ i ∈ t, x i := hsum_img
      _ ≤ ∑ t ∈ (univ : Finset (Fin r)).powersetCard s, ∏ i ∈ t, x i := by
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg fun i _ => hx0 i)
          intro t ht
          obtain ⟨K, hK, rfl⟩ := mem_image.mp ht
          exact hf_sub K hK
  calc weightedCliques G w s ≤ esym univ x s := hpw
    _ ≤ (r.choose s : ℝ) * ((∑ i : Fin r, x i) / r) ^ s := esym_le_pow hr hs x hx0
    _ = (r.choose s : ℝ) * ((∑ v : V, w v) / r) ^ s := by rw [hxsum]

/-- Weighted Zykov theorem: for a `K_{r+1}`-free graph `G` and `w ≥ 0`,
`p_s(G, w) ≤ C(r, s) * ((∑ w) / r)^s`. -/
lemma zykov_weighted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ}
    (hr : 0 < r) (hs : 2 ≤ s) (hfree : G.CliqueFree (r + 1)) :
    ∀ (k : ℕ) (w : V → ℝ), (∀ v, 0 ≤ w v) → (univ.filter (fun v => w v ≠ 0)).card ≤ k →
      weightedCliques G w s ≤ (r.choose s : ℝ) * ((∑ v : V, w v) / r) ^ s := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hw hcard
    let supp := univ.filter (fun v => w v ≠ 0)
    by_cases hclique : G.IsClique (supp : Set V)
    · have hscard : supp.card ≤ r := by
        by_contra hgt
        push Not at hgt
        obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hgt)
        exact hfree T ⟨hclique.subset (by exact_mod_cast hTsub), hTcard⟩
      exact zykov_weighted_of_clique_supp G hr hs w hw hscard
    · unfold IsClique Set.Pairwise at hclique
      push Not at hclique
      obtain ⟨u, hu, v, hv, huv, hnadj⟩ := hclique
      rw [mem_coe] at hu hv
      have hwu : 0 < w u := lt_of_le_of_ne (hw u) (Ne.symm (mem_filter.mp hu).2)
      have hwv : 0 < w v := lt_of_le_of_ne (hw v) (Ne.symm (mem_filter.mp hv).2)
      let C := G.cliqueFinset s
      let C0 := C.filter (fun K => u ∉ K ∧ v ∉ K)
      let Cu := C.filter (fun K => u ∈ K ∧ v ∉ K)
      let Cv := C.filter (fun K => u ∉ K ∧ v ∈ K)
      have hC_split : ∀ z : V → ℝ,
          weightedCliques G z s =
            (∑ K ∈ C0, ∏ a ∈ K, z a)
            + z u * (∑ K ∈ Cu, ∏ a ∈ K.erase u, z a)
            + z v * (∑ K ∈ Cv, ∏ a ∈ K.erase v, z a) := by
        intro z
        have hpart : C = C0 ∪ Cu ∪ Cv := by
          ext K
          simp only [C0, Cu, Cv, mem_union, mem_filter]
          constructor
          · intro hK
            by_cases h1 : u ∈ K <;> by_cases h2 : v ∈ K
            · exfalso
              have hcl := (mem_cliqueFinset_iff.mp hK).1
              exact hnadj (hcl h1 h2 huv)
            · exact Or.inl (Or.inr ⟨hK, h1, h2⟩)
            · exact Or.inr ⟨hK, h1, h2⟩
            · exact Or.inl (Or.inl ⟨hK, h1, h2⟩)
          · rintro ((⟨hK, _⟩ | ⟨hK, _⟩) | ⟨hK, _⟩) <;> exact hK
        have hd1 : Disjoint C0 Cu := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
        have hd2 : Disjoint (C0 ∪ Cu) Cv := Finset.disjoint_left.mpr fun K h1 h2 => by
          simp only [C0, Cu, Cv, mem_union, mem_filter] at h1 h2
          rcases h1 with h1 | h1 <;> exact h1.2.2 h2.2.2
        unfold weightedCliques
        change ∑ K ∈ C, ∏ a ∈ K, z a = _
        rw [hpart, sum_union hd2, sum_union hd1, mul_sum, mul_sum]
        congr 1
        · congr 1
          refine sum_congr rfl fun K hK => (mul_prod_erase K z (mem_filter.mp hK).2.1).symm
        · refine sum_congr rfl fun K hK => (mul_prod_erase K z (mem_filter.mp hK).2.2).symm
      let w1 : V → ℝ := fun a => if a = u then 0 else if a = v then w u + w v else w a
      let w2 : V → ℝ := fun a => if a = u then w u + w v else if a = v then 0 else w a
      have hw1_nn : ∀ a, 0 ≤ w1 a := fun a => by
        dsimp only [w1]; split_ifs <;> linarith [hw a]
      have hw2_nn : ∀ a, 0 ≤ w2 a := fun a => by
        dsimp only [w2]; split_ifs <;> linarith [hw a]
      have hsum1 : ∑ a : V, w1 a = ∑ a : V, w a := by
        have hp : ({u, v} : Finset V) ⊆ univ := subset_univ _
        rw [← sum_sdiff hp, ← sum_sdiff (s₁ := {u, v}) hp]
        have h1 : ∑ a ∈ univ \ {u, v}, w1 a = ∑ a ∈ univ \ {u, v}, w a :=
          sum_congr rfl fun a ha => by
            simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha
            simp [w1, ha.2.1, ha.2.2]
        rw [h1, sum_pair huv, sum_pair huv]
        simp [w1, huv, huv.symm]
      have hsum2 : ∑ a : V, w2 a = ∑ a : V, w a := by
        have hp : ({u, v} : Finset V) ⊆ univ := subset_univ _
        rw [← sum_sdiff hp, ← sum_sdiff (s₁ := {u, v}) hp]
        have h1 : ∑ a ∈ univ \ {u, v}, w2 a = ∑ a ∈ univ \ {u, v}, w a :=
          sum_congr rfl fun a ha => by
            simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at ha
            simp [w2, ha.2.1, ha.2.2]
        rw [h1, sum_pair huv, sum_pair huv]
        simp [w2, huv, huv.symm]
      have hsupp1 : (univ.filter (fun a => w1 a ≠ 0)).card < k := by
        have hsub : univ.filter (fun a => w1 a ≠ 0) ⊆ supp.erase u := by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          · intro h; subst h; simp [w1] at ha
          · by_cases hav : a = v
            · subst hav; exact hwv.ne'
            · by_cases hau : a = u
              · subst hau; simp [w1] at ha
              · simpa [w1, hau, hav] using ha
        calc (univ.filter (fun a => w1 a ≠ 0)).card ≤ (supp.erase u).card := card_le_card hsub
          _ < supp.card := card_erase_lt_of_mem hu
          _ ≤ k := hcard
      have hsupp2 : (univ.filter (fun a => w2 a ≠ 0)).card < k := by
        have hsub : univ.filter (fun a => w2 a ≠ 0) ⊆ supp.erase v := by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          · intro h; subst h; simp [w2, huv.symm] at ha
          · by_cases hau : a = u
            · subst hau; exact hwu.ne'
            · by_cases hav : a = v
              · subst hav; simp [w2, huv.symm] at ha
              · simpa [w2, hau, hav] using ha
        calc (univ.filter (fun a => w2 a ≠ 0)).card ≤ (supp.erase v).card := card_le_card hsub
          _ < supp.card := card_erase_lt_of_mem hv
          _ ≤ k := hcard
      let A0 := ∑ K ∈ C0, ∏ a ∈ K, w a
      let Bu := ∑ K ∈ Cu, ∏ a ∈ K.erase u, w a
      let Bv := ∑ K ∈ Cv, ∏ a ∈ K.erase v, w a
      have heq_other : ∀ (z : V → ℝ), (∀ a, a ≠ u → a ≠ v → z a = w a) →
          (∑ K ∈ C0, ∏ a ∈ K, z a) = A0 ∧
          (∑ K ∈ Cu, ∏ a ∈ K.erase u, z a) = Bu ∧
          (∑ K ∈ Cv, ∏ a ∈ K.erase v, z a) = Bv := by
        intro z hz
        refine ⟨sum_congr rfl fun K hK => prod_congr rfl fun a ha => ?_,
                sum_congr rfl fun K hK => prod_congr rfl fun a ha => ?_,
                sum_congr rfl fun K hK => prod_congr rfl fun a ha => ?_⟩
        · have h := (mem_filter.mp hK).2
          exact hz a (fun h' => h.1 (h' ▸ ha)) (fun h' => h.2 (h' ▸ ha))
        · have h := (mem_filter.mp hK).2
          exact hz a (ne_of_mem_erase ha) (fun h' => h.2 (h' ▸ mem_of_mem_erase ha))
        · have h := (mem_filter.mp hK).2
          exact hz a (fun h' => h.1 (h' ▸ mem_of_mem_erase ha)) (ne_of_mem_erase ha)
      have ho1 := heq_other w1 (fun a hau hav => by simp [w1, hau, hav])
      have ho2 := heq_other w2 (fun a hau hav => by simp [w2, hau, hav])
      have hpw0 : weightedCliques G w s = A0 + w u * Bu + w v * Bv := hC_split w
      have hpw1 : weightedCliques G w1 s = A0 + (w u + w v) * Bv := by
        rw [hC_split w1, ho1.1, ho1.2.1, ho1.2.2]
        simp [w1, huv.symm]
      have hpw2 : weightedCliques G w2 s = A0 + (w u + w v) * Bu := by
        rw [hC_split w2, ho2.1, ho2.2.1, ho2.2.2]
        simp [w2, huv.symm]
      by_cases hB : Bu ≤ Bv
      · have hle : weightedCliques G w s ≤ weightedCliques G w1 s := by
          rw [hpw0, hpw1]; nlinarith
        calc weightedCliques G w s ≤ weightedCliques G w1 s := hle
          _ ≤ (r.choose s : ℝ) * ((∑ a : V, w1 a) / r) ^ s :=
              ih (univ.filter (fun a => w1 a ≠ 0)).card hsupp1 w1 hw1_nn le_rfl
          _ = (r.choose s : ℝ) * ((∑ a : V, w a) / r) ^ s := by rw [hsum1]
      · have hle : weightedCliques G w s ≤ weightedCliques G w2 s := by
          rw [hpw0, hpw2]; nlinarith
        calc weightedCliques G w s ≤ weightedCliques G w2 s := hle
          _ ≤ (r.choose s : ℝ) * ((∑ a : V, w2 a) / r) ^ s :=
              ih (univ.filter (fun a => w2 a ≠ 0)).card hsupp2 w2 hw2_nn le_rfl
          _ = (r.choose s : ℝ) * ((∑ a : V, w a) / r) ^ s := by rw [hsum2]

/-- Zykov's theorem (unweighted): for any `K_{r+1}`-free graph `G` and `2 ≤ s`,
`#(G.cliqueFinset s) ≤ C(r, s) * (card V / r)^s`. -/
theorem zykov_clique_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r s : ℕ}
    (hr : 0 < r) (hs : 2 ≤ s) (hfree : G.CliqueFree (r + 1)) :
    ((G.cliqueFinset s).card : ℝ) ≤ (r.choose s : ℝ) * ((Fintype.card V : ℝ) / r) ^ s := by
  have h := zykov_weighted G hr hs hfree (Fintype.card V) (fun _ => 1) (fun _ => zero_le_one)
    (by simp)
  simpa [weightedCliques] using h

/-! ### Part 2: Füredi's 10-line stability theorem for `K_{r+1}`-free graphs -/

/-- Number of unordered edges of `G` with both endpoints in the same color class of `col`. -/
def monoEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (col : V → Fin r) : ℕ :=
  (G.edgeFinset.filter (fun e => ∃ c : Fin r, ∀ v ∈ e, col v = c)).card

lemma card_adj_ordered_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).card = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun u _ => ?_
  rw [← G.card_neighborFinset_eq_degree u, card_eq_sum_ones, ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext v; simp [SimpleGraph.mem_neighborFinset]

/-- Number of ordered adjacent pairs `(u, v)` with `col u = col v` equals `2 * monoEdges`. -/
lemma card_mono_ordered_eq_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (col : V → Fin r) :
    ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2)).card
      = 2 * monoEdges G col := by
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ col u = col v
      symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨h.symm, hc.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩ }
  have h1 : ((univ ×ˢ univ).filter (fun p : V × V => H.Adj p.1 p.2)).card = 2 * H.edgeFinset.card :=
    card_adj_ordered_eq_two_mul H
  have h2 : H.edgeFinset.card = monoEdges G col := by
    unfold monoEdges
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, mem_filter, H, Sym2.mem_iff]
      constructor
      · rintro ⟨hadj, hcol⟩
        exact ⟨hadj, col u, fun w hw => by rcases hw with rfl | rfl <;> [rfl; exact hcol.symm]⟩
      · rintro ⟨hadj, c, hc⟩
        exact ⟨hadj, (hc u (Or.inl rfl)).trans (hc v (Or.inr rfl)).symm⟩
  simpa [H, h2] using h1

/-- Edge identity for extending an `r`-coloring on `N` to an `(r+1)`-coloring on `V`
by assigning `A = univ \ N` a fresh color `0`. -/
lemma furedi_edge_identity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (N : Finset V) (colN : N → Fin r) :
    let A := univ \ N
    let GN : SimpleGraph N := G.induce (N : Set V)
    let col : V → Fin (r + 1) := fun u => if hu : u ∈ N then (colN ⟨u, hu⟩).succ else 0
    monoEdges G col + G.edgeFinset.card =
      (∑ u ∈ A, G.degree u) + monoEdges GN colN + GN.edgeFinset.card := by
  intro A GN col
  suffices h2 : 2 * monoEdges G col + 2 * G.edgeFinset.card =
      2 * (∑ u ∈ A, G.degree u) + 2 * monoEdges GN colN + 2 * GN.edgeFinset.card by omega
  rw [← card_mono_ordered_eq_two_mul G col, ← card_mono_ordered_eq_two_mul GN colN,
      ← card_adj_ordered_eq_two_mul G, ← card_adj_ordered_eq_two_mul GN]
  let S_AA := (A ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)
  let S_AN := (A ×ˢ N).filter (fun p : V × V => G.Adj p.1 p.2)
  let S_NA := (N ×ˢ A).filter (fun p : V × V => G.Adj p.1 p.2)
  let S_NN := (N ×ˢ N).filter (fun p : V × V => G.Adj p.1 p.2)
  let S_NNm := (N ×ˢ N).filter (fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2)
  have hAN_NA : S_AN.card = S_NA.card := by
    refine card_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp ⊢
      simp only [S_AN, S_NA, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp
      simp only [S_NA, mem_filter, mem_product] at hp
      exact ⟨(v, u), mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩), rfl⟩
  have hsumA : ∑ u ∈ A, G.degree u = S_AA.card + S_AN.card := by
    have h1 : ∑ u ∈ A, G.degree u =
        ((A ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
      rw [card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [← card_neighborFinset_eq_degree, card_eq_sum_ones, ← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [h1]
    have hpart : (A ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2) = S_AA ∪ S_AN := by
      ext ⟨u, v⟩
      simp only [S_AA, S_AN, mem_union, mem_filter, mem_product, mem_univ, and_true, A, mem_sdiff]
      by_cases hv : v ∈ N <;> tauto
    have hd : Disjoint S_AA S_AN := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_AN, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      exact h1.1.2.2 h2.1.2
    rw [hpart, card_union_of_disjoint hd]
  have hall_G : ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).card =
      S_AA.card + S_AN.card + S_NA.card + S_NN.card := by
    have hpart : (univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2) =
        S_AA ∪ S_AN ∪ S_NA ∪ S_NN := by
      ext ⟨u, v⟩
      simp only [S_AA, S_AN, S_NA, S_NN, mem_union, mem_filter, mem_product, mem_univ,
        and_true, A, mem_sdiff]
      by_cases hu : u ∈ N <;> by_cases hv : v ∈ N <;> tauto
    have hd1 : Disjoint S_AA S_AN := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_AN, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      exact h1.1.2.2 h2.1.2
    have hd2 : Disjoint (S_AA ∪ S_AN) S_NA := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_AN, S_NA, mem_union, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      rcases h1 with h1 | h1 <;> exact h1.1.1.2 h2.1.1
    have hd3 : Disjoint (S_AA ∪ S_AN ∪ S_NA) S_NN := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_AN, S_NA, S_NN, mem_union, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      rcases h1 with (h1 | h1) | h1
      · exact h1.1.1.2 h2.1.1
      · exact h1.1.1.2 h2.1.1
      · exact h1.1.2.2 h2.1.2
    rw [hpart, card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hmono_G : ((univ ×ˢ univ).filter
      (fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2)).card =
      S_AA.card + S_NNm.card := by
    have hpart : (univ ×ˢ univ).filter
        (fun p : V × V => G.Adj p.1 p.2 ∧ col p.1 = col p.2) = S_AA ∪ S_NNm := by
      ext ⟨u, v⟩
      simp only [S_AA, S_NNm, mem_union, mem_filter, mem_product, mem_univ, and_true, A, mem_sdiff]
      by_cases hu : u ∈ N <;> by_cases hv : v ∈ N
      · simp [hu, hv]
      · simp [hu, hv, col, Fin.succ_ne_zero]
      · simp [hu, hv, col, (Fin.succ_ne_zero _).symm]
      · simp [hu, hv, col]
    have hd : Disjoint S_AA S_NNm := Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [S_AA, S_NNm, mem_filter, mem_product, A, mem_sdiff] at h1 h2
      exact h1.1.1.2 h2.1.1
    rw [hpart, card_union_of_disjoint hd]
  have hNN_eq : ((univ ×ˢ univ).filter (fun p : N × N => GN.Adj p.1 p.2)).card = S_NN.card := by
    refine card_nbij (fun p => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp ⊢
      simp only [S_NN, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      exact ⟨⟨u.prop, v.prop⟩, hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp
      simp only [S_NN, mem_filter, mem_product] at hp
      exact ⟨(⟨u, hp.1.1⟩, ⟨v, hp.1.2⟩), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hp.2⟩), rfl⟩
  have hNNm_eq : ((univ ×ˢ univ).filter
      (fun p : N × N => GN.Adj p.1 p.2 ∧ colN p.1 = colN p.2)).card = S_NNm.card := by
    refine card_nbij (fun p => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp ⊢
      simp only [S_NNm, mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      refine ⟨⟨u.prop, v.prop⟩, hp.1, ?_⟩
      simp [col, u.prop, v.prop, hp.2]
    · intro p1 _ p2 _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro ⟨u, v⟩ hp
      rw [mem_coe] at hp
      simp only [S_NNm, mem_filter, mem_product] at hp
      refine ⟨(⟨u, hp.1.1⟩, ⟨v, hp.1.2⟩), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ⟨hp.2.1, ?_⟩⟩), rfl⟩
      have hc := hp.2.2
      simp only [col, dif_pos hp.1.1, dif_pos hp.1.2] at hc
      exact Fin.succ_injective _ hc
  omega

/-- Induced subgraph on a vertex's neighborhood in a `K_{r+1}`-free graph is `K_r`-free. -/
lemma induce_neighborFinset_cliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (v : V)
    (hfree : G.CliqueFree (r + 1)) :
    (G.induce (G.neighborFinset v : Set V)).CliqueFree r := by
  intro T hT
  let T' : Finset V := T.map (Function.Embedding.subtype _)
  have hv_not : v ∉ T' := by
    intro hm
    obtain ⟨x, _, hx⟩ := mem_map.mp hm
    have hxv : G.Adj v x.val := (G.mem_neighborFinset v x.val).mp x.prop
    change x.val = v at hx
    rw [hx] at hxv
    exact G.loopless.irrefl v hxv
  have hcl : G.IsNClique (r + 1) (insert v T') := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [mem_coe, mem_insert] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hab (ha.trans hb.symm)).elim
      · rw [ha]
        obtain ⟨x, _, rfl⟩ := mem_map.mp hb
        exact (G.mem_neighborFinset v x.val).mp x.prop
      · rw [hb]
        obtain ⟨x, _, rfl⟩ := mem_map.mp ha
        exact ((G.mem_neighborFinset v x.val).mp x.prop).symm
      · obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
        exact hT.1 hx hy (fun h => hab (congrArg Subtype.val h))
    · rw [card_insert_of_notMem hv_not, card_map, hT.2]
  exact hfree (insert v T') hcl

/-- Füredi's stability theorem (2015): every `K_{r+1}`-free graph `G` on `V` (`|V| = M`)
has an `r`-coloring with at most `(r - 1) / (2 * r) * M^2 - |E(G)|` monochromatic edges. -/
theorem furedi_stability {r : ℕ} (hr : 1 ≤ r) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree (r + 1) →
      ∃ col : V → Fin r,
        (monoEdges G col : ℝ) + (G.edgeFinset.card : ℝ)
          ≤ ((r - 1 : ℝ) / (2 * (r : ℝ))) * (Fintype.card V : ℝ) ^ 2 := by
  induction r with
  | zero => omega
  | succ r ih =>
    intro V _ _ G _ hfree
    by_cases hr0 : r = 0
    · subst hr0
      have h0 : G.edgeFinset.card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          have hcl : G.IsNClique 2 {u, v} := by
            refine ⟨?_, card_pair he.ne⟩
            intro a ha b hb hab
            simp only [mem_coe, mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact he
            · exact he.symm
            · exact (hab rfl).elim
          exact hfree {u, v} hcl
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      have hm0 : monoEdges G (fun _ => (⟨0, by omega⟩ : Fin 1)) = 0 := by
        unfold monoEdges
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro e he
        have := (mem_filter.mp he).1
        rw [card_eq_zero.mp h0] at this
        exact notMem_empty e this
      rw [hm0, h0]
      norm_num
    · have hr1 : 1 ≤ r := by omega
      by_cases hV : IsEmpty V
      · refine ⟨fun v => (hV.false v).elim, ?_⟩
        have h0 : G.edgeFinset.card = 0 := by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro e _; induction e using Sym2.ind with | _ u _ => exact (hV.false u).elim
        have hm0 : monoEdges G (fun v : V => ((hV.false v).elim : Fin (r + 1))) = 0 := by
          unfold monoEdges
          rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro e he
          have := (mem_filter.mp he).1
          rw [card_eq_zero.mp h0] at this
          exact notMem_empty e this
        simp [hm0, h0]
      · rw [not_isEmpty_iff] at hV
        obtain ⟨v₀, _, hv₀_max⟩ := exists_max_image (univ : Finset V) (fun v => G.degree v)
          univ_nonempty
        let N : Finset V := G.neighborFinset v₀
        let A : Finset V := univ \ N
        let Δ := G.degree v₀
        have hN_card : N.card = Δ := G.card_neighborFinset_eq_degree v₀
        have hA_card : A.card + Δ = Fintype.card V := by
          have := card_sdiff_add_card_eq_card (subset_univ N)
          simpa [A, hN_card] using this
        let GN : SimpleGraph N := G.induce (N : Set V)
        have hGN_free : GN.CliqueFree (r + 1) := induce_neighborFinset_cliqueFree G v₀ hfree
        obtain ⟨colN, hcolN⟩ := ih hr1 GN hGN_free
        let col : V → Fin (r + 1) := fun u => if hu : u ∈ N then (colN ⟨u, hu⟩).succ else 0
        have hkey := furedi_edge_identity G N colN
        dsimp only at hkey
        have hdeg_sum : (∑ u ∈ A, G.degree u : ℝ) ≤ (A.card : ℝ) * (Δ : ℝ) := by
          have : ∑ u ∈ A, G.degree u ≤ ∑ _u ∈ A, Δ :=
            sum_le_sum fun u _ => hv₀_max u (mem_univ u)
          simpa using (Nat.cast_le (α := ℝ)).mpr this
        have hcard_N : (Fintype.card N : ℝ) = (Δ : ℝ) := by
          rw [Fintype.card_coe, hN_card]
        rw [hcard_N] at hcolN
        refine ⟨col, ?_⟩
        have hkeyR : (monoEdges G col : ℝ) + (G.edgeFinset.card : ℝ) =
            (∑ u ∈ A, G.degree u : ℝ) + ((monoEdges GN colN : ℝ) + (GN.edgeFinset.card : ℝ)) := by
          have hnat : monoEdges G col + G.edgeFinset.card =
              (∑ u ∈ A, G.degree u) + (monoEdges GN colN + GN.edgeFinset.card) := by
            dsimp only [A, GN, col] at hkey ⊢
            omega
          exact_mod_cast hnat
        have hA_R : (A.card : ℝ) = (Fintype.card V : ℝ) - (Δ : ℝ) := by
          have : (A.card : ℝ) + (Δ : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hA_card
          linarith
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have hquad : ((Fintype.card V : ℝ) - (Δ : ℝ)) * (Δ : ℝ)
            + ((r - 1 : ℝ) / (2 * (r : ℝ))) * (Δ : ℝ) ^ 2
            ≤ ((((r + 1 : ℕ) : ℝ) - 1) / (2 * ((r + 1 : ℕ) : ℝ))) * (Fintype.card V : ℝ) ^ 2 := by
          have hsq : 0 ≤ (((r : ℝ) + 1) / (2 * (r : ℝ))) *
              ((Δ : ℝ) - (r : ℝ) / ((r : ℝ) + 1) * (Fintype.card V : ℝ)) ^ 2 := by positivity
          have hid : ((((r + 1 : ℕ) : ℝ) - 1) / (2 * ((r + 1 : ℕ) : ℝ))) * (Fintype.card V : ℝ) ^ 2
              - (((Fintype.card V : ℝ) - (Δ : ℝ)) * (Δ : ℝ)
                + ((r - 1 : ℝ) / (2 * (r : ℝ))) * (Δ : ℝ) ^ 2)
              = (((r : ℝ) + 1) / (2 * (r : ℝ))) *
                ((Δ : ℝ) - (r : ℝ) / ((r : ℝ) + 1) * (Fintype.card V : ℝ)) ^ 2 := by
            push_cast
            field_simp
            ring
          linarith
        rw [hA_R] at hdeg_sum
        linarith [hkeyR, hdeg_sum, hcolN, hquad]

/-! ### Part 3: From near-maximal `k`-cliques in `K_{r+1}`-free graphs to near-Turán edges -/

lemma poly_gap_identity_aux (m : ℕ) (z : ℝ) :
    1 - z ^ (m + 1) * (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * z)
      = (1 - z) ^ 2 * ∑ j ∈ range (m + 1), ((j + 1 : ℕ) : ℝ) * z ^ j := by
  induction m with
  | zero =>
    rw [range_one, sum_singleton]
    push_cast
    ring
  | succ m ih =>
    rw [sum_range_succ, mul_add, ← ih]
    push_cast
    ring

lemma poly_gap_identity (k : ℕ) (hk : 2 ≤ k) (z : ℝ) :
    1 - z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z)
      = (1 - z) ^ 2 * ∑ j ∈ range (k - 1), ((j + 1 : ℕ) : ℝ) * z ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  exact poly_gap_identity_aux m z

lemma poly_gap_ge_sq (k : ℕ) (hk : 2 ≤ k) {z : ℝ} (hz : 0 ≤ z) :
    (1 - z) ^ 2 ≤ 1 - z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z) := by
  rw [poly_gap_identity k hk z]
  have hge1 : (1 : ℝ) ≤ ∑ j ∈ range (k - 1), ((j + 1 : ℕ) : ℝ) * z ^ j := by
    have h0 : 0 ∈ range (k - 1) := mem_range.mpr (by omega)
    have h1 := single_le_sum (f := fun j => ((j + 1 : ℕ) : ℝ) * z ^ j)
      (fun j _ => by positivity) h0
    simpa using h1
  nlinarith [sq_nonneg (1 - z)]

/-- Clique degree of a vertex `u` in `G`: number of `k`-cliques containing `u`. -/
def cliqueDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u : V) : ℕ :=
  ((G.cliqueFinset k).filter (fun K => u ∈ K)).card

lemma sum_cliqueDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∑ u : V, cliqueDeg G k u = k * (G.cliqueFinset k).card := by
  have h : ∑ u : V, ((G.cliqueFinset k).filter (fun K => u ∈ K)).card =
      ∑ u : V, ∑ K ∈ G.cliqueFinset k, (if u ∈ K then 1 else 0) := by
    refine sum_congr rfl fun u _ => ?_
    rw [card_eq_sum_ones, sum_filter]
  unfold cliqueDeg
  rw [h, sum_comm]
  calc ∑ K ∈ G.cliqueFinset k, ∑ u : V, (if u ∈ K then 1 else 0)
      = ∑ K ∈ G.cliqueFinset k, K.card := sum_congr rfl fun K _ => by
          rw [← sum_filter, card_eq_sum_ones]; congr 1; ext u; simp
    _ = ∑ _K ∈ G.cliqueFinset k, k :=
        sum_congr rfl fun K hK => (mem_cliqueFinset_iff.mp hK).2
    _ = k * (G.cliqueFinset k).card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma cliqueDeg_le_zykov {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ}
    (hk : 3 ≤ k) (hkr : k ≤ r) (hfree : G.CliqueFree (r + 1)) (u : V) :
    (cliqueDeg G k u : ℝ) ≤
      ((r - 1).choose (k - 1) : ℝ) * ((G.degree u : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (k - 1) := by
  have hr : 0 < r := by omega
  have hr1 : 0 < r - 1 := by omega
  let Nu := G.neighborFinset u
  let Gu : SimpleGraph Nu := G.induce (Nu : Set V)
  have hGu_free : Gu.CliqueFree r := induce_neighborFinset_cliqueFree G u hfree
  have hdk_eq : cliqueDeg G k u = (Gu.cliqueFinset (k - 1)).card := by
    unfold cliqueDeg
    refine card_nbij (fun K => (K.erase u).subtype (fun w => w ∈ Nu)) ?_ ?_ ?_
    · intro K hK
      rw [mem_coe] at hK ⊢
      have hK' := mem_filter.mp hK
      have hcl := mem_cliqueFinset_iff.mp hK'.1
      rw [mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rw [mem_coe, mem_subtype] at hx hy
        exact hcl.1 (mem_of_mem_erase hx) (mem_of_mem_erase hy) (fun h => hxy (Subtype.ext h))
      · rw [card_subtype]
        have hsub : K.erase u ⊆ Nu := fun w hw =>
          (G.mem_neighborFinset u w).mpr (hcl.1 hK'.2 (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)
        rw [filter_true_of_mem (fun w hw => hsub hw), card_erase_of_mem hK'.2, hcl.2]
    · intro K1 h1 K2 h2 heq
      rw [mem_coe] at h1 h2
      have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
      have hcl1 := mem_cliqueFinset_iff.mp h1'.1; have hcl2 := mem_cliqueFinset_iff.mp h2'.1
      have hsub1 : K1.erase u ⊆ Nu := fun w hw =>
        (G.mem_neighborFinset u w).mpr (hcl1.1 h1'.2 (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)
      have hsub2 : K2.erase u ⊆ Nu := fun w hw =>
        (G.mem_neighborFinset u w).mpr (hcl2.1 h2'.2 (mem_of_mem_erase hw) (ne_of_mem_erase hw).symm)
      dsimp only at heq
      ext w
      by_cases hwu : w = u
      · subst hwu; exact ⟨fun _ => h2'.2, fun _ => h1'.2⟩
      · constructor <;> intro hw
        · have h1e : w ∈ K1.erase u := mem_erase.mpr ⟨hwu, hw⟩
          have hm : (⟨w, hsub1 h1e⟩ : Nu) ∈ (K1.erase u).subtype (fun x => x ∈ Nu) :=
            mem_subtype.mpr h1e
          rw [heq] at hm
          exact mem_of_mem_erase (mem_subtype.mp hm)
        · have h2e : w ∈ K2.erase u := mem_erase.mpr ⟨hwu, hw⟩
          have hm : (⟨w, hsub2 h2e⟩ : Nu) ∈ (K2.erase u).subtype (fun x => x ∈ Nu) :=
            mem_subtype.mpr h2e
          rw [← heq] at hm
          exact mem_of_mem_erase (mem_subtype.mp hm)
    · intro T hT
      rw [mem_coe, mem_cliqueFinset_iff] at hT
      let K := insert u (T.map (Function.Embedding.subtype _))
      have hu_not : u ∉ T.map (Function.Embedding.subtype _) := by
        intro hm
        obtain ⟨x, _, hx⟩ := mem_map.mp hm
        have hxu : G.Adj u x.val := (G.mem_neighborFinset u x.val).mp x.prop
        change x.val = u at hx
        rw [hx] at hxu
        exact G.loopless.irrefl u hxu
      refine ⟨K, ?_, ?_⟩
      · rw [mem_coe, mem_filter, mem_cliqueFinset_iff]
        refine ⟨⟨?_, ?_⟩, mem_insert_self _ _⟩
        · intro a ha b hb hab
          simp only [K, mem_coe, mem_insert] at ha hb
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact (hab (ha.trans hb.symm)).elim
          · rw [ha]
            obtain ⟨x, _, rfl⟩ := mem_map.mp hb
            exact (G.mem_neighborFinset u x.val).mp x.prop
          · rw [hb]
            obtain ⟨x, _, rfl⟩ := mem_map.mp ha
            exact ((G.mem_neighborFinset u x.val).mp x.prop).symm
          · obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
            obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
            exact hT.1 hx hy (fun h => hab (congrArg Subtype.val h))
        · rw [card_insert_of_notMem hu_not, card_map, hT.2]; omega
      · ext ⟨x, hx⟩
        simp only [K, mem_subtype, erase_insert hu_not, mem_map, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have : y = ⟨x, hx⟩ := Subtype.ext hyx
          rwa [← this]
        · intro hxT; exact ⟨⟨x, hx⟩, hxT, rfl⟩
  rw [hdk_eq]
  have hzy := zykov_clique_bound Gu hr1 (by omega : 2 ≤ k - 1)
    (by rwa [Nat.sub_add_cancel hr] : Gu.CliqueFree ((r - 1) + 1))
  rwa [Fintype.card_coe, G.card_neighborFinset_eq_degree u] at hzy

lemma cliques_le_induce_add_outside {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    let Nv := G.neighborFinset v
    let Gv : SimpleGraph Nv := G.induce (Nv : Set V)
    (G.cliqueFinset k).card ≤ (Gv.cliqueFinset k).card + ∑ u ∈ univ \ Nv, cliqueDeg G k u := by
  intro Nv Gv
  have hsplit : G.cliqueFinset k =
      (G.cliqueFinset k).filter (fun K => K ⊆ Nv) ∪
      (G.cliqueFinset k).filter (fun K => ¬ K ⊆ Nv) := by
    ext K; simp only [mem_union, mem_filter]; tauto
  rw [hsplit]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_le_card_of_injOn (fun K => K.subtype (fun w => w ∈ Nv)) ?_ ?_
    · intro K hK
      rw [mem_coe] at hK ⊢
      have hK' := mem_filter.mp hK
      have hcl := mem_cliqueFinset_iff.mp hK'.1
      rw [mem_cliqueFinset_iff]
      refine ⟨fun x hx y hy hxy => hcl.1 (mem_subtype.mp hx) (mem_subtype.mp hy)
          (fun h => hxy (Subtype.ext h)), ?_⟩
      rw [card_subtype, filter_true_of_mem (fun w hw => hK'.2 hw), hcl.2]
    · intro K1 h1 K2 h2 heq
      rw [mem_coe] at h1 h2
      have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
      dsimp only at heq
      ext w
      constructor <;> intro hw
      · have hm : (⟨w, h1'.2 hw⟩ : Nv) ∈ K1.subtype (fun x => x ∈ Nv) := mem_subtype.mpr hw
        rw [heq] at hm; exact mem_subtype.mp hm
      · have hm : (⟨w, h2'.2 hw⟩ : Nv) ∈ K2.subtype (fun x => x ∈ Nv) := mem_subtype.mpr hw
        rw [← heq] at hm; exact mem_subtype.mp hm
  · have hsub : (G.cliqueFinset k).filter (fun K => ¬ K ⊆ Nv) ⊆
        (univ \ Nv).biUnion (fun u => (G.cliqueFinset k).filter (fun K => u ∈ K)) := by
      intro K hK
      simp only [mem_filter] at hK
      rw [subset_iff] at hK
      push Not at hK
      obtain ⟨u, huK, huNv⟩ := hK.2
      exact mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨mem_univ _, huNv⟩, mem_filter.mpr ⟨hK.1, huK⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le

lemma choose_mul_identities {r k : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    (k : ℝ) * (r.choose k : ℝ) = (r : ℝ) * ((r - 1).choose (k - 1) : ℝ) ∧
    (k : ℝ) * ((r - 1).choose k : ℝ) = ((r - k : ℕ) : ℝ) * ((r - 1).choose (k - 1) : ℝ) := by
  constructor
  · have hnat := Nat.add_one_mul_choose_eq (r - 1) (k - 1)
    have h1 : r - 1 + 1 = r := by omega
    have h2 : k - 1 + 1 = k := by omega
    rw [h1, h2] at hnat
    have hnat2 : k * r.choose k = r * (r - 1).choose (k - 1) := by linarith
    exact_mod_cast hnat2
  · by_cases hkeq : k = r
    · rw [hkeq, Nat.choose_eq_zero_of_lt (by omega : r - 1 < r), Nat.sub_self]
      simp
    · have hnat := Nat.choose_succ_right_eq (r - 1) (k - 1)
      have h1 : k - 1 + 1 = k := by omega
      have h2 : r - 1 - (k - 1) = r - k := by omega
      rw [h1, h2] at hnat
      have hnat2 : k * (r - 1).choose k = (r - k) * (r - 1).choose (k - 1) := by linarith
      exact_mod_cast hnat2

lemma one_add_pow_le_lin {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (t : ℕ) :
    (1 + δ) ^ t ≤ 1 + ((2 : ℝ) ^ t - 1) * δ := by
  induction t with
  | zero => simp
  | succ t iht =>
    rw [pow_succ, pow_succ]
    calc (1 + δ) ^ t * (1 + δ) ≤ (1 + ((2 : ℝ) ^ t - 1) * δ) * (1 + δ) :=
          mul_le_mul_of_nonneg_right iht (by linarith)
      _ = 1 + (2 : ℝ) ^ t * δ + ((2 : ℝ) ^ t - 1) * (δ * δ) := by ring
      _ ≤ 1 + (2 : ℝ) ^ t * δ + ((2 : ℝ) ^ t - 1) * δ := by
          have h1t : (0 : ℝ) ≤ (2 : ℝ) ^ t - 1 := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
            linarith
          have hδsq : δ * δ ≤ δ := by nlinarith
          nlinarith
      _ = 1 + ((2 : ℝ) ^ t * 2 - 1) * δ := by ring

/-- Upper bound on the maximum clique degree `cliqueDeg G k u` in a `K_{r+1}`-free graph
with near-maximal `k`-cliques. -/
lemma max_cliqueDeg_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ}
    (hk : 3 ≤ k) (hkr : k ≤ r) (hfree : G.CliqueFree (r + 1))
    (hM : 0 < Fintype.card V) {η : ℝ} (hη0 : 0 < η)
    (hη1 : (r : ℝ) ^ k * η ≤ 1)
    (hcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (Fintype.card V : ℝ) ^ k
      ≤ (G.cliqueFinset k).card) :
    let M : ℝ := Fintype.card V
    let δ1 : ℝ := Real.sqrt ((r : ℝ) ^ k * η)
    ∀ u : V, (cliqueDeg G k u : ℝ) ≤
      ((r - 1).choose (k - 1) : ℝ) * (M / (r : ℝ)) ^ (k - 1) * (1 + (2 : ℝ) ^ (k - 1) * δ1) := by
  intro M δ1
  have hr : 0 < r := by omega
  have hr1 : 0 < r - 1 := by omega
  have hMpos : 0 < M := Nat.cast_pos.mpr hM
  have hδ1_nn : 0 ≤ δ1 := Real.sqrt_nonneg _
  have hδ1_le1 : δ1 ≤ 1 := Real.sqrt_le_one.mpr hη1
  have hδ1_sq : δ1 ^ 2 = (r : ℝ) ^ k * η := Real.sq_sqrt (by positivity)
  have hchoose_pos : (0 : ℝ) < (r.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkr
  have hchoose_ge1 : (1 : ℝ) ≤ (r.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkr
  obtain ⟨hchoose_id, hchoose_id2⟩ := choose_mul_identities (by omega : 1 ≤ k) hkr
  have : Nonempty V := Fintype.card_pos_iff.mp hM
  obtain ⟨v, _, hv_max⟩ := exists_max_image (univ : Finset V) (cliqueDeg G k) univ_nonempty
  let Nv := G.neighborFinset v
  let Gv : SimpleGraph Nv := G.induce (Nv : Set V)
  have hGv_free : Gv.CliqueFree r := induce_neighborFinset_cliqueFree G v hfree
  let Δ : ℝ := G.degree v
  have hGv_k : ((Gv.cliqueFinset k).card : ℝ) ≤
      ((r - 1).choose k : ℝ) * (Δ / ((r - 1 : ℕ) : ℝ)) ^ k := by
    have hzy := zykov_clique_bound Gv hr1 (by omega : 2 ≤ k)
      (by rwa [Nat.sub_add_cancel hr] : Gv.CliqueFree ((r - 1) + 1))
    rwa [Fintype.card_coe, G.card_neighborFinset_eq_degree v] at hzy
  have hsum_out : (∑ u ∈ univ \ Nv, cliqueDeg G k u : ℝ) ≤
      (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (Δ / ((r - 1 : ℕ) : ℝ)) ^ (k - 1)) := by
    have h1 : ∑ u ∈ univ \ Nv, cliqueDeg G k u ≤ (univ \ Nv).card * cliqueDeg G k v := by
      calc ∑ u ∈ univ \ Nv, cliqueDeg G k u ≤ ∑ _u ∈ univ \ Nv, cliqueDeg G k v :=
            sum_le_sum fun u _ => hv_max u (mem_univ u)
        _ = (univ \ Nv).card * cliqueDeg G k v := by simp
    have hcard_out : ((univ \ Nv).card : ℝ) = M - Δ := by
      have hle : Nv.card ≤ (univ : Finset V).card := card_le_univ _
      rw [card_sdiff_of_subset (subset_univ _), Nat.cast_sub hle, card_univ,
        G.card_neighborFinset_eq_degree v]
    have h1R : (∑ u ∈ univ \ Nv, cliqueDeg G k u : ℝ) ≤ (M - Δ) * (cliqueDeg G k v : ℝ) := by
      rw [← hcard_out]; exact_mod_cast h1
    have hMΔ : 0 ≤ M - Δ := by rw [← hcard_out]; exact Nat.cast_nonneg _
    exact h1R.trans (mul_le_mul_of_nonneg_left (cliqueDeg_le_zykov G hk hkr hfree v) hMΔ)
  let z : ℝ := (r : ℝ) * Δ / (((r - 1 : ℕ) : ℝ) * M)
  have hz_nn : 0 ≤ z := by positivity
  have hcl_z : ((G.cliqueFinset k).card : ℝ) ≤
      ((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k *
        (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z)) := by
    have hcl_upper := cliques_le_induce_add_outside G k v
    have hclR : ((G.cliqueFinset k).card : ℝ) ≤
        ((r - 1).choose k : ℝ) * (Δ / ((r - 1 : ℕ) : ℝ)) ^ k
        + (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (Δ / ((r - 1 : ℕ) : ℝ)) ^ (k - 1)) := by
      have h1 : ((G.cliqueFinset k).card : ℝ) ≤
          ((Gv.cliqueFinset k).card : ℝ) + (∑ u ∈ univ \ Nv, cliqueDeg G k u : ℝ) := by
        exact_mod_cast hcl_upper
      linarith
    refine hclR.trans_eq ?_
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr1.ne'
    have hM_ne : M ≠ 0 := hMpos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hy : Δ / ((r - 1 : ℕ) : ℝ) = z * M / (r : ℝ) := by dsimp only [z]; field_simp
    have hΔ : Δ = ((r - 1 : ℕ) : ℝ) * (z * M / (r : ℝ)) := by dsimp only [z]; field_simp
    have hrk_cast : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub hkr
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hr
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ k by omega)
    have hpow_k : (z * M / (r : ℝ)) ^ k = (z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ)) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hMk : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hrk_pow : (r : ℝ) ^ k = (r : ℝ) ^ (k - 1) * (r : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hy, hpow_k]
    have hmul_k : (k : ℝ) * (((r - 1).choose k : ℝ) * ((z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ))) +
        (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1))) =
        (k : ℝ) * (((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k *
          (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z))) := by
      calc (k : ℝ) * (((r - 1).choose k : ℝ) * ((z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ))) +
              (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1)))
          = ((k : ℝ) * ((r - 1).choose k : ℝ)) * ((z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ))) +
              (k : ℝ) * (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1)) := by ring
        _ = ((r - k : ℕ) : ℝ) * ((r - 1).choose (k - 1) : ℝ) *
              ((z * M / (r : ℝ)) ^ (k - 1) * (z * M / (r : ℝ))) +
              (k : ℝ) * (M - Δ) * (((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1)) := by
            rw [hchoose_id2]
        _ = ((r - 1).choose (k - 1) : ℝ) * (z * M / (r : ℝ)) ^ (k - 1) *
              (((r : ℝ) - (k : ℝ)) * (z * M / (r : ℝ)) + (k : ℝ) * (M - ((r : ℝ) - 1) * (z * M / (r : ℝ)))) := by
            rw [hΔ, hrk_cast, hr1_cast]; ring
        _ = ((r - 1).choose (k - 1) : ℝ) * (z ^ (k - 1) * M ^ (k - 1) / (r : ℝ) ^ (k - 1)) *
              (M * ((k : ℝ) - ((k : ℝ) - 1) * z)) := by
            rw [div_pow, mul_pow]; field_simp; ring
        _ = ((r : ℝ) * ((r - 1).choose (k - 1) : ℝ)) / ((r : ℝ) ^ (k - 1) * (r : ℝ)) *
              (M ^ (k - 1) * M) * (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z)) := by
            rw [hk1_cast]; field_simp
        _ = (k : ℝ) * (((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k *
              (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z))) := by
            rw [← hchoose_id, ← hrk_pow, ← hMk]; ring
    exact mul_left_cancel₀ hk_ne hmul_k
  have h1z_sq : (1 - z) ^ 2 ≤ δ1 ^ 2 := by
    have hgap := poly_gap_ge_sq k (by omega) hz_nn
    have hMk_pos : 0 < M ^ k := pow_pos hMpos k
    have h1 : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * M ^ k ≤
        ((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k * (1 - (1 - z) ^ 2) := by
      calc ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * M ^ k
          ≤ (G.cliqueFinset k).card := hcl
        _ ≤ ((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k *
              (z ^ (k - 1) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ) * z)) := hcl_z
        _ ≤ ((r.choose k : ℝ) / (r : ℝ) ^ k) * M ^ k * (1 - (1 - z) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : ((r.choose k : ℝ) / (r : ℝ) ^ k) * (1 - z) ^ 2 ≤ η := by nlinarith
    have h3 : (1 - z) ^ 2 ≤ ((r : ℝ) ^ k / (r.choose k : ℝ)) * η := by
      have hrk_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hchoose_pos]
      have := mul_le_mul_of_nonneg_left h2 hrk_pos.le
      field_simp at this
      linarith
    calc (1 - z) ^ 2 ≤ ((r : ℝ) ^ k / (r.choose k : ℝ)) * η := h3
      _ ≤ (r : ℝ) ^ k * η := mul_le_mul_of_nonneg_right (div_le_self (by positivity) hchoose_ge1) hη0.le
      _ = δ1 ^ 2 := hδ1_sq.symm
  have hz_le : z ≤ 1 + δ1 := by
    have habs : |1 - z| ≤ δ1 := by
      rw [← sq_abs] at h1z_sq
      nlinarith [abs_nonneg (1 - z)]
    linarith [(abs_le.mp habs).1]
  have hdk_v_le : (cliqueDeg G k v : ℝ) ≤
      ((r - 1).choose (k - 1) : ℝ) * (M / (r : ℝ)) ^ (k - 1) * (1 + δ1) ^ (k - 1) := by
    have h1 := cliqueDeg_le_zykov G hk hkr hfree v
    have h2 : Δ / ((r - 1 : ℕ) : ℝ) = (M / (r : ℝ)) * z := by
      dsimp only [z, Δ]
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr1.ne'
      have hM_ne : M ≠ 0 := hMpos.ne'
      field_simp
    rw [h2, mul_pow, ← mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz_nn hz_le (k - 1)) (by positivity))
  intro u
  have h1 : (cliqueDeg G k u : ℝ) ≤ (cliqueDeg G k v : ℝ) := by
    exact_mod_cast hv_max u (mem_univ u)
  have h2 : (1 + δ1) ^ (k - 1) ≤ 1 + (2 : ℝ) ^ (k - 1) * δ1 := by
    have := one_add_pow_le_lin hδ1_nn hδ1_le1 (k - 1)
    nlinarith
  exact h1.trans (hdk_v_le.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))

lemma edges_ge_arith {r k : ℕ} (hr : 1 ≤ r) {M τ E Gc : ℝ}
    (hMpos : 0 < M) (hτ_nn : 0 ≤ τ) (hEnn : 0 ≤ E)
    (hGood_card : M - 2 * (r : ℝ) ^ k * τ * M ≤ Gc)
    (hsum_deg : Gc * ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M) ≤ 2 * E) :
    (((r - 1 : ℝ) / (2 * (r : ℝ))) - (2 * (r : ℝ) ^ k * τ + τ)) * M ^ 2 ≤ E := by
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hr
  have hrr : ((r - 1 : ℝ) / (r : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hrr_nn : 0 ≤ (r - 1 : ℝ) / (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    positivity
  by_cases hbig : 1 ≤ 2 * (r : ℝ) ^ k * τ + τ
  · have hneg : ((r - 1 : ℝ) / (2 * (r : ℝ))) - (2 * (r : ℝ) ^ k * τ + τ) ≤ 0 := by
      have : (r - 1 : ℝ) / (2 * (r : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    exact (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)).trans hEnn
  · push Not at hbig
    have h1τ : 0 ≤ 1 - τ := by
      have : 0 ≤ 2 * (r : ℝ) ^ k * τ := by positivity
      linarith
    have hprod : 1 - (2 * (r : ℝ) ^ k * τ + τ) ≤ (1 - 2 * (r : ℝ) ^ k * τ) * (1 - τ) := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * (r : ℝ) ^ k * τ by positivity) hτ_nn]
    rw [hr1_cast] at hsum_deg
    have hstep1 : ((1 - 2 * (r : ℝ) ^ k * τ) * M) * (((r - 1 : ℝ) / (r : ℝ)) * (1 - τ) * M)
        ≤ 2 * E := by
      have hfactor : (1 - 2 * (r : ℝ) ^ k * τ) * M ≤ Gc := by linarith
      have hnn : 0 ≤ ((r - 1 : ℝ) / (r : ℝ)) * (1 - τ) * M := by positivity
      exact (mul_le_mul_of_nonneg_right hfactor hnn).trans hsum_deg
    have hstep2 : (((r - 1 : ℝ) / (r : ℝ)) * (1 - (2 * (r : ℝ) ^ k * τ + τ))) * M ^ 2
        ≤ ((1 - 2 * (r : ℝ) ^ k * τ) * M) * (((r - 1 : ℝ) / (r : ℝ)) * (1 - τ) * M) := by
      have : ((1 - 2 * (r : ℝ) ^ k * τ) * M) * (((r - 1 : ℝ) / (r : ℝ)) * (1 - τ) * M) =
          (((r - 1 : ℝ) / (r : ℝ)) * ((1 - 2 * (r : ℝ) ^ k * τ) * (1 - τ))) * M ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hrr_nn) (sq_nonneg M)
    have hstep3 : ((r - 1 : ℝ) / (r : ℝ) - 2 * (2 * (r : ℝ) ^ k * τ + τ)) * M ^ 2
        ≤ (((r - 1 : ℝ) / (r : ℝ)) * (1 - (2 * (r : ℝ) ^ k * τ + τ))) * M ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg M)
      nlinarith [show 0 ≤ 2 * (r : ℝ) ^ k * τ + τ by positivity]
    have hhalf : ((r - 1 : ℝ) / (2 * (r : ℝ))) - (2 * (r : ℝ) ^ k * τ + τ) =
        ((r - 1 : ℝ) / (r : ℝ) - 2 * (2 * (r : ℝ) ^ k * τ + τ)) / 2 := by ring
    rw [hhalf]
    linarith [hstep1, hstep2, hstep3]

/-- For a `K_{r+1}`-free graph `G` on `V` (`M = card V ≥ 1`) with `3 ≤ k ≤ r`,
if `#(G.cliqueFinset k) ≥ (C(r, k)/r^k - η) * M^k` with `0 < η`, then
`#G.edgeFinset ≥ ((r - 1)/(2*r) - (2 * r^k * τ + τ)) * M^2` where `τ = (r^k * η)^(1/4)`. -/
theorem edges_ge_of_cliques_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ}
    (hk : 3 ≤ k) (hkr : k ≤ r) (hfree : G.CliqueFree (r + 1))
    (hM : 0 < Fintype.card V) {η : ℝ} (hη0 : 0 < η)
    (hη1 : (r : ℝ) ^ k * η ≤ 1)
    (hcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (Fintype.card V : ℝ) ^ k
      ≤ (G.cliqueFinset k).card) :
    let M : ℝ := Fintype.card V
    let δ1 : ℝ := Real.sqrt ((r : ℝ) ^ k * η)
    let τ : ℝ := Real.sqrt δ1
    (((r - 1 : ℝ) / (2 * (r : ℝ))) - (2 * (r : ℝ) ^ k * τ + τ)) * M ^ 2
      ≤ (G.edgeFinset.card : ℝ) := by
  intro M δ1 τ
  have hr : 0 < r := by omega
  have hr1 : 0 < r - 1 := by omega
  have hMpos : 0 < M := Nat.cast_pos.mpr hM
  have hδ1_nn : 0 ≤ δ1 := Real.sqrt_nonneg _
  have hδ1_le1 : δ1 ≤ 1 := Real.sqrt_le_one.mpr hη1
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ_sq : τ ^ 2 = δ1 := Real.sq_sqrt hδ1_nn
  have hδ1_sq : δ1 ^ 2 = (r : ℝ) ^ k * η := Real.sq_sqrt (by positivity)
  have hchoose_k1_pos : (0 : ℝ) < ((r - 1).choose (k - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ r - 1)
  obtain ⟨hchoose_id, _⟩ := choose_mul_identities (by omega : 1 ≤ k) hkr
  let T : ℝ := ((r - 1).choose (k - 1) : ℝ) * (M / (r : ℝ)) ^ (k - 1)
  have hT_pos : 0 < T := by positivity
  have hdk_upper : ∀ u : V, (cliqueDeg G k u : ℝ) ≤ T * (1 + (2 : ℝ) ^ (k - 1) * δ1) :=
    max_cliqueDeg_le G hk hkr hfree hM hη0 hη1 hcl
  have hsum_dk : (∑ u : V, (cliqueDeg G k u : ℝ)) = (k : ℝ) * ((G.cliqueFinset k).card : ℝ) := by
    exact_mod_cast sum_cliqueDeg G k
  have hsum_dk_ge : (T - (k : ℝ) * η * M ^ (k - 1)) * M ≤ ∑ u : V, (cliqueDeg G k u : ℝ) := by
    rw [hsum_dk]
    have h1 : (k : ℝ) * (((r.choose k : ℝ) / (r : ℝ) ^ k - η) * M ^ k) ≤
        (k : ℝ) * ((G.cliqueFinset k).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcl (by positivity)
    refine le_trans ?_ h1
    have hMk : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hrk : (r : ℝ) ^ k = (r : ℝ) ^ (k - 1) * (r : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    dsimp only [T]
    rw [hMk, hrk, div_pow]
    have hterm : (k : ℝ) * ((r.choose k : ℝ) / ((r : ℝ) ^ (k - 1) * (r : ℝ))) =
        ((r - 1).choose (k - 1) : ℝ) / (r : ℝ) ^ (k - 1) := by
      field_simp; linarith [hchoose_id]
    exact le_of_eq (calc (((r - 1).choose (k - 1) : ℝ) * (M ^ (k - 1) / (r : ℝ) ^ (k - 1)) -
            (k : ℝ) * η * M ^ (k - 1)) * M
        = (((r - 1).choose (k - 1) : ℝ) / (r : ℝ) ^ (k - 1)) * (M ^ (k - 1) * M) -
            (k : ℝ) * η * (M ^ (k - 1) * M) := by ring
      _ = (k : ℝ) * ((r.choose k : ℝ) / ((r : ℝ) ^ (k - 1) * (r : ℝ))) * (M ^ (k - 1) * M) -
            (k : ℝ) * η * (M ^ (k - 1) * M) := by rw [← hterm]
      _ = (k : ℝ) * (((r.choose k : ℝ) / ((r : ℝ) ^ (k - 1) * (r : ℝ)) - η) * (M ^ (k - 1) * M)) := by
            ring)
  let Good := univ.filter (fun u : V => T * (1 - τ) ≤ (cliqueDeg G k u : ℝ))
  let Bad := univ \ Good
  have hBad_card : (Bad.card : ℝ) * (T * τ) ≤
      M * T * ((2 : ℝ) ^ (k - 1) * δ1) + (k : ℝ) * η * M ^ k := by
    have h1 : (Bad.card : ℝ) * (T * τ) ≤
        ∑ u ∈ Bad, (T * (1 + (2 : ℝ) ^ (k - 1) * δ1) - (cliqueDeg G k u : ℝ)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun u hu => ?_
      simp only [Bad, Good, mem_sdiff, mem_univ, mem_filter, true_and, not_le] at hu
      have : 0 ≤ T * ((2 : ℝ) ^ (k - 1) * δ1) := by positivity
      linarith
    have h2 : ∑ u ∈ Bad, (T * (1 + (2 : ℝ) ^ (k - 1) * δ1) - (cliqueDeg G k u : ℝ)) ≤
        ∑ u : V, (T * (1 + (2 : ℝ) ^ (k - 1) * δ1) - (cliqueDeg G k u : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => by linarith [hdk_upper u]
    have h3 : ∑ u : V, (T * (1 + (2 : ℝ) ^ (k - 1) * δ1) - (cliqueDeg G k u : ℝ)) =
        M * (T * (1 + (2 : ℝ) ^ (k - 1) * δ1)) - ∑ u : V, (cliqueDeg G k u : ℝ) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    have hMk : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hMk]
    linarith [h1, h2, h3, hsum_dk_ge]
  have hBad_le : (Bad.card : ℝ) ≤ 2 * (r : ℝ) ^ k * τ * M := by
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hterm2 : (k : ℝ) * η * M ^ k ≤ (r : ℝ) ^ k * δ1 * (M * T) := by
      have hMk : M ^ k = M ^ (k - 1) * M := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have hT_ge : (M / (r : ℝ)) ^ (k - 1) ≤ T := by
        dsimp only [T]
        have h1 : (1 : ℝ) ≤ ((r - 1).choose (k - 1) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ r - 1)
        exact le_mul_of_one_le_left (by positivity) h1
      have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
      have hη_le : η ≤ δ1 / (r : ℝ) ^ k := by
        rw [le_div_iff₀ (by positivity)]
        calc η * (r : ℝ) ^ k = (r : ℝ) ^ k * η := by ring
          _ = δ1 ^ 2 := hδ1_sq.symm
          _ ≤ δ1 := by nlinarith
      have hMT : (M ^ k / (r : ℝ) ^ (k - 1)) ≤ M * T := by
        rw [div_pow] at hT_ge
        rw [hMk]
        calc M ^ (k - 1) * M / (r : ℝ) ^ (k - 1) = M * (M ^ (k - 1) / (r : ℝ) ^ (k - 1)) := by ring
          _ ≤ M * T := mul_le_mul_of_nonneg_left hT_ge hMpos.le
      calc (k : ℝ) * η * M ^ k ≤ (r : ℝ) * (δ1 / (r : ℝ) ^ k) * M ^ k := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hkrR hη_le hη0.le (by positivity)) (by positivity)
        _ = δ1 * (M ^ k / (r : ℝ) ^ (k - 1)) := by
            have hrk : (r : ℝ) ^ k = (r : ℝ) ^ (k - 1) * (r : ℝ) := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hrk]; field_simp
        _ ≤ δ1 * (M * T) := mul_le_mul_of_nonneg_left hMT hδ1_nn
        _ ≤ (r : ℝ) ^ k * δ1 * (M * T) := by
            have hrk1 : (1 : ℝ) ≤ (r : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hr)
            nlinarith [mul_nonneg hδ1_nn (mul_nonneg hMpos.le hT_pos.le)]
    have h2k_le : (2 : ℝ) ^ (k - 1) ≤ (r : ℝ) ^ k := by
      have h2r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 2 ≤ r by omega)
      calc (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (r : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) h2r k
    have hcomb : (Bad.card : ℝ) * (T * τ) ≤ (2 * (r : ℝ) ^ k * δ1) * (M * T) := by
      calc (Bad.card : ℝ) * (T * τ)
          ≤ M * T * ((2 : ℝ) ^ (k - 1) * δ1) + (k : ℝ) * η * M ^ k := hBad_card
        _ ≤ M * T * ((r : ℝ) ^ k * δ1) + (r : ℝ) ^ k * δ1 * (M * T) := by
            have : M * T * ((2 : ℝ) ^ (k - 1) * δ1) ≤ M * T * ((r : ℝ) ^ k * δ1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2k_le hδ1_nn)
                (mul_nonneg hMpos.le hT_pos.le)
            linarith
        _ = (2 * (r : ℝ) ^ k * δ1) * (M * T) := by ring
    rw [← hτ_sq] at hcomb
    have hpos : 0 < T * τ := mul_pos hT_pos hτ_pos
    nlinarith
  have hdeg_good : ∀ u ∈ Good, (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M ≤ (G.degree u : ℝ) := by
    intro u hu
    simp only [Good, mem_filter, mem_univ, true_and] at hu
    by_cases hτ1 : 1 ≤ τ
    · have h1 : 1 - τ ≤ 0 := by linarith
      have h2 : (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
      exact (mul_nonpos_of_nonpos_of_nonneg h2 hMpos.le).trans (Nat.cast_nonneg _)
    · push Not at hτ1
      have h1 := hu.trans (cliqueDeg_le_zykov G hk hkr hfree u)
      dsimp only [T] at h1
      have h2 : (M / (r : ℝ)) ^ (k - 1) * (1 - τ) ≤
          ((G.degree u : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (k - 1) :=
        le_of_mul_le_mul_left (by linarith) hchoose_k1_pos
      have h3 : ((M / (r : ℝ)) * (1 - τ)) ^ (k - 1) ≤ (M / (r : ℝ)) ^ (k - 1) * (1 - τ) := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 - τ by linarith)
          (show (1 - τ : ℝ) ≤ 1 by linarith) (show 1 ≤ k - 1 by omega)
        simpa using this
      have h4 : (M / (r : ℝ)) * (1 - τ) ≤ (G.degree u : ℝ) / ((r - 1 : ℕ) : ℝ) := by
        have hpow := h3.trans h2
        by_contra hlt
        push Not at hlt
        have hlt' : ((G.degree u : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (k - 1) <
            ((M / (r : ℝ)) * (1 - τ)) ^ (k - 1) :=
          pow_lt_pow_left₀ hlt (by positivity) (by omega)
        linarith
      rw [le_div_iff₀ (by positivity)] at h4
      calc (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M
          = (M / (r : ℝ)) * (1 - τ) * ((r - 1 : ℕ) : ℝ) := by ring
        _ ≤ (G.degree u : ℝ) := h4
  have hGood_card : M - 2 * (r : ℝ) ^ k * τ * M ≤ (Good.card : ℝ) := by
    have hsum : Good.card + Bad.card = Fintype.card V := by
      have := card_sdiff_add_card_eq_card (subset_univ Good)
      simpa [Bad, add_comm] using this
    have hsumR : (Good.card : ℝ) + (Bad.card : ℝ) = M := by
      dsimp only [M]; exact_mod_cast hsum
    linarith
  have hsum_deg : (Good.card : ℝ) * ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M) ≤
      2 * (G.edgeFinset.card : ℝ) := by
    have h1 : ∑ u ∈ Good, (G.degree u : ℝ) ≤ ∑ u : V, (G.degree u : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    have h2 : ∑ u : V, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have h3 : (Good.card : ℝ) * ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) * (1 - τ) * M) ≤
        ∑ u ∈ Good, (G.degree u : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hdeg_good
    linarith
  exact edges_ge_arith (by omega : 1 ≤ r) hMpos hτ_nn (Nat.cast_nonneg _) hGood_card hsum_deg

/-- If `F` is `(r+1)`-colorable and `G` contains a complete `(r+1)`-partite subgraph with each
part of size `≥ m`, then `ContainsCopy F G`. -/
lemma containsCopy_of_completeMultipartite {m n r : ℕ}
    {F : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (col : F.Coloring (Fin (r + 1)))
    (S : Fin (r + 1) → Finset (Fin n))
    (hcard : ∀ c, m ≤ (S c).card)
    (hadj : ∀ c1 c2, c1 ≠ c2 → ∀ u ∈ S c1, ∀ v ∈ S c2, G.Adj u v) :
    ContainsCopy F G := by
  classical
  -- Choose an injection `g c : Fin m ↪ Fin n` into `S c` for each color `c`
  have hex : ∀ c : Fin (r + 1), ∃ g : Fin m ↪ Fin n, ∀ i, g i ∈ S c := fun c => by
    obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (hcard c)
    let e : Fin m ≃ T := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hTcard)).symm
    exact ⟨⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h)⟩,
      fun i => hTsub (e i).prop⟩
  choose g hg using hex
  -- Disjointness across distinct parts follows from looplessness of G
  have hdisj : ∀ c1 c2, c1 ≠ c2 → ∀ u ∈ S c1, ∀ v ∈ S c2, u ≠ v := fun c1 c2 hne u hu v hv heq =>
    G.loopless.irrefl u (heq ▸ hadj c1 c2 hne u hu v hv)
  refine ⟨⟨fun i => g (col i) i, fun i j heq => ?_⟩, fun i j hij => ?_⟩
  · dsimp only at heq
    by_cases hc : col i = col j
    · rw [hc] at heq
      exact (g (col j)).injective heq
    · exact (hdisj (col i) (col j) hc _ (hg (col i) i) _ (hg (col j) j) heq).elim
  · exact hadj (col i) (col j) (col.valid hij) _ (hg (col i) i) _ (hg (col j) j)

/-- Key regularity lemma step: if `(U, V)` is `ε`-uniform with density `≥ d`, and `C ⊆ V` has
size `≥ ε * #V`, then fewer than `ε * #U` vertices in `U` have fewer than `(d - ε) * #C`
neighbors in `C`. -/
lemma card_bad_lt_of_isUniform {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε d : ℝ} (hε : 0 < ε) (hdpos : 0 < d) {U V C : Finset (Fin n)}
    (hunif : G.IsUniform ε U V) (hd : d ≤ (G.edgeDensity U V : ℝ))
    (hCV : C ⊆ V) (hCcard : (V.card : ℝ) * ε ≤ (C.card : ℝ)) :
    let Bad := U.filter (fun u => ((C.filter (G.Adj u)).card : ℝ) < (d - ε) * (C.card : ℝ))
    (Bad.card : ℝ) < (U.card : ℝ) * ε := by
  intro Bad
  by_contra hge
  push Not at hge
  have hBad_sub : Bad ⊆ U := filter_subset _ _
  have hunif_spec := hunif hBad_sub hCV hge hCcard
  have hU_pos : (0 : ℝ) < (Bad.card : ℝ) := by
    by_contra h0
    have hBad0 : Bad.card = 0 := by
      have : (Bad.card : ℝ) ≤ 0 := le_of_not_gt h0
      have : (Bad.card : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast this
    have hU0 : U.card = 0 := by
      have : (U.card : ℝ) * ε ≤ 0 := by simpa [hBad0] using hge
      have : (U.card : ℝ) ≤ 0 := nonpos_of_mul_nonpos_left this hε
      have : (U.card : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast this
    have hUE : U = ∅ := card_eq_zero.mp hU0
    rw [hUE] at hd
    simp only [SimpleGraph.edgeDensity, Rel.edgeDensity_empty_left, Rat.cast_zero] at hd
    linarith
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := by
    by_contra h0
    have hC0 : C.card = 0 := by
      have : (C.card : ℝ) ≤ 0 := le_of_not_gt h0
      have : (C.card : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast this
    have hBad_empty : Bad = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro u hu
      have hlt := (mem_filter.mp hu).2
      rw [hC0] at hlt
      simp at hlt
      linarith [Nat.cast_nonneg (α := ℝ) (C.filter (G.Adj u)).card]
    rw [hBad_empty, card_empty, Nat.cast_zero] at hU_pos
    exact lt_irrefl 0 hU_pos
  -- Upper bound G.edgeDensity Bad C < d - ε
  have hinter_lt : ((G.interedges Bad C).card : ℝ) < (d - ε) * (Bad.card : ℝ) * (C.card : ℝ) := by
    have hsum_eq : (G.interedges Bad C).card = ∑ u ∈ Bad, (C.filter (G.Adj u)).card := by
      unfold SimpleGraph.interedges Rel.interedges
      rw [card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun u _ => ?_
      rw [card_eq_sum_ones, ← sum_filter]
    have hsumR : ((G.interedges Bad C).card : ℝ) = ∑ u ∈ Bad, ((C.filter (G.Adj u)).card : ℝ) := by
      exact_mod_cast hsum_eq
    rw [hsumR]
    have hne : Bad.Nonempty := card_pos.mp (by exact_mod_cast hU_pos)
    calc ∑ u ∈ Bad, ((C.filter (G.Adj u)).card : ℝ)
        < ∑ _u ∈ Bad, ((d - ε) * (C.card : ℝ)) :=
          sum_lt_sum_of_nonempty hne fun u hu => (mem_filter.mp hu).2
      _ = (d - ε) * (Bad.card : ℝ) * (C.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hdens_lt : (G.edgeDensity Bad C : ℝ) < d - ε := by
    rw [SimpleGraph.edgeDensity, Rel.edgeDensity, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_natCast]
    rw [div_lt_iff₀ (mul_pos hU_pos hC_pos)]
    change ((G.interedges Bad C).card : ℝ) < (d - ε) * ((Bad.card : ℝ) * (C.card : ℝ))
    linarith
  have hdens_gt : d - ε < (G.edgeDensity Bad C : ℝ) := by
    have := (abs_lt.mp hunif_spec).1
    linarith
  linarith

/-- Greedy blow-up embedding into an `(r+1)`-clique of `ε`-uniform dense pairs! -/
lemma regularity_blowup_embedding {n r m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {ε d : ℝ} (hε : 0 < ε) (hεd : 2 * ε ≤ d) (hd1 : d ≤ 1)
    (U : Fin (r + 1) → Finset (Fin n)) {s : ℕ}
    (hUcard : ∀ i, s ≤ (U i).card)
    (hunif : ∀ i j, i ≠ j → G.IsUniform ε (U i) (U j))
    (hdens : ∀ i j, i ≠ j → d ≤ (G.edgeDensity (U i) (U j) : ℝ))
    (hpow : ε ≤ (d - ε) ^ ((r + 1) * m))
    (hs : (m : ℝ) < ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * (s : ℝ)) :
    ∃ S : Fin (r + 1) → Finset (Fin n),
      (∀ i, S i ⊆ U i) ∧ (∀ i, (S i).card = m) ∧
      (∀ i j, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, G.Adj u v) := by
  have hdε_pos : 0 < d - ε := by linarith
  have hdε_le1 : d - ε ≤ 1 := by linarith
  -- Build by induction on total embedded vertices `t ≤ (r + 1) * m`
  have hstep : ∀ t : ℕ, t ≤ (r + 1) * m →
      ∃ A : Fin (r + 1) → Finset (Fin n),
        (∀ i, A i ⊆ U i) ∧
        (∀ i, (A i).card ≤ m) ∧
        (∑ i : Fin (r + 1), (A i).card = t) ∧
        (∀ i j, i ≠ j → ∀ u ∈ A i, ∀ v ∈ A j, G.Adj u v) ∧
        (∀ i, ((d - ε) ^ t * ((U i).card : ℝ)) ≤
          (((U i).filter (fun u => ∀ j, j ≠ i → ∀ v ∈ A j, G.Adj u v)).card : ℝ)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => empty_subset _, fun _ => Nat.zero_le _, by simp,
        fun _ _ _ _ hu => (notMem_empty _ hu).elim, fun i => ?_⟩
      simp
    | succ t ih =>
      intro ht
      obtain ⟨A, hAU, hAm, hAsum, hAadj, hAcand⟩ := ih (by omega)
      -- Pick a part i₀ with (A i₀).card < m
      have hex_i0 : ∃ i₀ : Fin (r + 1), (A i₀).card < m := by
        by_contra hall
        push Not at hall
        have : (r + 1) * m ≤ ∑ i : Fin (r + 1), (A i).card := by
          calc (r + 1) * m = ∑ _i : Fin (r + 1), m := by simp
            _ ≤ ∑ i : Fin (r + 1), (A i).card := sum_le_sum fun i _ => hall i
        omega
      obtain ⟨i₀, hi₀⟩ := hex_i0
      let C : Fin (r + 1) → Finset (Fin n) := fun i =>
        (U i).filter (fun u => ∀ j, j ≠ i → ∀ v ∈ A j, G.Adj u v)
      -- For each j ≠ i₀, define Bad j ⊆ U i₀
      let Bad : Fin (r + 1) → Finset (Fin n) := fun j =>
        (U i₀).filter (fun u => (((C j).filter (G.Adj u)).card : ℝ) < (d - ε) * ((C j).card : ℝ))
      have hBad_lt : ∀ j : Fin (r + 1), j ≠ i₀ → ((Bad j).card : ℝ) < ((U i₀).card : ℝ) * ε := by
        intro j hji
        have hCj_sub : C j ⊆ U j := filter_subset _ _
        have hCj_card : ((U j).card : ℝ) * ε ≤ ((C j).card : ℝ) := by
          have hpow_mono : ε ≤ (d - ε) ^ t :=
            hpow.trans (pow_le_pow_of_le_one hdε_pos.le hdε_le1 (by omega))
          calc ((U j).card : ℝ) * ε ≤ ((U j).card : ℝ) * (d - ε) ^ t :=
                mul_le_mul_of_nonneg_left hpow_mono (Nat.cast_nonneg _)
            _ = (d - ε) ^ t * ((U j).card : ℝ) := by ring
            _ ≤ ((C j).card : ℝ) := hAcand j
        exact card_bad_lt_of_isUniform G hε (by linarith) (hunif i₀ j hji.symm) (hdens i₀ j hji.symm)
          hCj_sub hCj_card
      let AllBad : Finset (Fin n) := (univ.erase i₀).biUnion Bad
      have hAllBad_le : (AllBad.card : ℝ) ≤ (r : ℝ) * ((U i₀).card : ℝ) * ε := by
        have h1 : (AllBad.card : ℝ) ≤ ∑ j ∈ univ.erase i₀, ((Bad j).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        have h2 : ∑ j ∈ univ.erase i₀, ((Bad j).card : ℝ) ≤
            ∑ _j ∈ univ.erase i₀, (((U i₀).card : ℝ) * ε) :=
          sum_le_sum fun j hj => (hBad_lt j (ne_of_mem_erase hj)).le
        have h3 : (univ.erase i₀).card = r := by
          rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]; omega
        rw [sum_const, h3, nsmul_eq_mul] at h2
        linarith
      -- Show C i₀ \ (A i₀ ∪ AllBad) is nonempty!
      have hgood_ne : (C i₀ \ (A i₀ ∪ AllBad)).Nonempty := by
        rw [← card_pos]
        by_contra h0
        have hle0 : (C i₀ \ (A i₀ ∪ AllBad)).card = 0 := by omega
        have hsub : C i₀ ⊆ A i₀ ∪ AllBad := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hle0)
        have hcard_le : ((C i₀).card : ℝ) ≤ ((A i₀).card : ℝ) + (AllBad.card : ℝ) := by
          have : (C i₀).card ≤ (A i₀).card + AllBad.card :=
            (card_le_card hsub).trans (card_union_le _ _)
          exact_mod_cast this
        have hpow_mono : (d - ε) ^ ((r + 1) * m) ≤ (d - ε) ^ t :=
          pow_le_pow_of_le_one hdε_pos.le hdε_le1 (by omega)
        have hAi0_le : ((A i₀).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAm i₀
        have hs_le : (s : ℝ) ≤ ((U i₀).card : ℝ) := by exact_mod_cast hUcard i₀
        have hcoef_pos : 0 ≤ (d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε := by
          by_contra hneg
          push Not at hneg
          have : ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * (s : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have hbig : (m : ℝ) < ((d - ε) ^ t - (r : ℝ) * ε) * ((U i₀).card : ℝ) := by
          calc (m : ℝ) < ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * (s : ℝ) := hs
            _ ≤ ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * ((U i₀).card : ℝ) :=
                mul_le_mul_of_nonneg_left hs_le hcoef_pos
            _ ≤ ((d - ε) ^ t - (r : ℝ) * ε) * ((U i₀).card : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        have hCi0 := hAcand i₀
        linarith
      obtain ⟨u, hu⟩ := hgood_ne
      rw [mem_sdiff, mem_union, not_or] at hu
      obtain ⟨huC, huA, huBad⟩ := hu
      have huU : u ∈ U i₀ := (mem_filter.mp huC).1
      have huAdj : ∀ j, j ≠ i₀ → ∀ v ∈ A j, G.Adj u v := (mem_filter.mp huC).2
      let A' : Fin (r + 1) → Finset (Fin n) := fun i => if i = i₀ then insert u (A i₀) else A i
      refine ⟨A', ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only [A']; split_ifs with h
        · rw [h]; exact insert_subset huU (hAU i₀)
        · exact hAU i
      · intro i; dsimp only [A']; split_ifs with h
        · rw [card_insert_of_notMem huA]; omega
        · exact hAm i
      · have h1 : ∑ i : Fin (r + 1), (A' i).card =
            (A' i₀).card + ∑ i ∈ univ.erase i₀, (A' i).card :=
          (add_sum_erase _ _ (mem_univ i₀)).symm
        have h2 : ∑ i : Fin (r + 1), (A i).card =
            (A i₀).card + ∑ i ∈ univ.erase i₀, (A i).card :=
          (add_sum_erase _ _ (mem_univ i₀)).symm
        have h3 : ∑ i ∈ univ.erase i₀, (A' i).card = ∑ i ∈ univ.erase i₀, (A i).card :=
          sum_congr rfl fun i hi => by simp [A', ne_of_mem_erase hi]
        rw [h1, h3]
        simp only [A', ↓reduceIte, card_insert_of_notMem huA]
        omega
      · intro i j hij a ha b hb
        dsimp only [A'] at ha hb
        by_cases hi : i = i₀
        · rw [hi] at hij ha
          simp only [↓reduceIte, if_neg hij.symm] at ha hb
          rcases mem_insert.mp ha with rfl | ha'
          · exact huAdj j hij.symm b hb
          · exact hAadj i₀ j hij a ha' b hb
        · by_cases hj : j = i₀
          · rw [hj] at hij hb
            simp only [if_neg hi, ↓reduceIte] at ha hb
            rcases mem_insert.mp hb with rfl | hb'
            · exact (huAdj i hi a ha).symm
            · exact hAadj i i₀ hij a ha b hb'
          · simp only [if_neg hi, if_neg hj] at ha hb
            exact hAadj i j hij a ha b hb
      · intro i
        by_cases hi : i = i₀
        · rw [hi]
          have hCeq : (U i₀).filter (fun w => ∀ j, j ≠ i₀ → ∀ v ∈ A' j, G.Adj w v) = C i₀ := by
            ext w
            simp only [C, mem_filter]
            refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hji => ?_
            simp [A', hji]
          rw [hCeq, pow_succ]
          calc (d - ε) ^ t * (d - ε) * ((U i₀).card : ℝ)
              ≤ (d - ε) ^ t * 1 * ((U i₀).card : ℝ) := by
                have : (d - ε) ^ t * (d - ε) ≤ (d - ε) ^ t * 1 :=
                  mul_le_mul_of_nonneg_left hdε_le1 (by positivity)
                exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
            _ = (d - ε) ^ t * ((U i₀).card : ℝ) := by ring
            _ ≤ ((C i₀).card : ℝ) := hAcand i₀
        · -- For i ≠ i₀, the new candidate set equals (C i).filter (G.Adj u)!
          have hCeq : (U i).filter (fun w => ∀ j, j ≠ i → ∀ v ∈ A' j, G.Adj w v) =
              (C i).filter (G.Adj u) := by
            ext w
            simp only [C, mem_filter]
            constructor
            · rintro ⟨hwU, hwA'⟩
              refine ⟨⟨hwU, fun j hji v hv => hwA' j hji v ?_⟩, ?_⟩
              · dsimp only [A']; split_ifs with h
                · rw [h] at hv; exact mem_insert_of_mem hv
                · exact hv
              · exact (hwA' i₀ (Ne.symm hi) u (by simp [A'])).symm
            · rintro ⟨⟨hwU, hwA⟩, hwu⟩
              refine ⟨hwU, fun j hji v hv => ?_⟩
              dsimp only [A'] at hv
              split_ifs at hv with h
              · rw [h] at hji
                rcases mem_insert.mp hv with rfl | hv'
                · exact hwu.symm
                · exact hwA i₀ hji v hv'
              · exact hwA j hji v hv
          rw [hCeq]
          have hu_not_Bad : u ∉ Bad i := fun h =>
            huBad (mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi, mem_univ _⟩, h⟩)
          have hdeg_ge : (d - ε) * ((C i).card : ℝ) ≤ (((C i).filter (G.Adj u)).card : ℝ) := by
            by_contra hlt
            push Not at hlt
            exact hu_not_Bad (mem_filter.mpr ⟨huU, hlt⟩)
          calc (d - ε) ^ (t + 1) * ((U i).card : ℝ)
              = (d - ε) * ((d - ε) ^ t * ((U i).card : ℝ)) := by rw [pow_succ]; ring
            _ ≤ (d - ε) * ((C i).card : ℝ) := mul_le_mul_of_nonneg_left (hAcand i) hdε_pos.le
            _ ≤ (((C i).filter (G.Adj u)).card : ℝ) := hdeg_ge
  obtain ⟨A, hAU, hAm, hAsum, hAadj, _⟩ := hstep ((r + 1) * m) le_rfl
  refine ⟨A, hAU, ?_, hAadj⟩
  intro i
  by_contra hne
  have hlt : (A i).card < m := lt_of_le_of_ne (hAm i) hne
  have hsum_lt : ∑ j : Fin (r + 1), (A j).card < ∑ _j : Fin (r + 1), m :=
    sum_lt_sum (fun j _ => hAm j) ⟨i, mem_univ i, hlt⟩
  simp at hsum_lt
  omega

/-- The reduced graph on the parts of a partition `P`: two distinct parts are adjacent iff they
are `ε`-uniform and have edge density `≥ d`. -/
def reducedGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset (Fin n))) (ε d : ℝ) : SimpleGraph P.parts where
  Adj U V := U ≠ V ∧ G.IsUniform ε U.val V.val ∧ d ≤ (G.edgeDensity U.val V.val : ℝ)
  symm := ⟨fun _ _ ⟨hne, hu, hd⟩ =>
    ⟨hne.symm, hu.symm, by rwa [SimpleGraph.edgeDensity_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ => hne rfl⟩

noncomputable instance reducedGraph.decidableRel {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (P : Finpartition (univ : Finset (Fin n))) (ε d : ℝ) :
    DecidableRel (reducedGraph G P ε d).Adj :=
  Classical.decRel _

/-- If `G` is `F`-free (where `F` is `(r+1)`-colorable), then the reduced graph is `K_{r+1}`-free
whenever each part of `P` is large enough. -/
lemma reducedGraph_cliqueFree {n m r : ℕ}
    {F : SimpleGraph (Fin m)} (col : F.Coloring (Fin (r + 1)))
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfree : ¬ ContainsCopy F G)
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    {ε d : ℝ} (hε : 0 < ε) (hεd : 2 * ε ≤ d) (hd1 : d ≤ 1)
    (hpow : ε ≤ (d - ε) ^ ((r + 1) * m))
    (hsize : (m : ℝ) < ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * ((n / P.parts.card : ℕ) : ℝ)) :
    (reducedGraph G P ε d).CliqueFree (r + 1) := by
  intro K hK
  let e : Fin (r + 1) ≃ K := (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hK.2)).symm
  let U : Fin (r + 1) → Finset (Fin n) := fun i => (e i).val.val
  have hUcard : ∀ i, n / P.parts.card ≤ (U i).card := fun i => by
    simpa [U] using hP.average_le_card_part (e i).val.prop
  have hUadj : ∀ i j, i ≠ j → G.IsUniform ε (U i) (U j) ∧ d ≤ (G.edgeDensity (U i) (U j) : ℝ) := by
    intro i j hij
    have hne : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
    have hadj : (reducedGraph G P ε d).Adj (e i).val (e j).val := hK.1 (e i).prop (e j).prop hne
    exact ⟨hadj.2.1, hadj.2.2⟩
  obtain ⟨S, _, hScard, hSadj⟩ := regularity_blowup_embedding G hε hεd hd1 U hUcard
    (fun i j hij => (hUadj i j hij).1) (fun i j hij => (hUadj i j hij).2) hpow hsize
  exact hfree (containsCopy_of_completeMultipartite col S (fun c => (hScard c).ge) hSadj)

/-- Upper bound on the number of ordered adjacent pairs in `G` that are NOT in `regularityReduced P ε d`. -/
lemma card_unreduced_adj_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (hUnif : P.IsUniform G ε)
    (hl : 1 ≤ P.parts.card) (hn : P.parts.card ≤ n) :
    let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      G.Adj p.1 p.2 ∧ ¬ (G.regularityReduced P ε d).Adj p.1 p.2)
    (Bad.card : ℝ) ≤ (4 / (P.parts.card : ℝ) + 4 * ε + 4 * d) * (n : ℝ) ^ 2 := by
  intro Bad
  have hsub : Bad ⊆ (P.nonUniforms G ε).biUnion (fun UV => UV.1 ×ˢ UV.2) ∪
      P.parts.biUnion offDiag ∪
      (P.sparsePairs G d).biUnion (fun UV => G.interedges UV.1 UV.2) := by
    rintro ⟨x, y⟩ hxy
    simp only [Bad, mem_filter, mem_product, mem_univ, true_and,
      SimpleGraph.regularityReduced_adj, not_and, not_exists, not_le] at hxy
    obtain ⟨hadj, hnot⟩ := hxy
    replace hnot := hnot hadj
    obtain ⟨U, hU, hx⟩ := P.exists_mem (mem_univ x)
    obtain ⟨V, hV, hy⟩ := P.exists_mem (mem_univ y)
    simp only [mem_union, mem_biUnion, mem_product, mem_offDiag, SimpleGraph.mem_interedges_iff]
    obtain rfl | hUV := eq_or_ne U V
    · exact Or.inl (Or.inr ⟨U, hU, hx, hy, G.ne_of_adj hadj⟩)
    · by_cases hu : G.IsUniform ε U V
      · exact Or.inr ⟨(U, V), by rw [Finpartition.mk_mem_sparsePairs]; exact ⟨hU, hV, hUV, hnot U hU V hV hx hy hUV hu⟩, hx, hy, hadj⟩
      · exact Or.inl (Or.inl ⟨(U, V), by rw [Finpartition.mk_mem_nonUniforms]; exact ⟨hU, hV, hUV, hu⟩, hx, hy⟩)
  have h1 : (Bad.card : ℝ) ≤
      (((P.nonUniforms G ε).biUnion (fun UV => UV.1 ×ˢ UV.2)).card : ℝ) +
      ((P.parts.biUnion offDiag).card : ℝ) +
      (((P.sparsePairs G d).biUnion (fun UV => G.interedges UV.1 UV.2)).card : ℝ) := by
    have hnat : Bad.card ≤
        ((P.nonUniforms G ε).biUnion (fun UV => UV.1 ×ˢ UV.2)).card +
        (P.parts.biUnion offDiag).card +
        ((P.sparsePairs G d).biUnion (fun UV => G.interedges UV.1 UV.2)).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast hnat
  have hn_pos : 0 < n := lt_of_lt_of_le hl hn
  have hA_ne : (univ : Finset (Fin n)).Nonempty := card_pos.mp (by simpa using hn_pos)
  have hterm1 : (((P.nonUniforms G ε).biUnion (fun UV => UV.1 ×ˢ UV.2)).card : ℝ) ≤
      4 * ε * (n : ℝ) ^ 2 := by
    have := hP.sum_nonUniforms_lt hA_ne hε hUnif
    simpa [card_univ, Fintype.card_fin] using this.le
  have hterm2 : ((P.parts.biUnion offDiag).card : ℝ) ≤ (4 / (P.parts.card : ℝ)) * (n : ℝ) ^ 2 := by
    have h0 := hP.card_biUnion_offDiag_le' (𝕜 := ℝ)
    simp only [card_univ, Fintype.card_fin] at h0
    have hMn : (P.parts.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hMpos : (0 : ℝ) < (P.parts.card : ℝ) := by positivity
    calc ((P.parts.biUnion offDiag).card : ℝ)
        ≤ (n : ℝ) * ((n : ℝ) + (P.parts.card : ℝ)) / (P.parts.card : ℝ) := h0
      _ ≤ (n : ℝ) * ((n : ℝ) + (n : ℝ)) / (P.parts.card : ℝ) := by gcongr
      _ ≤ (4 / (P.parts.card : ℝ)) * (n : ℝ) ^ 2 := by
          have : (n : ℝ) * ((n : ℝ) + (n : ℝ)) / (P.parts.card : ℝ) =
              (2 / (P.parts.card : ℝ)) * (n : ℝ) ^ 2 := by ring
          rw [this]
          have : (2 / (P.parts.card : ℝ)) ≤ 4 / (P.parts.card : ℝ) := by gcongr; norm_num
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hterm3 : (((P.sparsePairs G d).biUnion (fun UV => G.interedges UV.1 UV.2)).card : ℝ) ≤
      4 * d * (n : ℝ) ^ 2 := by
    have := hP.card_interedges_sparsePairs_le (G := G) hd
    simpa [card_univ, Fintype.card_fin] using this
  linarith

/-- Upper bound on `#(G.cliqueFinset k)` via the reduced graph `R` and unreduced pairs `Bad`. -/
lemma card_cliques_le_reduced {n k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition) (ε d : ℝ) :
    let R := reducedGraph G P ε d
    let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      G.Adj p.1 p.2 ∧ ¬ (G.regularityReduced P ε d).Adj p.1 p.2)
    (G.cliqueFinset k).card ≤
      (R.cliqueFinset k).card * (n / P.parts.card + 1) ^ k + Bad.card * n ^ (k - 2) := by
  classical
  intro R Bad
  let GoodCl := (G.cliqueFinset k).filter (fun K =>
    ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (G.regularityReduced P ε d).Adj x y)
  let BadCl := (G.cliqueFinset k).filter (fun K =>
    ¬ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (G.regularityReduced P ε d).Adj x y)
  have hsplit : G.cliqueFinset k = GoodCl ∪ BadCl := by
    ext K; simp only [GoodCl, BadCl, mem_union, mem_filter]; tauto
  rw [hsplit]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · -- Each K ∈ GoodCl maps to a k-clique Q ∈ R.cliqueFinset k via part(v)
    let partOf (v : Fin n) : P.parts :=
      ⟨P.part v, P.part_mem.mpr (mem_univ v)⟩
    have hmem_part : ∀ v : Fin n, v ∈ (partOf v).val := fun v => P.mem_part (mem_univ v)
    have hpart_unique : ∀ v : Fin n, ∀ U ∈ P.parts, v ∈ U → U = (partOf v).val := by
      intro v U hU hv
      exact P.eq_of_mem_parts hU (P.part_mem.mpr (mem_univ v)) hv (P.mem_part (mem_univ v))
    -- Fiber over each Q ∈ R.cliqueFinset k has size ≤ (n / M + 1)^k
    have hGood_sub : GoodCl ⊆ (R.cliqueFinset k).biUnion
        (fun Q => GoodCl.filter (fun K => K.image partOf = Q)) := by
      intro K hK
      have hK' := mem_filter.mp hK
      have hcl := mem_cliqueFinset_iff.mp hK'.1
      refine mem_biUnion.mpr ⟨K.image partOf, ?_, mem_filter.mpr ⟨hK, rfl⟩⟩
      rw [mem_cliqueFinset_iff]
      have hinj : Set.InjOn partOf (K : Set (Fin n)) := by
        intro x hx y hy hxy
        by_contra hne
        have hred := hK'.2 x hx y hy hne
        obtain ⟨_, U, hU, V, hV, hxU, hyV, hUV, _, _⟩ := hred
        have h1 := hpart_unique x U hU hxU
        have h2 := hpart_unique y V hV hyV
        exact hUV (h1.trans ((congrArg Subtype.val hxy).trans h2.symm))
      refine ⟨?_, ?_⟩
      · intro U hU V hV hUV
        rw [mem_coe, mem_image] at hU hV
        obtain ⟨x, hx, rfl⟩ := hU
        obtain ⟨y, hy, rfl⟩ := hV
        have hxy : x ≠ y := fun h => hUV (congrArg partOf h)
        have hred := hK'.2 x hx y hy hxy
        obtain ⟨_, U', hU', V', hV', hxU', hyV', _, hunif, hdens⟩ := hred
        have h1 := hpart_unique x U' hU' hxU'
        have h2 := hpart_unique y V' hV' hyV'
        exact show R.Adj (partOf x) (partOf y) from ⟨hUV, h1 ▸ h2 ▸ hunif, h1 ▸ h2 ▸ hdens⟩
      · rw [card_image_of_injOn hinj, hcl.2]
    calc GoodCl.card
        ≤ ∑ Q ∈ R.cliqueFinset k, (GoodCl.filter (fun K => K.image partOf = Q)).card :=
          (card_le_card hGood_sub).trans card_biUnion_le
      _ ≤ ∑ _Q ∈ R.cliqueFinset k, (n / P.parts.card + 1) ^ k := by
          refine sum_le_sum fun Q hQ => ?_
          have hQcard : Q.card = k := (mem_cliqueFinset_iff.mp hQ).2
          -- Every K in the fiber picks 1 vertex from each U ∈ Q!
          let piSet : Finset (∀ U : P.parts, U ∈ Q → Fin n) := Q.pi (fun U => U.val)
          have hfiber_le : (GoodCl.filter (fun K => K.image partOf = Q)).card ≤ piSet.card := by
            -- Inject K into Q.pi by picking the unique vertex of K in U!
            have hex : ∀ K ∈ GoodCl.filter (fun K => K.image partOf = Q),
                ∀ U ∈ Q, ∃ x ∈ K, partOf x = U := fun K hK U hU => by
              have himg := (mem_filter.mp hK).2
              rw [← himg] at hU
              exact mem_image.mp hU
            let toPi : Finset (Fin n) → (∀ U : P.parts, U ∈ Q → Fin n) := fun K U hU =>
              if h : ∃ x ∈ K, partOf x = U then h.choose else ⟨0, by
                have hQne : Q.Nonempty := card_pos.mp (by omega)
                obtain ⟨U0, hU0⟩ := hQne
                have hU0ne := P.nonempty_of_mem_parts U0.prop
                obtain ⟨v, _⟩ := hU0ne
                exact Nat.zero_lt_of_lt v.isLt⟩
            refine card_le_card_of_injOn toPi ?_ ?_
            · intro K hK
              rw [mem_coe] at hK ⊢
              rw [mem_pi]
              intro U hU
              have h := hex K hK U hU
              dsimp only [toPi]
              rw [dif_pos h]
              have hspec := h.choose_spec
              have hm := hmem_part h.choose
              rwa [hspec.2] at hm
            · intro K1 h1 K2 h2 heq
              rw [mem_coe] at h1 h2
              have hK1 := mem_filter.mp h1; have hK2 := mem_filter.mp h2
              have hcl1 := (mem_cliqueFinset_iff.mp (mem_filter.mp hK1.1).1).2
              have hcl2 := (mem_cliqueFinset_iff.mp (mem_filter.mp hK2.1).1).2
              -- Each U ∈ Q contains at most one vertex of K1 (since #K1 = #Q = #(K1.image partOf))
              have hinj1 : Set.InjOn partOf (K1 : Set (Fin n)) :=
                injOn_of_card_image_eq (by rw [hK1.2, hQcard, hcl1])
              have hinj2 : Set.InjOn partOf (K2 : Set (Fin n)) :=
                injOn_of_card_image_eq (by rw [hK2.2, hQcard, hcl2])
              ext x
              constructor <;> intro hx
              · have hU : partOf x ∈ Q := hK1.2 ▸ mem_image_of_mem partOf hx
                have he1 := hex K1 h1 (partOf x) hU
                have he2 := hex K2 h2 (partOf x) hU
                have hfun := congrFun (congrFun heq (partOf x)) hU
                dsimp only [toPi] at hfun
                rw [dif_pos he1, dif_pos he2] at hfun
                have hx1 : he1.choose = x := hinj1 he1.choose_spec.1 hx he1.choose_spec.2
                rw [← hx1, hfun]
                exact he2.choose_spec.1
              · have hU : partOf x ∈ Q := hK2.2 ▸ mem_image_of_mem partOf hx
                have he1 := hex K1 h1 (partOf x) hU
                have he2 := hex K2 h2 (partOf x) hU
                have hfun := congrFun (congrFun heq (partOf x)) hU
                dsimp only [toPi] at hfun
                rw [dif_pos he1, dif_pos he2] at hfun
                have hx2 : he2.choose = x := hinj2 he2.choose_spec.1 hx he2.choose_spec.2
                rw [← hx2, ← hfun]
                exact he1.choose_spec.1
          calc (GoodCl.filter (fun K => K.image partOf = Q)).card
              ≤ piSet.card := hfiber_le
            _ = ∏ U ∈ Q, U.val.card := card_pi Q (fun U => U.val)
            _ ≤ ∏ _U ∈ Q, (n / P.parts.card + 1) := by
                refine prod_le_prod' fun U _ => ?_
                simpa [card_univ, Fintype.card_fin] using hP.card_part_le_average_add_one U.prop
            _ = (n / P.parts.card + 1) ^ k := by rw [prod_const, hQcard]
      _ = (R.cliqueFinset k).card * (n / P.parts.card + 1) ^ k := by rw [sum_const, smul_eq_mul]
  · -- Each K ∈ BadCl contains some pair (x, y) ∈ Bad, plus k - 2 other vertices
    have hBad_sub : BadCl ⊆ Bad.biUnion
        (fun p => ((univ : Finset (Fin n)).powersetCard (k - 2)).image
          (fun T => insert p.1 (insert p.2 T))) := by
      intro K hK
      have hK' := mem_filter.mp hK
      have hcl := mem_cliqueFinset_iff.mp hK'.1
      have hnot := hK'.2
      push Not at hnot
      obtain ⟨x, hx, y, hy, hxy, hnotred⟩ := hnot
      refine mem_biUnion.mpr ⟨(x, y), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, hcl.1 hx hy hxy, hnotred⟩
      · refine mem_image.mpr ⟨(K.erase x).erase y, ?_, ?_⟩
        · rw [mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          have hy_ex : y ∈ K.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
          rw [card_erase_of_mem hy_ex, card_erase_of_mem hx, hcl.2]; omega
        · have hy_ex : y ∈ K.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
          rw [insert_erase hy_ex, insert_erase hx]
    calc BadCl.card
        ≤ ∑ p ∈ Bad, (((univ : Finset (Fin n)).powersetCard (k - 2)).image
            (fun T => insert p.1 (insert p.2 T))).card :=
          (card_le_card hBad_sub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ Bad, n ^ (k - 2) := by
          refine sum_le_sum fun _ _ => card_image_le.trans ?_
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact Nat.choose_le_pow n (k - 2)
      _ = Bad.card * n ^ (k - 2) := by rw [sum_const, smul_eq_mul]

/-- Number of transversal `k`-sets across a pairwise disjoint family `A : Fin r → Finset V`
equals `∑_{I ∈ univ.powersetCard k} ∏_{i ∈ I} (A i).card`. -/
lemma card_transversal_sets {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ}
    (A : Fin r → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcov : ∀ v : V, ∃ i : Fin r, v ∈ A i) :
    ((univ.powersetCard k).filter (fun K => ∀ i : Fin r, (K ∩ A i).card ≤ 1)).card =
      ∑ I ∈ (univ : Finset (Fin r)).powersetCard k, ∏ i ∈ I, (A i).card := by
  classical
  let T := (univ.powersetCard k).filter (fun K => ∀ i : Fin r, (K ∩ A i).card ≤ 1)
  -- Assign each vertex its unique part index
  let idx (v : V) : Fin r := (hcov v).choose
  have hmem_idx : ∀ v : V, v ∈ A (idx v) := fun v => (hcov v).choose_spec
  have hidx_eq : ∀ v : V, ∀ i : Fin r, v ∈ A i → idx v = i := by
    intro v i hv
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj (idx v) i hne) (hmem_idx v) hv
  -- Partition T by `K.image idx`
  have hpart : T = ((univ : Finset (Fin r)).powersetCard k).biUnion
      (fun I => T.filter (fun K => K.image idx = I)) := by
    ext K
    simp only [mem_biUnion, mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · intro hK
      have hK' := mem_filter.mp hK
      have hKc : K.card = k := (mem_powersetCard.mp hK'.1).2
      refine ⟨K.image idx, ?_, hK, rfl⟩
      have hinj : Set.InjOn idx (K : Set V) := by
        intro x hx y hy hxy
        by_contra hne
        have h1 : x ∈ K ∩ A (idx x) := mem_inter.mpr ⟨hx, hmem_idx x⟩
        have h2 : y ∈ K ∩ A (idx x) := mem_inter.mpr ⟨hy, hxy ▸ hmem_idx y⟩
        have hle := hK'.2 (idx x)
        have hge : 2 ≤ (K ∩ A (idx x)).card := by
          have : ({x, y} : Finset V) ⊆ K ∩ A (idx x) := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact h1
            · rw [mem_singleton.mp hz]; exact h2
          calc 2 = ({x, y} : Finset V).card := (card_pair hne).symm
            _ ≤ (K ∩ A (idx x)).card := card_le_card this
        omega
      rw [card_image_of_injOn hinj, hKc]
    · rintro ⟨_, _, hK, _⟩; exact hK
  have hdisj_bi : Set.PairwiseDisjoint
      ((univ : Finset (Fin r)).powersetCard k : Set (Finset (Fin r)))
      (fun I => T.filter (fun K => K.image idx = I)) := by
    intro I1 _ I2 _ hne
    exact Finset.disjoint_left.mpr fun K h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  change T.card = _
  rw [hpart, card_biUnion hdisj_bi]
  refine sum_congr rfl fun I hI => ?_
  have hIcard : I.card = k := (mem_powersetCard.mp hI).2
  -- Bijection between `T.filter (K.image idx = I)` and `I.pi A`
  rw [← card_pi I A]
  refine card_nbij (fun f => I.attach.image (fun i => f i.val i.prop)) ?_ ?_ ?_ |>.symm
  · intro f hf
    rw [mem_coe] at hf ⊢
    rw [mem_pi] at hf
    have hfinj : Function.Injective (fun i : {i // i ∈ I} => f i.val i.prop) := by
      intro i1 i2 heq
      dsimp only at heq
      have h1 : f i1.val i1.prop ∈ A i1.val := hf i1.val i1.prop
      have h2 : f i2.val i2.prop ∈ A i2.val := hf i2.val i2.prop
      have heq_idx : i1.val = i2.val :=
        (hidx_eq _ _ h1).symm.trans (by rw [heq]; exact hidx_eq _ _ h2)
      exact Subtype.ext heq_idx
    simp only [T, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [card_image_of_injective _ hfinj, card_attach, hIcard]
    · intro j
      refine card_le_one.mpr fun x hx y hy => ?_
      rw [mem_inter, mem_image] at hx hy
      obtain ⟨⟨i1, hi1⟩, _, rfl⟩ := hx.1
      obtain ⟨⟨i2, hi2⟩, _, rfl⟩ := hy.1
      have e1 : i1 = j := (hidx_eq _ _ (hf i1 hi1)).symm.trans (hidx_eq _ _ hx.2)
      have e2 : i2 = j := (hidx_eq _ _ (hf i2 hi2)).symm.trans (hidx_eq _ _ hy.2)
      subst e1; subst e2; rfl
    · ext j
      simp only [mem_image]
      constructor
      · rintro ⟨v, ⟨⟨i, hi⟩, _, rfl⟩, rfl⟩
        rwa [hidx_eq _ _ (hf i hi)]
      · intro hj
        exact ⟨f j hj, ⟨⟨j, hj⟩, mem_attach _ _, rfl⟩, hidx_eq _ _ (hf j hj)⟩
  · intro f1 h1 f2 h2 heq
    rw [mem_coe, mem_pi] at h1 h2
    dsimp only at heq
    funext i hi
    have hm1 : f1 i hi ∈ I.attach.image (fun j => f1 j.val j.prop) :=
      mem_image.mpr ⟨⟨i, hi⟩, mem_attach _ _, rfl⟩
    rw [heq] at hm1
    obtain ⟨⟨j, hj⟩, _, hfj⟩ := mem_image.mp hm1
    have hij : j = i := (hidx_eq _ _ (h2 j hj)).symm.trans (by rw [hfj]; exact hidx_eq _ _ (h1 i hi))
    subst hij
    exact hfj.symm
  · intro K hK
    rw [mem_coe] at hK
    have hK' := mem_filter.mp hK
    have hKT := mem_filter.mp hK'.1
    have hex : ∀ i ∈ I, ∃ v ∈ K, idx v = i := fun i hi => by
      have hm : i ∈ K.image idx := hK'.2.symm ▸ hi
      exact mem_image.mp hm
    let f : ∀ i : Fin r, i ∈ I → V := fun i hi => (hex i hi).choose
    refine ⟨f, ?_, ?_⟩
    · rw [mem_coe, mem_pi]
      intro i hi
      have hspec := (hex i hi).choose_spec
      have hm := hmem_idx (hex i hi).choose
      rwa [hspec.2] at hm
    · ext v
      simp only [mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (hex i hi).choose_spec.1
      · intro hv
        have hi : idx v ∈ I := hK'.2 ▸ mem_image_of_mem idx hv
        refine ⟨idx v, hi, ?_⟩
        have hspec := (hex (idx v) hi).choose_spec
        have hm := hmem_idx (hex (idx v) hi).choose
        rw [hspec.2] at hm
        have h1 : f (idx v) hi ∈ K ∩ A (idx v) := mem_inter.mpr ⟨hspec.1, hm⟩
        have h2 : v ∈ K ∩ A (idx v) := mem_inter.mpr ⟨hv, hmem_idx v⟩
        exact card_le_one.mp (hKT.2 (idx v)) _ h1 _ h2

/-- Missing cross edges bound from stability of `B`:
if `B` has `≥ (C(r, k)/r^k - η) * n^k` `k`-cliques and `≤ δ_int * n^2` ordered internal edges
with respect to a partition `A : Fin r → Finset (Fin n)` whose parts all have size `≥ n / (2 * r)`,
then the number of ordered missing cross edges is at most `k^2 * (2*r)^(k-2) * (η + δ_int) * n^2`. -/
lemma missing_cross_edges_bound {n r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (A : Fin r → Finset (Fin n))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcov : ∀ v : Fin n, ∃ i : Fin r, v ∈ A i)
    (hpart_ge : ∀ i : Fin r, (n : ℝ) / (2 * (r : ℝ)) ≤ ((A i).card : ℝ))
    {η δ_int : ℝ}
    (hesym_le : esym univ (fun i : Fin r => ((A i).card : ℝ)) k
      ≤ (r.choose k : ℝ) * ((n : ℝ) / (r : ℝ)) ^ k)
    (hcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k ≤ ((B.cliqueFinset k).card : ℝ))
    (hint : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ)
      ≤ δ_int * (n : ℝ) ^ 2) :
    (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ)
      ≤ (k : ℝ) ^ 2 * (2 * (r : ℝ)) ^ (k - 2) * (η + δ_int) * (n : ℝ) ^ 2 := by
  classical
  have hr : 0 < r := by omega
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let IntE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)
  let MissE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)
  let TransK := ((univ : Finset (Fin n)).powersetCard k).filter
    (fun K => ∀ i : Fin r, (K ∩ A i).card ≤ 1)
  -- Step 1: Non-transversal cliques of B have size ≤ IntE.card * n^(k - 2)
  have hNonTrans : ((B.cliqueFinset k) \ TransK).card ≤ IntE.card * n ^ (k - 2) := by
    have hsub : (B.cliqueFinset k) \ TransK ⊆
        IntE.biUnion (fun p => ((univ : Finset (Fin n)).powersetCard (k - 2)).image
          (fun S => insert p.1 (insert p.2 S))) := by
      intro K hK
      rw [mem_sdiff] at hK
      have hclK := mem_cliqueFinset_iff.mp hK.1
      have hnt : ¬ (∀ i : Fin r, (K ∩ A i).card ≤ 1) := fun h =>
        hK.2 (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hclK.2⟩, h⟩)
      push Not at hnt
      obtain ⟨i, hi⟩ := hnt
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hi
      rw [mem_inter] at hx hy
      refine mem_biUnion.mpr ⟨(x, y), ?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, hclK.1 hx.1 hy.1 hxy, i, hx.2, hy.2⟩
      · refine mem_image.mpr ⟨(K.erase x).erase y, ?_, ?_⟩
        · rw [mem_powersetCard]
          refine ⟨subset_univ _, ?_⟩
          have hy_ex : y ∈ K.erase x := mem_erase.mpr ⟨hxy.symm, hy.1⟩
          rw [card_erase_of_mem hy_ex, card_erase_of_mem hx.1, hclK.2]; omega
        · have hy_ex : y ∈ K.erase x := mem_erase.mpr ⟨hxy.symm, hy.1⟩
          rw [insert_erase hy_ex, insert_erase hx.1]
    calc ((B.cliqueFinset k) \ TransK).card
        ≤ ∑ p ∈ IntE, (((univ : Finset (Fin n)).powersetCard (k - 2)).image
            (fun S => insert p.1 (insert p.2 S))).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ IntE, n ^ (k - 2) := by
          refine sum_le_sum fun _ _ => card_image_le.trans ?_
          rw [card_powersetCard, card_univ, Fintype.card_fin]
          exact Nat.choose_le_pow n (k - 2)
      _ = IntE.card * n ^ (k - 2) := by rw [sum_const, smul_eq_mul]
  -- Step 2: #(TransK \ B.cliqueFinset k) ≤ (η + δ_int) * n^k
  let MissCl := TransK \ B.cliqueFinset k
  have hTrans_le : (TransK.card : ℝ) ≤ ((r.choose k : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ k := by
    have hcard := card_transversal_sets (k := k) A hdisj hcov
    have hcardR : (TransK.card : ℝ) = esym univ (fun i : Fin r => ((A i).card : ℝ)) k := by
      unfold esym
      rw [hcard]
      push_cast
      rfl
    rw [hcardR]
    calc esym univ (fun i : Fin r => ((A i).card : ℝ)) k
        ≤ (r.choose k : ℝ) * ((n : ℝ) / (r : ℝ)) ^ k := hesym_le
      _ = ((r.choose k : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ k := by rw [div_pow]; ring
  have hMissCl_le : (MissCl.card : ℝ) ≤ (η + δ_int) * (n : ℝ) ^ k := by
    have hnat : MissCl.card + (B.cliqueFinset k).card ≤
        TransK.card + ((B.cliqueFinset k) \ TransK).card := by
      have h1 : (B.cliqueFinset k).card =
          ((B.cliqueFinset k) ∩ TransK).card + ((B.cliqueFinset k) \ TransK).card := by
        rw [add_comm, card_sdiff_add_card_inter]
      have h2 : TransK.card =
          MissCl.card + ((B.cliqueFinset k) ∩ TransK).card := by
        rw [inter_comm, card_sdiff_add_card_inter]
      omega
    have hR : (MissCl.card : ℝ) + ((B.cliqueFinset k).card : ℝ) ≤
        (TransK.card : ℝ) + (((B.cliqueFinset k) \ TransK).card : ℝ) := by exact_mod_cast hnat
    have hNT_R : (((B.cliqueFinset k) \ TransK).card : ℝ) ≤ δ_int * (n : ℝ) ^ k := by
      have h1 : (((B.cliqueFinset k) \ TransK).card : ℝ) ≤ (IntE.card : ℝ) * (n : ℝ) ^ (k - 2) := by
        exact_mod_cast hNonTrans
      have hnk : (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) = (n : ℝ) ^ k := by
        rw [← pow_add]; congr 1; omega
      calc (((B.cliqueFinset k) \ TransK).card : ℝ)
          ≤ (IntE.card : ℝ) * (n : ℝ) ^ (k - 2) := h1
        _ ≤ (δ_int * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 2) :=
            mul_le_mul_of_nonneg_right hint (by positivity)
        _ = δ_int * (n : ℝ) ^ k := by rw [mul_assoc, hnk]
    linarith [hR, hTrans_le, hcl, hNT_R]
  -- Step 3: Double count pairs (p ∈ MissE, K ∈ MissCl) with p.1 ∈ K ∧ p.2 ∈ K
  let Pairs := (MissE ×ˢ MissCl).filter (fun q => q.1.1 ∈ q.2 ∧ q.1.2 ∈ q.2)
  -- Upper bound on Pairs.card: ≤ k^2 * MissCl.card
  have hPairs_upper : (Pairs.card : ℝ) ≤ (k : ℝ) ^ 2 * (MissCl.card : ℝ) := by
    have hnat : Pairs.card ≤ MissCl.card * (k * k) := by
      have h1 : Pairs.card = ∑ K ∈ MissCl, (MissE.filter (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card := by
        rw [card_eq_sum_ones, sum_filter, sum_product_right]
        refine sum_congr rfl fun K _ => ?_
        rw [card_eq_sum_ones, ← sum_filter]
      rw [h1]
      calc ∑ K ∈ MissCl, (MissE.filter (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card
          ≤ ∑ K ∈ MissCl, (K ×ˢ K).card := by
            refine sum_le_sum fun K _ => card_le_card fun p hp => ?_
            exact mem_product.mpr (mem_filter.mp hp).2
        _ = ∑ _K ∈ MissCl, (k * k) := by
            refine sum_congr rfl fun K hK => ?_
            have hKc : K.card = k := (mem_powersetCard.mp (mem_filter.mp (mem_sdiff.mp hK).1).1).2
            rw [card_product, hKc]
        _ = MissCl.card * (k * k) := by rw [sum_const, smul_eq_mul]
    have hR : (Pairs.card : ℝ) ≤ (MissCl.card : ℝ) * ((k : ℝ) * (k : ℝ)) := by exact_mod_cast hnat
    linarith [show (MissCl.card : ℝ) * ((k : ℝ) * (k : ℝ)) = (k : ℝ) ^ 2 * (MissCl.card : ℝ) by ring]
  -- Lower bound on Pairs.card: ≥ MissE.card * (n / (2 * r))^(k - 2)
  have hPairs_lower : (MissE.card : ℝ) * ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2) ≤ (Pairs.card : ℝ) := by
    have h1 : Pairs.card = ∑ p ∈ MissE, (MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card := by
      rw [card_eq_sum_ones, sum_filter, sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [card_eq_sum_ones, ← sum_filter]
    have h1R : (Pairs.card : ℝ) = ∑ p ∈ MissE, ((MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) := by
      exact_mod_cast h1
    rw [h1R]
    calc (MissE.card : ℝ) * ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2)
        = ∑ _p ∈ MissE, ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ MissE, ((MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hnadj, i, j, hij, hxi, hyj⟩ := (mem_filter.mp hp).2
          -- Pick a subset I₀ of univ \ {i, j} of size k - 2
          have hrem : k - 2 ≤ (univ \ ({i, j} : Finset (Fin r))).card := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hij]
            omega
          obtain ⟨I₀, hI₀_sub, hI₀_card⟩ := exists_subset_card_eq hrem
          have hi_not : i ∉ I₀ := fun hm => by
            have := hI₀_sub hm; simp at this
          have hj_not : j ∉ I₀ := fun hm => by
            have := hI₀_sub hm; simp at this
          -- Inject I₀.pi A into MissCl.filter (p.1 ∈ K ∧ p.2 ∈ K)
          let build : (∀ ℓ : Fin r, ℓ ∈ I₀ → Fin n) → Finset (Fin n) := fun f =>
            insert p.1 (insert p.2 (I₀.attach.image (fun ℓ => f ℓ.val ℓ.prop)))
          have hcard_ge : (I₀.pi A).card ≤ (MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card := by
            refine card_le_card_of_injOn build ?_ ?_
            · intro f hf
              rw [mem_coe] at hf ⊢
              rw [mem_pi] at hf
              have hxy : p.1 ≠ p.2 := fun h =>
                Finset.disjoint_left.mp (hdisj i j hij) hxi (h ▸ hyj)
              have hx_not : p.1 ∉ I₀.attach.image (fun ℓ => f ℓ.val ℓ.prop) := by
                intro hm; obtain ⟨⟨ℓ, hℓ⟩, _, hfl⟩ := mem_image.mp hm
                have hne : ℓ ≠ i := fun h => hi_not (h ▸ hℓ)
                exact Finset.disjoint_left.mp (hdisj ℓ i hne) (hf ℓ hℓ) (hfl ▸ hxi)
              have hy_not : p.2 ∉ I₀.attach.image (fun ℓ => f ℓ.val ℓ.prop) := by
                intro hm; obtain ⟨⟨ℓ, hℓ⟩, _, hfl⟩ := mem_image.mp hm
                have hne : ℓ ≠ j := fun h => hj_not (h ▸ hℓ)
                exact Finset.disjoint_left.mp (hdisj ℓ j hne) (hf ℓ hℓ) (hfl ▸ hyj)
              have hfinj : Function.Injective (fun ℓ : {ℓ // ℓ ∈ I₀} => f ℓ.val ℓ.prop) := by
                intro a b heq
                dsimp only at heq
                by_contra hne
                have hne' : a.val ≠ b.val := fun h => hne (Subtype.ext h)
                have h1 : f a.val a.prop ∈ A a.val := hf a.val a.prop
                have h2 : f b.val b.prop ∈ A b.val := hf b.val b.prop
                rw [← heq] at h2
                exact Finset.disjoint_left.mp (hdisj a.val b.val hne') h1 h2
              have hcard_b : (build f).card = k := by
                dsimp only [build]
                rw [card_insert_of_notMem (by simp [hxy, hx_not]), card_insert_of_notMem hy_not,
                  card_image_of_injective _ hfinj, card_attach, hI₀_card]
                omega
              refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
                ⟨subset_univ _, hcard_b⟩, ?_⟩, ?_⟩, mem_insert_self _ _,
                mem_insert_of_mem (mem_insert_self _ _)⟩
              · intro c
                refine card_le_one.mpr fun a ha b hb => ?_
                rw [mem_inter] at ha hb
                have huniq : ∀ z ∈ build f, z ∈ A c →
                    (c = i ∧ z = p.1) ∨ (c = j ∧ z = p.2) ∨
                    (∃ hc : c ∈ I₀, z = f c hc) := by
                  intro z hz hzc
                  dsimp only [build] at hz
                  rcases mem_insert.mp hz with rfl | hz
                  · left
                    refine ⟨?_, rfl⟩
                    by_contra hne
                    exact Finset.disjoint_left.mp (hdisj c i hne) hzc hxi
                  · rcases mem_insert.mp hz with rfl | hz
                    · right; left
                      refine ⟨?_, rfl⟩
                      by_contra hne
                      exact Finset.disjoint_left.mp (hdisj c j hne) hzc hyj
                    · right; right
                      obtain ⟨⟨ℓ, hℓ⟩, _, rfl⟩ := mem_image.mp hz
                      have hce : c = ℓ := by
                        by_contra hne
                        exact Finset.disjoint_left.mp (hdisj c ℓ hne) hzc (hf ℓ hℓ)
                      subst hce
                      exact ⟨hℓ, rfl⟩
                rcases huniq a ha.1 ha.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hc, rfl⟩ <;>
                rcases huniq b hb.1 hb.2 with ⟨hc2, rfl⟩ | ⟨hc2, rfl⟩ | ⟨hc2, rfl⟩
                · rfl
                · exact (hij hc2).elim
                · exact (hi_not hc2).elim
                · exact (hij hc2.symm).elim
                · rfl
                · exact (hj_not hc2).elim
                · exact (hi_not (hc2 ▸ hc)).elim
                · exact (hj_not (hc2 ▸ hc)).elim
                · rfl
              · intro hclB
                have hcl' := (mem_cliqueFinset_iff.mp hclB).1
                exact hnadj (hcl' (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hxy)
            · intro f1 h1 f2 h2 heq
              rw [mem_coe, mem_pi] at h1 h2
              funext ℓ hℓ
              have hm1 : f1 ℓ hℓ ∈ build f1 :=
                mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨⟨ℓ, hℓ⟩, mem_attach _ _, rfl⟩))
              rw [heq] at hm1
              dsimp only [build] at hm1
              rcases mem_insert.mp hm1 with h | hm1
              · exact (Finset.disjoint_left.mp (hdisj ℓ i (fun e => hi_not (e ▸ hℓ)))
                  (h1 ℓ hℓ) (h ▸ hxi)).elim
              · rcases mem_insert.mp hm1 with h | hm1
                · exact (Finset.disjoint_left.mp (hdisj ℓ j (fun e => hj_not (e ▸ hℓ)))
                    (h1 ℓ hℓ) (h ▸ hyj)).elim
                · obtain ⟨⟨ℓ', hℓ'⟩, _, hfl⟩ := mem_image.mp hm1
                  dsimp only at hfl
                  have hll : ℓ' = ℓ := by
                    by_contra hne
                    exact Finset.disjoint_left.mp (hdisj ℓ' ℓ hne) (h2 ℓ' hℓ') (hfl ▸ h1 ℓ hℓ)
                  subst hll
                  exact hfl.symm
          have hcard_geR : ((I₀.pi A).card : ℝ) ≤
              ((MissCl.filter (fun K => p.1 ∈ K ∧ p.2 ∈ K)).card : ℝ) := by exact_mod_cast hcard_ge
          refine le_trans ?_ hcard_geR
          rw [card_pi, Nat.cast_prod]
          calc ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2)
              = ∏ _ℓ ∈ I₀, ((n : ℝ) / (2 * (r : ℝ))) := by rw [prod_const, hI₀_card]
            _ ≤ ∏ ℓ ∈ I₀, ((A ℓ).card : ℝ) := prod_le_prod (fun _ _ => by positivity) (fun ℓ _ => hpart_ge ℓ)
  -- Combine upper and lower bounds on Pairs.card
  have hcomb : (MissE.card : ℝ) * ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2) ≤
      (k : ℝ) ^ 2 * ((η + δ_int) * (n : ℝ) ^ k) :=
    hPairs_lower.trans (hPairs_upper.trans (mul_le_mul_of_nonneg_left hMissCl_le (by positivity)))
  have hden_pos : 0 < ((n : ℝ) / (2 * (r : ℝ))) ^ (k - 2) := by positivity
  rw [← le_div_iff₀ hden_pos] at hcomb
  refine hcomb.trans_eq ?_
  have hnk : (n : ℝ) ^ k = (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hnk, div_pow]
  field_simp

/-- Balanced part sizes from a near-Turán coloring of a graph `R`. -/
lemma balanced_classes_of_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj] {r : ℕ} (hr : 1 ≤ r)
    (col : V → Fin r) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmono : (monoEdges R col : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 2)
    (hedge : (((r - 1 : ℝ) / (2 * (r : ℝ))) - δ) * (Fintype.card V : ℝ) ^ 2
      ≤ (R.edgeFinset.card : ℝ)) :
    ∀ i : Fin r,
      |(((univ.filter (fun v : V => col v = i)).card : ℝ) - (Fintype.card V : ℝ) / (r : ℝ))|
        ≤ 2 * Real.sqrt δ * (Fintype.card V : ℝ) := by
  let M : ℝ := Fintype.card V
  let C : Fin r → Finset V := fun i => univ.filter (fun v => col v = i)
  have hcross_ge : 2 * ((R.edgeFinset.card : ℝ) - (monoEdges R col : ℝ)) ≤
      M ^ 2 - ∑ i : Fin r, ((C i).card : ℝ) ^ 2 := by
    let AdjAll := (univ ×ˢ univ).filter (fun p : V × V => R.Adj p.1 p.2)
    let AdjMono := (univ ×ˢ univ).filter (fun p : V × V => R.Adj p.1 p.2 ∧ col p.1 = col p.2)
    let AdjCross := (univ ×ˢ univ).filter (fun p : V × V => R.Adj p.1 p.2 ∧ col p.1 ≠ col p.2)
    let AllCross := (univ ×ˢ univ).filter (fun p : V × V => col p.1 ≠ col p.2)
    let AllMono := (univ ×ˢ univ).filter (fun p : V × V => col p.1 = col p.2)
    have h1 : AdjAll.card = AdjMono.card + AdjCross.card := by
      have hp : AdjAll = AdjMono ∪ AdjCross := by
        ext ⟨u, v⟩; simp only [AdjAll, AdjMono, AdjCross, mem_union, mem_filter, mem_product,
          mem_univ, true_and]; by_cases h : col u = col v <;> tauto
      have hd : Disjoint AdjMono AdjCross := Finset.disjoint_left.mpr fun p h1 h2 =>
        (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
      rw [hp, card_union_of_disjoint hd]
    have h2 : AdjCross.card ≤ AllCross.card := card_le_card fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
    have h3 : AllCross.card + AllMono.card = Fintype.card V * Fintype.card V := by
      have hp : (univ : Finset (V × V)) = AllCross ∪ AllMono := by
        ext ⟨u, v⟩; simp only [AllCross, AllMono, mem_union, mem_filter, mem_product, mem_univ,
          true_and]; tauto
      have hd : Disjoint AllCross AllMono := Finset.disjoint_left.mpr fun p h1 h2 =>
        (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hcard : (univ : Finset (V × V)).card = Fintype.card V * Fintype.card V := by
        rw [card_univ, Fintype.card_prod]
      rw [← hcard, hp, card_union_of_disjoint hd]
    have h4 : AllMono.card = ∑ i : Fin r, (C i).card * (C i).card := by
      have hp : AllMono = univ.biUnion (fun i : Fin r => C i ×ˢ C i) := by
        ext ⟨u, v⟩
        simp only [AllMono, C, mem_filter, mem_product, mem_univ, true_and, mem_biUnion]
        exact ⟨fun h => ⟨col u, rfl, h.symm⟩, fun ⟨i, h1, h2⟩ => h1.trans h2.symm⟩
      have hd : Set.PairwiseDisjoint (univ : Finset (Fin r)) (fun i => C i ×ˢ C i) := by
        intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun p h1 h2 =>
          hij ((mem_filter.mp (mem_product.mp h1).1).2.symm.trans (mem_filter.mp (mem_product.mp h2).1).2)
      rw [hp, card_biUnion hd]
      exact sum_congr rfl fun i _ => card_product (C i) (C i)
    have hE : AdjAll.card = 2 * R.edgeFinset.card := card_adj_ordered_eq_two_mul R
    have hM_ord : AdjMono.card = 2 * monoEdges R col := card_mono_ordered_eq_two_mul R col
    have hnat : 2 * R.edgeFinset.card + ∑ i : Fin r, (C i).card * (C i).card ≤
        2 * monoEdges R col + Fintype.card V * Fintype.card V := by omega
    have hR : 2 * (R.edgeFinset.card : ℝ) + ∑ i : Fin r, ((C i).card : ℝ) ^ 2 ≤
        2 * (monoEdges R col : ℝ) + M ^ 2 := by
      have : (2 * R.edgeFinset.card + ∑ i : Fin r, (C i).card * (C i).card : ℝ) ≤
          (2 * monoEdges R col + Fintype.card V * Fintype.card V : ℝ) := by exact_mod_cast hnat
      push_cast at this
      simp_rw [sq]
      linarith
    linarith
  have hsumC : ∑ i : Fin r, ((C i).card : ℝ) = M := by
    have hnat : ∑ i : Fin r, (C i).card = Fintype.card V := by
      rw [← card_biUnion]
      · congr 1; ext v; simp [C]
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun v h1 h2 =>
          hij ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    dsimp only [M]; exact_mod_cast hnat
  have hvar : ∑ i : Fin r, (((C i).card : ℝ) - M / (r : ℝ)) ^ 2 =
      (∑ i : Fin r, ((C i).card : ℝ) ^ 2) - M ^ 2 / (r : ℝ) := by
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have h1 : ∑ i : Fin r, (((C i).card : ℝ) - M / (r : ℝ)) ^ 2 =
        (∑ i : Fin r, ((C i).card : ℝ) ^ 2) - 2 * (M / (r : ℝ)) * (∑ i : Fin r, ((C i).card : ℝ))
          + ∑ _i : Fin r, (M / (r : ℝ)) ^ 2 := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
      congr 1; congr 1
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => by ring
    rw [h1, hsumC, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hsum_sq_le : ∑ i : Fin r, (((C i).card : ℝ) - M / (r : ℝ)) ^ 2 ≤ 4 * δ * M ^ 2 := by
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    have hid : M ^ 2 - M ^ 2 / (r : ℝ) = 2 * (((r - 1 : ℝ) / (2 * (r : ℝ))) * M ^ 2) := by
      field_simp
    linarith [hcross_ge, hmono, hedge, hvar, hid]
  intro i
  have hterm : (((C i).card : ℝ) - M / (r : ℝ)) ^ 2 ≤ 4 * δ * M ^ 2 :=
    (single_le_sum (f := fun j => (((C j).card : ℝ) - M / (r : ℝ)) ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans hsum_sq_le
  have hsq : |((C i).card : ℝ) - M / (r : ℝ)| ^ 2 ≤ (2 * Real.sqrt δ * M) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hδ]
    linarith
  nlinarith [abs_nonneg (((C i).card : ℝ) - M / (r : ℝ)),
    show 0 ≤ 2 * Real.sqrt δ * M by positivity]

/-- Lifting a coloring `colR` of the reduced graph `R` to an `r`-partition `A` of `Fin n`. -/
lemma lift_reduced_coloring {n r : ℕ}
    (B : SimpleGraph (Fin n))
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    (ε d : ℝ) (colR : P.parts → Fin r) :
    let A : Fin r → Finset (Fin n) := fun i =>
      (P.parts.attach.filter (fun U => colR U = i)).biUnion Subtype.val
    let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)
    let R := reducedGraph B P ε d
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (∀ v : Fin n, ∃ i : Fin r, v ∈ A i) ∧
    (∀ i : Fin r,
      let ci := (univ.filter (fun U : P.parts => colR U = i)).card
      ci * (n / P.parts.card) ≤ (A i).card ∧ (A i).card ≤ ci * (n / P.parts.card + 1)) ∧
    (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card
      ≤ Bad.card + 2 * monoEdges R colR * (n / P.parts.card + 1) ^ 2) := by
  intro A Bad R
  have hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    obtain ⟨U1, hU1, hvU1⟩ := mem_biUnion.mp hv1
    obtain ⟨U2, hU2, hvU2⟩ := mem_biUnion.mp hv2
    have hUeq : U1 = U2 := Subtype.ext (P.eq_of_mem_parts U1.prop U2.prop hvU1 hvU2)
    exact hij ((mem_filter.mp hU1).2.symm.trans (hUeq ▸ (mem_filter.mp hU2).2))
  have hcov : ∀ v : Fin n, ∃ i : Fin r, v ∈ A i := by
    intro v
    let U : P.parts := ⟨P.part v, P.part_mem.mpr (mem_univ v)⟩
    exact ⟨colR U, mem_biUnion.mpr ⟨U, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, P.mem_part (mem_univ v)⟩⟩
  have hcardA : ∀ i : Fin r,
      let ci := (univ.filter (fun U : P.parts => colR U = i)).card
      ci * (n / P.parts.card) ≤ (A i).card ∧ (A i).card ≤ ci * (n / P.parts.card + 1) := by
    intro i ci
    have hpd : Set.PairwiseDisjoint
        ((P.parts.attach.filter (fun U => colR U = i)) : Set P.parts) Subtype.val := by
      intro U1 _ U2 _ hne
      exact P.disjoint U1.prop U2.prop (fun h => hne (Subtype.ext h))
    have hcard_eq : (A i).card = ∑ U ∈ P.parts.attach.filter (fun U => colR U = i), U.val.card :=
      card_biUnion hpd
    have hci_eq : (P.parts.attach.filter (fun U => colR U = i)).card = ci := by
      dsimp only [ci]; congr 1
    rw [hcard_eq]
    constructor
    · calc ci * (n / P.parts.card)
          = ∑ _U ∈ P.parts.attach.filter (fun U => colR U = i), (n / P.parts.card) := by
            rw [sum_const, hci_eq, smul_eq_mul]
        _ ≤ ∑ U ∈ P.parts.attach.filter (fun U => colR U = i), U.val.card := by
            refine sum_le_sum fun U _ => ?_
            simpa [card_univ, Fintype.card_fin] using hP.average_le_card_part U.prop
    · calc ∑ U ∈ P.parts.attach.filter (fun U => colR U = i), U.val.card
          ≤ ∑ _U ∈ P.parts.attach.filter (fun U => colR U = i), (n / P.parts.card + 1) := by
            refine sum_le_sum fun U _ => ?_
            simpa [card_univ, Fintype.card_fin] using hP.card_part_le_average_add_one U.prop
        _ = ci * (n / P.parts.card + 1) := by rw [sum_const, hci_eq, smul_eq_mul]
  refine ⟨hdisj, hcov, hcardA, ?_⟩
  let IntE := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)
  let MonoR := (univ ×ˢ univ).filter (fun q : P.parts × P.parts =>
    R.Adj q.1 q.2 ∧ colR q.1 = colR q.2)
  have hsub : IntE ⊆ Bad ∪ MonoR.biUnion (fun q => q.1.val ×ˢ q.2.val) := by
    rintro ⟨x, y⟩ hxy
    simp only [IntE, mem_filter, mem_product, mem_univ, true_and] at hxy
    obtain ⟨hadj, i, hxA, hyA⟩ := hxy
    by_cases hred : (B.regularityReduced P ε d).Adj x y
    · apply mem_union_right
      obtain ⟨_, U, hU, V, hV, hxU, hyV, hUV, hunif, hdens⟩ := hred
      let U' : P.parts := ⟨U, hU⟩
      let V' : P.parts := ⟨V, hV⟩
      have hcolU : colR U' = i := by
        obtain ⟨U0, hU0, hxU0⟩ := mem_biUnion.mp hxA
        have heq : U' = U0 := Subtype.ext (P.eq_of_mem_parts hU U0.prop hxU hxU0)
        rw [heq]; exact (mem_filter.mp hU0).2
      have hcolV : colR V' = i := by
        obtain ⟨V0, hV0, hyV0⟩ := mem_biUnion.mp hyA
        have heq : V' = V0 := Subtype.ext (P.eq_of_mem_parts hV V0.prop hyV hyV0)
        rw [heq]; exact (mem_filter.mp hV0).2
      refine mem_biUnion.mpr ⟨(U', V'), ?_, mem_product.mpr ⟨hxU, hyV⟩⟩
      refine mem_filter.mpr ⟨mem_univ _, ⟨?_, hcolU.trans hcolV.symm⟩⟩
      exact ⟨fun h => hUV (congrArg Subtype.val h), hunif, hdens⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hadj, hred⟩)
  have hMonoR_card : MonoR.card = 2 * monoEdges R colR := card_mono_ordered_eq_two_mul R colR
  calc IntE.card
      ≤ Bad.card + (MonoR.biUnion (fun q => q.1.val ×ˢ q.2.val)).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ Bad.card + ∑ q ∈ MonoR, (q.1.val ×ˢ q.2.val).card :=
        Nat.add_le_add_left card_biUnion_le _
    _ ≤ Bad.card + ∑ _q ∈ MonoR, (n / P.parts.card + 1) ^ 2 := by
        refine Nat.add_le_add_left (sum_le_sum fun q _ => ?_) _
        rw [card_product, sq]
        exact Nat.mul_le_mul
          (by simpa [card_univ, Fintype.card_fin] using hP.card_part_le_average_add_one q.1.prop)
          (by simpa [card_univ, Fintype.card_fin] using hP.card_part_le_average_add_one q.2.prop)
    _ = Bad.card + 2 * monoEdges R colR * (n / P.parts.card + 1) ^ 2 := by
        rw [sum_const, hMonoR_card, smul_eq_mul]

/-- Helper for `stability_of_F_free`: transferring the `k`-clique lower bound from `B` to `R`. -/
lemma reduced_cliques_lower {n r k : ℕ} (hk : 2 ≤ k)
    (B : SimpleGraph (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    {ε d η ηR : ℝ} (hηR : 0 < ηR) (hη_le : η ≤ ηR / 4)
    (hM1 : 1 ≤ P.parts.card) (hn_pos : 0 < n)
    (hpow_fac : (1 + (P.parts.card : ℝ) / (n : ℝ)) ^ k ≤ 1 + ηR / 4)
    (hBad_le : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)).card : ℝ)
      ≤ (ηR / 4) * (n : ℝ) ^ 2)
    (hBcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k ≤ ((B.cliqueFinset k).card : ℝ)) :
    ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (Fintype.card P.parts : ℝ) ^ k
      ≤ (((reducedGraph B P ε d).cliqueFinset k).card : ℝ) := by
  let M := P.parts.card
  let R := reducedGraph B P ε d
  let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hcard_red := card_cliques_le_reduced hk B P hP ε d
  have hcard_redR : ((B.cliqueFinset k).card : ℝ) ≤
      ((R.cliqueFinset k).card : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ k +
      (Bad.card : ℝ) * (n : ℝ) ^ (k - 2) := by
    have : ((B.cliqueFinset k).card : ℝ) ≤
        ((R.cliqueFinset k).card * (n / M + 1) ^ k + Bad.card * n ^ (k - 2) : ℕ) := by
      exact_mod_cast hcard_red
    push_cast at this; exact this
  have hdiv_le : ((n / M : ℕ) : ℝ) + 1 ≤ ((n : ℝ) / (M : ℝ)) * (1 + (M : ℝ) / (n : ℝ)) := by
    have h1 : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := Nat.cast_div_le
    have h2 : ((n : ℝ) / (M : ℝ)) * (1 + (M : ℝ) / (n : ℝ)) = (n : ℝ) / (M : ℝ) + 1 := by field_simp
    linarith
  have hBad_k : (Bad.card : ℝ) * (n : ℝ) ^ (k - 2) ≤ (ηR / 4) * (n : ℝ) ^ k := by
    have hnk : (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) = (n : ℝ) ^ k := by rw [← pow_add]; congr 1; omega
    calc (Bad.card : ℝ) * (n : ℝ) ^ (k - 2)
        ≤ ((ηR / 4) * (n : ℝ) ^ 2) * (n : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_right hBad_le (by positivity)
      _ = (ηR / 4) * (n : ℝ) ^ k := by rw [mul_assoc, hnk]
  have hR_le_Mk : ((R.cliqueFinset k).card : ℝ) ≤ (M : ℝ) ^ k := by
    have h1 : (R.cliqueFinset k).card ≤ (univ.powersetCard k).card :=
      card_le_card fun K hK => mem_powersetCard.mpr ⟨subset_univ _, (mem_cliqueFinset_iff.mp hK).2⟩
    have h2 : (univ.powersetCard k : Finset (Finset P.parts)).card = M.choose k := by
      rw [card_powersetCard, card_univ, Fintype.card_coe]
    exact_mod_cast h1.trans (h2 ▸ Nat.choose_le_pow M k)
  have hterm_R : ((R.cliqueFinset k).card : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ k ≤
      ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k + (ηR / 4) * (n : ℝ) ^ k := by
    calc ((R.cliqueFinset k).card : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ k
        ≤ ((R.cliqueFinset k).card : ℝ) * (((n : ℝ) / (M : ℝ)) * (1 + (M : ℝ) / (n : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le k) (Nat.cast_nonneg _)
      _ = ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k * (1 + (M : ℝ) / (n : ℝ)) ^ k := by
          rw [mul_pow]; ring
      _ ≤ ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k * (1 + ηR / 4) :=
          mul_le_mul_of_nonneg_left hpow_fac (by positivity)
      _ = ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k +
          ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k * (ηR / 4) := by ring
      _ ≤ ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k + (ηR / 4) * (n : ℝ) ^ k := by
          have h1 : ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k ≤ (n : ℝ) ^ k := by
            rw [div_pow]
            calc ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) ^ k / (M : ℝ) ^ k)
                ≤ (M : ℝ) ^ k * ((n : ℝ) ^ k / (M : ℝ) ^ k) :=
                  mul_le_mul_of_nonneg_right hR_le_Mk (by positivity)
              _ = (n : ℝ) ^ k := mul_div_cancel₀ _ (by positivity)
          nlinarith
  have hcomb : ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (n : ℝ) ^ k ≤
      ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) / (M : ℝ)) ^ k := by
    have hη_n : η * (n : ℝ) ^ k ≤ (ηR / 4) * (n : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hη_le (by positivity)
    have hηR_n : (0 : ℝ) < ηR * (n : ℝ) ^ k := mul_pos hηR (by positivity)
    have hsub1 : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k =
        ((r.choose k : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ k - η * (n : ℝ) ^ k := by ring
    have hsub2 : ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (n : ℝ) ^ k =
        ((r.choose k : ℝ) / (r : ℝ) ^ k) * (n : ℝ) ^ k - ηR * (n : ℝ) ^ k := by ring
    linarith [hBcl, hcard_redR, hterm_R, hBad_k, hη_n, hηR_n, hsub1, hsub2]
  rw [Fintype.card_coe]
  rw [div_pow] at hcomb
  have h1 := mul_le_mul_of_nonneg_right hcomb (show (0 : ℝ) ≤ (M : ℝ) ^ k / (n : ℝ) ^ k by positivity)
  have hlhs : ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (n : ℝ) ^ k * ((M : ℝ) ^ k / (n : ℝ) ^ k) =
      ((r.choose k : ℝ) / (r : ℝ) ^ k - ηR) * (M : ℝ) ^ k := by field_simp
  have hrhs : ((R.cliqueFinset k).card : ℝ) * ((n : ℝ) ^ k / (M : ℝ) ^ k) * ((M : ℝ) ^ k / (n : ℝ) ^ k) =
      ((R.cliqueFinset k).card : ℝ) := by field_simp
  linarith

/-- Helper for `stability_of_F_free`: lifting part-size balance from `R` to `A`. -/
lemma lifted_part_balance {n r M ci ai : ℕ} (hM1 : 1 ≤ M) (hn_pos : 0 < n)
    {δ' : ℝ} (hδ' : 0 < δ') (hci_le : ci ≤ M)
    (hci_bal : |(ci : ℝ) - (M : ℝ) / (r : ℝ)| ≤ (δ' / 2) * (M : ℝ))
    (hM_small : (M : ℝ) ≤ (δ' / 4) * (n : ℝ))
    (hlo : ci * (n / M) ≤ ai) (hhi : ai ≤ ci * (n / M + 1)) :
    |(ai : ℝ) - (n : ℝ) / (r : ℝ)| ≤ δ' * (n : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hdiv_hi : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := Nat.cast_div_le
  have hdiv_lo : (n : ℝ) / (M : ℝ) - 1 ≤ ((n / M : ℕ) : ℝ) := by
    have hlt : n < (n / M + 1) * M := by have := Nat.lt_mul_div_succ n hM1; linarith
    have hltR : (n : ℝ) < (((n / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hM_pos]; linarith
  have hA_lo : (ci : ℝ) * ((n : ℝ) / (M : ℝ) - 1) ≤ (ai : ℝ) :=
    (mul_le_mul_of_nonneg_left hdiv_lo (Nat.cast_nonneg _)).trans (by exact_mod_cast hlo)
  have hA_hi : (ai : ℝ) ≤ (ci : ℝ) * ((n : ℝ) / (M : ℝ) + 1) := by
    have h1 : (ai : ℝ) ≤ (ci : ℝ) * (((n / M : ℕ) : ℝ) + 1) := by exact_mod_cast hhi
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have hci_le_M : (ci : ℝ) ≤ (M : ℝ) := by exact_mod_cast hci_le
  have hci_lo : (M : ℝ) / (r : ℝ) - (δ' / 2) * (M : ℝ) ≤ (ci : ℝ) := by
    linarith [(abs_le.mp hci_bal).1]
  have hci_hi : (ci : ℝ) ≤ (M : ℝ) / (r : ℝ) + (δ' / 2) * (M : ℝ) := by
    linarith [(abs_le.mp hci_bal).2]
  have hprod_lo : ((M : ℝ) / (r : ℝ) - (δ' / 2) * (M : ℝ)) * ((n : ℝ) / (M : ℝ)) =
      (n : ℝ) / (r : ℝ) - (δ' / 2) * (n : ℝ) := by field_simp
  have hprod_hi : ((M : ℝ) / (r : ℝ) + (δ' / 2) * (M : ℝ)) * ((n : ℝ) / (M : ℝ)) =
      (n : ℝ) / (r : ℝ) + (δ' / 2) * (n : ℝ) := by field_simp
  rw [abs_le]
  constructor
  · have h1 : (ci : ℝ) * ((n : ℝ) / (M : ℝ)) - (ci : ℝ) ≤ (ai : ℝ) := by linarith
    have h2 : ((M : ℝ) / (r : ℝ) - (δ' / 2) * (M : ℝ)) * ((n : ℝ) / (M : ℝ)) ≤
        (ci : ℝ) * ((n : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_right hci_lo (by positivity)
    linarith
  · have h1 : (ai : ℝ) ≤ (ci : ℝ) * ((n : ℝ) / (M : ℝ)) + (ci : ℝ) := by linarith
    have h2 : (ci : ℝ) * ((n : ℝ) / (M : ℝ)) ≤
        ((M : ℝ) / (r : ℝ) + (δ' / 2) * (M : ℝ)) * ((n : ℝ) / (M : ℝ)) :=
      mul_le_mul_of_nonneg_right hci_hi (by positivity)
    linarith

/-- Helper for `stability_of_F_free`: turn a coloring of `R` into the desired partition `A` of `Fin n`. -/
lemma stability_from_reduced_coloring {n r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    (B : SimpleGraph (Fin n)) (P : Finpartition (univ : Finset (Fin n))) (hP : P.IsEquipartition)
    {ε d δ δ' δ_int δR η : ℝ} (hδ'_pos : 0 < δ') (hδ'_le_δ : δ' ≤ δ)
    (hδ'_4r : δ' ≤ 1 / (4 * (r : ℝ)))
    (hδ_int_le : δ_int ≤ δ')
    (hδ_int_K : (2 * ((k : ℝ) ^ 2 * (2 * (r : ℝ)) ^ (k - 2)) + 1) * δ_int ≤ δ')
    (hδR_pos : 0 < δR) (hδR_12 : δR ≤ δ_int / 12) (hδR_sq : δR ≤ (δ' / 4) ^ 2)
    (hη_le : η ≤ δ_int)
    (hM1 : 1 ≤ P.parts.card) (hM_le_n : P.parts.card ≤ n)
    (hM_small : (P.parts.card : ℝ) ≤ (δ' / 4) * (n : ℝ))
    (hBad_int : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)).card : ℝ)
      ≤ (δ_int / 3) * (n : ℝ) ^ 2)
    (hBcl : ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k ≤ ((B.cliqueFinset k).card : ℝ))
    (colR : P.parts → Fin r)
    (hR_mono : (monoEdges (reducedGraph B P ε d) colR : ℝ) ≤ δR * (Fintype.card P.parts : ℝ) ^ 2)
    (hbal : ∀ i : Fin r,
      |(((univ.filter (fun v : P.parts => colR v = i)).card : ℝ) - (Fintype.card P.parts : ℝ) / (r : ℝ))|
        ≤ 2 * Real.sqrt δR * (Fintype.card P.parts : ℝ)) :
    ∃ A : Fin r → Finset (Fin n),
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ v : Fin n, ∃ i : Fin r, v ∈ A i) ∧
      (∀ i : Fin r, |((A i).card : ℝ) - (n : ℝ) / (r : ℝ)| ≤ δ * (n : ℝ)) ∧
      (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
          B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ)
        ≤ δ * (n : ℝ) ^ 2 ∧
      (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
          ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ)
        ≤ δ * (n : ℝ) ^ 2 := by
  have hr : 1 ≤ r := by omega
  let M := P.parts.card
  let R := reducedGraph B P ε d
  let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hn_pos : 0 < n := lt_of_lt_of_le hM1 hM_le_n
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let A : Fin r → Finset (Fin n) := fun i =>
    (P.parts.attach.filter (fun U => colR U = i)).biUnion Subtype.val
  obtain ⟨hA_disj, hA_cov, hA_card, hA_int⟩ := lift_reduced_coloring B P hP ε d colR
  have hA_bal : ∀ i : Fin r, |((A i).card : ℝ) - (n : ℝ) / (r : ℝ)| ≤ δ' * (n : ℝ) := by
    intro i
    have hci_bal : |(((univ.filter (fun U : P.parts => colR U = i)).card : ℝ) - (M : ℝ) / (r : ℝ))|
        ≤ (δ' / 2) * (M : ℝ) := by
      have h0 := hbal i; rw [Fintype.card_coe] at h0
      have hsqrt_δR : 2 * Real.sqrt δR ≤ δ' / 2 := by
        have h2 : Real.sqrt δR ≤ δ' / 4 :=
          (Real.sqrt_le_sqrt hδR_sq).trans_eq (Real.sqrt_sq (by positivity))
        linarith
      exact h0.trans (mul_le_mul_of_nonneg_right hsqrt_δR hM_pos.le)
    have hci_le : (univ.filter (fun U : P.parts => colR U = i)).card ≤ M :=
      (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_coe])
    exact lifted_part_balance hM1 hn_pos hδ'_pos hci_le hci_bal hM_small (hA_card i).1 (hA_card i).2
  have hA_int_le : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ) ≤ δ_int * (n : ℝ) ^ 2 := by
    have h1 : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
        B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ) ≤
        (Bad.card : ℝ) + 2 * (monoEdges R colR : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ 2 := by
      have hR : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
          B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ) ≤
          ((Bad.card + 2 * monoEdges R colR * (n / M + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hA_int
      push_cast at hR; exact hR
    have hdiv2 : (((n / M : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) / (M : ℝ)) ^ 2 := by
      have h1' : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := Nat.cast_div_le
      have h2' : (1 : ℝ) ≤ (n : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr (by exact_mod_cast hM_le_n)
      have h4' := pow_le_pow_left₀ (by positivity) (show ((n / M : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) / (M : ℝ)) by linarith) 2
      linarith [show (2 * ((n : ℝ) / (M : ℝ))) ^ 2 = 4 * ((n : ℝ) / (M : ℝ)) ^ 2 by ring]
    rw [Fintype.card_coe] at hR_mono
    have hmono_term : 2 * (monoEdges R colR : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ 2 ≤
        (2 * δ_int / 3) * (n : ℝ) ^ 2 := by
      calc 2 * (monoEdges R colR : ℝ) * (((n / M : ℕ) : ℝ) + 1) ^ 2
          ≤ 2 * (δR * (M : ℝ) ^ 2) * (4 * ((n : ℝ) / (M : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hR_mono (by norm_num)) hdiv2 (by positivity) (by positivity)
        _ = 8 * δR * (n : ℝ) ^ 2 := by rw [div_pow]; field_simp; ring
        _ ≤ (2 * δ_int / 3) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have hA_ge_half : ∀ i : Fin r, (n : ℝ) / (2 * (r : ℝ)) ≤ ((A i).card : ℝ) := fun i => by
    have h1 := (abs_le.mp (hA_bal i)).1
    have h2 : δ' * (n : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) :=
      (mul_le_mul_of_nonneg_right hδ'_4r hnR_pos.le).trans_eq (by ring)
    have h3 : (n : ℝ) / (r : ℝ) - (n : ℝ) / (4 * (r : ℝ)) - (n : ℝ) / (2 * (r : ℝ)) =
        (n : ℝ) / (4 * (r : ℝ)) := by ring
    linarith [show (0 : ℝ) ≤ (n : ℝ) / (4 * (r : ℝ)) by positivity]
  have hsumA : ∑ i : Fin r, ((A i).card : ℝ) = (n : ℝ) := by
    have hnat : ∑ i : Fin r, (A i).card = n := by
      rw [← card_biUnion (fun i _ j _ hij => hA_disj i j hij)]
      have heq : (univ : Finset (Fin r)).biUnion A = univ := by
        ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true]; exact hA_cov v
      rw [heq, card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hesym_le : esym univ (fun i : Fin r => ((A i).card : ℝ)) k ≤
      (r.choose k : ℝ) * ((n : ℝ) / (r : ℝ)) ^ k := by
    have := esym_le_pow (by omega : 0 < r) (by omega : 2 ≤ k) (fun i => ((A i).card : ℝ))
      (fun _ => Nat.cast_nonneg _)
    rwa [hsumA] at this
  have hMiss_le : (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
      ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ) ≤ δ' * (n : ℝ) ^ 2 := by
    refine (missing_cross_edges_bound hk hkr B A hA_disj hA_cov hA_ge_half hesym_le hBcl hA_int_le).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    let Kmult : ℝ := (k : ℝ) ^ 2 * (2 * (r : ℝ)) ^ (k - 2)
    have hKmult_pos : 0 < Kmult := by positivity
    calc Kmult * (η + δ_int)
        ≤ Kmult * (δ_int + δ_int) := mul_le_mul_of_nonneg_left (add_le_add hη_le le_rfl) hKmult_pos.le
      _ ≤ (2 * Kmult + 1) * δ_int := by linarith [hδR_pos, hδR_12]
      _ ≤ δ' := hδ_int_K
  exact ⟨A, hA_disj, hA_cov, fun i => (hA_bal i).trans (mul_le_mul_of_nonneg_right hδ'_le_δ hnR_pos.le),
    hA_int_le.trans (mul_le_mul_of_nonneg_right (hδ_int_le.trans hδ'_le_δ) (sq_nonneg _)),
    hMiss_le.trans (mul_le_mul_of_nonneg_right hδ'_le_δ (sq_nonneg _))⟩

/-- Full regularity stability theorem for `k`-cliques in `F`-free graphs! -/
theorem stability_of_F_free {m r k : ℕ} (hk : 3 ≤ k) (hkr : k ≤ r)
    {F : SimpleGraph (Fin m)} (col : F.Coloring (Fin (r + 1)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : ℝ) (N₀ : ℕ), 0 < η ∧ ∀ (n : ℕ), N₀ ≤ n →
      ∀ (B : SimpleGraph (Fin n)), ¬ ContainsCopy F B →
        ((r.choose k : ℝ) / (r : ℝ) ^ k - η) * (n : ℝ) ^ k ≤ ((B.cliqueFinset k).card : ℝ) →
        ∃ A : Fin r → Finset (Fin n),
          (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
          (∀ v : Fin n, ∃ i : Fin r, v ∈ A i) ∧
          (∀ i : Fin r, |((A i).card : ℝ) - (n : ℝ) / (r : ℝ)| ≤ δ * (n : ℝ)) ∧
          (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
              B.Adj p.1 p.2 ∧ ∃ i : Fin r, p.1 ∈ A i ∧ p.2 ∈ A i)).card : ℝ)
            ≤ δ * (n : ℝ) ^ 2 ∧
          (((univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
              ¬ B.Adj p.1 p.2 ∧ ∃ i j : Fin r, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)).card : ℝ)
            ≤ δ * (n : ℝ) ^ 2 := by
  have hr : 1 ≤ r := by omega
  let δ' : ℝ := min δ (1 / (4 * (r : ℝ)))
  have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  let Kmult : ℝ := (k : ℝ) ^ 2 * (2 * (r : ℝ)) ^ (k - 2)
  have hKmult_pos : 0 < Kmult := by positivity
  let δ_int : ℝ := min δ' (δ' / (2 * Kmult + 1))
  have hδ_int_pos : 0 < δ_int := lt_min hδ'_pos (by positivity)
  let δR : ℝ := min (δ_int / 12) ((δ' / 4) ^ 2)
  have hδR_pos : 0 < δR := lt_min (by positivity) (by positivity)
  let τ₀ : ℝ := min 1 ((δR / 2) / (2 * (r : ℝ) ^ k + 1))
  have hτ₀_pos : 0 < τ₀ := lt_min zero_lt_one (by positivity)
  let ηR : ℝ := τ₀ ^ 4 / (r : ℝ) ^ k
  have hηR_pos : 0 < ηR := by positivity
  let α : ℝ := min (ηR / 4) (δ_int / 3)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  let d : ℝ := min (1 / 2) (α / 12)
  have hd_pos : 0 < d := lt_min (by norm_num) (by positivity)
  let ε : ℝ := min (d / 2) ((d / 2) ^ ((r + 1) * m) / (2 * (r : ℝ) + 1))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have h2ε_le_d : 2 * ε ≤ d := by have : ε ≤ d / 2 := min_le_left _ _; linarith
  have hpow_ge : (2 * (r : ℝ) + 1) * ε ≤ (d - ε) ^ ((r + 1) * m) := by
    have h1 : ε ≤ (d / 2) ^ ((r + 1) * m) / (2 * (r : ℝ) + 1) := min_le_right _ _
    have h2 : (2 * (r : ℝ) + 1) * ε ≤ (d / 2) ^ ((r + 1) * m) := by
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (r : ℝ) + 1 by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    exact h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  let l : ℕ := max 1 (max (Nat.ceil (48 / α) + 1) (Nat.ceil (4 / δ') + 1))
  have hl1 : 1 ≤ l := le_max_left _ _
  let Mmax : ℕ := SzemerediRegularity.bound ε l
  let η : ℝ := min (ηR / 4) δ_int
  have hη_pos : 0 < η := lt_min (by positivity) hδ_int_pos
  let s_min : ℕ := Nat.ceil ((m : ℝ) / ((r : ℝ) * ε + ε)) + 1
  let c_pow : ℝ := min 1 ((ηR / 4) / (2 : ℝ) ^ k)
  have hc_pow_pos : 0 < c_pow := lt_min zero_lt_one (by positivity)
  let N₀ : ℕ := max Mmax (max (Mmax * (s_min + 1))
    (max (Nat.ceil ((Mmax : ℝ) / c_pow) + 1) (Nat.ceil (4 * (Mmax : ℝ) / δ') + 1)))
  refine ⟨η, N₀, hη_pos, fun n hn B hBfree hBcl => ?_⟩
  have hn_ge_l : l ≤ n :=
    ((SzemerediRegularity.le_initialBound ε l).trans
      (SzemerediRegularity.initialBound_le_bound ε l)).trans ((le_max_left _ _).trans hn)
  have hn_pos : 0 < n := lt_of_lt_of_le hl1 hn_ge_l
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  obtain ⟨P, hPeq, hPl, hPMmax, hPUnif⟩ :=
    szemeredi_regularity B hε_pos (by simpa using hn_ge_l)
  let M := P.parts.card
  have hM1 : 1 ≤ M := hl1.trans hPl
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_le_n : M ≤ n := hPMmax.trans ((le_max_left _ _).trans hn)
  let R := reducedGraph B P ε d
  have hR_free : R.CliqueFree (r + 1) := by
    have hs_le : (s_min : ℝ) ≤ ((n / M : ℕ) : ℝ) := by
      have h1 : Mmax * (s_min + 1) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
      have h2 : M * s_min ≤ n :=
        (Nat.mul_le_mul_right _ hPMmax).trans ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans h1)
      exact_mod_cast (Nat.le_div_iff_mul_le hM1).mpr (by rwa [mul_comm])
    have hsize : (m : ℝ) < ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * ((n / M : ℕ) : ℝ) := by
      have hm_lt : (m : ℝ) < ((r : ℝ) * ε + ε) * (s_min : ℝ) := by
        have h1 : (m : ℝ) / ((r : ℝ) * ε + ε) < (s_min : ℝ) := by
          dsimp only [s_min]; push_cast; linarith [Nat.le_ceil ((m : ℝ) / ((r : ℝ) * ε + ε))]
        rwa [div_lt_iff₀ (by positivity), mul_comm] at h1
      calc (m : ℝ) < ((r : ℝ) * ε + ε) * (s_min : ℝ) := hm_lt
        _ ≤ ((r : ℝ) * ε + ε) * ((n / M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ ≤ ((d - ε) ^ ((r + 1) * m) - (r : ℝ) * ε) * ((n / M : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact reducedGraph_cliqueFree col B hBfree P hPeq hε_pos h2ε_le_d
      ((min_le_left _ _).trans (by norm_num)) (by nlinarith) hsize
  let Bad := (univ ×ˢ univ).filter (fun p : Fin n × Fin n =>
    B.Adj p.1 p.2 ∧ ¬ (B.regularityReduced P ε d).Adj p.1 p.2)
  have hBad_le : (Bad.card : ℝ) ≤ α * (n : ℝ) ^ 2 := by
    have h0 := card_unreduced_adj_le B P hPeq hε_pos hd_pos.le hPUnif hM1 hM_le_n
    have h4M : 4 / (M : ℝ) ≤ α / 3 := by
      have h1 : Nat.ceil (48 / α) ≤ l := (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      have hM_ge : 48 / α ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1.trans hPl)
      rw [div_le_iff₀ hM_pos]
      have : α / 3 * (48 / α) = 16 := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hM_ge (show 0 ≤ α / 3 by positivity)]
    have h4d : 4 * d ≤ α / 3 := by have : d ≤ α / 12 := min_le_right _ _; linarith
    exact h0.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hMn_le : (M : ℝ) / (n : ℝ) ≤ c_pow := by
    have h2 : Nat.ceil ((Mmax : ℝ) / c_pow) ≤ n :=
      (Nat.le_succ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have h1 : (Mmax : ℝ) / c_pow ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have hMle : (M : ℝ) ≤ (Mmax : ℝ) := by exact_mod_cast hPMmax
    rw [div_le_iff₀ hnR_pos]
    have := mul_le_mul_of_nonneg_left h1 hc_pow_pos.le
    rw [mul_div_cancel₀ _ hc_pow_pos.ne'] at this; linarith
  have hpow_fac : (1 + (M : ℝ) / (n : ℝ)) ^ k ≤ 1 + ηR / 4 := by
    have h1 := one_add_pow_le_lin (by positivity) (hMn_le.trans (min_le_left _ _)) k
    have h2 : c_pow ≤ (ηR / 4) / (2 : ℝ) ^ k := min_le_right _ _
    have h3 : (2 : ℝ) ^ k * c_pow ≤ ηR / 4 := by
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have h2k1 : (0 : ℝ) ≤ (2 : ℝ) ^ k - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
    nlinarith
  have hR_cl := reduced_cliques_lower (by omega) B P hPeq hηR_pos (min_le_left _ _) hM1 hn_pos
    hpow_fac (hBad_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) hBcl
  have hηR_le1 : (r : ℝ) ^ k * ηR ≤ 1 := by
    dsimp only [ηR]; rw [mul_div_cancel₀ _ (by positivity)]; exact pow_le_one₀ hτ₀_pos.le (min_le_left _ _)
  have hR_edges := edges_ge_of_cliques_ge R hk hkr hR_free (by rw [Fintype.card_coe]; exact hM1)
    hηR_pos hηR_le1 hR_cl
  dsimp only at hR_edges
  have hsqrt2 : Real.sqrt (Real.sqrt ((r : ℝ) ^ k * ηR)) = τ₀ := by
    have h1 : Real.sqrt ((r : ℝ) ^ k * ηR) = τ₀ ^ 2 := by
      dsimp only [ηR]; rw [mul_div_cancel₀ _ (by positivity)]
      have : τ₀ ^ 4 = (τ₀ ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [h1, Real.sqrt_sq hτ₀_pos.le]
  rw [hsqrt2] at hR_edges
  have herr_le : 2 * (r : ℝ) ^ k * τ₀ + τ₀ ≤ δR / 2 := by
    have h1 : τ₀ ≤ (δR / 2) / (2 * (r : ℝ) ^ k + 1) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * (r : ℝ) ^ k + 1 by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at h2; linarith
  have hR_edges' : (((r - 1 : ℝ) / (2 * (r : ℝ))) - δR) * (Fintype.card P.parts : ℝ) ^ 2
      ≤ (R.edgeFinset.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hR_edges
  obtain ⟨colR, hcolR⟩ := furedi_stability hr R hR_free
  have hR_mono : (monoEdges R colR : ℝ) ≤ δR * (Fintype.card P.parts : ℝ) ^ 2 := by linarith
  have hbal := balanced_classes_of_coloring R hr colR hδR_pos.le hR_mono hR_edges'
  have hM_small : (M : ℝ) ≤ (δ' / 4) * (n : ℝ) := by
    have h2 : Nat.ceil (4 * (Mmax : ℝ) / δ') ≤ n :=
      (Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have h1 : 4 * (Mmax : ℝ) / δ' ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h2)
    have h2' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ δ' / 4 by positivity)
    have h3' : (δ' / 4) * (4 * (Mmax : ℝ) / δ') = (Mmax : ℝ) := by field_simp
    have h4' : (M : ℝ) ≤ (Mmax : ℝ) := by exact_mod_cast hPMmax
    linarith
  have hδ_int_K : (2 * Kmult + 1) * δ_int ≤ δ' := by
    have hδi : δ_int ≤ δ' / (2 * Kmult + 1) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hδi (show (0 : ℝ) ≤ 2 * Kmult + 1 by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  exact stability_from_reduced_coloring hk hkr B P hPeq hδ'_pos hδ'_le_δ (min_le_right _ _)
    (min_le_left _ _) hδ_int_K hδR_pos (min_le_left _ _) (min_le_right _ _)
    (min_le_right _ _) hM1 hM_le_n hM_small
    (hBad_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    hBcl colR hR_mono hbal

end GerbnerH1

namespace G6
open Finset SimpleGraph OMA.S_arxiv_2301_01137
open scoped Classical
noncomputable section

abbrev I := Fin 6
inductive Row where
  | a | b | c | d | e | f | g | h | i | j | k
  deriving DecidableEq

instance : Fintype Row where
  elems := {.a,.b,.c,.d,.e,.f,.g,.h,.i,.j,.k}
  complete r := by cases r <;> simp

-- Each row has q specials, p pins each with t disjoint stars of l leaves,
-- and h additional common neighbours.
structure Shape where
  q : ℕ
  p : ℕ
  t : ℕ
  l : ℕ
  h : ℕ

abbrev shape : Row → Shape
  | .a => ⟨4,0,0,0,0⟩
  | .b => ⟨0,1,4,5,0⟩
  | .c => ⟨0,4,4,1,0⟩
  | .d => ⟨1,1,3,1,0⟩
  | .e => ⟨3,1,1,5,0⟩
  | .f => ⟨3,4,1,1,0⟩
  | .g => ⟨3,1,1,1,0⟩
  | .h => ⟨3,0,0,0,0⟩
  | .i => ⟨3,1,1,1,1⟩
  | .j => ⟨3,1,1,1,2⟩
  | .k => ⟨3,2,1,1,2⟩

abbrev Q (r) := Fin (shape r).q
abbrev P (r) := Fin (shape r).p
abbrev T (r) := Fin (shape r).t
abbrev L (r) := Fin ((shape r).l + 1)
abbrev H (r) := Fin (shape r).h
abbrev V (r) := Q r ⊕ (P r × T r × L r) ⊕ H r
variable {r : Row}
abbrev sp (x : Q r) : V r := .inl x
abbrev st (i : P r) (t : T r) (l : L r) : V r := .inr (.inl (i,t,l))
abbrev co (u : H r) : V r := .inr (.inr u)
def pin (i : P r) : I := ⟨i.val, i.isLt.trans_le (show (shape r).p ≤ 6 by cases r <;> decide)⟩
def extra (u : H r) : I := if r = .k ∧ u.val = 1 then 1 else 0

def tag : V r → Option I
  | .inl _ => none
  | .inr (.inl (i,_,_)) => some (pin i)
  | .inr (.inr u) => some (extra u)

inductive Arc (r : Row) : V r → V r → Prop where
  | star (i : P r) (t : T r) (l : L r) (hl : l ≠ 0) : Arc r (st i t 0) (st i t l)
  | see (x : Q r) (i : P r) (t : T r) (l : L r) (hx : x.val = 0)
      (hr : r = .d ∨ r = .g) : Arc r (sp x) (st i t l)
  | tri (x y : Q r) (hr : r = .h) (hne : x ≠ y) : Arc r (sp x) (sp y)
  | meet (x : Q r) (u : H r) (hx : r = .i ∨ x.val = 0 ∨ x.val = u.val+1) :
      Arc r (sp x) (co u)

def base : V r → I
  | .inl x => if r = .h then ⟨x.val, x.isLt.trans_le
      (show (shape r).q ≤ 6 by cases r <;> decide)⟩ else 2
  | .inr (.inl (_,_,l)) => if l = 0 then 0 else 1
  | .inr (.inr _) => 0

lemma base_ok {v w : V r} (e : Arc r v w) : base v ≠ base w := by
  cases e with
  | star i t l hl => simp [base, hl]
  | see x i t l hx hr =>
    rcases hr with rfl|rfl <;> simp [base] <;> split <;> decide
  | tri x y hr hn => subst r; simpa [base, sp, Fin.ext_iff] using hn
  | meet x u hx =>
    have hn : r ≠ .h := by rintro rfl; exact Fin.elim0 u
    simp [base, hn]

lemma no_a {v w : V .a} (e : Arc .a v w) : False := by
  cases e with
  | star i _ _ _ | see _ i _ _ _ _ => exact Fin.elim0 i
  | tri _ _ hr _ => cases hr
  | meet _ u _ => exact Fin.elim0 u

abbrev B := Fin 3
def group : Row → B
  | .a | .b | .c | .d => 0
  | .e | .f | .g | .h => 1
  | _ => 2
def ind (b : B) : I := b.castLE (by decide)
def code : Row → I
  | .a | .j => 1
  | .b | .f => 2
  | .c | .g | .k => 3
  | .d | .h => 4
  | .e | .i => 0

abbrev TestV := (r : Row) × V r
abbrev Path := {p : TestV × I // tag p.1.2 ≠ some p.2}
def Path.v (p : Path) : TestV := p.val.1
def Path.j (p : Path) : I := p.val.2
def Path.row (p : Path) : Row := p.v.1
def forbidden (p : Path) : Finset I := {p.j, code p.row, base p.v.2}
lemma room (p : Path) : (univ \ forbidden p).Nonempty := by
  apply sdiff_nonempty.mpr
  intro e
  have H₁ := card_le_card e
  have H₂ : (forbidden p).card ≤ 3 := by
    unfold forbidden
    exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))
  simp [I] at H₁
  omega
def aux (p : Path) := (univ \ forbidden p).min' (room p)
lemma fresh (p : Path) : aux p ≠ p.j ∧ aux p ≠ code p.row ∧ aux p ≠ base p.v.2 := by
  have h := (mem_sdiff.mp (min'_mem _ (room p))).2
  simpa [forbidden, aux] using h

inductive BlockId where
  | A (i : I) | S | R (b : B) | D (p : Path) | W (p : Path)
  deriving Fintype

def allow : BlockId → I → Prop
  | .A i, j => j = i
  | .S, j => ∃ b, j = ind b
  | .R b, j => j = ind b ∨ ∃ r, group r = b ∧ j = code r
  | .D p, j => j = code p.row ∨ j = aux p
  | .W p, j => j = p.j ∨ j = aux p

inductive Wire : BlockId → BlockId → Prop where
  | anchor (u i) (h : ¬ allow u i) : Wire u (.A i)
  | branch (b) : Wire .S (.R b)
  | start (p : Path) : Wire (.R (group p.row)) (.D p)
  | middle (p : Path) : Wire (.D p) (.W p)

def act (r : Row) : BlockId → I
  | .A i => i
  | .S => ind (group r)
  | .R b => if group r = b then code r else ind b
  | .D p => if p.row = r then aux p else code p.row
  | .W p => if p.row = r then p.j else aux p

lemma listed (r : Row) (u) : allow u (act r u) := by
  cases u with
  | A _ => rfl
  | S => exact ⟨_, rfl⟩
  | R b =>
    simp only [allow, act]
    split
    · exact .inr ⟨_, ‹group r = b›, rfl⟩
    · exact .inl rfl
  | D p | W p => simp only [allow, act]; split <;> simp

lemma code_ne : ∀ r, code r ≠ ind (group r) := by decide
lemma unique_code : ∀ r s, group r = group s → code r = code s → r = s := by decide

lemma wire_ok (r) {u v} (e : Wire u v) : act r u ≠ act r v := by
  cases e with
  | anchor u i h => exact fun he => h (by rw [← (show act r u = i from he)]; exact listed r u)
  | branch b =>
    simp only [act]
    split
    · rename_i he; subst b; exact (code_ne r).symm
    · exact fun he => ‹group r ≠ b› (Fin.ext (congrArg (Fin.val : I → ℕ) he))
  | start p =>
    simp only [act]
    by_cases h : p.row = r
    · subst r; rw [if_pos rfl, if_pos rfl]; exact (fresh p).2.1.symm
    rw [if_neg h]
    split
    · exact fun he => h (unique_code r p.row (by assumption) he).symm
    · exact (code_ne p.row).symm
  | middle p =>
    simp only [act]; split
    · exact (fresh p).1
    · exact (fresh p).2.1.symm

abbrev FV := TestV ⊕ (BlockId × Fin 28)
local instance fvFinite : Fintype FV := Fintype.ofFinite FV
abbrev test (v : V r) : FV := .inl ⟨r,v⟩
abbrev blk (u : BlockId) (i : Fin 28) : FV := .inr (u,i)

inductive Link : FV → FV → Prop where
  | wire {u v} (e : Wire u v) (i j) : Link (blk u i) (blk v j)
  | touch (p : Path) (i) : Link (blk (.W p) i) (.inl p.v)
  | row {r : Row} {x y : V r} (e : Arc r x y) : Link (test x) (test y)

def lab (r : Row) : FV → I
  | .inl v => base v.2
  | .inr (u,_) => act r u

def seven : FV → Fin 7
  | .inl v => if v.1 = .a then 6 else (base v.2).castSucc
  | .inr (u,_) => (act .a u).castSucc

lemma seven_ok {x y} (e : Link x y) : seven x ≠ seven y := by
  cases e with
  | wire e i j => exact fun he => wire_ok _ e (Fin.castSucc_injective _ he)
  | touch p i =>
    change (act .a (.W p)).castSucc ≠ if p.row = .a then 6 else (base p.v.2).castSucc
    split
    · exact Fin.castSucc_ne_last _
    · rename_i h
      rw [act, if_neg h]
      exact fun he => (fresh p).2.2 (Fin.castSucc_injective _ he)
  | @row r v w e =>
    have hn : r ≠ .a := by rintro rfl; exact no_a e
    simp [seven, hn, base_ok e]

def F : SimpleGraph FV where
  Adj x y := Link x y ∨ Link y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => seven_ok (h.elim id id) rfl⟩

def M := Fintype.card FV
def num : FV ≃ Fin M := Fintype.equivFin FV
def Ffin := F.comap num.symm
def coloring : Ffin.Coloring (Fin 7) :=
  Coloring.mk (seven ∘ num.symm) fun {_ _} h => Or.elim h seven_ok (fun e => (seven_ok e).symm)

-- Reading and exclusion. No disjointness assumptions on the cover are needed.
variable {α : Type} {G : SimpleGraph α} {C : I → Finset α} {X : Finset α}

def Copy (G : SimpleGraph α) := ∃ f : FV ↪ α, ∀ ⦃u v⦄, Link u v → G.Adj (f u) (f v)
lemma copy_iff {n} {G : SimpleGraph (Fin n)} : ContainsCopy Ffin G ↔ Copy G := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨num.toEmbedding.trans f, fun {u v} e => h (num u) (num v) ?_⟩
    change F.Adj (num.symm (num u)) (num.symm (num v))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact .inl e
  · rintro ⟨f,h⟩
    exact ⟨num.symm.toEmbedding.trans f, fun i j e =>
      Or.elim e (fun a => h a) (fun a => (h a).symm)⟩

def Occ (G : SimpleGraph α) (A : Finset α) := ∃ x ∈ A, ∃ y ∈ A, G.Adj x y
def Common (G : SimpleGraph α) (C : I → Finset α) (x y : α) :=
  ∃ i, Occ G (C i) ∧ ∃ w ∈ C i, G.Adj x w ∧ G.Adj y w

structure Cover (G : SimpleGraph α) (C : I → Finset α) (X : Finset α) : Prop where
  cover : ∀ x, x ∈ X ∨ ∃ i, x ∈ C i
  few : X.card ≤ 3
  deg : ∀ i x, x ∈ C i → ((C i).filter (G.Adj x)).card ≤ 4

structure Safe (G : SimpleGraph α) (C : I → Finset α) (X : Finset α)
    : Prop extends Cover G C X where
  occ : (univ.filter fun i => Occ G (C i)).card ≤ 3
  ind : ∀ x ∈ X, ∀ i u, u ∈ C i → ∀ v ∈ C i, G.Adj u v → G.Adj x u → ¬ G.Adj x v
  tri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, G.Adj x y → G.Adj x z → ¬ G.Adj y z
  pairs : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z →
    Common G C x y → ¬ Common G C x z

lemma big_part (h : Cover G C X) (s : Finset α) (hs : s.card = 28) :
    ∃ i, 4 < (s ∩ C i).card := by
  by_contra! hn
  have hsub : s ⊆ X ∪ univ.biUnion (fun i => s ∩ C i) := by
    intro x hx
    rcases h.cover x with he | ⟨i,hi⟩
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hx,hi⟩⟩)
  have hb : (univ.biUnion fun i => s ∩ C i).card ≤ 24 := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ => hn i)).trans ?_)
    simp
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := h.few
  omega

structure Reading (G : SimpleGraph α) (C : I → Finset α) (X : Finset α) (r : Row) where
  f : V r ↪ α
  perm : I ≃ I
  arc : ∀ ⦃u v⦄, Arc r u v → G.Adj (f u) (f v)
  loc : ∀ v, f v ∈ X ∨ ∃ i, tag v = some i ∧ f v ∈ C (perm i)

lemma read_copy (h : Cover G C X) (hc : Copy G) :
    ∃ r, Nonempty (Reading G C X r) := by
  obtain ⟨f,hf⟩ := hc
  let s (u) := univ.image (fun i => f (blk u i))
  have hs (u) : (s u).card = 28 := by
    unfold s
    rw [card_image_of_injective _ (fun _ _ he => (Prod.mk.inj (Sum.inr.inj (f.injective he))).2)]
    simp
  choose d hd using fun u => big_part h (s u) (hs u)
  have avoid (u) (x : α) (a : ∀ i, G.Adj x (f (blk u i))) : x ∉ C (d u) := by
    intro hx
    apply (not_le.mpr (hd u))
    refine (card_le_card ?_).trans (h.deg _ _ hx)
    intro y hy
    obtain ⟨hy,hc⟩ := mem_inter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨hc,a i⟩
  have diff {u v} (e : Wire u v) : d u ≠ d v := by
    intro he
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_lt_of_lt (hd u))
    obtain ⟨hm,hm'⟩ := mem_inter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact avoid v _ (fun j => hf (.wire e i j)) (he ▸ hm')
  have inj : Function.Injective (fun i => d (.A i)) := by
    intro i j he
    by_contra hn
    exact diff (.anchor (.A i) j (Ne.symm hn)) he
  let π := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  let l u := π.symm (d u)
  have prop {u v} (e : Wire u v) : l u ≠ l v := fun he => diff e (π.symm.injective he)
  have ok (u) : allow u (l u) := by
    by_contra hn
    apply diff (.anchor u (l u) hn)
    exact (π.apply_symm_apply (d u)).symm
  obtain ⟨b,hb⟩ := (show ∃ b, l .S = ind b from ok .S)
  have br : l (.R b) = ind b ∨ ∃ r, group r = b ∧ l (.R b) = code r := ok (.R b)
  obtain ⟨r,rfl,hr⟩ := br.resolve_left (fun he => prop (.branch b) (hb.trans he.symm))
  have force (p : Path) (hp : p.row = r) : l (.W p) = p.j := by
    have hR : l (.R (group p.row)) = code p.row := hp.symm ▸ hr
    have hD : l (.D p) = code p.row ∨ l (.D p) = aux p := ok (.D p)
    have hW : l (.W p) = p.j ∨ l (.W p) = aux p := ok (.W p)
    have ha := hD.resolve_left (fun e => prop (.start p) (hR.trans e.symm))
    exact hW.resolve_right (fun e => prop (.middle p) (ha.trans e.symm))
  refine ⟨r,⟨⟨⟨fun v => f (test v),fun x y e => ?_⟩,π,fun {_ _} e => hf (.row e),?_⟩⟩⟩
  · exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj (f.injective e))).2
  · intro v
    rcases h.cover (f (test v)) with he|⟨j,hj⟩
    · exact .inl he
    refine .inr ⟨π.symm j,?_,by rw [Equiv.apply_symm_apply]; exact hj⟩
    by_contra hn
    let p : Path := ⟨(⟨r,v⟩,π.symm j), hn⟩
    have he : d (.W p) = j := π.symm.injective (force p rfl)
    exact avoid (.W p) _ (fun i => (hf (.touch p i)).symm) (he.symm ▸ hj)

lemma fits {β : Type} [Fintype β] (s : Finset α) (f : β → α)
    (inj : Function.Injective f) (h : ∀ b, f b ∈ s) : Fintype.card β ≤ s.card := by
  rw [← card_univ, ← card_image_of_injective univ inj]
  exact card_le_card (image_subset_iff.mpr fun b _ => h b)

namespace Reading
variable (w : Reading G C X r)
include w

lemma spec (x : Q r) : w.f (sp x) ∈ X := by
  rcases w.loc (sp x) with h|⟨_,hn,_⟩
  · exact h
  · cases hn

lemma size (h : X.card ≤ 3) : (shape r).q ≤ 3 := by
  simpa [Q] using (fits X (fun x => w.f (sp x)) (fun _ _ e => Sum.inl.inj
    (w.f.injective e)) w.spec).trans h

lemma escape {β : Type} [Fintype β] (g : β → V r) (inj : Function.Injective g)
    (out : ∀ b x, g b ≠ sp x) (h : X.card ≤ 3)
    (big : 3 < (shape r).q + Fintype.card β) : ∃ b, w.f (g b) ∉ X := by
  by_contra! hn
  let a : Q r ⊕ β → V r := Sum.elim sp g
  have ha : Function.Injective a := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Sum.inl.inj e)
    · exact (out y x e.symm).elim
    · exact (out x y e).elim
    · exact congrArg Sum.inr (inj e)
  have := fits X (w.f ∘ a) (w.f.injective.comp ha) (by
    rintro (x|x)
    · exact w.spec x
    · exact hn x)
  exact big.not_ge (by simpa [Q] using this.trans h)

lemma whole (i : P r) (h : X.card ≤ 3) (big : 3 < (shape r).q + (shape r).t) :
    ∃ t : T r, ∀ l : L r, w.f (st i t l) ∈ C (w.perm (pin i)) := by
  by_contra! hn
  choose g hg using hn
  obtain ⟨t,ht⟩ := w.escape (fun t => st i t (g t))
    (fun _ _ e => (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj
      (Sum.inr.inj e))).2).1) (fun _ _ e => nomatch e) h (by simpa [T] using big)
  obtain ⟨j,hj,hm⟩ := (w.loc _).resolve_left ht
  have e : pin i = j := Option.some.inj hj
  exact hg t (e.symm ▸ hm)

lemma occupied (h : X.card ≤ 3) (big : 3 < (shape r).q + (shape r).t)
    (hl : 0 < (shape r).l) (i : P r) : Occ G (C (w.perm (pin i))) := by
  obtain ⟨t,ht⟩ := w.whole i h big
  let l : L r := ⟨1, Nat.succ_lt_succ hl⟩
  exact ⟨_,ht 0,_,ht l,w.arc (.star i t l (by simp [l]))⟩

lemma star_bad (h : Safe G C X) (big : 3 < (shape r).q + (shape r).t)
    (hl : (shape r).l = 5) (hp : 0 < (shape r).p) : False := by
  let i : P r := ⟨0,hp⟩
  obtain ⟨t,ht⟩ := w.whole i h.few big
  let f (x : Fin (shape r).l) := w.f (st i t x.succ)
  have hi : Function.Injective f := by
    intro x y he
    exact Fin.succ_injective _ (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj
      (Sum.inr.inj (w.f.injective he)))).2).2
  have le := (fits _ f hi (fun x => mem_filter.mpr
    ⟨ht x.succ,w.arc (.star i t _ (Fin.succ_ne_zero x))⟩)).trans (h.deg _ _ (ht 0))
  simp [hl] at le

lemma four_bad (h : Safe G C X) (big : 3 < (shape r).q + (shape r).t)
    (hl : 0 < (shape r).l) (hp : (shape r).p = 4) : False := by
  have hi : Function.Injective (fun i : P r => w.perm (pin i)) :=
    fun _ _ e => Fin.ext (congrArg (Fin.val : I → ℕ) (w.perm.injective e))
  have le := (fits _ _ hi (fun i => mem_filter.mpr
    ⟨mem_univ _,w.occupied h.few big hl i⟩)).trans h.occ
  simp [P,hp] at le

lemma see_bad (h : Safe G C X) (hr : r = .d ∨ r = .g) : False := by
  have hq : 0 < (shape r).q := by rcases hr with rfl|rfl <;> decide
  have hp : 0 < (shape r).p := by rcases hr with rfl|rfl <;> decide
  have hl : 0 < (shape r).l := by rcases hr with rfl|rfl <;> decide
  let i : P r := ⟨0,hp⟩
  let x : Q r := ⟨0,hq⟩
  let l : L r := ⟨1,Nat.succ_lt_succ hl⟩
  obtain ⟨t,ht⟩ := w.whole i h.few (by rcases hr with rfl|rfl <;> decide)
  exact h.ind _ (w.spec x) _ _ (ht 0) _ (ht l) (w.arc (.star i t l (by simp [l])))
    (w.arc (.see x i t _ rfl hr)) (w.arc (.see x i t _ rfl hr))

lemma common (h : Safe G C X) (hq : (shape r).q = 3)
    (big : 3 < (shape r).q + (shape r).t) (hl : 0 < (shape r).l)
    (x y : Q r) (u : H r) (i : P r) (hi : extra u = pin i)
    (hx : x.val = 0) (hy : r = .i ∨ y.val = u.val+1) :
    Common G C (w.f (sp x)) (w.f (sp y)) := by
  obtain ⟨_,he⟩ := w.escape (fun _ : Unit => co u) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ e => nomatch e) h.few (by simp [hq])
  obtain ⟨j,hj,hm⟩ := (w.loc _).resolve_left he
  have e : j = pin i := (Option.some.inj hj).symm.trans hi
  subst j
  exact ⟨_,w.occupied h.few big hl i,_,hm,w.arc (.meet x u (.inr (.inl hx))),
    w.arc (.meet y u (hy.imp_right Or.inr))⟩

lemma overlap_bad (h : Safe G C X) (hq : (shape r).q = 3)
    (big : 3 < (shape r).q + (shape r).t) (hl : 0 < (shape r).l)
    (u v : H r) (i j : P r) (hi : extra u = pin i) (hj : extra v = pin j)
    (hu : u.val = 0) (hv : r = .i ∨ v.val = 1) : False := by
  let x : Q r := ⟨0,by omega⟩
  let y : Q r := ⟨1,by omega⟩
  let z : Q r := ⟨2,by omega⟩
  have neq (a b : Q r) (e : a.val ≠ b.val) : w.f (sp a) ≠ w.f (sp b) :=
    fun he => e (congrArg Fin.val (Sum.inl.inj (w.f.injective he)))
  exact h.pairs _ (w.spec x) _ (w.spec y) _ (w.spec z)
    (neq _ _ (by simp [x,y])) (neq _ _ (by simp [x,z])) (neq _ _ (by simp [y,z]))
    (w.common h hq big hl x y u i hi rfl (.inr (by simp [y,hu])))
    (w.common h hq big hl x z v j hj rfl (hv.imp_right (by simp [z])))

lemma impossible (h : Safe G C X) : False := by
  cases r with
  | a => exact (by decide : ¬ (shape .a).q ≤ 3) (w.size h.few)
  | b | e => exact w.star_bad h (by decide) rfl (by decide)
  | c | f => exact w.four_bad h (by decide) (by decide) rfl
  | d | g => exact w.see_bad h (by decide)
  | h =>
    exact h.tri _ (w.spec 0) _ (w.spec 1) _ (w.spec 2)
      (w.arc (.tri _ _ rfl (by decide))) (w.arc (.tri _ _ rfl (by decide)))
      (w.arc (.tri _ _ rfl (by decide)))
  | i => exact w.overlap_bad h rfl (by decide) (by decide) 0 0 0 0 rfl rfl rfl (.inl rfl)
  | j => exact w.overlap_bad h rfl (by decide) (by decide) 0 1 0 0 rfl rfl rfl (.inr rfl)
  | k => exact w.overlap_bad h rfl (by decide) (by decide) 0 1 0 1 rfl rfl rfl (.inr rfl)
end Reading

theorem exclude (h : Safe G C X) : ¬ Copy G := by
  intro hc
  obtain ⟨_,⟨w⟩⟩ := read_copy h.toCover hc
  exact w.impossible h


theorem not_six : ¬ F.Colorable 6 := by
  rintro ⟨c⟩
  let C (i : I) := univ.filter (fun x => c x = i)
  have no (i x) (hx : x ∈ C i) (y) (hy : y ∈ C i) : ¬ F.Adj x y :=
    fun he => c.valid he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have hs : Safe F C ∅ := by
    refine ⟨⟨fun x => .inr ⟨c x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,by simp,?_⟩,?_,?_,?_,?_⟩
    · intro i x hx
      have hz : (C i).filter (F.Adj x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        no i x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
      rw [hz]; decide
    · have ho (i) : ¬ Occ F (C i) := by
        rintro ⟨x,hx,y,hy,e⟩
        exact no i x hx y hy e
      simp [ho]
    all_goals simp
  exact exclude hs ⟨Function.Embedding.refl _,fun {_ _} e => .inl e⟩

theorem chromatic : (6 : ℕ∞) < Ffin.chromaticNumber := by
  change (↑(6 : ℕ) : ℕ∞) < _
  rw [lt_iff_not_ge, chromaticNumber_le_iff_colorable]
  rintro ⟨c⟩
  apply not_six
  refine ⟨Coloring.mk (c ∘ num) (fun {x y} e => c.valid ?_)⟩
  change F.Adj (num.symm (num x)) (num.symm (num y))
  simpa using e

theorem chi_eq : Ffin.chromaticNumber = 7 := by
  have hn : ¬ Ffin.Colorable 6 := fun h => chromatic.not_ge h.chromaticNumber_le
  have he := (chromaticNumber_eq_iff_colorable_not_colorable (G := Ffin) (n := 6)).mpr
    ⟨⟨coloring⟩,hn⟩
  norm_num at he
  exact he

-- Greedy extension with a real error budget e (in applications e = σa).
def Active (r : Row) : FV → Prop
  | .inl v => v.1 = r
  | .inr _ => False

lemma test_inj (r : Row) : Function.Injective (@test r) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj (Sum.inl.inj e)).2

lemma active_iff {r x} : Active r x ↔ ∃ v : V r, x = test v := by
  rcases x with ⟨s,v⟩|u
  · change s = r ↔ _
    constructor
    · rintro rfl; exact ⟨v,rfl⟩
    · rintro ⟨w,e⟩; exact (Sigma.mk.inj (Sum.inl.inj e)).1
  · simp [Active,test]

lemma lab_ne {x y} (hx : ¬Active r x) (hy : ¬Active r y) (h : F.Adj x y) :
    lab r x ≠ lab r y := by
  suffices ∀ ⦃a b⦄, ¬Active r a → ¬Active r b → Link a b → lab r a ≠ lab r b from
    Or.elim h (this hx hy) (fun e => (this hy hx e).symm)
  intro a b ha hb e
  cases e with
  | wire e _ _ => exact wire_ok r e
  | row e => exact base_ok e
  | touch p i =>
    change act r (.W p) ≠ base p.v.2
    rw [act, if_neg (show p.row ≠ r from hb)]
    exact (fresh p).2.2

lemma touch_only {x y} (hx : ¬ Active r x) (hy : Active r y) (h : F.Adj x y) :
    ∃ p : Path, ∃ i, x = blk (.W p) i ∧ y = .inl p.v ∧ p.row = r := by
  rcases h with e|e <;> cases e with
  | wire _ _ _ => exact False.elim hy
  | touch p i => first | exact ⟨p,i,rfl,rfl,hy⟩ | exact False.elim hy
  | row _ => exact (hx hy).elim

lemma touch_info {x} {v : V r} (hx : ¬ Active r x) (h : F.Adj x (test v)) :
    tag v ≠ some (lab r x) ∧ ∀ y, Active r y → F.Adj x y → y = test v := by
  obtain ⟨p,i,rfl,hv,hp⟩ := touch_only (y := test v) hx rfl h
  constructor
  · have h1 : tag v = tag p.v.2 := congrArg (fun z : TestV => tag z.2) (Sum.inl.inj hv)
    rw [h1]
    change tag p.v.2 ≠ some (act r (.W p))
    rw [act, if_pos hp]
    exact p.property
  · intro y hy he
    obtain ⟨q,j,eq,ey,_⟩ := touch_only hx hy he
    cases eq
    exact ey.trans hv.symm

def pool (G : SimpleGraph α) (C : I → Finset α) (r : Row) (π : I ≃ I)
    (f : FV → α) (x : FV) := (C (π (lab r x))).filter fun y =>
      ∀ z, Active r z → F.Adj x z → G.Adj y (f z)

structure Typical (G : SimpleGraph α) (C : I → Finset α) (bad : Finset α) (e : ℝ) : Prop where
  small : (bad.card : ℝ) ≤ e
  miss : ∀ i x, x ∈ C i → x ∉ bad → ∀ j, i ≠ j →
    (((C j).filter (fun y => ¬ G.Adj x y)).card : ℝ) ≤ e

lemma greedy {bad : Finset α} {e : ℝ} (t : Typical G C bad e) (π : I ≃ I)
    (f : FV → α)
    (init : ∀ x, Active r x → ∀ y, Active r y → x ≠ y →
      f x ≠ f y ∧ (F.Adj x y → G.Adj (f x) (f y)))
    (large : ∀ x, ¬Active r x → M + (M + 1 : ℝ) * e < (pool G C r π f x).card) :
    Copy G := by
  let A := univ.filter (Active r)
  let k x := π (lab r x)
  let good (s : Finset FV) (g : FV → α) :=
    (∀ x, Active r x → g x = f x) ∧
    (∀ x ∈ s, g x ∈ C (k x) ∧ g x ∉ bad) ∧
    (∀ x ∈ s ∪ A, ∀ y ∈ s ∪ A, x ≠ y →
      g x ≠ g y ∧ (F.Adj x y → G.Adj (g x) (g y)))
  have ha (x) : x ∈ A ↔ Active r x := by simp [A]
  have build (s : Finset FV) (hs : ∀ x ∈ s, ¬Active r x) : ∃ g, good s g := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨f,fun _ _ => rfl,by simp,by simpa only [empty_union, ha] using init⟩
    | @insert x s hn ih =>
      have hx := hs x (mem_insert_self _ _)
      have hs' (y) (h : y ∈ s) := hs y (mem_insert_of_mem h)
      obtain ⟨g,hg,hc,he⟩ := ih hs'
      let D (y) := if F.Adj x y then (C (k x)).filter (fun v => ¬ G.Adj (g y) v) else ∅
      have ep : 0 ≤ e := le_trans (by positivity) t.small
      have hd : ((s.biUnion D).card : ℝ) ≤ M * e := by
        calc
          _ ≤ (↑(∑ y ∈ s, (D y).card) : ℝ) := by exact_mod_cast card_biUnion_le
          _ = ∑ y ∈ s, ((D y).card : ℝ) := by simp
          _ ≤ ∑ _y ∈ s, e := by
            refine sum_le_sum fun y hy => ?_
            unfold D; split
            · rename_i h
              exact t.miss _ _ (hc y hy).1 (hc y hy).2 _
                (fun eq => lab_ne hx (hs' y hy) h (π.injective eq.symm))
            · simpa using ep
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) ep
      let E := univ.image g ∪ bad ∪ s.biUnion D
      have hE : (E.card : ℝ) ≤ M + (M + 1 : ℝ) * e := by
        have lim : (univ.image g).card ≤ M := card_image_le.trans (card_le_univ _)
        have H := (card_union_le (univ.image g ∪ bad) (s.biUnion D)).trans
          (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right lim _)) _)
        have H' : (E.card : ℝ) ≤ (M : ℝ) + bad.card + (s.biUnion D).card := by exact_mod_cast H
        linarith only [H',hd,t.small]
      obtain ⟨v,hv⟩ := sdiff_nonempty.mpr (show ¬ pool G C r π f x ⊆ E from
        fun u => (large x hx).not_ge ((Nat.cast_le.mpr (card_le_card u)).trans hE))
      obtain ⟨hp,ho⟩ := mem_sdiff.mp hv
      obtain ⟨hv,hp⟩ := mem_filter.mp hp
      have hvb : v ∉ bad := fun h => ho (mem_union_left _ (mem_union_right _ h))
      have pair (y) (hy : y ∈ s ∪ A) : v ≠ g y ∧ (F.Adj x y → G.Adj v (g y)) := by
        refine ⟨fun eq => ho (mem_union_left _ (mem_union_left _
          (mem_image.mpr ⟨y,mem_univ _,eq.symm⟩))),fun a => ?_⟩
        rcases mem_union.mp hy with hy|hy
        · by_contra h
          apply ho
          refine mem_union_right _ (mem_biUnion.mpr ⟨y,hy,?_⟩)
          unfold D; rw [if_pos a]
          exact mem_filter.mpr ⟨hv,fun e => h e.symm⟩
        · rw [hg y ((ha y).mp hy)]
          exact hp _ ((ha y).mp hy) a
      let u := Function.update g x v
      have ux : u x = v := Function.update_self ..
      have old (y) (hy : y ∈ s ∪ A) : u y = g y := by
        apply Function.update_of_ne
        rintro rfl
        exact (mem_union.mp hy).elim hn (fun h => hx ((ha _).mp h))
      refine ⟨u,fun y hy => (old y (mem_union_right _ ((ha y).mpr hy))).trans (hg y hy),?_,?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · rw [ux]; exact ⟨hv,hvb⟩
        · rw [old y (mem_union_left _ hy)]; exact hc y hy
      · rw [insert_union]
        intro a ha0 b hb0 ne
        rcases mem_insert.mp ha0 with rfl|ha' <;> rcases mem_insert.mp hb0 with rfl|hb'
        · exact (ne rfl).elim
        · rw [ux,old _ hb']; exact pair _ hb'
        · rw [ux,old _ ha']
          exact ⟨(pair _ ha').1.symm,fun e => ((pair _ ha').2 e.symm).symm⟩
        · rw [old _ ha',old _ hb']; exact he _ ha' _ hb' ne
  obtain ⟨g,_,_,hg⟩ := build (univ \ A) (fun x h => mt (ha x).mpr (mem_sdiff.mp h).2)
  rw [sdiff_union_of_subset (subset_univ _)] at hg
  exact ⟨⟨g,fun x y eq => Classical.byContradiction fun hn => (hg x (mem_univ _) y (mem_univ _) hn).1 eq⟩,
    fun {x y} h => (hg _ (mem_univ _) _ (mem_univ _) (F.ne_of_adj (.inl h))).2 (.inl h)⟩


theorem lift_row {bad : Finset α} {e b : ℝ} (t : Typical G C bad e)
    (slack : (M : ℝ) + (M + 1 : ℝ) * e < b) (sizes : ∀ i, b ≤ (C i).card)
    (π : I ≃ I) (f : V r ↪ α)
    (arc : ∀ ⦃x y⦄, Arc r x y → G.Adj (f x) (f y))
    (reach : ∀ x j, tag x ≠ some j → b ≤ ((C (π j)).filter (G.Adj (f x))).card) :
    Copy G := by
  have ne : Nonempty α := by
    have h := sizes 0
    have hp : 0 ≤ e := le_trans (by positivity) t.small
    have hb : 0 < b := lt_of_le_of_lt (by positivity) slack
    obtain ⟨x,_⟩ := card_pos.mp (Nat.cast_pos.mp (hb.trans_le h))
    exact ⟨x⟩
  let g := Function.extend (@test r) f (fun _ => Classical.choice ne)
  have hg (v : V r) : g (test v) = f v := (test_inj r).extend_apply _ _ _
  have aa {v w : V r} (h : Link (test v) (test w)) : G.Adj (f v) (f w) := by
    cases h with
    | row e => exact arc e
  apply greedy (r := r) t π g
  · intro x hx y hy hne
    obtain ⟨v,rfl⟩ := active_iff.mp hx
    obtain ⟨w,rfl⟩ := active_iff.mp hy
    rw [hg,hg]
    exact ⟨fun h => hne (congrArg test (f.injective h)),fun h =>
      Or.elim h aa (fun a => (aa a).symm)⟩
  · intro x hx
    apply slack.trans_le
    by_cases h : ∃ v : V r, F.Adj x (test v)
    · obtain ⟨v,hv⟩ := h
      obtain ⟨hn,uniq⟩ := touch_info hx hv
      refine (reach v _ hn).trans (Nat.cast_le.mpr (card_le_card ?_))
      intro y hy
      obtain ⟨hm,ha⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hm,fun z hz he => ?_⟩
      rw [uniq z hz he,hg]; exact ha.symm
    · refine (sizes (π (lab r x))).trans (Nat.cast_le.mpr (card_le_card ?_))
      intro y hy
      refine mem_filter.mpr ⟨hy,fun z hz he => ?_⟩
      obtain ⟨v,rfl⟩ := active_iff.mp hz
      exact (h ⟨v,he⟩).elim

-- Transversals on an arbitrary subset of the six parts.
section Count
variable [DecidableEq α]
def Sep (C : I → Finset α) := ∀ ⦃i j x⦄, x ∈ C i → x ∈ C j → i = j
def transv (C : I → Finset α) (k : ℕ) :=
  (univ.powersetCard k).biUnion fun s =>
    (s.pi C).image fun f => s.attach.image fun i => f i.val i.property

lemma transv_card (d : Sep C) (k) :
    (transv C k).card = ∑ s ∈ univ.powersetCard k, ∏ i ∈ s, (C i).card := by
  have recover {s : Finset I} {f : ∀ i, i ∈ s → α} (hf : f ∈ s.pi C) (i : I) :
      i ∈ s ↔ ∃ x ∈ s.attach.image (fun j => f j.val j.property), x ∈ C i := by
    constructor
    · intro hi; exact ⟨_,mem_image.mpr ⟨⟨i,hi⟩,mem_attach _ _,rfl⟩,mem_pi.mp hf _ hi⟩
    · rintro ⟨x,hx,hi⟩
      obtain ⟨⟨j,hj⟩,_,rfl⟩ := mem_image.mp hx
      exact (d (mem_pi.mp hf _ hj) hi) ▸ hj
  unfold transv
  rw [card_biUnion]
  · apply sum_congr rfl
    intro s _
    rw [← card_pi]
    apply card_image_of_injOn
    intro f hf g hg eq
    funext i hi
    have hm : f i hi ∈ s.attach.image (fun j => f j.val j.property) :=
      mem_image.mpr ⟨⟨i,hi⟩,mem_attach _ _,rfl⟩
    dsimp only at eq
    rw [eq] at hm
    obtain ⟨⟨j,hj⟩,_,he⟩ := mem_image.mp hm
    have h : g j hj ∈ C i := he.symm ▸ mem_pi.mp hf i hi
    have je := d (mem_pi.mp hg _ hj) h
    subst j; exact he.symm
  · intro s _ t _ ne
    apply Finset.disjoint_left.mpr
    intro z hz ht
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hz
    obtain ⟨g,hg,eq⟩ := mem_image.mp ht
    exact ne (by ext i; rw [recover hf,recover hg,eq])

def Thin (C : I → Finset α) (K : Finset α) :=
  ∀ i, ∀ x ∈ K, x ∈ C i → ∀ y ∈ K, y ∈ C i → x = y

lemma mem_transv {K : Finset α} {k} (d : Sep C) :
    K ∈ transv C k ↔ K.card = k ∧ (∀ x ∈ K, ∃ i, x ∈ C i) ∧ Thin C K := by
  constructor
  · intro h
    obtain ⟨s,hs,hf0⟩ := mem_biUnion.mp h
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hf0
    have hi := mem_pi.mp hf
    refine ⟨?_,?_,?_⟩
    · rw [card_image_of_injective,card_attach,(mem_powersetCard.mp hs).2]
      exact fun i j e => Subtype.ext (d (hi i i.property) (e.symm ▸ hi j j.property))
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨_,hi _ i.property⟩
    · intro i x hx hxi y hy hyi
      obtain ⟨⟨j,hj⟩,_,rfl⟩ := mem_image.mp hx
      obtain ⟨⟨l,hl⟩,_,rfl⟩ := mem_image.mp hy
      have h := (d (hi _ hj) hxi).trans (d (hi _ hl) hyi).symm
      subst j; rfl
  · rintro ⟨hk,hc,ht⟩
    let p (x) : I := if h : x ∈ K then (hc x h).choose else 0
    have hp (x) (hx : x ∈ K) : x ∈ C (p x) := by
      unfold p; rw [dif_pos hx]; exact (hc x hx).choose_spec
    have inj : Set.InjOn p K := by
      intro x hx y hy he
      exact ht _ _ hx (hp x hx) _ hy (he.symm ▸ hp y hy)
    refine mem_biUnion.mpr ⟨K.image p,mem_powersetCard.mpr
      ⟨subset_univ _,(card_image_of_injOn inj).trans hk⟩,?_⟩
    have ex (i) (hi : i ∈ K.image p) := mem_image.mp hi
    choose f hf he using ex
    refine mem_image.mpr ⟨f,mem_pi.mpr (fun i hi => ?_),?_⟩
    · exact (show C (p (f i hi)) = C i by rw [he i hi]) ▸ hp _ (hf i hi)
    · ext x; constructor
      · intro hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact hf _ i.property
      · intro hx
        let i : {i // i ∈ K.image p} := ⟨p x,mem_image_of_mem _ hx⟩
        exact mem_image.mpr ⟨i,mem_attach _ _,inj (hf _ i.property) hx (he _ i.property)⟩

variable [Fintype α] [DecidableRel G.Adj]
def inside (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) (k : ℕ) :=
  (G.cliqueFinset k).filter (· ⊆ S)
def internal (G : SimpleGraph α) [DecidableRel G.Adj] (C : I → Finset α) :=
  univ.biUnion fun i => inside G (C i) 2

lemma internal_card (d : Sep C) :
    (internal G C).card = ∑ i, (inside G (C i) 2).card := by
  apply card_biUnion
  intro i _ j _ ne
  apply Finset.disjoint_left.mpr
  intro K hi hj
  have hk := (mem_cliqueFinset_iff.mp (mem_filter.mp hi).1).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.card by omega)
  exact ne (d ((mem_filter.mp hi).2 hx) ((mem_filter.mp hj).2 hx))

lemma pair_in {x y : α} {i} (hx : x ∈ C i) (hy : y ∈ C i) (e : G.Adj x y) :
    {x,y} ∈ internal G C := by
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ?_,?_⟩⟩
  · exact ⟨by rw [coe_insert,coe_singleton,isClique_pair]; exact fun _ => e, card_pair e.ne⟩
  · exact insert_subset hx (singleton_subset_iff.mpr hy)

theorem count_A (d : Sep C) (S : Finset α) (cov : ∀ x ∈ S, ∃ i, x ∈ C i) (k : ℕ) :
    (inside G S k).card ≤
      (∑ s ∈ univ.powersetCard k, ∏ i ∈ s, (S ∩ C i).card) +
        (internal G C).card * Fintype.card α ^ (k-2) := by
  let D (i) := S ∩ C i
  have sep : Sep D := fun _ _ _ a b => d (mem_inter.mp a).2 (mem_inter.mp b).2
  let rest (e : Finset α) := (univ.powersetCard (k-2)).image (fun t => e ∪ t)
  have sub : inside G S k ⊆ transv D k ∪ (internal G C).biUnion rest := by
    intro K hK
    obtain ⟨h,hS⟩ := mem_filter.mp hK
    obtain ⟨hc,hk⟩ := mem_cliqueFinset_iff.mp h
    by_cases ht : Thin C K
    · apply mem_union_left
      refine (mem_transv sep).mpr ⟨hk,?_,?_⟩
      · intro x hx
        obtain ⟨i,hi⟩ := cov _ (hS hx)
        exact ⟨i,mem_inter.mpr ⟨hS hx,hi⟩⟩
      · exact fun i x hx a y hy b => ht i x hx (mem_inter.mp a).2 y hy (mem_inter.mp b).2
    · unfold Thin at ht
      push Not at ht
      obtain ⟨i,x,hx,hxi,y,hy,hyi,ne⟩ := ht
      have he : ({x,y} : Finset α) ⊆ K := insert_subset hx (singleton_subset_iff.mpr hy)
      refine mem_union_right _ (mem_biUnion.mpr ⟨_,pair_in hxi hyi (hc hx hy ne),
        mem_image.mpr ⟨K \ {x,y},mem_powersetCard.mpr ⟨subset_univ _,?_⟩,union_sdiff_of_subset he⟩⟩)
      rw [card_sdiff_of_subset he,hk,card_pair ne]
  rw [← transv_card sep]
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_sum (fun e _ => show (rest e).card ≤
    Fintype.card α ^ (k-2) from card_image_le.trans ?_)).trans ?_)
  · rw [card_powersetCard,card_univ]; exact Nat.choose_le_pow _ _
  · simp
end Count

namespace Lower
variable {s : ℕ}
abbrev Cell (s) := Fin s × Bool × Fin 4
abbrev Host (s) := B ⊕ I × Cell s
abbrev ex (x : B) : Host s := .inl x
abbrev ord (i : I) (u : Cell s) : Host s := .inr (i,u)
def part (s : ℕ) (i : I) := (univ : Finset (Cell s)).image (ord i)
def exc (s : ℕ) := univ.image (@ex s)
def side (x : B) := decide (x ≠ 0)
def sees (x : B) (i : I) (b : Bool) := i.val < 3 → side x = b

def adj : Host s → Host s → Prop
  | .inl x, .inl y => x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y
  | .inl x, .inr (j,v) => sees x j v.2.1
  | .inr (i,u), .inl y => sees y i u.2.1
  | .inr (i,u), .inr (j,v) =>
    i ≠ j ∨ i.val < 3 ∧ u.1 = v.1 ∧ u.2.1 ≠ v.2.1

def graph (s : ℕ) : SimpleGraph (Host s) where
  Adj := adj
  symm := ⟨by
    rintro (x|⟨i,u⟩) (y|⟨j,v⟩)
    · exact fun h => ⟨h.2.1,h.1,h.2.2.symm⟩
    · exact id
    · exact id
    · intro h
      by_cases e : i = j
      · subst j
        obtain ⟨hi,he,hn⟩ := Or.resolve_left h (not_not.mpr rfl)
        exact .inr ⟨hi,he.symm,hn.symm⟩
      · exact .inl (Ne.symm e)⟩
  loopless := ⟨by rintro (x|⟨i,u⟩) <;> simp [adj]⟩

lemma part_iff {i : I} {z : Host s} : z ∈ part s i ↔ ∃ u, ord i u = z := by
  simp [part]
lemma exc_iff {z : Host s} : z ∈ exc s ↔ ∃ x, ex x = z := by simp [exc]
lemma in_part (i : I) (u : Cell s) : ord i u ∈ part s i := part_iff.mpr ⟨_,rfl⟩
lemma ord_inj (i : I) : Function.Injective (@ord s i) :=
  fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
lemma part_size (i : I) : (part s i).card = 8*s := by
  rw [part,card_image_of_injective _ (ord_inj i)]
  simp [Cell]; ring

lemma sep (s) : Sep (part s) := by
  intro i j z a b
  obtain ⟨u,rfl⟩ := part_iff.mp a
  obtain ⟨v,e⟩ := part_iff.mp b
  exact (Prod.mk.inj (Sum.inr.inj e)).1.symm

lemma within {i} {u v : Cell s} (h : (graph s).Adj (ord i u) (ord i v)) :
    i.val < 3 ∧ u.1 = v.1 ∧ u.2.1 ≠ v.2.1 :=
  Or.resolve_left h (not_not.mpr rfl)

lemma occupied {i} (h : Occ (graph s) (part s i)) : i.val < 3 := by
  obtain ⟨x,hx,y,hy,he⟩ := h
  obtain ⟨u,rfl⟩ := part_iff.mp hx
  obtain ⟨v,rfl⟩ := part_iff.mp hy
  exact (within he).1

lemma same {x y} (h : Common (graph s) (part s) (ex x) (ex y)) : side x = side y := by
  obtain ⟨i,hi,z,hz,a,b⟩ := h
  obtain ⟨u,rfl⟩ := part_iff.mp hz
  exact (show sees x i u.2.1 from a) (occupied hi) |>.trans
    ((show sees y i u.2.1 from b) (occupied hi)).symm

lemma safe (s) : Safe (graph s) (part s) (exc s) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rintro (x|⟨i,u⟩)
    · exact .inl (exc_iff.mpr ⟨_,rfl⟩)
    · exact .inr ⟨i,in_part i u⟩
  · exact card_image_le.trans (by simp [B])
  · intro i x hx
    obtain ⟨u,rfl⟩ := part_iff.mp hx
    let f (k : Fin 4) := ord i (u.1,!u.2.1,k)
    refine (card_le_card (t := univ.image f) ?_).trans (card_image_le.trans (by simp))
    intro z hz
    obtain ⟨hm,ha⟩ := mem_filter.mp hz
    obtain ⟨v,rfl⟩ := part_iff.mp hm
    obtain ⟨_,he,hn⟩ := within ha
    have hb : (!u.2.1) = v.2.1 := (by decide : ∀ a b : Bool, a ≠ b → (!a) = b) _ _ hn
    exact mem_image.mpr ⟨v.2.2,mem_univ _,by simp [f,he,hb]⟩
  · refine (card_le_card (t := univ.image ind) ?_).trans (card_image_le.trans (by simp [B]))
    intro i hi
    exact mem_image.mpr ⟨⟨i.val,occupied (mem_filter.mp hi).2⟩,mem_univ _,rfl⟩
  · intro x hx i y hy z hz a b c
    obtain ⟨x,rfl⟩ := exc_iff.mp hx
    obtain ⟨u,rfl⟩ := part_iff.mp hy
    obtain ⟨v,rfl⟩ := part_iff.mp hz
    obtain ⟨hi,_,ne⟩ := within a
    exact ne (((show sees x i u.2.1 from b) hi).symm.trans ((show sees x i v.2.1 from c) hi))
  · intro x hx y hy z hz a b c
    obtain ⟨x,rfl⟩ := exc_iff.mp hx
    obtain ⟨y,rfl⟩ := exc_iff.mp hy
    obtain ⟨z,rfl⟩ := exc_iff.mp hz
    have no : ∀ x y z : B, (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y) →
      (x ≠ 0 ∧ z ≠ 0 ∧ x ≠ z) → ¬(y ≠ 0 ∧ z ≠ 0 ∧ y ≠ z) := by decide
    exact no x y z a b c
  · intro x hx y hy z hz a b c p q
    obtain ⟨x,rfl⟩ := exc_iff.mp hx
    obtain ⟨y,rfl⟩ := exc_iff.mp hy
    obtain ⟨z,rfl⟩ := exc_iff.mp hz
    have no : ∀ x y z : B, x ≠ y → x ≠ z → y ≠ z →
        side x = side y → side x ≠ side z := by decide
    exact no x y z (fun e => a (congrArg ex e)) (fun e => b (congrArg ex e))
      (fun e => c (congrArg ex e)) (same p) (same q)

lemma free (s) : ¬ Copy (graph s) := exclude (safe s)

def near (s) (x : B) (i : I) : Finset (Host s) :=
  if i.val < 3 then (univ : Finset (Fin s × Fin 4)).image
    (fun p => ord i (p.1,side x,p.2)) else part s i

lemma near_size (x : B) (i : I) :
    (near s x i).card = (if i.val < 3 then 4 else 8) * s := by
  unfold near; split
  · rw [card_image_of_injective]
    · simp; ring
    · intro u v e
      obtain ⟨h,g⟩ := Prod.mk.inj (ord_inj i e)
      exact Prod.ext h (Prod.mk.inj g).2
  · exact part_size i

lemma near_prop {x : B} {i} {z : Host s} (h : z ∈ near s x i) :
    z ∈ part s i ∧ (graph s).Adj (ex x) z := by
  unfold near at h; split at h
  · obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact ⟨in_part _ _, fun _ => rfl⟩
  · rename_i hn
    obtain ⟨u,rfl⟩ := part_iff.mp h
    exact ⟨in_part _ _,fun he => (hn he).elim⟩

-- A clique in the lower count is a fixed centre and a transversal.
abbrev E (s) := B × Fin s × Fin 4 × Fin 4
abbrev Head (s) := Unit ⊕ B ⊕ E s
def left (e : E s) := ord (ind e.1) (e.2.1,false,e.2.2.1)
def right (e : E s) := ord (ind e.1) (e.2.1,true,e.2.2.2)
def core : Head s → Finset (Host s)
  | .inl _ => ∅
  | .inr (.inl x) => {ex x}
  | .inr (.inr e) => {left e, right e}
def slots : Head s → I → Finset (Host s)
  | .inl _ => part s
  | .inr (.inl x) => near s x
  | .inr (.inr e) => fun i => if i = ind e.1 then ∅ else part s i
def key : Host s → Option I
  | .inl _ => none
  | .inr (i,_) => some i

lemma diff (e f : E s) : left e ≠ right f := by simp [left,right,ord]
lemma edge (e : E s) : (graph s).Adj (left e) (right e) :=
  .inr ⟨e.1.isLt,rfl,show false ≠ true by decide⟩

lemma two (e : E s) : ({left e, right e} : Finset (Host s)).card = 2 := card_pair (diff e e)

lemma core_inj : Function.Injective (@core s) := by
  intro a b h
  have hc := congrArg Finset.card h
  rcases a with ⟨⟩|x|e <;> rcases b with ⟨⟩|y|f <;>
    simp only [core,card_empty,card_singleton,two] at hc <;> try contradiction
  · rfl
  · simpa [core,ex] using h
  change ({left e,right e} : Finset (Host s)) = {left f,right f} at h
  apply congrArg Sum.inr
  apply congrArg Sum.inr
  have l : left e ∈ ({left f,right f} : Finset (Host s)) := h ▸ mem_insert_self _ _
  have r : right e ∈ ({left f,right f} : Finset (Host s)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  have hl : left e = left f := (mem_insert.mp l).resolve_right (fun a => diff _ _ (mem_singleton.mp a))
  have hr : right e = right f := mem_singleton.mp ((mem_insert.mp r).resolve_left (diff _ _).symm)
  obtain ⟨hi,hu⟩ := Prod.mk.inj (Sum.inr.inj hl)
  exact Prod.ext (Fin.ext (congrArg (Fin.val : I → ℕ) hi)) (Prod.ext (Prod.mk.inj hu).1
    (Prod.ext (Prod.mk.inj (Prod.mk.inj hu).2).2
      (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hr)).2).2).2))

lemma slot_part (h : Head s) (i) : slots h i ⊆ part s i := by
  rcases h with _|x|e
  · exact Subset.rfl
  · exact fun _ hz => (near_prop hz).1
  · simp only [slots]; split <;> simp

lemma slot_sep (h : Head s) : Sep (slots h) :=
  fun i j _ a b => sep s (slot_part h i a) (slot_part h j b)

lemma key_part {x : Host s} {i} (hx : x ∈ part s i) : key x = some i := by
  obtain ⟨u,rfl⟩ := part_iff.mp hx
  rfl

lemma with_core (h : Head s) (x) (hx : x ∈ core h) (i) (y) (hy : y ∈ slots h i) :
    key x ≠ key y ∧ (graph s).Adj x y := by
  have k := key_part (slot_part h i hy)
  rw [k]
  rcases h with _|a|e
  · simp [core] at hx
  · change x ∈ ({ex a} : Finset (Host s)) at hx
    rw [mem_singleton.mp hx]
    exact ⟨by simp [key],(near_prop (x := a) hy).2⟩
  · simp only [slots] at hy
    split at hy
    · simp at hy
    rename_i hn
    obtain ⟨u,rfl⟩ := part_iff.mp hy
    simp only [core,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> exact ⟨fun eq => hn (Option.some.inj eq).symm,.inl (Ne.symm hn)⟩

def fam (h : Head s) :=
  (transv (slots h) (6 - (core h).card)).image (fun K => core h ∪ K)

lemma separate (h : Head s) {K} (hk : K ∈ transv (slots h) (6 - (core h).card)) :
    ∀ x ∈ core h, ∀ y ∈ K, key x ≠ key y ∧ (graph s).Adj x y := by
  intro x hx y hy
  obtain ⟨i,hi⟩ := ((mem_transv (slot_sep h)).mp hk).2.1 _ hy
  exact with_core h x hx i y hi

lemma split_core (h : Head s) {K} (hk : K ∈ transv (slots h) (6 - (core h).card)) :
    Disjoint (core h) K := disjoint_left.mpr fun x a b => (separate h hk x a x b).1 rfl

lemma single (h : Head s) {K} (hk : K ∈ transv (slots h) (6 - (core h).card))
    {x y} (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ y) :
    key x ≠ key y ∧ (graph s).Adj x y := by
  obtain ⟨_,cov,thin⟩ := (mem_transv (slot_sep h)).mp hk
  obtain ⟨i,hi⟩ := cov _ hx
  obtain ⟨j,hj⟩ := cov _ hy
  have ne : i ≠ j := by rintro rfl; exact hn (thin _ _ hx hi _ hy hj)
  obtain ⟨u,rfl⟩ := part_iff.mp (slot_part h _ hi)
  obtain ⟨v,rfl⟩ := part_iff.mp (slot_part h _ hj)
  exact ⟨fun eq => ne (Option.some.inj eq),.inl ne⟩

def marked (K : Finset (Host s)) := K.filter fun x =>
  key x = none ∨ ∃ y ∈ K, x ≠ y ∧ key x = key y

lemma recover {h : Head s} {K} (hk : K ∈ fam h) : marked K = core h := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hk
  ext x
  rw [marked,mem_filter]
  constructor
  · rintro ⟨hx,hx'⟩
    rcases mem_union.mp hx with hx|hx
    · exact hx
    exfalso
    rcases hx' with he|⟨y,hy,n,he⟩
    · obtain ⟨i,hi⟩ := ((mem_transv (slot_sep h)).mp hs).2.1 _ hx
      rw [key_part (slot_part h _ hi)] at he; cases he
    · rcases mem_union.mp hy with hy|hy
      · exact (separate h hs _ hy _ hx).1 he.symm
      · exact (single h hs hx hy n).1 he
  · intro hx
    refine ⟨mem_union_left _ hx,?_⟩
    rcases h with _|a|e
    · simp [core] at hx
    · rw [show x = ex a from mem_singleton.mp hx]; exact .inl rfl
    · rcases mem_insert.mp hx with rfl|he
      · exact .inr ⟨right e, mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)),diff e e,rfl⟩
      · rw [mem_singleton.mp he]
        exact .inr ⟨left e,mem_union_left _ (mem_insert_self _ _),(diff e e).symm,rfl⟩


lemma fam_card (h : Head s) : (fam h).card =
    ∑ t ∈ univ.powersetCard (6 - (core h).card), ∏ i ∈ t, (slots h i).card := by
  rw [← transv_card (slot_sep h)]
  apply card_image_of_injOn
  intro A ha B hb e
  exact (union_sdiff_cancel_left (split_core h ha)).symm.trans
    ((congrArg (fun K => K \ core h) e).trans (union_sdiff_cancel_left (split_core h hb)))

lemma clique_core (h : Head s) : (graph s).IsClique (core h) := by
  rcases h with _|x|e
  · simp [core]
  · simp [core]
  · rw [core,coe_insert,coe_singleton,isClique_pair]
    exact fun _ => edge e

lemma clique_fam {h : Head s} {K} (hk : K ∈ fam h) : (graph s).IsNClique 6 K := by
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hk
  constructor
  · intro x hx y hy n
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact clique_core h hx hy n
    · exact (separate h hs _ hx _ hy).2
    · exact (separate h hs _ hy _ hx).2.symm
    · exact (single h hs hx hy n).2
  · have hc : (core h).card ≤ 6 := by
      rcases h with _|x|e <;> simp [core,two]
    rw [card_union_of_disjoint (split_core h hs),((mem_transv (slot_sep h)).mp hs).1,
      Nat.add_sub_of_le hc]

lemma count0 : (fam (s := s) (.inl ())).card = (8*s)^6 := by
  rw [fam_card]
  have h : (univ : Finset I).powersetCard 6 = {univ} := by
    simpa [I] using powersetCard_self (univ : Finset I)
  simp only [core,slots,card_empty,Nat.sub_zero,h,sum_singleton,part_size,prod_const]
  simp [I]

lemma count1 (x : B) :
    (fam (s := s) (.inr (.inl x))).card = 36864 * s^5 := by
  rw [fam_card]
  have v : (∑ t ∈ (univ : Finset I).powersetCard 5,
      ∏ i ∈ t, (if i.val < 3 then 4 else 8 : ℕ)) = 36864 := by decide
  simp only [core,card_singleton,slots,near_size,prod_mul_distrib,prod_const]
  change (∑ t ∈ (univ : Finset I).powersetCard 5,
    (∏ i ∈ t, (if i.val < 3 then 4 else 8 : ℕ)) * s^t.card) = _
  rw [← v,sum_mul]
  exact sum_congr rfl fun t ht => by rw [(mem_powersetCard.mp ht).2]

lemma count2 (e : E s) :
    5*(8*s)^4 ≤ (fam (.inr (.inr e))).card := by
  rw [fam_card, core,card_pair (diff e e)]
  let D := (univ : Finset I).erase (ind e.1)
  have hd : D.card = 5 := by simp [D,I]
  calc
    _ = ∑ _t ∈ D.powersetCard 4, (8*s)^4 := by
      rw [sum_const,smul_eq_mul,card_powersetCard,hd]; rfl
    _ = ∑ t ∈ D.powersetCard 4, ∏ i ∈ t, (slots (.inr (.inr e)) i).card := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
      have eq : (∏ i ∈ t, (slots (.inr (.inr e)) i).card) = ∏ _i ∈ t, 8*s := by
        refine prod_congr rfl (fun i hi => ?_)
        simp only [slots,if_neg (mem_erase.mp (ht hi)).1,part_size]
      rw [eq,prod_const,hc]
    _ ≤ _ := sum_le_sum_of_subset (fun t ht =>
      mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ht).2⟩)

def weight : Head s → ℕ
  | .inl _ => (8*s)^6
  | .inr (.inl _) => 36864*s^5
  | .inr (.inr _) => 5*(8*s)^4

lemma count (s) :
    8 * (8*s)^6 + 267 * (8*s)^5 ≤ 8 * ((graph s).cliqueFinset 6).card := by
  have le (h : Head s) : weight h ≤ (fam h).card := by
    rcases h with ⟨⟩|x|e
    · exact count0.ge
    · exact (count1 x).ge
    · exact count2 e
  have pd : Set.PairwiseDisjoint ((univ : Finset (Head s)) : Set (Head s)) (@fam s) := by
    intro h _ g _ ne
    exact Finset.disjoint_left.mpr fun _ a b => ne (core_inj ((recover a).symm.trans (recover b)))
  have sub : univ.biUnion (@fam s) ⊆ (graph s).cliqueFinset 6 := by
    intro K hk
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp hk
    exact mem_cliqueFinset_iff.mpr (clique_fam hh)
  calc
    _ = 8 * ∑ h : Head s, weight h := by
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
      simp [weight,E,B]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum fun h _ => le h).trans
      ((card_biUnion pd).symm.le.trans (card_le_card sub)))

def equiv (s) : Host s ≃ Fin (48*s+3) :=
  Fintype.equivFinOfCardEq (by simp [Host,Cell,I,B]; ring)

def model (s) := (graph s).comap (equiv s).symm

lemma model_free (s) : ¬ ContainsCopy Ffin (model s) := by
  intro h
  obtain ⟨f,hf⟩ := copy_iff.mp h
  exact free s ⟨f.trans (equiv s).symm.toEmbedding,fun {_ _} e => hf e⟩

lemma model_count (s) :
    8 * (8*s)^6 + 267 * (8*s)^5 ≤ 8 * ((model s).cliqueFinset 6).card := by
  refine (count s).trans (Nat.mul_le_mul_left _ ?_)
  let f (K : Finset (Host s)) := K.map (equiv s).toEmbedding
  have hi : Function.Injective f := Finset.map_injective _
  rw [← card_image_of_injective _ hi]
  apply card_le_card
  intro K hK
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hK
  obtain ⟨hc,hk⟩ := mem_cliqueFinset_iff.mp ht
  refine mem_cliqueFinset_iff.mpr ⟨?_,(card_map _).trans hk⟩
  intro x hx y hy ne
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
  change (graph s).Adj ((equiv s).symm (equiv s u)) ((equiv s).symm (equiv s v))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact hc hu hv (fun e => ne (congrArg (equiv s) e))
end Lower

lemma extremal_bdd {m n k} (J : SimpleGraph (Fin m)) :
    BddAbove {t | ∃ G : SimpleGraph (Fin n), ¬ ContainsCopy J G ∧ t = (G.cliqueFinset k).card} := by
  refine ⟨Fintype.card (Finset (Fin n)),?_⟩
  rintro _ ⟨G,_,rfl⟩
  exact card_le_univ _

theorem lower8 (s : ℕ) : 8 * (8*s)^6 + 267 * (8*s)^5 ≤
    8 * cliqueExtremal Ffin 6 (48*s+3) := by
  exact (Lower.model_count s).trans (Nat.mul_le_mul_left _ (le_csSup
    (extremal_bdd Ffin) ⟨Lower.model s,Lower.model_free s,rfl⟩))

theorem lower (s : ℕ) : (8*s)^6 + 267 * (8*s)^5 / 8 ≤
    cliqueExtremal Ffin 6 (48*s+3) := by
  have := lower8 s
  omega

end
end G6

namespace G6
open Finset SimpleGraph OMA.S_arxiv_2301_01137 GerbnerH1
open scoped Classical
noncomputable section
-- Real cardinalities and the eleven forbidden configurations.
abbrev sz {α : Type} (S : Finset α) : ℝ := S.card
section
variable {α : Type} {G : SimpleGraph α} {C : I → Finset α} {X S : Finset α}
  {t l : ℕ} {r : Row}

def nb (G : SimpleGraph α) (S : Finset α) (x : α) := S.filter (G.Adj x)
def miss (G : SimpleGraph α) (S : Finset α) (x : α) := S.filter (fun y => ¬ G.Adj x y)

lemma sz_nn (S : Finset α) : 0 ≤ sz S := Nat.cast_nonneg _
lemma sz_le {S T : Finset α} (h : S ⊆ T) : sz S ≤ sz T := Nat.cast_le.mpr (card_le_card h)
lemma partsum (G : SimpleGraph α) (S : Finset α) (x : α) :
    sz (nb G S x) + sz (miss G S x) = sz S := by
  exact_mod_cast card_filter_add_card_filter_not (s := S) (G.Adj x)

lemma draw {k : ℕ} (h : k ≤ S.card) : ∃ f : Fin k ↪ α, ∀ i, f i ∈ S := by
  let g := (Fin.castLEEmb h).trans S.equivFin.symm.toEmbedding
  exact ⟨g.trans (Function.Embedding.subtype _),fun i => (g i).property⟩

structure Bundle (G : SimpleGraph α) (S : Finset α) (t l : ℕ) where
  f : (Fin t × Fin (l+1)) ↪ α
  mem : ∀ z, f z ∈ S
  edge : ∀ i j, j ≠ 0 → G.Adj (f (i,0)) (f (i,j))

abbrev Has (G : SimpleGraph α) (S : Finset α) (t l) := Nonempty (Bundle G S t l)

structure Board (G : SimpleGraph α) (C : I → Finset α) (X : Finset α) : Prop where
  sep : Sep C
  away : ∀ i, Disjoint (C i) X
  no : ∀ {r : Row} (π : I ≃ I) (f : V r ↪ α),
    (∀ ⦃u v⦄, Arc r u v → G.Adj (f u) (f v)) →
    (∀ u, f u ∈ X ∨ ∃ i, tag u = some i ∧ f u ∈ C (π i)) → False

lemma pin_inj : Function.Injective (@pin r) :=
  fun _ _ e => Fin.ext (congrArg (Fin.val : I → ℕ) e)

lemma Board.play (b : Board G C X)
    (x : Q r ↪ α) (hx : ∀ i, x i ∈ X) (π : I ≃ I)
    (w : H r ↪ α) (hw : ∀ i, w i ∈ C (π (extra i)))
    (a : ∀ i : P r, Bundle G (C (π (pin i))) (shape r).t (shape r).l)
    (apart : ∀ i z j, (a i).f z ≠ w j)
    (see : r = .d ∨ r = .g → ∀ y : Q r, y.val = 0 → ∀ i z, G.Adj (x y) ((a i).f z))
    (tri : r = .h → ∀ u v, u ≠ v → G.Adj (x u) (x v))
    (meet : ∀ y : Q r, ∀ j : H r, (r = .i ∨ y.val = 0 ∨ y.val = j.val+1) →
      G.Adj (x y) (w j)) : False := by
  let f : V r → α := Sum.elim x (Sum.elim (fun p => (a p.1).f p.2) w)
  have off {z i} (h : z ∈ C i) (j) : z ≠ x j :=
    fun e => Finset.disjoint_left.mp (b.away i) h (e.symm ▸ hx j)
  have hi : Function.Injective f := by
    rintro (u|⟨i,z⟩|u) (v|⟨j,t⟩|v) e
    · exact congrArg sp (x.injective e)
    · exact (off ((a j).mem t) u e.symm).elim
    · exact (off (hw v) u e.symm).elim
    · exact (off ((a i).mem z) v e).elim
    · change (a i).f z = (a j).f t at e
      have eq : i = j := pin_inj (π.injective (b.sep ((a i).mem z) (e.symm ▸ (a j).mem t)))
      subst j; rw [(a i).f.injective e]
    · exact (apart i z v e).elim
    · exact (off (hw u) v e).elim
    · exact (apart j t u e.symm).elim
    · exact congrArg co (w.injective e)
  apply b.no π ⟨f,hi⟩
  · intro u v e
    cases e with
    | star i j k hn => exact (a i).edge j k hn
    | see y i j k hy hr => exact see hr _ hy i (j,k)
    | tri u v hr hn => exact tri hr _ _ hn
    | meet y j e => exact meet y j e
  · rintro (u|⟨i,z⟩|u)
    · exact .inl (hx u)
    · exact .inr ⟨pin i,rfl,(a i).mem z⟩
    · exact .inr ⟨extra u,rfl,hw u⟩

def emptyEmb {β : Type} [IsEmpty β] : β ↪ α :=
  ⟨isEmptyElim,fun i => isEmptyElim i⟩

lemma Board.plain (b : Board G C X) (hr : (shape r).h = 0)
    (x : Q r ↪ α) (hx : ∀ i, x i ∈ X)
    (p : P r ↪ I) (S : P r → Finset α) (sub : ∀ i, S i ⊆ C (p i))
    (a : ∀ i, Has G (S i) (shape r).t (shape r).l)
    (see : r = .d ∨ r = .g → ∀ y : Q r, y.val = 0 → ∀ i z, z ∈ S i → G.Adj (x y) z)
    (tri : r = .h → ∀ u v, u ≠ v → G.Adj (x u) (x v)) : False := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair pin p pin_inj p.injective
  have : IsEmpty (H r) := by unfold H; rw [hr]; infer_instance
  let g (i) := Classical.choice (a i)
  exact b.play x hx π emptyEmb (fun i => isEmptyElim i)
    (fun i => ⟨(g i).f,fun z => by rw [hπ]; exact sub i ((g i).mem z),(g i).edge⟩)
    (fun _ _ j => isEmptyElim j)
    (fun h y hy i z => see h y hy i _ ((g i).mem z)) tri (fun _ j => isEmptyElim j)

lemma Board.few (b : Board G C X) : X.card ≤ 3 := by
  by_contra! h
  obtain ⟨x,hx⟩ := draw (k := 4) h
  exact b.plain (r := .a) rfl x hx emptyEmb (fun _ => ∅) (fun _ => empty_subset _)
    (fun i => Fin.elim0 i) (by simp) (by simp)

lemma Board.stars (b : Board G C X) (i : I) : ¬ Has G (C i) 4 5 := by
  intro a
  exact b.plain (r := .b) rfl emptyEmb (fun i => Fin.elim0 i)
    ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => C i)
    (fun _ => Subset.rfl) (fun _ => a) (by simp) (by simp)

lemma Board.matches (b : Board G C X) :
    (univ.filter fun i => Has G (C i) 4 1).card ≤ 3 := by
  by_contra! h
  obtain ⟨p,hp⟩ := draw (k := 4) h
  exact b.plain (r := .c) rfl emptyEmb (fun i => Fin.elim0 i) p (fun i => C (p i))
    (fun _ => Subset.rfl) (fun i => (mem_filter.mp (hp i)).2) (by simp) (by simp)

lemma Board.localMatch (b : Board G C X) {x} (hx : x ∈ X) (i) :
    ¬ Has G (nb G (C i) x) 3 1 := by
  intro a
  exact b.plain (r := .d) rfl ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => hx)
    ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => nb G (C i) x)
    (fun _ => filter_subset _ _) (fun _ => a)
    (fun _ _ _ _ _ hz => (mem_filter.mp hz).2) (by simp)

lemma Board.degree (b : Board G C X) (h : X.card = 3) (i : I) :
    ¬ Has G (C i) 1 5 := by
  obtain ⟨x,hx⟩ := draw h.ge
  intro a
  exact b.plain (r := .e) rfl x hx
    ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => C i)
    (fun _ => Subset.rfl) (fun _ => a) (by simp) (by simp)

lemma oneEdge {u v} (hu : u ∈ S) (hv : v ∈ S) (e : G.Adj u v) : Has G S 1 1 := by
  let f : Fin 2 → α := ![u,v]
  have hi : Function.Injective f := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [f,e.ne,e.ne.symm]
  refine ⟨⟨⟨fun p => f p.2,fun p q eq => Prod.ext (Subsingleton.elim _ _) (hi eq)⟩,?_,?_⟩⟩
  · rintro ⟨_,i⟩; fin_cases i
    · exact hu
    · exact hv
  · intro i j hn; fin_cases j
    · exact (hn rfl).elim
    · exact e

lemma Board.occupied (b : Board G C X) (h : X.card = 3) :
    (univ.filter fun i => Occ G (C i)).card ≤ 3 := by
  obtain ⟨x,hx⟩ := draw h.ge
  by_contra! hn
  obtain ⟨p,hp⟩ := draw (k := 4) hn
  apply b.plain (r := .f) rfl x hx p (fun i => C (p i))
    (fun _ => Subset.rfl) _ (by simp) (by simp)
  intro i
  obtain ⟨_,hu,_,hv,e⟩ := (mem_filter.mp (hp i)).2
  exact oneEdge hu hv e

def triple {x y z : α} (h : x ≠ y) (g : x ≠ z) (k : y ≠ z) : B ↪ α :=
  ⟨![x,y,z],by
    intro i j; fin_cases i <;> fin_cases j <;> simp [h,g,k,h.symm,g.symm,k.symm]⟩

lemma triple_mem {x y z} {h : x ≠ y} {g : x ≠ z} {k : y ≠ z}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (i : B) : triple h g k i ∈ X := by
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

lemma Board.indep (b : Board G C X) (h : X.card = 3) {x} (hx : x ∈ X) (i)
    {u v} (hu : u ∈ C i) (hv : v ∈ C i) (e : G.Adj u v)
    (a : G.Adj x u) (c : G.Adj x v) : False := by
  have he : 2 ≤ (X.erase x).card := by rw [card_erase_of_mem hx,h]
  obtain ⟨p,hp⟩ := draw he
  obtain ⟨ny,hy⟩ := mem_erase.mp (hp 0)
  obtain ⟨nz,hz⟩ := mem_erase.mp (hp 1)
  let f := triple ny.symm nz.symm (p.injective.ne (by decide : (0 : Fin 2) ≠ 1))
  refine b.plain (r := .g) rfl f (triple_mem hx hy hz)
    ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => nb G (C i) x)
    (fun _ => filter_subset _ _) (fun _ =>
      oneEdge (mem_filter.mpr ⟨hu,a⟩) (mem_filter.mpr ⟨hv,c⟩) e) ?_ (by simp)
  intro _ y hy _ z hz
  have : y = 0 := Fin.ext hy
  subst y; exact (mem_filter.mp hz).2

lemma Board.triangle (b : Board G C X) {x y z} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (a : G.Adj x y) (c : G.Adj x z) (d : G.Adj y z) : False := by
  refine b.plain (r := .h) rfl (triple a.ne c.ne d.ne) (triple_mem hx hy hz)
    emptyEmb (fun _ => ∅) (fun _ => empty_subset _) (fun i => Fin.elim0 i) (by simp) ?_
  intro _ i j hn
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;> first | exact (hn rfl).elim | exact a | exact a.symm | exact c | exact c.symm | exact d | exact d.symm
end

-- Packing and counting edges.
section
variable {α : Type} {G : SimpleGraph α} {S D : Finset α} {t l : ℕ}

lemma star_at {x : α} (hx : x ∈ S) (h : l ≤ (nb G S x).card) :
    ∃ f : Fin (l+1) ↪ α, (∀ i, f i ∈ S) ∧ ∀ i, i ≠ 0 → G.Adj (f 0) (f i) := by
  obtain ⟨a,ha⟩ := draw h
  let f : Fin (l+1) → α := Fin.cases x a
  have hi : Function.Injective f := by
    intro i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [f,Fin.cases_zero,Fin.cases_succ]
    · exact fun _ => trivial
    · exact fun e => ((mem_filter.mp (ha _)).2.ne e).elim
    · exact fun e => ((mem_filter.mp (ha _)).2.ne e.symm).elim
    · exact fun e => congrArg Fin.succ (a.injective e)
  refine ⟨⟨f,hi⟩,?_,?_⟩
  · intro i; cases i using Fin.cases with
    | zero => exact hx
    | succ i => exact (mem_filter.mp (ha i)).1
  · intro i; cases i using Fin.cases with
    | zero => exact fun n => (n rfl).elim
    | succ i => exact fun _ => (mem_filter.mp (ha i)).2

variable [DecidableEq α]
lemma pack_more (f : Fin (l+1) ↪ α) (hf : ∀ i, f i ∈ S)
    (he : ∀ i, i ≠ 0 → G.Adj (f 0) (f i))
    (g : Has G (S \ univ.image f) t l) : Has G S (t+1) l := by
  obtain ⟨g⟩ := g
  let a (i : Fin (t+1)) (j : Fin (l+1)) : α := Fin.cases (f j) (fun k => g.f (k,j)) i
  have sep (i z) : f i ≠ g.f z := fun e => (mem_sdiff.mp (g.mem z)).2
    (mem_image.mpr ⟨i,mem_univ _,e⟩)
  refine ⟨⟨⟨fun z => a z.1 z.2,?_⟩,?_,?_⟩⟩
  · rintro ⟨i,j⟩ ⟨k,m⟩
    cases i using Fin.cases <;> cases k using Fin.cases <;> simp only [a,Fin.cases_zero,Fin.cases_succ]
    · exact fun e => Prod.ext rfl (f.injective e)
    · exact fun e => (sep _ _ e).elim
    · exact fun e => (sep _ _ e.symm).elim
    · intro e
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj (g.f.injective e)
      exact Prod.ext (congrArg Fin.succ e₁) e₂
  · rintro ⟨i,j⟩
    cases i using Fin.cases with
    | zero => exact hf _
    | succ i => exact (mem_sdiff.mp (g.mem (i,j))).1
  · intro i j hn
    cases i using Fin.cases with
    | zero => exact he j hn
    | succ i => exact g.edge i j hn

def Low (G : SimpleGraph α) (S : Finset α) (l : ℕ) :=
  ∀ x ∈ S, (nb G S x).card < l

lemma pack_cover (h : ¬ Has G S (t+1) l) :
    ∃ D ⊆ S, D.card ≤ t*(l+1) ∧ Low G (S \ D) l := by
  induction t generalizing S with
  | zero =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    rw [sdiff_empty]
    intro x hx
    by_contra! hn
    obtain ⟨f,hf,he⟩ := star_at hx hn
    change ¬ Has G S 1 l at h
    exact h ⟨⟨⟨fun z => f z.2,fun _ _ e => Prod.ext (Subsingleton.elim _ _) (f.injective e)⟩,
      fun z => hf _,fun _ => he⟩⟩
  | succ t ih =>
    by_cases hl : Low G S l
    · exact ⟨∅,empty_subset _,by simp,by simpa⟩
    unfold Low at hl
    push Not at hl
    obtain ⟨x,hx,hx'⟩ := hl
    obtain ⟨f,hf,he⟩ := star_at hx hx'
    obtain ⟨D,hD,hc,hd⟩ := ih (S := S \ univ.image f) (fun e => h (pack_more f hf he e))
    refine ⟨univ.image f ∪ D,union_subset (image_subset_iff.mpr fun i _ => hf i)
      (hD.trans sdiff_subset),?_,by rw [sdiff_sdiff_left] at hd; exact hd⟩
    rw [Nat.succ_mul,add_comm (t * (l+1))]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp)) hc)

omit [DecidableEq α] in
lemma Low.noEdge (h : Low G S 1) {u v} (hu : u ∈ S) (hv : v ∈ S) (a : G.Adj u v) : False :=
  (h u hu).not_ge (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,a⟩⟩)

variable [Fintype α]

lemma in_two {K} (h : K ∈ inside G S 2) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ K = {x,y} := by
  obtain ⟨h,sub⟩ := mem_filter.mp h
  obtain ⟨hc,hs⟩ := mem_cliqueFinset_iff.mp h
  obtain ⟨x,y,hn,rfl⟩ := card_eq_two.mp hs
  exact ⟨x,sub (mem_insert_self _ _),y,sub (mem_insert_of_mem (mem_singleton_self _)),
    hc (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) hn,rfl⟩

omit [DecidableEq α] [Fintype α] in
lemma sz_bi {β : Type} [DecidableEq β] (D : Finset α) (f : α → Finset β) {b : ℝ}
    (hf : ∀ x ∈ D, sz (f x) ≤ b) : sz (D.biUnion f) ≤ sz D * b := by
  calc
    _ ≤ (↑(∑ x ∈ D, (f x).card) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ x ∈ D, sz (f x) := by simp [sz]
    _ ≤ ∑ _x ∈ D, b := sum_le_sum hf
    _ = _ := by rw [sum_const,nsmul_eq_mul]

def hits (G : SimpleGraph α) (S : Finset α) (x : α) :=
  (inside G S 2).filter (x ∈ ·)

lemma hits_le (G : SimpleGraph α) (S : Finset α) (x) :
    sz (hits G S x) ≤ sz (nb G S x) := by
  let f (y : α) := ({x,y} : Finset α)
  refine (sz_le (T := (nb G S x).image f) ?_).trans (Nat.cast_le.mpr card_image_le)
  intro K h
  obtain ⟨hk,hx⟩ := mem_filter.mp h
  obtain ⟨u,hu,v,hv,e,rfl⟩ := in_two hk
  rcases mem_insert.mp hx with rfl|h
  · exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,e⟩,rfl⟩
  · have eq : x = v := mem_singleton.mp h
    subst x
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,e.symm⟩,Finset.pair_comm v u⟩

lemma covered_edges {d : ℝ} (cov : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → x ∈ D ∨ y ∈ D)
    (deg : ∀ x ∈ D, sz (nb G S x) ≤ d) : sz (inside G S 2) ≤ sz D*d := by
  refine (sz_le ?_).trans (sz_bi D (hits G S) fun x hx => (hits_le _ _ _).trans (deg x hx))
  intro K h
  obtain ⟨x,hx,y,hy,e,hk⟩ := in_two h
  rcases cov x hx y hy e with ho|ho
  · exact mem_biUnion.mpr ⟨x,ho,mem_filter.mpr ⟨h,by simp [hk]⟩⟩
  · exact mem_biUnion.mpr ⟨y,ho,mem_filter.mpr ⟨h,by simp [hk]⟩⟩

lemma edge_remove {d : ℝ} (deg : ∀ x ∈ D, sz (nb G S x) ≤ d) :
    sz (inside G S 2) ≤ sz (inside G (S \ D) 2) + sz D*d := by
  refine (sz_le (T := inside G (S \ D) 2 ∪ D.biUnion (hits G S)) ?_).trans ?_
  · intro K h
    by_cases hd : ∃ x ∈ D, x ∈ K
    · obtain ⟨x,hx,hk⟩ := hd
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨h,hk⟩⟩)
    · obtain ⟨hg,hs⟩ := mem_filter.mp h
      exact mem_union_left _ (mem_filter.mpr ⟨hg,fun x hx => mem_sdiff.mpr
        ⟨hs hx,fun h => hd ⟨x,h,hx⟩⟩⟩)
  · refine le_trans ?_ (add_le_add (le_refl _) (sz_bi D (hits G S)
      (fun x hx => (hits_le _ _ _).trans (deg x hx))))
    unfold sz; exact_mod_cast card_union_le _ _

lemma edge_low (h : Low G S 5) : sz (inside G S 2) ≤ 2*sz S := by
  have doub : 2 * (inside G S 2).card = ∑ x ∈ S, (hits G S x).card := by
    simp only [hits,card_filter]
    rw [sum_comm]
    have eq (K) (hk : K ∈ inside G S 2) : (∑ x ∈ S, if x ∈ K then 1 else 0 : ℕ) = 2 := by
      rw [← card_filter]
      have hd : S.filter (· ∈ K) = K := by
        ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun hx => (mem_filter.mp hk).2 hx
      rw [hd]; exact (mem_cliqueFinset_iff.mp (mem_filter.mp hk).1).2
    rw [sum_congr rfl eq,sum_const,smul_eq_mul,mul_comm]
  have le : 2 * (inside G S 2).card ≤ S.card * 4 := by
    rw [doub,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun x hx => (Nat.cast_le (α := ℝ) |>.mp (hits_le _ _ _)).trans
      (Nat.le_of_lt_succ (h x hx))
  exact_mod_cast (show (inside G S 2).card ≤ 2*S.card by omega)
end

def err (a : ℝ) := a / 100000000
def cap (a : ℝ) := a + err a
lemma err_nn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ err a := div_nonneg ha (by norm_num)
lemma cap_nn {a : ℝ} (ha : 0 ≤ a) : 0 ≤ cap a := add_nonneg ha (err_nn ha)

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {C : I → Finset α} {X Y S : Finset α} {a : ℝ}
def ordSet (C : I → Finset α) := univ.biUnion C

structure Layout (G : SimpleGraph α) (C : I → Finset α) (X Y : Finset α) (a : ℝ)
    : Prop extends Board G C X where
  big : 1000000000 ≤ a
  total : (Fintype.card α : ℝ) = 6*a+3
  upper : ∀ i, sz (C i) ≤ cap a
  deg : ∀ i x, x ∈ C i → sz (nb G (C i) x) ≤ err a
  cross : ∀ i x, x ∈ C i → ∀ j, i ≠ j → sz (miss G (C j) x) ≤ 0.06*a
  cover : ∀ z, z ∈ X ∨ z ∈ Y ∨ z ∈ ordSet C
  count : sz (ordSet C) = 6*a+3-sz X-sz Y
  tiny : sz Y ≤ err a
  loss : ∀ y ∈ Y, sz (inside G (nb G univ y) 5) ≤ 0.96*a^5

omit [Fintype α] in
lemma sz_sub {S D : Finset α} (h : D ⊆ S) : sz (S \ D) = sz S - sz D := by
  unfold sz; rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

omit [Fintype α] [DecidableEq α] in
lemma nb_mono {S D : Finset α} (h : D ⊆ S) (x) : nb G D x ⊆ nb G S x :=
  filter_subset_filter _ h

lemma few_edges {n : ℕ} {d : ℝ} (hn : ¬ Has G S (n+1) 1) (hd : 0 ≤ d)
    (deg : ∀ x ∈ S, sz (nb G S x) ≤ d) : sz (inside G S 2) ≤ (n*2:ℝ)*d := by
  obtain ⟨D,hs,hc,h⟩ := pack_cover hn
  refine (covered_edges (D := D) ?_ (fun x hx => deg x (hs hx))).trans
    (mul_le_mul_of_nonneg_right (by unfold sz; exact_mod_cast hc) hd)
  intro x hx y hy e
  by_contra! hh
  exact h.noEdge (mem_sdiff.mpr ⟨hx,hh.1⟩) (mem_sdiff.mpr ⟨hy,hh.2⟩) e

namespace Layout
variable (w : Layout G C X Y a)
include w

lemma pos : 0 < a := by linarith only [w.big]
lemma nn : 0 ≤ err a := err_nn w.pos.le
lemma ca : 0 < cap a := add_pos_of_pos_of_nonneg w.pos w.nn
lemma small (i) (h : ¬Has G (C i) 4 1) :
    sz (inside G (C i) 2) ≤ 6*err a := by
  have le := few_edges (n := 3) h w.nn (w.deg i)
  norm_num at le; exact le

lemma bounds (i : I) :
    sz (inside G (C i) 2) ≤ 2 * cap a + 18 * err a ∧
    ∀ x ∈ X, sz (inside G (C i) 2) ≤
      4 * (cap a - sz (nb G (C i) x)) + 22 * err a := by
  obtain ⟨D,hD,hd,h⟩ := pack_cover (t := 3) (w.stars i)
  have rm := edge_remove (G := G) (S := C i) (D := D) (fun x hx => w.deg i x (hD hx))
  have dd : sz D * err a ≤ 18 * err a := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show D.card ≤ 18 from hd) |>.trans (by norm_num)) w.nn
  constructor
  · have ls := (sz_le (sdiff_subset : C i \ D ⊆ C i)).trans (w.upper i)
    linarith only [ls,edge_low h,rm,dd]
  intro x hx
  let N := nb G (C i) x
  obtain ⟨R,hR,hr,g⟩ := pack_cover (t := 2) (w.localMatch hx i)
  have hN : N ⊆ C i := filter_subset _ _
  have hR' : R ⊆ C i := hR.trans hN
  have rr := edge_remove (G := G) (S := C i \ D) (D := R) (d := err a)
    (fun y hy => (sz_le (nb_mono sdiff_subset y)).trans (w.deg i y (hR' hy)))
  have rd : sz R * err a ≤ 4 * err a := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show R.card ≤ 4 from hr) |>.trans (by norm_num)) w.nn
  let T := (C i \ D) \ R
  let U := T \ N
  have sub : T ⊆ C i \ D := sdiff_subset
  have cc : sz (inside G T 2) ≤ sz U * 4 := by
    apply covered_edges
    · intro u hu v hv e
      by_contra! hh
      exact g.noEdge (mem_sdiff.mpr ⟨Classical.byContradiction fun hn => hh.1 (mem_sdiff.mpr ⟨hu,hn⟩),
        (mem_sdiff.mp hu).2⟩) (mem_sdiff.mpr ⟨Classical.byContradiction fun hn => hh.2 (mem_sdiff.mpr ⟨hv,hn⟩),
        (mem_sdiff.mp hv).2⟩) e
    · intro u hu
      have le : (nb G T u).card ≤ 4 :=
        (card_le_card (nb_mono sub u)).trans (Nat.le_of_lt_succ (h u (sub (mem_sdiff.mp hu).1)))
      unfold sz; exact_mod_cast le
  have cu : sz U ≤ sz (C i) - sz N := by
    rw [← sz_sub hN]
    exact sz_le fun _ hz => mem_sdiff.mpr ⟨sdiff_subset (sub (mem_sdiff.mp hz).1),(mem_sdiff.mp hz).2⟩
  change sz (inside G (C i) 2) ≤ 4*(cap a - sz N) + 22*err a
  linarith only [w.upper i,cu,cc,rr,rd,rm,dd]
end Layout
end

section
variable {α : Type} {G : SimpleGraph α} {C : I → Finset α} {S X : Finset α}
lemma spare (m : Has G S 4 1) {β : Type} [Fintype β] (h : Fintype.card β < 4)
    (w : β → α) : ∃ g : Bundle G S 1 1, ∀ z j, g.f z ≠ w j := by
  obtain ⟨m⟩ := m
  have ex : ∃ i, ∀ j k, m.f (i,j) ≠ w k := by
    by_contra! hn
    choose j k hk using hn
    have hi : Function.Injective k := fun u v eq => (Prod.mk.inj (m.f.injective
      ((hk u).trans ((congrArg w eq).trans (hk v).symm)))).1
    exact h.not_ge (by simpa using Fintype.card_le_of_injective _ hi)
  obtain ⟨i,hi⟩ := ex
  exact ⟨⟨⟨fun z => m.f (i,z.2),fun _ _ e => Prod.ext (Subsingleton.elim _ _)
    (Prod.mk.inj (m.f.injective e)).2⟩,fun _ => m.mem _,fun _ => m.edge i⟩,fun z => hi z.2⟩

lemma Board.overlap (b : Board G C X) {r : Row}
    (hr : r = .i ∨ r = .j ∨ r = .k) (x : Q r ↪ α) (hx : ∀ i, x i ∈ X)
    (p : P r ↪ I) (hp : ∀ i, Has G (C (p i)) 4 1)
    (w : H r ↪ α) (hw : ∀ j, ∃ i, extra j = pin i ∧ w j ∈ C (p i))
    (ha : ∀ y : Q r, ∀ j : H r, (r = .i ∨ y.val = 0 ∨ y.val = j.val+1) →
      G.Adj (x y) (w j)) : False := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair pin p pin_inj p.injective
  have hw' (j) : w j ∈ C (π (extra j)) := by
    obtain ⟨i,hi,hm⟩ := hw j
    rw [hi,hπ]; exact hm
  have hm (i : P r) : ∃ g : Bundle G (C (π (pin i))) (shape r).t (shape r).l,
      ∀ z j, g.f z ≠ w j := by
    rw [hπ]
    rcases hr with rfl|rfl|rfl <;> exact spare (hp i) (by simp [H,shape]) w
  choose a he using hm
  exact b.play x hx π w hw' a he
    (by rcases hr with rfl|rfl|rfl <;> simp)
    (by rcases hr with rfl|rfl|rfl <;> simp) ha

def twoEmb {α : Type} {u v : α} (h : u ≠ v) : Fin 2 ↪ α :=
  ⟨![u,v],by intro i j; fin_cases i <;> fin_cases j <;> simp [h,h.symm]⟩

lemma Board.pairs (b : Board G C X) (rich : ∀ i, Occ G (C i) → Has G (C i) 4 1)
    {x y z} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (h : x ≠ y) (g : x ≠ z) (k : y ≠ z)
    (a : Common G C x y) (d : Common G C x z) : False := by
  obtain ⟨i,oi,u,hu,xu,yu⟩ := a
  obtain ⟨j,oj,v,hv,xv,zv⟩ := d
  let f := triple h g k
  have hf : ∀ t, f t ∈ X := triple_mem hx hy hz
  by_cases e : u = v
  · subst v
    refine b.overlap (r := .i) (by simp) f hf
      ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => rich i oi)
      ⟨fun _ => u,fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => ⟨0,rfl,hu⟩) ?_
    intro y _ _
    change Fin 3 at y
    fin_cases y
    · exact xu
    · exact yu
    · exact zv
  have ha (y : Fin 3) (l : Fin 2) (he : y.val = 0 ∨ y.val = l.val+1) :
      G.Adj (f y) (twoEmb e l) := by
    fin_cases y <;> fin_cases l <;> first | exact xu | exact xv | exact yu | exact zv | simp at he
  by_cases ij : i = j
  · subst j
    refine b.overlap (r := .j) (by simp) f hf
      ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩ (fun _ => rich i oi)
      (twoEmb e) ?_ (fun y l he => ha y l (he.resolve_left (by decide)))
    intro l; change Fin 2 at l
    fin_cases l
    · exact ⟨0,rfl,hu⟩
    · exact ⟨0,rfl,hv⟩
  · refine b.overlap (r := .k) (by simp) f hf (twoEmb ij) ?_
      (twoEmb e) ?_ (fun y l he => ha y l (he.resolve_left (by decide)))
    · intro l; change Fin 2 at l
      fin_cases l
      · exact rich _ oi
      · exact rich _ oj
    · intro l; change Fin 2 at l
      fin_cases l
      · exact ⟨0,rfl,hu⟩
      · exact ⟨1,rfl,hv⟩

lemma Board.safe (b : Board G C X) (h : X.card = 3)
    (cov : ∀ x, x ∈ X ∨ ∃ i, x ∈ C i) (rich : ∀ i, Occ G (C i) → Has G (C i) 4 1) :
    Safe G C X := by
  refine ⟨⟨cov,b.few,?_⟩,b.occupied h,fun _ hx i _ hu _ hv => b.indep h hx i hu hv,
    fun _ hx _ hy _ hz => b.triangle hx hy hz,
    fun _ hx _ hy _ hz => b.pairs rich hx hy hz⟩
  intro i x hx
  by_contra! hn
  obtain ⟨f,hf,he⟩ := star_at (l := 5) (G := G) hx hn
  exact b.degree h i ⟨⟨⟨fun z => f z.2,fun _ _ e => Prod.ext (Subsingleton.elim _ _) (f.injective e)⟩,
    fun _ => hf _,fun _ => he⟩⟩
end

-- Elementary symmetric sums on six coordinates.
section
variable {x y d : I → ℝ} {U : ℝ}
lemma erase_size (i : I) : (univ.erase i).card = 5 := by simp [I]

lemma five (x : I → ℝ) :
    esym univ x 5 = ∑ i, ∏ j ∈ univ.erase i, x j := by
  have he : (univ : Finset I).powersetCard 5 = univ.image univ.erase := by
    symm
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => mem_powersetCard.mpr ⟨subset_univ _,erase_size i⟩
    · rw [card_image_of_injOn univ.erase_injOn,card_powersetCard]
      simp [I]
  rw [esym,he,sum_image univ.erase_injOn]

lemma prod_cap (h : ∀ i, 0 ≤ x i) (u : ∀ i, x i ≤ U) (S : Finset I) :
    (∏ i ∈ S, x i) ≤ U^S.card := by
  rw [← prod_const]
  exact prod_le_prod (fun i _ => h i) (fun i _ => u i)

lemma prod_pick (h : ∀ i, 0 ≤ x i) (u : ∀ i, x i ≤ U) {S : Finset I}
    {i} (hi : i ∈ S) : (∏ j ∈ S, x j) ≤ x i * U^(S.card-1) := by
  rw [← mul_prod_erase _ _ hi,← card_erase_of_mem hi]
  exact mul_le_mul_of_nonneg_left (prod_cap h u _) (h i)

lemma prod_lip (hu : 0 ≤ U) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hd : ∀ i, 0 ≤ d i) (ux : ∀ i, x i ≤ U) (uy : ∀ i, y i ≤ U)
    (le : ∀ i, x i ≤ y i + d i) (S : Finset I) :
    (∏ i ∈ S, x i) ≤ (∏ i ∈ S, y i) + (∑ i ∈ S, d i) * U^(S.card-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,card_insert_of_notMem hi,Nat.add_sub_cancel]
    by_cases hs : S = ∅
    · simpa [hs] using le i
    have hpow : U^(S.card-1)*U = U^S.card := by
      rw [← pow_succ,Nat.sub_add_cancel (card_pos.mpr (nonempty_iff_ne_empty.mpr hs))]
    have h1 := mul_le_mul_of_nonneg_right (le i) (prod_nonneg (s := S) fun j _ => hx j)
    have h2 := mul_le_mul_of_nonneg_left ih (hy i)
    have h3 := mul_le_mul_of_nonneg_left (prod_cap hx ux S) (hd i)
    have h4 := mul_le_mul_of_nonneg_left (uy i)
      (mul_nonneg (sum_nonneg (s := S) fun j _ => hd j) (pow_nonneg hu (S.card-1)))
    rw [mul_assoc _ _ U, hpow] at h4
    linarith only [h1,h2,h3,h4]

lemma five_lip (hu : 0 ≤ U) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hd : ∀ i, 0 ≤ d i) (ux : ∀ i, x i ≤ U) (uy : ∀ i, y i ≤ U)
    (le : ∀ i, x i ≤ y i + d i) :
    esym univ x 5 ≤ esym univ y 5 + 5*(∑ i, d i)*U^4 := by
  rw [five,five]
  have h (i : I) := prod_lip hu hx hy hd ux uy le (univ.erase i)
  have hs (i : I) : ∑ j ∈ univ.erase i, d j = (∑ j, d j) - d i :=
    eq_sub_of_add_eq (sum_erase_add _ d (mem_univ i))
  refine (sum_le_sum (s := univ) fun i _ => h i).trans ?_
  simp only [erase_size,show 5-1=4 from rfl,hs,sum_add_distrib,← sum_mul,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [I]; linarith

lemma five_poor (_hu : 0 ≤ U) (hx : ∀ i, 0 ≤ x i) (ux : ∀ i, x i ≤ U)
    {i j : I} (ne : i ≠ j) :
    esym univ x 5 ≤ (x j + 5*x i)*U^4 := by
  rw [five,← add_sum_erase _ _ (mem_univ i)]
  have h (z k : I) (hn : k ≠ z) :
      (∏ m ∈ univ.erase z, x m) ≤ x k * U^4 := by
    simpa only [erase_size] using prod_pick hx ux (mem_erase.mpr ⟨hn,mem_univ _⟩)
  refine (add_le_add (h i j ne.symm) (sum_le_sum fun z hz =>
    h z i (mem_erase.mp hz).1.symm)).trans ?_
  rw [sum_const,erase_size,nsmul_eq_mul]; norm_num; linarith

lemma four_sparse (_hu : 0 ≤ U) (hx : ∀ i, 0 ≤ x i) (ux : ∀ i, x i ≤ U)
    (i : I) : esym univ x 4 ≤ 5*U^4+10*x i*U^3 := by
  let S := (univ : Finset I).powersetCard 4
  let T := (univ.erase i).powersetCard 4
  have sub : T ⊆ S := fun t ht => mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp ht).2⟩
  have cT : T.card = 5 := by unfold T; rw [card_powersetCard,erase_size]; rfl
  have cc : (S \ T).card = 10 := by
    rw [card_sdiff_of_subset sub,cT]; unfold S; rw [card_powersetCard,card_univ]; rfl
  let f (t : Finset I) := ∏ j ∈ t, x j
  have h₁ (t) (ht : t ∈ T) : f t ≤ U^4 := by
    simpa only [(mem_powersetCard.mp ht).2] using prod_cap hx ux t
  have h₂ (t) (ht : t ∈ S \ T) : f t ≤ x i*U^3 := by
    obtain ⟨hs,nt⟩ := mem_sdiff.mp ht
    have hc := (mem_powersetCard.mp hs).2
    have hi : i ∈ t := by
      by_contra hn
      exact nt (mem_powersetCard.mpr ⟨fun j hj => mem_erase.mpr
        ⟨fun e => hn (e ▸ hj),mem_univ _⟩,hc⟩)
    simpa only [hc] using prod_pick hx ux hi
  change (∑ t ∈ S, f t) ≤ _
  rw [← sum_sdiff sub]
  refine (add_le_add (sum_le_sum h₂) (sum_le_sum h₁)).trans ?_
  rw [sum_const,sum_const,cc,cT,nsmul_eq_mul,nsmul_eq_mul]; norm_num; linarith

def half (P : Finset I) (U : ℝ) (i : I) := if i ∈ P then U/2 else U
lemma half_five {P : Finset I} (hp : P.card = 3) (hu : 0 < U) :
    esym univ (half P U) 5 = 9/8*U^5 := by
  have hc : (univ \ P).card = 3 := by rw [card_sdiff_of_subset (subset_univ _),hp,card_univ]; rfl
  have all : ∏ i, half P U i = U^6/8 := by
    rw [← prod_sdiff (subset_univ P)]
    have g : (∏ i ∈ univ \ P, half P U i) = ∏ _i ∈ univ \ P, U :=
      prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
    have f : (∏ i ∈ P, half P U i) = ∏ _i ∈ P, U/2 :=
      prod_congr rfl fun i hi => if_pos hi
    rw [g,f,prod_const,prod_const,hc,hp]; ring
  have v (i : I) : (∏ j ∈ univ.erase i, half P U j) =
      if i ∈ P then U^5/4 else U^5/8 := by
    have he := prod_erase_mul univ (half P U) (mem_univ i)
    rw [all,half] at he
    apply mul_right_cancel₀ hu.ne'
    split <;> split at he <;> first | contradiction | linarith only [he]
  rw [five,sum_congr rfl (fun i _ => v i),← sum_sdiff (subset_univ P)]
  rw [sum_congr rfl (fun i hi => if_neg (mem_sdiff.mp hi).2),
      sum_congr (s₁ := P) rfl (fun i hi => if_pos hi)]
  rw [sum_const,sum_const,hc,hp,nsmul_eq_mul,nsmul_eq_mul]; norm_num; ring
end

-- Absolute deficits. Dividing their sum by cap a gives Δ.
section
def cut (y : I → ℝ) (j i : I) := if i = j then 3/4*y i else y i

lemma cut_five (y : I → ℝ) (j : I) :
    esym univ (cut y j) 5 = 3/4 * esym univ y 5 + 1/4 * ∏ i ∈ univ.erase j, y i := by
  have he (i) (hi : i ∈ univ.erase j) :
      (∏ k ∈ univ.erase i, cut y j k) = 3/4 * ∏ k ∈ univ.erase i, y k := by
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,mem_univ _⟩
    have h : (∏ k ∈ (univ.erase i).erase j, cut y j k) =
        ∏ k ∈ (univ.erase i).erase j, y k :=
      prod_congr rfl fun k hk => if_neg (mem_erase.mp hk).1
    rw [← mul_prod_erase _ (cut y j) hj,← mul_prod_erase _ y hj,h]
    simp only [cut,if_true,mul_assoc]
  have hj : (∏ k ∈ univ.erase j, cut y j k) = ∏ k ∈ univ.erase j, y k :=
    prod_congr rfl fun k hk => if_neg (mem_erase.mp hk).1
  rw [five,five,← add_sum_erase univ (fun i => ∏ k ∈ univ.erase i, cut y j k) (mem_univ j),
      ← add_sum_erase univ (fun i => ∏ k ∈ univ.erase i, y k) (mem_univ j),
      hj,sum_congr rfl he,← mul_sum]
  ring

variable {α : Type} [DecidableEq α] [Fintype α] {G : SimpleGraph α}
  {C : I → Finset α} {X Y : Finset α} {a : ℝ} {P : Finset I}
-- We keep gaps in edge units. Dividing their sum by cap a gives Δ.
def gap (G : SimpleGraph α) (C : I → Finset α) (a : ℝ) (P : Finset I) (i : I) :=
  if i ∈ P then 2*cap a - max (sz (inside G (C i) 2) - 22*err a) 0 else 0

def loss5 (G : SimpleGraph α) (C : I → Finset α) (a : ℝ) (P : Finset I) (x : α) : ℝ :=
  if ∃ i, i ∉ P ∧ sz (nb G (C i) x) ≤ 3/4*cap a then 1/4 else 0

def MainParts (G : SimpleGraph α) (C : I → Finset α) (P : Finset I) :=
  P.card = 3 ∧ ∀ i, Has G (C i) 4 1 → i ∈ P

omit [DecidableEq α] [Fintype α] in
lemma main_parts (b : Board G C X) : ∃ P, MainParts G C P := by
  obtain ⟨P,h,_,e⟩ := exists_subsuperset_card_eq (subset_univ _) b.matches
    (by simp [I] : 3 ≤ (univ : Finset I).card)
  exact ⟨P,e,fun i hi => h (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

namespace Layout
variable (w : Layout G C X Y a)
include w
lemma gap_nn (P : Finset I) (i) : 0 ≤ gap G C a P i := by
  unfold gap; split
  · exact sub_nonneg.mpr (max_le (by linarith only [(w.bounds i).1,w.nn])
      (by linarith only [w.ca]))
  · exact le_rfl

lemma total_edges (hp : MainParts G C P) :
    sz (internal G C) ≤ 6 * cap a - (∑ i, gap G C a P i) + 84 * err a := by
  have hc : (univ \ P).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _),hp.1,card_univ]; rfl
  have h (i) : sz (inside G (C i) 2) + gap G C a P i ≤
      if i ∈ P then 2*cap a + 22*err a else 6*err a := by
    unfold gap; split
    · linarith only [le_max_left (sz (inside G (C i) 2) - 22*err a) 0]
    · rename_i n; rw [add_zero]; exact w.small i (mt (hp.2 i) n)
  have s := sum_le_sum (s := univ) (fun i _ => h i)
  let f (i : I) := if i ∈ P then 2*cap a + 22*err a else 6*err a
  have e : ∑ i, f i = 6*cap a + 84*err a := by
    rw [← sum_sdiff (subset_univ P)]
    have e₁ : (∑ i ∈ univ \ P, f i) = ∑ _i ∈ univ \ P, 6*err a :=
      sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
    have e₂ : (∑ i ∈ P, f i) = ∑ _i ∈ P, (2*cap a + 22*err a) :=
      sum_congr rfl fun i hi => if_pos hi
    rw [e₁,e₂,sum_const,sum_const,hc,hp.1,nsmul_eq_mul,nsmul_eq_mul]; norm_num; ring
  rw [sum_add_distrib] at s
  have t : sz (internal G C) = ∑ i, sz (inside G (C i) 2) := by
    unfold sz; rw [internal_card w.sep,Nat.cast_sum]
  rw [t]
  have t₀ := s.trans e.le
  linarith only [t₀]

lemma m_le (hp : MainParts G C P) : sz (internal G C) ≤ 7*a := by
  have h := w.total_edges hp
  have g := sum_nonneg (s := univ) fun i _ => w.gap_nn P i
  unfold cap err at h
  linarith only [h,g,w.pos]

lemma special_est (hp : MainParts G C P) {x} (hx : x ∈ X) :
    esym univ (fun i => sz (nb G (C i) x)) 5 ≤
      (9/8 - loss5 G C a P x)*(cap a)^5 + 5/4*(∑ i, gap G C a P i)*(cap a)^4 := by
  let v i := sz (nb G (C i) x)
  let y := half P (cap a)
  let d i := gap G C a P i / 4
  have vn (i) : 0 ≤ v i := sz_nn _
  have vu (i) : v i ≤ cap a := (sz_le (filter_subset _ _)).trans (w.upper i)
  have yn (i) : 0 ≤ y i := by unfold y half; split <;> linarith only [w.ca]
  have yu (i) : y i ≤ cap a := by unfold y half; split <;> linarith only [w.ca]
  have dn (i) : 0 ≤ d i := div_nonneg (w.gap_nn _ _) (by norm_num)
  have le (i) : v i ≤ y i + d i := by
    have m := (w.bounds i).2 x hx
    have h := vu i
    unfold v at h
    unfold v d y half gap; split
    · rcases max_choice (sz (inside G (C i) 2) - 22 * err a) 0 with e|e <;>
        rw [e] <;> linarith only [h,m]
    · linarith only [h]
  have e : 5 * (∑ i, d i) = 5/4 * ∑ i, gap G C a P i := by
    unfold d; rw [← sum_div]; ring
  have val : esym univ y 5 = 9/8*(cap a)^5 := half_five hp.1 w.ca
  change esym univ v 5 ≤ _
  unfold loss5; split
  · rename_i h
    obtain ⟨j,hj,hl⟩ := h
    have yj : y j = cap a := if_neg hj
    have nn (i) : 0 ≤ cut y j i := by unfold cut; split <;> linarith only [yn i]
    have uu (i) : cut y j i ≤ cap a := by unfold cut; split <;> linarith only [yu i,w.ca]
    have lc (i) : v i ≤ cut y j i + d i := by
      unfold cut; split
      · subst i; rw [yj]; exact hl.trans (le_add_of_nonneg_right (dn _))
      · exact le _
    have prod : (∏ i ∈ univ.erase j, y i) = (cap a)^5/8 := by
      have hc : ((univ.erase j) \ P).card = 2 := by
        rw [card_sdiff_of_subset (show P ⊆ univ.erase j from fun i hi =>
          mem_erase.mpr ⟨fun eq => hj (eq ▸ hi),mem_univ _⟩),erase_size,hp.1]
      have hs : P ⊆ univ.erase j := fun i hi =>
        mem_erase.mpr ⟨fun eq => hj (eq ▸ hi),mem_univ _⟩
      rw [← prod_sdiff hs]
      have g : (∏ i ∈ univ.erase j \ P, y i) = ∏ _i ∈ univ.erase j \ P, cap a :=
        prod_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
      have f : (∏ i ∈ P, y i) = ∏ _i ∈ P, cap a / 2 := prod_congr rfl fun i hi => if_pos hi
      rw [g,f,prod_const,prod_const,hc,hp.1]; ring
    refine (five_lip w.ca.le vn nn dn vu uu lc).trans ?_
    rw [e,cut_five,val,prod]; exact le_of_eq (by ring)
  · refine (five_lip w.ca.le vn yn dn vu yu le).trans ?_
    rw [e,val,sub_zero]

-- (C) Each special vertex with a deficient outside neighborhood costs another quarter.
lemma special_sum (hp : MainParts G C P) :
    (∑ x ∈ X, esym univ (fun i => sz (nb G (C i) x)) 5) ≤
    (sz X * (9/8) - ∑ x ∈ X, loss5 G C a P x) * (cap a)^5 +
      sz X * (5/4)*(∑ i, gap G C a P i)*(cap a)^4 := by
  refine (sum_le_sum (fun _ hx => w.special_est hp hx)).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold sz; exact le_of_eq (by ring)
end Layout
end

-- The four types of non-transversal cliques.
section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {C : I → Finset α} {X Y K S : Finset α} {a : ℝ}
omit [Fintype α] in
lemma ord_cov {x} : x ∈ ordSet C ↔ ∃ i, x ∈ C i := by simp [ordSet]
omit [Fintype α] in
lemma ord_sub (C : I → Finset α) (i : I) : C i ⊆ ordSet C :=
  fun _ hx => ord_cov.mpr ⟨i,hx⟩
omit [Fintype α] in
lemma nb_part (C : I → Finset α) (x) (i) :
    nb G (ordSet C) x ∩ C i = nb G (C i) x := by
  ext y; simp only [nb,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ord_sub _ _ h.1,h.2⟩,h.1⟩⟩

lemma count_real (G : SimpleGraph α) (h : Sep C) (k : ℕ) (S : Finset α) (hs : S ⊆ ordSet C) :
    sz (inside G S k) ≤ esym univ (fun i => sz (S ∩ C i)) k +
      sz (internal G C)*(Fintype.card α : ℝ)^(k-2) := by
  have e := count_A (G := G) h S (fun _ hx => ord_cov.mp (hs hx)) k
  unfold sz esym
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_prod,Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr e

lemma count_nb (G : SimpleGraph α) (h : Sep C) (k : ℕ) (x) :
    sz (inside G (nb G (ordSet C) x) k) ≤ esym univ (fun i => sz (nb G (C i) x)) k +
      sz (internal G C)*(Fintype.card α : ℝ)^(k-2) := by
  simpa only [nb_part] using count_real G h k (nb G (ordSet C) x) (filter_subset _ _)

def addBase (S : Finset α) (T : Finset (Finset α)) := T.image (S ∪ ·)
omit [Fintype α] in
lemma addBase_le (S : Finset α) (T) : sz (addBase S T) ≤ sz T :=
  Nat.cast_le.mpr card_image_le

lemma residual {U : Finset α} (hk : G.IsNClique 6 K) (hs : S ⊆ K)
    (hu : ∀ x ∈ K, x ∉ S → x ∈ U) :
    K ∈ addBase S (inside G U (6-S.card)) := by
  refine mem_image.mpr ⟨K \ S,mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ⟨?_,?_⟩,?_⟩,
    union_sdiff_of_subset hs⟩
  · intro x hx y hy; exact hk.1 (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
  · rw [card_sdiff_of_subset hs,hk.2]
  · exact fun x hx => hu x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2

lemma res_v {x} (hk : G.IsNClique 6 K) (hx : x ∈ K) (hu : ∀ y ∈ K, y ≠ x → y ∈ S) :
    K ∈ addBase {x} (inside G (nb G S x) 5) := by
  have he (y) (hy : y ∈ K) (hn : y ∉ ({x} : Finset α)) : y ∈ nb G S x := by
    have ne : y ≠ x := fun e => hn (mem_singleton.mpr e)
    exact mem_filter.mpr ⟨hu y hy ne,hk.1 hx hy ne.symm⟩
  simpa only [card_singleton] using residual hk (singleton_subset_iff.mpr hx) he

def endpoint (G : SimpleGraph α) (C : I → Finset α) (e : Finset α) :=
  (ordSet C).filter fun z => ∀ u ∈ e, G.Adj u z

omit [Fintype α] in
lemma sz_union (S T : Finset α) : sz (S ∪ T) ≤ sz S + sz T := by
  unfold sz; exact_mod_cast card_union_le S T
omit [Fintype α] [DecidableEq α] in
lemma sz_subadd {β : Type} [DecidableEq β] (S : Finset α) (f : α → Finset β) :
    sz (S.biUnion f) ≤ ∑ i ∈ S, sz (f i) := by
  unfold sz; rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le

lemma inside_mono {U : Finset α} (h : S ⊆ U) (k) : inside G S k ⊆ inside G U k :=
  fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans h⟩

namespace Layout
variable (w : Layout G C X Y a)
include w
lemma edge_rest {e} (h : e ∈ internal G C) :
    sz (inside G (endpoint G C e) 4) ≤ 5*cap a^4 + 10*err a*cap a^3 +
      sz (internal G C)*(Fintype.card α:ℝ)^2 := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨x,hx,y,_,_,he⟩ := in_two hi
  have sub : endpoint G C e ⊆ nb G (ordSet C) x :=
    fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2 x (by simp [he])⟩
  have le (j) : sz (nb G (C j) x) ≤ cap a :=
    (sz_le (filter_subset _ _)).trans (w.upper j)
  refine (sz_le (inside_mono sub 4)).trans ((count_nb G w.sep 4 x).trans
    (add_le_add ?_ le_rfl))
  refine (four_sparse w.ca.le (fun _ => sz_nn _) le i).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w.deg i x hx) (by norm_num))
    (pow_nonneg w.ca.le _)

lemma clique_cover :
    G.cliqueFinset 6 ⊆ transv C 6 ∪
    (internal G C).biUnion (fun e => addBase e (inside G (endpoint G C e) 4)) ∪
    X.biUnion (fun x => addBase {x} (inside G (nb G (ordSet C) x) 5)) ∪
    Y.biUnion (fun y => addBase {y} (inside G (nb G univ y) 5)) ∪
    (X.powersetCard 2).biUnion (fun e => addBase e (univ.powersetCard 4)) := by
  intro K hK
  have hk := mem_cliqueFinset_iff.mp hK
  by_cases h : ∃ e ∈ X.powersetCard 2, e ⊆ K
  · obtain ⟨e,he,hs⟩ := h
    refine mem_union_right _ (mem_biUnion.mpr ⟨e,he,mem_image.mpr
      ⟨K \ e,mem_powersetCard.mpr ⟨subset_univ _,?_⟩,union_sdiff_of_subset hs⟩⟩)
    rw [card_sdiff_of_subset hs,hk.2,(mem_powersetCard.mp he).2]
  apply mem_union_left
  by_cases hy : ∃ y ∈ Y, y ∈ K
  · obtain ⟨y,hy,hm⟩ := hy
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,res_v hk hm fun _ _ _ => mem_univ _⟩)
  apply mem_union_left
  have cov (x) (hx : x ∈ K) (hn : x ∉ X) : x ∈ ordSet C :=
    ((w.cover x).resolve_left hn).resolve_left (fun e => hy ⟨x,e,hx⟩)
  by_cases hx : ∃ x ∈ X, x ∈ K
  · obtain ⟨x,hx,hm⟩ := hx
    refine mem_union_right _ (mem_biUnion.mpr ⟨x,hx,res_v hk hm ?_⟩)
    intro y hy ne
    exact cov _ hy fun e => h ⟨{y,x},mem_powersetCard.mpr
      ⟨insert_subset e (singleton_subset_iff.mpr hx),card_pair ne⟩,
      insert_subset hy (singleton_subset_iff.mpr hm)⟩
  apply mem_union_left
  have sub (x) (hm : x ∈ K) := cov x hm (fun he => hx ⟨x,he,hm⟩)
  by_cases ht : Thin C K
  · exact mem_union_left _ ((mem_transv w.sep).mpr ⟨hk.2,fun x hm => ord_cov.mp (sub x hm),ht⟩)
  unfold Thin at ht; push Not at ht
  obtain ⟨i,x,hx,hxi,y,hy,hyi,ne⟩ := ht
  have hs : ({x,y} : Finset α) ⊆ K := insert_subset hx (singleton_subset_iff.mpr hy)
  have hu (v) (hv : v ∈ K) (n : v ∉ ({x,y} : Finset α)) :
      v ∈ endpoint G C {x,y} := mem_filter.mpr ⟨sub v hv,fun u h =>
        hk.1 (hs h) hv (fun e => n (e ▸ h))⟩
  refine mem_union_right _ (mem_biUnion.mpr ⟨_,pair_in hxi hyi (hk.1 hx hy ne),?_⟩)
  simpa only [card_pair ne] using residual hk hs hu
end Layout
end

section
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {C : I → Finset α} {X Y : Finset α} {a : ℝ} {P : Finset I}

omit [Fintype α] in
lemma transv_bound (sep : Sep C) : sz (transv C 6) ≤ (sz (ordSet C)/6)^6 := by
  have pd : Set.PairwiseDisjoint ((univ : Finset I) : Set I) C := by
    intro i _ j _ hn
    exact Finset.disjoint_left.mpr fun _ h g => hn (sep h g)
  have ht : sz (transv C 6) = esym univ (fun i => sz (C i)) 6 := by
    unfold sz esym; rw [transv_card sep]; push_cast; rfl
  rw [ht,ordSet,sz,card_biUnion pd,Nat.cast_sum]
  simpa [sz] using esym_le_pow (r := 6) (s := 6) (by decide) (by decide)
    (fun i => sz (C i)) (fun _ => sz_nn _)

lemma overall_bound (w : Layout G C X Y a) (hp : MainParts G C P) :
    sz (G.cliqueFinset 6) ≤ (sz (ordSet C)/6)^6 +
      sz (internal G C) * (5*cap a^4 + 10*err a*cap a^3 +
        sz (internal G C)*(Fintype.card α:ℝ)^2) +
      ((sz X*(9/8) - ∑ x ∈ X, loss5 G C a P x)*cap a^5 +
        sz X*(5/4)*(∑ i, gap G C a P i)*cap a^4 +
        sz X*(sz (internal G C)*(Fintype.card α:ℝ)^3)) +
      sz Y*(0.96*a^5) + 3*(Fintype.card α:ℝ)^4 := by
  have step {A B : Finset (Finset α)} {u v : ℝ}
      (ha : sz A ≤ u) (hb : sz B ≤ v) : sz (A ∪ B) ≤ u+v :=
    (sz_union A B).trans (add_le_add ha hb)
  refine (sz_le w.clique_cover).trans (step (step (step (step (transv_bound w.sep)
    (sz_bi _ _ (fun e he => (addBase_le _ _).trans (w.edge_rest he)))) ?_)
    (sz_bi _ _ fun y hy => (addBase_le _ _).trans (w.loss y hy))) ?_)
  · refine (sz_subadd _ _).trans ((sum_le_sum (fun x _ =>
      (addBase_le _ _).trans (count_nb G w.sep 5 x))).trans ?_)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add (w.special_sum hp) le_rfl
  · have h : sz (X.powersetCard 2) ≤ 3 := by
      unfold sz; rw [card_powersetCard]
      exact_mod_cast (Nat.choose_le_choose 2 w.few : X.card.choose 2 ≤ 3)
    refine (sz_bi _ _ (b := (Fintype.card α:ℝ)^4) fun e he =>
      (addBase_le _ _).trans ?_).trans (mul_le_mul_of_nonneg_right h (by positivity))
    unfold sz
    rw [card_powersetCard,card_univ]
    exact_mod_cast Nat.choose_le_pow _ _
end

-- A finite second-order comparison. D is the absolute deficit and L the total penalty.
section
variable {a p y m D L n : ℝ}
lemma cap_pow (ha : 0 ≤ a) : cap a ^ 5 ≤ (1+0.000001)*a^5 := by
  rw [show cap a = (1+1/100000000)*a by unfold cap err; ring,mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ha _)

lemma move_six {z : ℝ} (ha : 1000000000 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 3)
    (hy : 0 ≤ y) (hy' : y ≤ err a) (hz : 6*z = 6*a+3-p-y) :
    z^6 ≤ a^6 + (3-p)*cap a^5 - 0.991*y*a^5 := by
  have a0 : 0 ≤ a := by linarith
  have hz₁ : 0.999*a ≤ z := by unfold err at hy'; linarith
  have hz₂ : z ≤ cap a := by unfold cap err; linarith
  let f (t : ℝ) := ∑ i ∈ range 6, t^i*a^(5-i)
  have low : 6*(0.991*a^5) ≤ f z := by
    have h : (∑ _i ∈ range 6, (0.999*a)^5) ≤ f z := by
      refine sum_le_sum fun i hi => ?_
      have e : 5 = i+(5-i) := by have := mem_range.mp hi; omega
      conv_lhs => rw [e,pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hz₁ _) (pow_le_pow_left₀
        (by positivity) (by linarith : 0.999*a ≤ a) _) (by positivity)
        (pow_nonneg (by linarith) _)
    rw [sum_const,card_range,nsmul_eq_mul,mul_pow] at h
    norm_num at h
    linarith only [h,pow_nonneg a0 5]
  have high : f z ≤ 6*cap a^5 := by
    have h : f z ≤ ∑ _i ∈ range 6, cap a^5 := by
      refine sum_le_sum fun i hi => ?_
      have e : 5 = i+(5-i) := by have := mem_range.mp hi; omega
      conv_rhs => rw [e,pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) hz₂ _) (pow_le_pow_left₀
        a0 (by unfold cap; exact le_add_of_nonneg_right (err_nn a0)) _)
        (by positivity) (pow_nonneg (cap_nn a0) _)
    simpa using h
  have fac : (z-a)*f z = z^6-a^6 := by
    unfold f
    simp only [Finset.sum_range_succ]
    ring
  have k := congrArg (fun t => t*f z) hz
  linarith only [k,fac,mul_le_mul_of_nonneg_left high (sub_nonneg.mpr hp'),
    mul_le_mul_of_nonneg_left low hy]
end

section
variable {a p y m D L n : ℝ}
lemma tail_cost (ha : 0 < a) (_hp : 0 ≤ p) (hp' : p ≤ 3)
    (hm : 0 ≤ m) (hm' : m ≤ 7*a) (hn : 0 ≤ n) (hn' : n ≤ 7*a) :
    m*(m*n^2) + p*(m*n^3) + 3*n^4 ≤ 17000*a^4 := by
  have h₁ : m*(m*n^2) ≤ (7*a)*(7*a*(7*a)^2) := by gcongr
  have h₂ : p*(m*n^3) ≤ 3*(7*a*(7*a)^3) := by gcongr
  have h₃ : 3*n^4 ≤ 3*(7*a)^4 := by gcongr
  linarith only [h₁,h₂,h₃,pow_nonneg ha.le 4]

lemma edge_cost (ha : 0 < a) (_hm : 0 ≤ m) (hm' : m ≤ 7*a)
    (me : m ≤ 6*cap a - D + 84*err a) :
    m*(5*cap a^4 + 10*err a*cap a^3) ≤
      (30 + 490/100000000)*cap a^5 - 5*D*cap a^4 := by
  have e := err_nn ha.le
  have u := cap_nn ha.le
  have et : err a ≤ cap a / 100000000 := by unfold cap err; linarith
  have b : m*(10*err a*cap a^3) ≤ 7*cap a*(10*(cap a/100000000)*cap a^3) := by
    have mu : m ≤ 7*cap a := hm'.trans (by unfold cap; linarith)
    gcongr
  have c := mul_le_mul_of_nonneg_right (me.trans (show 6*cap a - D + 84*err a ≤
      6*cap a - D + 84*(cap a/100000000) by linarith only [et])) (pow_nonneg u 4)
  linarith only [b,c]

-- (D) The lower and upper estimates leave less than 0.001 in normalized losses.
lemma comparison (ha : 1000000000 ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 3)
    (hy : 0 ≤ y) (hy' : y ≤ err a)
    (hm : 0 ≤ m) (hm' : m ≤ 7*a) (hn : 0 ≤ n) (hn' : n ≤ 7*a)
    (me : m ≤ 6*cap a - D + 84*err a)
    (h : a^6 + 267/8*a^5 ≤ ((6*a+3-p-y)/6)^6 +
      m*(5*cap a^4 + 10*err a*cap a^3 + m*n^2) +
      ((p*(9/8)-L)*cap a^5 + p*(5/4)*D*cap a^4 + p*(m*n^3)) +
      y*(0.96*a^5) + 3*n^4) :
    (3-p)/8 + (5-5*p/4)*(D / cap a) + L + 0.03*y < 0.001 := by
  have h0 : 0 < a := by linarith
  have cu : 0 < cap a := add_pos_of_pos_of_nonneg h0 (err_nn h0.le)
  have rv := move_six ha hp hp' hy hy' (z := (6*a+3-p-y)/6) (by ring)
  have te := tail_cost h0 hp hp' hm hm' hn hn'
  have ed := edge_cost (D := D) h0 hm hm' me
  have up := cap_pow h0.le
  have cost : 17000*a^4 ≤ 0.00002*a^5 := by
    linarith only [mul_le_mul_of_nonneg_right ha (pow_nonneg h0.le 4),pow_nonneg h0.le 5]
  have ycost : 0.03*y*cap a^5 ≤ 0.031*y*a^5 := by
    linarith only [mul_le_mul_of_nonneg_left up hy,mul_nonneg hy (pow_nonneg h0.le 5)]
  have est : ((3-p)/8+L+0.03*y)*cap a^5 + (5-5*p/4)*D*cap a^4 < 0.001*cap a^5 := by
    linarith only [rv,te,ed,up,cost,ycost,h,pow_pos h0 5]
  apply lt_of_mul_lt_mul_right _ (pow_nonneg cu.le 5)
  have eq : (D / cap a) * cap a^5 = D*cap a^4 := by
    rw [pow_succ,← mul_assoc, mul_right_comm,div_mul_cancel₀ _ cu.ne']
  have e := congrArg (fun z => (5-5*p/4)*z) eq
  linarith only [est,e]
end

section
variable {α : Type} [Fintype α] [DecidableEq α]
  {G : SimpleGraph α} {C : I → Finset α} {X Y : Finset α} {a : ℝ} {P : Finset I}

def OptimalSize (G : SimpleGraph α) (a : ℝ) :=
  a^6 + 267/8*a^5 ≤ sz (G.cliqueFinset 6)

structure Forced (G : SimpleGraph α) (C : I → Finset α) (X Y : Finset α)
    (a : ℝ) (P : Finset I) : Prop where
  three : X.card = 3
  clean : Y = ∅
  delta : (∑ i, gap G C a P i) / cap a < 0.001
  match4 : ∀ i ∈ P, Has G (C i) 4 1
  large : ∀ x ∈ X, ∀ i ∉ P, 3/4*cap a < sz (nb G (C i) x)

lemma force_all (w : Layout G C X Y a) (hp : MainParts G C P) (opt : OptimalSize G a) :
    Forced G C X Y a P := by
  let D := ∑ i, gap G C a P i
  let L := ∑ x ∈ X, loss5 G C a P x
  have hh := overall_bound w hp
  rw [w.count] at hh
  have p3 : sz X ≤ 3 := by exact_mod_cast w.few
  have nn : (Fintype.card α : ℝ) ≤ 7*a := by rw [w.total]; linarith only [w.big]
  have h := comparison w.big (sz_nn X) p3 (sz_nn Y) w.tiny (sz_nn _) (w.m_le hp)
    (Nat.cast_nonneg _) nn (w.total_edges hp) (le_trans opt hh)
  have gd (i) := w.gap_nn P i
  have ld (x) : 0 ≤ loss5 G C a P x := by unfold loss5; split <;> norm_num
  have dn : 0 ≤ D := sum_nonneg fun i _ => gd i
  have ln : 0 ≤ L := sum_nonneg fun x _ => ld x
  have dn' : 0 ≤ D / cap a := div_nonneg dn w.ca.le
  have lim : (3-sz X)/8 + D/cap a + L + 0.03*sz Y < 0.001 := by
    have le : 1 ≤ 5 - 5*sz X/4 := by linarith only [p3]
    linarith only [h,mul_le_mul_of_nonneg_right le dn']
  have yn := sz_nn Y
  have three : X.card = 3 := by
    have l : 2 < sz X := by linarith only [lim,dn',ln,yn]
    have : 2 < X.card := by exact_mod_cast l
    exact le_antisymm w.few this
  have clean : Y = ∅ := by
    have u : sz Y < 1 := by linarith only [lim,dn',ln,p3]
    have : Y.card < 1 := by exact_mod_cast u
    exact card_eq_zero.mp (by omega)
  have delta : D / cap a < 0.001 := by linarith only [lim,p3,ln,yn]
  refine ⟨three,clean,delta,?_,?_⟩
  · intro i hi
    by_contra hn
    have e : sz (inside G (C i) 2) - 22*err a ≤ 0 := by linarith only [w.small i hn,w.nn]
    have lo : 2*cap a ≤ D := by
      have hle : gap G C a P i ≤ D := single_le_sum (fun j _ => gd j) (mem_univ _)
      rwa [gap,if_pos hi,max_eq_right e,sub_zero] at hle
    have q : 2 ≤ D / cap a := (le_div_iff₀ w.ca).mpr lo
    linarith only [delta,q]
  · intro x hx i hi
    by_contra! he
    have l : loss5 G C a P x ≤ L := single_le_sum (fun x _ => ld x) hx
    rw [loss5,if_pos (show ∃ j, j ∉ P ∧ sz (nb G (C j) x) ≤ 3/4*cap a from ⟨i,hi,he⟩)] at l
    linarith only [lim,dn',p3,l,yn]
end

-- Classification uses the original classes A throughout.
section
variable {α : Type} [Fintype α] [DecidableEq α]
  {G : SimpleGraph α} {A : I → Finset α} {a e : ℝ}
def denseV (G : SimpleGraph α) (A : I → Finset α) (a : ℝ) :=
  univ.filter fun x => ∀ i, err a/10 ≤ sz (nb G (A i) x)
def regularV (G : SimpleGraph α) (A : I → Finset α) (a : ℝ) (i : I) :=
  univ.filter fun x => sz (nb G (A i) x) < err a/10 ∧
    ∀ j, i ≠ j → 0.95*a ≤ sz (nb G (A j) x)
def poorV (G : SimpleGraph α) (A : I → Finset α) (a : ℝ) :=
  univ \ (denseV G A a ∪ ordSet (regularV G A a))

structure Original (G : SimpleGraph α) (A : I → Finset α) (a e : ℝ) : Prop where
  big : 1000000000 ≤ a
  total : (Fintype.card α : ℝ) = 6*a+3
  extra : 3 ≤ e
  tiny : e ≤ err a/100
  slack : (M : ℝ) + (M+1 : ℝ)*e < err a/10
  cover : ∀ x, ∃ i, x ∈ A i
  sep : Sep A
  lower : ∀ i, a-e ≤ sz (A i)
  upper : ∀ i, sz (A i) ≤ a+e
  few : sz (internal G A) ≤ e^2
  typ : ∃ D, Typical G A D e
  free : ¬Copy G

omit [Fintype α] in
lemma sz_union' (S T : Finset α) (h : Disjoint S T) : sz (S ∪ T) = sz S + sz T := by
  unfold sz; rw [card_union_of_disjoint h,Nat.cast_add]

omit [Fintype α] in
lemma shifted {S T D : Finset α} (h : S ⊆ T ∪ D) (G : SimpleGraph α) (x : α) :
    sz (nb G S x) ≤ sz (nb G T x) + sz D := by
  refine (sz_le ?_).trans (sz_union _ _)
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_union.mpr ((mem_union.mp (h hy)).imp_left fun ht => mem_filter.mpr ⟨ht,he⟩)

namespace Original
variable (s : Original G A a e)
include s
lemma major : err a/10 ≤ 0.95*a := by unfold err; linarith only [s.big]
lemma far : 0.95*a ≤ a-2*e := by
  have h := s.tiny; unfold err at h; linarith only [s.big,h]
omit [DecidableEq α] s in
lemma high {x} {i} (hx : x ∈ regularV G A a i) {j} (hn : i ≠ j) :
    0.95*a ≤ sz (nb G (A j) x) := (mem_filter.mp hx).2.2 j hn

lemma board : Board G (regularV G A a) (denseV G A a) := by
  constructor
  · intro i j x hi hj
    by_contra hn
    exact (mem_filter.mp hj).2.1.not_ge (s.major.trans (high hi hn))
  · intro i
    exact Finset.disjoint_left.mpr fun x hi hx =>
      (mem_filter.mp hi).2.1.not_ge ((mem_filter.mp hx).2 i)
  · intro r π f arc loc
    obtain ⟨D,t⟩ := s.typ
    refine s.free (lift_row t s.slack (fun i =>
      s.major.trans (s.far.trans ((by linarith only [s.extra] : a-2*e ≤ a-e).trans
        (s.lower i)))) π f arc ?_)
    intro x j ne
    rcases loc x with h|⟨i,hi,h⟩
    · exact (mem_filter.mp h).2 _
    exact s.major.trans (high h (fun eq => ne (by rw [← π.injective eq,hi])))

lemma stays {D} (t : Typical G A D e) {x} {i} (hi : x ∈ A i)
    (ht : x ∉ D) (hx : x ∉ denseV G A a) : x ∈ regularV G A a i := by
  have cross (j) (hn : i ≠ j) : 0.95*a ≤ sz (nb G (A j) x) := by
    linarith only [s.far,s.lower j,show sz (miss G (A j) x) ≤ e from t.miss i x hi ht j hn,partsum G (A j) x]
  refine mem_filter.mpr ⟨mem_univ _,?_,cross⟩
  by_contra! h
  apply hx
  refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
  by_cases he : i = j
  · exact he ▸ h
  exact s.major.trans (cross j he)

-- (B) A vertex left over after classification loses a fixed fraction of its link.
lemma poor (x) (h : x ∈ poorV G A a) :
    sz (inside G (nb G univ x) 5) ≤ 0.96*a^5 := by
  obtain ⟨hx,ho⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp h).2)
  have ex : ∃ i, sz (nb G (A i) x) < err a/10 := by
    by_contra! hn; exact hx (mem_filter.mpr ⟨mem_univ _,hn⟩)
  obtain ⟨i,hi⟩ := ex
  have ey : ∃ j, i ≠ j ∧ sz (nb G (A j) x) < 0.95*a := by
    by_contra! hn
    exact ho (ord_cov.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hn⟩⟩)
  obtain ⟨j,ne,hj⟩ := ey
  have a0 : 0 ≤ a := by linarith only [s.big]
  have ca := cap_nn a0
  have ep : 0 ≤ e := by linarith only [s.extra]
  have ed := err_nn a0
  have na : (Fintype.card α : ℝ) ≤ 7*a := by rw [s.total]; linarith only [s.big]
  have ub (k) : sz (nb G (A k) x) ≤ cap a :=
    (sz_le (filter_subset _ _)).trans ((s.upper k).trans (by unfold cap; linarith only [s.tiny,ed]))
  have hall : ordSet A = univ := eq_univ_iff_forall.mpr fun z => ord_cov.mpr (s.cover z)
  rw [← hall]
  refine (count_nb G s.sep 5 x).trans ((add_le_add
    (five_poor ca (fun _ => sz_nn _) ub ne) (le_refl _)).trans ?_)
  have h1 := mul_le_mul_of_nonneg_right (show sz (nb G (A j) x) + 5*sz (nb G (A i) x)
    ≤ 0.95*a + 5*(err a/10) by linarith only [hi,hj]) (pow_nonneg ca 4)
  have h2 : sz (internal G A)*(Fintype.card α:ℝ)^3 ≤ err a^2 * (7*a)^3 := by
    have ef : e ≤ err a := by linarith only [s.tiny,ed]
    have me := s.few.trans (pow_le_pow_left₀ ep ef 2)
    gcongr
  refine (add_le_add h1 h2).trans ?_
  unfold cap err
  linarith only [pow_nonneg a0 5]

lemma classify : Layout G (regularV G A a) (denseV G A a) (poorV G A a) a := by
  obtain ⟨D,t⟩ := s.typ
  let C := regularV G A a
  let X := denseV G A a
  let Y := poorV G A a
  have x3 : sz X ≤ 3 := by exact_mod_cast s.board.few
  have hy : Y ⊆ D := by
    intro x hx
    obtain ⟨i,hi⟩ := s.cover x
    obtain ⟨hn,ho⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hx).2)
    exact Classical.byContradiction fun ht => ho (ord_cov.mpr ⟨i,s.stays t hi ht hn⟩)
  have fg (i) : C i ⊆ A i ∪ D := by
    intro x hx
    by_cases hd : x ∈ D
    · exact mem_union_right _ hd
    obtain ⟨j,hj⟩ := s.cover x
    have h := s.stays t hj hd (Finset.disjoint_left.mp (s.board.away _) hx)
    exact mem_union_left _ (s.board.sep h hx ▸ hj)
  have gf (i) : A i ⊆ C i ∪ (X ∪ D) := by
    intro x hx
    by_cases he : x ∈ X ∪ D
    · exact mem_union_right _ he
    obtain ⟨nx,nd⟩ := not_or.mp (mt mem_union.mpr he)
    exact mem_union_left _ (s.stays t hx nd nx)
  have up (i) : sz (C i) ≤ a+2*e := by
    linarith only [(sz_le (fg i)).trans (sz_union _ _),s.upper i,t.small]
  have he := s.tiny
  have ep := s.extra
  refine ⟨s.board,s.big,s.total,?_,?_,?_,?_,?_,?_,s.poor⟩
  · intro i; unfold cap; linarith only [up i,he,ep]
  · intro i x hx
    have lo : sz (nb G (A i) x) < err a/10 := (mem_filter.mp hx).2.1
    linarith only [shifted (fg i) G x,lo,t.small,he,ep]
  · intro i x hx j hn
    have h := high hx hn
    have h' := shifted (gf j) G x
    have small := sz_union X D
    have hu := up j
    change sz (miss G (C j) x) ≤ _
    unfold err at he
    linarith only [h,h',small,hu,t.small,he,ep,x3,partsum G (C j) x,s.big]
  · intro x
    by_cases h : x ∈ X ∪ ordSet C
    · exact (mem_union.mp h).imp_right Or.inr
    · exact .inr (.inl (mem_sdiff.mpr ⟨mem_univ _,h⟩))
  · have dis : Disjoint X (ordSet C) := by
      apply Finset.disjoint_left.mpr
      intro x hx ho
      obtain ⟨i,hi⟩ := ord_cov.mp ho
      exact Finset.disjoint_left.mp (s.board.away i) hi hx
    have h : sz Y = 6*a+3-(sz X + sz (ordSet C)) := by
      unfold Y poorV
      rw [sz_sub (subset_univ _),sz_union' _ _ dis,sz,card_univ,s.total]
    change sz (ordSet C) = 6*a+3-sz X-sz Y
    linarith only [h]
  · exact (sz_le hy).trans (t.small.trans (by linarith only [he,ep]))
end Original
end

section
variable {α : Type} [Fintype α] [DecidableEq α]
lemma get_typical (G : SimpleGraph α) (A : I → Finset α) {e : ℝ} (he : 0 < e)
    (h : sz ((univ ×ˢ univ).filter (fun p : α × α =>
        ¬ G.Adj p.1 p.2 ∧ ∃ i j, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)) ≤ e^2) :
    ∃ D, Typical G A D e := by
  let R (x) := univ.filter fun y => ¬ G.Adj x y ∧ ∃ i j, i ≠ j ∧ x ∈ A i ∧ y ∈ A j
  let D := univ.filter (fun x => e < sz (R x))
  have eq : (∑ x, sz (R x)) = sz ((univ ×ˢ univ).filter (fun p : α × α =>
      ¬ G.Adj p.1 p.2 ∧ ∃ i j, i ≠ j ∧ p.1 ∈ A i ∧ p.2 ∈ A j)) := by
    unfold sz R
    rw [← Nat.cast_sum]
    simp only [card_filter,sum_product]
  refine ⟨D,?_,?_⟩
  · have le : (∑ _x ∈ D, e) ≤ ∑ x, sz (R x) :=
      (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sz_nn _))
    rw [sum_const,nsmul_eq_mul,eq] at le
    rw [sq] at h
    exact le_of_mul_le_mul_right (le.trans h) he
  · intro i x hx hd j ne
    have le : sz (R x) ≤ e := le_of_not_gt fun hn => hd (mem_filter.mpr ⟨mem_univ _,hn⟩)
    exact (sz_le (show miss G (A j) x ⊆ R x from fun y hy =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2,i,j,ne,hx,(mem_filter.mp hy).1⟩)).trans le

lemma internal_ordered (G : SimpleGraph α) (A : I → Finset α) :
    sz (internal G A) ≤ sz ((univ ×ˢ univ).filter (fun p : α × α =>
      G.Adj p.1 p.2 ∧ ∃ i, p.1 ∈ A i ∧ p.2 ∈ A i)) := by
  let f (p : α × α) : Finset α := {p.1,p.2}
  refine le_trans ?_ (Nat.cast_le.mpr (card_image_le (f := f)))
  apply sz_le
  intro K h
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
  obtain ⟨x,hx,y,hy,e,rfl⟩ := in_two hi
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,
    e,i,hx,hy⟩,rfl⟩
end

-- Transfer the second-order lower bound to the leading density threshold.
lemma max_graph (s : ℕ) :
    ∃ G : SimpleGraph (Fin (48*s+3)), ¬ ContainsCopy Ffin G ∧
      cliqueExtremal Ffin 6 (48*s+3) = (G.cliqueFinset 6).card ∧
      OptimalSize G (8*s) := by
  have e := Nat.sSup_mem (s := {t | ∃ G : SimpleGraph (Fin (48*s+3)),
      ¬ ContainsCopy Ffin G ∧ t = (G.cliqueFinset 6).card})
    ⟨_,Lower.model s,Lower.model_free s,rfl⟩ (extremal_bdd Ffin)
  obtain ⟨G,hg,eq⟩ := e
  change cliqueExtremal Ffin 6 (48*s+3) = _ at eq
  refine ⟨G,hg,eq,?_⟩
  have l := lower8 s
  rw [eq] at l
  have l' : 8 * (8*(s:ℝ))^6 + 267*(8*(s:ℝ))^5 ≤ 8*sz (G.cliqueFinset 6) := by
    unfold sz; exact_mod_cast l
  unfold OptimalSize
  linarith only [l']

lemma leading {a n η : ℝ} (ha : 1000000000 ≤ a) (hn : n = 6*a+3)
    (hη : 0 < η) (he : 4 ≤ η*a) :
    (1 / 6^6 - η)*n^6 ≤ a^6 := by
  have ha₀ : 0 ≤ a := by linarith
  have hz := move_six ha (le_refl 0) (by norm_num : (0:ℝ) ≤ 3) (le_refl 0) (err_nn ha₀)
    (z := n/6) (by linarith)
  have hl := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha₀ (by linarith : a ≤ n) 6) hη.le
  have h := mul_le_mul_of_nonneg_right he (pow_nonneg ha₀ 5)
  linarith only [hz,hl,h,cap_pow ha₀,pow_nonneg ha₀ 5]

def sigma : ℝ := 1 / (100000000000*((M:ℝ)+1))

lemma sig_pos : 0 < sigma := by unfold sigma; positivity
lemma sig_val : ((M:ℝ)+1)*sigma = 1/100000000000 := by
  have h : (M:ℝ)+1 ≠ 0 := by positivity
  unfold sigma
  field_simp

lemma sig_le : sigma ≤ 1/100000000000 := by
  linarith only [sig_val,mul_nonneg (Nat.cast_nonneg (α := ℝ) M) sig_pos.le]

lemma sig_slack {a : ℝ} (ha : 0 < a) (hm : (M:ℝ) ≤ sigma*a) :
    (M:ℝ) + ((M:ℝ)+1)*(sigma*a) < err a/10 := by
  rw [← mul_assoc,sig_val]
  unfold err
  linarith only [ha,hm,mul_le_mul_of_nonneg_right sig_le ha.le]

lemma almost_partition : ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    ∀ G : SimpleGraph (Fin (48*s+3)), ¬ ContainsCopy Ffin G → OptimalSize G (8*s) →
    ∃ C X Y, Layout G C X Y (8*s) := by
  have sp := sig_pos
  obtain ⟨η,N,hη,hst⟩ := stability_of_F_free (r := 6) (k := 6) (by decide)
    le_rfl coloring (δ := sigma^2/100) (by positivity)
  obtain ⟨N₁,h₁⟩ := exists_nat_ge (((M:ℝ)+3)/sigma)
  obtain ⟨N₂,h₂⟩ := exists_nat_ge (4/η)
  refine ⟨N+N₁+N₂+1000000000,?_⟩
  intro s hs G hg opt
  let a : ℝ := 8*s
  let n := 48*s+3
  have hn : (n:ℝ) = 6*a+3 := by unfold n a; push_cast; ring
  have add (k : ℕ) (h : k ≤ s) : (k:ℝ) ≤ a := by
    have t : (k:ℝ) ≤ s := Nat.cast_le.mpr h
    unfold a; linarith only [t,Nat.cast_nonneg (α := ℝ) s]
  have ha : 1000000000 ≤ a := by
    simpa using add 1000000000 (by omega)
  have a₀ : 0 < a := by linarith
  have hn₀ : (n:ℝ) ≤ 7*a := by linarith
  have hm : (M:ℝ)+3 ≤ sigma*a := by
    rw [mul_comm sigma]
    exact (div_le_iff₀ sp).mp (h₁.trans (add N₁ (by omega)))
  have hηa : 4 ≤ η*a := by
    rw [mul_comm η]
    exact (div_le_iff₀ hη).mp (h₂.trans (add N₂ (by omega)))
  have den : (1/6^6-η)*(n:ℝ)^6 ≤ sz (G.cliqueFinset 6) :=
    (leading ha hn hη hηa).trans (by
      have hp := pow_nonneg a₀.le 5
      change a^6 + 267/8*a^5 ≤ _ at opt
      linarith only [opt,hp])
  obtain ⟨A,hd,hc,hb,hi,hj⟩ := hst n (by unfold n; omega) G hg
    (by norm_num [sz] at den ⊢; exact den)
  have s1 : sigma ≤ 1 := by linarith only [sig_le]
  have bound : sigma^2/100*(n:ℝ)^2 ≤ (sigma*a)^2 := by
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hn₀ 2)
      (sq_nonneg sigma)
    linarith only [H,sq_nonneg (sigma*a)]
  have cnt : sigma^2/100*(n:ℝ) ≤ sigma*a/2 := by
    have hh : sigma^2*(n:ℝ) ≤ sigma*(7*a) := mul_le_mul
      (by nlinarith : sigma^2 ≤ sigma) hn₀ (Nat.cast_nonneg n) sp.le
    linarith only [hh,mul_pos sp a₀]
  have ab (i) : |sz (A i) - (n:ℝ)/6| ≤ sigma*a/2 := (hb i).trans cnt
  have ext : 3 ≤ sigma*a := by linarith only [hm,Nat.cast_nonneg (α := ℝ) M]
  have orig : Original G A a (sigma*a) := by
    refine ⟨ha,by rw [Fintype.card_fin]; exact hn,ext,?_,sig_slack a₀ (by linarith),
      hc,?_,?_,?_,(internal_ordered G A).trans (hi.trans bound),
      get_typical G A (mul_pos sp a₀) (hj.trans bound),mt copy_iff.mpr hg⟩
    · unfold err; linarith only [mul_le_mul_of_nonneg_right sig_le a₀.le,a₀]
    · intro i j x hx hy
      by_contra ne
      exact Finset.disjoint_left.mp (hd i j ne) hx hy
    · intro i; linarith only [(abs_le.mp (ab i)).1,hn,ext]
    · intro i; linarith only [(abs_le.mp (ab i)).2,hn,ext]
  exact ⟨_,_,_,orig.classify⟩

-- Exact structure after the comparison.
section
variable {α : Type} [Fintype α] [DecidableEq α]
  {G : SimpleGraph α} {C : I → Finset α} {X Y : Finset α} {a : ℝ} {P : Finset I}

lemma exact_board (w : Layout G C X Y a) (hp : MainParts G C P)
    (h : Forced G C X Y a P) :
    Safe G C X ∧ ∀ i, Occ G (C i) ↔ i ∈ P := by
  have sub : P ⊆ univ.filter (fun i => Occ G (C i)) := by
    intro i hi
    obtain ⟨m⟩ := h.match4 i hi
    exact mem_filter.mpr ⟨mem_univ _,_,m.mem (0,0),_,m.mem (0,1),m.edge 0 1 (by decide)⟩
  have eq := eq_of_subset_of_card_le sub ((w.occupied h.three).trans hp.1.ge)
  have iff (i) : Occ G (C i) ↔ i ∈ P := by rw [eq]; simp
  refine ⟨w.safe h.three ?_ (fun i ho => h.match4 i ((iff i).mp ho)),iff⟩
  intro x
  rcases w.cover x with hx|hx|hx
  · exact .inl hx
  · simp [h.clean] at hx
  · exact .inr (ord_cov.mp hx)

omit [Fintype α] [DecidableEq α] in
lemma Common.symm {x y} (h : Common G C x y) : Common G C y x := by
  obtain ⟨i,o,u,hu,xu,yu⟩ := h
  exact ⟨i,o,u,hu,yu,xu⟩

omit [Fintype α] in
lemma isolated (b : Safe G C X) (hc : X.card = 3) :
    ∃ u ∈ X, ∀ y ∈ X, u ≠ y → ¬ Common G C u y := by
  by_cases e : ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Common G C x y
  · obtain ⟨x,hx,y,hy,ne,c⟩ := e
    obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,y} : Finset α).card < X.card by simp [hc,ne])
    have zx : z ≠ x := fun h => hz' (by simp [h])
    have zy : z ≠ y := fun h => hz' (by simp [h])
    have eq : ({x,y,z} : Finset α) = X := eq_of_subset_of_card_le
      (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) (by simp [ne,zx.symm,zy.symm,hc])
    refine ⟨z,hz,?_⟩
    intro v hv nv k
    rw [← eq] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact b.pairs _ hx _ hy _ hz ne zx.symm zy.symm c k.symm
    · exact b.pairs _ hy _ hx _ hz ne.symm zy.symm zx.symm c.symm k.symm
    · exact nv rfl
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  exact ⟨x,hx,fun y hy ne c => e ⟨x,hx,y,hy,ne,c⟩⟩

omit [Fintype α] [DecidableEq α] in
lemma other_three (hp : MainParts G C P) : (univ \ P).card = 3 := by
  rw [card_sdiff_of_subset (subset_univ _),hp.1]
  simp [I]

lemma clique_overlap (b : Safe G C X) (hp : MainParts G C P)
    (ho : ∀ i, Occ G (C i) ↔ i ∈ P) {K} (hk : K ∈ G.cliqueFinset 6)
    {x y} (hx : x ∈ K) (hy : y ∈ K) (xy : x ≠ y) (ex : x ∈ X) (ey : y ∈ X) :
    Common G C x y := by
  by_contra hn
  obtain ⟨cl,hc⟩ := mem_cliqueFinset_iff.mp hk
  let R := K \ {x,y}
  have sub : R ⊆ (univ \ P).biUnion (fun i => R ∩ C i) := by
    intro z hz
    obtain ⟨zk,zn⟩ := mem_sdiff.mp hz
    have xz := cl hx zk (show x ≠ z from fun e => zn (by simp [e]))
    have yz := cl hy zk (show y ≠ z from fun e => zn (by simp [e]))
    obtain ⟨i,hi⟩ := (b.cover z).resolve_left
      (fun ez => b.tri _ ex _ ey _ ez (cl hx hy xy) xz yz)
    exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,
      fun p => hn ⟨i,(ho i).mpr p,z,hi,xz,yz⟩⟩,mem_inter.mpr ⟨hz,hi⟩⟩
  have one (i) (hi : i ∈ univ \ P) : (R ∩ C i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hu
    obtain ⟨h₃,h₄⟩ := mem_inter.mp hv
    by_contra ne
    exact (mem_sdiff.mp hi).2 ((ho i).mp ⟨u,h₂,v,h₄,cl (sdiff_subset h₁) (sdiff_subset h₃) ne⟩)
  have h := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum one)
  have hxy : ({x,y} : Finset α) ⊆ K := insert_subset hx (singleton_subset_iff.mpr hy)
  simp [R,card_sdiff_of_subset hxy,hc,xy,other_three hp] at h
end

-- Outside X nothing changes. Inside X, u can have just the neighbor v.
section
variable {α : Type} {G : SimpleGraph α} {C : I → Finset α} {X : Finset α} {u v : α}

def patch (G : SimpleGraph α) (X : Finset α) (u v : α) : SimpleGraph α where
  Adj x y := if x ∈ X ∧ y ∈ X then x ≠ y ∧ (x = u → y = v) ∧ (y = u → x = v) else G.Adj x y
  symm := ⟨by
    intro x y
    by_cases e : x ∈ X ∧ y ∈ X
    · rw [if_pos e,if_pos e.symm]
      exact fun h => ⟨h.1.symm,h.2.2,h.2.1⟩
    · rw [if_neg e,if_neg (fun q => e q.symm)]
      exact fun h => h.symm⟩
  loopless := ⟨by intro x; split <;> simp⟩

lemma patch_out {x y} (h : ¬(x ∈ X ∧ y ∈ X)) :
    (patch G X u v).Adj x y ↔ G.Adj x y := by simp [patch,h]

lemma patch_in {x y} (hx : x ∈ X) (hy : y ∈ X) :
    (patch G X u v).Adj x y ↔ x ≠ y ∧ (x = u → y = v) ∧ (y = u → x = v) := by
  simp [patch,hx,hy]

lemma patch_safe (b : Safe G C X) (away : ∀ i, Disjoint (C i) X) (hu : u ∈ X) (v : α) :
    Safe (patch G X u v) C X := by
  have ext {i x y} (hy : y ∈ C i) : (patch G X u v).Adj x y ↔ G.Adj x y :=
    patch_out (fun h => Finset.disjoint_left.mp (away i) hy h.2)
  have occ (i) : Occ (patch G X u v) (C i) ↔ Occ G (C i) := by
    constructor <;> rintro ⟨x,hx,y,hy,e⟩
    · exact ⟨x,hx,y,hy,(ext hy).mp e⟩
    · exact ⟨x,hx,y,hy,(ext hy).mpr e⟩
  have com {x y} (h : Common (patch G X u v) C x y) : Common G C x y := by
    obtain ⟨i,o,z,hz,xz,yz⟩ := h
    exact ⟨i,(occ i).mp o,z,hz,(ext hz).mp xz,(ext hz).mp yz⟩
  refine ⟨⟨b.cover,b.few,?_⟩,?_,?_,?_,fun x hx y hy z hz xy xz yz c d =>
    b.pairs x hx y hy z hz xy xz yz (com c) (com d)⟩
  · intro i x hx
    rw [filter_congr (show ∀ y ∈ C i, (patch G X u v).Adj x y ↔ G.Adj x y from fun _ => ext)]
    exact b.deg i x hx
  · rw [filter_congr (show ∀ i ∈ univ, Occ (patch G X u v) (C i) ↔ Occ G (C i)
        from fun i _ => occ i)]
    exact b.occ
  · intro x hx i y hy z hz yz xy xz
    exact b.ind x hx i y hy z hz ((ext hz).mp yz) ((ext hy).mp xy) ((ext hz).mp xz)
  · intro x hx y hy z hz xy xz yz
    obtain ⟨a,d,e⟩ := (patch_in hx hy).mp xy
    obtain ⟨f,g,h⟩ := (patch_in hx hz).mp xz
    obtain ⟨j,k,l⟩ := (patch_in hy hz).mp yz
    have eq : ({x,y,z} : Finset α) = X := eq_of_subset_of_card_le
      (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) (by simpa [a,f,j] using b.few)
    rw [← eq] at hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with q|q|q
    · exact j ((d q.symm).trans (g q.symm).symm)
    · exact f ((e q.symm).trans (k q.symm).symm)
    · exact a ((h q.symm).trans (l q.symm).symm)

def trimX (G : SimpleGraph α) (X : Finset α) (u : α) := G ⊓ patch G X u u

lemma cut_le (G : SimpleGraph α) (X : Finset α) (u v : α) : trimX G X u ≤ patch G X u v := by
  intro x y e
  by_cases h : x ∈ X ∧ y ∈ X
  · obtain ⟨a,b,c⟩ := (patch_in h.1 h.2).mp e.2
    exact (patch_in h.1 h.2).mpr ⟨a,fun p => (a (p.trans (b p).symm)).elim,
      fun p => (a ((c p).trans p.symm)).elim⟩
  · exact (patch_out h).mpr e.1

variable [Fintype α] [DecidableEq α]
lemma cut_cliques (b : Safe G C X) {P} (hp : MainParts G C P)
    (ho : ∀ i, Occ G (C i) ↔ i ∈ P)
    (iso : ∀ y ∈ X, u ≠ y → ¬ Common G C u y) :
    (trimX G X u).cliqueFinset 6 = G.cliqueFinset 6 := by
  ext K
  constructor
  · intro h
    obtain ⟨cl,hc⟩ := mem_cliqueFinset_iff.mp h
    exact mem_cliqueFinset_iff.mpr ⟨fun _ hx _ hy ne => (cl hx hy ne).1,hc⟩
  · intro h
    obtain ⟨cl,hc⟩ := mem_cliqueFinset_iff.mp h
    refine mem_cliqueFinset_iff.mpr ⟨?_,hc⟩
    intro x hx y hy ne
    refine ⟨cl hx hy ne,?_⟩
    by_cases e : x ∈ X ∧ y ∈ X
    · have c := clique_overlap b hp ho h hx hy ne e.1 e.2
      apply (patch_in e.1 e.2).mpr
      refine ⟨ne,?_,?_⟩
      · rintro rfl; exact (iso y e.2 ne c).elim
      · rintro rfl; exact (iso x e.1 ne.symm c.symm).elim
    · exact (patch_out e).mpr (cl hx hy ne)
end

section
variable {α : Type} [Fintype α] [DecidableEq α]
  {G : SimpleGraph α} {C : I → Finset α} {X Y R : Finset α} {a : ℝ} {P : Finset I}

lemma pick_next (w : Layout G C X Y a) (h : Forced G C X Y a P)
    {i : I} (hi : i ∉ P) (hr : R.card ≤ 2)
    (hs : ∀ z ∈ R, ∃ j, j ≠ i ∧ z ∈ C j) :
    ∃ y ∈ C i, (∀ x ∈ X, G.Adj x y) ∧ ∀ z ∈ R, G.Adj z y := by
  have x3 : sz X = 3 := by simp [sz,h.three]
  have lb : 6*a ≤ sz (C i) + 5*cap a := by
    have u : sz (ordSet C) ≤ ∑ j, sz (C j) := sz_subadd univ C
    rw [w.count,h.clean,x3,← add_sum_erase _ _ (mem_univ i)] at u
    have m := sum_le_sum (s := univ.erase i) (fun j _ => w.upper j)
    have ce : (univ.erase i).card = 5 := by simp [card_erase_of_mem,I]
    rw [sum_const,nsmul_eq_mul,ce] at m
    norm_num [sz] at u m
    linarith only [u,m]
  let f := miss G (C i)
  have ex : sz (X.biUnion f) ≤ 3 * (cap a / 4) := by
    rw [← x3]
    exact sz_bi X f fun x hx => by
      unfold f
      linarith only [w.upper i,partsum G (C i) x,h.large x hx i hi]
  have er : sz (R.biUnion f) ≤ 2 * (0.06*a) := by
    have b : sz R ≤ 2 := by exact_mod_cast hr
    refine (sz_bi R f ?_).trans (mul_le_mul_of_nonneg_right b (by linarith only [w.pos]))
    intro z hz
    obtain ⟨j,ne,hj⟩ := hs z hz
    exact w.cross _ _ hj _ ne
  have l : sz (X.biUnion f ∪ R.biUnion f) < sz (C i) := by
    have p := sz_union (X.biUnion f) (R.biUnion f)
    unfold cap err at lb ex
    linarith only [lb,ex,er,w.pos,p]
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp l)
  refine ⟨y,hy,?_,?_⟩
  · intro x hx; by_contra ne
    exact ny (mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,ne⟩⟩))
  · intro z hz; by_contra ne
    exact ny (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hy,ne⟩⟩))

lemma pick_all (w : Layout G C X Y a) (hp : MainParts G C P) (h : Forced G C X Y a P)
    (T : Finset I) (ht : T ⊆ univ \ P) :
    ∃ R : Finset α, R.card = T.card ∧ G.IsClique R ∧
      (∀ z ∈ R, ∃ i ∈ T, z ∈ C i) ∧ ∀ z ∈ R, ∀ x ∈ X, G.Adj x z := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,rfl,by simp,by simp,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨R,hr,hc,loc,adj⟩ := ih ((subset_insert _ _).trans ht)
    have le := card_le_card ht
    rw [other_three hp,card_insert_of_notMem hi] at le
    obtain ⟨y,hy,yx,yr⟩ := pick_next (R := R) w h
      (mem_sdiff.mp (ht (mem_insert_self i T))).2 (by omega) (by
        intro z hz
        obtain ⟨j,hj,e⟩ := loc z hz
        exact ⟨j,fun eq => hi (eq ▸ hj),e⟩)
    have ny : y ∉ R := fun e => (yr y e).ne rfl
    refine ⟨insert y R,by rw [card_insert_of_notMem ny,card_insert_of_notMem hi,hr],?_,?_,?_⟩
    · intro x hx z hz ne
      rcases mem_insert.mp hx with eq|hx₁ <;> rcases mem_insert.mp hz with eq₂|hz₁
      · exact (ne (eq.trans eq₂.symm)).elim
      · rw [eq]; exact (yr _ hz₁).symm
      · rw [eq₂]; exact yr _ hx₁
      · exact hc hx₁ hz₁ ne
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨i,mem_insert_self _ _,hy⟩
      obtain ⟨j,hj,e⟩ := loc z hz
      exact ⟨j,mem_insert_of_mem hj,e⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact yx
      · exact adj _ hz
end

-- Each pair of the extra hyperedge is safe to add individually.
section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {C : I → Finset (Fin n)}
  {X Y : Finset (Fin n)} {a : ℝ}

def Extendible (B : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ J, B ≤ J ∧ J.Adj x y ∧ ¬ ContainsCopy Ffin J

lemma Extendible.add_free {S : Finset (Fin n)} (e : Extendible G S)
    {x y} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    ¬ ContainsCopy Ffin (G ⊔ SimpleGraph.edge x y) := by
  obtain ⟨J,le,a,no⟩ := e x hx y hy ne
  have sub : G ⊔ SimpleGraph.edge x y ≤ J := sup_le le ((edge_le_iff (G := J)).mpr (.inr a))
  rintro ⟨f,hf⟩
  exact no ⟨f,fun i j h => sub (hf i j h)⟩

lemma extra_set (w : Layout G C X Y a) (opt : OptimalSize G a) :
    ∃ (B : SimpleGraph (Fin n)) (S : Finset (Fin n)), B.cliqueFinset 6 = G.cliqueFinset 6 ∧
      ¬ ContainsCopy Ffin B ∧ S.card = 6 ∧ S ∉ B.cliqueFinset 6 ∧ Extendible B S := by
  obtain ⟨P,hp⟩ := main_parts w.toBoard
  have h := force_all w hp opt
  obtain ⟨b,ho⟩ := exact_board w hp h
  obtain ⟨u,hu,iso⟩ := isolated b h.three
  obtain ⟨R,hr,cl,loc,adj⟩ := pick_all w hp h (univ \ P) (Subset.refl _)
  have dis : Disjoint R X := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz
    obtain ⟨i,_,hi⟩ := loc z hz
    exact Finset.disjoint_left.mp (w.away i) hi
  have free (v) : ¬ ContainsCopy Ffin (patch G X u v) :=
    mt copy_iff.mp (exclude (patch_safe b w.away hu v))
  refine ⟨trimX G X u,R ∪ X,cut_cliques b hp ho iso,?_,?_,?_,?_⟩
  · rintro ⟨f,hf⟩
    exact free u ⟨f,fun i j e => (hf i j e).2⟩
  · rw [card_union_of_disjoint dis,hr,other_three hp,h.three]
  · intro hk
    obtain ⟨v,hv,hne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({u} : Finset (Fin n)).card < X.card by simp [h.three])
    have ne : u ≠ v := fun e => hne (mem_singleton.mpr e.symm)
    have e := (mem_cliqueFinset_iff.mp hk).1 (mem_union_right R hu) (mem_union_right R hv) ne
    exact ne (((patch_in hu hv).mp e.2).2.1 rfl).symm
  · intro x hx y hy ne
    by_cases d : x ∈ X ∧ y ∈ X
    · by_cases e : x = u
      · exact ⟨_,cut_le G X u y,(patch_in d.1 d.2).mpr
          ⟨ne,fun _ => rfl,fun q => (ne (e.trans q.symm)).elim⟩,free _⟩
      · exact ⟨_,cut_le G X u x,(patch_in d.1 d.2).mpr
          ⟨ne,fun q => (e q).elim,fun _ => rfl⟩,free _⟩
    refine ⟨_,cut_le G X u u,(patch_out d).mpr ?_,free _⟩
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact cl hx hy ne
    · exact (adj x hx y hy).symm
    · exact adj y hy x hx
    · exact (d ⟨hx,hy⟩).elim
end

-- In a Berge copy at most one edge can use the new set.
lemma no_berge {n : ℕ} {B : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (free : ¬ ContainsCopy Ffin B) (ext : Extendible B S) :
    ¬ ContainsBergeCopy Ffin (insert S (B.cliqueFinset 6)) := by
  rintro ⟨f,φ,hφ⟩
  let e (i j) (a : Ffin.Adj i j) : Ffin.edgeSet := ⟨s(i,j),a⟩
  have mem (i j) (a : Ffin.Adj i j) :
      f i ∈ (φ (e i j a)).val ∧ f j ∈ (φ (e i j a)).val :=
    ⟨hφ _ i (Sym2.mem_iff.mpr (.inl rfl)),hφ _ j (Sym2.mem_iff.mpr (.inr rfl))⟩
  have base (i j) (a : Ffin.Adj i j) (ne : (φ (e i j a)).val ≠ S) : B.Adj (f i) (f j) := by
    have cl := mem_cliqueFinset_iff.mp ((mem_insert.mp (φ (e i j a)).property).resolve_left ne)
    exact cl.1 (mem i j a).1 (mem i j a).2 (f.injective.ne a.ne)
  by_cases hit : ∃ i j, ∃ a : Ffin.Adj i j, (φ (e i j a)).val = S
  · obtain ⟨i,j,a,h⟩ := hit
    have m := mem i j a
    rw [h] at m
    have no := ext.add_free m.1 m.2 (f.injective.ne a.ne)
    have adj : (B ⊔ SimpleGraph.edge (f i) (f j)).Adj (f i) (f j) :=
      Or.inr ((edge_adj (f i) (f j) (f i) (f j)).mpr ⟨Or.inl ⟨rfl,rfl⟩,f.injective.ne a.ne⟩)
    refine no ⟨f,?_⟩
    intro k l b
    by_cases h' : (φ (e k l b)).val = S
    · have eq := φ.injective (show φ (e k l b) = φ (e i j a) from Subtype.ext (h'.trans h.symm))
      have p : s(k,l) = s(i,j) := congrArg Subtype.val eq
      rcases Sym2.eq_iff.mp p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact adj
      · exact adj.symm
    · exact Or.inl (base k l b h')
  · exact free ⟨f,fun i j a => base i j a (fun h => hit ⟨i,j,a,h⟩)⟩

lemma strictly_more : ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    cliqueExtremal Ffin 6 (48*s+3) + 1 ≤ bergeExtremal Ffin 6 (48*s+3) := by
  obtain ⟨N,hN⟩ := almost_partition
  refine ⟨N,?_⟩
  intro s hs
  obtain ⟨G,free,eq,opt⟩ := max_graph s
  obtain ⟨C,X,Y,w⟩ := hN s hs G free opt
  obtain ⟨B,S,hb,bf,hc,hn,ex⟩ := extra_set w opt
  rw [eq,← hb,← card_insert_of_notMem hn]
  unfold bergeExtremal
  refine le_csSup ?_ ⟨_,?_,no_berge bf ex,rfl⟩
  · refine ⟨Fintype.card (Finset (Fin (48*s+3))),?_⟩
    rintro _ ⟨H,_,_,rfl⟩
    exact card_le_univ H
  · intro K hk
    rcases mem_insert.mp hk with rfl|hk
    · exact hc
    · exact (mem_cliqueFinset_iff.mp hk).2

end
end G6

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2301_01137.main) := by
  intro h
  obtain ⟨n₀,eq⟩ := h G6.M G6.Ffin 6 (by decide) G6.chromatic
  obtain ⟨N,gt⟩ := G6.strictly_more
  have le := gt (N+n₀) (by omega)
  rw [eq _ (by omega)] at le
  exact (Nat.not_succ_le_self _ le)
