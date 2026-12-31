import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1

namespace OMA.DeBruijnH1

open Equiv Function Finset
open scoped Fin.CommRing

private lemma injective_window {d k : ℕ} [NeZero k] (v : Fin k → Fin k)
    (hv : Injective v) :
    Injective (fun (t : Fin k) (i : Fin (d + 1)) => v (t + (i.val : Fin k))) := by
  intro t₁ t₂ h
  have h0 := congrFun h ⟨0, Nat.succ_pos d⟩
  simp only [Nat.cast_zero, add_zero] at h0
  exact hv h0

private lemma prefix_count_eq {k : ℕ} [NeZero k] (v u : Fin k → Fin k)
    (huv : ∀ t, u (v t) = t) (hvu : ∀ a, v (u a) = a)
    (s : ℕ) (hs : s ≤ k) (a : Fin k) :
    (∑ i ∈ Finset.range s, if v (i : Fin k) = a then (1 : ℤ) else 0) =
      if (u a).val < s then 1 else 0 := by
  have hcongr :
      (∑ i ∈ Finset.range s, if v (i : Fin k) = a then (1 : ℤ) else 0) =
      (∑ i ∈ Finset.range s, if i = (u a).val then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := lt_of_lt_of_le (Finset.mem_range.mp hi) hs
    have hiff : v (i : Fin k) = a ↔ i = (u a).val := by
      constructor
      · intro h
        have h1 : (i : Fin k) = u a := by rw [← h, huv]
        have h2 : ((i : Fin k) : ℕ) = (u a).val := congrArg Fin.val h1
        rw [Fin.val_natCast, Nat.mod_eq_of_lt hik] at h2
        exact h2
      · intro h
        have h1 : (i : Fin k) = u a := by
          apply Fin.ext
          rw [Fin.val_natCast, Nat.mod_eq_of_lt hik]
          exact h
        rw [h1, hvu]
    by_cases h : i = (u a).val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  rw [hcongr]
  simp only [Finset.sum_ite_eq', Finset.mem_range]

private lemma prefix_diff_le_one {k : ℕ} [NeZero k] (v u : Fin k → Fin k)
    (huv : ∀ t, u (v t) = t) (hvu : ∀ a, v (u a) = a)
    (t a b : Fin k) :
    (∑ i ∈ Finset.range t.val, if v (i : Fin k) = a then (1 : ℤ) else 0) -
    (∑ i ∈ Finset.range t.val, if v (i : Fin k) = b then (1 : ℤ) else 0) ≤ 1 := by
  rw [prefix_count_eq v u huv hvu t.val (le_of_lt t.isLt) a,
      prefix_count_eq v u huv hvu t.val (le_of_lt t.isLt) b]
  split_ifs <;> omega

private lemma prefix_diff_le_zero_of_le {k : ℕ} [NeZero k] (v u : Fin k → Fin k)
    (huv : ∀ t, u (v t) = t) (hvu : ∀ a, v (u a) = a)
    (t a b : Fin k) (hle : (u b).val ≤ (u a).val) :
    (∑ i ∈ Finset.range t.val, if v (i : Fin k) = a then (1 : ℤ) else 0) -
    (∑ i ∈ Finset.range t.val, if v (i : Fin k) = b then (1 : ℤ) else 0) ≤ 0 := by
  rw [prefix_count_eq v u huv hvu t.val (le_of_lt t.isLt) a,
      prefix_count_eq v u huv hvu t.val (le_of_lt t.isLt) b]
  split_ifs <;> omega

private lemma card_fin_Icc {p r : ℕ} (hr : r < p) :
    (Finset.univ.filter fun i : Fin p => 1 ≤ i.val ∧ i.val ≤ r).card = r := by
  have hcard :
      (Finset.univ.filter fun i : Fin p => 1 ≤ i.val ∧ i.val ≤ r).card =
      (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij (fun (i : Fin p) hi => ⟨i.val - 1, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      omega
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨j.val + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · exact Fin.ext (by simp)
  rw [hcard, Finset.card_univ, Fintype.card_fin]

private lemma case_dvd {d k : ℕ} [NeZero k] (hd : 4 ≤ d) (hprime : (d + 1).Prime)
    (hk : 6 ≤ k) (hdvd : (d + 1) ∣ k) :
    let v : Fin k → Fin k := fun t =>
      ((t.val % (d + 1) * (k / (d + 1)) + t.val / (d + 1) : ℕ) : Fin k)
    let V (t : Fin k) (i : Fin (d + 1)) := v (t + (i.val : Fin k))
    let base (a : Fin k) : ℤ := -(∑ i : Fin (d + 1), if 0 < V 0 i ∧ V 0 i ≤ a then (1 : ℤ) else 0)
    let A (a b : Fin k) : ℤ := if a < b then
      (if 2 * (b.val - a.val) ≤ k then (d : ℤ) + 1 else (d : ℤ) + 2)
      else if b < a then (if 2 * (a.val - b.val) ≤ k then 0 else -1) else 0
    let B (a : Fin k) : ℤ := if a = 0 then 0 else -1
    let c (s : ℕ) (a : Fin k) : ℤ := ∑ i ∈ Finset.range s, if v (i : Fin k) = a then 1 else 0
    let G (t a : Fin k) := base a + c t.val a - c t.val 0
    Injective V ∧ (∀ a, c k a = c k 0) ∧
      ∀ t a b, G t a - G t b + max 0 (B a - B b) ≤ A a b := by
  intro v V base A B c G
  let p := d + 1
  let q := k / p
  have hp_pos : 0 < p := by omega
  have hpq : p * q = k := Nat.mul_div_cancel' hdvd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hpq
    omega
  have hv_lt : ∀ t : Fin k, t.val % p * q + t.val / p < k := by
    intro t
    have h1 : t.val % p < p := Nat.mod_lt _ hp_pos
    have h2 : t.val / p < q := (Nat.div_lt_iff_lt_mul hp_pos).mpr (by rw [mul_comm, hpq]; exact t.isLt)
    calc t.val % p * q + t.val / p
        < t.val % p * q + q := Nat.add_lt_add_left h2 _
      _ = (t.val % p + 1) * q := by ring
      _ ≤ p * q := Nat.mul_le_mul_right q h1
      _ = k := hpq
  have hv_val : ∀ t : Fin k, (v t).val = t.val % p * q + t.val / p := by
    intro t
    change (((t.val % p * q + t.val / p : ℕ) : Fin k) : ℕ) = _
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (hv_lt t)]
  have hu_lt : ∀ a : Fin k, a.val % q * p + a.val / q < k := by
    intro a
    have h1 : a.val % q < q := Nat.mod_lt _ hq_pos
    have h2 : a.val / q < p := (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [hpq]; exact a.isLt)
    calc a.val % q * p + a.val / q
        < a.val % q * p + p := Nat.add_lt_add_left h2 _
      _ = (a.val % q + 1) * p := by ring
      _ ≤ q * p := Nat.mul_le_mul_right p h1
      _ = k := by rw [mul_comm, hpq]
  let u : Fin k → Fin k := fun a => ⟨a.val % q * p + a.val / q, hu_lt a⟩
  have huv : ∀ t, u (v t) = t := by
    intro t
    apply Fin.ext
    have h1 : t.val / p < q := (Nat.div_lt_iff_lt_mul hp_pos).mpr (by rw [mul_comm, hpq]; exact t.isLt)
    change (v t).val % q * p + (v t).val / q = t.val
    rw [hv_val t]
    have hmod : (t.val % p * q + t.val / p) % q = t.val / p := by
      rw [Nat.mul_comm (t.val % p) q, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have hdiv : (t.val % p * q + t.val / p) / q = t.val % p := by
      rw [Nat.mul_comm (t.val % p) q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt h1, add_zero]
    rw [hmod, hdiv, Nat.mul_comm (t.val / p) p, Nat.div_add_mod]
  have hvu : ∀ a, v (u a) = a := by
    intro a
    apply Fin.ext
    have h1 : a.val / q < p := (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [hpq]; exact a.isLt)
    rw [hv_val (u a)]
    change (a.val % q * p + a.val / q) % p * q + (a.val % q * p + a.val / q) / p = a.val
    have hmod : (a.val % q * p + a.val / q) % p = a.val / q := by
      rw [Nat.mul_comm (a.val % q) p, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    have hdiv : (a.val % q * p + a.val / q) / p = a.val % q := by
      rw [Nat.mul_comm (a.val % q) p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt h1, add_zero]
    rw [hmod, hdiv, Nat.mul_comm (a.val / q) q, Nat.div_add_mod]
  have hv_inj : Injective v := fun t₁ t₂ h => by rw [← huv t₁, ← huv t₂, h]
  have hV0_val : ∀ i : Fin p, (V 0 i).val = i.val * q := by
    intro i
    have hik : i.val < k := lt_of_lt_of_le i.isLt (by rw [← hpq]; exact Nat.le_mul_of_pos_right p hq_pos)
    have harg : (0 + (i.val : Fin k)).val = i.val := by
      rw [zero_add, Fin.val_natCast, Nat.mod_eq_of_lt hik]
    change (v (0 + (i.val : Fin k))).val = i.val * q
    rw [hv_val, harg, Nat.mod_eq_of_lt i.isLt, Nat.div_eq_of_lt i.isLt, add_zero]
  have hbase : ∀ a : Fin k, base a = -((a.val / q : ℕ) : ℤ) := by
    intro a
    change -(∑ i : Fin p, if 0 < V 0 i ∧ V 0 i ≤ a then (1 : ℤ) else 0) = -((a.val / q : ℕ) : ℤ)
    congr 1
    have hsum : (∑ i : Fin p, if 0 < V 0 i ∧ V 0 i ≤ a then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun i : Fin p => 1 ≤ i.val ∧ i.val ≤ a.val / q).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : (0 < V 0 i ∧ V 0 i ≤ a) ↔ (1 ≤ i.val ∧ i.val ≤ a.val / q) := by
        rw [Fin.lt_def, Fin.le_def, Fin.val_zero, hV0_val i]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, (Nat.le_div_iff_mul_le hq_pos).mpr h2⟩
          by_contra hi0
          have : i.val = 0 := by omega
          rw [this, zero_mul] at h1
          omega
        · rintro ⟨h1, h2⟩
          exact ⟨Nat.mul_pos (by omega) hq_pos, (Nat.le_div_iff_mul_le hq_pos).mp h2⟩
      by_cases h : 1 ≤ i.val ∧ i.val ≤ a.val / q
      · rw [if_pos (hiff.mpr h), if_pos h]; rfl
      · rw [if_neg (mt hiff.mp h), if_neg h]; rfl
    rw [hsum]
    have haq : a.val / q < p := (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [hpq]; exact a.isLt)
    rw [card_fin_Icc haq]
  refine ⟨injective_window v hv_inj, ?_, ?_⟩
  · intro a
    change (∑ i ∈ Finset.range k, if v (i : Fin k) = a then (1 : ℤ) else 0) =
           (∑ i ∈ Finset.range k, if v (i : Fin k) = 0 then (1 : ℤ) else 0)
    rw [prefix_count_eq v u huv hvu k le_rfl a, prefix_count_eq v u huv hvu k le_rfl 0,
        if_pos (u a).isLt, if_pos (u 0).isLt]
  · intro t a b
    have hdiff_eq : G t a - G t b = (base a - base b) + (c t.val a - c t.val b) := by
      dsimp only [G]; ring
    rw [hdiff_eq, hbase a, hbase b]
    have hdc1 : c t.val a - c t.val b ≤ 1 := prefix_diff_le_one v u huv hvu t a b
    have ha_div : a.val / q < p := (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [hpq]; exact a.isLt)
    have hb_div : b.val / q < p := (Nat.div_lt_iff_lt_mul hq_pos).mpr (by rw [hpq]; exact b.isLt)
    by_cases hab : a < b
    · have hab_val : a.val < b.val := Fin.lt_def.mp hab
      have hA : A a b = if 2 * (b.val - a.val) ≤ k then (d : ℤ) + 1 else (d : ℤ) + 2 := by
        dsimp only [A]; rw [if_pos hab]
      have hb_ne0 : b ≠ 0 := by intro h; subst h; simp at hab
      rw [hA]
      by_cases ha0 : a = 0
      · subst ha0
        have hB : max 0 (B 0 - B b) = 1 := by
          dsimp only [B]; rw [if_pos rfl, if_neg hb_ne0]; decide
        rw [hB]
        have h0q : ((0 : Fin k).val / q : ℕ) = 0 := by simp
        rw [h0q]
        split_ifs with hhalf
        · have hb_le : 2 * b.val ≤ p * q := by
            have h0v : b.val - (0 : Fin k).val = b.val := by simp
            rw [h0v] at hhalf
            rw [hpq]
            exact hhalf
          have hmul : b.val / q * q ≤ b.val := Nat.div_mul_le_self b.val q
          have h2r : 2 * (b.val / q) * q ≤ p * q := by
            calc 2 * (b.val / q) * q = 2 * (b.val / q * q) := by ring
              _ ≤ 2 * b.val := Nat.mul_le_mul_left 2 hmul
              _ ≤ p * q := hb_le
          have hr_le : 2 * (b.val / q) ≤ p := Nat.le_of_mul_le_mul_right h2r hq_pos
          have hj_le : ((b.val / q : ℕ) : ℤ) + 1 ≤ (d : ℤ) := by exact_mod_cast (by omega : b.val / q + 1 ≤ d)
          linarith
        · have hj_le : ((b.val / q : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast (by omega : b.val / q ≤ d)
          linarith
      · have hB : max 0 (B a - B b) = 0 := by
          dsimp only [B]; rw [if_neg ha0, if_neg hb_ne0]; decide
        rw [hB]
        have hi0 : (0 : ℤ) ≤ ((a.val / q : ℕ) : ℤ) := Nat.cast_nonneg _
        have hj_le : ((b.val / q : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast (by omega : b.val / q ≤ d)
        split_ifs <;> linarith
    · by_cases hba : b < a
      · have hba_val : b.val < a.val := Fin.lt_def.mp hba
        have ha_ne0 : a ≠ 0 := by intro h; subst h; simp at hba
        have hB : max 0 (B a - B b) = 0 := by
          dsimp only [B]; rw [if_neg ha_ne0]; split_ifs <;> decide
        have hA : A a b = if 2 * (a.val - b.val) ≤ k then 0 else -1 := by
          dsimp only [A]; rw [if_neg hab, if_pos hba]
        rw [hB, hA]
        have hq_le : b.val / q ≤ a.val / q := Nat.div_le_div_right (le_of_lt hba_val)
        split_ifs with hhalf
        · by_cases heq_div : a.val / q = b.val / q
          · have hmod_lt : b.val % q < a.val % q := by
              have h1 := Nat.div_add_mod a.val q
              have h2 := Nat.div_add_mod b.val q
              rw [heq_div] at h1
              omega
            have hu_le : (u b).val ≤ (u a).val := by
              change b.val % q * p + b.val / q ≤ a.val % q * p + a.val / q
              rw [heq_div]
              have := Nat.mul_le_mul_right p (le_of_lt hmod_lt)
              omega
            have hdc0 : c t.val a - c t.val b ≤ 0 := prefix_diff_le_zero_of_le v u huv hvu t a b hu_le
            rw [heq_div]
            linarith
          · have hdiff1 : ((b.val / q : ℕ) : ℤ) + 1 ≤ ((a.val / q : ℕ) : ℤ) := by
              exact_mod_cast (by omega : b.val / q + 1 ≤ a.val / q)
            linarith
        · have hgt : p * q < 2 * (a.val - b.val) := by rw [hpq]; omega
          have ha_decomp := Nat.div_add_mod a.val q
          have hb_decomp := Nat.div_add_mod b.val q
          have ha_mod : a.val % q < q := Nat.mod_lt _ hq_pos
          have hdiff_lt : a.val - b.val < (a.val / q - b.val / q + 1) * q := by
            have hsub : (a.val - b.val) + b.val = a.val := Nat.sub_add_cancel (le_of_lt hba_val)
            have h1 : (a.val / q - b.val / q) * q + b.val / q * q = a.val / q * q := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hq_le]
            have ha' : a.val / q * q + a.val % q = a.val := by rw [Nat.mul_comm]; exact ha_decomp
            have hb' : b.val / q * q + b.val % q = b.val := by rw [Nat.mul_comm]; exact hb_decomp
            have hmul_expand : (a.val / q - b.val / q + 1) * q = (a.val / q - b.val / q) * q + q := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          have h2r : p * q < 2 * (a.val / q - b.val / q + 1) * q := by nlinarith
          have h2r' : p < 2 * (a.val / q - b.val / q + 1) := Nat.lt_of_mul_lt_mul_right h2r
          have hp_odd : p % 2 = 1 := by
            have hne2 : p ≠ 2 := by omega
            rcases hprime.eq_two_or_odd with h2 | hodd
            · exact absurd h2 hne2
            · exact hodd
          have hdiff2 : ((b.val / q : ℕ) : ℤ) + 2 ≤ ((a.val / q : ℕ) : ℤ) := by
            exact_mod_cast (by omega : b.val / q + 2 ≤ a.val / q)
          linarith
      · have heq : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
        subst heq
        have hA : A a a = 0 := by dsimp only [A]; simp
        have hB : max 0 (B a - B a) = 0 := by simp
        rw [hA, hB]
        omega

private lemma exists_mod_inv {p k : ℕ} (hcop : Nat.Coprime p k) (hk : 1 < k) :
    ∃ j < k, p * j % k = 1 := by
  have hgcd : (1 : ℤ) = (p : ℤ) * Int.gcdA p k + (k : ℤ) * Int.gcdB p k := by
    have h := Int.gcd_eq_gcd_ab (p : ℤ) (k : ℤ)
    have h1 : ((p : ℤ).gcd (k : ℤ) : ℤ) = 1 := by
      exact_mod_cast hcop.gcd_eq_one
    linarith
  have hk0 : (0 : ℤ) < k := by omega
  let r : ℤ := Int.gcdA p k % (k : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hk0)
  have hr_lt : r < k := Int.emod_lt_of_pos _ hk0
  refine ⟨r.toNat, by omega, ?_⟩
  have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hmod : ((p * r.toNat % k : ℕ) : ℤ) = 1 := by
    rw [Int.natCast_emod, Nat.cast_mul, hr_cast]
    calc ((p : ℤ) * (Int.gcdA p k % (k : ℤ))) % (k : ℤ)
        = ((p : ℤ) * Int.gcdA p k) % (k : ℤ) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      _ = ((p : ℤ) * Int.gcdA p k + (k : ℤ) * Int.gcdB p k) % (k : ℤ) := by
          rw [Int.add_mul_emod_self_left]
      _ = (1 : ℤ) % (k : ℤ) := by rw [← hgcd]
      _ = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast hmod

private lemma find_inv_spec {p k : ℕ} (hcop : Nat.Coprime p k) (hk : 1 < k) :
    p * (((List.range k).find? fun j => p * j % k == 1).getD 0) % k = 1 := by
  obtain ⟨j₀, hj₀_lt, hj₀_eq⟩ := exists_mod_inv hcop hk
  cases hfind : (List.range k).find? (fun j => p * j % k == 1) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind j₀ (List.mem_range.mpr hj₀_lt)
    have htrue : (p * j₀ % k == 1) = true := beq_iff_eq.mpr hj₀_eq
    exact hnone htrue
  | some j =>
    have hj := List.find?_some hfind
    exact beq_iff_eq.mp hj

private lemma card_mod_eq {p k r rPrev Δ : ℕ} (hk : 0 < k) (hr : r < k) (hrp : rPrev < k)
    (heq : (p : ℤ) = (k : ℤ) * (Δ : ℤ) + (r : ℤ) - (rPrev : ℤ)) :
    (Finset.univ.filter fun i : Fin p => i.val % k = r).card = Δ := by
  have hcard :
      (Finset.univ.filter fun i : Fin p => i.val % k = r).card =
      (Finset.univ : Finset (Fin Δ)).card := by
    refine Finset.card_bij (fun (i : Fin p) hi => ⟨i.val / k, ?_⟩) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hdiv := Nat.div_add_mod i.val k
      rw [hi] at hdiv
      have hlt : i.val / k * k + r < Δ * k + r := by
        have h1 : (i.val : ℤ) < (p : ℤ) := by exact_mod_cast i.isLt
        have h2 : ((i.val / k : ℕ) : ℤ) * (k : ℤ) + (r : ℤ) = (i.val : ℤ) := by
          have : i.val / k * k + r = i.val := by rw [Nat.mul_comm]; exact hdiv
          exact_mod_cast this
        have hrp0 : (0 : ℤ) ≤ (rPrev : ℤ) := Nat.cast_nonneg rPrev
        have h3 : ((i.val / k : ℕ) : ℤ) * (k : ℤ) + (r : ℤ) < (Δ : ℤ) * (k : ℤ) + (r : ℤ) := by
          linarith [mul_comm (k : ℤ) (Δ : ℤ)]
        exact_mod_cast h3
      exact Nat.lt_of_mul_lt_mul_right (by omega : i.val / k * k < Δ * k)
    · intro _ _
      exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv : i₁.val / k = i₂.val / k := congrArg Fin.val hq
      have h1 := Nat.div_add_mod i₁.val k
      have h2 := Nat.div_add_mod i₂.val k
      rw [hv, hi₁] at h1
      rw [hi₂] at h2
      exact Fin.ext (h1.symm.trans h2)
    · intro q _
      have hlt : q.val * k + r < p := by
        have hq_le : (q.val : ℤ) + 1 ≤ (Δ : ℤ) := by exact_mod_cast q.isLt
        have h1 : (q.val : ℤ) * (k : ℤ) + (r : ℤ) < (p : ℤ) := by nlinarith
        exact_mod_cast h1
      refine ⟨⟨q.val * k + r, hlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mul_comm q.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · apply Fin.ext
        change (q.val * k + r) / k = q.val
        rw [Nat.mul_comm q.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, add_zero]
  rw [hcard, Finset.card_univ, Fintype.card_fin]

private lemma coprime_bound {d k : ℕ} (hd : 4 ≤ d) (hk : 6 ≤ k)
    (av bv : ℕ) (hav : av < k) (hbv : bv < k)
    (Na Nb ra rb dc : ℤ)
    (hrel : ((d + 1 : ℕ) : ℤ) * ((av : ℤ) - (bv : ℤ)) = (k : ℤ) * (Na - Nb) + (ra - rb))
    (hra0 : 0 ≤ ra) (hrak : ra < (k : ℤ)) (hrb0 : 0 ≤ rb) (hrbk : rb < (k : ℤ))
    (hdc1 : dc ≤ 1) (hdc0 : rb ≤ ra → dc ≤ 0) :
    (Nb - Na) + dc +
      max 0 ((if av = 0 then (0 : ℤ) else -1) - (if bv = 0 then (0 : ℤ) else -1)) ≤
      (if av < bv then (if 2 * (bv - av) ≤ k then (d : ℤ) + 1 else (d : ℤ) + 2)
       else if bv < av then (if 2 * (av - bv) ≤ k then 0 else -1) else 0) := by
  have hp5 : (5 : ℤ) ≤ ((d + 1 : ℕ) : ℤ) := by omega
  have hp_eq : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by omega
  have hk6 : (6 : ℤ) ≤ (k : ℤ) := by omega
  by_cases hab : av < bv
  · rw [if_pos hab]
    have hbv_ne : bv ≠ 0 := by omega
    rw [if_neg hbv_ne]
    by_cases hcmp : ra < rb
    · by_cases ha0 : av = 0
      · rw [if_pos ha0]
        have hmx : max 0 ((0 : ℤ) - -1) = 1 := by decide
        rw [hmx]
        split_ifs with hhalf
        · have hb2 : 2 * (bv : ℤ) ≤ (k : ℤ) := by omega
          have hM : Nb - Na ≤ (d : ℤ) - 1 := by nlinarith
          omega
        · have hM : Nb - Na ≤ (d : ℤ) := by nlinarith
          omega
      · rw [if_neg ha0]
        have hmx : max 0 ((-1 : ℤ) - -1) = 0 := by decide
        rw [hmx]
        have hM : Nb - Na ≤ (d : ℤ) := by nlinarith
        split_ifs <;> omega
    · have hle : dc ≤ 0 := hdc0 (by omega)
      by_cases ha0 : av = 0
      · rw [if_pos ha0]
        have hmx : max 0 ((0 : ℤ) - -1) = 1 := by decide
        rw [hmx]
        split_ifs with hhalf
        · have hb2 : 2 * (bv : ℤ) ≤ (k : ℤ) := by omega
          have hM : Nb - Na ≤ (d : ℤ) := by nlinarith
          omega
        · have hM : Nb - Na ≤ (d : ℤ) + 1 := by nlinarith
          omega
      · rw [if_neg ha0]
        have hmx : max 0 ((-1 : ℤ) - -1) = 0 := by decide
        rw [hmx]
        have hM : Nb - Na ≤ (d : ℤ) + 1 := by nlinarith
        split_ifs <;> omega
  · rw [if_neg hab]
    by_cases hba : bv < av
    · rw [if_pos hba]
      have hav_ne : av ≠ 0 := by omega
      rw [if_neg hav_ne]
      have hmx : max 0 ((-1 : ℤ) - if bv = 0 then 0 else -1) = 0 := by split_ifs <;> decide
      rw [hmx]
      by_cases hcmp : ra < rb
      · split_ifs with hhalf
        · have hM : 1 ≤ Na - Nb := by nlinarith
          omega
        · have hgt : (k : ℤ) + 1 ≤ 2 * ((av : ℤ) - (bv : ℤ)) := by omega
          have hM : 2 ≤ Na - Nb := by nlinarith
          omega
      · have hle : dc ≤ 0 := hdc0 (by omega)
        split_ifs with hhalf
        · have hM : 0 ≤ Na - Nb := by nlinarith
          omega
        · have hgt : (k : ℤ) + 1 ≤ 2 * ((av : ℤ) - (bv : ℤ)) := by omega
          have hM : 1 ≤ Na - Nb := by nlinarith
          omega
    · rw [if_neg hba]
      have heq : av = bv := by omega
      subst heq
      have hmx : max 0 ((if av = 0 then (0 : ℤ) else -1) - (if av = 0 then (0 : ℤ) else -1)) = 0 := by simp
      rw [hmx]
      have hNaNb : Na = Nb := by nlinarith
      have hle : dc ≤ 0 := hdc0 (by nlinarith)
      omega

private lemma case_coprime {d k : ℕ} [NeZero k] (hd : 4 ≤ d) (hprime : (d + 1).Prime)
    (hk : 6 ≤ k) (hndvd : ¬ (d + 1) ∣ k) :
    let c₀ := ((List.range k).find? fun j => (d + 1) * j % k == 1).getD 0
    let v : Fin k → Fin k := fun t => (c₀ : Fin k) * t + (2 - (c₀ : Fin k) * (d : Fin k))
    let V (t : Fin k) (i : Fin (d + 1)) := v (t + (i.val : Fin k))
    let base (a : Fin k) : ℤ := -(∑ i : Fin (d + 1), if 0 < V 0 i ∧ V 0 i ≤ a then (1 : ℤ) else 0)
    let A (a b : Fin k) : ℤ := if a < b then
      (if 2 * (b.val - a.val) ≤ k then (d : ℤ) + 1 else (d : ℤ) + 2)
      else if b < a then (if 2 * (a.val - b.val) ≤ k then 0 else -1) else 0
    let B (a : Fin k) : ℤ := if a = 0 then 0 else -1
    let c (s : ℕ) (a : Fin k) : ℤ := ∑ i ∈ Finset.range s, if v (i : Fin k) = a then 1 else 0
    let G (t a : Fin k) := base a + c t.val a - c t.val 0
    Injective V ∧ (∀ a, c k a = c k 0) ∧
      ∀ t a b, G t a - G t b + max 0 (B a - B b) ≤ A a b := by
  intro c₀ v V base A B c G
  have hcop : Nat.Coprime (d + 1) k := (hprime.coprime_iff_not_dvd).mpr hndvd
  have hpc_nat : (d + 1) * c₀ % k = 1 := find_inv_spec hcop (by omega)
  have hpc_fin : ((d + 1 : ℕ) : Fin k) * (c₀ : Fin k) = 1 := by
    apply Fin.ext
    rw [Fin.val_mul, Fin.val_natCast, Fin.val_natCast, ← Nat.mul_mod, hpc_nat,
        Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hp_cast : ((d + 1 : ℕ) : Fin k) = (d : Fin k) + 1 := by push_cast; rfl
  have hk_pos : 0 < k := by omega
  have hk_zpos : (0 : ℤ) < k := by omega
  let num : ℕ → ℤ := fun m => ((d + 1 : ℕ) : ℤ) * ((m : ℤ) - 1) - 1
  let N : ℕ → ℤ := fun m => num m / (k : ℤ)
  let remZ : ℕ → ℤ := fun m => num m % (k : ℤ)
  let rem : ℕ → ℕ := fun m => (remZ m).toNat
  have hrem_nonneg : ∀ m, 0 ≤ remZ m := fun m => Int.emod_nonneg _ (ne_of_gt hk_zpos)
  have hrem_ltZ : ∀ m, remZ m < (k : ℤ) := fun m => Int.emod_lt_of_pos _ hk_zpos
  have hrem_cast : ∀ m, (rem m : ℤ) = remZ m := fun m => Int.toNat_of_nonneg (hrem_nonneg m)
  have hrem_lt : ∀ m, rem m < k := fun m => by
    have h2 := hrem_ltZ m
    have h3 := hrem_cast m
    omega
  have hdecomp : ∀ m, num m = (k : ℤ) * N m + (rem m : ℤ) := by
    intro m
    rw [hrem_cast m]
    exact (Int.mul_ediv_add_emod (num m) (k : ℤ)).symm
  let u : Fin k → Fin k := fun a => ⟨rem a.val, hrem_lt a.val⟩
  have hu_eq : ∀ a : Fin k, u a = ((d + 1 : ℕ) : Fin k) * a - ((d + 1 : ℕ) : Fin k) - 1 := by
    intro a
    have h1 : ((d + 1 : ℕ) : Fin k) * a - ((d + 1 : ℕ) : Fin k) - 1 = (((num a.val : ℤ)) : Fin k) := by
      dsimp only [num]
      push_cast
      ring
    rw [h1]
    have h2 : (((num a.val : ℤ)) : Fin k) = ((rem a.val : ℕ) : Fin k) := by
      rw [hdecomp a.val]
      push_cast
      have hk0 : ((k : ℕ) : Fin k) = 0 := by
        apply Fin.ext
        rw [Fin.val_natCast, Nat.mod_self, Fin.val_zero]
      rw [hk0, zero_mul, zero_add]
    rw [h2]
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (hrem_lt a.val)]
  have huv : ∀ t, u (v t) = t := by
    intro t
    rw [hu_eq (v t)]
    dsimp only [v]
    calc ((d + 1 : ℕ) : Fin k) * ((c₀ : Fin k) * t + (2 - (c₀ : Fin k) * (d : Fin k))) -
            ((d + 1 : ℕ) : Fin k) - 1
        = (((d + 1 : ℕ) : Fin k) * (c₀ : Fin k)) * t + 2 * ((d + 1 : ℕ) : Fin k) -
            (((d + 1 : ℕ) : Fin k) * (c₀ : Fin k)) * (d : Fin k) - ((d + 1 : ℕ) : Fin k) - 1 := by ring
      _ = 1 * t + 2 * ((d : Fin k) + 1) - 1 * (d : Fin k) - ((d : Fin k) + 1) - 1 := by
            rw [hpc_fin, hp_cast]
      _ = t := by ring
  have hvu : ∀ a, v (u a) = a := by
    intro a
    rw [hu_eq a]
    dsimp only [v]
    calc (c₀ : Fin k) * (((d + 1 : ℕ) : Fin k) * a - ((d + 1 : ℕ) : Fin k) - 1) +
            (2 - (c₀ : Fin k) * (d : Fin k))
        = (((d + 1 : ℕ) : Fin k) * (c₀ : Fin k)) * a - (((d + 1 : ℕ) : Fin k) * (c₀ : Fin k)) -
            (c₀ : Fin k) * ((d : Fin k) + 1) + 2 := by ring
      _ = 1 * a - 1 - (((d + 1 : ℕ) : Fin k) * (c₀ : Fin k)) + 2 := by
            rw [← hp_cast, mul_comm (c₀ : Fin k) ((d + 1 : ℕ) : Fin k), hpc_fin]
      _ = a := by rw [hpc_fin]; ring
  have hv_inj : Injective v := fun t₁ t₂ h => by rw [← huv t₁, ← huv t₂, h]
  have hbase_aux : ∀ m : ℕ, m < k →
      (∑ i : Fin (d + 1), if 0 < (V 0 i).val ∧ (V 0 i).val ≤ m then (1 : ℤ) else 0) = N m - N 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [sub_self]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h
      · omega
      · rfl
    | succ m ih =>
      intro hm1
      have hsplit :
          (∑ i : Fin (d + 1), if 0 < (V 0 i).val ∧ (V 0 i).val ≤ m + 1 then (1 : ℤ) else 0) =
          (∑ i : Fin (d + 1), if 0 < (V 0 i).val ∧ (V 0 i).val ≤ m then (1 : ℤ) else 0) +
          (∑ i : Fin (d + 1), if (V 0 i).val = m + 1 then (1 : ℤ) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> omega
      rw [hsplit, ih (by omega)]
      have hstep :
          (∑ i : Fin (d + 1), if (V 0 i).val = m + 1 then (1 : ℤ) else 0) = N (m + 1) - N m := by
        have hdiff_num : ((d + 1 : ℕ) : ℤ) =
            (k : ℤ) * (N (m + 1) - N m) + (rem (m + 1) : ℤ) - (rem m : ℤ) := by
          have h1 := hdecomp (m + 1)
          have h2 := hdecomp m
          dsimp only [num] at h1 h2
          push_cast at h1 h2 ⊢
          linarith
        have hΔ_nonneg : 0 ≤ N (m + 1) - N m := by
          have hr1 : (rem (m + 1) : ℤ) < (k : ℤ) := by exact_mod_cast hrem_lt (m + 1)
          have hr0 : (0 : ℤ) ≤ (rem m : ℤ) := by positivity
          nlinarith
        set Δ : ℕ := (N (m + 1) - N m).toNat
        have hΔ_cast : (Δ : ℤ) = N (m + 1) - N m := Int.toNat_of_nonneg hΔ_nonneg
        rw [← hΔ_cast] at hdiff_num ⊢
        have hcongr :
            (∑ i : Fin (d + 1), if (V 0 i).val = m + 1 then (1 : ℤ) else 0) =
            ((Finset.univ.filter fun i : Fin (d + 1) => i.val % k = rem (m + 1)).card : ℤ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : (V 0 i).val = m + 1 ↔ i.val % k = rem (m + 1) := by
            let x : Fin k := ⟨m + 1, hm1⟩
            have h1 : (V 0 i).val = m + 1 ↔ v (i.val : Fin k) = x := by
              have hV0 : V 0 i = v (i.val : Fin k) := by dsimp only [V]; rw [zero_add]
              rw [hV0, Fin.ext_iff]
            rw [h1]
            constructor
            · intro h
              have h2 : (i.val : Fin k) = u x := by rw [← h, huv]
              have h3 := congrArg Fin.val h2
              rw [Fin.val_natCast] at h3
              exact h3
            · intro h
              have h2 : (i.val : Fin k) = u x := by
                apply Fin.ext
                rw [Fin.val_natCast]
                exact h
              rw [h2, hvu]
          by_cases h : i.val % k = rem (m + 1)
          · rw [if_pos (hiff.mpr h), if_pos h]; rfl
          · rw [if_neg (mt hiff.mp h), if_neg h]; rfl
        rw [hcongr]
        exact_mod_cast card_mod_eq hk_pos (hrem_lt (m + 1)) (hrem_lt m) hdiff_num
      linarith
  have hbase : ∀ a : Fin k, base a = N 0 - N a.val := by
    intro a
    dsimp only [base]
    have hsum :
        (∑ i : Fin (d + 1), if 0 < V 0 i ∧ V 0 i ≤ a then (1 : ℤ) else 0) =
        (∑ i : Fin (d + 1), if 0 < (V 0 i).val ∧ (V 0 i).val ≤ a.val then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.lt_def, Fin.le_def, Fin.val_zero]
    rw [hsum, hbase_aux a.val a.isLt]
    ring
  refine ⟨injective_window v hv_inj, ?_, ?_⟩
  · intro a
    change (∑ i ∈ Finset.range k, if v (i : Fin k) = a then (1 : ℤ) else 0) =
           (∑ i ∈ Finset.range k, if v (i : Fin k) = 0 then (1 : ℤ) else 0)
    rw [prefix_count_eq v u huv hvu k le_rfl a, prefix_count_eq v u huv hvu k le_rfl 0,
        if_pos (u a).isLt, if_pos (u 0).isLt]
  · intro t a b
    have hdiff_eq : G t a - G t b = (N b.val - N a.val) + (c t.val a - c t.val b) := by
      dsimp only [G]; rw [hbase a, hbase b]; ring
    rw [hdiff_eq]
    have hrel : ((d + 1 : ℕ) : ℤ) * ((a.val : ℤ) - (b.val : ℤ)) =
        (k : ℤ) * (N a.val - N b.val) + ((rem a.val : ℤ) - (rem b.val : ℤ)) := by
      have ha := hdecomp a.val
      have hb := hdecomp b.val
      dsimp only [num] at ha hb
      linarith
    have hB : B a = (if a.val = 0 then (0 : ℤ) else -1) ∧
              B b = (if b.val = 0 then (0 : ℤ) else -1) := by
      constructor <;> (dsimp only [B]; simp only [Fin.ext_iff, Fin.val_zero])
    have hA : A a b =
        (if a.val < b.val then (if 2 * (b.val - a.val) ≤ k then (d : ℤ) + 1 else (d : ℤ) + 2)
         else if b.val < a.val then (if 2 * (a.val - b.val) ≤ k then 0 else -1) else 0) := by
      dsimp only [A]; simp only [Fin.lt_def]
    rw [hB.1, hB.2, hA]
    exact coprime_bound hd hk a.val b.val a.isLt b.isLt (N a.val) (N b.val)
      (rem a.val : ℤ) (rem b.val : ℤ) (c t.val a - c t.val b) hrel
      (by positivity) (by exact_mod_cast hrem_lt a.val)
      (by positivity) (by exact_mod_cast hrem_lt b.val)
      (prefix_diff_le_one v u huv hvu t a b)
      (fun hle => prefix_diff_le_zero_of_le v u huv hvu t a b (by change rem b.val ≤ rem a.val; omega))

end OMA.DeBruijnH1

theorem OMA.solution :
    OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro d k _ hd hprime hk
  by_cases hdvd : (d + 1) ∣ k
  · simpa only [if_pos hdvd] using OMA.DeBruijnH1.case_dvd hd hprime hk hdvd
  · simpa only [if_neg hdvd] using OMA.DeBruijnH1.case_coprime hd hprime hk hdvd
