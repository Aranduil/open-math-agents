import OMAStatements.S_mo_201549_c2

namespace OMA.P_mo_201549_c2

open scoped BigOperators Classical

/-! ### Part 1: Elementary summation identities and `dedekind` in terms of `div`/`mod` -/

private lemma floor_nat_div_eq (a b : ℕ) (hb : 0 < b) :
    ⌊(a : ℚ) / (b : ℚ)⌋ = ((a / b : ℕ) : ℤ) := by
  have hbQ : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hbQ]
    have h1 : (a / b) * b ≤ a := Nat.div_mul_le_self a b
    exact_mod_cast h1
  · rw [div_lt_iff₀ hbQ]
    have h2 : a < (a / b + 1) * b := by
      have := Nat.div_add_mod a b
      have := Nat.mod_lt a hb
      nlinarith
    have h2' : (a : ℚ) < (((a / b : ℕ) : ℚ) + 1) * (b : ℚ) := by exact_mod_cast h2
    exact_mod_cast h2'

private lemma sum_Ico_id (k : ℕ) (hk : 0 < k) :
    (∑ r ∈ Finset.Ico 1 k, (r : ℚ)) = ((k : ℚ) - 1) * (k : ℚ) / 2 := by
  have h1 : ∑ r ∈ Finset.Ico 1 k, r = ∑ r ∈ Finset.range k, r := by
    have hsplit : Finset.range k = insert 0 (Finset.Ico 1 k) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), zero_add]
  have h2 : 2 * ∑ r ∈ Finset.range k, r = k * (k - 1) := by
    rw [mul_comm, Finset.sum_range_id_mul_two]
  have h3 : (2 : ℚ) * ∑ r ∈ Finset.Ico 1 k, (r : ℚ) = (k : ℚ) * ((k : ℚ) - 1) := by
    have hcast : (2 * ∑ r ∈ Finset.Ico 1 k, r : ℕ) = k * (k - 1) := by rw [h1, h2]
    have hcastQ := congrArg (Nat.cast (R := ℚ)) hcast
    push_cast at hcastQ
    rw [Nat.cast_sub hk] at hcastQ
    simpa using hcastQ
  linarith

private lemma sum_Ico_sq (k : ℕ) (hk : 0 < k) :
    (∑ r ∈ Finset.Ico 1 k, (r : ℚ) ^ 2) =
      ((k : ℚ) - 1) * (k : ℚ) * (2 * (k : ℚ) - 1) / 6 := by
  have hind : ∀ n : ℕ, 1 ≤ n →
      6 * ∑ r ∈ Finset.Ico 1 n, (r : ℚ) ^ 2 = ((n : ℚ) - 1) * (n : ℚ) * (2 * (n : ℚ) - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := by omega
        have hsplit : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), mul_add, ih hm1]
        push_cast
        ring
  have := hind k hk
  linarith

private lemma dedekind_eq_mod (h k : ℕ) (hk : 0 < k) :
    OMA.S_mo_201549_c2.dedekind h k =
      ∑ r ∈ Finset.Ico 1 k, ((r : ℚ) / k) * (((h * r % k : ℕ) : ℚ) / k - 1 / 2) := by
  unfold OMA.S_mo_201549_c2.dedekind
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcast : ((h * r : ℕ) : ℚ) = (h : ℚ) * (r : ℚ) := by push_cast; rfl
  rw [← hcast, floor_nat_div_eq (h * r) k hk, Int.cast_natCast]
  have hdm : ((h * r : ℕ) : ℚ) = (k : ℚ) * ((h * r / k : ℕ) : ℚ) + ((h * r % k : ℕ) : ℚ) := by
    have := (Nat.div_add_mod (h * r) k).symm
    exact_mod_cast this
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  congr 1
  field_simp [hk_ne]
  linarith

private lemma dedekind_12_formula (h k : ℕ) (hk : 0 < k) :
    12 * (k : ℚ) * OMA.S_mo_201549_c2.dedekind h k =
      2 * (h : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) -
      12 * (∑ r ∈ Finset.Ico 1 k, (r : ℚ) * ((h * r / k : ℕ) : ℚ)) -
      3 * (k : ℚ) * ((k : ℚ) - 1) := by
  unfold OMA.S_mo_201549_c2.dedekind
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  have hterm : ∀ r ∈ Finset.Ico 1 k,
      12 * (k : ℚ) * (((r : ℚ) / k) * ((h * r : ℚ) / k - (⌊(h * r : ℚ) / k⌋ : ℚ) - 1 / 2)) =
        (12 * (h : ℚ) / (k : ℚ)) * (r : ℚ) ^ 2 -
        12 * ((r : ℚ) * ((h * r / k : ℕ) : ℚ)) -
        6 * (r : ℚ) := by
    intro r _
    have hcast : ((h * r : ℕ) : ℚ) = (h : ℚ) * (r : ℚ) := by push_cast; rfl
    rw [← hcast, floor_nat_div_eq (h * r) k hk, Int.cast_natCast]
    nth_rw 1 [hcast]
    field_simp [hk_ne]
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Ico_sq k hk, sum_Ico_id k hk]
  field_simp [hk_ne]
  ring

private lemma twelve_mul_dedekind_isInt (h k : ℕ) (hk : 0 < k) :
    ∃ z : ℤ, 12 * (k : ℚ) * OMA.S_mo_201549_c2.dedekind h k = (z : ℚ) := by
  refine ⟨2 * (h : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1) -
    12 * (∑ r ∈ Finset.Ico 1 k, (r : ℤ) * ((h * r / k : ℕ) : ℤ)) -
    3 * (k : ℤ) * ((k : ℤ) - 1), ?_⟩
  rw [dedekind_12_formula h k hk]
  push_cast
  rfl

/-! ### Part 2: Bijection `r ↦ (h * r) % k` on `Ico 1 k` and sufficient conditions -/

private lemma mul_mod_bij {h k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime h k) :
    ∀ f : ℕ → ℚ, ∑ r ∈ Finset.Ico 1 k, f (h * r % k) = ∑ r ∈ Finset.Ico 1 k, f r := by
  intro f
  haveI : NeZero k := ⟨ne_of_gt hk⟩
  let u : (ZMod k)ˣ := ZMod.unitOfCoprime h hcop
  refine Finset.sum_bij (fun r _ => h * r % k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrk⟩
    refine Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ hk⟩
    by_contra h0
    have hmod0 : h * r % k = 0 := by omega
    have hdvd : k ∣ h * r := Nat.dvd_of_mod_eq_zero hmod0
    have hdvd_r : k ∣ r := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd_r
    omega
  · intro a ha b hb heq
    rcases Finset.mem_Ico.mp ha with ⟨_, hak⟩
    rcases Finset.mem_Ico.mp hb with ⟨_, hbk⟩
    have hmod : h * a ≡ h * b [MOD k] := heq
    have hab : a ≡ b [MOD k] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hak, Nat.mod_eq_of_lt hbk] at hab
    exact hab
  · intro t ht
    rcases Finset.mem_Ico.mp ht with ⟨ht1, htk⟩
    let r : ℕ := ((u⁻¹ : (ZMod k)ˣ).val * (t : ZMod k)).val
    have hrk : r < k := ZMod.val_lt _
    have hmod : h * r ≡ t [MOD k] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      have hu : (u : ZMod k) = (h : ZMod k) := ZMod.coe_unitOfCoprime h hcop
      simp only [r, ZMod.natCast_zmod_val, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hmod
      have : k ∣ t := Nat.modEq_zero_iff_dvd.mp hmod.symm
      have := Nat.le_of_dvd (by omega) this
      omega
    refine ⟨r, Finset.mem_Ico.mpr ⟨hr1, hrk⟩, ?_⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt htk] at hmod
    exact hmod

private lemma dedekind_sufficient (k h₁ h₂ : ℕ) (hk : 0 < k)
    (hc₁ : Nat.Coprime h₁ k) (hc₂ : Nat.Coprime h₂ k)
    (hrel : h₁ ≡ h₂ [MOD k] ∨ h₁ * h₂ ≡ 1 [MOD k]) :
    OMA.S_mo_201549_c2.dedekind h₁ k = OMA.S_mo_201549_c2.dedekind h₂ k := by
  rw [dedekind_eq_mod h₁ k hk, dedekind_eq_mod h₂ k hk]
  rcases hrel with hmod | hinv
  · refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : h₁ * r % k = h₂ * r % k := hmod.mul_right r
    rw [h1]
  · -- Reindex LHS by t = h₁ * r % k (whose inverse is r = h₂ * t % k)!
    have hrewrite : ∀ r ∈ Finset.Ico 1 k,
        ((r : ℚ) / k) * (((h₁ * r % k : ℕ) : ℚ) / k - 1 / 2) =
        ((h₂ * (h₁ * r % k) % k : ℕ) : ℚ) / k * (((h₁ * r % k : ℕ) : ℚ) / k) -
        ((r : ℚ) / k) * (1 / 2) := by
      intro r hr
      have hrk : r < k := (Finset.mem_Ico.mp hr).2
      have hback : h₂ * (h₁ * r % k) % k = r := by
        have h1 : h₂ * (h₁ * r % k) ≡ h₂ * (h₁ * r) [MOD k] :=
          Nat.ModEq.mul_left h₂ (Nat.mod_modEq (h₁ * r) k)
        have h2 : h₂ * (h₁ * r) = (h₁ * h₂) * r := by ring
        have h3 : (h₁ * h₂) * r ≡ 1 * r [MOD k] := hinv.mul_right r
        have h4 : h₂ * (h₁ * r % k) ≡ r [MOD k] := by
          rw [h2] at h1; simpa using h1.trans h3
        rw [Nat.ModEq, Nat.mod_eq_of_lt hrk] at h4
        exact h4
      rw [hback]
      ring
    rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib]
    have hfirst : (∑ r ∈ Finset.Ico 1 k,
        ((h₂ * (h₁ * r % k) % k : ℕ) : ℚ) / k * (((h₁ * r % k : ℕ) : ℚ) / k)) =
        ∑ t ∈ Finset.Ico 1 k, ((h₂ * t % k : ℕ) : ℚ) / k * ((t : ℚ) / k) :=
      mul_mod_bij hk hc₁ (fun t => ((h₂ * t % k : ℕ) : ℚ) / k * ((t : ℚ) / k))
    rw [hfirst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring

/-! ### Part 3: Dedekind reciprocity via rectangle double-counting -/

private lemma sum_div_eq (h k : ℕ) (hh : 0 < h) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    (∑ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ)) = ((h : ℚ) - 1) * ((k : ℚ) - 1) / 2 := by
  have hsym : ∀ r ∈ Finset.Ico 1 k, h * r / k + h * (k - r) / k = h - 1 := by
    intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrk⟩
    have hndvd : ¬ k ∣ h * r := fun hd => by
      have := hcop.symm.dvd_of_dvd_mul_left hd
      have := Nat.le_of_dvd (by omega) this
      omega
    have hmod_pos : 0 < h * r % k := Nat.pos_of_ne_zero (fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0))
    have hmod_lt : h * r % k < k := Nat.mod_lt _ hk
    have hdm1 := Nat.div_add_mod (h * r) k
    have hdm2 := Nat.div_add_mod (h * (k - r)) k
    have hsum : h * r + h * (k - r) = h * k := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hrk)]
    have hmod_sum : h * r % k + h * (k - r) % k = k := by
      have hmod2_pos : 0 < h * (k - r) % k := Nat.pos_of_ne_zero fun h0 => by
        have hd := hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0)
        have := Nat.le_of_dvd (by omega) hd
        omega
      have hmod2_lt : h * (k - r) % k < k := Nat.mod_lt _ hk
      have hle_h : h * r / k + h * (k - r) / k ≤ h := by
        have h1 : k * (h * r / k + h * (k - r) / k) ≤ k * h := by linarith
        exact Nat.le_of_mul_le_mul_left h1 hk
      have hdvd_k : k ∣ (h * r % k + h * (k - r) % k) := by
        refine ⟨h - (h * r / k + h * (k - r) / k), ?_⟩
        have hcancel : k * (h - (h * r / k + h * (k - r) / k)) + k * (h * r / k + h * (k - r) / k) = k * h := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle_h]
        rw [Nat.mul_add] at hcancel
        linarith [mul_comm h k]
      rcases hdvd_k with ⟨q, hq⟩
      have hq1 : q = 1 := by nlinarith
      subst hq1; linarith
    have hq_eq : k * (h * r / k + h * (k - r) / k + 1) = k * h := by linarith
    have hq_eq' := Nat.eq_of_mul_eq_mul_left hk hq_eq
    omega
  have hrev : (∑ r ∈ Finset.Ico 1 k, ((h * (k - r) / k : ℕ) : ℚ)) =
      ∑ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ) := by
    refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr; rcases Finset.mem_Ico.mp hr with ⟨_, _⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h
      rcases Finset.mem_Ico.mp ha with ⟨_, _⟩; rcases Finset.mem_Ico.mp hb with ⟨_, _⟩; omega
    · intro r hr; rcases Finset.mem_Ico.mp hr with ⟨_, _⟩
      exact ⟨k - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have h2 : 2 * (∑ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ)) =
      ∑ r ∈ Finset.Ico 1 k, (((h - 1 : ℕ) : ℚ)) := by
    calc 2 * (∑ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ))
        = (∑ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ)) +
          (∑ r ∈ Finset.Ico 1 k, ((h * (k - r) / k : ℕ) : ℚ)) := by rw [hrev]; ring
      _ = ∑ r ∈ Finset.Ico 1 k, (((h * r / k + h * (k - r) / k : ℕ) : ℚ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => by push_cast; rfl
      _ = ∑ r ∈ Finset.Ico 1 k, (((h - 1 : ℕ) : ℚ)) :=
            Finset.sum_congr rfl fun r hr => by rw [hsym r hr]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hh, Nat.cast_sub hk] at h2
  push_cast at h2
  linarith

private lemma dedekind_reciprocity (h k : ℕ) (hh : 0 < h) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    12 * (h : ℚ) * (k : ℚ) * (OMA.S_mo_201549_c2.dedekind h k + OMA.S_mo_201549_c2.dedekind k h) =
      (h : ℚ) ^ 2 + (k : ℚ) ^ 2 + 1 - 3 * (h : ℚ) * (k : ℚ) := by
  set S₁ : ℚ := ∑ r ∈ Finset.Ico 1 k, (r : ℚ) * ((h * r / k : ℕ) : ℚ)
  set S₂ : ℚ := ∑ t ∈ Finset.Ico 1 h, (t : ℚ) * ((k * t / h : ℕ) : ℚ)
  set Q₁ : ℚ := ∑ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ) ^ 2
  set L₁ : ℚ := ∑ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ)
  have hL₁ : L₁ = ((h : ℚ) - 1) * ((k : ℚ) - 1) / 2 := sum_div_eq h k hh hk hcop
  -- Identity 1: sum of t over rectangle (Ico 1 k) × (Ico 1 h) gives Q₁ + L₁ + 2 * S₂ = h * (h - 1) * (k - 1)
  have hrect : Q₁ + L₁ + 2 * S₂ = (h : ℚ) * ((h : ℚ) - 1) * ((k : ℚ) - 1) := by
    have hsplit_t : ∀ (r : ℕ), r ∈ Finset.Ico 1 k →
        ∀ (t : ℕ), t ∈ Finset.Ico 1 h →
          (t ≤ h * r / k ↔ ¬ (r ≤ k * t / h)) := by
      intro r hr t ht
      rcases Finset.mem_Ico.mp hr with ⟨hr1, hrk⟩
      rcases Finset.mem_Ico.mp ht with ⟨ht1, hth⟩
      have hne : h * r ≠ k * t := fun heq => by
        have hd : k ∣ h * r := ⟨t, heq⟩
        have hdr : k ∣ r := hcop.symm.dvd_of_dvd_mul_left hd
        have := Nat.le_of_dvd (by omega) hdr
        omega
      rw [Nat.le_div_iff_mul_le hk, Nat.le_div_iff_mul_le hh, mul_comm t k, mul_comm r h]
      omega
    have hsum_rect : (∑ r ∈ Finset.Ico 1 k, ∑ t ∈ Finset.Ico 1 h, (t : ℚ)) =
        ((k : ℚ) - 1) * (((h : ℚ) - 1) * (h : ℚ) / 2) := by
      simp_rw [sum_Ico_id h hh, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk]
      push_cast; rfl
    have hpart : (∑ r ∈ Finset.Ico 1 k, ∑ t ∈ Finset.Ico 1 h, (t : ℚ)) =
        (∑ r ∈ Finset.Ico 1 k, ∑ t ∈ (Finset.Ico 1 h).filter (fun t => t ≤ h * r / k), (t : ℚ)) +
        (∑ t ∈ Finset.Ico 1 h, ∑ r ∈ (Finset.Ico 1 k).filter (fun r => r ≤ k * t / h), (t : ℚ)) := by
      have h1 : ∀ r ∈ Finset.Ico 1 k, (∑ t ∈ Finset.Ico 1 h, (t : ℚ)) =
          (∑ t ∈ (Finset.Ico 1 h).filter (fun t => t ≤ h * r / k), (t : ℚ)) +
          (∑ t ∈ (Finset.Ico 1 h).filter (fun t => r ≤ k * t / h), (t : ℚ)) := by
        intro r hr
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 h) (fun t => t ≤ h * r / k)]
        congr 1
        refine Finset.sum_congr (by
          ext t
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ht, hnot⟩; exact ⟨ht, not_not.mp fun h2 => hnot ((hsplit_t r hr t ht).mpr h2)⟩
          · rintro ⟨ht, hle⟩; exact ⟨ht, fun h1 => (hsplit_t r hr t ht).mp h1 hle⟩) (fun _ _ => rfl)
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    have hpart1 : (∑ r ∈ Finset.Ico 1 k, ∑ t ∈ (Finset.Ico 1 h).filter (fun t => t ≤ h * r / k), (t : ℚ)) =
        (Q₁ + L₁) / 2 := by
      have hinner : ∀ r ∈ Finset.Ico 1 k,
          (∑ t ∈ (Finset.Ico 1 h).filter (fun t => t ≤ h * r / k), (t : ℚ)) =
            (((h * r / k : ℕ) : ℚ) ^ 2 + ((h * r / k : ℕ) : ℚ)) / 2 := by
        intro r hr
        have hlt_h : h * r / k < h := by
          have hrk : r < k := (Finset.mem_Ico.mp hr).2
          rw [Nat.div_lt_iff_lt_mul hk]
          exact Nat.mul_lt_mul_of_pos_left hrk hh
        have hfilt : (Finset.Ico 1 h).filter (fun t => t ≤ h * r / k) = Finset.Ico 1 (h * r / k + 1) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
        rw [hfilt, sum_Ico_id (h * r / k + 1) (Nat.succ_pos _)]
        push_cast; ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, Finset.sum_add_distrib]
    have hpart2 : (∑ t ∈ Finset.Ico 1 h, ∑ r ∈ (Finset.Ico 1 k).filter (fun r => r ≤ k * t / h), (t : ℚ)) = S₂ := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt_k : k * t / h < k := by
        have hth : t < h := (Finset.mem_Ico.mp ht).2
        rw [Nat.div_lt_iff_lt_mul hh]
        exact Nat.mul_lt_mul_of_pos_left hth hk
      have hfilt : (Finset.Ico 1 k).filter (fun r => r ≤ k * t / h) = Finset.Ico 1 (k * t / h + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfilt, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hsub : k * t / h + 1 - 1 = k * t / h := Nat.add_sub_cancel _ 1
      rw [hsub, mul_comm]
    rw [hpart, hpart1, hpart2] at hsum_rect
    linarith
  -- Identity 2: ∑ (h * r % k)^2 = ∑ r^2 gives k^2 * Q₁ - 2 * h * k * S₁ = (1 - h^2) * (k - 1)*k*(2*k - 1) / 6
  have hsq : (k : ℚ) * Q₁ - 2 * (h : ℚ) * S₁ =
      (1 - (h : ℚ) ^ 2) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) / 6 := by
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
    have hbij := mul_mod_bij hk hcop (fun r => (r : ℚ) ^ 2)
    have hexp : ∀ r ∈ Finset.Ico 1 k,
        (((h * r % k : ℕ) : ℚ) ^ 2) =
          (h : ℚ) ^ 2 * (r : ℚ) ^ 2 -
          2 * (h : ℚ) * (k : ℚ) * ((r : ℚ) * ((h * r / k : ℕ) : ℚ)) +
          (k : ℚ) ^ 2 * ((h * r / k : ℕ) : ℚ) ^ 2 := by
      intro r _
      have hdm : ((h * r % k : ℕ) : ℚ) = (h : ℚ) * (r : ℚ) - (k : ℚ) * ((h * r / k : ℕ) : ℚ) := by
        have hnat := Nat.div_add_mod (h * r) k
        have hcast : (k : ℚ) * ((h * r / k : ℕ) : ℚ) + ((h * r % k : ℕ) : ℚ) = (h : ℚ) * (r : ℚ) := by
          exact_mod_cast hnat
        linarith
      rw [hdm]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_Ico_sq k hk] at hbij
    have hmul : (k : ℚ) * ((k : ℚ) * Q₁ - 2 * (h : ℚ) * S₁) =
        (k : ℚ) * ((1 - (h : ℚ) ^ 2) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) / 6) := by
      linarith
    exact mul_left_cancel₀ hk_ne hmul
  -- Combine hrect, hsq, hL₁, and dedekind_12_formula for (h, k) and (k, h)!
  have hd1 := dedekind_12_formula h k hk
  have hd2 := dedekind_12_formula k h hh
  have h1 : 12 * (h : ℚ) * (k : ℚ) * OMA.S_mo_201549_c2.dedekind h k =
      (h : ℚ) * (12 * (k : ℚ) * OMA.S_mo_201549_c2.dedekind h k) := by ring
  have h2 : 12 * (h : ℚ) * (k : ℚ) * OMA.S_mo_201549_c2.dedekind k h =
      (k : ℚ) * (12 * (h : ℚ) * OMA.S_mo_201549_c2.dedekind k h) := by ring
  have hcomb : 6 * (k : ℚ) * (Q₁ + L₁ + 2 * S₂) =
      6 * (k : ℚ) * ((h : ℚ) * ((h : ℚ) - 1) * ((k : ℚ) - 1)) := congrArg (6 * (k : ℚ) * ·) hrect
  have hsq6 : 6 * ((k : ℚ) * Q₁ - 2 * (h : ℚ) * S₁) =
      (1 - (h : ℚ) ^ 2) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) := by linarith
  have h12S : 12 * (h : ℚ) * S₁ + 12 * (k : ℚ) * S₂ =
      6 * (k : ℚ) * ((h : ℚ) * ((h : ℚ) - 1) * ((k : ℚ) - 1)) -
      6 * (k : ℚ) * L₁ - (1 - (h : ℚ) ^ 2) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) := by
    linarith
  rw [mul_add, h1, h2, hd1, hd2]
  change (h : ℚ) * (2 * (h : ℚ) * ((k : ℚ) - 1) * (2 * (k : ℚ) - 1) - 12 * S₁ - 3 * (k : ℚ) * ((k : ℚ) - 1)) +
    (k : ℚ) * (2 * (k : ℚ) * ((h : ℚ) - 1) * (2 * (h : ℚ) - 1) - 12 * S₂ - 3 * (h : ℚ) * ((h : ℚ) - 1)) = _
  rw [hL₁] at h12S
  linarith

/-! ### Part 4: Necessary congruence (Jabuka–Robins–Wang) and complete prime characterization -/

private lemma mod_k_congruence (k h : ℕ) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    ∃ z : ℤ, 12 * (k : ℚ) * OMA.S_mo_201549_c2.dedekind h k = (z : ℚ) ∧
      (k : ℤ) ∣ ((h : ℤ) * z - ((h : ℤ) ^ 2 + 1)) := by
  by_cases hh0 : h = 0
  · subst hh0
    have hk1 : k = 1 := by simpa using hcop
    subst hk1
    exact ⟨0, by simp [OMA.S_mo_201549_c2.dedekind], one_dvd _⟩
  · have hh : 0 < h := Nat.pos_of_ne_zero hh0
    obtain ⟨z, hz⟩ := twelve_mul_dedekind_isInt h k hk
    obtain ⟨w, hw⟩ := twelve_mul_dedekind_isInt k h hh
    refine ⟨z, hz, ?_⟩
    have hrec := dedekind_reciprocity h k hh hk hcop
    have hrecQ : (h : ℚ) * (z : ℚ) + (k : ℚ) * (w : ℚ) =
        (h : ℚ) ^ 2 + (k : ℚ) ^ 2 + 1 - 3 * (h : ℚ) * (k : ℚ) := by
      have h1 : 12 * (h : ℚ) * (k : ℚ) * (OMA.S_mo_201549_c2.dedekind h k + OMA.S_mo_201549_c2.dedekind k h) =
          (h : ℚ) * (12 * (k : ℚ) * OMA.S_mo_201549_c2.dedekind h k) +
          (k : ℚ) * (12 * (h : ℚ) * OMA.S_mo_201549_c2.dedekind k h) := by ring
      rw [h1, hz, hw] at hrec
      exact hrec
    have hrecZ : (h : ℤ) * z + (k : ℤ) * w =
        (h : ℤ) ^ 2 + (k : ℤ) ^ 2 + 1 - 3 * (h : ℤ) * (k : ℤ) := by
      exact_mod_cast hrecQ
    refine ⟨(k : ℤ) - 3 * (h : ℤ) - w, ?_⟩
    linarith

private lemma necessary_congruence (k h₁ h₂ : ℕ) (hk : 0 < k)
    (hc₁ : Nat.Coprime h₁ k) (hc₂ : Nat.Coprime h₂ k)
    (hint : ∃ m : ℤ, OMA.S_mo_201549_c2.dedekind h₁ k - OMA.S_mo_201549_c2.dedekind h₂ k = (m : ℚ)) :
    (k : ℤ) ∣ ((h₁ : ℤ) - (h₂ : ℤ)) * ((h₁ : ℤ) * (h₂ : ℤ) - 1) := by
  rcases hint with ⟨m, hm⟩
  obtain ⟨z₁, hz₁, hdvd₁⟩ := mod_k_congruence k h₁ hk hc₁
  obtain ⟨z₂, hz₂, hdvd₂⟩ := mod_k_congruence k h₂ hk hc₂
  have hdiffQ : (z₁ : ℚ) - (z₂ : ℚ) = 12 * (k : ℚ) * (m : ℚ) := by
    have := congrArg (12 * (k : ℚ) * ·) hm
    linarith
  have hdiffZ : z₁ - z₂ = 12 * (k : ℤ) * m := by exact_mod_cast hdiffQ
  have hdvd_diff : (k : ℤ) ∣ (z₁ - z₂) := ⟨12 * m, by linarith⟩
  have hcomb : ((h₁ : ℤ) - (h₂ : ℤ)) * ((h₁ : ℤ) * (h₂ : ℤ) - 1) =
      (h₁ : ℤ) * (h₂ : ℤ) * (z₁ - z₂) -
      (h₂ : ℤ) * ((h₁ : ℤ) * z₁ - ((h₁ : ℤ) ^ 2 + 1)) +
      (h₁ : ℤ) * ((h₂ : ℤ) * z₂ - ((h₂ : ℤ) ^ 2 + 1)) := by ring
  rw [hcomb]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hdvd_diff _) (dvd_mul_of_dvd_right hdvd₁ _))
    (dvd_mul_of_dvd_right hdvd₂ _)

private lemma prime_iff (p : ℕ) (hp : Nat.Prime p)
    (h₁ : ℕ) (hh₁ : h₁ ∈ Finset.Ico 1 p) (h₂ : ℕ) (hh₂ : h₂ ∈ Finset.Ico 1 p) :
    OMA.S_mo_201549_c2.dedekind h₁ p = OMA.S_mo_201549_c2.dedekind h₂ p ↔
      (h₁ ≡ h₂ [MOD p] ∨ h₁ * h₂ ≡ 1 [MOD p]) := by
  rcases Finset.mem_Ico.mp hh₁ with ⟨h1_ge, h1_lt⟩
  rcases Finset.mem_Ico.mp hh₂ with ⟨h2_ge, h2_lt⟩
  have hc₁ : Nat.Coprime h₁ p := (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega).symm
  have hc₂ : Nat.Coprime h₂ p := (hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega).symm
  constructor
  · intro heq
    have hdvd := necessary_congruence p h₁ h₂ hp.pos hc₁ hc₂ ⟨0, by simp [heq]⟩
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpZ.dvd_or_dvd hdvd with h1 | h2
    · left
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa using h1.neg_right))
    · right
      have h2' : (p : ℤ) ∣ ((1 : ℕ) : ℤ) - ((h₁ * h₂ : ℕ) : ℤ) := by
        push_cast; simpa [neg_sub] using h2.neg_right
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h2')
  · exact dedekind_sufficient p h₁ h₂ hp.pos hc₁ hc₂

private theorem main_proof : type_of% @OMA.S_mo_201549_c2.main :=
  ⟨fun h k hh hk hcop => dedekind_reciprocity h k hh hk hcop,
   fun k h₁ h₂ hk hc₁ hc₂ hrel => dedekind_sufficient k h₁ h₂ hk hc₁ hc₂ hrel,
   fun k h₁ h₂ hk hc₁ hc₂ hint => necessary_congruence k h₁ h₂ hk hc₁ hc₂ hint,
   fun p hp h₁ hh₁ h₂ hh₂ => prime_iff p hp h₁ hh₁ h₂ hh₂⟩

end OMA.P_mo_201549_c2

theorem OMA.solution : type_of% @OMA.S_mo_201549_c2.main :=
  @OMA.P_mo_201549_c2.main_proof
