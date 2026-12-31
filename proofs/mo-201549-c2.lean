import OMAStatements.S_mo_201549_c2

section

open OMA.S_mo_201549_c2

lemma dk_cast_mod (a b : ℕ) : ((a % b : ℕ) : ℚ) = a - b * (a / b : ℕ) :=
  eq_sub_of_add_eq <| mod_cast Nat.mod_add_div a b

lemma dk_sums (k : ℕ) (hk : 1 ≤ k) :
    (∑ r ∈ Finset.Ico 1 k, (r : ℚ)) = (k - 1) * k / 2 ∧
    (∑ r ∈ Finset.Ico 1 k, (r : ℚ) ^ 2) = (k - 1) * k * (2 * k - 1) / 6 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    simp only [Finset.sum_Ico_succ_top hn, ih]
    push_cast; constructor <;> ring

lemma dk_eq_mod (h k : ℕ) :
    dedekind h k = ∑ r ∈ Finset.Ico 1 k, (r : ℚ) / k * ((h * r % k : ℕ) / k - 1 / 2) :=
  Finset.sum_congr rfl fun r _ => by
    rw [← Int.fract_div_natCast_eq_div_natCast_mod, Nat.cast_mul]; rfl

lemma dk_formula (h k : ℕ) (hk : 0 < k) :
    12 * (k : ℚ) * dedekind h k = 2 * h * (k - 1) * (2 * k - 1) -
      12 * (∑ r ∈ Finset.Ico 1 k, (r : ℚ) * (h * r / k : ℕ)) - 3 * k * (k - 1) := by
  have : (k : ℚ) ≠ 0 := by positivity
  have e : ∀ r ∈ Finset.Ico 1 k, 12 * (k : ℚ) * (r / k * ((h * r % k : ℕ) / k - 1 / 2)) =
      12 * h / k * r ^ 2 - 12 * (r * (h * r / k : ℕ)) - 6 * r := fun r _ => by
    rw [dk_cast_mod, Nat.cast_mul]; field_simp; ring
  rw [dk_eq_mod, Finset.mul_sum, Finset.sum_congr rfl e]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, dk_sums k hk]
  field_simp; ring

lemma dk_bij {h k : ℕ} (hk : 0 < k) (hcop : Nat.Coprime h k) (f : ℕ → ℚ) :
    ∑ r ∈ Finset.Ico 1 k, f (h * r % k) = ∑ r ∈ Finset.Ico 1 k, f r := by
  have hm : Set.MapsTo (fun r => h * r % k) (Finset.Ico 1 k) (Finset.Ico 1 k) := fun r hr => by
    obtain ⟨hr1, hrk⟩ := Finset.mem_Ico.mp hr
    refine Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => ?_, Nat.mod_lt _ hk⟩
    have := Nat.le_of_dvd hr1 (hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))
    omega
  have hi : Set.InjOn (fun r => h * r % k) (Finset.Ico 1 k) := fun a ha b hb e => by
    have := Nat.ModEq.cancel_left_of_coprime hcop.symm e
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_Ico.mp ha).2, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hb).2] at this
  exact Finset.sum_nbij _ hm hi (Finset.surjOn_of_injOn_of_card_le _ hm hi le_rfl) fun _ _ => rfl

lemma dk_sufficient (k h₁ h₂ : ℕ) (hk : 0 < k) (hc₁ : Nat.Coprime h₁ k) (_ : Nat.Coprime h₂ k)
    (hrel : h₁ ≡ h₂ [MOD k] ∨ h₁ * h₂ ≡ 1 [MOD k]) : dedekind h₁ k = dedekind h₂ k := by
  simp only [dk_eq_mod]
  rcases hrel with hm | hi
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [show h₁ * r % k = h₂ * r % k from hm.mul_right r]
  · simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    refine (Finset.sum_congr rfl fun r hr => ?_).trans
      (dk_bij hk hc₁ fun t => (t : ℚ) / k * ((h₂ * t % k : ℕ) / k))
    have e : h₂ * (h₁ * r) % k = 1 * r % k := by rw [← mul_assoc, mul_comm h₂]; exact hi.mul_right r
    rw [Nat.mul_mod_mod, e, one_mul, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hr).2, mul_comm]

lemma dk_squares (h k : ℕ) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    6 * ((k : ℚ) * ∑ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ) ^ 2 -
      2 * h * ∑ r ∈ Finset.Ico 1 k, (r : ℚ) * (h * r / k : ℕ)) =
      (1 - (h : ℚ) ^ 2) * (k - 1) * (2 * k - 1) := by
  have e := dk_bij hk hcop fun r => (r : ℚ) ^ 2
  have : ∀ r ∈ Finset.Ico 1 k, ((h * r % k : ℕ) : ℚ) ^ 2 =
      h ^ 2 * r ^ 2 - 2 * h * k * (r * (h * r / k : ℕ)) + k ^ 2 * (h * r / k : ℕ) ^ 2 := fun r _ => by
    rw [dk_cast_mod, Nat.cast_mul]; ring
  simp only [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    dk_sums k hk] at e
  refine mul_left_cancel₀ (show (k : ℚ) ≠ 0 by positivity) ?_
  linear_combination 6 * e

lemma dk_floor_sum (h k : ℕ) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    ∑ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ) = ((h : ℚ) - 1) * (k - 1) / 2 := by
  have e := dk_bij hk hcop fun r => (r : ℚ)
  simp only [dk_cast_mod, Nat.cast_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, dk_sums k hk] at e
  refine mul_left_cancel₀ (show (k : ℚ) ≠ 0 by positivity) ?_
  linear_combination -e

lemma dk_reciprocity (h k : ℕ) (hh : 0 < h) (hk : 0 < k) (hcop : Nat.Coprime h k) :
    12 * (h : ℚ) * k * (dedekind h k + dedekind k h) = h ^ 2 + k ^ 2 + 1 - 3 * h * k := by
  have key : ∀ r ∈ Finset.Ico 1 k, ((h * r / k : ℕ) : ℚ) ^ 2 + (h * r / k : ℕ) +
      2 * ∑ t ∈ Finset.Ico 1 h, (if r ≤ k * t / h then (t : ℚ) else 0) = h * (h - 1) := fun r hr => by
    obtain ⟨hr1, hrk⟩ := Finset.mem_Ico.mp hr
    have hlt : h * r / k < h := (Nat.div_lt_iff_lt_mul hk).2 (Nat.mul_lt_mul_of_pos_left hrk hh)
    have e : ∀ t, r ≤ k * t / h ↔ h * r / k + 1 ≤ t := fun t => by
      have : h * r ≠ k * t := fun e => by
        have := Nat.le_of_dvd hr1 (hcop.symm.dvd_of_dvd_mul_left ⟨t, e⟩)
        omega
      rw [Nat.le_div_iff_mul_le hh, Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hk, mul_comm r, mul_comm t]
      omega
    have s := Finset.sum_Ico_consecutive (fun t => (t : ℚ)) (Nat.le_add_left 1 (h * r / k)) hlt
    rw [(dk_sums _ (Nat.le_add_left 1 _)).1, (dk_sums h hh).1] at s
    simp only [e, ← Finset.sum_filter, Finset.Ico_filter_le, max_eq_right (Nat.le_add_left 1 (h * r / k))]
    push_cast at s
    linear_combination 2 * s
  have inner : ∀ t ∈ Finset.Ico 1 h, ∑ r ∈ Finset.Ico 1 k, (if r ≤ k * t / h then (t : ℚ) else 0) =
      t * (k * t / h : ℕ) := fun t ht => by
    have : k * t / h < k :=
      (Nat.div_lt_iff_lt_mul hh).2 (Nat.mul_lt_mul_of_pos_left (Finset.mem_Ico.mp ht).2 hk)
    rw [← Finset.sum_filter,
      show (Finset.Ico 1 k).filter (fun r => r ≤ k * t / h) = Finset.Ico 1 (k * t / h + 1) by ext; simp; omega]
    simp [mul_comm]
  have hrect := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    Finset.sum_congr rfl inner, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_pred hk] at hrect
  linear_combination (h : ℚ) * dk_formula h k hk + k * dk_formula k h hh + dk_squares h k hk hcop -
    6 * k * hrect + 6 * k * dk_floor_sum h k hk hcop

lemma dk_necessary (k h₁ h₂ : ℕ) (hk : 0 < k) (hc₁ : Nat.Coprime h₁ k) (hc₂ : Nat.Coprime h₂ k)
    (hint : ∃ m : ℤ, dedekind h₁ k - dedekind h₂ k = (m : ℚ)) :
    (k : ℤ) ∣ ((h₁ : ℤ) - h₂) * (h₁ * h₂ - 1) := by
  have main : ∀ h, Nat.Coprime h k →
      ∃ z : ℤ, 12 * (k : ℚ) * dedekind h k = z ∧ (k : ℤ) ∣ h * z - (h ^ 2 + 1) := fun h hc => by
    refine ⟨2 * h * (k - 1) * (2 * k - 1) - 12 * (∑ r ∈ Finset.Ico 1 k, r * (h * r / k) : ℕ) -
      3 * k * (k - 1), by simp [dk_formula h k hk, -Int.natCast_ediv],
      (h ^ 2 + 1) * (2 * k - 3) - 6 * (∑ r ∈ Finset.Ico 1 k, (h * r / k) ^ 2 : ℕ) - 3 * h * (k - 1), ?_⟩
    rw [← @Int.cast_inj ℚ]; push_cast [-Int.natCast_ediv]; linear_combination dk_squares h k hk hc
  obtain ⟨m, hm⟩ := hint
  obtain ⟨z₁, hz₁, hd₁⟩ := main h₁ hc₁
  obtain ⟨z₂, hz₂, hd₂⟩ := main h₂ hc₂
  have hd : (k : ℤ) ∣ z₁ - z₂ := ⟨12 * m, by
    rw [← @Int.cast_inj ℚ]; push_cast; linear_combination 12 * (k : ℚ) * hm - hz₁ + hz₂⟩
  refine (((hd.mul_left (h₁ * h₂ : ℤ)).sub (hd₁.mul_left h₂)).add (hd₂.mul_left h₁)).trans (dvd_of_eq ?_)
  ring

lemma dk_prime (p : ℕ) (hp : Nat.Prime p) (h₁ : ℕ) (hh₁ : h₁ ∈ Finset.Ico 1 p)
    (h₂ : ℕ) (hh₂ : h₂ ∈ Finset.Ico 1 p) :
    dedekind h₁ p = dedekind h₂ p ↔ (h₁ ≡ h₂ [MOD p] ∨ h₁ * h₂ ≡ 1 [MOD p]) := by
  have hc : ∀ h ∈ Finset.Ico 1 p, Nat.Coprime h p := fun h hh => by
    rw [Finset.mem_Ico] at hh
    exact (Nat.coprime_of_lt_prime (by omega) hh.2 hp).symm
  refine ⟨fun heq => ?_, dk_sufficient p h₁ h₂ hp.pos (hc _ hh₁) (hc _ hh₂)⟩
  simp only [Nat.modEq_iff_dvd]
  push_cast
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd (dk_necessary p h₁ h₂ hp.pos (hc _ hh₁) (hc _ hh₂)
    ⟨0, by simp [heq]⟩)).imp dvd_sub_comm.mp dvd_sub_comm.mp

end

theorem OMA.solution : type_of% @OMA.S_mo_201549_c2.main :=
  ⟨dk_reciprocity, dk_sufficient, dk_necessary, dk_prime⟩
