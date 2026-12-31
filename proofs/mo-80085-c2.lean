import OMAStatements.S_mo_80085_c2

namespace OMA.P_mo_80085_c2

open OMA.S_mo_80085_c2

/-- `L k = (4^k - 1) / 3`, the largest number below `4^k` with base 4 digits 0 and 1. -/
def L : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * L k + 1

/-- The numbers below `4^k` whose base 4 digits are all 0 or 1. -/
def A : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (A k).image (fun a => 4 * a) ∪ (A k).image (fun a => 4 * a + 1)

theorem L_pow (k : ℕ) : 3 * L k + 1 = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [L, pow_succ]; omega

theorem mem_succ {k x : ℕ} : x ∈ A (k + 1) ↔ ∃ a ∈ A k, x = 4 * a ∨ x = 4 * a + 1 := by
  simp only [A, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha, Or.inl rfl⟩
    · exact ⟨a, ha, Or.inr rfl⟩
  · rintro ⟨a, ha, rfl | rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

theorem A_le (k : ℕ) : ∀ x ∈ A k, x ≤ L k := by
  induction k with
  | zero => intro x hx; simp [A] at hx; omega
  | succ k ih =>
    intro x hx
    obtain ⟨a, ha, h⟩ := mem_succ.1 hx
    have := ih a ha
    simp only [L]
    omega

theorem A_free (k : ℕ) : ∀ a ∈ A k, ∀ b ∈ A k, ∀ c ∈ A k, a + c = 2 * b → a = c := by
  induction k with
  | zero => intro a ha b hb c hc _; simp [A] at ha hc; omega
  | succ k ih =>
    intro a ha b hb c hc h
    obtain ⟨a', ha', h1⟩ := mem_succ.1 ha
    obtain ⟨b', hb', h2⟩ := mem_succ.1 hb
    obtain ⟨c', hc', h3⟩ := mem_succ.1 hc
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
      (have := ih a' ha' b' hb' c' hc' (by omega); omega)

theorem A_cover (k : ℕ) : ∀ y : ℤ, -(L k : ℤ) ≤ y → y ≤ 2 * (L k : ℤ) →
    ∃ u ∈ A k, ∃ v ∈ A k, y = 2 * (v : ℤ) - (u : ℤ) := by
  induction k with
  | zero =>
    intro y h1 h2
    simp only [L] at h1 h2
    exact ⟨0, by simp [A], 0, by simp [A], by push_cast at h1 h2 ⊢; omega⟩
  | succ k ih =>
    intro y h1 h2
    simp only [L] at h1 h2
    push_cast at h1 h2
    obtain ⟨u, hu, v, hv, hz⟩ := ih ((y + 1) / 4) (by omega) (by omega)
    have hm : (y + 1) % 4 = 0 ∨ (y + 1) % 4 = 1 ∨ (y + 1) % 4 = 2 ∨ (y + 1) % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm
    · exact ⟨4 * u + 1, mem_succ.2 ⟨u, hu, Or.inr rfl⟩, 4 * v, mem_succ.2 ⟨v, hv, Or.inl rfl⟩,
        by push_cast; omega⟩
    · exact ⟨4 * u, mem_succ.2 ⟨u, hu, Or.inl rfl⟩, 4 * v, mem_succ.2 ⟨v, hv, Or.inl rfl⟩,
        by push_cast; omega⟩
    · exact ⟨4 * u + 1, mem_succ.2 ⟨u, hu, Or.inr rfl⟩, 4 * v + 1,
        mem_succ.2 ⟨v, hv, Or.inr rfl⟩, by push_cast; omega⟩
    · exact ⟨4 * u, mem_succ.2 ⟨u, hu, Or.inl rfl⟩, 4 * v + 1, mem_succ.2 ⟨v, hv, Or.inr rfl⟩,
        by push_cast; omega⟩

theorem A_card (k : ℕ) : (A k).card ≤ 2 ^ k := by
  induction k with
  | zero => simp [A]
  | succ k ih =>
    have h1 := Finset.card_union_le ((A k).image (fun a => 4 * a))
      ((A k).image (fun a => 4 * a + 1))
    have h2 := Finset.card_image_le (s := A k) (f := fun a => 4 * a)
    have h3 := Finset.card_image_le (s := A k) (f := fun a => 4 * a + 1)
    simp only [A, pow_succ]
    omega

/-- Two translates of `A k`. -/
def T (k t x0 : ℕ) : Finset ℕ :=
  (A k).image (fun a => a + x0) ∪ (A k).image (fun a => a + (x0 + t))

theorem mem_T {k t x0 x : ℕ} :
    x ∈ T k t x0 ↔ ∃ a ∈ A k, x = a + x0 ∨ x = a + (x0 + t) := by
  simp only [T, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, ha, Or.inl rfl⟩
    · exact ⟨a, ha, Or.inr rfl⟩
  · rintro ⟨a, ha, rfl | rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

theorem T_card (k t x0 : ℕ) : (T k t x0).card ≤ 2 ^ (k + 1) := by
  have h1 := Finset.card_union_le ((A k).image (fun a => a + x0))
    ((A k).image (fun a => a + (x0 + t)))
  have h2 := Finset.card_image_le (s := A k) (f := fun a => a + x0)
  have h3 := Finset.card_image_le (s := A k) (f := fun a => a + (x0 + t))
  have h4 := A_card k
  simp only [T, pow_succ]
  omega

theorem T_free (k t x0 : ℕ) (ht : 2 * L k + 1 ≤ t) : IsAPFree (T k t x0) := by
  intro a ha b hb c hc hab hbc h
  obtain ⟨a', ha', h1⟩ := mem_T.1 ha
  obtain ⟨b', hb', h2⟩ := mem_T.1 hb
  obtain ⟨c', hc', h3⟩ := mem_T.1 hc
  have la := A_le k a' ha'
  have lb := A_le k b' hb'
  have lc := A_le k c' hc'
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    (have := A_free k a' ha' b' hb' c' hc' (by omega); omega)

theorem T_sub (k t x0 N : ℕ) (h0 : 1 ≤ x0) (hN : x0 + t + L k ≤ N) :
    T k t x0 ⊆ Finset.Icc 1 N := by
  intro x hx
  obtain ⟨a, ha, h⟩ := mem_T.1 hx
  have := A_le k a ha
  rw [Finset.mem_Icc]
  omega

theorem T_cover (k t x0 N : ℕ) (ht : t ≤ 3 * L k + 1) (h1 : x0 ≤ t + L k + 1)
    (h2 : N ≤ x0 + 2 * t + 2 * L k) (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ N) :
    ∃ p ∈ T k t x0, ∃ q ∈ T k t x0, x + p = 2 * q := by
  by_cases c1 : (x : ℤ) - x0 ≤ -(t : ℤ) + 2 * (L k : ℤ)
  · obtain ⟨u, hu, v, hv, e⟩ := A_cover k ((x : ℤ) - x0 + t) (by omega) (by omega)
    exact ⟨u + (x0 + t), mem_T.2 ⟨u, hu, Or.inr rfl⟩, v + x0, mem_T.2 ⟨v, hv, Or.inl rfl⟩,
      by omega⟩
  by_cases c2 : (x : ℤ) - x0 ≤ 2 * (L k : ℤ)
  · obtain ⟨u, hu, v, hv, e⟩ := A_cover k ((x : ℤ) - x0) (by omega) (by omega)
    exact ⟨u + x0, mem_T.2 ⟨u, hu, Or.inl rfl⟩, v + x0, mem_T.2 ⟨v, hv, Or.inl rfl⟩, by omega⟩
  by_cases c3 : (x : ℤ) - x0 ≤ (t : ℤ) + 2 * (L k : ℤ)
  · obtain ⟨u, hu, v, hv, e⟩ := A_cover k ((x : ℤ) - x0 - t) (by omega) (by omega)
    exact ⟨u + (x0 + t), mem_T.2 ⟨u, hu, Or.inr rfl⟩, v + (x0 + t),
      mem_T.2 ⟨v, hv, Or.inr rfl⟩, by omega⟩
  · obtain ⟨u, hu, v, hv, e⟩ := A_cover k ((x : ℤ) - x0 - 2 * t) (by omega) (by omega)
    exact ⟨u + x0, mem_T.2 ⟨u, hu, Or.inl rfl⟩, v + (x0 + t), mem_T.2 ⟨v, hv, Or.inr rfl⟩,
      by omega⟩

theorem maximal_of_cover (N : ℕ) (S : Finset ℕ) (hsub : S ⊆ Finset.Icc 1 N) (hfree : IsAPFree S)
    (hcov : ∀ x, 1 ≤ x → x ≤ N → ∃ p ∈ S, ∃ q ∈ S, x + p = 2 * q) : IsMaximalAPFree N S := by
  refine ⟨hsub, hfree, ?_⟩
  intro x hx hxS hins
  rw [Finset.mem_Icc] at hx
  obtain ⟨p, hp, q, hq, e⟩ := hcov x hx.1 hx.2
  have hxq : x ≠ q := fun h => hxS (h ▸ hq)
  rcases lt_or_gt_of_ne hxq with hlt | hgt
  · exact hins x (Finset.mem_insert_self _ _) q (Finset.mem_insert_of_mem hq) p
      (Finset.mem_insert_of_mem hp) hlt (by omega) e
  · exact hins p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) x
      (Finset.mem_insert_self _ _) (by omega) hgt (by omega)

theorem params (N : ℕ) (hN : 2 ≤ N) : ∃ k t x0 : ℕ, 2 * L k + 1 ≤ t ∧ t ≤ 3 * L k + 1 ∧
    1 ≤ x0 ∧ x0 + t + L k ≤ N ∧ x0 ≤ t + L k + 1 ∧ N ≤ x0 + 2 * t + 2 * L k ∧
    4 ^ k ≤ N - 1 := by
  have hq : 4 ^ Nat.log 4 (N - 1) ≤ N - 1 := Nat.pow_log_le_self 4 (by omega)
  have hq2 : N - 1 < 4 ^ (Nat.log 4 (N - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [pow_succ] at hq2
  have hL := L_pow (Nat.log 4 (N - 1))
  generalize Nat.log 4 (N - 1) = k at hq hq2 hL
  generalize hQ : 4 ^ k = Q at hq hq2 hL
  by_cases hc : N - 1 ≤ 3 * Q
  · exact ⟨k, 2 * L k + 1, max 1 (N - 2 * (3 * L k + 1)), by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  · exact ⟨k, 3 * L k + 1, max 1 (N - 2 * (4 * L k + 1)), by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩

theorem exists_small (N : ℕ) (hN : 1 ≤ N) :
    ∃ S : Finset ℕ, IsMaximalAPFree N S ∧ (S.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  rcases Nat.lt_or_ge N 2 with h | h
  · have h1 : N = 1 := by omega
    subst h1
    refine ⟨{1}, ⟨by simp, ?_, ?_⟩, by simp⟩
    · intro a ha b hb c hc hab hbc _
      rw [Finset.mem_singleton] at ha hb
      omega
    · intro x hx hxS
      rw [Finset.mem_Icc] at hx
      rw [Finset.mem_singleton] at hxS
      omega
  · obtain ⟨k, t, x0, h1, h2, h3, h4, h5, h6, h7⟩ := params N h
    refine ⟨T k t x0, maximal_of_cover N _ (T_sub k t x0 N h3 h4) (T_free k t x0 h1)
      (T_cover k t x0 N h2 h5 h6), ?_⟩
    have hc := T_card k t x0
    have hc' : ((T k t x0).card : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have : ((T k t x0).card : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hc
      rw [pow_succ] at this
      push_cast at this
      linarith
    have h4k : ((4 : ℝ) ^ k) ≤ (N : ℝ) := by
      have : (4 ^ k : ℕ) ≤ N := by omega
      exact_mod_cast this
    have hs : (2 : ℝ) ^ k ≤ Real.sqrt (N : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
      exact h4k
    linarith

theorem lower (N : ℕ) (S : Finset ℕ) (h : IsMaximalAPFree N S) : N ≤ 2 * S.card ^ 2 := by
  obtain ⟨hsub, hfree, hmax⟩ := h
  have hcov : Finset.Icc 1 N ⊆ (S ×ˢ S).image (fun p => 2 * p.2 - p.1) ∪
      (S ×ˢ S).image (fun p => (p.1 + p.2) / 2) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨(x, x), Finset.mem_product.2 ⟨hxS, hxS⟩, by simp; omega⟩
    · have hnot := hmax x hx hxS
      unfold IsAPFree at hnot
      push Not at hnot
      obtain ⟨a, ha, b, hb, c, hc, hab, hbc, e⟩ := hnot
      rw [Finset.mem_insert] at ha hb hc
      by_cases hax : a = x
      · have hb' : b ∈ S := by rcases hb with hb | hb; · omega
                               · exact hb
        have hc' : c ∈ S := by rcases hc with hc | hc; · omega
                               · exact hc
        exact Or.inl ⟨(c, b), Finset.mem_product.2 ⟨hc', hb'⟩, by simp; omega⟩
      · have ha' : a ∈ S := by rcases ha with ha | ha; · exact absurd ha hax
                               · exact ha
        by_cases hbx : b = x
        · have hc' : c ∈ S := by rcases hc with hc | hc; · omega
                                 · exact hc
          exact Or.inr ⟨(a, c), Finset.mem_product.2 ⟨ha', hc'⟩, by simp; omega⟩
        · have hb' : b ∈ S := by rcases hb with hb | hb; · exact absurd hb hbx
                                 · exact hb
          by_cases hcx : c = x
          · exact Or.inl ⟨(a, b), Finset.mem_product.2 ⟨ha', hb'⟩, by simp; omega⟩
          · have hc' : c ∈ S := by rcases hc with hc | hc; · exact absurd hc hcx
                                   · exact hc
            exact absurd e (hfree a ha' b hb' c hc' hab hbc)
  have h1 := Finset.card_le_card hcov
  have h2 := Finset.card_union_le ((S ×ˢ S).image (fun p => 2 * p.2 - p.1))
    ((S ×ˢ S).image (fun p => (p.1 + p.2) / 2))
  have h3 := Finset.card_image_le (s := S ×ˢ S) (f := fun p : ℕ × ℕ => 2 * p.2 - p.1)
  have h4 := Finset.card_image_le (s := S ×ˢ S) (f := fun p : ℕ × ℕ => (p.1 + p.2) / 2)
  rw [Finset.card_product] at h3 h4
  rw [Nat.card_Icc] at h1
  have : S.card ^ 2 = S.card * S.card := sq _
  omega

theorem main : ∀ N : ℕ, 1 ≤ N →
    Real.sqrt ((N : ℝ) / 2) ≤ (s N : ℝ) ∧ (s N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  intro N hN
  obtain ⟨S0, hS0, hcard⟩ := exists_small N hN
  have hne : {k : ℕ | ∃ S : Finset ℕ, IsMaximalAPFree N S ∧ S.card = k}.Nonempty :=
    ⟨S0.card, S0, hS0, rfl⟩
  constructor
  · obtain ⟨S, hS, hk⟩ := Nat.sInf_mem hne
    have hl := lower N S hS
    rw [hk] at hl
    have hl' : (N : ℝ) ≤ 2 * (s N : ℝ) ^ 2 := by
      have : (N : ℕ) ≤ 2 * (s N) ^ 2 := hl
      exact_mod_cast this
    rw [Real.sqrt_le_left (by positivity)]
    linarith
  · have hle : s N ≤ S0.card := Nat.sInf_le ⟨S0, hS0, rfl⟩
    have : (s N : ℝ) ≤ (S0.card : ℝ) := by exact_mod_cast hle
    linarith

end OMA.P_mo_80085_c2

theorem OMA.solution : type_of% @OMA.S_mo_80085_c2.main := OMA.P_mo_80085_c2.main
