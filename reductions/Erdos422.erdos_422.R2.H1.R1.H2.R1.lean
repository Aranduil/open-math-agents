import OMAReductions.R_Erdos422_erdos_422_R2_H1_R1

-- Reduction Erdos422.erdos_422.R2.H1.R1.H2.R1 of step Erdos422.erdos_422.R2.H1.R1.H2
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R2.H1.R1.H2 via the minimal-counterexample
backward descent on Hofstadter's Q-sequence.

At a least counterexample n > 50 to `f(n - 1) + f(n - 2) + 14 <= 2 * n` (under the
prefix lower bound `f i >= 8` for `12 <= i < n`), set
  b = n - f(n - 2),  s = f(n - 3),  j = n - 1 - s,
  u = n - 3 - f(n - 4),  v = n - 3 - f(n - 5).
Expanding the recurrence at n - 1, n - 2, n - 3 and applying minimality at
j + 1 = n - s forces:
  (1) `f(u + 1) >= 11`, hence `u >= 12` and `f(u) >= 8`, so `s >= 9`;
  (2) when `b = 2`: `f(n - 2) = n - 2` (a fixed point >= 49) with `f(n - 5) + 3 >= n - 5`;
  (3) when `b >= 3`: `s in {9, 10}`, `n - 5 in {j + 5, j + 6}`, and combined defect
      `(j - f j) + ((n - 5) - f(n - 5)) <= 1`.

Thus every counterexample requires one of two exceptional fixed-point / near-fixed-point
configurations, isolated cleanly as H1 and H2:

H1 (Fixed-point lag-3 defect bound): any fixed point `k >= 49` (`f k = k`) below `n`
satisfies `f(k - 3) + 4 <= k - 3` (vacuously true on classical Q up to 10^7 since no
k >= 3 is a fixed point).

H2 (Distance-5/6 combined-defect bound): any pair `39 <= j < k < n` with `k - j in {5, 6}`
satisfies `f j + f k + 2 <= j + k` (on classical Q the combined defect is ~j + k >> 2).

Together H1 and H2 eliminate every counterexample and imply
OMA.R_Erdos422_erdos_422_R2_H1_R1.H2 unconditionally.
-/

namespace OMA.R_Erdos422_erdos_422_R2_H1_R1_H2_R1

/-- Fixed-point lag-3 defect bound: any fixed point `k >= 49` below `n` (under the
prefix bound `8 <= f i` on `[12, n)`) satisfies `f(k - 3) + 4 <= k - 3`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ n : ℕ+, 15 ≤ (n : ℕ) →
      (∀ i : ℕ+, 12 ≤ (i : ℕ) → i < n → 8 ≤ (f i : ℕ)) →
      ∀ k : ℕ+, 49 ≤ (k : ℕ) → k < n → (f k : ℕ) = (k : ℕ) →
        (f (k - 3) : ℕ) + 4 ≤ (k : ℕ) - 3

/-- Distance-5/6 combined-defect bound: any indices `39 <= j < k < n` at distance 5 or 6
(under the prefix bound `8 <= f i` on `[12, n)`) satisfy `f j + f k + 2 <= j + k`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ n : ℕ+, 15 ≤ (n : ℕ) →
      (∀ i : ℕ+, 12 ≤ (i : ℕ) → i < n → 8 ≤ (f i : ℕ)) →
      ∀ j k : ℕ+, 39 ≤ (j : ℕ) → k < n →
        ((k : ℕ) = (j : ℕ) + 5 ∨ (k : ℕ) = (j : ℕ) + 6) →
        (f j : ℕ) + (f k : ℕ) + 2 ≤ (j : ℕ) + (k : ℕ)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R2_H1_R1.H2 := by
  intro h1 h2 f hf n hn hlo
  let qTab : List ℕ :=
    [0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 6, 8, 8, 8, 10, 9, 10, 11, 11, 12,
     12, 12, 12, 16, 14, 14, 16, 16, 16, 16, 20, 17, 17, 20, 21, 19, 20, 22, 21, 22,
     23, 23, 24, 24, 24, 24, 24, 32, 24, 25]
  let qRef : ℕ → ℕ := fun m => qTab.getD m 0
  let q : ℕ → ℕ := fun m => if h : 0 < m then (f ⟨m, h⟩ : ℕ) else 0
  have hq_pos : ∀ {m : ℕ} (hm : 0 < m), q m = (f ⟨m, hm⟩ : ℕ) := fun hm => dif_pos hm
  have hq_ge1 : ∀ {m : ℕ}, 1 ≤ m → 1 ≤ q m := by
    intro m hm
    rw [hq_pos (by omega)]
    exact (f ⟨m, by omega⟩).pos
  have hq_one : q 1 = 1 := by
    rw [hq_pos (by decide)]
    exact congrArg PNat.val hf.1
  have hq_two : q 2 = 1 := by
    rw [hq_pos (by decide)]
    exact congrArg PNat.val hf.2.1
  have hq_rec : ∀ {m : ℕ}, 3 ≤ m →
      q (m - 1) < m ∧ q (m - 2) < m ∧
        q m = q (m - q (m - 1)) + q (m - q (m - 2)) := by
    intro m hm
    let mp : ℕ+ := ⟨m, by omega⟩
    have h2lt : (2 : ℕ+) < mp := by
      rw [← PNat.coe_lt_coe]; exact hm
    obtain ⟨ha, hb, hreq⟩ := hf.2.2 mp h2lt
    have hsub1 : mp - 1 = (⟨m - 1, by omega⟩ : ℕ+) := by
      apply PNat.eq
      rw [PNat.sub_coe, if_pos (by rw [← PNat.coe_lt_coe]; change 1 < m; omega)]
      rfl
    have hsub2 : mp - 2 = (⟨m - 2, by omega⟩ : ℕ+) := by
      apply PNat.eq
      rw [PNat.sub_coe, if_pos h2lt]
      rfl
    have h1m : q (m - 1) < m := by
      rw [hq_pos (by omega), ← hsub1]; exact ha
    have h2m : q (m - 2) < m := by
      rw [hq_pos (by omega), ← hsub2]; exact hb
    have hsuba : mp - f (mp - 1) = (⟨m - q (m - 1), by omega⟩ : ℕ+) := by
      apply PNat.eq
      rw [PNat.sub_coe, if_pos ha]
      change m - (f (mp - 1) : ℕ) = m - q (m - 1)
      rw [hq_pos (by omega), hsub1]
    have hsubb : mp - f (mp - 2) = (⟨m - q (m - 2), by omega⟩ : ℕ+) := by
      apply PNat.eq
      rw [PNat.sub_coe, if_pos hb]
      change m - (f (mp - 2) : ℕ) = m - q (m - 2)
      rw [hq_pos (by omega), hsub2]
    refine ⟨h1m, h2m, ?_⟩
    have hval : (f mp : ℕ) = (f (mp - f (mp - 1)) : ℕ) + (f (mp - f (mp - 2)) : ℕ) := by
      rw [hreq, PNat.add_coe]
    rw [hsuba, hsubb] at hval
    rw [hq_pos (by omega : 0 < m), hq_pos (by omega : 0 < m - q (m - 1)),
        hq_pos (by omega : 0 < m - q (m - 2))]
    exact hval
  have hq_le : ∀ m : ℕ, q m ≤ m := by
    intro m
    by_cases h0 : m = 0
    · subst h0; simp [q]
    · by_cases h1m : m = 1
      · subst h1m; rw [hq_one]
      · have hr := (hq_rec (m := m + 1) (by omega)).1
        simpa [Nat.add_sub_cancel] using Nat.le_of_lt_succ hr
  have qRef_step : ∀ m ∈ Finset.Icc 3 50,
      qRef (m - 1) < m ∧ qRef (m - 2) < m ∧
      qRef m = qRef (m - qRef (m - 1)) + qRef (m - qRef (m - 2)) := by
    dsimp only [qRef, qTab]; decide
  have tab_base : ∀ i ∈ Finset.Icc 15 50,
      qRef (i - 1) + qRef (i - 2) + 14 ≤ 2 * i := by
    dsimp only [qRef, qTab]; decide
  have tab_p : ∀ b ∈ Finset.Icc 2 12,
      qRef (b - 1) ≤ 6 ∧ qRef (b - 1) + 1 ≤ b ∧ (3 ≤ b → qRef (b - 1) + 2 ≤ b) := by
    dsimp only [qRef, qTab]; decide
  have tab_u : ∀ i ∈ Finset.Icc 0 11, qRef (i + 1) ≤ 8 := by
    dsimp only [qRef, qTab]; decide
  have tab_v : ∀ i ∈ Finset.Icc 2 11,
      (4 ≤ i → 3 ≤ qRef i) ∧ (6 ≤ i → 4 ≤ qRef i) ∧ (3 ≤ i → 2 ≤ qRef i) := by
    dsimp only [qRef, qTab]; decide
  have htab : ∀ m : ℕ, m ≤ 50 → q m = qRef m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm50
      by_cases h0 : m = 0
      · subst h0; dsimp only [q, qRef, qTab]; rfl
      · by_cases h1m : m = 1
        · subst h1m; rw [hq_one]; rfl
        · by_cases h2m : m = 2
          · subst h2m; rw [hq_two]; rfl
          · have hm3 : 3 ≤ m := by omega
            obtain ⟨hr1, hr2, hreq⟩ := qRef_step m (Finset.mem_Icc.mpr ⟨hm3, hm50⟩)
            obtain ⟨_, _, hqeq⟩ := hq_rec hm3
            have hnm1 : q (m - 1) = qRef (m - 1) := ih (m - 1) (by omega) (by omega)
            have hnm2 : q (m - 2) = qRef (m - 2) := ih (m - 2) (by omega) (by omega)
            have h1ge : 1 ≤ q (m - 1) := hq_ge1 (by omega)
            have h2ge : 1 ≤ q (m - 2) := hq_ge1 (by omega)
            have ha_eq : q (m - qRef (m - 1)) = qRef (m - qRef (m - 1)) :=
              ih (m - qRef (m - 1)) (by omega) (by omega)
            have hb_eq : q (m - qRef (m - 2)) = qRef (m - qRef (m - 2)) :=
              ih (m - qRef (m - 2)) (by omega) (by omega)
            rw [hqeq, hnm1, hnm2, ha_eq, hb_eq, hreq]
  have hdesc : ∀ m : ℕ, 15 ≤ m →
      (∀ i : ℕ, 12 ≤ i → i < m → 8 ≤ q i) →
      (∀ k : ℕ, 49 ≤ k → k < m → q k = k → q (k - 3) + 4 ≤ k - 3) →
      (∀ j k : ℕ, 39 ≤ j → k < m → (k = j + 5 ∨ k = j + 6) → q j + q k + 2 ≤ j + k) →
      q (m - 1) + q (m - 2) + 14 ≤ 2 * m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm lo c1 c2
      by_cases small : m ≤ 50
      · rw [htab (m - 1) (by omega), htab (m - 2) (by omega)]
        exact tab_base m (Finset.mem_Icc.mpr ⟨hm, small⟩)
      by_contra fail
      let b : ℕ := m - q (m - 2)
      let s : ℕ := q (m - 3)
      let j : ℕ := m - 1 - s
      let u : ℕ := m - 3 - q (m - 4)
      let v : ℕ := m - 3 - q (m - 5)
      have eb : b + q (m - 2) = m := Nat.sub_add_cancel (by have := hq_le (m - 2); omega)
      have hb : 2 ≤ b ∧ b ≤ 12 := by have := hq_le (m - 1); have := hq_le (m - 2); omega
      have hs : 8 ≤ s := lo (m - 3) (by omega) (by omega)
      have ej : j + 1 + s = m := by
        have ls : s ≤ m - 3 := hq_le (m - 3)
        dsimp [j]; omega
      have eu : u + q (m - 4) = m - 3 := Nat.sub_add_cancel (by have := hq_le (m - 4); omega)
      have ev : v + q (m - 5) = m - 3 := Nat.sub_add_cancel (by have := hq_le (m - 5); omega)
      have hv : 2 ≤ v := by have := hq_le (m - 5); omega
      have hq1 : q (m - 1) = q (b - 1) + q j := by
        rw [(hq_rec (m := m - 1) (by omega)).2.2, show m - 1 - 1 = m - 2 by omega,
          show m - 1 - 2 = m - 3 by omega, show m - 1 - q (m - 2) = b - 1 by omega]
      have hq2 : q (m - 2) = q (j - 1) + q (u + 1) := by
        rw [(hq_rec (m := m - 2) (by omega)).2.2, show m - 2 - 1 = m - 3 by omega,
          show m - 2 - 2 = m - 4 by omega,
          show m - 2 - q (m - 3) = j - 1 by change m - 2 - s = j - 1; omega,
          show m - 2 - q (m - 4) = u + 1 by omega]
      have hq3 : s = q u + q v := by
        dsimp only [s]
        rw [(hq_rec (m := m - 3) (by omega)).2.2, show m - 3 - 1 = m - 4 by omega,
          show m - 3 - 2 = m - 5 by omega]
      have pp := tab_p b (Finset.mem_Icc.mpr hb)
      rw [← htab (b - 1) (by omega)] at pp
      have lj := hq_le j
      have bound : s + (j - q j) ≤ 11 ∧ (3 ≤ b → s + (j - q j) ≤ 10) := by omega
      have hj : 39 ≤ j := by omega
      have prev := ih (j + 1) (by omega) (by omega)
        (fun i hi hi' => lo i hi (by omega))
        (fun k hk hk' => c1 k hk (by omega))
        (fun i k hi hk => c2 i k hi (by omega))
      rw [show j + 1 - 1 = j by omega, show j + 1 - 2 = j - 1 by omega] at prev
      have jump : 11 ≤ q (u + 1) := by omega
      have hu : 12 ≤ u := by
        by_contra hu
        have := tab_u u (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [← htab (u + 1) (by omega)] at this
        omega
      have lu := lo u hu (by omega)
      have lv : 1 ≤ q v := hq_ge1 (by omega)
      have vs : v ≤ 11 := by
        by_contra hv'
        have := lo v (by omega) (by omega)
        omega
      have tv := tab_v v (Finset.mem_Icc.mpr ⟨hv, vs⟩)
      rw [← htab v (by omega)] at tv
      have b3 : 3 ≤ b := by
        by_contra
        have := c1 (m - 2) (by omega) (by omega) (by omega)
        rw [show m - 2 - 3 = m - 5 by omega] at this
        omega
      have := c2 j (m - 5) hj (by omega) (by omega)
      omega
  have hlo_nat : ∀ i : ℕ, 12 ≤ i → i < (n : ℕ) → 8 ≤ q i := by
    intro i hi hin
    rw [hq_pos (by omega)]
    exact hlo ⟨i, by omega⟩ hi (by show i < (n : ℕ); exact hin)
  have hc1_nat : ∀ k : ℕ, 49 ≤ k → k < (n : ℕ) → q k = k → q (k - 3) + 4 ≤ k - 3 := by
    intro k hk hkn hfk
    let kp : ℕ+ := ⟨k, by omega⟩
    have hfk' : (f kp : ℕ) = (kp : ℕ) := by
      simpa [kp, hq_pos (by omega : 0 < k)] using hfk
    have hres := h1 f hf n hn hlo kp hk (by show k < (n : ℕ); exact hkn) hfk'
    have hsub3 : kp - 3 = (⟨k - 3, by omega⟩ : ℕ+) := by
      apply PNat.eq
      rw [PNat.sub_coe, if_pos (by rw [← PNat.coe_lt_coe]; change 3 < k; omega)]
      rfl
    rw [hsub3] at hres
    simpa [hq_pos (by omega : 0 < k - 3), kp] using hres
  have hc2_nat : ∀ j k : ℕ, 39 ≤ j → k < (n : ℕ) →
      (k = j + 5 ∨ k = j + 6) → q j + q k + 2 ≤ j + k := by
    intro j k hj hkn hdist
    let jp : ℕ+ := ⟨j, by omega⟩
    let kp : ℕ+ := ⟨k, by omega⟩
    have hres := h2 f hf n hn hlo jp kp hj (by show k < (n : ℕ); exact hkn) hdist
    simpa [jp, kp, hq_pos (by omega : 0 < j), hq_pos (by omega : 0 < k)] using hres
  have hmain := hdesc (n : ℕ) hn hlo_nat hc1_nat hc2_nat
  have hsub1 : n - 1 = (⟨(n : ℕ) - 1, by omega⟩ : ℕ+) := by
    apply PNat.eq
    rw [PNat.sub_coe, if_pos (by rw [← PNat.coe_lt_coe]; change 1 < (n : ℕ); omega)]
    rfl
  have hsub2 : n - 2 = (⟨(n : ℕ) - 2, by omega⟩ : ℕ+) := by
    apply PNat.eq
    rw [PNat.sub_coe, if_pos (by rw [← PNat.coe_lt_coe]; change 2 < (n : ℕ); omega)]
    rfl
  rw [hq_pos (by omega : 0 < (n : ℕ) - 1), hq_pos (by omega : 0 < (n : ℕ) - 2)] at hmain
  rw [hsub1, hsub2]
  exact hmain

end OMA.R_Erdos422_erdos_422_R2_H1_R1_H2_R1
