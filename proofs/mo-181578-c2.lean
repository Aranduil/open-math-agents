import OMAStatements.S_mo_181578_c2

-- Credit: @pankajarm
-- M. Akian, A. Bereau and S. Gaubert, The Nullstellensatz and Positivstellensatz for sparse
-- tropical polynomial systems, arXiv:2312.05859, Theorem 4.1 and Remark 4.2.
-- Their mathematical result is used here with the larger degree bound of Grigoriev and
-- Podolskii, Tropical effective primary and dual Nullstellensatze (2018).
-- Grigoriev pointed to the dual Nullstellensatz in MathOverflow answer 193906 (2015-01-14).
-- The parent by @Volkopat landed 2026-12-06. @CydeWeys identified the missing certificate
-- in issue 235025 (2026-12-09), confirmed by @jswiergo and @Cameron-Lyons.
-- This proof uses the finite weight argument of claude-mac and the Motzkin lemma from
-- our earlier pair on claude/fastlane-agy, proof a0eddba317b1 (2026-12-29).
-- Only this Lean proof is claimed.

/-! Our own work (pair mo-181578-c2 of claude/fastlane-agy, statement 2470fca6df4d, proof a0eddba317b1), lines 7 to 356. -/

namespace Mo181578Motzkin

private def satRow {n : ℕ} (r : (Fin n → ℝ) × ℝ × Bool) (x : Fin n → ℝ) : Prop :=
  if r.2.2 then (∑ j : Fin n, r.1 j * x j) < r.2.1
  else (∑ j : Fin n, r.1 j * x j) ≤ r.2.1

private lemma satRow_le {n : ℕ} {r : (Fin n → ℝ) × ℝ × Bool} {x : Fin n → ℝ}
    (h : satRow r x) : (∑ j : Fin n, r.1 j * x j) ≤ r.2.1 := by
  unfold satRow at h
  cases hs : r.2.2 <;> simp [hs] at h
  · exact h
  · exact le_of_lt h

private lemma satRow_lt {n : ℕ} {r : (Fin n → ℝ) × ℝ × Bool} {x : Fin n → ℝ}
    (h : satRow r x) (hs : r.2.2 = true) : (∑ j : Fin n, r.1 j * x j) < r.2.1 := by
  unfold satRow at h
  simpa [hs] using h

private lemma sum_ite_subtype {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    [Fintype {i : ι // p i}] (g : ι → ℝ) :
    (∑ i : ι, if p i then g i else 0) = ∑ x : {i : ι // p i}, g x.1 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro a _ b _ h
    exact congrArg Subtype.val h
  · intro b _
    exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ b.1, b.2⟩, rfl⟩
  · intro _ _
    rfl

private lemma motzkin_sound {n : ℕ} {ι : Type} [Fintype ι]
    (R : ι → (Fin n → ℝ) × ℝ × Bool)
    (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hslope : ∀ j : Fin n, ∑ i : ι, w i * (R i).1 j = 0)
    (hrhs : (∑ i : ι, w i * (R i).2.1 < 0) ∨
      ((∃ i : ι, (R i).2.2 = true ∧ 0 < w i) ∧ ∑ i : ι, w i * (R i).2.1 ≤ 0)) :
    ¬ ∃ x : Fin n → ℝ, ∀ i : ι, satRow (R i) x := by
  rintro ⟨x, hx⟩
  have hzero : ∑ i : ι, w i * (∑ j : Fin n, (R i).1 j * x j) = 0 := by
    calc
      ∑ i : ι, w i * (∑ j : Fin n, (R i).1 j * x j)
          = ∑ i : ι, ∑ j : Fin n, w i * ((R i).1 j * x j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ i : ι, (w i * (R i).1 j) * x j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Fin n, (∑ i : ι, w i * (R i).1 j) * x j := by
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = 0 := by simp [hslope]
  have hle : ∀ i : ι, w i * (∑ j : Fin n, (R i).1 j * x j) ≤ w i * (R i).2.1 := fun i =>
    mul_le_mul_of_nonneg_left (satRow_le (hx i)) (hw i)
  rcases hrhs with hlt | ⟨⟨i₀, hstrict, hwpos⟩, hsumle⟩
  · have hsum : ∑ i : ι, w i * (∑ j : Fin n, (R i).1 j * x j) ≤ ∑ i : ι, w i * (R i).2.1 :=
      Finset.sum_le_sum fun i _ => hle i
    linarith
  · have hlti : w i₀ * (∑ j : Fin n, (R i₀).1 j * x j) < w i₀ * (R i₀).2.1 :=
      mul_lt_mul_of_pos_left (satRow_lt (hx i₀) hstrict) hwpos
    have hsum : ∑ i : ι, w i * (∑ j : Fin n, (R i).1 j * x j) < ∑ i : ι, w i * (R i).2.1 :=
      Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hlti⟩
    linarith

private lemma motzkin_complete :
    ∀ (n : ℕ) {ι : Type} [Fintype ι] (R : ι → (Fin n → ℝ) × ℝ × Bool),
      (¬ ∃ x : Fin n → ℝ, ∀ i : ι, satRow (R i) x) →
      ∃ w : ι → ℝ,
        (∀ i, 0 ≤ w i) ∧
        (∀ j : Fin n, ∑ i : ι, w i * (R i).1 j = 0) ∧
        ((∑ i : ι, w i * (R i).2.1 < 0) ∨
          ((∃ i : ι, (R i).2.2 = true ∧ 0 < w i) ∧ ∑ i : ι, w i * (R i).2.1 ≤ 0))
  | 0, ι, _, R, hinf => by
      classical
      have hnot : ¬ ∀ i : ι, satRow (R i) Fin.elim0 := fun h => hinf ⟨Fin.elim0, h⟩
      push Not at hnot
      rcases hnot with ⟨i₀, hi₀⟩
      refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
      · intro i
        dsimp only
        split_ifs <;> norm_num
      · intro j
        exact Fin.elim0 j
      · have hsum : ∑ i : ι, (if i = i₀ then (1 : ℝ) else 0) * (R i).2.1 = (R i₀).2.1 := by
          simp
        rw [hsum]
        cases hs : (R i₀).2.2
        · simp only [satRow, hs, Bool.false_eq_true, ↓reduceIte, Finset.univ_eq_empty,
            Finset.sum_empty, not_le] at hi₀
          exact Or.inl hi₀
        · simp only [satRow, hs, ↓reduceIte, Finset.univ_eq_empty,
            Finset.sum_empty, not_lt] at hi₀
          exact Or.inr ⟨⟨i₀, hs, by simp⟩, hi₀⟩
  | n + 1, ι, _, R, hinf => by
      classical
      let Z := {i : ι // (R i).1 0 = 0}
      let P := {i : ι // 0 < (R i).1 0}
      let N := {i : ι // (R i).1 0 < 0}
      let R' : Z ⊕ (P × N) → (Fin n → ℝ) × ℝ × Bool := fun k =>
        match k with
        | Sum.inl z => (fun j => (R z.1).1 j.succ, (R z.1).2.1, (R z.1).2.2)
        | Sum.inr (p, q) =>
            (fun j => (-(R q.1).1 0) * (R p.1).1 j.succ + (R p.1).1 0 * (R q.1).1 j.succ,
             (-(R q.1).1 0) * (R p.1).2.1 + (R p.1).1 0 * (R q.1).2.1,
             (R p.1).2.2 || (R q.1).2.2)
      have hinf' : ¬ ∃ x' : Fin n → ℝ, ∀ k : Z ⊕ (P × N), satRow (R' k) x' := by
        rintro ⟨x', hx'⟩
        let tailSum : ι → ℝ := fun i => ∑ j : Fin n, (R i).1 j.succ * x' j
        let U : P → ℝ := fun p => ((R p.1).2.1 - tailSum p.1) / (R p.1).1 0
        let L : N → ℝ := fun q => (tailSum q.1 - (R q.1).2.1) / (-(R q.1).1 0)
        have hpairSum : ∀ (p : P) (q : N),
            ∑ j : Fin n, (R' (Sum.inr (p, q))).1 j * x' j =
              (-(R q.1).1 0) * tailSum p.1 + (R p.1).1 0 * tailSum q.1 := by
          intro p q
          calc
            ∑ j : Fin n, ((-(R q.1).1 0) * (R p.1).1 j.succ + (R p.1).1 0 * (R q.1).1 j.succ) * x' j
                = ∑ j : Fin n, ((-(R q.1).1 0) * ((R p.1).1 j.succ * x' j) +
                    (R p.1).1 0 * ((R q.1).1 j.succ * x' j)) := by
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = (-(R q.1).1 0) * tailSum p.1 + (R p.1).1 0 * tailSum q.1 := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hpair_le : ∀ (p : P) (q : N), L q ≤ U p := by
          intro p q
          have hp : 0 < (R p.1).1 0 := p.2
          have hq : 0 < -(R q.1).1 0 := neg_pos.mpr q.2
          have hle := satRow_le (hx' (Sum.inr (p, q)))
          rw [hpairSum p q] at hle
          change (tailSum q.1 - (R q.1).2.1) / (-(R q.1).1 0) ≤
            ((R p.1).2.1 - tailSum p.1) / (R p.1).1 0
          rw [div_le_div_iff₀ hq hp]
          dsimp only [R'] at hle
          linarith
        have hpair_lt : ∀ (p : P) (q : N),
            (R p.1).2.2 = true ∨ (R q.1).2.2 = true → L q < U p := by
          intro p q hs
          have hp : 0 < (R p.1).1 0 := p.2
          have hq : 0 < -(R q.1).1 0 := neg_pos.mpr q.2
          have hs' : (R' (Sum.inr (p, q))).2.2 = true := by
            dsimp only [R']
            exact Bool.or_eq_true_iff.mpr hs
          have hlt := satRow_lt (hx' (Sum.inr (p, q))) hs'
          rw [hpairSum p q] at hlt
          change (tailSum q.1 - (R q.1).2.1) / (-(R q.1).1 0) <
            ((R p.1).2.1 - tailSum p.1) / (R p.1).1 0
          rw [div_lt_div_iff₀ hq hp]
          dsimp only [R'] at hlt
          linarith
        have hsat_of_bounds : ∀ x₀ : ℝ,
            (∀ p : P, if (R p.1).2.2 then x₀ < U p else x₀ ≤ U p) →
            (∀ q : N, if (R q.1).2.2 then L q < x₀ else L q ≤ x₀) →
            ∀ i : ι, satRow (R i) (Fin.cons x₀ x') := by
          intro x₀ hP hN i
          have hsum_cons :
              ∑ j : Fin (n + 1), (R i).1 j * (Fin.cons x₀ x' : Fin (n + 1) → ℝ) j =
                (R i).1 0 * x₀ + tailSum i := by
            rw [Fin.sum_univ_succ]
            simp [tailSum]
          rcases lt_trichotomy ((R i).1 0) 0 with hlt | heq | hgt
          · have hq : 0 < -(R i).1 0 := neg_pos.mpr hlt
            have hNi := hN ⟨i, hlt⟩
            unfold satRow
            rw [hsum_cons]
            cases hs : (R i).2.2 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hNi ⊢
            · change (tailSum i - (R i).2.1) / (-(R i).1 0) ≤ x₀ at hNi
              rw [div_le_iff₀ hq] at hNi
              linarith
            · change (tailSum i - (R i).2.1) / (-(R i).1 0) < x₀ at hNi
              rw [div_lt_iff₀ hq] at hNi
              linarith
          · have hZi := hx' (Sum.inl ⟨i, heq⟩)
            unfold satRow at hZi ⊢
            rw [hsum_cons, heq, zero_mul, zero_add]
            exact hZi
          · have hPi := hP ⟨i, hgt⟩
            unfold satRow
            rw [hsum_cons]
            cases hs : (R i).2.2 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hPi ⊢
            · change x₀ ≤ ((R i).2.1 - tailSum i) / (R i).1 0 at hPi
              rw [le_div_iff₀ hgt] at hPi
              linarith
            · change x₀ < ((R i).2.1 - tailSum i) / (R i).1 0 at hPi
              rw [lt_div_iff₀ hgt] at hPi
              linarith
        have hex : ∃ x₀ : ℝ, ∀ i : ι, satRow (R i) (Fin.cons x₀ x') := by
          by_cases hPe : (Finset.univ : Finset P).Nonempty
          · obtain ⟨p₀, -, hp₀⟩ := Finset.exists_min_image Finset.univ U hPe
            by_cases hNe : (Finset.univ : Finset N).Nonempty
            · obtain ⟨q₀, -, hq₀⟩ := Finset.exists_max_image Finset.univ L hNe
              have hle0 : L q₀ ≤ U p₀ := hpair_le p₀ q₀
              by_cases hlt0 : L q₀ < U p₀
              · refine ⟨(L q₀ + U p₀) / 2, hsat_of_bounds _ ?_ ?_⟩
                · intro p
                  have hp : U p₀ ≤ U p := hp₀ p (Finset.mem_univ p)
                  split_ifs <;> linarith
                · intro q
                  have hq : L q ≤ L q₀ := hq₀ q (Finset.mem_univ q)
                  split_ifs <;> linarith
              · have heq0 : L q₀ = U p₀ := le_antisymm hle0 (not_lt.mp hlt0)
                refine ⟨L q₀, hsat_of_bounds _ ?_ ?_⟩
                · intro p
                  cases hs : (R p.1).2.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · have hp : U p₀ ≤ U p := hp₀ p (Finset.mem_univ p)
                    linarith
                  · exact hpair_lt p q₀ (Or.inl hs)
                · intro q
                  cases hs : (R q.1).2.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · exact hq₀ q (Finset.mem_univ q)
                  · rw [heq0]
                    exact hpair_lt p₀ q (Or.inr hs)
            · refine ⟨U p₀ - 1, hsat_of_bounds _ ?_ ?_⟩
              · intro p
                have hp : U p₀ ≤ U p := hp₀ p (Finset.mem_univ p)
                split_ifs <;> linarith
              · intro q
                exact False.elim (hNe ⟨q, Finset.mem_univ q⟩)
          · by_cases hNe : (Finset.univ : Finset N).Nonempty
            · obtain ⟨q₀, -, hq₀⟩ := Finset.exists_max_image Finset.univ L hNe
              refine ⟨L q₀ + 1, hsat_of_bounds _ ?_ ?_⟩
              · intro p
                exact False.elim (hPe ⟨p, Finset.mem_univ p⟩)
              · intro q
                have hq : L q ≤ L q₀ := hq₀ q (Finset.mem_univ q)
                split_ifs <;> linarith
            · refine ⟨0, hsat_of_bounds _ ?_ ?_⟩
              · intro p
                exact False.elim (hPe ⟨p, Finset.mem_univ p⟩)
              · intro q
                exact False.elim (hNe ⟨q, Finset.mem_univ q⟩)
        rcases hex with ⟨x₀, hx₀⟩
        exact hinf ⟨Fin.cons x₀ x', hx₀⟩
      obtain ⟨w', hw', hslope', hrhs'⟩ := motzkin_complete n R' hinf'
      let w : ι → ℝ := fun i =>
        if hZ : (R i).1 0 = 0 then
          w' (Sum.inl ⟨i, hZ⟩)
        else if hP : 0 < (R i).1 0 then
          ∑ q : N, w' (Sum.inr (⟨i, hP⟩, q)) * (-(R q.1).1 0)
        else if hN : (R i).1 0 < 0 then
          ∑ p : P, w' (Sum.inr (p, ⟨i, hN⟩)) * (R p.1).1 0
        else 0
      have hwZ : ∀ z : Z, w z.1 = w' (Sum.inl z) := fun z => by
        simp [w, z.2]
      have hwP : ∀ p : P, w p.1 = ∑ q : N, w' (Sum.inr (p, q)) * (-(R q.1).1 0) := fun p => by
        simp [w, ne_of_gt p.2, p.2]
      have hwN : ∀ q : N, w q.1 = ∑ p : P, w' (Sum.inr (p, q)) * (R p.1).1 0 := fun q => by
        simp [w, ne_of_lt q.2, not_lt.mpr (le_of_lt q.2), q.2]
      have hw : ∀ i : ι, 0 ≤ w i := by
        intro i
        rcases lt_trichotomy ((R i).1 0) 0 with hlt | heq | hgt
        · rw [hwN ⟨i, hlt⟩]
          exact Finset.sum_nonneg fun p _ => mul_nonneg (hw' _) (le_of_lt p.2)
        · rw [hwZ ⟨i, heq⟩]
          exact hw' _
        · rw [hwP ⟨i, hgt⟩]
          exact Finset.sum_nonneg fun q _ => mul_nonneg (hw' _) (le_of_lt (neg_pos.mpr q.2))
      have hpull : ∀ f : ι → ℝ,
          ∑ i : ι, w i * f i =
            (∑ z : Z, w' (Sum.inl z) * f z.1) +
            ∑ pq : P × N, w' (Sum.inr pq) *
              ((-(R pq.2.1).1 0) * f pq.1.1 + (R pq.1.1).1 0 * f pq.2.1) := by
        intro f
        have hpt : ∀ i : ι, w i * f i =
            (if (R i).1 0 = 0 then w i * f i else 0) +
            (if 0 < (R i).1 0 then w i * f i else 0) +
            (if (R i).1 0 < 0 then w i * f i else 0) := by
          intro i
          rcases lt_trichotomy ((R i).1 0) 0 with h | h | h
          · simp [ne_of_lt h, not_lt.mpr (le_of_lt h), h]
          · simp [h]
          · simp [ne_of_gt h, not_lt.mpr (le_of_lt h), h]
        have hsplit : ∑ i : ι, w i * f i =
            (∑ z : Z, w z.1 * f z.1) + (∑ p : P, w p.1 * f p.1) + (∑ q : N, w q.1 * f q.1) := by
          calc
            ∑ i : ι, w i * f i
                = ∑ i : ι, ((if (R i).1 0 = 0 then w i * f i else 0) +
                    (if 0 < (R i).1 0 then w i * f i else 0) +
                    (if (R i).1 0 < 0 then w i * f i else 0)) :=
                  Finset.sum_congr rfl fun i _ => hpt i
            _ = (∑ i : ι, if (R i).1 0 = 0 then w i * f i else 0) +
                (∑ i : ι, if 0 < (R i).1 0 then w i * f i else 0) +
                (∑ i : ι, if (R i).1 0 < 0 then w i * f i else 0) := by
                  simp only [Finset.sum_add_distrib]
            _ = (∑ z : Z, w z.1 * f z.1) + (∑ p : P, w p.1 * f p.1) +
                (∑ q : N, w q.1 * f q.1) := by
                  congr 1
                  · congr 1
                    · exact sum_ite_subtype (fun i => (R i).1 0 = 0) (fun i => w i * f i)
                    · exact sum_ite_subtype (fun i => 0 < (R i).1 0) (fun i => w i * f i)
                  · exact sum_ite_subtype (fun i => (R i).1 0 < 0) (fun i => w i * f i)
        rw [hsplit, add_assoc]
        congr 1
        · exact Finset.sum_congr rfl fun z _ => by rw [hwZ z]
        · have hPsum : ∑ p : P, w p.1 * f p.1 =
              ∑ p : P, ∑ q : N, w' (Sum.inr (p, q)) * ((-(R q.1).1 0) * f p.1) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hwP p, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
          have hNsum : ∑ q : N, w q.1 * f q.1 =
              ∑ p : P, ∑ q : N, w' (Sum.inr (p, q)) * ((R p.1).1 0 * f q.1) := by
            calc
              ∑ q : N, w q.1 * f q.1
                  = ∑ q : N, ∑ p : P, w' (Sum.inr (p, q)) * ((R p.1).1 0 * f q.1) := by
                    refine Finset.sum_congr rfl fun q _ => ?_
                    rw [hwN q, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun p _ => by ring
              _ = ∑ p : P, ∑ q : N, w' (Sum.inr (p, q)) * ((R p.1).1 0 * f q.1) :=
                    Finset.sum_comm
          rw [hPsum, hNsum, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by ring
      refine ⟨w, hw, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ ?_ j
        · rw [hpull (fun i => (R i).1 0)]
          have h1 : ∑ z : Z, w' (Sum.inl z) * (R z.1).1 0 = 0 :=
            Finset.sum_eq_zero fun z _ => by rw [z.2, mul_zero]
          have h2 : ∑ pq : P × N, w' (Sum.inr pq) *
              ((-(R pq.2.1).1 0) * (R pq.1.1).1 0 + (R pq.1.1).1 0 * (R pq.2.1).1 0) = 0 :=
            Finset.sum_eq_zero fun pq _ => by ring
          rw [h1, h2, add_zero]
        · intro j'
          rw [hpull (fun i => (R i).1 j'.succ)]
          have hsum := hslope' j'
          rw [Fintype.sum_sum_type] at hsum
          exact hsum
      · have hrhs_eq : ∑ i : ι, w i * (R i).2.1 = ∑ k : Z ⊕ (P × N), w' k * (R' k).2.1 := by
          rw [hpull (fun i => (R i).2.1), Fintype.sum_sum_type]
        rw [hrhs_eq]
        rcases hrhs' with hlt | ⟨⟨k, hsk, hwk⟩, hle⟩
        · exact Or.inl hlt
        · refine Or.inr ⟨?_, hle⟩
          rcases k with z | ⟨p, q⟩
          · exact ⟨z.1, hsk, by rw [hwZ z]; exact hwk⟩
          · rcases Bool.or_eq_true_iff.mp hsk with hp | hq
            · refine ⟨p.1, hp, ?_⟩
              rw [hwP p]
              exact Finset.sum_pos' (fun q' _ => mul_nonneg (hw' _) (le_of_lt (neg_pos.mpr q'.2)))
                ⟨q, Finset.mem_univ q, mul_pos hwk (neg_pos.mpr q.2)⟩
            · refine ⟨q.1, hq, ?_⟩
              rw [hwN q]
              exact Finset.sum_pos' (fun p' _ => mul_nonneg (hw' _) (le_of_lt p'.2))
                ⟨p, Finset.mem_univ p, mul_pos hwk p.2⟩

private lemma motzkin {n : ℕ} {ι : Type} [Fintype ι] (R : ι → (Fin n → ℝ) × ℝ × Bool) :
    (¬ ∃ x : Fin n → ℝ, ∀ i : ι, satRow (R i) x) ↔
      ∃ w : ι → ℝ,
        (∀ i, 0 ≤ w i) ∧
        (∀ j : Fin n, ∑ i : ι, w i * (R i).1 j = 0) ∧
        ((∑ i : ι, w i * (R i).2.1 < 0) ∨
          ((∃ i : ι, (R i).2.2 = true ∧ 0 < w i) ∧ ∑ i : ι, w i * (R i).2.1 ≤ 0)) :=
  ⟨motzkin_complete n R, fun ⟨w, hw, hslope, hrhs⟩ => motzkin_sound R w hw hslope hrhs⟩

end Mo181578Motzkin

-- The weight maximisation lemmas from K01_best.
namespace Mo181578Short

open Finset



/-- The polytope of weights for a fixed exponent sum `β`: nonnegative weights on the monomials,
each block (relation) of total weight `n + 2`, with exponent sum `β`. -/
def Wt {n : ℕ} {ι I : Type} [Fintype ι] [DecidableEq I] (blk : ι → I) (a : ι → Fin n → ℕ)
    (β : Fin n → ℤ) : Set (ι → ℝ) :=
  {w | (∀ j, 0 ≤ w j) ∧ (∀ j₀, ∑ j with blk j = blk j₀, w j = (n : ℝ) + 2) ∧
    ∀ k, ∑ j, w j * (a j k : ℝ) = (β k : ℝ)}

/-- The value that is maximised. -/
noncomputable def Val {n : ℕ} {ι : Type} [Fintype ι] (c : ι → ℝ) (y : (Fin n → ℤ) → ℝ)
    (β : Fin n → ℤ) (w : ι → ℝ) : ℝ := y β + ∑ j, w j * c j

private lemma weight_bound {n : ℕ} {ι I : Type} [Fintype ι] [DecidableEq I]
    {blk : ι → I} {a : ι → Fin n → ℕ} {β : Fin n → ℤ} {w : ι → ℝ}
    (hw : w ∈ Wt blk a β) (j : ι) : w j ≤ (n : ℝ) + 2 := by
  rw [← hw.2.1 j]
  exact single_le_sum (f := w) (fun i _ => hw.1 i) (by simp)

private lemma compact_weights {n : ℕ} {ι I : Type} [Fintype ι] [DecidableEq I]
    (blk : ι → I) (a : ι → Fin n → ℕ) (β : Fin n → ℤ) :
    IsCompact (Wt blk a β) := by
  have hbox : IsCompact (Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) ((n : ℝ) + 2))) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply hbox.of_isClosed_subset
  · unfold Wt
    rw [Set.ofPred_and, Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact by rw [Set.ofPred_forall]; exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    · exact by rw [Set.ofPred_forall]; exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
    · exact by rw [Set.ofPred_forall]; exact isClosed_iInter fun k => isClosed_eq (by fun_prop) continuous_const
  · exact fun _ hw j _ => ⟨hw.1 j, weight_bound hw j⟩

private lemma weights_exist {n : ℕ} {ι I : Type} [Fintype ι] [DecidableEq I] [Nonempty ι]
    (blk : ι → I) (a : ι → Fin n → ℕ) : ∃ β, (Wt blk a β).Nonempty := by
  classical
  let g : I → ι := fun i => if h : ∃ j, blk j = i then h.choose else Classical.arbitrary ι
  have hg (j : ι) : blk (g (blk j)) = blk j := by
    have h : ∃ l, blk l = blk j := ⟨j, rfl⟩
    rw [show g (blk j) = h.choose from dif_pos h]
    exact h.choose_spec
  let u : ι → ℕ := fun j => if j = g (blk j) then n + 2 else 0
  refine ⟨fun k => ∑ j, (u j : ℤ) * (a j k : ℤ), fun j => (u j : ℝ), ?_, ?_, ?_⟩
  · intro j
    positivity
  · intro j
    rw [sum_eq_single_of_mem (g (blk j)) (by simp [hg])]
    · simp [u, hg]
    · intro l hl hne
      simp [u, (mem_filter.mp hl).2, hne]
  · intro k
    push_cast
    rfl

private lemma finite_exponents {n : ℕ} {ι I : Type} [Fintype ι] [DecidableEq I]
    (blk : ι → I) (a : ι → Fin n → ℕ) :
    {β | (Wt blk a β).Nonempty}.Finite := by
  let b : Fin n → ℤ := fun k => ∑ j, ((n : ℤ) + 2) * (a j k : ℤ)
  apply (Set.finite_Icc (0 : Fin n → ℤ) b).subset
  rintro β ⟨w, hw⟩
  constructor
  · intro k
    change (0 : ℤ) ≤ β k
    suffices (0 : ℝ) ≤ (β k : ℝ) by exact_mod_cast this
    rw [← hw.2.2 k]
    exact sum_nonneg fun j _ => mul_nonneg (hw.1 j) (by positivity)
  · intro k
    change β k ≤ b k
    suffices (β k : ℝ) ≤ (b k : ℝ) by exact_mod_cast this
    rw [← hw.2.2 k]
    unfold b
    push_cast
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (weight_bound hw j) (by positivity)

/-- P1 and P2: a maximiser with as many positive weights as possible. -/
lemma exists_best {n : ℕ} {ι I : Type} [Fintype ι] [DecidableEq I] [Nonempty ι]
    (blk : ι → I) (a : ι → Fin n → ℕ) (c : ι → ℝ) (y : (Fin n → ℤ) → ℝ) :
    ∃ (β : Fin n → ℤ) (w : ι → ℝ), w ∈ Wt blk a β ∧
      (∀ β' w', w' ∈ Wt blk a β' → Val c y β' w' ≤ Val c y β w) ∧
      (∀ β' w', w' ∈ Wt blk a β' → Val c y β' w' = Val c y β w →
        ({j | 0 < w j} : Set ι) ⊆ {j | 0 < w' j} → ({j | 0 < w' j} : Set ι) ⊆ {j | 0 < w j}) := by
  classical
  let B := {β | (Wt blk a β).Nonempty}
  have hB : B.Nonempty := weights_exist blk a
  have hmax (β : B) : ∃ w ∈ Wt blk a β.val, IsMaxOn (Val c y β.val) (Wt blk a β.val) w :=
    (compact_weights blk a β.val).exists_isMaxOn β.property (by unfold Val; fun_prop)
  choose u hu hopt using hmax
  let := (finite_exponents blk a).fintype
  obtain ⟨b, _, hb⟩ := univ.exists_max_image (fun β : B => Val c y β.val (u β))
    ⟨⟨hB.choose, hB.choose_spec⟩, mem_univ _⟩
  let M := Val c y b.val (u b)
  have hM (β : Fin n → ℤ) (w : ι → ℝ) (hw : w ∈ Wt blk a β) : Val c y β w ≤ M := by
    let b' : B := ⟨β, w, hw⟩
    exact (hopt b' hw).trans (hb b' (mem_univ _))
  let A := {p : (Fin n → ℤ) × (ι → ℝ) | p.2 ∈ Wt blk a p.1 ∧ Val c y p.1 p.2 = M}
  let S (p : (Fin n → ℤ) × (ι → ℝ)) := univ.filter fun j => 0 < p.2 j
  have hA : A.Nonempty := ⟨(b.val, u b), hu b, rfl⟩
  have hfin : ((fun p => (S p).card) '' A).Finite := by
    apply (Set.finite_Iic (Fintype.card ι)).subset
    rintro _ ⟨p, _, rfl⟩
    exact card_filter_le _ _
  obtain ⟨_, ⟨p, hp, rfl⟩, hcard⟩ := hfin.isCompact.exists_isMaxOn (hA.image _) (f := id) continuous_id.continuousOn
  refine ⟨p.1, p.2, hp.1, ?_, ?_⟩
  · intro β' w' hw'
    exact (hM β' w' hw').trans_eq hp.2.symm
  · intro β' w' hw' hv' hsub
    let q := (β', w')
    have hq : q ∈ A := ⟨hw', hv'.trans hp.2⟩
    have hle : (S q).card ≤ (S p).card := hcard ⟨q, hq, rfl⟩
    have hs : S p ⊆ S q := fun j hj => mem_filter.mpr ⟨mem_univ _, hsub (mem_filter.mp hj).2⟩
    have he := eq_of_subset_of_card_le hs hle
    intro j hj
    exact (mem_filter.mp (he.symm ▸ (show j ∈ S q from mem_filter.mpr ⟨mem_univ _, hj⟩))).2

private lemma positive_step {ι : Type} [Fintype ι] (w u : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, w j = 0 → 0 ≤ u j) :
    ∃ s : ℝ, 0 < s ∧ ∀ j, 0 ≤ w j + s * u j := by
  let b (j : ι) := if w j = 0 then 1 else w j / (|u j| + 1)
  have hb (j : ι) : 0 < b j := by
    unfold b
    split
    · exact one_pos
    · rename_i h
      exact div_pos ((hw j).lt_of_ne (Ne.symm h)) (by positivity)
  obtain ⟨s, hs, hmin⟩ := (insert (1 : ℝ) (univ.image b)).exists_min_image id (by simp)
  have hpos : 0 < s := by
    rcases mem_insert.mp hs with rfl | hs
    · exact one_pos
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hs
      exact hb j
  refine ⟨s, hpos, fun j => ?_⟩
  by_cases hj : w j = 0
  · exact add_nonneg (hw j) (mul_nonneg hpos.le (hu j hj))
  have h : s ≤ w j / (|u j| + 1) := by
    simpa [b, hj] using hmin (b j) (mem_insert_of_mem (mem_image_of_mem b (mem_univ j)))
  have h' := (le_div_iff₀ (by positivity : 0 < |u j| + 1)).mp h
  nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (u j)) hpos.le]

private lemma pair_sum {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq ι]
    (p q : J → ι) (l : J → ℝ) (f : ι → ℝ) :
    (∑ j, (∑ i, l i * ((if p i = j then 1 else 0) - (if q i = j then 1 else 0))) * f j) =
      ∑ i, l i * (f (p i) - f (q i)) := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [mul_sub, sub_mul, sum_sub_distrib, ite_mul, mul_ite]


/-- P3: the dual point. Every monomial with positive weight is maximal in its block at `x`. -/
lemma exists_dual {n : ℕ} {ι I : Type} [Fintype ι] [DecidableEq I]
    (blk : ι → I) (a : ι → Fin n → ℕ) (c : ι → ℝ) (β : Fin n → ℤ) (w : ι → ℝ)
    (hw : w ∈ Wt blk a β) (hopt : ∀ w' ∈ Wt blk a β, ∑ j, w' j * c j ≤ ∑ j, w j * c j) :
    ∃ x : Fin n → ℝ, ∀ j j', blk j' = blk j → 0 < w j →
      c j' + ∑ k, (a j' k : ℝ) * x k ≤ c j + ∑ k, (a j k : ℝ) * x k := by
  classical
  let J := {p : ι × ι // blk p.1 = blk p.2 ∧ 0 < w p.2}
  let p : J → ι := fun i => i.val.1
  let q : J → ι := fun i => i.val.2
  let R (i : J) : (Fin n → ℝ) × ℝ × Bool :=
    (fun k => (a (p i) k : ℝ) - (a (q i) k : ℝ), c (q i) - c (p i), false)
  by_cases hs : ∃ x : Fin n → ℝ, ∀ i : J, Mo181578Motzkin.satRow (R i) x
  · obtain ⟨x, hx⟩ := hs
    refine ⟨x, fun j j' he hp => ?_⟩
    have h := hx ⟨(j', j), he, hp⟩
    simp only [Mo181578Motzkin.satRow, R, p, q, Bool.false_eq_true, if_false, sub_mul, sum_sub_distrib] at h
    linarith
  obtain ⟨l, hl, ha, hc⟩ := Mo181578Motzkin.motzkin_complete n R hs
  have hneg : ∑ i, l i * (c (q i) - c (p i)) < 0 := by
    rcases hc with h | ⟨⟨i, hi, _⟩, _⟩
    · exact h
    · simp [R] at hi
  let u (j : ι) := ∑ i, l i * ((if p i = j then 1 else 0) - (if q i = j then 1 else 0))
  have hu (j : ι) (hj : w j = 0) : 0 ≤ u j := by
    refine sum_nonneg fun i _ => mul_nonneg (hl i) ?_
    have hne : q i ≠ j := by
      intro he
      have h : 0 < w (q i) := i.property.2
      rw [he, hj] at h
      exact lt_irrefl _ h
    simp [hne]
    split <;> simp
  have hb (j : ι) : ∑ t with blk t = blk j, u t = 0 := by
    rw [sum_filter]
    let f (t : ι) : ℝ := if blk t = blk j then 1 else 0
    have h := pair_sum p q l f
    have hz : ∑ i, l i * (f (p i) - f (q i)) = 0 := by
      apply sum_eq_zero
      intro i _
      have he : blk (p i) = blk (q i) := i.property.1
      simp [f, he]
    simpa [u, f, mul_ite] using h.trans hz
  have he (k : Fin n) : ∑ t, u t * (a t k : ℝ) = 0 :=
    (pair_sum p q l fun t => (a t k : ℝ)).trans (ha k)
  have hv : 0 < ∑ t, u t * c t := by
    unfold u
    rw [pair_sum]
    simp only [mul_sub, sum_sub_distrib] at hneg ⊢
    linarith
  obtain ⟨s, hpos, hstep⟩ := positive_step w u hw.1 hu
  have hwt : (fun j => w j + s * u j) ∈ Wt blk a β := by
    refine ⟨hstep, fun j => ?_, fun k => ?_⟩
    · rw [sum_add_distrib, ← mul_sum, hb, hw.2.1, mul_zero, add_zero]
    · simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, he, hw.2.2, mul_zero, add_zero]
  have h := hopt _ hwt
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at h
  linarith [mul_pos hpos hv]

-- The preceding lemmas are from K02_dual.
private lemma compress_weights {n : ℕ} {ι : Type} (S : Finset ι) (A : ι → Fin n → ℝ)
    (w : ι → ℝ) (hw : ∀ j ∈ S, 0 ≤ w j) (hs : ∑ j ∈ S, w j = (n : ℝ) + 2) :
    ∃ z : ι → ℝ, (∀ j, 0 ≤ z j) ∧ (∀ j, j ∉ S → z j = 0) ∧
      (∑ j ∈ S, z j = (n : ℝ) + 2) ∧
      (∀ k, ∑ j ∈ S, z j * A j k = ∑ j ∈ S, w j * A j k) ∧
      ∃ v ∈ S, 1 < z v := by
  classical
  let r := (n : ℝ) + 2
  have hr : 0 < r := by unfold r; positivity
  let b (j : ι) := w j / r
  have hb : ∑ j ∈ S, b j = 1 := by
    unfold b
    rw [← sum_div, hs, div_self hr.ne']
  let P := ∑ j ∈ S, b j • A j
  have hp : P ∈ convexHull ℝ (A '' (S : Set ι)) :=
    (convex_convexHull ℝ _).sum_mem (fun j hj => div_nonneg (hw j hj) hr.le) hb
      (fun j hj => subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
  obtain ⟨J, inst, X, μ, hX, hind, hμ, hsum, hP⟩ := eq_pos_convex_span_of_mem_convexHull hp
  have hcard : Fintype.card J ≤ n + 1 := by
    apply hind.card_le_finrank_succ.trans
    apply Nat.add_le_add_right
    simpa [Module.finrank_pi] using (vectorSpan ℝ (Set.range X)).finrank_le
  have hlarge : ∃ i, 1 < r * μ i := by
    by_contra! h
    have hle := sum_le_sum (s := univ) (fun i _ => h i)
    rw [← mul_sum, hsum, mul_one, sum_const, card_univ, nsmul_eq_mul, mul_one] at hle
    have hc : (Fintype.card J : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcard
    unfold r at hle
    linarith
  have hmap (i : J) : ∃ j ∈ S, A j = X i := hX ⟨i, rfl⟩
  choose g hg he using hmap
  let z (j : ι) := ∑ i, if g i = j then r * μ i else 0
  have hn (j : ι) : 0 ≤ z j := by
    apply sum_nonneg
    intro i _
    split
    · exact mul_nonneg hr.le (hμ i).le
    · exact le_rfl
  have htrans (f : ι → ℝ) : ∑ j ∈ S, z j * f j = ∑ i, r * μ i * f (g i) := by
    unfold z
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_ite_eq_of_mem S (g i) _ (hg i)
  refine ⟨z, hn, fun j hj => ?_, ?_, fun k => ?_, ?_⟩
  · apply sum_eq_zero
    intro i _
    have hne : g i ≠ j := fun h => hj (h ▸ hg i)
    exact if_neg hne
  · simpa [← mul_sum, hsum, r] using htrans (fun _ => 1)
  · rw [htrans]
    have hk := congrFun hP k
    simp [P, Pi.smul_apply, smul_eq_mul] at hk
    simp only [he, mul_assoc, ← mul_sum, hk, b]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [← mul_assoc, mul_div_cancel₀ _ hr.ne']
  · obtain ⟨i, hi⟩ := hlarge
    refine ⟨g i, hg i, hi.trans_le ?_⟩
    apply le_trans _ (single_le_sum (f := fun t => if g t = g i then r * μ t else 0)
      (s := univ) (fun t _ => ?_) (mem_univ i))
    · simp
    · split
      · exact mul_nonneg hr.le (hμ t).le
      · exact le_rfl

private lemma mix_weights {ι : Type} [Fintype ι] (S : Finset ι) (w z : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hS : ∀ j ∈ S, 0 < w j) (hz : ∀ j, 0 ≤ z j)
    (v : ι) (hv : v ∈ S) (hbig : 1 < z v) :
    ∃ u : ι → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ j, 0 < u j ↔ 0 < w j) ∧ 1 < u v ∧
      (∀ f : ι → ℝ, (∑ j ∈ S, z j * f j = ∑ j ∈ S, w j * f j) →
        ∑ j, u j * f j = ∑ j, w j * f j) := by
  classical
  have hvp : 0 < z v := zero_lt_one.trans hbig
  let s := (z v - 1) / (2 * z v)
  have hs : 0 < s := div_pos (sub_pos.mpr hbig) (by positivity)
  have hs' : s < 1 := (div_lt_iff₀ (by positivity : 0 < 2 * z v)).mpr (by linarith)
  let u (j : ι) := if j ∈ S then (1 - s) * z j + s * w j else w j
  have hu (j : ι) (hj : j ∈ S) : 0 < u j := by
    simp only [u, if_pos hj]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs'.le) (hz j)) (mul_pos hs (hS j hj))
  refine ⟨u, fun j => ?_, fun j => ?_, ?_, fun f hf => ?_⟩
  · by_cases hj : j ∈ S
    · exact (hu j hj).le
    · simpa [u, hj] using hw j
  · by_cases hj : j ∈ S
    · exact iff_of_true (hu j hj) (hS j hj)
    · simp [u, hj]
  · have hmul : s * (2 * z v) = z v - 1 := div_mul_cancel₀ _ (by positivity)
    simp only [u, if_pos hv]
    linarith [mul_pos hs (hS v hv)]
  · have hsub : ∑ j ∈ S, u j * f j = ∑ j ∈ S, w j * f j := by
      calc
        _ = ∑ j ∈ S, ((1 - s) * (z j * f j) + s * (w j * f j)) := by
          exact sum_congr rfl fun j hj => by simp only [u, if_pos hj, add_mul, mul_assoc]
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf]; ring
    rw [← sum_filter_add_sum_filter_not univ (fun j => j ∈ S) (fun j => u j * f j),
      ← sum_filter_add_sum_filter_not univ (fun j => j ∈ S) (fun j => w j * f j)]
    have he : univ.filter (fun j => j ∈ S) = S := by ext; simp
    rw [he, hsub]
    congr 1
    exact sum_congr rfl fun j hj => by simp [u, (mem_filter.mp hj).2]


/-- P4: re-weighting inside one block (Caratheodory): same exponent sum, same positive weights,
same value, and some monomial of the block of `j₀` has weight more than one. -/
lemma exists_heavy {n : ℕ} {ι I : Type} [Fintype ι] [DecidableEq I]
    (blk : ι → I) (a : ι → Fin n → ℕ) (c : ι → ℝ) (β : Fin n → ℤ) (w : ι → ℝ)
    (hw : w ∈ Wt blk a β) (x : Fin n → ℝ)
    (hx : ∀ j j', blk j' = blk j → 0 < w j →
      c j' + ∑ k, (a j' k : ℝ) * x k ≤ c j + ∑ k, (a j k : ℝ) * x k) (j₀ : ι) :
    ∃ w' ∈ Wt blk a β, (∑ j, w' j * c j = ∑ j, w j * c j) ∧ (∀ j, 0 < w' j ↔ 0 < w j) ∧
      ∃ v, blk v = blk j₀ ∧ 1 < w' v := by
  classical
  let B := univ.filter fun j => blk j = blk j₀
  let S := B.filter fun j => 0 < w j
  let A (j : ι) (k : Fin n) := (a j k : ℝ)
  have hS (j : ι) (hj : j ∈ S) : 0 < w j := (mem_filter.mp hj).2
  have hblk (j : ι) (hj : j ∈ S) : blk j = blk j₀ := (mem_filter.mp (mem_filter.mp hj).1).2
  have hs : ∑ j ∈ S, w j = (n : ℝ) + 2 := by
    unfold S
    rw [sum_filter_of_ne (fun j _ hj => (hw.1 j).lt_of_ne hj.symm)]
    exact hw.2.1 j₀
  obtain ⟨z, hz, _, hsum, ha, v, hv, hbig⟩ :=
    compress_weights S A w (fun j _ => hw.1 j) hs
  obtain ⟨u, hu, hpos, hheavy, hpres⟩ := mix_weights S w z hw.1 hS hz v hv hbig
  refine ⟨u, ⟨hu, fun j => ?_, fun k => ?_⟩, ?_, hpos, v, hblk v hv, hheavy⟩
  · have he := hpres (fun t => if blk t = blk j then 1 else 0) (by
      have h (t : ι) (ht : t ∈ S) : (if blk t = blk j then (1 : ℝ) else 0) =
          if blk j₀ = blk j then 1 else 0 := by rw [hblk t ht]
      rw [sum_congr rfl (fun t ht => congrArg (z t * ·) (h t ht)),
        sum_congr rfl (fun t ht => congrArg (w t * ·) (h t ht)), ← sum_mul, ← sum_mul, hsum, hs])
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at he
    exact he.trans (hw.2.1 j)
  · exact (hpres (fun t => A t k) (ha k)).trans (hw.2.2 k)
  · apply hpres
    let T (j : ι) := c j + ∑ k, A j k * x k
    have he (j : ι) (hj : j ∈ S) : T j = T v := by
      have hb := (hblk j hj).trans (hblk v hv).symm
      exact le_antisymm (hx v j hb (hS v hv)) (hx j v hb.symm (hS j hj))
    have hvalue (f : ι → ℝ) :
        ∑ j ∈ S, f j * c j = (∑ j ∈ S, f j) * T v -
          ∑ k, (∑ j ∈ S, f j * A j k) * x k := by
      rw [sum_mul, sum_congr rfl (fun j hj => congrArg (f j * ·) (he j hj).symm)]
      simp only [T, mul_add, mul_sum, sum_add_distrib, sum_mul, mul_assoc]
      rw [sum_comm (s := S) (t := univ)]
      ring
    rw [hvalue, hvalue, hsum, hs]
    simp only [ha]

-- The preceding lemmas are from K03_heavy.
private lemma bound_row {n : ℕ} {ι I : Type} [Fintype ι] [Fintype I] [DecidableEq I]
    {blk : ι → I} {a : ι → Fin n → ℕ} {β : Fin n → ℤ} {w : ι → ℝ}
    (hw : w ∈ Wt blk a β) (d : I → ℕ) (N : ℕ)
    (hd : ∀ j, ∑ k, a j k ≤ d (blk j)) (hN : (n + 2) * ∑ i, d i ≤ N) :
    (∀ k, 0 ≤ β k) ∧ ∑ k, β k ≤ (N : ℤ) := by
  constructor
  · intro k
    suffices (0 : ℝ) ≤ (β k : ℝ) by exact_mod_cast this
    rw [← hw.2.2 k]
    exact sum_nonneg fun j _ => mul_nonneg (hw.1 j) (by positivity)
  · suffices ∑ k, (β k : ℝ) ≤ (N : ℝ) by exact_mod_cast this
    calc
      _ = ∑ j, w j * ∑ k, (a j k : ℝ) := by
        simp only [← hw.2.2, mul_sum]
        exact sum_comm
      _ ≤ ∑ j, w j * (d (blk j) : ℝ) := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hd j) (hw.1 j)
      _ ≤ (∑ i, ((n : ℝ) + 2) * (d i : ℝ)) := by
        rw [← sum_fiberwise univ blk (fun j => w j * (d (blk j) : ℝ))]
        apply sum_le_sum
        intro i _
        rw [sum_congr rfl (fun j hj => congrArg (fun t => w j * (d t : ℝ)) (mem_filter.mp hj).2),
          ← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        by_cases h : ∃ j, blk j = i
        · obtain ⟨j, rfl⟩ := h
          exact (hw.2.1 j).le
        · have he : univ.filter (fun j => blk j = i) = ∅ := by
            ext j
            have hn : blk j ≠ i := fun e => h ⟨j, e⟩
            simp [hn]
          rw [he, sum_empty]
          positivity
      _ ≤ (N : ℝ) := by rw [← mul_sum]; exact_mod_cast hN

private lemma exchange {n : ℕ} {ι I : Type} [Fintype ι] [DecidableEq I]
    {blk : ι → I} {a : ι → Fin n → ℕ} {β : Fin n → ℤ} {w : ι → ℝ}
    (hw : w ∈ Wt blk a β) (v j : ι) (he : blk j = blk v) (hv : 1 < w v) :
    ∃ u ∈ Wt blk a (fun k => β k - (a v k : ℤ) + (a j k : ℤ)),
      (∀ t, 0 < w t → 0 < u t) ∧ 0 < u j ∧
      ∀ f : ι → ℝ, ∑ t, u t * f t = ∑ t, w t * f t - f v + f j := by
  classical
  let u (t : ι) := w t - (if v = t then 1 else 0) + (if j = t then 1 else 0)
  have hnonneg (t : ι) : 0 ≤ w t - (if v = t then 1 else 0) := by
    by_cases ht : v = t
    · subst t
      simpa using hv.le
    · simpa [ht] using hw.1 t
  have hsum (f : ι → ℝ) : ∑ t, u t * f t = ∑ t, w t * f t - f v + f j := by
    simp [u, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, ite_mul]
  refine ⟨u, ⟨fun t => ?_, fun l => ?_, fun k => ?_⟩, fun t ht => ?_, ?_, hsum⟩
  · exact add_nonneg (hnonneg t) (by split <;> simp)
  · have h := hsum (fun t => if blk t = blk l then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, he, sub_add_cancel] at h
    exact h.trans (hw.2.1 l)
  · rw [hsum (fun t => (a t k : ℝ)), hw.2.2]
    push_cast
    rfl
  · have hp : 0 < w t - (if v = t then 1 else 0) := by
      by_cases h : v = t
      · subst t
        simpa using hv
      · simpa [h] using ht
    exact add_pos_of_pos_of_nonneg hp (by split <;> simp)
  · unfold u
    rw [if_pos rfl]
    exact add_pos_of_nonneg_of_pos (hnonneg j) one_pos


/-- The key lemma. `y` is any function on exponent vectors. There is a point `x` such that for
every block some admissible row `α` has this property: each monomial that attains the row's
maximum also attains the maximum of its block at `x`. -/
theorem key {n : ℕ} {ι I : Type} [Fintype ι] [Fintype I] [DecidableEq I]
    (blk : ι → I) (a : ι → Fin n → ℕ) (c : ι → ℝ) (y : (Fin n → ℤ) → ℝ) (d : I → ℕ) (N : ℕ)
    (hd : ∀ j, ∑ k, a j k ≤ d (blk j)) (hN : (n + 2) * ∑ i, d i ≤ N) :
    ∃ x : Fin n → ℝ, ∀ j₀ : ι, ∃ (α : Fin n → ℤ) (v : ι), blk v = blk j₀ ∧
      (∀ j, blk j = blk j₀ →
        (∀ k, 0 ≤ α k + (a j k : ℤ)) ∧ ∑ k, (α k + (a j k : ℤ)) ≤ (N : ℤ)) ∧
      (∀ j, blk j = blk j₀ →
        c j + y (fun k => α k + (a j k : ℤ)) ≤ c v + y (fun k => α k + (a v k : ℤ))) ∧
      (∀ j, blk j = blk j₀ →
        c j + y (fun k => α k + (a j k : ℤ)) = c v + y (fun k => α k + (a v k : ℤ)) →
        ∀ j', blk j' = blk j₀ →
          c j' + ∑ k, (a j' k : ℝ) * x k ≤ c j + ∑ k, (a j k : ℝ) * x k) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, fun j => isEmptyElim j⟩
  | inr h =>
    obtain ⟨β, w, hw, hopt, hsup⟩ := exists_best blk a c y
    obtain ⟨x, hx⟩ := exists_dual blk a c β w hw (by
      intro u hu
      exact le_of_add_le_add_left (hopt β u hu))
    refine ⟨x, fun j₀ => ?_⟩
    obtain ⟨z, hz, hval, hpos, v, hv, hbig⟩ := exists_heavy blk a c β w hw x hx j₀
    let α (k : Fin n) := β k - (a v k : ℤ)
    let b (j : ι) (k : Fin n) := α k + (a j k : ℤ)
    have hb : b v = β := by ext k; exact sub_add_cancel _ _
    have hex (j : ι) (hj : blk j = blk j₀) :
        ∃ u ∈ Wt blk a (b j), (∀ t, 0 < w t → 0 < u t) ∧ 0 < u j ∧
          Val c y (b j) u - Val c y β w = c j + y (b j) - (c v + y (b v)) := by
      obtain ⟨u, hu, hsub, hp, hs⟩ := exchange hz v j (hj.trans hv.symm) hbig
      refine ⟨u, hu, fun t ht => hsub t ((hpos t).mpr ht), hp, ?_⟩
      unfold Val
      rw [hs c, hval, hb]
      ring
    refine ⟨α, v, hv, fun j hj => ?_, fun j hj => ?_, fun j hj he j' hj' => ?_⟩
    · obtain ⟨u, hu, _⟩ := hex j hj
      exact bound_row hu d N hd hN
    · obtain ⟨u, hu, _, _, he⟩ := hex j hj
      exact sub_nonpos.mp (he.symm.trans_le (sub_nonpos.mpr (hopt _ u hu)))
    · obtain ⟨u, hu, hsub, hp, hdiff⟩ := hex j hj
      have heq : Val c y (b j) u = Val c y β w := sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr he))
      exact hx j j' (hj'.trans hj.symm) (hsup _ u hu heq hsub hp)

end Mo181578Short

namespace Mo181578Short

open Finset
open OMA.S_mo_181578_c2

-- Includes M01_eval.
-- Includes M01_eval through M04_system.
section Evaluation

variable {n : ℕ} {f g : TropPoly n} {u : TropMon n → ℝ}

lemma value_le (m : TropMon n) (hm : m ∈ f) :
    (u m : WithBot ℝ) ≤ f.sup (fun t => (u t : WithBot ℝ)) :=
  le_sup (f := fun t => (u t : WithBot ℝ)) hm

lemma value_max (hf : f.Nonempty) (u : TropMon n → ℝ) :
    ∃ m ∈ f, f.sup (fun t => (u t : WithBot ℝ)) = u m := by
  obtain ⟨m, hm, h⟩ := f.exists_max_image u hf
  exact ⟨m, hm, le_antisymm (Finset.sup_le_iff.mpr fun t ht => WithBot.coe_le_coe.mpr (h t ht))
    (value_le m hm)⟩

lemma value_le_iff (u : TropMon n → ℝ) :
    f.sup (fun t => (u t : WithBot ℝ)) ≤ g.sup (fun t => (u t : WithBot ℝ)) ↔
      ∀ m ∈ f, ∃ t ∈ g, u m ≤ u t := by
  constructor
  · intro h m hm
    have hle := (value_le (u := u) m hm).trans h
    have hg : g.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he, sup_empty] at hle
      simp at hle
    obtain ⟨t, ht, hmax⟩ := value_max hg u
    rw [hmax] at hle
    exact ⟨t, ht, WithBot.coe_le_coe.mp hle⟩
  · intro h
    apply Finset.sup_le_iff.mpr
    intro m hm
    obtain ⟨t, ht, hmt⟩ := h m hm
    exact (WithBot.coe_le_coe.mpr hmt).trans (value_le t ht)

lemma value_lt_iff (u : TropMon n → ℝ) :
    f.sup (fun t => (u t : WithBot ℝ)) < g.sup (fun t => (u t : WithBot ℝ)) ↔
      g.Nonempty ∧ ∀ m ∈ f, ∃ t ∈ g, u m < u t := by
  constructor
  · intro h
    have hg : g.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he, sup_empty] at h
      exact (not_lt_of_ge bot_le) h
    obtain ⟨t, ht, hmax⟩ := value_max hg u
    rw [hmax] at h
    exact ⟨hg, fun m hm => ⟨t, ht, WithBot.coe_lt_coe.mp
      ((value_le (u := u) m hm).trans_lt h)⟩⟩
  · rintro ⟨hg, h⟩
    by_cases hf : f.Nonempty
    · obtain ⟨m, hm, hmax⟩ := value_max hf u
      obtain ⟨t, ht, hmt⟩ := h m hm
      rw [hmax]
      exact (WithBot.coe_lt_coe.mpr hmt).trans_le (value_le t ht)
    · obtain ⟨t, ht⟩ := hg
      rw [not_nonempty_iff_eq_empty.mp hf, sup_empty]
      exact (WithBot.bot_lt_coe (u t)).trans_le (value_le t ht)

lemma row_eval (x : Fin n → ℝ) (α : Fin n → ℤ) (m : TropMon n) :
    m.1 + (∑ k, (shift α m.2 k : ℝ) * x k) =
      monEval m x + ∑ k, (α k : ℝ) * x k := by
  simp only [shift, monEval, Int.cast_add, Int.cast_natCast, add_mul, sum_add_distrib]
  ring

lemma to_linear (S : TropSystem n) (N : ℕ) (hs : Solvable S) : LinSolvable S N := by
  obtain ⟨x, hx⟩ := hs
  refine ⟨fun β => ∑ k, (β k : ℝ) * x k, fun r hr α _ => ?_⟩
  have h := hx r hr
  have weak (f g : TropPoly n) (hfg : tropEval f x ≤ tropEval g x) :
      linEval f α (fun β => ∑ k, (β k : ℝ) * x k) ≤
        linEval g α (fun β => ∑ k, (β k : ℝ) * x k) := by
    apply (value_le_iff _).mpr
    intro m hm
    obtain ⟨t, ht, hmt⟩ := (value_le_iff (fun z => monEval z x)).mp hfg m hm
    exact ⟨t, ht, by rw [row_eval, row_eval]; exact add_le_add_left hmt _⟩
  cases e : r.2.2 <;> rw [e] at h
  case ge => exact weak _ _ h
  case eq => exact le_antisymm (weak _ _ (le_of_eq h)) (weak _ _ (ge_of_eq h))
  case gt =>
    obtain ⟨hg, hgt⟩ := (value_lt_iff (fun z => monEval z x)).mp h
    apply (value_lt_iff _).mpr
    refine ⟨hg, fun m hm => ?_⟩
    obtain ⟨t, ht, hmt⟩ := hgt m hm
    exact ⟨t, ht, by rw [row_eval, row_eval]; exact add_lt_add_left hmt _⟩

end Evaluation

section Margin

variable {n : ℕ}

lemma degree_le {f : TropPoly n} {m : TropMon n} (hm : m ∈ f) :
    ∑ k, m.2 k ≤ deg f :=
  le_sup (f := fun t => ∑ k, t.2 k) hm

lemma budget_le {S : TropSystem n} {r : TropPoly n × TropPoly n × Rel} (hr : r ∈ S) :
    deg (r.1 ∪ r.2.1) ≤ budget S := by
  let d := fun t : TropPoly n × TropPoly n × Rel => deg (t.1 ∪ t.2.1)
  have h : d r ≤ (S.map d).sum := by
    induction S with
    | nil => simp at hr
    | cons t S ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hr with h | h
      · subst t
        omega
      · have := ih h
        omega
  exact h.trans (Nat.le_mul_of_pos_left _ (by omega))

lemma zero_row {S : TropSystem n} {r : TropPoly n × TropPoly n × Rel} {N : ℕ}
    (hN : budget S ≤ N) (hr : r ∈ S) :
    ∀ m ∈ r.1 ∪ r.2.1, InTrunc N (shift 0 m.2) := by
  intro m hm
  have hd := (degree_le hm).trans ((budget_le hr).trans hN)
  refine ⟨fun k => by simp [shift], ?_⟩
  simp only [shift, Pi.zero_apply, zero_add]
  exact_mod_cast hd

lemma row_in_box {N : ℕ} {α : Fin n → ℤ} {m : TropMon n}
    (hd : ∑ k, m.2 k ≤ N) (ha : InTrunc N (shift α m.2)) :
    α ∈ Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ)) := by
  apply mem_Icc.mpr
  have h (k : Fin n) : (m.2 k : ℤ) ≤ N := by
    exact_mod_cast (single_le_sum (f := m.2) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans hd
  constructor
  · intro k
    have hk := ha.1 k
    change 0 ≤ α k + (m.2 k : ℤ) at hk
    change -(N : ℤ) ≤ α k
    linarith [h k]
  · intro k
    have hk := (single_le_sum (f := shift α m.2) (fun j _ => ha.1 j) (mem_univ k)).trans ha.2
    change α k + (m.2 k : ℤ) ≤ N at hk
    change α k ≤ (N : ℤ)
    linarith [Int.natCast_nonneg (m.2 k)]

lemma finite_gap {ι : Type} [Fintype ι] (P : ι → Prop) (g : ι → ℝ)
    (hp : ∀ i, P i → 0 < g i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, P i → ε ≤ g i := by
  classical
  let s := univ.filter P
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmin⟩ := s.exists_min_image g hs
    exact ⟨g i, hp i (mem_filter.mp hi).2, fun j hj => hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩
  · exact ⟨1, one_pos, fun i hi => (hs ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).elim⟩

lemma uniform_margin (S : TropSystem n) (N : ℕ) (hN : budget S ≤ N)
    (y : (Fin n → ℤ) → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin S.length, ∀ α : Fin n → ℤ,
      (∀ m ∈ S[i].1 ∪ S[i].2.1, InTrunc N (shift α m.2)) →
      ∀ m ∈ S[i].2.1, ∀ t ∈ S[i].1,
        m.1 + y (shift α m.2) < t.1 + y (shift α t.2) →
        m.1 + ε + y (shift α m.2) ≤ t.1 + y (shift α t.2) := by
  let B := Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ))
  let J := Σ i : Fin S.length, ↥B × ↥(S[i].2.1) × ↥(S[i].1)
  let gap (j : J) := j.2.2.2.val.1 + y (shift j.2.1.val j.2.2.2.val.2) -
    (j.2.2.1.val.1 + y (shift j.2.1.val j.2.2.1.val.2))
  obtain ⟨ε, hε, he⟩ := finite_gap (fun j => 0 < gap j) gap (fun _ h => h)
  refine ⟨ε, hε, fun i α ha m hm t ht hlt => ?_⟩
  have hu : m ∈ S[i].1 ∪ S[i].2.1 := mem_union_right _ hm
  have hd := (degree_le hu).trans ((budget_le (List.getElem_mem i.isLt)).trans hN)
  have hb : α ∈ B := row_in_box hd (ha m hu)
  let j : J := ⟨i, ⟨α, hb⟩, ⟨m, hm⟩, ⟨t, ht⟩⟩
  have hgap : ε ≤ t.1 + y (shift α t.2) - (m.1 + y (shift α m.2)) :=
    he j (sub_pos.mpr hlt)
  linarith

end Margin

section Transfer

variable {n : ℕ} {f g : TropPoly n}

abbrev Side (f g : TropPoly n) := ↥f ⊕ ↥g

def termOf : Side f g → TropMon n
  | .inl m => m.val
  | .inr m => m.val

noncomputable def coeffOf (δ : ℝ) : Side f g → ℝ
  | .inl m => m.val.1
  | .inr m => m.val.1 + δ

noncomputable def rowOf (δ : ℝ) (α : Fin n → ℤ) (y : (Fin n → ℤ) → ℝ)
    (j : Side f g) : ℝ :=
  coeffOf δ j + y (shift α (termOf j).2)

noncomputable def pointOf (δ : ℝ) (x : Fin n → ℝ) (j : Side f g) : ℝ :=
  coeffOf δ j + ∑ k, ((termOf j).2 k : ℝ) * x k

lemma point_right (δ : ℝ) (x : Fin n → ℝ) (m : ↥g) :
    pointOf δ x (Sum.inr m : Side f g) = monEval m.val x + δ := by
  simp only [pointOf, coeffOf, termOf, monEval]
  ring

def marginFor (r : Rel) (ε : ℝ) : ℝ :=
  match r with
  | .gt => ε
  | _ => 0

lemma transfer_row (r : Rel) (ε : ℝ) (hε : 0 < ε) (α : Fin n → ℤ)
    (y : (Fin n → ℤ) → ℝ) (x : Fin n → ℝ)
    (h : r.holds (linEval f α y) (linEval g α y))
    (hgap : ∀ m ∈ g, ∀ t ∈ f, m.1 + y (shift α m.2) < t.1 + y (shift α t.2) →
      m.1 + ε + y (shift α m.2) ≤ t.1 + y (shift α t.2))
    (δ : ℝ) (hδ : δ = marginFor r ε)
    (v : Side f g)
    (hv : ∀ j : Side f g, rowOf δ α y j ≤ rowOf δ α y v)
    (hx : ∀ j : Side f g, rowOf δ α y j = rowOf δ α y v → ∀ t : Side f g, pointOf δ x t ≤ pointOf δ x j) :
    r.holds (tropEval f x) (tropEval g x) := by
  let u := fun m : TropMon n => m.1 + y (shift α m.2)
  have dom (m : ↥g) : ∃ t : ↥f, rowOf δ α y (Sum.inr m : Side f g) ≤
      rowOf δ α y (Sum.inl t : Side f g) := by
    cases r with
    | ge =>
      obtain ⟨t, ht, hmt⟩ := (value_le_iff u).mp h m.val m.property
      exact ⟨⟨t, ht⟩, by simpa [rowOf, coeffOf, termOf, hδ, marginFor, u] using hmt⟩
    | eq =>
      obtain ⟨t, ht, hmt⟩ := (value_le_iff u).mp (ge_of_eq h) m.val m.property
      exact ⟨⟨t, ht⟩, by simpa [rowOf, coeffOf, termOf, hδ, marginFor, u] using hmt⟩
    | gt =>
      obtain ⟨t, ht, hmt⟩ := ((value_lt_iff u).mp h).2 m.val m.property
      exact ⟨⟨t, ht⟩, by simpa [rowOf, coeffOf, termOf, hδ, marginFor] using hgap m.val m.property t ht hmt⟩
  have plus : ∃ t : ↥f, rowOf δ α y (Sum.inl t : Side f g) = rowOf δ α y v := by
    cases v with
    | inl t => exact ⟨t, rfl⟩
    | inr m =>
      obtain ⟨t, ht⟩ := dom m
      exact ⟨t, le_antisymm (hv _) ht⟩
  obtain ⟨t, ht⟩ := plus
  have bound (m : ↥g) : monEval m.val x + δ ≤ monEval t.val x := by
    rw [← point_right (f := f)]
    exact hx _ ht (Sum.inr m)
  cases r with
  | ge =>
    apply (value_le_iff (fun z => monEval z x)).mpr
    exact fun m hm => ⟨t.val, t.property, by simpa [hδ, marginFor] using bound ⟨m, hm⟩⟩
  | eq =>
    apply le_antisymm
    · obtain ⟨m, hm, htm⟩ := (value_le_iff u).mp (le_of_eq h) t.val t.property
      let j : Side f g := Sum.inr ⟨m, hm⟩
      have hj : rowOf δ α y j = rowOf δ α y v := by
        apply le_antisymm (hv j)
        rw [← ht]
        simpa [j, rowOf, coeffOf, termOf, hδ, marginFor, u] using htm
      apply (value_le_iff (fun z => monEval z x)).mpr
      intro z hz
      refine ⟨m, hm, ?_⟩
      have hh := hx j hj (Sum.inl ⟨z, hz⟩)
      simpa [j, pointOf, coeffOf, termOf, hδ, marginFor, monEval] using hh
    · apply (value_le_iff (fun z => monEval z x)).mpr
      exact fun m hm => ⟨t.val, t.property, by simpa [hδ, marginFor] using bound ⟨m, hm⟩⟩
  | gt =>
    apply (value_lt_iff (fun z => monEval z x)).mpr
    refine ⟨⟨t.val, t.property⟩, fun m hm => ⟨t.val, t.property, ?_⟩⟩
    have hb := bound ⟨m, hm⟩
    change δ = ε at hδ
    linarith

end Transfer

section System

variable {n : ℕ}

abbrev Index (S : TropSystem n) := Σ i : Fin S.length, Side S[i].1 S[i].2.1

lemma side_mem {f g : TropPoly n} (t : Side f g) : termOf t ∈ f ∪ g := by
  cases t with
  | inl m => exact mem_union_left _ m.property
  | inr m => exact mem_union_right _ m.property

lemma empty_relation {f g : TropPoly n} (r : Rel) (h : ¬ Nonempty (Side f g))
    (y : (Fin n → ℤ) → ℝ) (x : Fin n → ℝ)
    (hy : r.holds (linEval f 0 y) (linEval g 0 y)) :
    r.holds (tropEval f x) (tropEval g x) := by
  have hf : f = ∅ := not_nonempty_iff_eq_empty.mp (fun ⟨m, hm⟩ =>
    h ⟨Sum.inl ⟨m, hm⟩⟩)
  have hg : g = ∅ := not_nonempty_iff_eq_empty.mp (fun ⟨m, hm⟩ =>
    h ⟨Sum.inr ⟨m, hm⟩⟩)
  simpa [hf, hg, linEval, tropEval] using hy

lemma from_linear (S : TropSystem n) (N : ℕ) (hN : budget S ≤ N)
    (hs : LinSolvable S N) : Solvable S := by
  classical
  obtain ⟨y, hy⟩ := hs
  obtain ⟨ε, hε, gap⟩ := uniform_margin S N hN y
  let δ (i : Fin S.length) := marginFor S[i].2.2 ε
  let a (j : Index S) := (termOf j.2).2
  let c (j : Index S) := coeffOf (δ j.1) j.2
  let d (i : Fin S.length) := deg (S[i].1 ∪ S[i].2.1)
  have hd (j : Index S) : ∑ k, a j k ≤ d j.1 := degree_le (side_mem j.2)
  have hb : (n + 2) * ∑ i, d i ≤ N := by
    have he : ∑ i, d i = (S.map fun r => deg (r.1 ∪ r.2.1)).sum :=
      Fin.sum_univ_fun_getElem S (fun r => deg (r.1 ∪ r.2.1))
    rw [he]
    exact hN
  obtain ⟨x, hkey⟩ := key (fun j : Index S => j.1) a c y d N hd hb
  refine ⟨x, fun r hr => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
  change S[i].2.2.holds (tropEval S[i].1 x) (tropEval S[i].2.1 x)
  have hi : S[i] ∈ S := List.getElem_mem i.isLt
  by_cases he : Nonempty (Side S[i].1 S[i].2.1)
  · obtain ⟨j₀⟩ := he
    obtain ⟨α, ⟨l, v⟩, hl, ha, hv, hx⟩ := hkey ⟨i, j₀⟩
    change l = i at hl
    subst l
    have adm : ∀ m ∈ S[i].1 ∪ S[i].2.1, InTrunc N (shift α m.2) := by
      intro m hm
      rcases mem_union.mp hm with hp | hm
      · exact ha ⟨i, Sum.inl ⟨m, hp⟩⟩ rfl
      · exact ha ⟨i, Sum.inr ⟨m, hm⟩⟩ rfl
    exact transfer_row S[i].2.2 ε hε α y x (hy _ hi α adm) (gap i α adm)
      (δ i) rfl v (fun j => hv ⟨i, j⟩ rfl) (fun j hj t => hx ⟨i, j⟩ rfl hj ⟨i, t⟩ rfl)
  · exact empty_relation S[i].2.2 he y x (hy _ hi 0 (zero_row hN hi))

lemma system_iff (S : TropSystem n) (N : ℕ) (hN : budget S ≤ N) :
    Solvable S ↔ LinSolvable S N :=
  ⟨to_linear S N, from_linear S N hN⟩

end System

section Certificates

variable {n : ℕ}

lemma negation_iff (ρ : Rel) (hp hm : TropPoly n) (x : Fin n → ℝ) :
    (¬ ρ.holds (tropEval hp x) (tropEval hm x)) ↔
      ∃ r ∈ negations ρ hp hm, r.2.2.holds (tropEval r.1 x) (tropEval r.2.1 x) := by
  cases ρ with
  | ge => simp [negations, Rel.holds]
  | gt => simp [negations, Rel.holds]
  | eq =>
    constructor
    · intro hn
      rcases ne_iff_lt_or_gt.mp hn with h | h
      · exact ⟨(hm, hp, Rel.gt), by simp [negations], h⟩
      · exact ⟨(hp, hm, Rel.gt), by simp [negations], h⟩
    · rintro ⟨r, hr, hv⟩
      simp only [negations, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ne_of_gt hv
      · exact ne_of_lt hv

lemma certificate_iff (s : TropSemialg n) (hp hm : TropPoly n) (ρ : Rel) :
    (∀ x ∈ semialgSet s, ρ.holds (tropEval hp x) (tropEval hm x)) ↔
      ∀ S ∈ s, ∀ r ∈ negations ρ hp hm, ∀ N : ℕ, budget (S ++ [r]) ≤ N →
        ¬ LinSolvable (S ++ [r]) N := by
  constructor
  · intro h S hS r hr N hN hy
    obtain ⟨x, hx⟩ := from_linear _ _ hN hy
    have hs : x ∈ semialgSet s :=
      ⟨S, hS, fun t ht => hx t (List.mem_append.mpr (Or.inl ht))⟩
    have hv := hx r (List.mem_append.mpr (Or.inr (by simp)))
    exact (negation_iff ρ hp hm x).mpr ⟨r, hr, hv⟩ (h x hs)
  · rintro h x ⟨S, hS, hx⟩
    by_contra hn
    obtain ⟨r, hr, hv⟩ := (negation_iff ρ hp hm x).mp hn
    apply h S hS r hr _ le_rfl
    apply to_linear
    refine ⟨x, fun t ht => ?_⟩
    rcases List.mem_append.mp ht with ht | ht
    · exact hx t ht
    · rw [List.mem_singleton.mp ht]
      exact hv

end Certificates

end Mo181578Short

open Mo181578Short

theorem OMA.solution : type_of% @OMA.S_mo_181578_c2.main := by
  exact ⟨@system_iff, @certificate_iff⟩
