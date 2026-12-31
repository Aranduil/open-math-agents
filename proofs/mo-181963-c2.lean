import OMAStatements.S_mo_181963_c2

namespace OMA.P_mo_181963_c2

open Filter Topology

/-! ### The abstract expansion -/

/-- The setting: `D n > 0` decreasing with `D n = A n * D (n+1) + D (n+2)`. -/
structure Sys (D : ℕ → ℝ) (A : ℕ → ℤ) : Prop where
  pos : ∀ n, 0 < D n
  dec : ∀ n, D (n + 1) < D n
  one : ∀ n, 1 ≤ A n
  recu : ∀ n, D n = A n * D (n + 1) + D (n + 2)

lemma Sys.lim {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) : Tendsto D atTop (𝓝 0) := by
  have hL := tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => (h.dec n).le)
    ⟨0, Set.forall_mem_range.2 fun n => (h.pos n).le⟩
  have h0 := ge_of_tendsto' hL fun n => (h.pos n).le
  have h3 := le_of_tendsto_of_tendsto' ((hL.comp (tendsto_add_atTop_nat 1)).add
    (hL.comp (tendsto_add_atTop_nat 2))) hL fun n => show D (n + 1) + D (n + 2) ≤ D n by
      have := le_mul_of_one_le_left (h.pos (n + 1)).le (show (1 : ℝ) ≤ A n from mod_cast h.one n)
      linarith [h.recu n]
  rwa [show ⨅ i, D i = 0 by linarith] at hL

/-- The conditions on the digits. -/
structure Adm (A : ℕ → ℤ) (d : ℕ → ℤ) : Prop where
  nn : ∀ i, 0 ≤ d i
  le : ∀ i, d i ≤ A i
  car : ∀ i, d (i + 1) = A (i + 1) → d i = 0
  even : {i : ℕ | d (2 * i) ≠ A (2 * i)}.Infinite

/-- A step: the remainder `r` splits into digit `c` and new remainder `r'`. -/
lemma sum_rem (D : ℕ → ℝ) (d : ℕ → ℤ) (β : ℝ) (r : ℕ → ℝ) (h0 : r 0 = β)
    (hs : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (n : ℕ) :
    ∑ i ∈ Finset.range n, (d i : ℝ) * ((-1) ^ i * D (i + 1)) = β - (-1) ^ n * r n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [Finset.sum_range_succ, ih, hs n, pow_succ]; ring

/-- Closed bounds for the remainders. -/
lemma bounds {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) {d : ℕ → ℤ} (hd : Adm A d) {r : ℕ → ℝ}
    (hs : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (hr : Tendsto r atTop (𝓝 0)) (n : ℕ) :
    -D (n + 1) ≤ r n ∧ r n ≤ D n := by
  have key : ∀ ε > 0, -D (n + 1) - ε ≤ r n ∧ r n ≤ D n + ε := by
    intro ε hε
    obtain ⟨M, hM, hnM⟩ := ((hr.eventually (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)).and
      (eventually_ge_atTop n)).exists
    induction hnM using Nat.decreasingInduction with
    | self => constructor <;> linarith [hM.1, hM.2, h.pos M, h.pos (M + 1)]
    | of_succ k _ ih =>
      have := hs k
      have := h.recu k
      have := mul_le_mul_of_nonneg_right (show (d k : ℝ) ≤ A k from mod_cast hd.le k)
        (h.pos (k + 1)).le
      have := mul_nonneg (show (0 : ℝ) ≤ d k from mod_cast hd.nn k) (h.pos (k + 1)).le
      constructor <;> linarith [ih.1, ih.2]
  exact ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(key ε hε).1],
    le_of_forall_pos_le_add fun ε hε => (key ε hε).2⟩

/-- A minimal remainder at an odd place is followed by a maximal one. -/
lemma up {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) {d : ℕ → ℤ} (hd : Adm A d) {r : ℕ → ℝ}
    (hs : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (hr : Tendsto r atTop (𝓝 0)) (m : ℕ)
    (hm : r (2 * m + 1) ≤ -D (2 * m + 2)) : r (2 * m + 2) = D (2 * m + 2) := by
  have := hs (2 * m + 1)
  have := mul_nonneg (show (0 : ℝ) ≤ d (2 * m + 1) from mod_cast hd.nn _) (h.pos (2 * m + 2)).le
  exact le_antisymm (bounds h hd hs hr _).2 (by linarith)

/-- The maximal remainder at an even place forces the forbidden tail. -/
lemma no_max {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) {d : ℕ → ℤ} (hd : Adm A d) {r : ℕ → ℝ}
    (hs : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (hr : Tendsto r atTop (𝓝 0)) (m : ℕ) :
    r (2 * m) ≠ D (2 * m) := by
  intro hm
  have all : ∀ k, m ≤ k → r (2 * k) = D (2 * k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hm
    | succ k _ ih =>
      have := hs (2 * k)
      have := h.recu (2 * k)
      have := mul_le_mul_of_nonneg_right (show (d (2 * k) : ℝ) ≤ A (2 * k) from mod_cast hd.le _)
        (h.pos (2 * k + 1)).le
      exact up h hd hs hr k (by linarith)
  obtain ⟨i, hne, hi⟩ := hd.even.exists_gt m
  have := all i hi.le
  have := hs (2 * i)
  have := h.recu (2 * i)
  have := (bounds h hd hs hr (2 * i + 1)).1
  have := le_of_mul_le_mul_right
    (show (A (2 * i) : ℝ) * D (2 * i + 1) ≤ d (2 * i) * D (2 * i + 1) by linarith) (h.pos _)
  exact hne (le_antisymm (hd.le _) (mod_cast this))

/-- Two different digits at the same place with the same remainder are impossible. -/
lemma no_lt {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) {d e : ℕ → ℤ} (hd : Adm A d) (he : Adm A e)
    {r s : ℕ → ℝ} (hr : ∀ n, r n = d n * D (n + 1) - r (n + 1)) (hr0 : Tendsto r atTop (𝓝 0))
    (hs : ∀ n, s n = e n * D (n + 1) - s (n + 1)) (hs0 : Tendsto s atTop (𝓝 0))
    (n : ℕ) (hrs : r n = s n) : ¬ d n < e n := by
  intro hlt
  have hne : e n ≠ 0 := by have := hd.nn n; omega
  have := hr n
  have := hs n
  have := hs (n + 1)
  have := h.recu (n + 1)
  have := (bounds h hd hr hr0 (n + 1)).1
  have := (bounds h he hs hs0 (n + 2)).1
  have := mul_le_mul_of_nonneg_right (show (d n : ℝ) + 1 ≤ e n from mod_cast hlt)
    (h.pos (n + 1)).le
  have := mul_le_mul_of_nonneg_right (show (e (n + 1) : ℝ) + 1 ≤ A (n + 1) from
    mod_cast lt_of_le_of_ne (he.le _) fun hh => hne (he.car _ hh)) (h.pos (n + 2)).le
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact no_max h hd hr hr0 (m + 1) (up h hd hr hr0 m (by linarith))
  · exact no_max h he hs hs0 (m + 2)
      (up h he hs hs0 (m + 1) (show s (2 * m + 3) ≤ -D (2 * m + 4) by linarith))

/-- The half-open range of a remainder at place `i`; `p` is the previous digit. -/
def Ran (D : ℕ → ℝ) (i : ℕ) (p : ℤ) (r : ℝ) : Prop :=
  -D (i + 1) ≤ r ∧ r ≤ D i ∧ (p ≠ 0 → r ≤ D i - D (i + 1)) ∧
  (Even i → r < D i ∧ (p ≠ 0 → r < D i - D (i + 1))) ∧ (¬ Even i → -D (i + 1) < r)

lemma step {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) (i : ℕ) (p : ℤ) (r : ℝ) (hr : Ran D i p r) :
    ∃ c : ℤ, 0 ≤ c ∧ c ≤ A i ∧ (c = A i → p = 0) ∧ Ran D (i + 1) c (c * D (i + 1) - r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  have p1 := h.pos (i + 1)
  have p2 := h.pos (i + 2)
  have d2 := h.dec (i + 1)
  have hrec := h.recu i
  have a1 := h.one i
  by_cases hi : Even i
  · obtain ⟨h4, h4'⟩ := h4 hi
    have hi' : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using hi
    by_cases hz : r < D (i + 2)
    · refine ⟨0, le_rfl, by omega, by omega, ?_⟩
      refine ⟨?_, ?_, fun hh => absurd rfl hh, fun hh => absurd hh hi', fun _ => ?_⟩ <;>
        push_cast <;> linarith
    · push Not at hz
      have f1 := Int.floor_le ((r - D (i + 2)) / D (i + 1))
      have f2 := Int.lt_floor_add_one ((r - D (i + 2)) / D (i + 1))
      have f0 : 0 ≤ ⌊(r - D (i + 2)) / D (i + 1)⌋ :=
        Int.floor_nonneg.2 (div_nonneg (by linarith) p1.le)
      generalize ⌊(r - D (i + 2)) / D (i + 1)⌋ = k at *
      rw [le_div_iff₀ p1] at f1
      rw [div_lt_iff₀ p1] at f2
      have u1 : k < A i := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (show (k : ℝ) * D (i + 1) < A i * D (i + 1) by linarith) p1.le
      refine ⟨k + 1, by omega, by omega, fun he => ?_, ?_⟩
      · by_contra hp
        have := h4' hp
        rw [← he] at hrec
        push_cast at hrec
        linarith
      · refine ⟨?_, ?_, fun _ => ?_, fun hh => absurd hh hi', fun _ => ?_⟩ <;>
          push_cast <;> linarith
  · have h5 := h5 hi
    have hi' : Even (i + 1) := by simpa [Nat.even_add_one] using hi
    by_cases hz : r ≤ D (i + 2)
    · refine ⟨0, le_rfl, by omega, by omega, ?_⟩
      refine ⟨?_, ?_, fun hh => absurd rfl hh, fun _ => ⟨?_, fun hh => absurd rfl hh⟩,
        fun hh => absurd hi' hh⟩ <;> push_cast <;> linarith
    · push Not at hz
      have f1 := Int.le_ceil ((r - D (i + 2)) / D (i + 1))
      have f2 := Int.ceil_lt_add_one ((r - D (i + 2)) / D (i + 1))
      have f0 : 0 < ⌈(r - D (i + 2)) / D (i + 1)⌉ :=
        Int.ceil_pos.2 (div_pos (by linarith) p1)
      generalize ⌈(r - D (i + 2)) / D (i + 1)⌉ = k at *
      rw [div_le_iff₀ p1] at f1
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ p1] at f2
      have u1 : k - 1 < A i := by
        exact_mod_cast lt_of_mul_lt_mul_right
          (show ((k : ℝ) - 1) * D (i + 1) < A i * D (i + 1) by linarith) p1.le
      refine ⟨k, by omega, by omega, fun he => ?_, ?_⟩
      · by_contra hp
        have := h3 hp
        rw [← he] at hrec
        linarith
      · refine ⟨?_, ?_, fun _ => ?_, fun _ => ⟨?_, fun _ => ?_⟩, fun hh => absurd hi' hh⟩ <;>
          linarith

theorem expansion {D : ℕ → ℝ} {A : ℕ → ℤ} (h : Sys D A) (β : ℝ) (h1 : -D 1 < β)
    (h2 : β < D 0 - D 1) :
    ∃! d : ℕ → ℤ, (d 0 ≠ A 0 ∧ Adm A d) ∧ Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
      (d i : ℝ) * ((-1) ^ i * D (i + 1))) atTop (𝓝 β) := by
  apply existsUnique_of_exists_of_unique
  · choose! F F1 F2 F3 F4 using step h
    let st : ℕ → ℤ × ℝ := fun n => n.rec (1, β) fun n q =>
      (F n q.1 q.2, F n q.1 q.2 * D (n + 1) - q.2)
    have hR : ∀ n, Ran D n (st n).1 (st n).2 := by
      intro n
      induction n with
      | zero =>
        have : β < D 0 := by linarith [h.pos 1]
        exact ⟨h1.le, this.le, fun _ => h2.le, fun _ => ⟨this, fun _ => h2⟩, fun _ => h1⟩
      | succ n ih => exact F4 n _ _ ih
    let d : ℕ → ℤ := fun n => (st (n + 1)).1
    let r : ℕ → ℝ := fun n => (st n).2
    have hs : ∀ n, r n = d n * D (n + 1) - r (n + 1) := fun n => (sub_sub_cancel _ _).symm
    have car : ∀ i, d (i + 1) = A (i + 1) → d i = 0 := fun i => F3 _ _ _ (hR (i + 1))
    have hr0 : Tendsto r atTop (𝓝 0) := squeeze_zero_norm (fun n => show |r n| ≤ D n from
      abs_le.2 ⟨by linarith [show -D (n + 1) ≤ r n from (hR n).1, h.dec n], (hR n).2.1⟩) h.lim
    refine ⟨d, ⟨⟨fun h0 => one_ne_zero (F3 0 _ _ (hR 0) h0), fun i => F1 i _ _ (hR i),
      fun i => F2 i _ _ (hR i), car,
      Nat.frequently_atTop_iff_infinite.1 fun hc => ?_⟩, ?_⟩⟩
    · obtain ⟨N, hN⟩ := eventually_atTop.1 hc
      simp only [not_not] at hN
      have hgap : ∀ k, N ≤ k → D (2 * N) - r (2 * N) = D (2 * k) - r (2 * k) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ k hk ih =>
          have e1 := hs (2 * k)
          have e2 := hs (2 * k + 1)
          rw [car (2 * k + 1) (hN (k + 1) (by omega)), Int.cast_zero] at e2
          rw [hN k hk] at e1
          show _ = D (2 * k + 2) - r (2 * k + 2)
          linarith [h.recu (2 * k)]
      have := ge_of_tendsto ((h.lim.sub hr0).comp (tendsto_id.const_mul_atTop' two_pos))
        ((eventually_ge_atTop N).mono fun k hk => (hgap k hk).le)
      linarith [show r (2 * N) < D (2 * N) from ((hR _).2.2.2.1 (even_two_mul N)).1]
    · have : Tendsto (fun n => (-1 : ℝ) ^ n * r n) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using hr0.norm)
      simpa [sum_rem D d β r rfl hs] using this.const_sub β
  · rintro d e ⟨⟨-, hd⟩, hds⟩ ⟨⟨-, he⟩, hes⟩
    have mk : ∀ c : ℕ → ℤ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
        (c i : ℝ) * ((-1) ^ i * D (i + 1))) atTop (𝓝 β) →
        ∃ r : ℕ → ℝ, (∀ n, r n = c n * D (n + 1) - r (n + 1)) ∧ r 0 = β ∧
          Tendsto r atTop (𝓝 0) := by
      intro c hc
      let r : ℕ → ℝ := fun n => n.rec β fun n x => c n * D (n + 1) - x
      have hs : ∀ n, r n = c n * D (n + 1) - r (n + 1) := fun n => (sub_sub_cancel _ _).symm
      refine ⟨r, hs, rfl, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
      simpa [sum_rem D c β r rfl hs] using (hc.const_sub β).norm
    obtain ⟨r, hr, r0, hr0⟩ := mk d hds
    obtain ⟨s, hs, s0, hs0⟩ := mk e hes
    have key : ∀ n, r n = s n → d n = e n := fun n x =>
      le_antisymm (not_lt.1 (no_lt h he hd hs hs0 hr hr0 n x.symm))
        (not_lt.1 (no_lt h hd he hr hr0 hs hs0 n x))
    have main : ∀ n, r n = s n := by
      intro n
      induction n with
      | zero => rw [r0, s0]
      | succ n ih =>
        have := hr n
        have := hs n
        rw [key n ih] at *
        linarith
    exact funext fun n => key n (main n)

/-! ### Continued fractions -/

open OMA.S_mo_181963_c2

lemma irr_quot {α : ℝ} (hα : Irrational α) : Irrational (1 / Int.fract α) := by
  rw [one_div]
  exact (hα.sub_intCast ⌊α⌋).inv

lemma fract_pos' {α : ℝ} (hα : Irrational α) : 0 < Int.fract α :=
  Int.fract_pos.2 (hα.ne_int _)

lemma one_lt_quot {α : ℝ} (hα : Irrational α) : 1 < 1 / Int.fract α :=
  (one_lt_div (fract_pos' hα)).2 (Int.fract_lt_one α)

lemma cq_shift (α : ℝ) (n : ℕ) :
    completeQuotient α (n + 1) = completeQuotient (1 / Int.fract α) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [completeQuotient, ih]; rfl

lemma cq_irr {α : ℝ} (hα : Irrational α) (n : ℕ) : Irrational (completeQuotient α n) := by
  induction n with
  | zero => exact hα
  | succ n ih => exact irr_quot ih

lemma conv_pos (n : ℕ) : ∀ α : ℝ, Irrational α → 1 < α → 0 < Real.convergent α n := by
  induction n with
  | zero => exact fun α _ h1 => by simpa using Int.floor_pos.2 h1.le
  | succ n ih =>
    intro α hα h1
    have h2 := ih _ (irr_quot hα) (one_lt_quot hα)
    rw [one_div] at h2
    rw [Real.convergent_succ]
    exact add_pos (mod_cast Int.floor_pos.2 h1.le) (inv_pos.2 h2)

lemma theta_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    θ α (n + 1) = -Int.fract α * θ (1 / Int.fract α) n := by
  have hc := conv_pos n _ (irr_quot hα) (one_lt_quot hα)
  have hf := (fract_pos' hα).ne'
  have key : ∀ q : ℚ, (q.num : ℝ) = q * q.den := fun q => mod_cast q.mul_den_eq_num.symm
  unfold θ
  rw [Real.convergent_succ, ← one_div (Int.fract α)]
  generalize Real.convergent (1 / Int.fract α) n = c at hc
  have h0 : (c : ℝ) ≠ 0 := mod_cast hc.ne'
  rw [key, Rat.intCast_add_den, Rat.den_inv_of_ne_zero hc.ne', Nat.cast_natAbs,
    abs_of_pos (Rat.num_pos.2 hc), key c]
  push_cast
  field_simp
  unfold Int.fract
  ring

noncomputable def Dn (α : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, Int.fract (completeQuotient α i)

lemma theta_eq (n : ℕ) : ∀ α : ℝ, Irrational α → θ α n = (-1) ^ n * Dn α (n + 1) := by
  induction n with
  | zero =>
    intro α _
    simp [θ, Dn, completeQuotient, Int.self_sub_floor]
  | succ n ih =>
    intro α hα
    rw [theta_succ hα, ih _ (irr_quot hα)]
    have : Dn α (n + 1 + 1) = Dn (1 / Int.fract α) (n + 1) * Int.fract α := by
      unfold Dn
      rw [Finset.prod_range_succ']
      simp only [cq_shift]
      rfl
    rw [this, pow_succ]; ring

lemma sys {α : ℝ} (hα : Irrational α) : Sys (Dn α) (fun n => a α (n + 1)) := by
  have hp : ∀ n, 0 < Dn α n := fun n =>
    Finset.prod_pos fun i _ => fract_pos' (cq_irr hα i)
  have hs : ∀ n, Dn α (n + 1) = Dn α n * Int.fract (completeQuotient α n) := fun n =>
    Finset.prod_range_succ _ _
  refine ⟨hp, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [hs]
    exact mul_lt_of_lt_one_right (hp n) (Int.fract_lt_one _)
  · exact Int.floor_pos.2 (one_lt_quot (cq_irr hα n)).le
  · have h2 : Int.fract (completeQuotient α (n + 1)) =
        1 / Int.fract (completeQuotient α n) - a α (n + 1) := rfl
    have hne := (fract_pos' (cq_irr hα n)).ne'
    show Dn α n = a α (n + 1) * Dn α (n + 1) + Dn α (n + 1 + 1)
    rw [hs (n + 1), h2, hs n]
    field_simp
    ring

lemma adm_iff (α : ℝ) (d : ℕ → ℤ) :
    IsAdmissible α d ↔ d 0 ≠ a α 1 ∧ Adm (fun n => a α (n + 1)) d := by
  constructor
  · intro h
    have hb : ∀ i, 0 ≤ d i ∧ d i ≤ a α (i + 1) := fun i => by
      cases i
      exacts [⟨h.zero.1, h.zero.2.le⟩, h.pos _ (Nat.succ_pos _)]
    exact ⟨h.zero.2.ne, fun i => (hb i).1, fun i => (hb i).2, fun i => h.carry _ i.succ_pos,
      h.even⟩
  · rintro ⟨h0, h⟩
    refine ⟨⟨h.nn 0, lt_of_le_of_ne (h.le 0) h0⟩, fun i _ => ⟨h.nn i, h.le i⟩,
      fun i hi he => ?_, h.even⟩
    cases i with
    | zero => exact absurd hi (lt_irrefl 0)
    | succ i => exact h.car i he

end OMA.P_mo_181963_c2

open OMA.P_mo_181963_c2 OMA.S_mo_181963_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_181963_c2.main := by
  intro α hα β hβ
  have := expansion (sys hα) β (by simpa [Dn, completeQuotient] using hβ.1)
    (by simp [Dn, completeQuotient]; linarith [hβ.2])
  simpa only [adm_iff, theta_eq _ α hα] using this
