import OMAReductions.R_recaman_witness_descent_R3

-- Credit: @PythonProgrammer77
-- Uses the record and area lemmas of recaman-witness-descent.R3 (#399750).
-- The questions left here concern return shapes only. There is no global
-- suffix estimate among the hypotheses.
namespace OMA.R_recaman_witness_descent_R3_H2_R1
open OMA.S_recaman_witness_descent Finset
open OMA.R_recaman_witness_descent_R3

/-- A return to a slack-one record on which every ascent is marked
cannot have a valley deeper than one. This would follow from the
separate straight-fall conjecture by considering its first ascent. -/
def H1 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ r t : ℕ, r < t →
    (∀ i ≤ r, W u i ≤ D u i) →
    (∀ i ≤ r, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i ≤ r, u i ≤ u r) → D u r = W u r + 1 →
    u t = u r → (∀ i, r < i → i < t → u i < u r) →
    (∀ i, r ≤ i → i < t → u (i+1) = u i + 1 → HasWitness u i) →
    t = r + 2

/-- A witnessed departure from a previously visited maximum at slack two
comes after --++ from a tie. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ t : ℕ,
    (∀ i ≤ t, W u i ≤ D u i) →
    (∀ i ≤ t, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i ≤ t, u i ≤ u t) → D u t = W u t + 2 → HasWitness u t →
    (∃ i < t, u i = u t) →
    ∃ r, t = r+4 ∧ W u r = D u r ∧ u r = u t ∧
      u (r+1) = u t-1 ∧ u (r+2) = u t-2 ∧ u (r+3) = u t-1

/-- At a strict record at slack two, rule out four consecutive unit
dips followed by a rise to the record and a witnessed departure. -/
def H3 : Prop :=
  ∀ (u : ℕ → ℤ), IsWalk u → ∀ r : ℕ,
    (∀ i ≤ r+9, W u i ≤ D u i) →
    (∀ i ≤ r+9, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j)) →
    (∀ i < r+9, u i < u (r+9)) → D u (r+9) = W u (r+9) + 2 →
    u r = u (r+2) → u r = u (r+4) → u r = u (r+6) →
    u r = u (r+8) → ¬HasWitness u (r+9)

variable {u : ℕ → ℤ}

/-- A return of area cost at most three has to end with a unit dip.
A longer last dip already costs at least 1 + 2 + 1. -/
lemma peel (hu : IsWalk u) {j t : ℕ} (jt : j < t) (eq : u j = u t)
    (peak : ∀ i ≤ t, u i ≤ u t)
    (cost : -3 ≤ ∑ k ∈ Ico j t, (u k - u j)) :
    ∃ r, t = r+2 ∧ j ≤ r ∧ u r = u t ∧
      (∑ k ∈ Ico j t, (u k - u j)) = (∑ k ∈ Ico j r, (u k - u j)) - 1 := by
  have ht : j+2 ≤ t := by
    by_contra! h
    rw [show t = j+1 by omega] at eq
    have := hu j
    omega
  obtain ⟨r, hr⟩ : ∃ r, t = r+2 := ⟨t-2, by omega⟩
  subst t
  have jr : j ≤ r := by omega
  have a : u (r+1) = u (r+2)-1 := by
    have := peak (r+1) (by omega)
    have h : u (r+2) = u (r+1)+1 ∨ u (r+2) = u (r+1)-1 := hu (r+1)
    omega
  have b : u r = u (r+2) := by
    by_contra ne
    have h := hu r
    have d : u r = u (r+2)-2 := by omega
    obtain ⟨p, hp⟩ : ∃ p, r = p+1 := by
      have : j ≠ r := by rintro rfl; omega
      exact ⟨r-1, by omega⟩
    subst r
    have jp : j ≤ p := by
      by_contra! v
      have h' : j = p+1 := by omega
      rw [h'] at eq
      omega
    have np : ∑ k ∈ Ico j p, (u k - u j) ≤ 0 := by
      apply sum_nonpos
      intro k hk
      have := peak k (by have := mem_Ico.mp hk; omega)
      omega
    rw [sum_Ico_succ_top (show j ≤ p+1+1 by omega), sum_Ico_succ_top jr,
      sum_Ico_succ_top jp] at cost
    have := hu p
    omega
  refine ⟨r, rfl, jr, b, ?_⟩
  rw [sum_Ico_succ_top (show j ≤ r+1 by omega), sum_Ico_succ_top jr]
  omega

lemma no_four (hu : IsWalk u) {t : ℕ}
    (h₃ : H3) (safe : ∀ i ≤ t, W u i ≤ D u i)
    (good : ∀ i ≤ t, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (strict : ∀ i < t, u i < u t) (gap : D u t = W u t + 2)
    (hw : HasWitness u t) {j : ℕ} (jt : j < t) (eq : u j = u t - 1)
    (area : ∑ k ∈ Ico j t, (u k - u j) = -4) : False := by
  obtain ⟨p, pt, w⟩ := hw
  have hw' : HasWitness u t := ⟨p, pt, w⟩
  obtain ⟨rfl, down, ret⟩ := last_shape hu pt w strict
  have eqp := w.1
  have jp : j < p := by
    by_contra! hj
    rcases (show j=p ∨ j=p+1 ∨ j=p+2 by omega) with rfl | rfl | rfl
    · have := w.2
      omega
    · omega
    · rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty] at area
      omega
  rw [sum_Ico_succ_top (show j ≤ p+2 by omega), sum_Ico_succ_top (show j ≤ p+1 by omega),
    sum_Ico_succ_top jp.le] at area
  have top : ∀ i ≤ p, u i ≤ u p := fun i hi => by
    have := strict i (by omega)
    omega
  obtain ⟨q, pq, jq, uq, aq⟩ := peel hu jp (by omega) top (by omega)
  have jq' : j < q := by
    by_contra! h
    have e : Ico j q = ∅ := Ico_eq_empty_of_le h
    rw [e, sum_empty] at aq
    omega
  obtain ⟨v, qv, jv, uv, av⟩ := peel hu jq' (by omega)
    (fun i hi => by have := top i (by omega); omega) (by omega)
  have jv' : j < v := by
    by_contra! h
    rw [Ico_eq_empty_of_le h, sum_empty] at av
    omega
  obtain ⟨r, vr, jr, ur, _⟩ := peel hu jv' (by omega)
    (fun i hi => by have := top i (by omega); omega) (by omega)
  subst p q v
  exact h₃ u hu r safe good strict gap ur (ur.trans uv) ((ur.trans uv).trans uq) (((ur.trans uv).trans uq).trans ret.symm) hw'

lemma repeat_short (hu : IsWalk u) {s : ℕ}
    (h₁ : H1) (safe : ∀ i ≤ s, W u i ≤ D u i)
    (good : ∀ i ≤ s, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (peak : ∀ i ≤ s, u i ≤ u s) (gap : D u s = W u s + 1)
    (rep : ∃ i < s, u i = u s) : ∃ r, s = r+2 ∧ u r = u s := by
  let r := Nat.findGreatest (fun i => u i = u s) (s-1)
  obtain ⟨i, his, hi⟩ := rep
  have rs : r < s := by
    have : r ≤ s-1 := Nat.findGreatest_le _
    omega
  have eq : u r = u s := Nat.findGreatest_spec (P := fun i => u i = u s)
    (show i ≤ s-1 by omega) hi
  have mid : ∀ k, r < k → k < s → u k < u r := by
    intro k rk ks
    have := Nat.findGreatest_is_greatest (P := fun i => u i = u s)
      rk (show k ≤ s-1 by omega)
    have := peak k ks.le
    omega
  refine ⟨r, ?_, eq⟩
  have b := score hu rs.le
  have br := safe r rs.le
  by_cases tie : W u r = D u r
  · have sep : r+2 ≤ s := by
      by_contra! h
      rw [show s = r+1 by omega] at eq
      have := hu r
      omega
    by_contra ne
    have v₁ := mid (r+1) (by omega) (by omega)
    have v₂ := mid (r+2) (by omega) (by omega)
    have x₁ := hu r
    have x₂ : u (r+2) = u (r+1)+1 ∨ u (r+2) = u (r+1)-1 := hu (r+1)
    obtain ⟨v, hv, hm⟩ := exists_min_image (Icc r s) u ⟨r, mem_Icc.mpr ⟨le_rfl, rs.le⟩⟩
    obtain ⟨rv, vs⟩ := mem_Icc.mp hv
    have bot : ∀ k, r ≤ k → k ≤ s → u v ≤ u k :=
      fun k lo hi => hm k (mem_Icc.mpr ⟨lo, hi⟩)
    have := bot (r+2) (by omega) (by omega)
    have ar := good r rs.le tie
    obtain ⟨k, vk, ks, uk, up⟩ := crossing hu vs le_rfl (show u v < u s by omega)
    have ak := score hu (show r ≤ k by omega)
    have ck := free_gain (u := u) (i := k) (by omega)
      (low_free ar bot (by omega) ks.le (by omega))
    obtain ⟨l, kl, ls, ul, up'⟩ := crossing hu (show k+1 ≤ s by omega)
      (show u (k+1) ≤ u v + 1 by omega) (by omega)
    have al := score hu kl
    have cl := free_gain (i := l) (by omega) (low_free ar bot (by omega) ls.le (by omega))
    have cs := score hu (show l+1 ≤ s by omega)
    omega
  · apply h₁ u hu r s rs (fun k hk => safe k (by omega))
      (fun k hk => good k (by omega)) (fun k hk => by have := peak k (by omega); omega)
      (by omega) eq.symm mid
    intro k rk ks up
    by_contra no
    have := free_gain up no
    have := score hu rk
    have := score hu (show k+1 ≤ s by omega)
    omega

/-- On the --++ return the total cost for an old suffix starting d levels
lower is 4-4d. The suffixes starting inside the dip cost at most one. -/
lemma four_cost {r : ℕ} (good : ∀ j < r, 0 ≤ ∑ k ∈ Ico j r, (u k - u j))
    (top : ∀ j ≤ r, u j ≤ u r)
    (a : u (r+1) = u r-1) (b : u (r+2) = u r-2) (c : u (r+3) = u r-1)
    (j : ℕ) (hj : j < r+4) :
    -1 ≤ ∑ k ∈ Ico j (r+4), (u k - u j) ∨
      (u j = u r ∧ (∑ k ∈ Ico j (r+4), (u k - u j)) = -4) := by
  by_cases j0 : j ≤ r
  · have g : 0 ≤ ∑ k ∈ Ico j r, (u k - u j) := by
      rcases j0.eq_or_lt with e | lt
      · subst j; simp
      exact good j lt
    have nonpos : u j = u r → (∑ k ∈ Ico j r, (u k - u j)) ≤ 0 := by
      intro he
      apply sum_nonpos
      intro k hk
      have := top k (mem_Ico.mp hk).2.le
      omega
    have := top j j0
    rw [sum_Ico_succ_top (show j ≤ r+3 by omega), sum_Ico_succ_top (show j ≤ r+2 by omega),
      sum_Ico_succ_top (show j ≤ r+1 by omega), sum_Ico_succ_top j0]
    omega
  rcases (show j=r+1 ∨ j=r+2 ∨ j=r+3 by omega) with rfl|rfl|rfl
  · rw [sum_Ico_succ_top (show r+1 ≤ r+3 by omega), sum_Ico_succ_top (show r+1 ≤ r+2 by omega),
      sum_Ico_succ_top le_rfl, Ico_self, sum_empty]
    omega
  · rw [sum_Ico_succ_top (show r+2 ≤ r+3 by omega), sum_Ico_succ_top le_rfl,
      Ico_self, sum_empty]
    omega
  · rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty]
    omega

/-- Just before a marked arrival at a new record with one spare descent,
there are two spare descents. At this cut, only a --++ return can
produce cost four at the current height. One level lower, cost four is
impossible even in the strict-record case by peeling three unit dips. -/
lemma marked_cut (h₂ : H2) (h₃ : H3) (hu : IsWalk u) {t : ℕ}
    (safe : ∀ i ≤ t, W u i ≤ D u i)
    (good : ∀ i ≤ t, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (peak : ∀ i ≤ t, u i ≤ u t) (gap : D u t = W u t + 2)
    (mark : HasWitness u t) :
    let A := fun j => ∑ k ∈ Ico j t, (u k - u j)
    (∀ j < t, u j = u t → -1 ≤ A j ∨ A j = -4) ∧
    (∀ j < t, u j = u t - 1 → A j ≠ -4) ∧
    ((∃ j < t, u j = u t) → ∀ j < t, -4 ≤ A j) := by
  dsimp only
  by_cases rep : ∃ i < t, u i = u t
  · obtain ⟨r, rfl, tr, eq, a, b, c⟩ := h₂ u hu t safe good peak gap mark rep
    have bound := four_cost (good r (by omega) tr) (fun j hj => by
      have := peak j (by omega); omega) (by omega) (by omega) (by omega)
    exact ⟨fun j hj _ => by have := bound j hj; omega,
      fun j hj _ => by have := bound j hj; omega,
      fun _ j hj => by have := bound j hj; omega⟩
  · have strict : ∀ i < t, u i < u t :=
      fun i hi => lt_of_le_of_ne (peak i hi.le) (fun e => rep ⟨i, hi, e⟩)
    exact ⟨fun j hj h => (rep ⟨j, hj, h⟩).elim,
      fun _ hj h => no_four hu h₃ safe good strict gap mark hj h,
      fun e => (rep e).elim⟩

set_option maxHeartbeats 1600000 in
/-- Propagate level-specific bounds rather than an unconditional estimate
on every suffix. Costs 4 just below and 3 two levels below a record
certify global bounds of 4 and 3 respectively. -/
lemma slack_one (h₁ : H1) (h₂ : H2) (h₃ : H3) (hu : IsWalk u) (s : ℕ)
    (safe : ∀ i ≤ s, W u i ≤ D u i)
    (good : ∀ i ≤ s, W u i = D u i → ∀ j < i, 0 ≤ ∑ k ∈ Ico j i, (u k - u j))
    (peak : ∀ i ≤ s, u i ≤ u s) (gap : D u s = W u s + 1) :
    let A := fun j => ∑ k ∈ Ico j s, (u k - u j)
    (∀ j < s, u j = u s → -1 ≤ A j) ∧
    (∀ j < s, u j = u s - 1 → -1 ≤ A j ∨ A j = -4) ∧
    ((∃ j < s, u j = u s - 1 ∧ A j = -4) → ∀ j < s, -4 ≤ A j) ∧
    ((∃ j < s, u j = u s - 2 ∧ A j = -3) →
      ∀ j < s, -3 ≤ A j ∧ (u j = u s → 0 ≤ A j)) := by
  dsimp only
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases rep : ∃ i < s, u i = u s
    · obtain ⟨r, rfl, eq⟩ := repeat_short hu h₁ safe good peak gap rep
      have down : u (r+1) = u r-1 := by
        have := peak (r+1) (by omega)
        have := hu r
        omega
      have bound : ∀ j < r+2, -1 ≤ ∑ k ∈ Ico j (r+2), (u k - u j) := by
        intro j hj
        by_cases jr : j < r
        · rw [sum_Ico_succ_top (show j ≤ r+1 by omega), sum_Ico_succ_top jr.le]
          have a := peak j hj.le
          have b := score hu (show r ≤ r+2 by omega)
          have br := safe r (by omega)
          by_cases tr : W u r = D u r
          · have := good r (by omega) tr j jr
            omega
          have gr : D u r = W u r + 1 := by omega
          have mark : HasWitness u (r+1) := by
            by_contra no
            have gf := free_gain (u := u) (i := r+1) (show u (r+2) = u (r+1) + 1 by omega) no
            have := score hu (show r ≤ r+1 by omega)
            change u (r+2) + D u (r+2) - W u (r+2) > _ at gf
            omega
          obtain ⟨_, one, _, two⟩ := ih r (by omega)
            (fun i hi => safe i (by omega)) (fun i hi => good i (by omega))
            (fun i hi => by have := peak i (by omega); omega) gr
          obtain ⟨lb, same⟩ := two (bottom_key down mark) j jr
          by_cases h : u j = u r - 1
          · have := one j jr h
            omega
          omega
        rcases (show j = r ∨ j = r+1 by omega) with rfl | rfl
        · rw [sum_Ico_succ_top (show j ≤ j+1 by omega), sum_Ico_succ_top le_rfl,
            Ico_self, sum_empty]; omega
        · rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty]; omega
      exact ⟨fun j hj _ => bound j hj, fun j hj _ => Or.inl (bound j hj),
        fun _ j hj => by have := bound j hj; omega,
        fun ⟨j,hj,_,e⟩ => by have := bound j hj; omega⟩
    cases s with
    | zero => simp [W,D] at gap
    | succ t =>
      have strict : ∀ i ≤ t, u i < u (t+1) := fun i hi =>
        lt_of_le_of_ne (peak i (by omega)) (fun e => rep ⟨i, by omega, e⟩)
      have step : u (t+1) = u t + 1 := by
        have := strict t le_rfl
        have := hu t
        omega
      have pt : ∀ i ≤ t, u i ≤ u t := fun i hi => by have := strict i hi; omega
      have st := fun i (hi : i ≤ t) => safe i (by omega)
      have gt := fun i (hi : i ≤ t) => good i (by omega)
      have ⟨cw, cd⟩ := counts (u := u) t
      rw [if_neg (by omega)] at cd
      simp only [and_iff_right step] at cw
      refine ⟨fun j hj eq => (rep ⟨j,hj,eq⟩).elim, ?_⟩
      by_cases m : HasWitness u t
      · rw [if_pos m] at cw
        obtain ⟨same, one, four⟩ := marked_cut h₂ h₃ hu st gt pt (by omega) m
        dsimp only at same one four
        refine ⟨?_, ?_, ?_⟩
        · intro j hj eq
          rw [sum_Ico_succ_top (show j ≤ t by omega)]
          by_cases lt : j < t
          · have := same j lt (by omega)
            omega
          have : j = t := by omega
          subst j; simp
        · rintro ⟨i, hi, e, area⟩ j hj
          have lt : i < t := by
            by_contra! he
            have : i = t := by omega
            subst i
            simp at area
          rw [sum_Ico_succ_top (show j ≤ t by omega)]
          by_cases jl : j < t
          · have := four ⟨i, lt, by omega⟩ j jl
            have := pt j jl.le
            omega
          have : j = t := by omega
          subst j; simp
        · rintro ⟨i, hi, e, area⟩
          have lt : i < t := lt_of_le_of_ne (by omega) (by rintro rfl; omega)
          rw [sum_Ico_succ_top lt.le] at area
          exact (one i lt (by omega) (by omega)).elim
      · rw [if_neg m] at cw
        obtain ⟨same, _, four, _⟩ := ih t (by omega) st gt pt (by omega)
        have near : ∀ j < t+1, u j = u (t+1)-1 →
            -1 ≤ ∑ k ∈ Ico j (t+1), (u k - u j) := by
          intro j hj eq
          rw [sum_Ico_succ_top (show j ≤ t by omega)]
          by_cases jl : j < t
          · have := same j jl (by omega)
            omega
          have : j = t := by omega
          subst j; simp
        refine ⟨fun j hj e => Or.inl (near j hj e), ?_, ?_⟩
        · rintro ⟨i, hi, e, a⟩
          have := near i hi e
          omega
        · rintro ⟨i, hi, e, a⟩ j hj
          have lt : i < t := lt_of_le_of_ne (by omega) (by rintro rfl; omega)
          rw [sum_Ico_succ_top lt.le] at a
          have sj := strict j (by omega)
          rw [sum_Ico_succ_top (show j ≤ t by omega)]
          by_cases jl : j < t
          · have := four ⟨i, lt, by omega, by omega⟩ j jl
            by_cases eq : u j = u t
            · have := same j jl eq
              omega
            omega
          have : j = t := by omega
          subst j; simp [step]

theorem main : H1 → H2 → H3 → OMA.R_recaman_witness_descent_R3.H2 := by
  intro h₁ h₂ h₃ u hu s safe good peak gap
  obtain ⟨_, one, _, two⟩ := slack_one h₁ h₂ h₃ hu s safe good peak gap
  dsimp only at one two
  constructor
  · rintro ⟨i, hi, h, a⟩
    have := one i hi h
    omega
  · intro key j hj
    obtain ⟨lb, z⟩ := two key j hj
    have := peak j hj.le
    omega

end OMA.R_recaman_witness_descent_R3_H2_R1
