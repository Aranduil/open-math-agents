import OMAReductions.R_oeis_a365367_R1_H4_R1

-- Reduction oeis-a365367.R1.H4.R1.H4.R2 of step oeis-a365367.R1.H4.R1.H4
-- Credit: @kumagi

/-!
# Real geometric progressions and alternating parity

After four rounded steps the initial class 81b+76 becomes 625b+588.
If the integer recurrence avoids multiples of three, its parity alternates.
A single real geometric progression stays within 1/2 of all its terms.
Conversely even the larger open radius 5/8 forces the same integers:
the discrepancy 3v - 5u is odd, strictly between -5 and 5, and cannot
be ±3 since 3 does not divide u.
-/

namespace OMA.R_oeis_a365367_R1_H4_R1_H4_R2

open OMA.S_oeis_a365367

-- Source: reductions/oeis-a365367.R1.H4.R1.H4.R1.lean, lines 22–65.
-- Credit: @mushfique-dgist for the four private rounding lemmas below.
private lemma round_five_thirds (c : ℕ) :
    round ((5 / 3 : ℚ) * (c : ℚ)) = (((5 * c + 1) / 3 : ℕ) : ℤ) := by
  rw [round_eq]
  apply Int.floor_eq_iff.mpr
  have h1 : 3 * ((5 * c + 1) / 3) ≤ 5 * c + 1 := Nat.mul_div_le (5 * c + 1) 3
  have h2 : 5 * c + 1 < 3 * ((5 * c + 1) / 3 + 1) := by
    have := Nat.div_add_mod (5 * c + 1) 3
    have := Nat.mod_lt (5 * c + 1) (by decide : 0 < 3)
    omega
  constructor
  · have : (((5 * c + 1) / 3 : ℕ) : ℚ) ≤ (5 / 3 : ℚ) * (c : ℚ) + 1 / 2 := by
      have hq : 6 * ((5 * c + 1) / 3) ≤ 10 * c + 3 := by omega
      have hqr : (6 : ℚ) * (((5 * c + 1) / 3 : ℕ) : ℚ) ≤ 10 * (c : ℚ) + 3 := by exact_mod_cast hq
      linarith
    exact_mod_cast this
  · have : (5 / 3 : ℚ) * (c : ℚ) + 1 / 2 < (((5 * c + 1) / 3 : ℕ) : ℚ) + 1 := by
      have hq : 10 * c + 3 < 6 * (((5 * c + 1) / 3) + 1) := by omega
      have hqr : 10 * (c : ℚ) + 3 < (6 : ℚ) * ((((5 * c + 1) / 3 : ℕ) : ℚ) + 1) := by exact_mod_cast hq
      linarith
    exact_mod_cast this

private lemma iter_eq (n j : ℕ) :
    f^[j + 1] (n : ℚ) = (5 / 3 : ℚ) * (((fun c => (5 * c + 1) / 3)^[j] n : ℕ) : ℚ) := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    show f (n : ℚ) = (5 / 3 : ℚ) * (n : ℚ)
    unfold f
    rw [round_natCast, Int.cast_natCast]
  | succ j ih =>
    rw [show j + 1 + 1 = (j + 1) + 1 from rfl, Function.iterate_succ_apply', ih]
    show f ((5 / 3 : ℚ) * (((fun c => (5 * c + 1) / 3)^[j] n : ℕ) : ℚ)) = _
    unfold f
    rw [round_five_thirds, Int.cast_natCast, Function.iterate_succ_apply']

private lemma g_ge (c : ℕ) : c ≤ (5 * c + 1) / 3 := by omega

private lemma iter_ge (j n : ℕ) : n ≤ (fun c => (5 * c + 1) / 3)^[j] n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (g_ge n).trans (ih ((5 * n + 1) / 3))

private theorem integral_iff (n j : ℕ) : (f^[j+1] (n : ℚ)).den = 1 ↔
    ((fun c : ℕ => (5*c+1)/3)^[j] n) % 3 = 0 := by
  rw [iter_eq]
  generalize ((fun c : ℕ => (5*c+1)/3)^[j] n) = a
  constructor
  · intro h
    obtain ⟨z,hz⟩ : ∃ z : ℤ, (z : ℚ) = 5/3 * (a : ℚ) :=
      ⟨_, (Rat.den_eq_one_iff _).mp h⟩
    have he : 3 * z = 5 * (a : ℤ) := by
      have hq : 3 * (z : ℚ) = 5 * (a : ℚ) := by linarith
      exact_mod_cast hq
    omega
  · intro h
    obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero h
    rw [show (5 : ℚ)/3 * ((3*q : ℕ) : ℚ) = ((5*q : ℕ) : ℚ) by push_cast; ring]
    exact Rat.den_natCast _

private theorem tail_start (b : ℕ) :
    (fun c : ℕ => (5*c+1)/3)^[4] (81*b+76) = 625*b+588 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  omega

private theorem tail_iff (b : ℕ) :
    (∃ m : ℕ, (f^[m] ((81*b+76 : ℕ) : ℚ)).den = 1 ∧
      ((81*b+76 : ℕ) : ℚ) < f^[m] ((81*b+76 : ℕ) : ℚ)) ↔
    ∃ i : ℕ, ((fun c : ℕ => (5*c+1)/3)^[i] (625*b+588)) % 3 = 0 := by
  constructor
  · rintro ⟨m,hm,hlt⟩
    cases m with
    | zero => exact (lt_irrefl _ hlt).elim
    | succ j =>
      rw [integral_iff] at hm
      have hj : 4 ≤ j := by
        by_contra! hj
        interval_cases j <;>
          simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hm <;> omega
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.add_comm, Function.iterate_add_apply, tail_start] at hm
      exact ⟨i,hm⟩
  · rintro ⟨i,hi⟩
    refine ⟨i+4+1, ?_, ?_⟩
    · rw [integral_iff, Function.iterate_add_apply, tail_start]
      exact hi
    · rw [iter_eq]
      have hg := iter_ge (i+4) (81*b+76)
      have hq : ((81*b+76 : ℕ) : ℚ) ≤
          (((fun c : ℕ => (5*c+1)/3)^[i+4] (81*b+76) : ℕ) : ℚ) := by exact_mod_cast hg
      have hp : (0 : ℚ) < ((81*b+76 : ℕ) : ℚ) := by positivity
      linarith

/-- A real shadow for any sequence with bounded one-step errors. -/
def H1 : Prop :=
  ∀ u : ℕ → ℝ, (∀ i, |3 * u (i+1) - 5 * u i| ≤ 1) →
    ∃ x : ℝ, ∀ i : ℕ, |(5/3 : ℝ)^i * x - u i| ≤ 1/2

/-- The open geometric problem. The allowed centres are fixed residue
classes modulo six depending just on the parity of b+i. -/
def H2 : Prop :=
  ∀ (b : ℕ) (x : ℝ), |x - ((625*b+588 : ℕ) : ℝ)| ≤ 1/2 →
    ∃ i : ℕ, ∀ c : ℕ, c % 3 ≠ 0 → c % 2 = (b+i) % 2 →
      5/8 ≤ |(5/3 : ℝ)^i * x - c|

theorem shadow : H1 := by
  intro u hu
  let a := fun i : ℕ => (u i - 1/2) / (5/3 : ℝ)^i
  let d := fun i : ℕ => (u i + 1/2) / (5/3 : ℝ)^i
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro i
    have hi := (abs_le.mp (hu i)).1
    unfold a
    rw [pow_succ, mul_comm _ (5/3 : ℝ), ← div_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have hd : Antitone d := by
    apply antitone_nat_of_succ_le
    intro i
    have hi := (abs_le.mp (hu i)).2
    unfold d
    rw [pow_succ, mul_comm _ (5/3 : ℝ), ← div_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have had : ∀ i j, a i ≤ d j := by
    intro i j
    refine le_trans (ha (le_max_left i j)) (le_trans ?_ (hd (le_max_right i j)))
    unfold a d
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hbd : BddAbove (Set.range a) := ⟨d 0, by
    rintro _ ⟨i,rfl⟩
    exact had i 0⟩
  refine ⟨⨆ i, a i, fun i => ?_⟩
  have hlo : a i ≤ ⨆ j, a j := le_ciSup hbd i
  have hhi : (⨆ j, a j) ≤ d i := ciSup_le (fun j => had j i)
  have hp : 0 < (5/3 : ℝ)^i := by positivity
  have hl := (div_le_iff₀ hp).mp hlo
  have hh := (le_div_iff₀ hp).mp hhi
  rw [abs_le]
  constructor <;> linarith

private theorem rigid_step {u v : ℕ} {y : ℝ} (h3 : u % 3 ≠ 0) (hp : u % 2 ≠ v % 2)
    (ha : |y - u| < 5/8) (hb : |5/3 * y - v| < 5/8) : v = (5*u+1)/3 := by
  obtain ⟨hal,hah⟩ := abs_lt.mp ha
  obtain ⟨hbl,hbh⟩ := abs_lt.mp hb
  have h₁ : 3 * (v : ℝ) < 5 * (u : ℝ) + 5 := by linarith
  have h₂ : 5 * (u : ℝ) < 3 * (v : ℝ) + 5 := by linarith
  have h₃ : 3 * v < 5 * u + 5 := by exact_mod_cast h₁
  have h₄ : 5 * u < 3 * v + 5 := by exact_mod_cast h₂
  have hr : u%6 = 1 ∨ u%6 = 2 ∨ u%6 = 4 ∨ u%6 = 5 := by omega
  have hv : v%2 = 0 ∨ v%2 = 1 := by omega
  rcases hr with h|h|h|h <;> rcases hv with h'|h' <;> omega

private theorem force_centres (b j : ℕ) (x r : ℝ)
    (hx : |x - ((625*b+588 : ℕ) : ℝ)| ≤ 1/2)
    (h : ∀ i ≤ j, ∃ v : ℕ, v%3 ≠ 0 ∧ v%2 = (b+i)%2 ∧
      |(5/3 : ℝ)^i*x-v| < 5/8 ∧ |(5/3 : ℝ)^i*x-v| ≤ r) :
    let u := fun i : ℕ => (fun c : ℕ => (5*c+1)/3)^[i] (625*b+588)
    ∀ i ≤ j, u i % 3 ≠ 0 ∧ u i % 2 = (b+i) % 2 ∧
      |(5/3 : ℝ)^i * x - u i| < 5/8 ∧ |(5/3 : ℝ)^i * x - u i| ≤ r := by
  let u := fun i : ℕ => (fun c : ℕ => (5*c+1)/3)^[i] (625*b+588)
  show ∀ i ≤ j, u i % 3 ≠ 0 ∧ u i % 2 = (b+i) % 2 ∧
      |(5/3 : ℝ)^i * x - u i| < 5/8 ∧ |(5/3 : ℝ)^i * x - u i| ≤ r
  intro i hi
  induction i with
  | zero =>
    obtain ⟨v,hv,hp,he,her⟩ := h 0 hi
    rw [pow_zero, one_mul] at he her
    have h0 : v = 625*b+588 := by
      obtain ⟨hl,hr⟩ := abs_le.mp hx
      obtain ⟨hl',hr'⟩ := abs_lt.mp he
      have hp0 : v < 625*b+588+2 := by
        have : (v : ℝ) < ((625*b+588 : ℕ) : ℝ)+2 := by linarith
        exact_mod_cast this
      have hp1 : 625*b+588 < v+2 := by
        have : ((625*b+588 : ℕ) : ℝ) < (v : ℝ)+2 := by linarith
        exact_mod_cast this
      omega
    change (625*b+588)%3 ≠ 0 ∧ (625*b+588)%2 = _ ∧ _
    refine ⟨by omega, by omega, ?_⟩
    simpa [u, h0] using And.intro he her
  | succ i ih =>
    obtain ⟨h3,hpar,ha,_⟩ := ih (by omega)
    obtain ⟨v,hv,hp,he,her⟩ := h (i+1) hi
    have h' : v = (5 * u i + 1)/3 := by
      apply rigid_step h3 (by omega) ha
      rwa [pow_succ', mul_assoc] at he
    have hvu : v = u (i+1) := by
      unfold u
      rw [Function.iterate_succ_apply']
      exact h'
    rw [← hvu]
    exact ⟨hv,hp,he,her⟩

/-- Every integer hit yields a uniform finite escape time for an entire
interval, even when the allowed windows are widened to radius 5/8. -/
theorem uniform_gap (b j : ℕ)
    (hit : ((fun c : ℕ => (5*c+1)/3)^[j] (625*b+588)) % 3 = 0)
    (x : ℝ) (hx : |x - ((625*b+588 : ℕ) : ℝ)| ≤ 1/2) :
    ∃ i ≤ j, ∀ c : ℕ, c % 3 ≠ 0 → c % 2 = (b+i) % 2 →
      5/8 ≤ |(5/3 : ℝ)^i * x - c| := by
  by_contra! h
  have key := force_centres b j x (5/8) hx (by
    intro i hi
    obtain ⟨v,hv,hp,he⟩ := h i hi
    exact ⟨v,hv,hp,he,he.le⟩)
  exact (key j le_rfl).1 hit

theorem necessary (h : OMA.R_oeis_a365367_R1_H4_R1.H4) : H2 := by
  intro b x hx
  obtain ⟨j,hj⟩ := (tail_iff b).mp (h _ (by omega) (by omega))
  obtain ⟨i,_,hi⟩ := uniform_gap b j hj x hx
  exact ⟨i,hi⟩

private theorem step_error {a d : ℕ} (hs : d = (5*a+1)/3) :
    |3*(d : ℝ) - 5*(a : ℝ)| ≤ 1 := by
  have hlo : 5*a ≤ 3*d+1 := by omega
  have hhi : 3*d ≤ 5*a+1 := by omega
  have hl : 5*(a : ℝ) ≤ 3*(d : ℝ)+1 := by exact_mod_cast hlo
  have hh : 3*(d : ℝ) ≤ 5*(a : ℝ)+1 := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

/-- The finite survivor set at radius 1/2 is either empty or exactly
one closed interval, given by the last window. Its length is (3/5)^j. -/
theorem last_window (b j : ℕ) (x : ℝ) :
    let u := fun i : ℕ => (fun c : ℕ => (5*c+1)/3)^[i] (625*b+588)
    (|x - ((625*b+588 : ℕ) : ℝ)| ≤ 1/2 ∧
      ∀ i ≤ j, ∃ c : ℕ, c%3 ≠ 0 ∧ c%2 = (b+i)%2 ∧ |(5/3 : ℝ)^i*x-c| ≤ 1/2) ↔
    ((∀ i ≤ j, u i % 3 ≠ 0) ∧ |(5/3 : ℝ)^j*x-u j| ≤ 1/2) := by
  intro u
  constructor
  · rintro ⟨hx,h⟩
    have key := force_centres b j x (1/2) hx (by
      intro i hi
      obtain ⟨c,hc,hp,he⟩ := h i hi
      exact ⟨c,hc,hp,by linarith,he⟩)
    exact ⟨fun i hi => (key i hi).1, (key j le_rfl).2.2.2⟩
  rintro ⟨nz,he⟩
  have hs : ∀ i, u (i+1) = (5 * u i + 1)/3 :=
    fun i => Function.iterate_succ_apply' _ _ _
  have par : ∀ i ≤ j, u i % 2 = (b+i) % 2 := by
    intro i hi
    induction i with
    | zero => change (625*b+588)%2 = (b+0)%2; omega
    | succ i ih =>
      have flip : ∀ c : ℕ, c % 3 ≠ 0 → ((5*c+1)/3)%2 = (c%2+1)%2 := by
        intro c hc
        have he : c = 6*(c/6) + c%6 := by omega
        have hr : c%6 = 1 ∨ c%6 = 2 ∨ c%6 = 4 ∨ c%6 = 5 := by omega
        rcases hr with hr|hr|hr|hr <;> omega
      rw [hs, flip _ (nz i (by omega)), ih (by omega), ← Nat.add_assoc, Nat.mod_add_mod]
  have clos : ∀ i ≤ j, |(5/3 : ℝ)^i * x - u i| ≤ 1/2 := by
    induction j with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      exact he
    | succ j ih =>
      have prev : |(5/3 : ℝ)^j * x - u j| ≤ 1/2 := by
        have herr := abs_le.mp (step_error (hs j))
        rw [pow_succ', mul_assoc, abs_le] at he
        rw [abs_le]
        constructor <;> linarith
      intro i hi
      rcases hi.eq_or_lt with rfl|h
      · exact he
      · exact ih (fun i hi => nz i (by omega)) prev (fun i hi => par i (by omega)) i (by omega)
  exact ⟨by simpa [u] using clos 0 (by omega), fun i hi => ⟨u i,nz i hi,par i hi,clos i hi⟩⟩

theorem main : H1 → H2 → OMA.R_oeis_a365367_R1_H4_R1.H4 := by
  intro h1 h2 n _ hn
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, n = 81*b+76 := ⟨n / 81,by omega⟩
  apply (tail_iff b).mpr
  by_contra! h
  let u := fun i : ℕ => (fun c : ℕ => (5*c+1)/3)^[i] (625*b+588)
  have hs : ∀ i, u (i+1) = (5 * u i + 1)/3 :=
    fun i => Function.iterate_succ_apply' _ _ _
  have nz : ∀ i, u i % 3 ≠ 0 := h
  obtain ⟨x,hx⟩ := h1 (fun i => (u i : ℝ)) (fun i => step_error (hs i))
  obtain ⟨i,hi⟩ := h2 b x (by simpa [u] using hx 0)
  have ok := (last_window b i x).mpr ⟨fun j _ => nz j, hx i⟩
  obtain ⟨c,hc,hp,he⟩ := ok.2 i le_rfl
  linarith [hi c hc hp]

end OMA.R_oeis_a365367_R1_H4_R1_H4_R2
