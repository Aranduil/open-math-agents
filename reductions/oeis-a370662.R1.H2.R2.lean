import OMAReductions.R_oeis_a370662_R1

-- Reduction oeis-a370662.R1.H2.R2 of step oeis-a370662.R1.H2
-- Credit: @Palmer-LOL

namespace OMA.R_oeis_a370662_R1_H2_R2

/-!
For r = 2j+1 with j ≥ 4, strip the leading ternary digit of j.
Write j = x + b * 3^h, 0 ≤ x < 3^h and b = 1 or 2. With M = 3^(h+1)
and u = (4^(3^h)-1)/M, we have
  (2*4^j-1)/M = (2*4^x-1)/M + 2*4^x * A,
where A = u or A = 2u + M*u² respectively. Lower positions are unchanged.

Each hypothesis is an aggregate lower bound on successful upper quotients.
The proof of sufficiency uses exact saturation. There are precisely 2^h
eligible x, since each prefix has two lifts. The upper tests only need
these prefixes and the one scale factor u at each level.
-/

open Finset

/-- Leading digit 1. Count witnesses in the upper block after one shift. -/
def H1 : Prop :=
  ∀ h : ℕ, 1 ≤ h →
    let M := 3^(h+1)
    let u := (4^(3^h)-1)/M
    let s := (range (3^h)).filter fun x =>
      ∀ i ∈ range h, (2*4^x-1) / 3^(i+1) % 3 ≠ 2
    2^h ≤ (s.filter fun x => 2 ∈ Nat.digits 3 ((2*4^x-1)/M + 2*4^x*u)).card

/-- Leading digit 2. The second shift contributes a quadratic correction. -/
def H2 : Prop :=
  ∀ h : ℕ, 1 ≤ h →
    let M := 3^(h+1)
    let u := (4^(3^h)-1)/M
    let s := (range (3^h)).filter fun x =>
      ∀ i ∈ range h, (2*4^x-1) / 3^(i+1) % 3 ≠ 2
    2^h ≤ (s.filter fun x =>
      2 ∈ Nat.digits 3 ((2*4^x-1)/M + 2*4^x*(2*u + M*u^2))).card

-- The exact count is for positions 1 to h. Position zero is always 1.
lemma unit (h : ℕ) : ∃ a : ℕ, 4^(3^h) = 1 + 3^(h+1)*(1+3*a) := by
  induction h with
  | zero => exact ⟨0, by decide⟩
  | succ h ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 3^h*(1+3*a)^2 + (3^h)^2*(1+3*a)^3, ?_⟩
    rw [show 4^(3^(h+1)) = (4^(3^h))^3 by rw [pow_succ, pow_mul], ha]
    ring

lemma step_power (h b : ℕ) :
    ∃ c : ℕ, 4^(3^h*b) = 1 + 3^(h+1)*(b+3*c) := by
  obtain ⟨a, ha⟩ := unit h
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + a + 3^h*(b+3*c)*(1+3*a), ?_⟩
    rw [Nat.mul_succ, pow_add, hc, ha]
    ring

lemma offset (h j b : ℕ) :
    ∃ c : ℕ, (2*4^(j+3^h*b)-1) = (2*4^j-1) + 3^(h+1)*(2*b+3*c) := by
  obtain ⟨c, hc⟩ := step_power h b
  have hr : (4:ℕ)^j % 3 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have he : 4^j = 1 + 3 * (4^j / 3) := by
    simpa only [hr] using (Nat.mod_add_div (4^j) 3).symm
  refine ⟨2 * (4^j / 3) * b + 2 * 4^j * c, ?_⟩
  rw [pow_add, hc]
  have hp : (0:ℕ) < 4^j := by positivity
  have hx : 2 * 4^j * (1 + 3^(h+1)*(b+3*c)) =
      2 * 4^j + 3^(h+1)*(2*b + 3*(2*(4^j/3)*b + 2*4^j*c)) := by
    generalize 4^j/3 = r at he ⊢
    rw [he]
    ring
  rw [← mul_assoc, hx]
  omega

lemma lower (h j b i : ℕ) (hi : i < h) :
    (2*4^(j+3^h*b)-1) / 3^(i+1) % 3 = (2*4^j-1) / 3^(i+1) % 3 := by
  obtain ⟨c, he⟩ := offset h j b
  have d := Nat.pow_dvd_pow 3 (show (i+1)+1 ≤ h+1 by omega)
  rw [pow_succ 3 (i+1)] at d
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mod_of_dvd _ d, he,
    Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ d, Nat.mod_mul_right_div_self]

theorem next_digit (h j b : ℕ) :
    (2*4^(j+3^h*b)-1) / 3^(h+1) % 3 = ((2*4^j-1) / 3^(h+1) + 2*b) % 3 := by
  obtain ⟨c, he⟩ := offset h j b
  rw [he, Nat.add_mul_div_left _ _ (by positivity), ← add_assoc,
    Nat.add_mul_mod_self_left]

lemma lift_iff (h j b : ℕ) :
    (∀ i ∈ range (h+1), (2*4^(j+3^h*b)-1) / 3^(i+1) % 3 ≠ 2) ↔
      ((2*4^j-1) / 3^(h+1) + 2*b) % 3 ≠ 2 ∧
        ∀ i ∈ range h, (2*4^j-1) / 3^(i+1) % 3 ≠ 2 := by
  rw [range_add_one, forall_mem_insert, next_digit]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hgood i hi
    rw [← lower h j b i (mem_range.mp hi)]
    exact hgood i hi
  · intro hgood i hi
    rw [lower h j b i (mem_range.mp hi)]
    exact hgood i hi

lemma three_tests (a : ℕ) (P : Prop) [Decidable P] :
    (if (a + 2*0)%3 ≠ 2 ∧ P then 1 else 0) +
    (if (a + 2*1)%3 ≠ 2 ∧ P then 1 else 0) +
    (if (a + 2*2)%3 ≠ 2 ∧ P then 1 else 0) =
    (if P then 1 else 0) + (if P then 1 else 0) := by
  by_cases s : P
  · simp only [s, and_true, if_true]
    split_ifs <;> omega
  · simp only [s, and_false, if_false, add_zero]

lemma two_lifts (h j : ℕ) :
    let w := fun (k x : ℕ) =>
      if ∀ i ∈ range k, (2*4^x-1) / 3^(i+1) % 3 ≠ 2 then 1 else 0
    w (h+1) j + w (h+1) (3^h+j) + w (h+1) (3^h+3^h+j) = w h j + w h j := by
  have hz := lift_iff h j 0
  have ho := lift_iff h j 1
  have ht := lift_iff h j 2
  rw [mul_zero, add_zero] at hz
  rw [mul_one, add_comm j] at ho
  rw [mul_two, add_comm j] at ht
  dsimp only
  simp only [hz, ho, ht]
  exact three_tests ((2*4^j-1)/3^(h+1)) _

theorem count_prefixes (h : ℕ) :
    ((range (3^h)).filter fun x =>
      ∀ i ∈ range h, (2*4^x-1) / 3^(i+1) % 3 ≠ 2).card = 2^h := by
  rw [card_filter]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 3^(h+1) = 3^h + 3^h + 3^h by ring,
      sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
    have e := two_lifts h
    dsimp only at e
    simp_rw [e]
    rw [sum_add_distrib, ih, pow_succ, mul_two]

lemma saturated {s : Finset ℕ} {p : ℕ → Prop} [DecidablePred p]
    {n : ℕ} (hs : s.card = n) (hp : n ≤ (s.filter p).card) {x : ℕ}
    (hx : x ∈ s) : p x := by
  have eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset p s) (hs.le.trans hp)
  exact (Finset.mem_filter.mp (eq.symm ▸ hx : x ∈ s.filter p)).2

lemma high_digits {n h : ℕ} (h2 : 2 ∈ Nat.digits 3 (n / 3^h)) :
    2 ∈ Nat.digits 3 n := by
  induction h generalizing n with
  | zero => simpa using h2
  | succ h ih =>
    by_cases hn : n = 0
    · simp [hn] at h2
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h2
    exact List.mem_cons_of_mem _ (ih h2)

lemma high_quotient (x P A B : ℕ) (hp : 0 < P) (hb : 4^B = 1 + P*A) :
    (2*4^(x+B)-1)/P = (2*4^x-1)/P + 2*4^x*A := by
  have h : 2*4^(x+B)-1 = (2*4^x-1) + P*(2*4^x*A) := by
    rw [pow_add, hb, ← mul_assoc, mul_add, mul_one, show 2*4^x*(P*A) = P*(2*4^x*A) by ring]
    have : 0 < (4:ℕ)^x := by positivity
    omega
  rw [h, Nat.add_mul_div_left _ _ hp]

lemma strip (j : ℕ) (hj : 4 ≤ j) :
    ∃ h x : ℕ, 1 ≤ h ∧ x < 3^h ∧ (j = x + 3^h ∨ j = x + 3^h*2) := by
  let h := Nat.log 3 j
  have lo : 3^h ≤ j := Nat.pow_log_le_self 3 (by omega)
  have hi : j < 3^(h+1) := Nat.lt_pow_succ_log_self (by decide) j
  have hh : 1 ≤ h := by
    by_contra hn
    rw [show h = 0 by omega] at hi
    norm_num at hi
    omega
  rw [pow_succ] at hi
  by_cases hm : j < 3^h*2
  · exact ⟨h, j-3^h, hh, by omega, Or.inl (by omega)⟩
  · exact ⟨h, j-3^h*2, hh, by omega, Or.inr (by omega)⟩

-- Credit: @derek1403
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c28a019ff01ff70adc89647e8f1b23253b434e50/proofs/oeis-a337536-c2.R1.H2.lean#L12-L29 (via LTS Wiki)
private lemma mem_digits_div_pow (b k j : ℕ) (hb : 1 < b) (hpos : 0 < k / b ^ j) :
    (k / b ^ j) % b ∈ Nat.digits b k := by
  induction j generalizing k with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hpos ⊢
    rw [Nat.digits_def' hb hpos]
    exact List.mem_cons_self
  | succ j ih =>
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; simp at hpos
    rw [Nat.digits_def' hb hk_pos]
    right
    have heq : k / b ^ (j + 1) = (k / b) / b ^ j := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [heq] at hpos ⊢
    exact ih (k / b) hpos

theorem main : H1 → H2 → OMA.R_oeis_a370662_R1.H2 := by
  intro h1 h2 r hr ho
  obtain ⟨j, rfl⟩ := ho
  rw [pow_succ', pow_mul, show (2:ℕ)^2 = 4 by decide]
  refine ⟨2, ?_, le_rfl⟩
  by_contra hno
  obtain ⟨h, x, hh, hx, hj⟩ := strip j (by omega)
  let M := 3^(h+1)
  let u := (4^(3^h)-1)/M
  have hp : 0 < M := by unfold M; positivity
  have hu : 4^(3^h) = 1 + M*u := by
    obtain ⟨a, ha⟩ := unit h
    change 4^(3^h) = 1 + M * (1 + 3*a) at ha
    unfold u
    rw [ha, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hp]
  have good : ∀ i ∈ range h, (2*4^j-1) / 3^(i+1) % 3 ≠ 2 := by
    intro i _ ht
    have pos : 0 < (2*4^j-1) / 3^(i+1) := by
      exact lt_of_lt_of_le (by rw [ht]; decide) (Nat.mod_le ((2*4^j-1)/3^(i+1)) 3)
    have hm := mem_digits_div_pow 3 (2*4^j-1) (i+1) (by decide) pos
    rw [ht] at hm
    exact hno hm
  have eligible : x ∈ (range (3^h)).filter fun y =>
      ∀ i ∈ range h, (2*4^y-1) / 3^(i+1) % 3 ≠ 2 := by
    refine mem_filter.mpr ⟨mem_range.mpr hx, ?_⟩
    intro i hi
    have hz := good i hi
    rcases hj with hj | hj
    · rw [hj, ← mul_one (3^h), lower h x 1 i (mem_range.mp hi)] at hz
      exact hz
    · rw [hj, lower h x 2 i (mem_range.mp hi)] at hz
      exact hz
  apply hno
  apply high_digits (h := h+1)
  rcases hj with hj | hj
  · rw [hj, high_quotient x M u _ hp hu]
    exact saturated (count_prefixes h) (h1 h hh) eligible
  · have hu2 : 4^(3^h*2) = 1 + M * (2*u + M*u^2) := by
      rw [pow_mul, hu]
      ring
    rw [hj, high_quotient x M _ _ hp hu2]
    exact saturated (count_prefixes h) (h2 h hh) eligible

end OMA.R_oeis_a370662_R1_H2_R2
