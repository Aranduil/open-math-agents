import OMAStatements.S_oeis_a261690_c2

-- Reduction oeis-a261690-c2.R1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A261690 (Shevelev's implication)
-- @vavo's desk notes give the transfer criterion and the classes
-- 3 and 6 mod 8. Here we induct on ALL positive indices, including
-- multiples of three, so additional intermediate edges are available.

namespace OMA.R_oeis_a261690_c2_R1
open OMA.S_oeis_a261690_c2

/-- The remaining odd indices for a least failure of transfer. -/
def H1 : Prop :=
  (∀ n : ℕ, ¬ 3 ∣ n → ∃ m : ℕ, step^[m] n = 1) →
  let P := fun n : ℕ => ∃ i : ℕ, collatz^[i] n = 1
  ∀ t : ℕ, 0 < t → (t % 16 = 1 ∨ t % 16 = 5 ∨ t % 16 = 7 ∨ t % 16 = 13 ∨ t % 16 = 15) →
    (∀ s : ℕ, 0 < s → s < t → (P s ↔ P (6*s+1))) →
    (P t ↔ P (6*t+1))

/-- The only even class still requiring a transfer. -/
def H2 : Prop :=
  (∀ n : ℕ, ¬ 3 ∣ n → ∃ m : ℕ, step^[m] n = 1) →
  let P := fun n : ℕ => ∃ i : ℕ, collatz^[i] n = 1
  ∀ t : ℕ, 0 < t → (t % 16 = 10) →
    (∀ s : ℕ, 0 < s → s < t → (P s ↔ P (6*s+1))) →
    (P t ↔ P (6*t+1))

lemma edge (n : ℕ) : (∃ i : ℕ, collatz^[i] n = 1) ↔
    ∃ i : ℕ, collatz^[i] (collatz n) = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero =>
      change n = 1 at hi
      subst n
      exact ⟨2, rfl⟩
    | succ j => exact ⟨j, by rwa [Function.iterate_succ_apply] at hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i+1, by rw [Function.iterate_succ_apply, hi]⟩

lemma twice (n : ℕ) : (∃ i : ℕ, collatz^[i] (2*n) = 1) ↔
    ∃ i : ℕ, collatz^[i] n = 1 := by
  have h : collatz (2*n) = n := by
    unfold collatz
    rw [if_pos (by omega)]
    omega
  exact (edge (2*n)).trans (by rw [h])

/-- Each calculation joins the two endpoints with doubling and
    tripling-plus-one. An even input to the latter operation
    is used only when its half is a smaller induction index. -/
lemma paths (P : ℕ → Prop) (t : ℕ) (ht : 0 < t)
    (D : ∀ x y : ℕ, y = 2*x → (P x ↔ P y))
    (T : ∀ x y : ℕ, y = 3*x+1 → (x%2 = 1 ∨ 0 < x ∧ x < 2*t) → (P x ↔ P y))
    (cases : t%4 = 0 ∨ t%8 = 3 ∨ t%8 = 6 ∨ t%16 = 9 ∨ t%16 = 2) :
    P t ↔ P (6*t+1) := by
  rcases cases with h | h | h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, t = 4*k := ⟨t/4, by omega⟩
    calc
      P (4*k) ↔ P (12*k+1) := T _ _ (by omega) (by omega)
      _ ↔ P (36*k+4) := T _ _ (by omega) (by omega)
      _ ↔ P (18*k+2) := (D _ _ (by omega)).symm
      _ ↔ P (9*k+1) := (D _ _ (by omega)).symm
      _ ↔ P (3*k) := (T _ _ (by omega) (by omega)).symm
      _ ↔ P (6*k) := D _ _ (by omega)
      _ ↔ P (18*k+1) := T _ _ (by omega) (by omega)
      _ ↔ P (36*k+2) := D _ _ (by omega)
      _ ↔ P (72*k+4) := D _ _ (by omega)
      _ ↔ P (6*(4*k)+1) := (T _ _ (by omega) (by omega)).symm
  · obtain ⟨k, rfl⟩ : ∃ k, t = 8*k+3 := ⟨t/8, by omega⟩
    calc
      P (8*k+3) ↔ P (24*k+10) := T _ _ (by omega) (by omega)
      _ ↔ P (12*k+5) := (D _ _ (by omega)).symm
      _ ↔ P (36*k+16) := T _ _ (by omega) (by omega)
      _ ↔ P (18*k+8) := (D _ _ (by omega)).symm
      _ ↔ P (9*k+4) := (D _ _ (by omega)).symm
      _ ↔ P (3*k+1) := (T _ _ (by omega) (by omega)).symm
      _ ↔ P (6*k+2) := D _ _ (by omega)
      _ ↔ P (18*k+7) := T _ _ (by omega) (by omega)
      _ ↔ P (54*k+22) := T _ _ (by omega) (by omega)
      _ ↔ P (108*k+44) := D _ _ (by omega)
      _ ↔ P (216*k+88) := D _ _ (by omega)
      _ ↔ P (72*k+29) := (T _ _ (by omega) (by omega)).symm
      _ ↔ P (144*k+58) := D _ _ (by omega)
      _ ↔ P (6*(8*k+3)+1) := (T _ _ (by omega) (by omega)).symm
  · obtain ⟨k, rfl⟩ : ∃ k, t = 8*k+6 := ⟨t/8, by omega⟩
    calc
      P (8*k+6) ↔ P (24*k+19) := T _ _ (by omega) (by omega)
      _ ↔ P (72*k+58) := T _ _ (by omega) (by omega)
      _ ↔ P (36*k+29) := (D _ _ (by omega)).symm
      _ ↔ P (108*k+88) := T _ _ (by omega) (by omega)
      _ ↔ P (54*k+44) := (D _ _ (by omega)).symm
      _ ↔ P (27*k+22) := (D _ _ (by omega)).symm
      _ ↔ P (9*k+7) := (T _ _ (by omega) (by omega)).symm
      _ ↔ P (18*k+14) := D _ _ (by omega)
      _ ↔ P (36*k+28) := D _ _ (by omega)
      _ ↔ P (72*k+56) := D _ _ (by omega)
      _ ↔ P (144*k+112) := D _ _ (by omega)
      _ ↔ P (6*(8*k+6)+1) := (T _ _ (by omega) (by omega)).symm
  · obtain ⟨k, rfl⟩ : ∃ k, t = 16*k+9 := ⟨t/16, by omega⟩
    calc
      P (16*k+9) ↔ P (48*k+28) := T _ _ (by omega) (by omega)
      _ ↔ P (24*k+14) := (D _ _ (by omega)).symm
      _ ↔ P (12*k+7) := (D _ _ (by omega)).symm
      _ ↔ P (4*k+2) := (T _ _ (by omega) (by omega)).symm
      _ ↔ P (8*k+4) := D _ _ (by omega)
      _ ↔ P (24*k+13) := T _ _ (by omega) (by omega)
      _ ↔ P (72*k+40) := T _ _ (by omega) (by omega)
      _ ↔ P (36*k+20) := (D _ _ (by omega)).symm
      _ ↔ P (18*k+10) := (D _ _ (by omega)).symm
      _ ↔ P (54*k+31) := T _ _ (by omega) (by omega)
      _ ↔ P (162*k+94) := T _ _ (by omega) (by omega)
      _ ↔ P (324*k+188) := D _ _ (by omega)
      _ ↔ P (648*k+376) := D _ _ (by omega)
      _ ↔ P (216*k+125) := (T _ _ (by omega) (by omega)).symm
      _ ↔ P (432*k+250) := D _ _ (by omega)
      _ ↔ P (144*k+83) := (T _ _ (by omega) (by omega)).symm
      _ ↔ P (288*k+166) := D _ _ (by omega)
      _ ↔ P (6*(16*k+9)+1) := (T _ _ (by omega) (by omega)).symm
  · obtain ⟨k, rfl⟩ : ∃ k, t = 16*k+2 := ⟨t/16, by omega⟩
    by_cases hk : k = 0
    · subst k
      change P 2 ↔ P 13
      calc
        P 2 ↔ P 4 := D _ _ rfl
        _ ↔ P 8 := D _ _ rfl
        _ ↔ P 16 := D _ _ rfl
        _ ↔ P 5 := (T 5 16 rfl (Or.inl rfl)).symm
        _ ↔ P 10 := D _ _ rfl
        _ ↔ P 20 := D _ _ rfl
        _ ↔ P 40 := D _ _ rfl
        _ ↔ P 13 := (T 13 40 rfl (Or.inl rfl)).symm
    calc
      P (16*k+2) ↔ P (8*k+1) := (D _ _ (by omega)).symm
      _ ↔ P (24*k+4) := T _ _ (by omega) (by omega)
      _ ↔ P (12*k+2) := (D _ _ (by omega)).symm
      _ ↔ P (6*k+1) := (D _ _ (by omega)).symm
      _ ↔ P (2*k) := (T _ _ (by omega) (by omega)).symm
      _ ↔ P (4*k) := D _ _ (by omega)
      _ ↔ P (12*k+1) := T _ _ (by omega) (by omega)
      _ ↔ P (36*k+4) := T _ _ (by omega) (by omega)
      _ ↔ P (18*k+2) := (D _ _ (by omega)).symm
      _ ↔ P (9*k+1) := (D _ _ (by omega)).symm
      _ ↔ P (27*k+4) := T _ _ (by omega) (by omega)
      _ ↔ P (54*k+8) := D _ _ (by omega)
      _ ↔ P (108*k+16) := D _ _ (by omega)
      _ ↔ P (36*k+5) := (T _ _ (by omega) (by omega)).symm
      _ ↔ P (72*k+10) := D _ _ (by omega)
      _ ↔ P (144*k+20) := D _ _ (by omega)
      _ ↔ P (288*k+40) := D _ _ (by omega)
      _ ↔ P (6*(16*k+2)+1) := (T _ _ (by omega) (by omega)).symm

lemma bridges (h1 : H1) (h2 : H2)
    (hs : ∀ n : ℕ, ¬ 3 ∣ n → ∃ m : ℕ, step^[m] n = 1) :
    ∀ t : ℕ, 0 < t → ((∃ i : ℕ, collatz^[i] t = 1) ↔ ∃ i : ℕ, collatz^[i] (6*t+1) = 1) := by
  let P := fun n : ℕ => ∃ i : ℕ, collatz^[i] n = 1
  change ∀ t : ℕ, 0 < t → (P t ↔ P (6*t+1))
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have prev : ∀ s, 0 < s → s < t → (P s ↔ P (6*s+1)) :=
      fun s pos lt => ih s lt pos
    by_cases hc : t%4 = 0 ∨ t%8 = 3 ∨ t%8 = 6 ∨ t%16 = 9 ∨ t%16 = 2
    · refine paths P t ht ?_ ?_ hc
      · rintro x _ rfl
        exact (twice x).symm
      · rintro x _ rfl bound
        by_cases odd : x % 2 = 1
        · have e : collatz x = 3*x+1 := if_neg (by omega)
          exact (edge x).trans (by rw [e])
        · obtain ⟨s, rfl⟩ : ∃ s, x = 2*s := ⟨x/2, by omega⟩
          rw [show 3*(2*s)+1 = 6*s+1 by omega]
          exact (twice s).trans (prev s (by omega) (by omega))
    · by_cases he : t%16 = 10
      · exact h2 hs t ht he prev
      · exact h1 hs t ht (by omega) prev


-- Backward transfer follows @vavo's 6t+1 criterion. The odd Collatz image
-- is always prime to three, and repeated halving handles even multiples.
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261690_c2.main := by
  intro h1 h2 hs
  have back (n : ℕ) (good : ∃ i : ℕ, collatz^[i] (step n) = 1) :
      ∃ i : ℕ, collatz^[i] n = 1 := by
    by_cases ok : n % 3 = 1 ∧ ¬ 3 ∣ (n - 1) / 3
    · rw [step, if_pos ok] at good
      let q := (n - 1) / 3
      change ∃ i : ℕ, collatz^[i] q = 1 at good
      have repr : n = 3 * q + 1 := by
        have := ok.1
        dsimp [q]
        omega
      by_cases even : q % 2 = 0
      · have nz : q ≠ 0 := fun e => ok.2 (show 3 ∣ q by rw [e]; exact dvd_zero 3)
        have pos : 0 < q / 2 := by omega
        have small := (twice (q / 2)).mp (by rw [show 2 * (q / 2) = q by omega]; exact good)
        rw [show n = 6 * (q / 2) + 1 by omega]
        exact (bridges h1 h2 hs (q / 2) pos).mp small
      · have ce : collatz q = n := by rw [collatz, if_neg even, ← repr]
        rw [← ce]
        exact (edge q).mp good
    · rw [step, if_neg ok] at good
      exact (twice n).mp good
  have liftGood (m : ℕ) : ∀ n : ℕ, step^[m] n = 1 → ∃ i : ℕ, collatz^[i] n = 1 := by
    induction m with
    | zero => exact fun _ e => ⟨0, e⟩
    | succ m ih =>
      intro n e
      rw [Function.iterate_succ_apply] at e
      exact back n (ih (step n) e)
  have free (n : ℕ) (hn : ¬ 3 ∣ n) : ∃ i : ℕ, collatz^[i] n = 1 := by
    obtain ⟨m, e⟩ := hs n hn
    exact liftGood m n e
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply (edge n).mpr
    by_cases even : n % 2 = 0
    · rw [collatz, if_pos even]
      exact ih (n / 2) (by omega) (by omega)
    · rw [collatz, if_neg even]
      exact free (3 * n + 1) (by omega)

end OMA.R_oeis_a261690_c2_R1
