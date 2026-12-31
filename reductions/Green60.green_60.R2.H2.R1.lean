import OMAReductions.R_Green60_green_60_R2

/-! A fourth moment reduction to uniform bounds for four square shifts. -/
-- Credit: @artnoage
-- Source: Green's open problem 60.
-- Count ordered quadruples of representations with common sum.
namespace OMA.R_Green60_green_60_R2_H2_R1

open Finset
open scoped Pointwise

private lemma cs (S : Finset ℕ) (f : ℕ → ℕ) :
    (∑ s ∈ S, f s)^2 ≤ S.card * ∑ s ∈ S, (f s)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1:ℕ)) f

private lemma fourth (A S : Finset ℕ) (e : ℕ → ℕ → ℕ) (C : ℕ)
    (bound : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      (∑ s ∈ S, e a s * e b s * e c s * e d s) ≤
        C + (if a=b then A.card else 0) + (if a=c then A.card else 0) +
        (if a=d then A.card else 0) + (if b=c then A.card else 0) +
        (if b=d then A.card else 0) + (if c=d then A.card else 0)) :
    (∑ s ∈ S, (∑ a ∈ A, e a s)^4) ≤ (C+6)*A.card^4 := by
  have expand (s : ℕ) : (∑ a ∈ A, e a s)^4 =
      ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, ∑ d ∈ A, e a s * e b s * e c s * e d s := by
    simp only [← mul_sum, ← sum_mul]
    ring
  simp_rw [expand]
  rw [sum_comm]
  apply le_trans (b := ∑ _a ∈ A, (C+6)*A.card^3)
  · refine sum_le_sum fun a ha ↦ ?_
    rw [sum_comm]
    apply le_trans (b := ∑ _b ∈ A, ((C+5)*A.card^2 + (if a=_b then A.card else 0)*A.card^2))
    · refine sum_le_sum fun b hb ↦ ?_
      rw [sum_comm]
      apply le_trans (b := ∑ c ∈ A, ((C+3)*A.card + (if a=b then A.card else 0)*A.card +
        (if a=c then A.card else 0)*A.card + (if b=c then A.card else 0)*A.card))
      · refine sum_le_sum fun c hc ↦ ?_
        rw [sum_comm]
        apply le_trans (sum_le_sum (bound a ha b hb c hc))
        simp only [sum_add_distrib, sum_ite_eq, if_pos ha, if_pos hb, if_pos hc, sum_const,
          smul_eq_mul]
        exact le_of_eq (by ring)
      · simp only [sum_add_distrib, ← sum_mul, sum_ite_eq, if_pos ha, if_pos hb, sum_const,
          smul_eq_mul]
        exact le_of_eq (by ring)
    · simp only [sum_add_distrib, ← sum_mul, sum_ite_eq, if_pos ha, sum_const, smul_eq_mul]
      exact le_of_eq (by ring)
  · simp only [sum_const, smul_eq_mul]
    exact le_of_eq (by ring)

-- Absorb a fixed loss using strict growth for small sets.
def H1 : Prop :=
  ∀ C : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ n m : ℕ, 2 ≤ n → n < m →
    n^4 ≤ C * m^3 → n^(k+1) ≤ m^k

-- Uniformity for the intersection of four distinct translates of the squares.
def H2 : Prop :=
  ∃ C : ℕ, ∀ a b c d : ℕ, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ S : Finset ℕ, (∀ s ∈ S, (∃ x, s = a + x^2) ∧ (∃ x, s = b + x^2) ∧
      (∃ x, s = c + x^2) ∧ (∃ x, s = d + x^2)) → S.card ≤ C

theorem main : H1 → H2 → OMA.R_Green60_green_60_R2.H2 := by
  rintro absorb ⟨C,uniform⟩
  obtain ⟨k,hk,h⟩ := absorb (C+6)
  refine ⟨k,hk,?_⟩
  intro A squares size
  let S := A + A
  let T := fun a : ℕ ↦ A.image (a + ·)
  have card (a) : (T a).card = A.card := card_image_of_injective A (add_right_injective a)
  have sub (a) (ha : a ∈ A) : T a ⊆ S := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact add_mem_add ha hx
  have grow : A.card < S.card := by
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp size
    let m := A.max' ⟨a,ha⟩
    have hm : m ∈ A := A.max'_mem _
    have lt : min a b < m := by
      have := A.le_max' a ha
      have := A.le_max' b hb
      unfold m
      omega
    rw [← card (min a b)]
    apply card_lt_card
    refine ⟨sub _ (min_rec' (fun x ↦ x ∈ A) ha hb),?_⟩
    intro back
    obtain ⟨x,hx,e⟩ := mem_image.mp (back (add_mem_add hm hm))
    have lx : x ≤ m := A.le_max' x hx
    omega
  apply h _ _ size grow
  let e := fun a s ↦ if s ∈ T a then (1:ℕ) else 0
  let R := fun s ↦ ∑ a ∈ A, e a s
  have row (a) (ha : a ∈ A) : ∑ s ∈ S, e a s = A.card := by
    simp only [e,sum_boole,Nat.cast_id]
    rw [show S.filter (· ∈ T a) = T a from by
          ext x
          exact mem_filter.trans (and_iff_right_of_imp (fun hx ↦ sub a ha hx)),card]
  have total : ∑ s ∈ S, R s = A.card^2 := by
    unfold R
    rw [sum_comm]
    exact (sum_congr rfl row).trans (by simp [sq])
  have shift (a s) (hs : s ∈ T a) : ∃ x : ℕ, s = a + x^2 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨x,hx⟩ := squares b hb
    exact ⟨x,by rw [hx,sq]⟩
  have upper : ∑ s ∈ S, R s ^ 4 ≤ (C+6)*A.card^4 := by
    apply fourth A S e C
    intro a ha b _ c _ d _
    let U := S.filter fun s ↦ s ∈ T a ∧ s ∈ T b ∧ s ∈ T c ∧ s ∈ T d
    have eq : (∑ s ∈ S, e a s * e b s * e c s * e d s) = U.card := by
      unfold U
      rw [← Nat.cast_id (Finset.card _), ← sum_boole]
      apply sum_congr rfl
      intro s _
      simp [e,mul_ite,← ite_and,and_assoc,and_comm]
    rw [eq]
    have crude : U.card ≤ A.card := (card_le_card (show U ⊆ T a from
      fun _ hs ↦ (mem_filter.mp hs).2.1)).trans_eq (card a)
    by_cases ab : a=b
    · rw [if_pos ab]; omega
    by_cases ac : a=c
    · rw [if_pos ac]; omega
    by_cases ad : a=d
    · rw [if_pos ad]; omega
    by_cases bc : b=c
    · rw [if_pos bc]; omega
    by_cases bd : b=d
    · rw [if_pos bd]; omega
    by_cases cd : c=d
    · rw [if_pos cd]; omega
    apply le_trans (uniform a b c d ab ac ad bc bd cd U _) (by omega)
    intro s hs
    obtain ⟨ha',hb',hc',hd'⟩ := (mem_filter.mp hs).2
    exact ⟨shift a s ha',shift b s hb',shift c s hc',shift d s hd'⟩
  have first := cs S R
  rw [total] at first
  have second := cs S (fun s ↦ R s ^ 2)
  simp only [← pow_mul] at second
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A.card ^ 4 by positivity)
  calc
    _ = ((A.card^2)^2)^2 := by ring
    _ ≤ (S.card * ∑ s ∈ S, R s ^ 2)^2 := Nat.pow_le_pow_left first 2
    _ = S.card^2 * (∑ s ∈ S, R s ^ 2)^2 := mul_pow _ _ _
    _ ≤ S.card^2 * (S.card * ((C+6)*A.card^4)) :=
      Nat.mul_le_mul_left _ (second.trans (Nat.mul_le_mul_left _ upper))
    _ = A.card^4 * ((C+6)*S.card^3) := by ring

end OMA.R_Green60_green_60_R2_H2_R1
