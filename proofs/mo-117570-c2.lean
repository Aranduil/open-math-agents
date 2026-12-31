import OMAStatements.S_mo_117570_c2
import Mathlib

namespace OMA.P_mo_117570_c2
open OMA.S_mo_117570_c2

/-- The elements of T(Z) are -1, 0, 1. -/
lemma memT_int (x : ℤ) : x ∈ T ℤ ↔ x = -1 ∨ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have h1 : x ^ 3 = x := h
    have h2 : x * ((x - 1) * (x + 1)) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · right; left; exact h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · right; right; omega
      · left; omega
  · rintro (rfl | rfl | rfl) <;> simp [T]

/-- Every element of Z/2 lies in T(Z/2). -/
lemma memT_zmod (x : ZMod 2) : x ∈ T (ZMod 2) := by
  show x ^ 3 = x
  revert x
  decide

/-- Reduction mod 2 commutes with the operation of f. -/
lemma cast_op (f : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    ((op f ℤ x y : ℤ) : ZMod 2) = op f (ZMod 2) (x : ZMod 2) (y : ZMod 2) := by
  unfold op
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Int.cast_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Int.cast_mul, hp, MvPolynomial.aeval_X]
    fin_cases i <;> simp

/-- An element of T(Z) that is even is 0. -/
lemma eq_zero_of_cast {x : ℤ} (hx : x ∈ T ℤ) (h : (x : ZMod 2) = 0) : x = 0 := by
  rcases (memT_int x).1 hx with rfl | rfl | rfl
  · exact absurd h (by decide)
  · rfl
  · exact absurd h (by decide)

end OMA.P_mo_117570_c2

open OMA.S_mo_117570_c2 OMA.P_mo_117570_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_117570_c2.main := by
  refine ⟨⟨MvPolynomial.X 0 * MvPolynomial.X 1, ?_⟩, ?_⟩
  · intro R _ _
    have hop : ∀ x y : R, op (MvPolynomial.X 0 * MvPolynomial.X 1) R x y = x * y := by
      intro x y; simp [op]
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      rw [hop]
      show (x * y) ^ 3 = x * y
      have h1 : x ^ 3 = x := hx
      have h2 : y ^ 3 = y := hy
      rw [mul_pow, h1, h2]
    · intro x _ y _ z _
      simp only [hop, mul_assoc]
  · rintro ⟨f, hf⟩
    obtain ⟨⟨hcl, hassoc⟩, e, he, hid, hinv⟩ := hf ℤ
    obtain ⟨⟨-, hassoc2⟩, e2, -, hid2, hinv2⟩ := hf (ZMod 2)
    -- the operation on Z/2 and its transport
    set m : ℤ → ℤ → ℤ := op f ℤ with hm
    set m2 : ZMod 2 → ZMod 2 → ZMod 2 := op f (ZMod 2) with hm2
    have hc : ∀ x y : ℤ, ((m x y : ℤ) : ZMod 2) = m2 (x : ZMod 2) (y : ZMod 2) := cast_op f
    have T0 : (0 : ℤ) ∈ T ℤ := (memT_int 0).2 (by simp)
    have T1 : (1 : ℤ) ∈ T ℤ := (memT_int 1).2 (by simp)
    have Tm : (-1 : ℤ) ∈ T ℤ := (memT_int (-1)).2 (by simp)
    -- left cancellation in T(Z)
    have cancel : ∀ a ∈ T ℤ, ∀ b ∈ T ℤ, ∀ c ∈ T ℤ, m a b = m a c → b = c := by
      intro a ha b hb c hc' h
      obtain ⟨a', ha', -, h2⟩ := hinv a ha
      have := congrArg (m a') h
      rw [← hassoc a' ha' a ha b hb, ← hassoc a' ha' a ha c hc', h2,
        (hid b hb).1, (hid c hc').1] at this
      exact this
    -- the identity of T(Z/2) is the image of e
    have he2 : ((e : ℤ) : ZMod 2) = e2 := by
      have h1 := hc e e
      rw [(hid e he).1] at h1
      obtain ⟨u, -, -, hu2⟩ := hinv2 ((e : ℤ) : ZMod 2) (memT_zmod _)
      have h3 := hassoc2 u (memT_zmod _) _ (memT_zmod ((e : ℤ) : ZMod 2)) _
        (memT_zmod ((e : ℤ) : ZMod 2))
      rw [hu2, ← h1, hu2, (hid2 _ (memT_zmod _)).1] at h3
      exact h3
    have hcases : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
    rcases (memT_int e).1 he with rfl | rfl | rfl
    · -- e = -1: then m 0 1 is even, so m 0 1 = 0 = m 0 (-1)
      have h1 : m 0 1 = 0 := by
        apply eq_zero_of_cast (hcl 0 T0 1 T1)
        rw [hc]
        have := (hid2 (0 : ZMod 2) (memT_zmod _)).2
        rw [← he2] at this
        simpa using this
      have h2 : m 0 (-1) = 0 := (hid 0 T0).2
      exact absurd (cancel 0 T0 1 T1 (-1) Tm (h1.trans h2.symm)) (by decide)
    · -- e = 0: then m 1 1 and m 1 (-1) are both even, so both are 0
      have h0 : m2 1 1 = 0 := by
        obtain ⟨w, -, hw, -⟩ := hinv2 (1 : ZMod 2) (memT_zmod _)
        rcases hcases w with rfl | rfl
        · have := (hid2 (1 : ZMod 2) (memT_zmod _)).2
          rw [← he2] at this hw
          simp only [Int.cast_zero] at this hw
          rw [this] at hw
          exact absurd hw (by decide)
        · rw [← he2] at hw
          simpa using hw
      have h1 : m 1 1 = 0 := by
        apply eq_zero_of_cast (hcl 1 T1 1 T1)
        rw [hc]; simpa using h0
      have h2 : m 1 (-1) = 0 := by
        apply eq_zero_of_cast (hcl 1 T1 (-1) Tm)
        rw [hc]
        have h3 : (((-1 : ℤ) : ℤ) : ZMod 2) = 1 := by decide
        rw [h3]; simpa using h0
      exact absurd (cancel 1 T1 1 T1 (-1) Tm (h1.trans h2.symm)) (by decide)
    · -- e = 1: then m 0 (-1) is even, so m 0 (-1) = 0 = m 0 1
      have h1 : m 0 (-1) = 0 := by
        apply eq_zero_of_cast (hcl 0 T0 (-1) Tm)
        rw [hc]
        have := (hid2 (0 : ZMod 2) (memT_zmod _)).2
        rw [← he2] at this
        have h3 : (((-1 : ℤ) : ℤ) : ZMod 2) = 1 := by decide
        rw [h3]
        simpa using this
      have h2 : m 0 1 = 0 := (hid 0 T0).2
      exact absurd (cancel 0 T0 (-1) Tm 1 T1 (h1.trans h2.symm)) (by decide)
