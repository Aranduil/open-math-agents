import OMAReductions.R_oeis_a219157_R1
import Mathlib

-- Reduction oeis-a219157.R1.H2.R2 of step oeis-a219157.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a219157_R1_H2_R2

open OMA.S_oeis_a219157 Finset
open scoped Classical

/-- The finite check is separated because marginal budgets can fail at small n. -/
def H1 : Prop := ∀ n : ℕ, 40000 < n → n ≤ 200000 →
    n ∉ ({38451, 46441, 50671, 62371} : Finset ℕ) → ∃ p q : ℕ, Counted n p q

/-- Strict lower-side incidence budget on the rough set. -/
def H2 : Prop := ∀ n : ℕ, 200000 < n →
  let P := fun q : ℕ => if n % 6 = 2 then n + q else n - (1 + (6 - n % 6) % 6) * q
  let R := fun x : ℕ => x ^ 49 < x.minFac ^ 100
  let B := fun x : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b ^ 49 < a ^ 51 ∧ x = a * b
  let S := (Icc 2 n).filter fun q => 2 * q < n ∧ q < P q ∧ 4 ≤ P q ∧
    R q ∧ R (q + 2) ∧ R (P q - 2) ∧ R (P q)
  2 * ((S.filter fun q => B q).card + (S.filter fun q => B (q + 2)).card) < S.card

/-- Independent upper-side incidence budget, allowing equality. -/
def H3 : Prop := ∀ n : ℕ, 200000 < n →
  let P := fun q : ℕ => if n % 6 = 2 then n + q else n - (1 + (6 - n % 6) % 6) * q
  let R := fun x : ℕ => x ^ 49 < x.minFac ^ 100
  let B := fun x : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b ^ 49 < a ^ 51 ∧ x = a * b
  let S := (Icc 2 n).filter fun q => 2 * q < n ∧ q < P q ∧ 4 ≤ P q ∧
    R q ∧ R (q + 2) ∧ R (P q - 2) ∧ R (P q)
  2 * ((S.filter fun q => B (P q - 2)).card + (S.filter fun q => B (P q)).card) ≤ S.card

/-- The two factors are forced to be prime and within a narrow power ratio. -/
lemma rough_composite {x : ℕ} (hx : 2 ≤ x) (hr : x ^ 49 < x.minFac ^ 100)
    (hn : ¬ x.Prime) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b ^ 49 < a ^ 51 ∧ x = a * b := by
  let a := x.minFac
  let b := x / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : a ≤ b := Nat.minFac_le_div (by omega) hn
  have hx' : x = a * b := (Nat.mul_div_cancel' (Nat.minFac_dvd x)).symm
  have hbal : b ^ 49 < a ^ 51 := by
    apply (Nat.mul_lt_mul_left (pow_pos ha.pos 49)).mp
    rw [← mul_pow, ← pow_add, ← hx']
    exact hr
  refine ⟨a, b, ha, ?_, hab, hbal, hx'⟩
  by_contra hcomp
  have hb := ha.two_le.trans hab
  have hd : b.minFac ∣ x := dvd_trans (Nat.minFac_dvd b) (by
    rw [hx']
    exact dvd_mul_left _ _)
  have hmin : a ≤ b.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : b ≠ 1)).two_le hd
  have hs := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hcomp)
  exact (not_le_of_gt hbal) (calc
    a ^ 51 ≤ a ^ (2 * 49) := Nat.pow_le_pow_right ha.pos (by decide)
    _ = (a ^ 2) ^ 49 := pow_mul _ _ _
    _ ≤ b ^ 49 := Nat.pow_le_pow_left hs _)

/-- A necessary local density bound. Distinct differences occupy different
    cells of a rectangle of twin starts in *disjoint* windows. -/
lemma twin_windows (h : OMA.R_oeis_a219157_R1.H2) (M : ℕ) (hM : 6667 ≤ M) :
    M + 1 ≤ ((Icc (6 * M + 1) (18 * M)).filter fun a => a.Prime ∧ (a + 2).Prime).card *
      ((Icc 2 (6 * M)).filter fun b => b.Prime ∧ (b + 2).Prime).card := by
  let A := (Icc (6 * M + 1) (18 * M)).filter fun a => a.Prime ∧ (a + 2).Prime
  let B := (Icc 2 (6 * M)).filter fun b => b.Prime ∧ (b + 2).Prime
  have hw : ∀ m ∈ Icc M (2 * M), ∃ z ∈ A ×ˢ B, z.1 = 6 * m + z.2 := by
    intro m hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm
    obtain ⟨p, q, hp, hq, hlt, hpm, hqp, he⟩ :=
      h (6 * m + 2) (by omega) (by simp only [mem_insert, mem_singleton]; omega)
    rw [if_pos (by omega : (6 * m + 2) % 6 = 2)] at he
    have hq2 := hq.two_le
    refine ⟨(p - 2, q), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hpm, by
        rw [Nat.sub_add_cancel (by omega : 2 ≤ p)]; exact hp⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq2, by omega⟩, hq, hqp⟩
    · change p - 2 = 6 * m + q
      omega
  choose! z hz he using hw
  have hi : Set.InjOn z ↑(Icc M (2 * M)) := by
    intro i hi j hj hij
    have e := he i hi
    rw [hij] at e
    have := he j hj
    omega
  have hc := card_le_card_of_injOn (s := Icc M (2 * M)) (t := A ×ˢ B) z
    (fun m hm => hz m hm) hi
  rw [Nat.card_Icc, card_product] at hc
  change M + 1 ≤ A.card * B.card
  omega

/-- In particular a sparse subsequence of windows below the square-root
    threshold would refute the tail. -/
lemma square_obstruction (h : OMA.R_oeis_a219157_R1.H2) (M : ℕ) (hM : 6667 ≤ M) :
    4 * (M + 1) ≤
      ((Icc 2 (18 * M)).filter fun a => a.Prime ∧ (a + 2).Prime).card ^ 2 := by
  let A := (Icc (6 * M + 1) (18 * M)).filter fun a => a.Prime ∧ (a + 2).Prime
  let B := (Icc 2 (6 * M)).filter fun b => b.Prime ∧ (b + 2).Prime
  let T := (Icc 2 (18 * M)).filter fun a => a.Prime ∧ (a + 2).Prime
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro q ha hb
    have := (mem_Icc.mp (mem_filter.mp ha).1).1
    have := (mem_Icc.mp (mem_filter.mp hb).1).2
    omega
  have hs : A ∪ B ⊆ T := by
    intro q hq
    simp only [A, B, T, mem_union, mem_filter, mem_Icc] at hq ⊢
    rcases hq with ⟨⟨hl, hu⟩, ht⟩ | ⟨⟨hl, hu⟩, ht⟩ <;>
      exact ⟨⟨by omega, by omega⟩, ht⟩
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd] at hc
  calc
    4 * (M + 1) ≤ 4 * (A.card * B.card) := Nat.mul_le_mul_left _ (twin_windows h M hM)
    _ ≤ (A.card + B.card) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
    _ ≤ T.card ^ 2 := Nat.pow_le_pow_left hc _

/-- Quantitative first-moment transfer. Intersections of the four bad sets
    need no independence estimate. -/
lemma incidence_bound (S : Finset ℕ) (G A B C D : ℕ → Prop)
    (h : ∀ q ∈ S, ¬ A q → ¬ B q → ¬ C q → ¬ D q → G q) :
    S.card ≤ (S.filter G).card +
      ((S.filter A).card + (S.filter B).card + ((S.filter C).card + (S.filter D).card)) := by
  have hs : S ⊆ S.filter G ∪ ((S.filter A ∪ S.filter B) ∪ (S.filter C ∪ S.filter D)) := by
    intro q hq
    simp only [mem_union, mem_filter, hq, true_and]
    specialize h q hq
    tauto
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _))) _))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a219157_R1.H2 := by
  intro hfin hl hu n hn he
  by_cases hsmall : n ≤ 200000
  · exact hfin n hn hsmall he
  have hbig := Nat.lt_of_not_ge hsmall
  let P := fun q : ℕ => if n % 6 = 2 then n + q else n - (1 + (6 - n % 6) % 6) * q
  let R := fun x : ℕ => x ^ 49 < x.minFac ^ 100
  let B := fun x : ℕ => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ b ^ 49 < a ^ 51 ∧ x = a * b
  let S := (Icc 2 n).filter fun q => 2 * q < n ∧ q < P q ∧ 4 ≤ P q ∧
    R q ∧ R (q + 2) ∧ R (P q - 2) ∧ R (P q)
  have hL : 2 * ((S.filter fun q => B q).card + (S.filter fun q => B (q + 2)).card) <
      S.card := hl n hbig
  have hU : 2 * ((S.filter fun q => B (P q - 2)).card + (S.filter fun q => B (P q)).card) ≤
      S.card := hu n hbig
  have hp : ∀ x : ℕ, 2 ≤ x → R x → ¬ B x → x.Prime := by
    intro x hx hr hb
    by_contra hn'
    exact hb (rough_composite hx hr hn')
  have hm := incidence_bound S (fun q => Counted n (P q) q) (fun q => B q) (fun q => B (q + 2))
    (fun q => B (P q - 2)) (fun q => B (P q)) (by
      intro q hq h₁ h₂ h₃ h₄
      obtain ⟨hm, hcut, hlt, hp4, r₁, r₂, r₃, r₄⟩ := mem_filter.mp hq
      have hq2 := (mem_Icc.mp hm).1
      refine ⟨hp _ (by omega) r₄ h₄, hp _ hq2 r₁ h₁, hlt,
        hp _ (by omega) r₃ h₃, hp _ (by omega) r₂ h₂, ?_⟩
      by_cases h : n % 6 = 2
      · simp only [P, if_pos h]; omega
      · simp only [P, if_neg h] at hlt ⊢
        omega)
  have hg : 0 < (S.filter (fun q => Counted n (P q) q)).card := by omega
  obtain ⟨q, hq⟩ := card_pos.mp hg
  exact ⟨P q, q, (mem_filter.mp hq).2⟩

end OMA.R_oeis_a219157_R1_H2_R2
