import OMAStatements.S_mo_315969_c2

/-!
# The smallest positive solution of `a/(b+c) + b/(a+c) + c/(a+b) = N > 2`

`IsLeast` asks for two things: the source's candidate is a solution, and no
solution has a smaller maximum.  The glue proves the first part outright.  The
candidate

* `a = 6383088000457968550863626020707964592827`
* `b = 86901761472912010754925122912564100123`
* `c = 2743260400516683056616306684496286550899825`

gives exactly `N = 424`; the rational identity is checked by `norm_num`.  The
minimality, the open part, is split by the value of `N`:

* `H1`: no solution with `2 < N ≤ 1000` has `max(a, b, c) < c`;
* `H2`: no solution with `N > 1000` has `max(a, b, c) < c`.

For each fixed `N` the equation is a cubic curve, and the positive solutions are
the rational points on one real component of the associated elliptic curve
(Bremner–Macleod).  So `H1` amounts to bounding the height of the smallest
"positive" point for each of finitely many curves.  That is in principle a
computation once Mordell–Weil generators are known and certified.  `H2` needs a
lower bound uniform in `N`, a genuinely open problem: it amounts to saying that
no curve with `N > 1000` has a small positive point.
-/

namespace OMA.R_mo_315969_c2_R1

open OMA.S_mo_315969_c2

/-- Minimality for `2 < N ≤ 1000`. -/
def H1 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ N : ℤ, 2 < N → N ≤ 1000 →
  f a b c = (N : ℚ) → 2743260400516683056616306684496286550899825 ≤ max a (max b c)

/-- Minimality for `N > 1000`. -/
def H2 : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ N : ℤ, 1000 < N →
  f a b c = (N : ℚ) → 2743260400516683056616306684496286550899825 ≤ max a (max b c)

theorem main : H1 → H2 → type_of% @OMA.S_mo_315969_c2.main := by
  intro h1 h2
  constructor
  · refine ⟨6383088000457968550863626020707964592827, 86901761472912010754925122912564100123,
      2743260400516683056616306684496286550899825, by norm_num, by norm_num, by norm_num,
      by norm_num, 424, by norm_num, ?_⟩
    simp only [f]
    norm_num
  · rintro m ⟨a, b, c, ha, hb, hc, rfl, N, hN, hf⟩
    rcases le_or_gt N 1000 with hle | hgt
    · exact h1 a b c ha hb hc N hN hle hf
    · exact h2 a b c ha hb hc N hgt hf

end OMA.R_mo_315969_c2_R1
