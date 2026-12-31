import OMAReductions.R_mo_299682_R1
import Mathlib

section

open OMA.S_mo_299682 Polynomial
open scoped LaurentPolynomial

private lemma pos (p : P) {k : ℤ} (hk : k < 0) : (toLaurentAlg p).coeff k = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨n, e⟩ => by
    change (n : ℤ) = k at e; omega

private lemma neg (p : P) {k : ℤ} (hk : 0 < k) : (reverseChart p).coeff k = 0 :=
  (LaurentPolynomial.invert_apply _ _).trans (pos p (by omega))

private lemma shift (n : ℤ) (a : L) (k : ℤ) : (a * LaurentPolynomial.T n).coeff k = a.coeff (k - n) :=
  (AddMonoidAlgebra.coeff_mul_single_apply a 1 n k).trans (by rw [mul_one, sub_eq_add_neg])

private lemma L0 {z : Cₒ} (hz : z ∈ leftLine 0) {k : ℤ} (hk : k < 0) : z.im.coeff k = 0 := by
  obtain ⟨p, rfl⟩ := hz
  simpa [chartLineMap] using pos p.2 hk

private lemma h1 (r : P →ₐ[ℂ] L) (n : ℤ) : (1 : Cₒ) ∈ (chartLineMap r n).range :=
  ⟨(1, 0), by ext : 1 <;> simp [chartLineMap, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩

private lemma mulF {q a : Cₒ} (hq : q ∈ leftLine (-1)) (ha : a ∈ leftLine 0) :
    q * a ∈ leftLine (-1) := by
  obtain ⟨⟨p, q⟩, rfl⟩ := hq
  obtain ⟨⟨r, s⟩, rfl⟩ := ha
  refine ⟨(p * r + (X ^ 4 - 1) * q * s, X * p * s + q * r), ?_⟩
  have e : h * LaurentPolynomial.T (-1) = LaurentPolynomial.T 4 - 1 := by
    rw [h, sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    rfl
  have e' : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 : L) = 1 := by
    rw [← LaurentPolynomial.T_add]
    rfl
  ext : 1 <;> simp [chartLineMap, -mul_eq_mul_right_iff]
  · linear_combination -(toLaurent q * toLaurent s) * e
  · linear_combination (toLaurent p * toLaurent s) * e'

private lemma mulR {q a : Cₒ} (hq : q ∈ rightLine (-3)) (ha : a ∈ rightLine (-3)) :
    q * a ∈ rightLine (-3) := by
  have k (z : Cₒ) : z ∈ rightLine (-3) ↔ z ∈ rightChart.range :=
    ⟨fun ⟨p, e⟩ => ⟨⟨p.1, p.2⟩, e⟩, fun ⟨b, e⟩ => ⟨(b.re, b.im), e⟩⟩
  rw [k] at *
  exact mul_mem hq ha

theorem OMA.solution : OMA.R_mo_299682_R1.H4 := by
  constructor
  · have act (q : Cₒ) (w : Index → Cₒ) : matAction (q • ![![0, 1], 0]) w = ![q * w 1, 0] := by
      ext1 i; fin_cases i <;> simp [matAction]
    refine ⟨⟨![![0, 1], 0], fun q hq w hw => ?_, fun q hq w hw => ?_⟩,
      fun e => one_ne_zero (α := Cₒ) (congrFun (congrFun (congrArg Subtype.val e) 0) 1)⟩
    · rw [act]; exact ⟨mulF hq hw.2, lineO.left.zero_mem⟩
    · rw [act]; exact ⟨mulR hq hw.2, lineO.right.zero_mem⟩
  · rintro ⟨M, hM⟩
    refine Subtype.ext (funext₂ fun i j => show M i j = 0 from ?_)
    have he (S T : Submodule ℂ Cₒ) (a : (1 : Cₒ) ∈ S) (b : (1 : Cₒ) ∈ T) :
        Pi.single j 1 ∈ vectorLattice S T := by
      fin_cases j
      exacts [⟨a, T.zero_mem⟩, ⟨S.zero_mem, b⟩]
    have act (q : Cₒ) (r : Index) : matAction (q • M) (Pi.single j 1) r = q * M r j := by
      fin_cases j <;> simp [matAction]
    have hL (q) (hq : q ∈ leftLine (-1)) : q * M i j ∈ leftLine 0 := by
      have H := hM.1 q hq _ (he _ _ (h1 _ _) (h1 _ _))
      rw [← act]; fin_cases i; exacts [H.1, H.2]
    obtain ⟨n, hn, p, e⟩ : ∃ n < 0, M i j ∈ rightLine n := by
      have H := hM.2 1 (h1 _ _) _ (he _ _ (h1 _ _) (h1 _ _))
      rw [← one_mul (M i j), ← act]
      fin_cases i
      exacts [⟨-2, by omega, H.1⟩, ⟨-3, by omega, H.2⟩]
    ext k
    · by_cases hk : 0 < k
      · rw [← e]; exact neg _ hk
      · simpa [chartLineMap, shift] using L0 (hL _ ⟨(0, 1), rfl⟩) (k := k - 1) (by omega)
    · by_cases hk : k < 0
      · exact L0 (one_mul (M i j) ▸ hL 1 (h1 _ _)) hk
      · simp [← e, chartLineMap, shift]; exact neg _ (by omega)

end
