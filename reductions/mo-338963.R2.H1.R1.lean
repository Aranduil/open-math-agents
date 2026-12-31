import OMAReductions.R_mo_338963_R2
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic

namespace OMA.MO338963

open Finset
open scoped BigOperators

private theorem factorization_lt_of_not_dvd {p a t : ℕ} (hp : p.Prime)
    (ht : 0 < t) (hnot : ¬ p ^ a ∣ t) : t.factorization p < a :=
  lt_of_not_ge fun h => hnot ((hp.pow_dvd_iff_le_factorization ht.ne').2 h)

/-- A positive offset not divisible by the chosen prime power and its
complement in n have the same valuation at that prime. -/
theorem offset_factorization_eq {p a n t : ℕ} (hp : p.Prime) (hdvd : p ^ a ∣ n)
    (ht : 0 < t) (htn : t < n) (htnot : ¬ p ^ a ∣ t) :
    (n - t).factorization p = t.factorization p := by
  have hnt : n - t ≠ 0 := by omega
  have htval := factorization_lt_of_not_dvd hp ht htnot
  have hdiv (b : ℕ) (hb : b ≤ a) : p ^ b ∣ n - t ↔ p ^ b ∣ t := by
    have hn' := (pow_dvd_pow p hb).trans hdvd
    constructor
    · intro hd
      have hh := Nat.dvd_sub hn' hd
      simpa only [Nat.sub_sub_self htn.le] using hh
    · exact Nat.dvd_sub hn'
  apply le_antisymm
  · by_contra! hbig
    have hsucc : t.factorization p + 1 ≤ a := by omega
    have hnd := (hp.pow_dvd_iff_le_factorization hnt).2
      (show t.factorization p + 1 ≤ (n-t).factorization p by omega)
    have htd := (hdiv _ hsucc).1 hnd
    have hfalse := (hp.pow_dvd_iff_le_factorization ht.ne').1 htd
    omega
  · apply (hp.pow_dvd_iff_le_factorization hnt).1
    exact (hdiv _ htval.le).2 ((hp.pow_dvd_iff_le_factorization ht.ne').2 le_rfl)

private theorem valuation_mul {x y p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x*y).factorization p = x.factorization p + y.factorization p := by
  simp only [Nat.factorization_mul hx hy, Finsupp.add_apply]

/-- Each prime power dividing n divides k or meets the product window k+2,…,j. -/
theorem primePower_window_of_paseman {n k j p a : ℕ} (hp : p.Prime) (hdvd : p ^ a ∣ n)
    (hk : 3 ≤ k) (hkj : k + 2 ≤ j) (hjn : j < n)
    (heq : (k - 1) * n * (∏ t ∈ Icc (k + 1) j, t) =
      (n - 1) * (n - k) * (∏ t ∈ Icc (k + 2) j, (n - t))) :
    p ^ a ∣ k ∨ ∃ t ∈ Icc (k+2) j, p ^ a ∣ t := by
  by_cases hkdiv : p ^ a ∣ k
  · exact Or.inl hkdiv
  · right
    by_contra hnone
    let s := Icc (k + 2) j
    let P := ∏ t ∈ s, t
    let Q := ∏ t ∈ s, (n - t)
    have hzP (t : ℕ) (ht : t ∈ s) : t ≠ 0 := by
      have ht' := mem_Icc.mp ht
      omega
    have hzQ (t : ℕ) (ht : t ∈ s) : n-t ≠ 0 := by
      have ht' := mem_Icc.mp ht
      omega
    have hP : P ≠ 0 := prod_ne_zero_iff.mpr hzP
    have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr hzQ
    have hPn : P.factorization p = ∑ t ∈ s, t.factorization p :=
      Nat.factorization_prod_apply hzP
    have hQn : Q.factorization p = ∑ t ∈ s, (n-t).factorization p :=
      Nat.factorization_prod_apply hzQ
    have hs : (∑ t ∈ s, (n-t).factorization p) = ∑ t ∈ s, t.factorization p := by
      apply sum_congr rfl
      intro t ht
      obtain ⟨hl, hh⟩ := mem_Icc.mp ht
      exact offset_factorization_eq hp hdvd (by omega) (by omega)
        (fun hd => hnone ⟨t, ht, hd⟩)
    have hpeel : (∏ t ∈ Icc (k+1) j, t) = (k+1)*P := by
      have hi : Icc (k+1) j = insert (k+1) s := by
        ext t
        simp only [s, mem_Icc, mem_insert]
        omega
      have hm : k+1 ∉ s := by simp [s]
      rw [hi, prod_insert hm]
    have hkm : k-1 ≠ 0 := by omega
    have hkp : k+1 ≠ 0 := by omega
    have hn : n ≠ 0 := by omega
    have hn1 : n-1 ≠ 0 := by omega
    have hnk : n-k ≠ 0 := by omega
    have hnval := (hp.pow_dvd_iff_le_factorization hn).1 hdvd
    have hkval := factorization_lt_of_not_dvd hp (show 0 < k by omega) hkdiv
    have hnot1 : ¬ p^a ∣ 1 := fun hd => hkdiv (hd.trans (one_dvd k))
    have hval1 : (n-1).factorization p = 0 := by
      rw [offset_factorization_eq hp hdvd (t := 1) (by omega) (by omega) hnot1]
      simp
    have hvalk : (n-k).factorization p = k.factorization p :=
      offset_factorization_eq hp hdvd (by omega) (by omega) hkdiv
    have hv := congrArg (fun x : ℕ => x.factorization p) heq
    change ((k-1)*n*(∏ t ∈ Icc (k+1) j,t)).factorization p =
      ((n-1)*(n-k)*Q).factorization p at hv
    rw [hpeel, valuation_mul (mul_ne_zero hkm hn) (mul_ne_zero hkp hP),
      valuation_mul hkm hn, valuation_mul hkp hP, valuation_mul (mul_ne_zero hn1 hnk) hQ,
      valuation_mul hn1 hnk, hPn, hQn, hs, hval1, hvalk] at hv
    omega

/-- In particular, every prime power dividing n is at most j. -/
theorem primePower_le_j_of_paseman {n k j p a : ℕ} (hp : p.Prime) (hdvd : p ^ a ∣ n)
    (hk : 3 ≤ k) (hkj : k + 2 ≤ j) (hjn : j < n)
    (heq : (k - 1) * n * (∏ t ∈ Icc (k + 1) j, t) =
      (n - 1) * (n - k) * (∏ t ∈ Icc (k + 2) j, (n - t))) :
    p ^ a ≤ j := by
  rcases primePower_window_of_paseman hp hdvd hk hkj hjn heq with h | ⟨t, ht, hd⟩
  · exact (Nat.le_of_dvd (by omega : 0 < k) h).trans (by omega)
  · obtain ⟨hl, hh⟩ := mem_Icc.mp ht
    exact (Nat.le_of_dvd (by omega : 0 < t) hd).trans hh

end OMA.MO338963

/-! Each prime power dividing the row index divides the competing index
or meets the part of the product strictly above its successor. -/

namespace OMA.R_mo_338963_R2_H1_R1

open Finset
open scoped BigOperators

private def Restricted (n k j : ℕ) : Prop :=
  8 ≤ n → ¬ IsPrimePow n →
    ¬ (∃ p a : ℕ, p.Prime ∧ 2 < p ∧ 0 < a ∧ n = 2*p^a) →
    (∀ p m a : ℕ, p.Prime → 2 < p → 0 < m → m ≤ p → 0 < a →
      n = m*p^a → ∃ t u : ℕ, 0 < t ∧ t < m ∧ u < m ∧ k = p^a*t ∧
        (((m-1).choose u : ℕ) : ZMod p)^2 = ((m.choose t : ℕ) : ZMod p)^2) →
    3 ≤ k → k + 2 ≤ j → 2 * j ≤ n - 1 →
    (∀ p a : ℕ, p.Prime → p^a ∣ n → p^a ∣ k ∨ ∃ t ∈ Icc (k+2) j, p^a ∣ t) →
    (k - 1) * n * (∏ t ∈ Finset.Icc (k + 1) j, t) ≠
      (n - 1) * (n - k) * (∏ t ∈ Finset.Icc (k + 2) j, (n - t))

/-- Even row indices, where the window condition also applies at p = 2. -/
def H1 : Prop := ∀ n k j : ℕ, Even n → Restricted n k j

/-- Odd row indices. -/
def H2 : Prop := ∀ n k j : ℕ, Odd n → Restricted n k j

theorem main : H1 → H2 → OMA.R_mo_338963_R2.H1 := by
  intro hEven hOdd n k j hn hpp htwice hgrid hk hkj hjn heq
  have hbound (p a : ℕ) (hp : p.Prime) (hd : p^a ∣ n) :
      p^a ∣ k ∨ ∃ t ∈ Icc (k+2) j, p^a ∣ t :=
    OMA.MO338963.primePower_window_of_paseman hp hd hk hkj (by omega) heq
  have hr : Restricted n k j := (Nat.even_or_odd n).elim (hEven n k j) (hOdd n k j)
  exact hr hn hpp htwice hgrid hk hkj hjn hbound heq

end OMA.R_mo_338963_R2_H1_R1
