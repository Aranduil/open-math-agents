import OMAReductions.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU for the two shifted comparisons.
-- Credit: @MattGaiser (#401344) and @iKzN (#406178) for the integer row lemmas
-- through compareG. Here symmetry uses the parent's mirror lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401344
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406178

open OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1
open OMA.S_arxiv_2402_15886 Polynomial

namespace ShiftedPair

-- Begin adapted integer row lemmas from #401344.
variable (G : ℤ → ℤ → ℤ → ℤ)
  (hg : ∀ L r d, G L r d = if d < 0 then 0 else (gaussianAt L.toNat r).coeff d.toNat)

include hg

private lemma out (L r d : ℤ) (hL : 0 ≤ L) (hr : r < 0 ∨ L < r) : G L r d = 0 := by
  rw [hg, outside (L:=L.toNat) (r:=r) (by omega)]
  simp

private lemma shift (L r d e : ℤ) (hL : 0 ≤ L) (he : 0 ≤ e ∨ r < 0 ∨ L < r) :
    G L r (d-e) = if d < 0 then 0 else
      (X ^ e.toNat * gaussianAt L.toNat r).coeff d.toNat := by
  rw [hg]
  rcases he with he | he
  · rw [coeff_X_pow_mul']
    split_ifs <;> first | omega | (congr 1; omega)
  · rw [outside (L:=L.toNat) (r:=r) (by omega)]
    simp

private lemma left (L r d : ℤ) (h : 1 ≤ L) :
    G L r d = G (L-1) r d + G (L-1) (r-1) (d-(L-r)) := by
  rw [shift G hg _ _ _ _ (by omega) (by omega), hg, hg, show L.toNat = (L-1).toNat+1 by omega,
    pas, show ((L-1).toNat:ℤ)+1-r = L-r by omega, coeff_add]
  split <;> simp

private lemma right (L r d : ℤ) (h : 1 ≤ L) :
    G L r d = G (L-1) (r-1) d + G (L-1) r (d-r) := by
  rw [shift G hg _ _ _ _ (by omega) (by omega), hg, hg, show L.toNat = (L-1).toNat+1 by omega,
    backwards, coeff_add]
  split <;> simp

private lemma sym (L r d : ℤ) (h : 0 ≤ L) : G L r d = G L (L-r) d := by
  rw [hg, hg, mirror L.toNat r, show (L.toNat : ℤ) - r = L - r by omega]

private lemma pos (L r d : ℤ) (h : 0 ≤ L) : 0 ≤ G L r d := by
  by_cases h0 : L = 0
  · by_cases hr : r = 0
    · subst r; subst L
      have h1 : gaussianAt 0 0 = 1 := rfl
      simp only [hg, Int.toNat_zero, h1, coeff_one]
      split_ifs <;> omega
    rw [out G hg L r d h (by omega)]
  rw [left G hg L r d (by omega)]
  exact add_nonneg (pos _ _ _ (by omega)) (pos _ _ _ (by omega))
termination_by L.toNat
decreasing_by all_goals omega

-- A direct two-index comparison: the distances m-r stay fixed in both children.
private lemma compareG (L r m d e : ℤ) (hr : r ≤ m) (hm : m+r ≤ L)
    (hl : 0 ≤ L) (he : 0 ≤ e) (ht : e ≤ (m-r)*(L-m-r)) :
    G L r (d-e) ≤ G L m d := by
  by_cases ho : r < 0
  · rw [out G hg L r _ hl (Or.inl ho)]
    exact pos G hg _ _ _ hl
  by_cases heq : m+r = L
  · rw [show e = 0 by rw [show L-m-r = 0 by omega, mul_zero] at ht; omega,
      sub_zero, sym G hg L r d hl, show L-r = m by omega]
  have h : 1 ≤ L := by omega
  by_cases he' : e < m-r
  · rw [sym G hg L m d hl, left G hg L r _ h, left G hg L (L-m) _ h,
      show d-e-(L-r) = d-(L-(L-m))-(e+(L-m-r)) by ring]
    have hh : e ≤ (L-m-r)*(m-r-1) := by
      nlinarith [mul_nonneg (show 0 ≤ L-m-r-1 by omega) (show 0 ≤ m-r-1 by omega)]
    exact add_le_add (compareG _ r (L-m) _ e (by omega) (by omega) (by omega) he
      (by nlinarith only [hh]))
      (compareG _ (r-1) (L-m-1) _ (e+(L-m-r)) (by omega) (by omega) (by omega)
        (by omega) (by nlinarith only [ht]))
  · have he' : 0 ≤ e-(m-r) := by omega
    rw [right G hg L r _ h, right G hg L m _ h,
      show d-e-r = d-m-(e-(m-r)) by ring]
    exact add_le_add (compareG _ (r-1) (m-1) _ e (by omega) (by omega) (by omega)
      he (by nlinarith only [ht, hr]))
      (compareG _ r m _ (e-(m-r)) hr (by omega) (by omega) he' (by nlinarith only [ht]))
termination_by L.toNat
decreasing_by all_goals omega

omit hg in
private lemma shifted (n : ℕ) (r m : ℤ) (p q d : ℕ)
    (hr : r ≤ m) (hm : m+r ≤ n) (hp : p ≤ q)
    (hq : (q : ℤ) - p ≤ (m-r)*((n : ℤ)-m-r)) :
    (X^q * gaussianAt n r).coeff d ≤ (X^p * gaussianAt n m).coeff d := by
  let g := fun L i j : ℤ => if j < 0 then (0 : ℤ) else (gaussianAt L.toNat i).coeff j.toNat
  have cmp := compareG g (fun _ _ _ => rfl) n r m ((d : ℤ)-p) ((q : ℤ)-p)
    hr hm (by omega) (by omega) hq
  rw [show (d : ℤ)-p-(q-p) = d-q by ring,
      shift g (fun _ _ _ => rfl) n r d q (by omega) (by omega),
      shift g (fun _ _ _ => rfl) n m d p (by omega) (by omega)] at cmp
  simpa only [Int.toNat_natCast, Int.natCast_nonneg, not_false_eq_true,
    not_lt_of_ge, if_false] using cmp

end ShiftedPair

theorem OMA.solution : OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro L hL r m p q hr hm hp hq T d
  have gap : (q.toNat : ℤ) - p.toNat ≤ (m-r)*((L:ℤ)-m-r-1) := by omega
  unfold T
  rw [mul_add,mul_add,coeff_add,coeff_add,← mul_assoc,← mul_assoc,
    ← pow_add,← pow_add]
  apply add_le_add
  · apply ShiftedPair.shifted _ _ _ _ _ _ hr (by omega) (by omega)
    rw [show ((L-1 : ℕ) : ℤ) = L-1 by omega]
    linarith only [gap]
  · -- The second row gains three units of width per unit of m-r.
    apply ShiftedPair.shifted _ _ _ _ _ _ (by omega) (by omega) (by omega)
    push_cast
    rw [show ((L-2 : ℕ) : ℤ) = L-2 by omega]
    have extra : (((L:ℤ)-r).toNat : ℤ) - ((L:ℤ)-m).toNat ≤ m-r := by omega
    linarith only [gap,extra,hr]
