import OMAReductions.R_oeis_a099501_R1_H2_R1

/-!
OEIS A099501, Granville and Selfridge's interval question.
A reduction of the lower strip of @manolosake. The use of two multiples of
squares follows the pair approach in the earlier notes on this branch and
the pair test of @thematthewdunlop-cpu. Here the multiplier is obtained by
linearizing the square at a rational centre, with an exact remainder bound.

Put Q = 2q² < P = p² < Q+t. If 2n ≡ ⌊Q/t⌋ (mod t), write
2n = ⌊Q/t⌋ + th. With c = Q mod t this gives
  t²(hQ − n²) = cQ − (tn − Q)²,
  t²((n+1)² − hP) = (2t − (P−Q) − c)P + (t(n+1) − P)².
Thus we cover an entire progression inside a band around Q/t.
The remaining hypotheses concern rows avoiding all such bands, split
at the small and large discrepancy threshold of @minimumnz.
-/

namespace OMA.R_oeis_a099501_R1_H2_R1_H1_R2

theorem pairFromBand (n p q t : ℕ) (hp : 2*q^2 < p^2) (ht : p^2 < 2*q^2+t)
    (hr : 2*n % t = (2*q^2 / t) % t)
    (close : ((t : ℤ)*n - 2*(q : ℤ)^2)^2 < (2*q^2 % t : ℕ) * (2*(q : ℤ)^2)) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2 := by
  let Q := 2*q^2
  let P := p^2
  let c := Q % t
  have tpos : 0 < t := by omega
  have ct : c < t := Nat.mod_lt _ tpos
  have dec : c + t * (Q / t) = Q := Nat.mod_add_div _ _
  have close' : ((t : ℤ)*n - Q)^2 < (c : ℤ)*Q := by
    simpa [Q, c] using close
  have low : Q / t ≤ 2*n := by
    by_contra! h
    have big := Nat.mul_le_mul_left t h.le
    have lin : (t : ℤ)*(2*n) ≤ (Q:ℤ) - c := by
      have hb : t*(2*n)+c ≤ Q := by omega
      exact le_sub_iff_add_le.mpr (by exact_mod_cast hb)
    nlinarith [sq_nonneg ((t:ℤ)*n), mul_le_mul_of_nonneg_right lin
      (show (0:ℤ) ≤ Q by positivity)]
  obtain ⟨h, hh⟩ : ∃ h : ℕ, 2*n = Q / t + t*h := by
    have rr : 2*n % t = Q / t % t := hr
    refine ⟨(2*n)/t - Q/t/t, ?_⟩
    rw [Nat.mul_sub]
    have hd := Nat.mod_add_div (2*n) t
    have hq := Nat.mod_add_div (Q/t) t
    omega
  have hh' : t^2*h + Q = 2*t*n + c := by
    have hmul := congrArg (fun z : ℕ => t*z) hh
    nlinarith only [hmul,dec]
  have lo : n^2 < h*Q := by
    have hcast : (t:ℤ)^2*h + Q = 2*t*n + c := by exact_mod_cast hh'
    have hlo : (t:ℤ)^2*n^2 < (t:ℤ)^2*(h*Q) := by
      nlinarith only [close', congrArg (fun z : ℤ => z*Q) hcast]
    have hb := lt_of_mul_lt_mul_left hlo (sq_nonneg _)
    exact_mod_cast hb
  have hi : h*P < (n+1)^2 := by
    have hcast : (t:ℤ)^2*h + Q = 2*t*n + c := by exact_mod_cast hh'
    have den : P + c < Q + 2*t := by omega
    have den' : (P:ℤ) + c < Q + 2*t := by exact_mod_cast den
    have ppos : (0:ℤ) < P := by exact_mod_cast (show 0 < P by omega)
    have hhi : (t:ℤ)^2*(h*P) < (t:ℤ)^2*((n:ℤ)+1)^2 := by
      nlinarith only [sq_nonneg ((t:ℤ)*(n+1) - P), mul_lt_mul_of_pos_right den' ppos,
        congrArg (fun z : ℤ => z*P) hcast]
    have hb := lt_of_mul_lt_mul_left hhi (sq_nonneg _)
    exact_mod_cast hb
  have hpos : 0 < h := Nat.pos_of_mul_pos_right (Nat.zero_le _ |>.trans_lt lo)
  have xy : h*Q < h*P := Nat.mul_lt_mul_of_pos_left hp hpos
  refine ⟨{h*Q, h*P}, ⟨h*Q, by simp⟩, ?_, ?_, h*p*q, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_Icc]
    omega
  · simp [xy.ne]
  · rw [Finset.prod_insert (by simp [xy.ne]), Finset.prod_singleton]
    unfold Q P
    ring

def H1 : Prop :=
  ∀ n a : ℕ, 30 < n → 2 * a ^ 2 ≤ n ^ 2 →
    n ^ 2 + 2 * n ≤ 2 * a ^ 2 + 3 * a → a % 6 ≠ 5 →
    (n^2 - 2*a^2)^2 ≤ n →
    (∀ p q t : ℕ, 2*q^2 < p^2 → p^2 < 2*q^2+t →
      2*n % t = (2*q^2 / t) % t →
      (2*q^2 % t : ℕ) * (2*(q : ℤ)^2) ≤ ((t : ℤ)*n - 2*(q : ℤ)^2)^2) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2

def H2 : Prop :=
  ∀ n a : ℕ, 30 < n → 2 * a ^ 2 ≤ n ^ 2 →
    n ^ 2 + 2 * n ≤ 2 * a ^ 2 + 3 * a → a % 6 ≠ 5 →
    (n^2 - 2*a^2)^2 > n →
    (∀ p q t : ℕ, 2*q^2 < p^2 → p^2 < 2*q^2+t →
      2*n % t = (2*q^2 / t) % t →
      (2*q^2 % t : ℕ) * (2*(q : ℤ)^2) ≤ ((t : ℤ)*n - 2*(q : ℤ)^2)^2) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1) ∧
      S.card ≤ 3 ∧ ∃ m : ℕ, ∏ x ∈ S, x = 2 * m ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a099501_R1_H2_R1.H1 := by
  intro small large n a hn hlow hhigh hres
  by_cases excluded : ∀ p q t : ℕ, 2*q^2 < p^2 → p^2 < 2*q^2+t →
      2*n % t = (2*q^2 / t) % t →
      (2*q^2 % t : ℕ) * (2*(q : ℤ)^2) ≤ ((t : ℤ)*n - 2*(q : ℤ)^2)^2
  · rcases le_or_gt ((n^2 - 2*a^2)^2) n with hd | hd
    · exact small n a hn hlow hhigh hres hd excluded
    · exact large n a hn hlow hhigh hres hd excluded
  push Not at excluded
  obtain ⟨p,q,t,hp,ht,hr,hclose⟩ := excluded
  exact pairFromBand n p q t hp ht hr hclose

end OMA.R_oeis_a099501_R1_H2_R1_H1_R2
