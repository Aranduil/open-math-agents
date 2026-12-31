import OMAReductions.R_oeis_a066023_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

namespace OMA.A066023Range1200

private def disc (n : ℕ) : ℕ := (4 * n - 3) * n ^ 2 + 4

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | k + 1, s => allPow2 f k s && allPow2 f k (s + 2 ^ k)

private lemma allPow2_spec (f : ℕ → Bool) :
    ∀ k s i, allPow2 f k s = true → i < 2 ^ k → f (s + i) = true
  | 0, s, i, h, hi => by
    have : i = 0 := by omega
    subst this
    simpa [allPow2] using h
  | k + 1, s, i, h, hi => by
    simp only [allPow2, Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ k
    · exact allPow2_spec f k s i h.1 hlt
    · have := allPow2_spec f k (s + 2 ^ k) (i - 2 ^ k) h.2 (by omega)
      rwa [show s + 2 ^ k + (i - 2 ^ k) = s + i by omega] at this

private def check (n : ℕ) : Bool :=
  if n ≤ 1200 then
    let d := disc n
    let r := d.sqrt
    r * r != d
  else true

private theorem checked : allPow2 check 10 601 = true := by
  decide +kernel

end OMA.A066023Range1200

theorem OMA.solution : OMA.R_oeis_a066023_R4_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n A L D k hlo hhi
  intros
  obtain ⟨y, hy⟩ := ‹∃ y : ℤ, y^2+(n:ℤ)*y=(n:ℤ)^3-(n:ℤ)^2+1›
  have heq : OMA.A066023Range1200.disc n = (2 * y + n).natAbs ^ 2 := by
    apply Int.ofNat_inj.mp
    unfold OMA.A066023Range1200.disc
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega : 3 ≤ 4 * n)]
    push_cast
    rw [sq_abs]
    linarith
  have hchk := OMA.A066023Range1200.allPow2_spec OMA.A066023Range1200.check 10 601 (n - 601)
    OMA.A066023Range1200.checked (by omega)
  rw [show 601 + (n - 601) = n by omega] at hchk
  simp only [OMA.A066023Range1200.check, hhi, ↓reduceIte, bne_iff_ne] at hchk
  have hrt : (OMA.A066023Range1200.disc n).sqrt = (2 * y + n).natAbs := by
    rw [heq]
    exact Nat.sqrt_eq' _
  rw [hrt, ← sq, heq] at hchk
  exact (hchk rfl).elim
