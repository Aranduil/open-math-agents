import OMAStatements.S_oeis_a099119_c2

-- Credit: @Nocitule
-- AI-generated with OpenAI Codex (gpt-6).
-- Source: Tutescu's conjecture, https://oeis.org/A099119 (offset one).
-- Related: @para1lel's limiting primes in oeis-a099119.R1. Here we cancel
-- the entire old factorial at once and retain the residual modulus r.

namespace OMA.R_oeis_a099119_c2_R1

open OMA.S_oeis_a099119_c2

/- For a collision at m, cancel c = gcd(k(k+1), (m-1)!) from k(k+1).
The residual r divides m and is coprime to the unused part of (m-1)!.
A mixed square root of 1 modulo 4r is needed, with one prime of r on
each side. The two cases are full consumption of the index and a proper
residual divisor. Neither hypothesis uses the Kempner function. -/

def H1 : Prop :=
  ∀ m c x : ℕ, 2 ≤ m → c ∣ (m-1).factorial → Nat.Coprime m ((m-1).factorial / c) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ m) →
    x ^ 2 = 4 * m * c + 1 → 2 * m ∣ x - 1 ∨ 2 * m ∣ x + 1

def H2 : Prop :=
  ∀ m r c x : ℕ, 2 ≤ m → r ∣ m → r < m →
    c ∣ (m-1).factorial → Nat.Coprime r ((m-1).factorial / c) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ r) →
    x ^ 2 = 4 * r * c + 1 → 2 * r ∣ x - 1 ∨ 2 * r ∣ x + 1

private theorem spec {n : ℕ} (hn : 0 < n) :
    0 < kempner n ∧ n ∣ (kempner n).factorial := by
  exact Nat.sInf_mem (s := {j : ℕ | 0 < j ∧ n ∣ j.factorial})
    ⟨n, hn, Nat.dvd_factorial hn le_rfl⟩

private theorem gap {n m : ℕ} (hm : 2 ≤ m) (he : kempner n = m) :
    ¬ n ∣ (m-1).factorial := by
  intro h
  have : kempner n ≤ m-1 :=
    Nat.sInf_le (s := {j : ℕ | 0 < j ∧ n ∣ j.factorial}) ⟨by omega, h⟩
  omega

private theorem factors {k r : ℕ} (h : r ∣ k * (k+1)) (hl : ¬ r ∣ k) (hr : ¬ r ∣ k+1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p * q ∣ r := by
  obtain ⟨p,hp,dp⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd r k) (fun e =>
    hr ((show Nat.Coprime r k from e).dvd_of_dvd_mul_left h))
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd r (k+1)) (fun e =>
    hl ((show r.Coprime (k+1) from e).dvd_of_dvd_mul_right h))
  have hpk := dp.trans (Nat.gcd_dvd_right _ _)
  have hqk := dq.trans (Nat.gcd_dvd_right _ _)
  have ne : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub hqk hpk)
  exact ⟨p,q,hp,hq,ne,(hp.coprime_iff_not_dvd.mpr (fun d =>
    ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))).mul_dvd_of_dvd_of_dvd
    (dp.trans (Nat.gcd_dvd_left _ _)) (dq.trans (Nat.gcd_dvd_left _ _))⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099119_c2.main := by
  intro full proper k hk he
  let m := kempner k
  have he' : kempner (k+1) = m := he.symm
  have h₁ : k ∣ m.factorial := (spec hk).2
  have h₂ : k+1 ∣ m.factorial := he' ▸ (spec (n := k+1) (by omega)).2
  have hm : 2 ≤ m := by
    by_contra! small
    have hpos : 0 < m := (spec hk).1
    have hm1 : m = 1 := by omega
    rw [hm1, Nat.factorial_one] at h₂
    have := Nat.le_of_dvd (by decide : 0 < 1) h₂
    omega
  let F := (m-1).factorial
  let D := k * (k+1)
  let c := D.gcd F
  let r := D / c
  have hd : 0 < D := Nat.mul_pos hk (by omega)
  have hc : 0 < c := Nat.gcd_pos_of_pos_left F hd
  have cf : c ∣ F := Nat.gcd_dvd_right _ _
  have rc : r * c = D := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have rf : r.Coprime (F / c) := Nat.coprime_div_gcd_div_gcd hc
  have dvd : D ∣ m * F := by
    have h : D ∣ m.factorial :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)).mul_dvd_of_dvd_of_dvd h₁ h₂
    have eq : m.factorial = m * F := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ m by omega)] using Nat.factorial_succ (m-1)
    rwa [eq] at h
  have rm : r ∣ m := by
    apply rf.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_right hc
    rw [rc, mul_assoc, Nat.div_mul_cancel cf]
    exact dvd
  have rd : r ∣ k * (k+1) := ⟨c, rc.symm⟩
  have left : ¬ r ∣ k := by
    intro h
    apply gap hm (show kempner (k+1) = m from he')
    apply dvd_trans _ cf
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < r from Nat.pos_of_dvd_of_pos rd hd)
    rw [rc]
    exact Nat.mul_dvd_mul_right h (k+1)
  have right : ¬ r ∣ k+1 := by
    intro h
    apply gap hm (show kempner k = m from rfl)
    apply dvd_trans _ cf
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < r from Nat.pos_of_dvd_of_pos rd hd)
    rw [rc, mul_comm r k]
    exact Nat.mul_dvd_mul_left k h
  have hsplit := factors rd left right
  have sq : (2*k+1)^2 = 4*r*c+1 := by
    rw [mul_assoc 4 r c, rc]
    unfold D
    ring
  have signs : 2*r ∣ 2*k+1-1 ∨ 2*r ∣ 2*k+1+1 := by
    rcases (Nat.le_of_dvd (by omega : 0 < m) rm).eq_or_lt with eq | lt
    · rw [eq] at rf hsplit sq ⊢
      exact full m c _ hm cf rf hsplit sq
    · exact proper m r c _ hm rm lt cf rf hsplit sq
  rcases signs with a | b
  · exact left (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (by simpa using a))
  · rw [show 2*k+1+1 = 2*(k+1) by omega] at b
    exact right (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) b)

end OMA.R_oeis_a099119_c2_R1

