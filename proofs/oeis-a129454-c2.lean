import OMAStatements.S_oeis_a129454_c2
import Mathlib

namespace OMA.OEISA129454C2

open OMA.S_oeis_a129454_c2

open OMA.S_oeis_a129454_c2

theorem tupleGCD_pos {n : ℕ} (v : Fin 3 → Fin n) : 0 < tupleGCD v := by
  rcases Nat.eq_zero_or_pos (tupleGCD v) with h | h
  · unfold tupleGCD at h
    have h0 : (v 0).val + 1 = 0 := (Finset.gcd_eq_zero_iff.1 h) 0 (Finset.mem_univ _)
    omega
  · exact h

theorem tupleGCD_le {n : ℕ} (v : Fin 3 → Fin n) : tupleGCD v ≤ n := by
  have hd : tupleGCD v ∣ (v 0).val + 1 := by
    unfold tupleGCD
    exact Finset.gcd_dvd (Finset.mem_univ 0)
  have h1 := Nat.le_of_dvd (Nat.succ_pos _) hd
  have h2 := (v 0).isLt
  omega

theorem count_dvd (n d : ℕ) :
    (Finset.univ.filter (fun x : Fin n => d ∣ x.val + 1)).card = n / d := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun e => if d ∣ e + 1 then 1 else 0) n,
    ← Finset.card_filter, Nat.card_multiples]

theorem count_tuples (n d : ℕ) :
    (Finset.univ.filter (fun v : Fin 3 → Fin n => d ∣ tupleGCD v)).card = (n / d) ^ 3 := by
  have h : Finset.univ.filter (fun v : Fin 3 → Fin n => d ∣ tupleGCD v)
      = Fintype.piFinset
        (fun _ : Fin 3 => Finset.univ.filter (fun x : Fin n => d ∣ x.val + 1)) := by
    ext v
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    unfold tupleGCD
    rw [Finset.dvd_gcd_iff]
    constructor
    · rintro ⟨-, h⟩ j
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h j (Finset.mem_univ _)⟩
    · intro h
      exact ⟨Finset.mem_univ _, fun j _ => (Finset.mem_filter.1 (h j)).2⟩
  rw [h, Fintype.card_piFinset, Finset.prod_const, count_dvd, Finset.card_univ, Fintype.card_fin]

theorem main' : 
    ∀ n p : ℕ, p.Prime →
    (table 3 n).factorization p = ∑ i ∈ Finset.Ico 1 (n+1), (n/p^i)^3
    := by
  intro n p hp
  unfold table
  rw [Nat.factorization_prod (fun v _ => (tupleGCD_pos v).ne'), Finsupp.finsetSum_apply]
  have hb : n < p ^ (n + 1) := by
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ p ^ n := Nat.pow_le_pow_left hp.two_le n
      _ ≤ p ^ (n + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ n)
  have h1 : ∀ v : Fin 3 → Fin n, (tupleGCD v).factorization p
      = ∑ i ∈ Finset.Ico 1 (n + 1), if p ^ i ∣ tupleGCD v then 1 else 0 := by
    intro v
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (tupleGCD_pos v)
      (lt_of_le_of_lt (tupleGCD_le v) hb), Finset.card_filter]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.card_filter, count_tuples]

end OMA.OEISA129454C2

theorem OMA.solution : type_of% @OMA.S_oeis_a129454_c2.main := by
  exact OMA.OEISA129454C2.main'
