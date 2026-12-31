import OMAReductions.R_oeis_a064402_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a064402_R1_H2_R1
open Finset OMA.S_oeis_a064402
open scoped Classical
noncomputable section

private def endsAt (d k : ℕ) :=
  (Ioc (2^k) (2^(k+1))).filter (fun i => IsTerm i ∧ IsTerm (i+d))

private def triple (d k t : ℕ) :=
  (endsAt d k).filter (fun i => IsTerm (i+t))

private theorem consecutive {i d : ℕ} (hi : IsTerm i) (hd : 0 < d) (hj : IsTerm (i+d))
    (clear : ∀ t, 0 < t → t < d → ¬ IsTerm (i+t)) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = i ∧ a (n+1) = i+d := by
  have eq : ∀ t, 1 ≤ t → t ≤ d →
      Nat.count IsTerm (i+t) = Nat.count IsTerm i + 1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => Nat.count_succ_eq_succ_count hi
    | succ t ht ih =>
      intro le
      rw [← Nat.add_assoc,Nat.count_succ_eq_count (clear t ht le)]
      exact ih (by omega)
  refine ⟨Nat.count IsTerm i+1,by omega,?_,?_⟩
  · unfold a
    rw [Nat.add_sub_cancel]
    exact Nat.nth_count hi
  · unfold a
    rw [Nat.add_sub_cancel,← eq d hd le_rfl]
    exact Nat.nth_count hj

def H1 : Prop :=
  ∀ d : ℕ, 6 ≤ d → d%4 = 2 → ∃ C : ℕ, ∀ B : ℕ, ∃ k : ℕ,
    B ≤ k ∧ 2^k ≤ C * (k+1)^2 * (endsAt d k).card

def H2 : Prop :=
  ∀ d : ℕ, 6 ≤ d → d%4 = 2 → ∃ D K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ t ∈ Ioo 0 d, (k+1)^3 * (triple d k t).card ≤ D * 2^k

theorem late (pairLB : H1) (tripleUB : H2) (d : ℕ) (hd : 6 ≤ d) (r : d%4 = 2) (M : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ M < a n ∧ a (n+1) - a n = d := by
  obtain ⟨C,hC⟩ := pairLB d hd r
  obtain ⟨D,K,hD⟩ := tripleUB d hd r
  let S := Ioo 0 d
  obtain ⟨k,lb,p⟩ := hC (max M (max K (C * (S.card * D))))
  have h : (k+1)^3 * (S.biUnion (triple d k)).card ≤ S.card * (D * 2^k) := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa only [smul_eq_mul] using
      sum_le_card_nsmul S (fun t => (k+1)^3 * (triple d k t).card) (D*2^k) (hD k (by omega))
  have gap : (S.biUnion (triple d k)).card < (endsAt d k).card := by
    by_contra! bad
    have z : (k+1) * 2^k ≤ C * (S.card * D) * 2^k := calc
      _ ≤ (k+1) * (C * (k+1)^2 * (endsAt d k).card) := Nat.mul_le_mul_left _ p
      _ = C * ((k+1)^3 * (endsAt d k).card) := by ring
      _ ≤ C * (S.card * (D * 2^k)) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ bad).trans h)
      _ = _ := by ring
    exact (Nat.mul_lt_mul_of_pos_right (show C * (S.card * D) < k+1 by omega)
      (by positivity : 0 < 2^k)).not_ge z
  obtain ⟨i,hi,no⟩ := not_subset.mp (fun s => gap.not_ge (card_le_card s))
  obtain ⟨a1,u,v⟩ := mem_filter.mp hi
  have clear : ∀ t, 0 < t → t < d → ¬IsTerm (i+t) := by
    intro t ht lt hit
    exact no (mem_biUnion.mpr ⟨t,mem_Ioo.mpr ⟨ht,lt⟩,mem_filter.mpr ⟨hi,hit⟩⟩)
  obtain ⟨n,hn,e,f⟩ := consecutive u (by omega) v clear
  have big := (mem_Ioc.mp a1).1
  have t := Nat.lt_two_pow_self (n := k)
  exact ⟨n,hn,by omega,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a064402_R1.H2 := by
  intro h1 h2 d hd r
  obtain ⟨n,hn,_,e⟩ := late h1 h2 d hd r 0
  exact ⟨n,hn,e⟩

end
end OMA.R_oeis_a064402_R1_H2_R1
