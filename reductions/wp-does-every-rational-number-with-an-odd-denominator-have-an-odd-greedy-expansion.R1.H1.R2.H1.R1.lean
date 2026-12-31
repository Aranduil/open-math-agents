import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R2
import Mathlib

-- Credit: @xiao212o
-- Extending the blocked-interval argument of @er3s56 in the parent reduction.
-- Only strict records are used. Neither monotone divisibility nor control
-- of non-record upward jumps or of downward jumps is assumed.
namespace OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R2_H1_R1

/-- The increases of the running maximum are bounded for each input. -/
def H1 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1/3 → Odd x.den → x.num = 2 →
    let A := fun n : ℕ => (step^[n] x).num.natAbs
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → (∀ i < n, A i < A n) →
      ∃ i < n, A n ≤ A i + C

/-- Outside any fixed set of prime factors, some new factor persists in
the denominators at sufficiently late record times. -/
def H2 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1/3 → Odd x.den → x.num = 2 →
    let A := fun n : ℕ => (step^[n] x).num.natAbs
    ∀ M : ℕ, 0 < M → ∃ d N : ℕ, 1 < d ∧ Nat.Coprime M d ∧
      ∀ n ≥ N, (∀ i < n, A i < A n) → d ∣ (step^[n] x).den

lemma barrier (A D : ℕ → ℕ)
    (supply : ∀ M : ℕ, 0 < M → ∃ d N : ℕ, 1 < d ∧ Nat.Coprime M d ∧
      ∀ n ≥ N, (∀ i < n, A i < A n) → d ∣ D n) (k : ℕ) :
    ∃ M N r : ℕ, 0 < M ∧
      (∀ n ≥ N, (∀ i < n, A i < A n) → M ∣ D n) ∧
      ∀ j < k, ¬ Nat.Coprime (r+j) M := by
  induction k with
  | zero => exact ⟨1,0,0,by decide,fun n _ _ => one_dvd _,fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨M,N,r,hM,keep,block⟩ := ih
    obtain ⟨d,L,hd,cop,hnew⟩ := supply M hM
    obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder cop r (d*k-k)
    refine ⟨M*d,N+L,u,Nat.mul_pos hM (by omega),?_,?_⟩
    · intro n hn recd
      exact cop.mul_dvd_of_dvd_of_dvd (keep n (by omega) recd) (hnew n (by omega) recd)
    · intro j hj ok
      by_cases lt : j < k
      · have old := Nat.Coprime.of_dvd_right (dvd_mul_right M d) ok
        apply block j lt
        rw [Nat.coprime_iff_gcd_eq_one, ← (hu.add_right j).gcd_eq]
        exact old
      · have cd := Nat.Coprime.of_dvd_right (dvd_mul_left d M) ok
        have eq : d*k-k+j = d*k := by
          have := Nat.le_mul_of_pos_left k (by omega : 0 < d)
          omega
        have dv : d ∣ u+j := by
          apply ((hv.add_right j).dvd_iff (dvd_refl d)).mpr
          rw [eq]
          exact dvd_mul_right d k
        have := Nat.eq_one_of_dvd_coprimes cd dv (dvd_refl d)
        omega

lemma records_bounded (A D : ℕ → ℕ) (red : ∀ n, Nat.Coprime (A n) (D n))
    (jump : ∃ C : ℕ, ∀ n : ℕ, 0 < n → (∀ i < n, A i < A n) →
      ∃ i < n, A n ≤ A i + C)
    (supply : ∀ M : ℕ, 0 < M → ∃ d N : ℕ, 1 < d ∧ Nat.Coprime M d ∧
      ∀ n ≥ N, (∀ i < n, A i < A n) → d ∣ D n) :
    ∃ B : ℕ, ∀ n, A n < B := by
  obtain ⟨C,hC⟩ := jump
  obtain ⟨M,N,r,hM,keep,block⟩ := barrier A D supply C
  let S := ∑ i ∈ Finset.range (N+1), A i
  let B := r + M * (S+1)
  have early (i : ℕ) (hi : i ≤ N) : A i < B := by
    have h : A i ≤ S :=
      Finset.single_le_sum (f := A) (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have := Nat.le_mul_of_pos_left (S+1) hM
    dsimp only [B]
    omega
  have modB : B ≡ r [MOD M] :=
    (Nat.modEq_iff_dvd' (show r ≤ B from Nat.le_add_right _ _)).mpr
      (by dsimp only [B]; rw [Nat.add_sub_cancel_left]; exact dvd_mul_right _ _)
      |>.symm
  refine ⟨B, ?_⟩
  intro n
  induction n using Nat.strongRecOn
  rename_i n ih
  by_contra! high
  have late : N < n := by
    by_contra! le
    exact (early n le).not_ge high
  have recd : ∀ i < n, A i < A n := fun i hi => lt_of_lt_of_le (ih i hi) high
  obtain ⟨i,hi,bound⟩ := hC n (by omega) recd
  have small := ih i hi
  let j := A n - B
  have top : B+j = A n := by dsimp [j]; omega
  have good := Nat.Coprime.of_dvd_right (keep n late.le recd) (red n)
  apply block j (by dsimp [j]; omega)
  rw [Nat.coprime_iff_gcd_eq_one, ← (modB.add_right j).gcd_eq, top]
  exact good

theorem main : H1 → H2 → OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R2.H1 := by
  intro jump supply
  unfold OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R2.H1
  intro step x hx hx3 oddx numx
  let X := fun n : ℕ => step^[n] x
  let A := fun n : ℕ => (X n).num.natAbs
  obtain ⟨B,hB⟩ := records_bounded A (fun n => (X n).den) (fun n => (X n).reduced)
    (jump x hx hx3 oddx numx) (supply x hx hx3 oddx numx)
  change ∃ C : ℕ, ∀ n, A (n+1) ≤ A n + C ∧ A n ≤ A (n+1) + C
  refine ⟨B, fun n => ?_⟩
  have h := hB n
  have h' := hB (n+1)
  omega

end OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R2_H1_R1
