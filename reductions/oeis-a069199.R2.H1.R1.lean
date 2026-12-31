import OMAReductions.R_oeis_a069199_R2

-- Source: https://oeis.org/A069199 (Benoit Cloitre, seed 1,7).
-- Uses @Qwert-ly's peak reduction, in particular the high_pair lemma.
namespace OMA.R_oeis_a069199_R2_H1_R1

open OMA.S_oeis_a069199
open OMA.R_oeis_a069199_R2 (large rec_step high_pair)

/- If M and q=(M+y)/3 have equal nonzero residues, the cap forces
the next two terms to be halves: both input sums exceed M. The two
outputs are above M/2 in the same nonzero class, an impossibility. -/
private lemma force_zero (M q y n : ℕ) (cap : ∀ k, a k ≤ M)
    (hm : a (n+3) = M) (hq : a (n+4) = q)
    (ht : ¬ 3 ∣ M) (hy : 0 < y) (eq : 3*q = M+y)
    (hn : ¬ 3 ∣ M+q) : 3 ∣ q := by
  by_contra hq3
  let w := a (n+5)
  let u := a (n+6)
  have hw : w = step (q+M) := by
    change a (n+5) = _
    rw [rec_step (n+2), hq, hm]
  have hu : u = step (w+q) := by
    change a (n+6) = _
    rw [rec_step (n+3), hq]
  have cw : w ≤ M := cap _
  have cu : u ≤ M := cap _
  have ew : 2*w = q+M := by
    rw [step, if_neg (show ¬ 3 ∣ q+M by omega)] at hw
    split at hw <;> omega
  have eu : 2*u = w+q := by
    rw [step, if_neg (show ¬ 3 ∣ w+q by omega)] at hu
    split at hu <;> omega
  have hmq : M % 3 = q % 3 := OMA.R_oeis_a069199_R2.same_class M q ht hq3 (by omega)
  have hwq : w % 3 = q % 3 := by
    have h := congrArg (fun v : ℕ => v % 3) ew
    rw [Nat.mul_mod, Nat.add_mod, hmq] at h
    omega
  apply high_pair M cap M (n+4)
  · change M < 2*w
    omega
  · change M < 2*u
    omega
  · change w % 3 = u % 3
    have h := congrArg (fun v : ℕ => v % 3) eu
    rw [Nat.mul_mod, Nat.add_mod, hwq] at h
    omega
  · change ¬ 3 ∣ w
    omega
  · change w ≤ u+M ∧ u ≤ w+M
    omega

/- If 3 divides q, the two sums M+q and (M+q)/2+q exceed M
and are prime to 3. Hence both halve, implying 4 divides M+3q.
Together with 3 dividing q, this gives 36 dividing 10M+y. -/
private lemma double_half (M q y : ℕ) (ht : ¬ 3 ∣ M)
    (hy : 0 < y) (eq : 3*q = M+y) (h : 3 ∣ q)
    (cw : step (q+M) ≤ M) (cu : step (step (q+M)+q) ≤ M) :
    36 ∣ 10*M + y := by
  have ew : 2 * step (q+M) = q+M := by
    rw [step, if_neg (show ¬ 3 ∣ q+M by omega)] at cw ⊢
    split at cw <;> split <;> omega
  have eu : 2 * step (step (q+M)+q) = step (q+M)+q := by
    have nd : ¬ 3 ∣ step (q+M)+q := by omega
    rw [step, if_neg nd] at cu ⊢
    split at cu <;> split <;> omega
  omega

/- The two remaining patterns after M are division by 3 twice, or
division by 3, 2, 2, 3. In both, reachability from the given seed matters. -/

def H1 : Prop :=
  ∀ n : ℕ,
    let x := a (n+1)
    let y := a (n+2)
    let M := x+y
    ¬ 2 ∣ M → ¬ 3 ∣ M → x % 3 = y % 3 →
    9 ∣ 4*M + y → ∃ k : ℕ, M < a k

def H2 : Prop :=
  ∀ n : ℕ,
    let x := a (n+1)
    let y := a (n+2)
    let M := x+y
    ¬ 2 ∣ M → ¬ 3 ∣ M → x % 3 = y % 3 →
    36 ∣ 10*M + y → ∃ k : ℕ, M < a k

theorem main : H1 → H2 → OMA.R_oeis_a069199_R2.H1 := by
  intro h₁ h₂ n
  dsimp only
  intro ho ht hr _
  let x := a (n+1)
  let y := a (n+2)
  let M := x+y
  let q := a (n+4)
  change ¬ 2 ∣ M at ho
  change ¬ 3 ∣ M at ht
  change x % 3 = y % 3 at hr
  change ∃ k, M < a k
  by_contra! cap
  have hm : a (n+3) = M := by
    rw [rec_step n, Nat.add_comm]
    exact show step M = M by rw [step, if_neg ht, if_neg ho]
  have hy : 0 < y := lt_of_lt_of_le (by decide : 0 < 2) (large n)
  have eq : 3*q = M+y := by
    have hs : 3 ∣ M+y := by unfold M; omega
    have hq : q = step (M+y) := by
      change a (n+4) = _
      rw [rec_step (n+1), hm]
    rw [step, if_pos hs] at hq
    omega
  by_cases h : 3 ∣ M+q
  · obtain ⟨k,hk⟩ := h₁ n ho ht hr (by change 9 ∣ 4*M+y; omega)
    exact (cap k).not_gt hk
  · have hq := force_zero M q y n cap hm rfl ht hy eq h
    have hw : a (n+5) = step (q+M) := by rw [rec_step (n+2), hm]
    have hu : a (n+6) = step (step (q+M)+q) := by rw [rec_step (n+3), hw]
    have hd := double_half M q y ht hy eq hq (by rw [← hw]; exact cap _)
      (by rw [← hu]; exact cap _)
    obtain ⟨k,hk⟩ := h₂ n ho ht hr hd
    exact (cap k).not_gt hk

end OMA.R_oeis_a069199_R2_H1_R1

