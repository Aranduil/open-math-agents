import OMAReductions.R_oeis_a224274_R1_H2_R1_H1_R2

/-
# Even A224274: exact cancellation and prime stripping

Credit: @retiredrats
Source: https://oeis.org/A224274
The binomial identity follows @EuclidesPinheiro:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/reductions/oeis-a224274.R1.H2.R1.lean#L16-L26 (via LTS Wiki)
Use the factorial splitting of our companion proof, receipt 173792.
-- Source: https://lefttosolve.com/r/173792
-/
namespace EvenStrip

open Finset OMA.S_oeis_a224274

theorem closed_form (n : ℕ) (hn : 0 < n) :
    a n = (4*n-1).choose (n-1) := by
  have h := Nat.add_one_mul_choose_eq (4*n-1) (n-1)
  rw [show 4*n-1+1=4*n by omega,show n-1+1=n by omega] at h
  have e : (4*n).choose n=4*(4*n-1).choose (n-1) := by
    apply Nat.eq_of_mul_eq_mul_left hn
    nlinarith only [h]
  rw [a,e,Nat.mul_div_cancel_left _ (by decide)]

theorem prod_formula (n : ℕ) (hn : 0 < n) :
    (∏ i ∈ Ico 1 n, (3*n+i)) = (∏ i ∈ Ico 1 n, i)*a n := by
  rw [closed_form n hn,prod_Ico_eq_prod_range,prod_Ico_eq_prod_range]
  have t := Nat.ascFactorial_eq_factorial_mul_choose (3*n) (n-1)
  rw [Nat.ascFactorial_eq_prod_range,Nat.factorial_eq_prod_range_add_one,
    show 3*n+(n-1)=4*n-1 by omega] at t
  simpa [add_comm,add_left_comm,add_assoc] using t

theorem divisible_block (p m t : ℕ) (hp : 0 < p) :
   (∏ i ∈ (Ico 1 (p*m)).filter (fun i => p ∣ i), (p*t+i)) =
     p^(m-1) * ∏ j ∈ Ico 1 m, (t+j) := by
  have s : (Ico 1 (p*m)).filter (fun i => p ∣ i) =
      (Ico 1 m).image (fun j => p*j) := by
    ext i
    simp only [mem_filter,mem_Ico,mem_image]
    constructor
    · rintro ⟨⟨a,b⟩,j,rfl⟩
      exact ⟨j,⟨by by_contra! l;rw [show j=0 by omega,mul_zero] at a;omega,
          (Nat.mul_lt_mul_left hp).mp b⟩,rfl⟩
    · rintro ⟨j,⟨l,u⟩,rfl⟩
      exact ⟨⟨by exact Nat.mul_pos hp l,Nat.mul_lt_mul_of_pos_left u hp⟩,dvd_mul_right _ _⟩
  rw [s,prod_image]
  · simp_rw [← Nat.mul_add]
    rw [prod_mul_distrib,prod_const,Nat.card_Ico]
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hp

theorem ratio (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    let s := (Ico 1 (p*m)).filter (fun i => ¬p ∣ i)
    (∏ i ∈ s, i)*a (p*m) = (∏ i ∈ s, (3*(p*m)+i))*a m := by
  intro s
  have h := prod_formula (p*m) (Nat.mul_pos hp hm)
  have g := divisible_block p m 0 hp
  simp only [Nat.mul_zero,zero_add] at g
  rw [← prod_filter_mul_prod_filter_not (Ico 1 (p*m)) (fun i => p ∣ i) (fun i => 3*(p*m)+i),
      ← prod_filter_mul_prod_filter_not (Ico 1 (p*m)) (fun i => p ∣ i) (fun i => i),g] at h
  have f := divisible_block p m (3*m) hp
  rw [show p*(3*m)=3*(p*m) by ring,prod_formula _ hm] at f
  rw [f] at h
  have t : 0 < p^(m-1)*(∏ i ∈ Ico 1 m, i) := by
    exact Nat.mul_pos (by positivity) (prod_pos fun i hi => (mem_Ico.mp hi).1)
  apply Nat.eq_of_mul_eq_mul_left t
  unfold s
  nlinarith only [h]

theorem paired (t : ℕ) :
    let s := (Ico 1 (4*t)).filter (fun i => ¬ 2 ∣ i)
    (∏ i ∈ s, (3*(4*t)+i)) ≡ (∏ i ∈ s, i) [MOD 64] := by
  intro s
  let l := s.filter (fun i => i < 2*t)
  let r := s.filter (fun i => ¬ i < 2*t)
  have members (i : ℕ) : i ∈ s ↔ (1 ≤ i ∧ i<4*t) ∧ ¬ 2 ∣ i := by simp [s]
  have sym (g : ℕ → ℕ) : (∏ i ∈ s, g i) = ∏ i ∈ l, (g i*g (4*t-i)) := by
    rw [← prod_filter_mul_prod_filter_not s (fun i => i < 2*t) g,prod_mul_distrib]
    change (∏ i ∈ l, g i)*(∏ i ∈ r, g i) = (∏ i ∈ l, g i)*(∏ i ∈ l, g (4*t-i))
    congr 1
    symm
    apply prod_nbij' (fun i => 4*t-i) (fun i => 4*t-i)
    · intro i h
      simp only [l,r,mem_filter,members] at h ⊢
      omega
    · intro i h
      simp only [l,r,mem_filter,members] at h ⊢
      omega
    · intro i h;simp only [l,mem_filter,members] at h;omega
    · intro i h;simp only [r,mem_filter,members] at h;omega
    · intros;rfl
  rw [sym (fun i => 3*(4*t)+i),sym (fun i => i)]
  apply Nat.ModEq.prod
  intro i h
  have eq : (3*(4*t)+i)*(3*(4*t)+(4*t-i))=i*(4*t-i)+64*(3*t^2) := by
    have b : i≤4*t := by simp only [l,mem_filter,members] at h;omega
    zify [b]
    ring
  rw [eq]
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    (by rw [Nat.add_sub_cancel_left];exact dvd_mul_right _ _) |>.symm

theorem half_step (t : ℕ) (ht : 0 < t) : a (4*t) ≡ a (2*t) [MOD 64] := by
  let s := (Ico 1 (4*t)).filter (fun i => ¬2 ∣ i)
  have co : Nat.Coprime 2 (∏ i ∈ s, i) := Nat.Coprime.prod_right
    fun i h => Nat.prime_two.coprime_iff_not_dvd.mpr (mem_filter.mp h).2
  have u := ratio 2 (2*t) (by decide) (by omega)
  rw [show 2*(2*t)=4*t by omega] at u
  apply Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 64 (∏ i ∈ s, i) from co.pow_left 6)
  rw [u]
  exact (paired t).mul_right _

theorem basic (p k M : ℕ) (hp : p.Prime) (hk : 0 < k) (div : M ∣ 3*(p*k))
    (smooth : ∀ i : ℕ, ¬p ∣ i → M.Coprime i) : a (p*k) ≡ a k [MOD M] := by
  let s := (Ico 1 (p*k)).filter (fun i => ¬p ∣ i)
  have co : M.Coprime (∏ i ∈ s, i) := Nat.Coprime.prod_right fun i h =>
    smooth i (mem_filter.mp h).2
  have g : (∏ i ∈ s, (3*(p*k)+i)) ≡ (∏ i ∈ s, i) [MOD M] :=
    Nat.ModEq.prod fun i _ => by simpa using (Nat.modEq_zero_iff_dvd.mpr div).add_right i
  apply Nat.ModEq.cancel_left_of_coprime co
  rw [ratio _ _ hp.pos hk]
  exact g.mul_right _


end EvenStrip
open EvenStrip

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H1_R2.H1 := by
  refine ⟨half_step,?_,?_⟩
  · intro p k hp hk
    exact basic p k p hp hk (dvd_mul_of_dvd_right (dvd_mul_right p k) 3)
      (fun _ h => hp.coprime_iff_not_dvd.mpr h)
  · intro k hk
    exact basic 3 k 9 Nat.prime_three hk (by rw [← mul_assoc];exact dvd_mul_right _ _)
      (fun _ h => (Nat.prime_three.coprime_iff_not_dvd.mpr h).pow_left 2)
