import OMAReductions.R_oeis_a224274_R1_H2_R1_H1_R2

/-
# A224274: a ten-factor computation modulo 64 at every large binary length

Credit: @retiredrats
Source: https://oeis.org/A224274
The numerical pattern was reported by @PianothShaveck.
-- Source: https://lefttosolve.com/p/oeis-a224274 (via LTS Wiki)
The binomial identity follows @EuclidesPinheiro:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7db7ec1226dd53090e3b410d392b3333c903d2d/reductions/oeis-a224274.R1.H2.R1.lean#L16-L26 (via LTS Wiki)

If 3n=32B+2 with B a power of two at least 8, write the numerator
as a product of 32B+j for j=3,...,n+1. Only B,2B,...,10B alter
the residue after cancellation. Their combined multiplier is
binom(42,10). This gives a(n) congruent to 9 modulo 64 when n=2m
and 3m=2^d+1 with d at least 7.
-/

namespace TenFactors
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


theorem stripSmall {b : ℕ} (s : Finset ℕ) (h : ∀ i ∈ s, 0 < i ∧ ¬ 2^b ∣ i) :
    ∃ t u v : ℕ, 0 < t ∧ Odd v ∧ u ≡ v [MOD 64] ∧
      (∏ j ∈ s, (32*2^b+j))=t*u ∧ (∏ j ∈ s, j)=t*v := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,1,1,by decide,by decide,Nat.ModEq.refl _,by simp,by simp⟩
  | @insert i s ne ih =>
    obtain ⟨t,u,v,tp,ov,md,eq,eq'⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨pos,nd⟩ := h i (mem_insert_self _ _)
    obtain ⟨e,w,ow,ew⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
    have lt : e < b := by
      by_contra! ge
      exact nd (ew.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ ge) _)
    obtain ⟨k,hk⟩ := (pow_dvd_pow 2 lt : 2^(e+1) ∣ 2^b)
    have ww : 64*k+w ≡ w [MOD 64] := by
      have g := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 64 k)).add_right w
      rwa [zero_add] at g
    refine ⟨2^e*t,(64*k+w)*u,w*v,by positivity,ow.mul ov,ww.mul md,?_,?_⟩
    · rw [prod_insert ne,eq,ew,hk,pow_succ]
      ring
    · rw [prod_insert ne,eq',ew];ring

theorem ten {B n : ℕ} (big : 8 ≤ B) (eq : 3*n=32*B+2) :
    let f := (Ico 3 (n+2)).filter (fun j => B ∣ j)
    (∏ i ∈ f, (32*B+i))=1471442973*(∏ i ∈ f, i) := by
  intro f
  have pos : 0 < B := by omega
  have s : f = (Ico 1 11).image (fun j => B*j) := by
    ext i
    simp only [f,mem_filter,mem_Ico,mem_image]
    constructor
    · rintro ⟨⟨l,u⟩,j,rfl⟩
      refine ⟨j,⟨by by_contra! e;rw [show j=0 by omega,mul_zero] at l;omega,?_⟩,rfl⟩
      apply (Nat.mul_lt_mul_left pos).mp
      omega
    · rintro ⟨j,⟨l,u⟩,rfl⟩
      have p := Nat.mul_le_mul_left B l
      have q := Nat.mul_le_mul_left B (show j ≤ 10 by omega)
      exact ⟨by omega,dvd_mul_right _ _⟩
  have inj : Set.InjOn (fun j => B*j) (↑(Ico 1 11) : Set ℕ) :=
    fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left pos
  rw [s,prod_image inj,prod_image inj]
  simp_rw [show ∀ j : ℕ, 32*B+B*j = B*(32+j) by intro j;ring]
  rw [prod_mul_distrib,prod_mul_distrib]
  have val : (∏ i ∈ Ico 1 11, (32+i))=1471442973*(∏ i ∈ Ico 1 11, i) := by decide +kernel
  rw [val];ring

theorem lower {n : ℕ} (hn : 1 ≤ n) :
    (∏ i ∈ Ico 3 (n+2), i) = (∏ i ∈ Ico 1 n, i)*((n+1)*n/2) := by
  rw [prod_Ico_eq_prod_range,prod_Ico_eq_prod_range,show n+2-3=n-1 by omega]
  have c := Nat.ascFactorial_eq_factorial_mul_choose 2 (n-1)
  rw [Nat.ascFactorial_eq_prod_range,Nat.factorial_eq_prod_range_add_one,
    show 2+(n-1)=n+1 by omega,show (n+1).choose (n-1)=(n+1).choose 2 by
      rw [← Nat.choose_symm (show 2 ≤ n+1 by omega),show n+1-2=n-1 by omega],
    Nat.choose_two_right,Nat.add_sub_cancel] at c
  simpa only [Nat.reduceAdd,add_comm] using c

theorem upper {B n : ℕ} (hn : 1 ≤ n) (eq : 3*n=32*B+2) :
    (∏ i ∈ Ico 3 (n+2), (32*B+i))=(∏ i ∈ Ico 1 n, i)*a n := by
  rw [← prod_formula n hn,prod_Ico_eq_prod_range,prod_Ico_eq_prod_range,show n+2-3=n-1 by omega]
  exact prod_congr rfl fun i _ => by omega

theorem formula {n b : ℕ} (big : 8 ≤ 2^b) (eq : 3*n=32*2^b+2) :
    a n ≡ 1471442973*((n+1)*n/2) [MOD 64] := by
  let f := (Ico 3 (n+2)).filter (fun j => 2^b ∣ j)
  let g := (Ico 3 (n+2)).filter (fun j => ¬2^b ∣ j)
  have hn : 1≤n := by omega
  obtain ⟨t,u,v,tp,ov,md,ea,eb⟩ := stripSmall (b:=b) g
    (fun i hi => by simp only [g,mem_filter,mem_Ico] at hi;exact ⟨by omega,hi.2⟩)
  let P := ∏ i ∈ f, i
  let F := ∏ i ∈ Ico 1 n, i
  let T := (n+1)*n/2
  have a1 : 1471442973*P*(t*u)=F*a n := by
    have v1 := upper hn eq
    rw [← prod_filter_mul_prod_filter_not _ (fun i => 2^b ∣ i) (fun i => 32*2^b+i),ten big eq,ea] at v1
    exact v1
  have a2 : P*(t*v)=F*T := by
    have v2 := lower hn
    rw [← prod_filter_mul_prod_filter_not (Ico 3 (n+2)) (fun i => 2^b ∣ i) (fun i => i),eb] at v2
    exact v2
  have fp : 0 < F := prod_pos fun i hi => (mem_Ico.mp hi).1
  have last : v*a n = u*(1471442973*T) := by
    apply Nat.eq_of_mul_eq_mul_left fp
    nlinarith only [congrArg (v * ·) a1,congrArg (1471442973*u * ·) a2]
  apply Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime 64 v from
    (Nat.coprime_two_left.mpr ov).pow_left 6)
  rw [last]
  exact md.mul_right _

theorem for_m (m d : ℕ) (_mp : 0 < m) (eq : 3*m=2^d+1) :
    ¬ (a (2*m) ≡ 1 [MOD 64]) := by
  by_cases sm : d < 7
  · have poss : m=1 ∨ m=3 ∨ m=11 := by
      interval_cases d <;> norm_num at eq <;> omega
    rcases poss with rfl|rfl|rfl <;> decide +kernel
  let b := d-4
  have bt : 3 ≤ b := by unfold b;omega
  have big : 8 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) bt
  have powd : 2^d=2^b*16 := by
    rw [show d=b+4 by unfold b;omega,pow_add];rfl
  have t := formula big (by omega : 3*(2*m)=32*2^b+2)
  have dv : 64 ∣ 2^d := pow_dvd_pow 2 (by omega : 6≤d)
  have modm : m ≡ 43 [MOD 64] := by
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 64 3 = 1)
    rw [eq]
    exact ((Nat.modEq_zero_iff_dvd.mpr dv).add_right 1).trans (by decide)
  rw [show (2*m+1)*(2*m)/2 = (2*m+1)*m by rw [← mul_assoc,mul_comm (2*m+1) 2,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]] at t
  have val : a (2*m) ≡ 9 [MOD 64] :=
    t.trans ((((modm.mul_left 2).add_right 1).mul modm).mul_left _ |>.trans (by decide))
  exact fun h => (by decide : ¬ (9 ≡ 1 [MOD 64])) (val.symm.trans h)

end TenFactors

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H1_R2.H2 := TenFactors.for_m
