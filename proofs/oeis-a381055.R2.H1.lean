import OMAReductions.R_oeis_a381055_R2

/-!
# A381055: short descent off an exponentially sparse family of parity words

Credit: @retiredrats
Source: https://oeis.org/A381055
Background on parity counting for the classical 3x+1 problem:
https://arxiv.org/abs/1909.03562 (introduction, Terras and Everett).
Here we work directly with the signed map of A381055.

The proof gives descent at any applicable scale with at most 5k odd
inputs among 8k accelerated steps. The final counting lemma shows that
in any arithmetic progression of 256^k terms with odd common difference,
at most 206^k indices miss this parity test. No independence assumption
is needed, and this alone says nothing about a particular infinite orbit.
-/

namespace Drift381

open OMA.S_oeis_a381055 Finset

def T (x : ℤ) := if x%2=0 then -x/2 else -(3*x+1)/2
def bit (x : ℤ) : ℕ := if x%2=0 then 0 else 1
def D (n : ℕ) (x : ℤ) := ∑ i ∈ range n, bit (T^[i] x)

theorem recurrence (n : ℕ) (x : ℤ) : D (n+1) x = D n (T x) + bit x := by
  unfold D
  rw [sum_range_succ']
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]

theorem Dle (n : ℕ) (x : ℤ) : D n x ≤ n := by
  induction n generalizing x with
  | zero => simp [D]
  | succ n ih =>
    rw [recurrence]
    exact Nat.add_le_add (ih _) (by unfold bit; split <;> decide)

theorem magnitude (x : ℤ) :
    2 * (T x).natAbs ≤ 3^(bit x) * x.natAbs + 1 := by
  have eq : 2 * (T x).natAbs = (2*T x).natAbs := by rw [Int.natAbs_mul]; rfl
  rw [eq]
  unfold bit
  split
  · rw [show 2*T x = -x by unfold T; split <;> omega, Int.natAbs_neg]
    simp
  · rw [show 2*T x = -(3*x+1) by unfold T; split <;> omega, Int.natAbs_neg]
    have := Int.natAbs_add_le (3*x) 1
    rw [Int.natAbs_mul] at this
    exact this

theorem estimate (n : ℕ) (x : ℤ) :
    2^n * (T^[n] x).natAbs + 2^n ≤ 3^(D n x)*x.natAbs + 3^n := by
  induction n generalizing x with
  | zero => simp [D]
  | succ n ih =>
    rw [recurrence,Function.iterate_succ_apply,pow_add 3 (D n (T x)) (bit x),pow_succ 2 n,pow_succ 3 n]
    have h := Nat.mul_le_mul_left (3^(D n (T x))) (magnitude x)
    have hl := Nat.pow_le_pow_right (by decide : 0 < 3) (Dle n (T x))
    linarith only [ih (T x),h,hl]

theorem numeric (k m : ℕ) (hk : 1 ≤ k) (hm : 2*256^k ≤ m) :
    243^k * m + 6561^k < 256^k * m := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have e : 243^r ≤ 256^r := Nat.pow_le_pow_left (by decide) r
  have e' : 6561^r ≤ 256^r * 256^r := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) r
  rw [pow_succ] at hm
  rw [pow_succ,pow_succ,pow_succ]
  have pos : 0 < 256^r*256^r := by positivity
  linarith only [Nat.mul_le_mul_right m e,Nat.mul_le_mul_left (256^r) hm,e',pos]

theorem follows (n : ℕ) (x : ℤ) (hx : x ≠ 0) :
    T^[n] x ≠ 0 ∧ ∃ j : ℕ, j ≤ 2*n ∧ T^[n] x = a^[j] x := by
  induction n generalizing x with
  | zero => exact ⟨hx,0,by decide,rfl⟩
  | succ n ih =>
    have nz : T x ≠ 0 := by unfold T; split <;> omega
    obtain ⟨h,j,hj,e⟩ := ih _ nz
    rw [Function.iterate_succ_apply]
    refine ⟨h,?_⟩
    by_cases he : x%2=0
    · have ht : T x = a x := by simp [T,a,Int.even_iff,he]
      exact ⟨j+1,by omega,by rw [e,ht,Function.iterate_succ_apply]⟩
    · have ht : T x = a^[2] x := by
        have h2 : (3*x+1)%2=0 := by omega
        change T x = a (a x)
        simp only [T,a,Int.even_iff,he,h2,if_true,if_false]
      exact ⟨j+2,by omega, by rw [e,ht,Function.iterate_add_apply]⟩

theorem drop (x : ℤ) (k : ℕ) (hk : 1 ≤ k) (hb : 2*256^k ≤ x.natAbs)
    (hD : D (8*k) x ≤ 5*k) :
    ∃ j : ℕ, j ≤ 16*k ∧ a^[j] x ≠ 0 ∧ (a^[j] x).natAbs < x.natAbs := by
  have hx : x ≠ 0 := by
    have : 0 < 2*256^k := by positivity
    omega
  obtain ⟨ne,j,hj,e⟩ := follows (8*k) x hx
  refine ⟨j,by omega,by rwa [← e],?_⟩
  rw [← e]
  have b := estimate (8*k) x
  have h := Nat.mul_le_mul_right x.natAbs (Nat.pow_le_pow_right (by decide : 0<3) hD)
  rw [pow_mul 3 5] at h
  rw [pow_mul 2 8,pow_mul 3 8] at b
  apply (Nat.mul_lt_mul_left (by positivity : 0 < 256^k)).mp
  norm_num at h b
  linarith only [numeric k _ hk hb,h,b,Nat.zero_le (256^k)]

private theorem paired (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (2*n), f i) = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

private theorem affine (x z : ℤ) :
    T (x+2*z) = T x + (if x%2=0 then -z else -3*z) ∧
    bit (x+2*z) = bit x := by
  unfold T bit
  split_ifs <;> omega

theorem mass (j : ℕ) (b d : ℤ) (hd : Odd d) :
    ∑ i ∈ range (2^j), 2^(D j (b+d*i)) = 3^j := by
  induction j generalizing b d with
  | zero => simp [D]
  | succ j ih =>
    have half (r : ℤ) : ∑ i ∈ range (2^j), 2^(D (j+1) (r+2*(d*i))) =
        3^j * 2^(bit r) := by
      let c := if r%2=0 then -d else -3*d
      have hc : Odd c := by
        unfold c
        split
        · exact hd.neg
        · exact (show Odd (-3:ℤ) by decide).mul hd
      rw [← ih (T r) c hc,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [recurrence,(affine r (d*i)).1,(affine r (d*i)).2,pow_add]
      have e : (if r%2=0 then -(d*(i:ℤ)) else -3*(d*i)) = c*i := by
        dsimp [c]; split <;> ring
      rw [e]
    have flip : 2^(bit b) + 2^(bit (b+d)) = 3 := by
      obtain ⟨q,hq⟩ := hd
      unfold bit
      split_ifs <;> first | decide | omega
    rw [pow_succ' 2,paired,sum_add_distrib]
    have even : (∑ i ∈ range (2^j), 2^(D (j+1) (b+d*((2*i:ℕ):ℤ)))) = 3^j*2^(bit b) := by
      rw [← half b]
      apply sum_congr rfl
      intro i _
      rw [show b+d*((2*i:ℕ):ℤ)=b+2*(d*i) by push_cast; ring]
    have odd : (∑ i ∈ range (2^j), 2^(D (j+1) (b+d*((2*i+1:ℕ):ℤ)))) =
        3^j*2^(bit (b+d)) := by
      rw [← half (b+d)]
      apply sum_congr rfl
      intro i _
      rw [show b+d*((2*i+1:ℕ):ℤ)=b+d+2*(d*i) by push_cast; ring]
    rw [even,odd,← mul_add,flip,pow_succ]

theorem sparse (k : ℕ) (b d : ℤ) (hd : Odd d) :
    #{i ∈ range (256^k) | 5*k < D (8*k) (b+d*(i:ℕ))} ≤ 206^k := by
  let S := {i ∈ range (256^k) | 5*k < D (8*k) (b+d*(i:ℕ))}
  have small : #S * 32^k ≤ 6561^k := calc
    #S * 32^k = ∑ _i ∈ S, 2^(5*k) := by rw [sum_const,smul_eq_mul,pow_mul]; rfl
    _ ≤ ∑ i ∈ S, 2^(D (8*k) (b+d*(i:ℕ))) := by
      refine sum_le_sum fun i hi => Nat.pow_le_pow_right (by decide) ?_
      exact le_of_lt (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ range (256^k), 2^(D (8*k) (b+d*(i:ℕ))) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = 6561^k := by
      have h := mass (8*k) b d hd
      rw [pow_mul 2 8,pow_mul 3 8] at h
      exact h
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 32^k)
  rw [← mul_pow]
  exact small.trans (Nat.pow_le_pow_left (by decide) _)

/-- Uniform in the offset and in any odd, possibly negative, stride. -/
theorem short_descent (k : ℕ) (hk : 1 ≤ k) (b d : ℤ) (hd : Odd d) :
    #{i ∈ range (256^k) |
      let x := b+d*(i:ℕ)
      2*256^k ≤ x.natAbs ∧
        ∀ j ∈ range (16*k+1), x.natAbs ≤ (a^[j] x).natAbs} ≤ 206^k := by
  refine (card_le_card ?_).trans (sparse k b d hd)
  intro i hi
  obtain ⟨hr,hx,hn⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hr,?_⟩
  by_contra! he
  obtain ⟨j,hj,_,lt⟩ := drop _ k hk hx he
  exact (not_le_of_gt lt) (hn j (mem_range.mpr (by omega)))

end Drift381

open Drift381

theorem OMA.solution : OMA.R_oeis_a381055_R2.H1 := by
  exact drop
