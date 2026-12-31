import OMAStatements.S_oeis_a126156
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_oeis_a126156 PowerSeries Finset
/-- Pure-integer recurrence for OEIS A126156 (equivalent to Tani Akinari's formula
`a(n) = ∑_{k=1}^n a(n-k) * C(2n, 2k) * (k/(2n) - 1) * (-2)^k`). -/
def aSeq : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ k.1 * (2 : ℤ) ^ k.1 *
        (2 * (Nat.choose (2 * n + 1) (2 * k.1 + 2) : ℤ) +
          (Nat.choose (2 * n + 1) (2 * k.1 + 1) : ℤ)) *
        aSeq (n - k.1)
termination_by n => n

lemma aSeq_zero : aSeq 0 = 1 := by
  rw [aSeq]

lemma aSeq_one : aSeq 1 = 1 := by
  rw [aSeq, Fin.sum_univ_one]
  simp [aSeq_zero]

lemma twice (m : ℕ) : 2*(m+1).choose 2=(m+1)*m := by
  rw [Nat.mul_comm,←Nat.add_one_mul_choose_eq m 1,Nat.choose_one_right]

lemma parity (n : ℕ) : Nat.choose (2*n+3) 3%2=(n+1)%2 := by
  have a := Nat.add_one_mul_choose_eq (2*n+2) 2
  have b : 2*(2*n+2).choose 2=(2*n+2)*(2*n+1) := twice (2*n+1)
  have h : 3*Nat.choose (2*n+3) 3=(2*n+3)*(n+1)*(2*n+1) := by
    nlinarith [congrArg ((2*n+3)*·) b]
  have e := congrArg (· % 2) h
  rw [Nat.mul_mod,Nat.mul_mod _ (2*n+1),Nat.mul_mod (2*n+3),
    show (2*n+3)%2=1 by omega,show (2*n+1)%2=1 by omega] at e
  simpa using e

lemma aSeq_rec_mod_four (n : ℕ) :
    aSeq (n + 2) ≡ aSeq (n + 1) + 2 * ((n + 1 : ℕ) : ℤ) * aSeq n [ZMOD 4] := by
  rw [aSeq,Fin.sum_univ_succ,Fin.sum_univ_succ,← add_zero (2*((n+1:ℕ):ℤ)*aSeq n)]
  refine Int.ModEq.add ?_ (Int.ModEq.add ?_ ?_)
  · simp only [Fin.val_zero,pow_zero,one_mul,mul_zero,zero_add,Nat.sub_zero,Nat.choose_one_right]
    have h : 2*(Nat.choose (2*(n+1)+1) 2:ℤ) = ((2*(n+1)+1:ℕ):ℤ)*((2*(n+1):ℕ):ℤ) := by
      exact_mod_cast twice (2*(n+1))
    rw [h,Int.modEq_iff_dvd]
    refine ⟨-((n+1)*(n+2):ℤ)*aSeq (n+1),?_⟩
    push_cast; ring
  · simp only [Fin.val_succ,Fin.val_zero,show 2*(n+1)+1=2*n+3 by omega,Nat.add_sub_cancel]
    have h : (2:ℤ) ∣ (Nat.choose (2*n+3) 3:ℤ)+((n+1:ℕ):ℤ) := by have := parity n; omega
    obtain ⟨q,hq⟩ := h
    rw [Int.modEq_iff_dvd]
    refine ⟨(q+Nat.choose (2*n+3) 4)*aSeq n,?_⟩
    rw [show (Nat.choose (2*n+3) 3:ℤ)=2*q-((n+1:ℕ):ℤ) by linarith]
    ring
  · rw [Int.modEq_zero_iff_dvd]
    exact Finset.dvd_sum fun x _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (show (4:ℤ) ∣ 2^x.succ.succ.val from
        pow_dvd_pow (2:ℤ) (show 2 ≤ x.succ.succ.val by simp)) _) _) _

lemma aSeq_mod_four : ∀ n : ℕ, aSeq n ≡ (if n % 4 < 2 then 1 else 3) [ZMOD 4] := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [aSeq_zero, Int.ModEq]
    | 1 => simp [aSeq_one, Int.ModEq]
    | m + 2 =>
      have hrec := aSeq_rec_mod_four m
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hstep : aSeq (m + 2) ≡
          (if (m + 1) % 4 < 2 then (1 : ℤ) else 3) +
            2 * ((m + 1 : ℕ) : ℤ) * (if m % 4 < 2 then (1 : ℤ) else 3) [ZMOD 4] := by
        exact hrec.trans (ih1.add (ih0.mul_left _))
      refine hstep.trans ?_
      rw [Int.modEq_iff_dvd]
      split_ifs <;> omega

noncomputable section

-- Work in the variable x². The two normalizations below use
-- denominators (2n)! and (2n+1)! respectively.
def E (d : ℕ) (f : ℕ → ℤ) : PowerSeries ℚ :=
  mk fun n => (f n:ℚ) / (2*n+d).factorial
def mix (d e : ℕ) (f g : ℕ → ℤ) (n : ℕ) :=
  ∑ k∈range (n+1), ((2*n+d+e).choose (2*k+d):ℤ)*f k*g (n-k)

lemma prodE (d e) (f g) : E d f*E e g=E (d+e) (mix d e f g) := by
  ext n
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (E d f)*coeff j (E e g))]
  simp only [E,coeff_mk,mix]
  rw [←Nat.add_assoc,eq_div_iff (by positivity),sum_mul]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have h : ((2*n+d+e).choose (2*k+d):ℚ) * ((2*k+d).factorial:ℚ) *
      ((2*(n-k)+e).factorial:ℚ) = ((2*n+d+e).factorial:ℚ) := by
    have a := Nat.choose_mul_factorial_mul_factorial (by omega : 2*k+d≤2*n+d+e)
    rw [show 2*n+d+e-(2*k+d)=2*(n-k)+e by omega] at a
    exact_mod_cast a
  rw [←h]
  field_simp

def c (k : ℕ) := (-2:ℤ)^k
abbrev A := E 0 aSeq
abbrev B := E 0 c
abbrev D := derivative ℚ

lemma deriv (f : ℕ → ℤ) : 2*D (E 0 f)=E 1 (fun n => f (n+1)) := by
  ext n
  rw [show (2:PowerSeries ℚ)=C 2 from rfl,coeff_C_mul,coeff_derivative]
  simp only [E,coeff_mk,Nat.add_zero,show 2*(n+1)=2*n+1+1 by omega]
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma deriv_c : D B = -E 1 c := by
  ext n
  rw [coeff_derivative,map_neg]
  simp only [B,E,c,coeff_mk,Nat.add_zero,show 2*(n+1)=2*n+1+1 by omega]
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  ring

-- The recurrence is the coefficient identity 2 A' B = -A B'.
lemma relation (n : ℕ) : mix 0 1 c (fun m => aSeq (m+1)) n = mix 1 0 c aSeq n := by
  let f (k : ℕ) := ((2*n+1).choose (2*k):ℤ)*c k*aSeq (n-k+1)
  change ∑ k∈range (n+1), f k = _
  have h : f (n+1)=0 := by simp [f,Nat.choose_eq_zero_of_lt (by omega : 2*n+1<2*(n+1))]
  have b : f 0=aSeq (n+1) := by simp [f,c]
  rw [←add_zero (∑ k∈range (n+1), f k),←h,←sum_range_succ,sum_range_succ',b,aSeq,
    Fin.sum_univ_eq_sum_range (fun k => (-1:ℤ)^k*2^k*
      (2*((2*n+1).choose (2*k+2):ℤ)+((2*n+1).choose (2*k+1):ℤ))*aSeq (n-k)),←sum_add_distrib]
  unfold mix
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  by_cases t : k=n
  · subst k
    simp only [h,c,Nat.add_zero,Nat.choose_eq_zero_of_lt (show 2*n+1<2*n+2 by omega)]
    rw [show (-2:ℤ)= -1*2 by norm_num,mul_pow]
    ring
  unfold f c
  rw [show n-(k+1)+1=n-k by omega,show 2*(k+1)=2*k+2 by ring,
    pow_succ,show (-2:ℤ) = -1*2 by norm_num,mul_pow]
  ring

lemma represents : IsA126156 aSeq := by
  have e : 2*D A*B=A*E 1 c := by
    rw [deriv,mul_comm _ B,mul_comm A]
    unfold A B
    rw [prodE,prodE,funext relation]
  have t : D (B*(A*A))=0 := by
    rw [Derivation.leibniz,Derivation.leibniz,deriv_c]
    simp only [smul_eq_mul]
    linear_combination A*e
  refine ⟨aSeq_zero,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have h := congrArg (coeff m) t
  rw [coeff_derivative,map_zero] at h
  have zero := (mul_eq_zero.mp h).resolve_right (by positivity)
  unfold A B at zero
  rw [prodE,prodE,E,coeff_mk] at zero
  have z := (div_eq_zero_iff.mp zero).resolve_right (by positivity)
  have q : mix 0 0 c (mix 0 0 aSeq aSeq) (m+1)=0 := by exact_mod_cast z
  simpa only [mix,c,Nat.add_zero] using q

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a126156.main) := by
  intro h
  obtain ⟨n,e⟩ := h aSeq represents 4 (by decide)
  have q := e n le_rfl
  rw [show Nat.totient 4=2 by decide] at q
  have u := (aSeq_mod_four (n+2)).symm.trans (q.trans (aSeq_mod_four n))
  rw [Int.modEq_iff_dvd] at u
  split_ifs at u <;> omega
