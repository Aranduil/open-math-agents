import OMAReductions.R_oeis_a175403_R3
import Mathlib

-- Credit: @retiredrats
-- Source: https://oeis.org/A175403

namespace FourSteps
open OMA.S_oeis_a175403

theorem fixed (a : ℕ) (ha : a < 10) : step a = a := by
  by_cases h : a = 0
  · subst a; decide +kernel
  simp [step,Nat.digits_of_lt 10 a h ha,foldPow]

theorem stays (t n : ℕ) (hn : n < 10) : step^[t] n < 10 := by
  rw [Function.iterate_fixed (fixed n hn) t]
  exact hn

/-- Read a bounded number of decimal digits from right to left.
The two outputs are the leading digit and the product of all others. -/
def splitAt : ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun n => (n,1)) fun _ recu n =>
    if n < 10 then (n,1) else
    let r := recu (n/10)
    (r.1,r.2*(n%10))

theorem readDigits (fuel n : ℕ) (hn : 0 < n) (hi : n < 10^(fuel+1)) :
    ∃ L : List ℕ, (Nat.digits 10 n).reverse = (splitAt fuel n).1 :: L ∧
      L.prod = (splitAt fuel n).2 := by
  induction fuel generalizing n with
  | zero =>
    change n < 10 at hi
    refine ⟨[], ?_,rfl⟩
    simp [Nat.digits_of_lt _ _ hn.ne' hi,splitAt]
  | succ fuel ih =>
    have r : splitAt (fuel+1) n = if n < 10 then (n,1) else
       ((splitAt fuel (n/10)).1,(splitAt fuel (n/10)).2*(n%10)) := rfl
    by_cases small : n < 10
    · exact ⟨[],by simp [r,small,Nat.digits_of_lt _ _ hn.ne' small],by simp [r,small]⟩
    have lt : n/10 < 10^(fuel+1) := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      rwa [Nat.pow_succ 10 (fuel+1)] at hi
    obtain ⟨L,eq,p⟩ := ih (n/10) (by omega) lt
    refine ⟨L ++ [n%10],?_,?_⟩
    · rw [r,if_neg small,Nat.digits_eq_cons_digits_div (by decide) hn.ne',List.reverse_cons,eq]
      rfl
    · rw [r,if_neg small,List.prod_append,List.prod_singleton,p]

theorem split_step (n : ℕ) (h : n < 10^87) :
    step n = (splitAt 86 n).1 ^ (splitAt 86 n).2 := by
  by_cases hz : n = 0
  · subst n; decide +kernel
  obtain ⟨L,eq,p⟩ := readDigits 86 n (by omega) h
  unfold step
  rw [eq,foldPow,OMA.R_oeis_a175403_R3.fold,p]

def mp (b m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%m) fun _ recu e =>
    ((recu (e/2))^2 * b^(e%2))%m

theorem mp_ok (b m r e : ℕ) (h : e < 2^r) : b^e % m = mp b m r e := by
  induction r generalizing e with
  | zero =>
    rw [show e = 0 by omega, pow_zero]
    rfl
  | succ r ih =>
    have hh : e/2 < 2^r := by rw [pow_succ] at h; omega
    change _ = ((mp b m r (e/2))^2 * b^(e%2))%m
    have eq : b^e = (b^(e/2))^2 * b^(e%2) := by
      rw [← pow_mul, ← pow_add, show e/2*2+e%2 = e by omega]
    rw [eq, Nat.mul_mod, Nat.pow_mod, ih (e/2) hh, ← Nat.mul_mod]

def findZero : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) fun _ recu n =>
    if n%10=0 then 0 else 1 + recu (n/10)

def suffix (b e : ℕ) : Bool :=
  let v := mp b (10^96) 96 e
  let j := findZero 96 v
  decide (0 < b ∧ e < 2^96 ∧ j < 96 ∧ 10^(j+1) ≤ b^(min e 330) ∧ (v/10^j)%10 = 0)

theorem finish (b e : ℕ) (h : suffix b e = true) : step (b^e) = 1 := by
  let j := findZero 96 (mp b (10^96) 96 e)
  unfold suffix at h
  obtain ⟨hb,he,hj,hs,hz⟩ := of_decide_eq_true h
  change j < 96 at hj
  change (mp b (10^96) 96 e /10^j)%10 = 0 at hz
  have hd : 10^j * 10 ∣ (10:ℕ)^96 := by
    rw [← pow_succ];exact Nat.pow_dvd_pow 10 hj
  rw [← mp_ok b _ _ _ he, ← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self] at hz
  have lower : 10^(j+1) ≤ b^e := le_trans hs (Nat.pow_le_pow_right hb (min_le_left _ _))
  obtain ⟨d,_,eq⟩ := OMA.R_oeis_a175403_R3.power (b^e)
  rw [eq,OMA.R_oeis_a175403_R3.zero_digit _ _ lower hz,pow_zero]

def small (b e : ℕ) : Bool := decide (b ≤ 1 ∨ (e ≤ 86 ∧ b^e < 10))
theorem small_ok (b e : ℕ) (h : small b e = true) : b^e < 10 := by
  rcases of_decide_eq_true h with h|h
  · have := Nat.pow_le_pow_left h e
    rw [one_pow] at this
    omega
  · exact h.2

def test : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) small fun _ recu b e =>
    if small b e then true else
    if b ≤ 9 ∧ e ≤ 86 then
      let r := splitAt 86 (b^e)
      recu r.1 r.2
    else suffix b e

theorem sound (t b e : ℕ) (h : test t b e = true) : step^[t] (b^e) < 10 := by
  induction t generalizing b e with
  | zero => exact small_ok b e h
  | succ t ih =>
    change (if small b e then true else if b ≤ 9 ∧ e ≤ 86 then
       test t (splitAt 86 (b^e)).1 (splitAt 86 (b^e)).2 else suffix b e) = true at h
    by_cases a : small b e = true
    · exact stays _ _ (small_ok _ _ a)
    rw [if_neg a] at h
    rw [Function.iterate_succ_apply]
    split at h
    next hk =>
      have bound : b^e < 10^87 := calc
        _ ≤ 9^e := Nat.pow_le_pow_left hk.1 e
        _ ≤ 9^86 := Nat.pow_le_pow_right (by decide) hk.2
        _ < 10^87 := by decide +kernel
      rw [split_step _ bound]
      exact ih _ _ h
    next => rw [finish b e h];exact stays _ _ (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9000000 in
theorem matrix : (List.range 10).all (fun b => (List.range 87).all (test 3 b)) = true := by
  decide +kernel

theorem small_powers (b e : ℕ) (hb : b ≤ 9) (he : e ≤ 86) :
    step^[3] (b^e) < 10 := by
  have row := List.all_eq_true.mp matrix b (List.mem_range.mpr (by omega))
  exact sound 3 b e (List.all_eq_true.mp row e (List.mem_range.mpr (by omega)))

end FourSteps

theorem OMA.solution : OMA.R_oeis_a175403_R3.H1 := FourSteps.small_powers
