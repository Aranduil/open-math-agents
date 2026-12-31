import OMAReductions.R_mo_243771_R2_H2_R1
import Mathlib

/-!
The signed double factorial test is equivalent to either of the two
explicit prime congruences. The proof uses no search over primes.
-/
namespace PrimePair
lemma wilson_pair {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k < p) :
    (k.factorial : ZMod p) * ((p-1-k).factorial : ZMod p) = (-1)^(k+1) := by
  induction k with
  | zero => simp [ZMod.wilsons_lemma]
  | succ k ih =>
    specialize ih (by omega)
    have he : (↑(p-1-(k+1)+1 : ℕ) : ZMod p) = -(↑(k+1 : ℕ)) := by
      rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,
        show p-1-(k+1)+1+(k+1)=p by omega,ZMod.natCast_self]
    rw [show p-1-k=p-1-(k+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,he] at ih
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ _ (k+1)]
    linear_combination -ih

def D : ℕ → ℕ
  | 0 => 1
  | j+1 => (2*j+1)*D j

theorem lower {p h : ℕ} (e : 2*h+1=p) (j : ℕ) (hj : j ≤ h) :
    (D j : ZMod p) * ((h-j).factorial : ZMod p) = (-2)^j * (h.factorial : ZMod p) := by
  have hz : 2*(h : ZMod p)+1 = 0 := by
    have hc : ((2*h+1 : ℕ) : ZMod p) = 0 := by rw [e]; exact ZMod.natCast_self _
    simpa using hc
  induction j with
  | zero => simp [D]
  | succ j ih =>
    have he : 2*(j : ZMod p)+1 = -2*((h-j : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega)]
      linear_combination hz
    have hf : (h-j).factorial = (h-j) * (h-(j+1)).factorial := by
      have := Nat.factorial_succ (h-(j+1))
      rwa [show h-(j+1)+1 = h-j by omega] at this
    rw [pow_succ', mul_assoc, ← ih (by omega), hf, D]
    push_cast
    rw [he]
    ring


lemma odd_product (n : ℕ) : (2*n+1).doubleFactorial = D (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+2 by omega,Nat.doubleFactorial_add_two,ih]
    rw [show 2*n+1+2=2*(n+1)+1 by omega]
    rfl

theorem square_iff {p r : ℕ} [hp : Fact p.Prime] (ho : Odd r) (hl : r+6 < p) :
    (r.doubleFactorial : ZMod p)^2 = (-1 : ZMod p)^(p/2+1) * 4^(r/2) ↔
      ((↑((p-r-2)/2).factorial : ZMod p)^2 = 2^2) := by
  obtain ⟨n,rfl⟩ := ho
  let h := p/2
  have he : 2*h+1=p := by
    have := hp.out.eq_two_or_odd.resolve_left (by omega)
    unfold h
    omega
  have hw := wilson_pair (p:=p) h (by omega)
  rw [show p-1-h=h by omega,← sq] at hw
  have ht : (2 : ZMod p) ≠ 0 := by
    have hd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hd
  have hc : (-1 : ZMod p)^(h+1) * 4^n ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by ring]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero n (pow_ne_zero 2 ht))
  have hid := congrArg (fun x : ZMod p => x^2) (lower he (n+1) (by omega))
  rw [mul_pow,mul_pow,hw,← pow_mul,mul_comm (n+1),pow_mul,
    show (-2 : ZMod p)^2 = 4 by ring,pow_succ (4 : ZMod p)] at hid
  rw [odd_product,show (2*n+1)/2=n by omega,show (p-(2*n+1)-2)/2=h-(n+1) by omega]
  constructor
  · intro heq
    rw [heq] at hid
    apply mul_left_cancel₀ hc
    rw [hid]
    ring
  · intro heq
    rw [heq] at hid
    apply mul_right_cancel₀ (pow_ne_zero 2 ht)
    rw [hid]
    ring

theorem test_iff {p r : ℕ} [hp : Fact p.Prime] (ho : Odd r) (hl : r+6 < p) :
    (r.doubleFactorial : ZMod p)^2 = (-1 : ZMod p)^(p/2+1) * 4^(r/2) ↔
      let a := (p-r-2)/2
      2 ≡ a.factorial [MOD p] ∨ r ≡ (a+1).factorial [MOD p] := by
  let a := (p-r-2)/2
  have hpo := hp.out.eq_two_or_odd.resolve_left (by omega)
  have hro := Nat.odd_iff.mp ho
  have hx : r+2*(a+1)=p := by unfold a; omega
  have ht : (a+1 : ℕ) < p := by omega
  have hn : ((a+1 : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ p).mp (Nat.not_dvd_of_pos_of_lt (by omega) ht)
  have hc := congrArg (fun b : ℕ => (b : ZMod p)) hx
  change (↑(r+2*(a+1) : ℕ) : ZMod p) = (p : ZMod p) at hc
  rw [ZMod.natCast_self,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hc
  have hr : (r : ZMod p) = ↑(a+1 : ℕ) * (-2) := by linear_combination hc
  rw [square_iff ho hl]
  change (a.factorial : ZMod p)^2 = 2^2 ↔
    2 ≡ a.factorial [MOD p] ∨ r ≡ (a+1).factorial [MOD p]
  rw [sq_eq_sq_iff_eq_or_eq_neg,← ZMod.natCast_eq_natCast_iff,
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_ofNat,Nat.factorial_succ,
    Nat.cast_mul,hr,mul_right_inj' hn]
  exact or_congr eq_comm eq_comm

end PrimePair

theorem OMA.solution : OMA.R_mo_243771_R2_H2_R1.H1 := by
  intro p r hp _ ho hl hc
  have : Fact p.Prime := ⟨hp⟩
  exact (PrimePair.test_iff ho hl).mp hc
