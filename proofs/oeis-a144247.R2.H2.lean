import OMAReductions.R_oeis_a144247_R2
import Mathlib

/-
# A144247. Recovering the only possible nine-digit prefix

Credit: @retiredrats
Source: https://oeis.org/A144247

First certify a period of the nine-digit suffix by modular squaring.
Apply the fixed-length digits inverse to include all zeros in the
right positions, then bound the original power by its leading block.
-/

namespace ElevenTail

def ModVal (k u : ℕ) : Prop := 11^k%1000000000 = u

lemma sq {k u : ℕ} (old : ModVal k u) (b v : ℕ)
    (e : ((u^2%1000000000)*(11^b%1000000000))%1000000000 = v) :
    ModVal (k*2+b) v := by
  unfold ModVal at *
  rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,old]
  exact e

lemma m0 : ModVal 0 1 := by unfold ModVal;decide
lemma m1 : ModVal 1 11 := sq m0 1 11 (by decide +kernel)
lemma m2 : ModVal 2 121 := sq m1 0 121 (by decide +kernel)
lemma m3 : ModVal 5 161051 := sq m2 1 161051 (by decide +kernel)
lemma m4 : ModVal 11 311670611 := sq m3 1 311670611 (by decide +kernel)
lemma m5 : ModVal 23 372246531 := sq m4 1 372246531 (by decide +kernel)
lemma m6 : ModVal 47 256873571 := sq m5 1 256873571 (by decide +kernel)
lemma m7 : ModVal 95 261212451 := sq m6 1 261212451 (by decide +kernel)
lemma m8 : ModVal 190 557427401 := sq m7 0 557427401 (by decide +kernel)
lemma m9 : ModVal 381 241762811 := sq m8 1 241762811 (by decide +kernel)
lemma m10 : ModVal 762 782621721 := sq m9 0 782621721 (by decide +kernel)
lemma m11 : ModVal 1525 991020251 := sq m10 1 991020251 (by decide +kernel)
lemma m12 : ModVal 3051 813133011 := sq m11 1 813133011 (by decide +kernel)
lemma m13 : ModVal 6103 357187331 := sq m12 1 357187331 (by decide +kernel)
lemma m14 : ModVal 12207 695939171 := sq m13 1 695939171 (by decide +kernel)
lemma m15 : ModVal 24414 732167241 := sq m14 0 732167241 (by decide +kernel)
lemma m16 : ModVal 48828 793552081 := sq m15 0 793552081 (by decide +kernel)
lemma m17 : ModVal 97656 259430561 := sq m16 0 259430561 (by decide +kernel)
lemma m18 : ModVal 195312 980774721 := sq m17 0 980774721 (by decide +kernel)
lemma m19 : ModVal 390625 878906251 := sq m18 1 878906251 (by decide +kernel)
lemma m20 : ModVal 781250 46875001 := sq m19 0 46875001 (by decide +kernel)
lemma m21 : ModVal 1562500 718750001 := sq m20 0 718750001 (by decide +kernel)
lemma m22 : ModVal 3125000 937500001 := sq m21 0 937500001 (by decide +kernel)
lemma m23 : ModVal 6250000 875000001 := sq m22 0 875000001 (by decide +kernel)
lemma m24 : ModVal 12500000 750000001 := sq m23 0 750000001 (by decide +kernel)
lemma m25 : ModVal 25000000 500000001 := sq m24 0 500000001 (by decide +kernel)
lemma m26 : ModVal 50000000 1 := sq m25 0 1 (by decide +kernel)

lemma period (k : ℕ) : 11^k%1000000000 = 11^(k%50000000)%1000000000 := by
  conv => lhs;rw [← Nat.mod_add_div k 50000000,pow_add,pow_mul,Nat.mul_mod]
  have eq : (11^50000000)^(k/50000000)%1000000000 = 1 := by
    have t := m26
    unfold ModVal at t
    rw [Nat.pow_mod, t, one_pow]
    decide
  rw [eq, mul_one, Nat.mod_mod]

lemma truncate (k n : ℕ) :
    Nat.digits 10 (n / 10^k) = (Nat.digits 10 n).drop k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih]
    conv => rhs;rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]
    rfl

lemma recover {p z : ℕ} (hz : p%1000000000 = z)
    (len : 11 ≤ (Nat.digits 10 p).length)
    (pal : (Nat.digits 10 p).reverse = Nat.digits 10 p) :
    ∃ d : ℕ, 2 ≤ d ∧ 100000000 ≤ p/10^d ∧
      Nat.ofDigits 10 (Nat.digitsAppend 10 9 z).reverse = p/10^d := by
  let d := (Nat.digits 10 p).length - 9
  have valid : (Nat.digits 10 p).take 9 ∈
      {L : List ℕ | L.length = 9 ∧ ∀ x ∈ L, x < 10} := by
    refine ⟨by rw [List.length_take];omega, ?_⟩
    intro x hx
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hx)
  have padded : Nat.digitsAppend 10 9 z = (Nat.digits 10 p).take 9 := by
    have key : z = Nat.ofDigits 10 ((Nat.digits 10 p).take 9) :=
      hz.symm.trans (Nat.self_mod_pow_eq_ofDigits_take 9 p (by decide : 2 ≤ 10))
    rw [key]
    exact (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 10) 9).1 valid
  have dig := truncate d p
  have top : (Nat.digits 10 p).take 9 = (Nat.digits 10 (p/10^d)).reverse := by
    rw [dig]
    conv => lhs;rw [← pal,List.take_reverse]
  refine ⟨d,by unfold d;omega,?_,?_⟩
  · have l : (Nat.digits 10 (p/10^d)).length = 9 := by
      rw [dig,List.length_drop];unfold d;omega
    by_contra! lt
    have too := (Nat.digits_length_le_iff (k := 8) (by decide : 1 < 10)
      (p/10^d)).mpr lt
    omega
  · rw [padded,top,List.reverse_reverse,Nat.ofDigits_digits]

end ElevenTail

theorem OMA.solution : OMA.R_oeis_a144247_R2.H2 := by
  intro k s big p x z a pal
  have b : 3138428376721 ≤ 11^k := Nat.pow_le_pow_right (by decide : 0 < 11) big
  have pm : p%1000000000 = z := by
    have eq : 11^k%1000000000 = x := ElevenTail.period k
    unfold z p
    split <;> omega
  have near : p ≤ 11^k+10 ∧ 11^k ≤ p+10 := by unfold p;split <;> omega
  have len : 11 ≤ (Nat.digits 10 p).length := by
    by_contra! lt
    have lim := (Nat.digits_length_le_iff (k := 10) (by decide : 1 < 10) p).mp
      (show (Nat.digits 10 p).length ≤ 10 by omega)
    norm_num at lim
    omega
  obtain ⟨d,hd,lo,v⟩ := ElevenTail.recover pm len pal
  have h : a = p/10^d := v
  rw [h]
  have i := Nat.div_mul_le_self p (10^d)
  have j := (Nat.div_lt_iff_lt_mul (show 0 < 10^d from Nat.pow_pos (by decide))).mp
    (Nat.lt_succ_self (p/10^d))
  rw [Nat.succ_eq_add_one] at j
  exact ⟨lo,d,hd,by omega,by omega⟩
