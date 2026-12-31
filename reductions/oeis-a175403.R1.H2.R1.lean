import OMAReductions.R_oeis_a175403_R1
import Mathlib

/-
# One forbidden lift per decimal digit of the exponent
Credit: @retiredrats
Sources: https://oeis.org/A175403, https://oeis.org/A030700
and @perturbedmuffin's first reduction of A175403.

For w = t+4, increasing the exponent by 500*10^t fixes
the last w digits of the power. It adds the units digit
to the next digit, modulo ten. As this is invertible,
each prefix of an exponent has exactly one forbidden lift.
H4 asks to find a forbidden lift at a bounded depth. This
is a sufficient condition and might be stronger than H2 of R1.
-/

namespace OMA.R_oeis_a175403_R1_H2_R1

def H1 : Prop :=
  ∀ e : ℕ, 69 ≤ e → e < 131072 → 0 ∈ Nat.digits 10 (3^e)

/-- Shifting a block of exponents acts by translation on the next digit. -/
def H2 : Prop :=
  ∀ t r j : ℕ, let M := 10^(t+4)
    3^(r+500*10^t*j) % (M*10) = (3^r + M*(j*3^r)) % (M*10)

/-- The inverse of 3^r modulo ten can be taken to be 3^(3*r). -/
def H3 : Prop :=
  ∀ w r j : ℕ,
    (3^r + 10^w*(j*3^r))/10^w%10 = 0 ↔
    j%10 = ((10-(3^r/10^w)%10)*(3^(3*r)%10))%10

/-- Follow the decimal digits of the quotient e / 500 from right to
left, starting with a seed e % 500 having four nonzero digits in
the corresponding suffix. At least one digit should hit the unique
forbidden value defined from the earlier digits and the seed. -/
def H4 : Prop :=
  ∀ e : ℕ, 131072 ≤ e → (∀ i : ℕ, i < 4 → 3^(e%500)/10^i%10 ≠ 0) →
    ∃ t : ℕ, 3*(t+4) ≤ e ∧
      let r := e%(500*10^t)
      e/(500*10^t)%10 = ((10-(3^r/10^(t+4))%10)*(3^(3*r)%10))%10

lemma digit {n i : ℕ} (lo : 10^i ≤ n) (zero : n/10^i%10=0) :
    0 ∈ Nat.digits 10 n := by
  have h : i < (Nat.digits 10 n).length := by
    by_contra! small
    exact not_lt.mpr lo ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mp small)
  have e := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,zero] at e
  change (Nat.digits 10 n)[i] = 0 at e
  rw [← e]
  exact List.getElem_mem h

lemma place {i e : ℕ} (h : 3*i ≤ e) : 10^i ≤ 3^e := by
  have v := Nat.pow_le_pow_left (by decide : 10 ≤ 3^3) i
  rw [← pow_mul] at v
  exact v.trans (Nat.pow_le_pow_right (by decide) h)

lemma liftAt (shift : H2) (e t : ℕ) :
    let r := e%(500*10^t)
    let j := e/(500*10^t)
    let M := 10^(t+4)
    3^e%(M*10) = (3^r+M*(j*3^r))%(M*10) := by
  have v := shift t (e%(500*10^t)) (e/(500*10^t))
  rw [Nat.mod_add_div] at v
  exact v

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a175403_R1.H2 := by
  intro first shift inverse search e he
  by_cases small : e < 131072
  · exact first e (by omega) small
  have eq : 3^e % 10^4 = 3^(e%500) % 10^4 := by
    have top : 3^e%(10^4*10) = (3^(e%500)+10^4*(e/500*3^(e%500)))%(10^4*10) :=
      liftAt shift e 0
    have v := congrArg (fun x : ℕ => x%10^4) top
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
      Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.add_mul_mod_self_left] at v
    exact v
  by_contra bad
  have low (i : ℕ) (lt : i < 4) : 3^(e%500)/10^i%10 ≠ 0 := by
    intro a
    apply bad
    apply digit (place (show 3*i ≤ e by omega))
    have d : 10^i*10 ∣ (10:ℕ)^4 := by rw [← pow_succ];exact pow_dvd_pow 10 lt
    have v : 3^e%(10^i*10) = 3^(e%500)%(10^i*10) :=
      Nat.ModEq.of_dvd d (show 3^e ≡ 3^(e%500) [MOD 10^4] from eq)
    rw [← Nat.mod_mul_right_div_self,v,Nat.mod_mul_right_div_self,a]
  obtain ⟨t,lt,hit⟩ := search e (by omega) low
  apply bad
  apply digit (place lt)
  rw [← Nat.mod_mul_right_div_self, liftAt shift e t, Nat.mod_mul_right_div_self]
  exact (inverse _ _ _).mpr hit

end OMA.R_oeis_a175403_R1_H2_R1
