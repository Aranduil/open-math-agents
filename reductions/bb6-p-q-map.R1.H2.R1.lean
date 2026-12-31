import OMAReductions.R_bb6_p_q_map_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.ModEq

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC
-- Machine statement by @thatoneguy006. We use @MattGaiser's R1
-- and the coordinate suggested by @csjune.

/-!
# Inverting the dangerous Q exits with intervening P moves

Index the search by the prospective stop exponent k. It must be odd.
There are at most 1 + v₃(k) possible positive values of j, and just
one in two classes of a modulo six. Also 2^a + 1 < 3k(2a+3).
The congruence modulo 2^(a+1)+1 needs only k modulo 2(a+1).
The class a = 1 mod 20 can never work. For a surviving triple, a
single quotient reconstructs the only possible first coordinate
and the second coordinate is forced too.

The remaining orbit questions are reachability exclusions. For instance
k=9, a=2, j=3 passes the arithmetic tests with u=33. One must still
use the orbit. Nothing here assumes independently generated Q inputs
are reachable.
-/

namespace OMA.R_bb6_p_q_map_R1_H2_R1

open OMA.S_bb6_p_q_map

private lemma even_pow_two_mod_three (m : ℕ) : 2^(2*m) % 3 = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+2 by omega, pow_add, Nat.mul_mod, ih]; rfl

/-- Accounting for all factors of three gives the exact remaining
valuation, including the contribution from the odd exit. -/
private lemma exit_valuation (u a j k : ℕ) (hj : 0 < j)
    (eq : 3^j * (u*(2^(a+1)+1)+2*a+3) = 2^(j+1) * (2^k+1)) :
    Odd k ∧ j + padicValNat 3 (u*(2^(a+1)+1)+2*a+3) = 1 + padicValNat 3 k := by
  have cp : Nat.Coprime 3 (2^(j+1)) :=
    Nat.Coprime.pow_right _ (by decide)
  have dv : 3 ∣ 2^k+1 := by
    apply cp.dvd_of_dvd_mul_left
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ hj.ne') _
  have odd : Odd k := by
    have ne : k ≠ 2*(k/2) := by
      intro e
      have h := even_pow_two_mod_three (k/2)
      rw [← e] at h
      omega
    exact ⟨k/2, by omega⟩
  have lte := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide) (by decide) (by decide) odd
  rw [one_pow, show (2:ℕ)+1 = 3 by rfl, padicValNat_self] at lte
  have no : ¬ 3 ∣ 2^(j+1) := by
    intro h
    exact (by decide : ¬ 3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h)
  have h := congrArg (padicValNat 3) eq
  rw [padicValNat.mul (by positivity : (3:ℕ)^j ≠ 0)
      (by positivity : u*(2^(a+1)+1)+2*a+3 ≠ 0), padicValNat.prime_pow,
    padicValNat.mul (by positivity : (2:ℕ)^(j+1) ≠ 0)
      (by positivity : (2:ℕ)^k+1 ≠ 0), padicValNat.eq_zero_of_not_dvd no,
    zero_add, lte] at h
  exact ⟨odd,h⟩

/-- A dangerous exit permits only logarithmically many intermediate
P steps. In two residue classes of a the valuation determines j exactly. -/
private lemma lte_bound (u a j k : ℕ) (hj : 0 < j)
    (lower : 2^a+1 ≤ 3^j*(2*a+3)-2^(j+1))
    (bad : 3^j*u*(2^(a+1)+1) + (3^j*(2*a+3)-2^(j+1)) = 2^(k+j+1)) :
    3^j * (u*(2^(a+1)+1)+2*a+3) = 2^(j+1) * (2^k+1) ∧
      Odd k ∧ j ≤ 1 + padicValNat 3 k ∧ 2^a+1 < 3*k*(2*a+3) ∧
      (Even a → ¬ 3 ∣ a → j = 1 + padicValNat 3 k) := by
  have pa : 0 < 2^a := by positivity
  have eq : 3^j * (u*(2^(a+1)+1)+2*a+3) = 2^(j+1) * (2^k+1) := by
    calc
      _ = 3^j*u*(2^(a+1)+1) + 3^j*(2*a+3) := by ring
      _ = 2^(k+j+1) + 2^(j+1) := by omega
      _ = _ := by rw [Nat.add_assoc k j 1, pow_add 2 k (j+1)]; ring
  obtain ⟨odd,val⟩ := exit_valuation u a j k hj eq
  have lim : j ≤ 1 + padicValNat 3 k := by omega
  refine ⟨eq,odd,lim,?_,?_⟩
  · have pos : 0 < k := by obtain ⟨m,hm⟩ := odd; omega
    have small : 3^(padicValNat 3 k) ≤ k :=
      Nat.le_of_dvd pos pow_padicValNat_dvd
    have cap : 3^j ≤ 3*k := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) lim
      rw [pow_add, pow_one] at h
      omega
    have p : 0 < 2^(j+1) := by positivity
    exact lt_of_lt_of_le (by omega : 2^a+1 < 3^j*(2*a+3))
      (Nat.mul_le_mul_right _ cap)
  · rintro ⟨m,hm⟩ ha
    have h := even_pow_two_mod_three m
    rw [show 2*m = a by omega] at h
    have div : 3 ∣ 2^(a+1)+1 := by rw [pow_succ]; omega
    have mul : 3 ∣ u*(2^(a+1)+1) := dvd_mul_of_dvd_right div _
    have ne : ¬ 3 ∣ u*(2^(a+1)+1)+2*a+3 := by omega
    rw [padicValNat.eq_zero_of_not_dvd ne, add_zero] at val
    exact val


private lemma small_exponent (a k : ℕ) :
    2^k ≡ 2^(k%(2*(a+1))) [MOD 2^(a+1)+1] := by
  let m := 2^(a+1)+1
  have cycle : 2^(2*(a+1)) ≡ 1 [MOD m] := by
    have e : 2^(2*(a+1)) = 1 + (2^(a+1)-1)*m := by
      rw [mul_comm 2 (a+1), pow_mul]
      unfold m
      have h : 1 ≤ 2^(a+1) := Nat.succ_le_of_lt (by positivity)
      generalize 2^(a+1) = t at *
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      ring
    rw [e]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_right]
  have g : (2^(2*(a+1)))^(k/(2*(a+1))) ≡ 1 [MOD m] := by
    simpa using cycle.pow (k/(2*(a+1)))
  have h := g.mul_left (2^(k%(2*(a+1))))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, mul_one] at h
  exact h

private lemma not_one (u a j k : ℕ) (odd : Odd k)
    (eq : 3^j * (u*(2^(a+1)+1)+2*a+3) = 2^(j+1) * (2^k+1)) :
    a % 20 ≠ 1 := by
  intro ha
  have h (m : ℕ) : 2^(4*m) % 5 = 1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 4*(m+1) = 4*m + 4 by omega, pow_add, Nat.mul_mod, ih]
      rfl
  have hd : 5 ∣ 2^(a+1)+1 := by
    rw [show a+1 = 4*(a/4)+2 by omega, pow_add, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, h]
    rfl
  have hc : 5 ∣ 2*a+3 := by omega
  have hdv : 5 ∣ 2^k+1 := by
    apply (Nat.Coprime.pow_right (j+1) (by decide : Nat.Coprime 5 2)).dvd_of_dvd_mul_left
    rw [← eq, Nat.add_assoc]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hd u) hc) _
  obtain ⟨t,ht⟩ := odd
  rcases show k = 4*(k/4)+1 ∨ k = 4*(k/4)+3 by omega with h1|h1 <;>
    rw [h1, pow_add, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, h] at hdv <;>
    contradiction

private lemma sieve (u a j k : ℕ)
    (eq : 3^j * (u*(2^(a+1)+1)+2*a+3) = 2^(j+1) * (2^k+1)) :
    2^(j+1) * (2^(k%(2*(a+1)))+1) ≡ 3^j * (2*a+3) [MOD 2^(a+1)+1] := by
  apply (((small_exponent a k).symm.add_right 1).mul_left (2^(j+1))).trans
  rw [← eq, Nat.add_assoc]
  apply Nat.ModEq.mul_left
  have hd : u*(2^(a+1)+1) ≡ 0 [MOD 2^(a+1)+1] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  simpa only [zero_add] using hd.add_right (2*a+3)

private lemma invert (u b a j k : ℕ) (link : b+2*u = u*2^a+a)
    (eq : 3^j * (u*(2^(a+1)+1)+2*a+3) = 2^(j+1) * (2^k+1)) :
    let N := 2^(j+1) * (2^k+1)
    let D := 2^(a+1)+1
    let V := N / 3^j
    let U := (V-(2*a+3))/D
    3^j ∣ N ∧ 2*a+3 ≤ V ∧ D ∣ V-(2*a+3) ∧ U = u ∧ U*2^a+a-2*U = b := by
  intro N D V U
  have hn : N = 3^j * (u*D+(2*a+3)) := by
    unfold N D
    rw [← eq, Nat.add_assoc]
  have hv : V = u*D+(2*a+3) := by
    unfold V
    rw [hn, Nat.mul_div_cancel_left _ (by positivity)]
  have he : V-(2*a+3) = u*D := by rw [hv, Nat.add_sub_cancel]
  have hu : U = u := by unfold U; rw [he, Nat.mul_div_cancel _ (by unfold D; positivity)]
  refine ⟨?_, by omega, ?_, hu, ?_⟩
  · rw [hn]; exact dvd_mul_right _ _
  · rw [he]; exact dvd_mul_left _ _
  · rw [hu, ← link, Nat.add_sub_cancel]

private lemma reverse (h : OMA.R_bb6_p_q_map_R1.H2)
    (k a j : ℕ) (ha : 0 < a) (hj : 0 < j) (lower : 2^a+1 ≤ 3^j*(2*a+3)-2^(j+1)) :
    let N := 2^(j+1) * (2^k+1)
    let D := 2^(a+1)+1
    let V := N / 3^j
    let U := (V-(2*a+3))/D
    3^j ∣ N → 2*a+3 ≤ V → D ∣ V-(2*a+3) →
    5 ≤ U → U%2 = 1 →
    ∀ t : ℕ, run t ≠ some (.Q (U-2) (U*2^a+a-2*U)) := by
  intro N D V U dv hv dd hu odd t ht
  have two : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
  have sub : 2*U ≤ U*2^a+a :=
    (Nat.mul_comm 2 U).le.trans ((Nat.mul_le_mul_left U two).trans (Nat.le_add_right _ _))
  apply h t U _ a j k ht hu odd (Nat.sub_add_cancel sub) ha hj lower
  have e : U*D+(2*a+3) = V := by
    rw [mul_comm U D, show D*U = V-(2*a+3) from Nat.mul_div_cancel' dd]
    exact Nat.sub_add_cancel hv
  have key : 3^j*U*D + 3^j*(2*a+3) = 2^(k+j+1) + 2^(j+1) := by
    rw [Nat.mul_assoc, ← Nat.mul_add, e, show 3^j*V = N from Nat.mul_div_cancel' dv]
    unfold N
    rw [Nat.add_assoc k j 1, pow_add 2 k (j+1)]
    ring
  have pa : 0 < 2^a := by positivity
  change 3^j*U*D + (3^j*(2*a+3)-2^(j+1)) = _
  omega

-- In these two residue classes there is no search over j.
def H1 : Prop :=
  ∀ k a : ℕ, Odd k → 0 < a → (Even a ∧ ¬3 ∣ a) →
    2^a+1 < 3*k*(2*a+3) → a % 20 ≠ 1 →
    let j := 1 + padicValNat 3 k
    2^a+1 ≤ 3^j*(2*a+3)-2^(j+1) →
    2^(j+1) * (2^(k%(2*(a+1)))+1) ≡ 3^j * (2*a+3) [MOD 2^(a+1)+1] →
    let N := 2^(j+1) * (2^k+1)
    let D := 2^(a+1)+1
    let V := N / 3^j
    let U := (V-(2*a+3))/D
    3^j ∣ N → 2*a+3 ≤ V → D ∣ V-(2*a+3) →
    5 ≤ U → U%2 = 1 →
    ∀ t : ℕ, run t ≠ some (.Q (U-2) (U*2^a+a-2*U))

-- Otherwise there are at most 1 + v₃(k) positive choices.
def H2 : Prop :=
  ∀ k a j : ℕ, Odd k → 0 < a → ¬(Even a ∧ ¬3 ∣ a) →
    2^a+1 < 3*k*(2*a+3) → a % 20 ≠ 1 →
    0 < j → j ≤ 1 + padicValNat 3 k →
    2^a+1 ≤ 3^j*(2*a+3)-2^(j+1) →
    2^(j+1) * (2^(k%(2*(a+1)))+1) ≡ 3^j * (2*a+3) [MOD 2^(a+1)+1] →
    let N := 2^(j+1) * (2^k+1)
    let D := 2^(a+1)+1
    let V := N / 3^j
    let U := (V-(2*a+3))/D
    3^j ∣ N → 2*a+3 ≤ V → D ∣ V-(2*a+3) →
    5 ≤ U → U%2 = 1 →
    ∀ t : ℕ, run t ≠ some (.Q (U-2) (U*2^a+a-2*U))

set_option maxHeartbeats 1300000 in
theorem exact_test : OMA.R_bb6_p_q_map_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro k a _ ha _ _ _ j lower _
      exact reverse h k a j ha (by unfold j; omega) lower
    · intro k a j _ ha _ _ _ hj _ lower _
      exact reverse h k a j ha hj lower
  · rintro ⟨h₁,h₂⟩ t u b a j k ht hu ho link ha hj c lower bad
    obtain ⟨eq,odd,lim,small,exactEven⟩ := lte_bound u a j k hj lower bad
    have ne := not_one u a j k odd eq
    have filterK := sieve u a j k eq
    obtain ⟨dv,hv,dd,eu,eb⟩ := invert u b a j k link eq
    by_cases h : Even a ∧ ¬3 ∣ a
    · have he := exactEven h.1 h.2
      subst j
      have deny := h₁ k a odd ha h small ne lower filterK dv hv dd
        (eu.symm ▸ hu) (by rw [eu]; exact ho) t
      rw [eb, eu] at deny
      exact deny ht
    · have deny := h₂ k a j odd ha h small ne hj lim lower filterK dv hv dd
        (eu.symm ▸ hu) (by rw [eu]; exact ho) t
      rw [eb, eu] at deny
      exact deny ht

theorem main : H1 → H2 → OMA.R_bb6_p_q_map_R1.H2 :=
  fun first second => exact_test.mpr ⟨first,second⟩

end OMA.R_bb6_p_q_map_R1_H2_R1

