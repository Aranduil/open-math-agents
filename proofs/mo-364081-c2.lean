import OMAStatements.S_mo_364081_c2
import Mathlib.Data.Nat.Choose.Lucas

open OMA.S_mo_364081_c2

private theorem odd_row (j r : ℕ) (hr : r < 2 ^ j) :
    Odd ((2 ^ j - 1).choose r) := by
  induction j generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    simp [this]
  | succ j ih =>
    have hp : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
    have hpow : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    rw [hpow] at hr ⊢
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have H := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 2) (n := 2 * 2 ^ j - 1) (k := r)
    have hmod : (2 * 2 ^ j - 1) % 2 = 1 := by omega
    have hdiv : (2 * 2 ^ j - 1) / 2 = 2 ^ j - 1 := by omega
    have hchoose : Nat.choose 1 (r % 2) = 1 := by
      have hrmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
      rcases hrmod with h | h <;> simp [h]
    rw [hmod, hdiv, hchoose, one_mul] at H
    rw [Nat.odd_iff]
    unfold Nat.ModEq at H
    exact H.trans (Nat.odd_iff.mp (ih (r / 2) (by omega)))

private theorem coprime_mul_pred (t a : ℕ) (h : 0 < t * a) :
    Nat.Coprime a (t * a - 1) := by
  have hcop : Nat.Coprime (t * a) (t * a - 1) := by
    rw [Nat.coprime_self_sub_right (by omega : 1 ≤ t * a)]
    simp
  exact hcop.of_dvd_left (dvd_mul_left a t)

theorem OMA.solution : type_of% @OMA.S_mo_364081_c2.main := by
  intro h hh
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  let a := 2 ^ j
  have ha : 0 < a := pow_pos (by decide) _
  let n := 2 * a - 1
  let k := n - 1
  let N := 4 * n + 1
  let c := N.choose k
  have hn : 0 < n := by dsimp [n]; omega
  have hk : k + 1 = n := by dsimp [k]; omega
  have hN : N + 1 = 4 * n + 2 := rfl
  have H (m r : ℕ) : (m + 1) * m.choose r = (r + 1) * (m + 1).choose (r + 1) := by
    simpa only [mul_comm ((m + 1).choose (r + 1))] using Nat.add_one_mul_choose_eq m r
  have hc : n ∣ 2 * c := by
    have e := H N k
    change (N + 1) * c = (k + 1) * (N + 1).choose (k + 1) at e
    rw [hk, hN] at e
    have hd : n ∣ 4 * n * c + 2 * c := by
      rw [← Nat.add_mul, e]
      exact dvd_mul_right _ _
    have hbase : n ∣ 4 * n * c := ⟨4 * c, by ring⟩
    simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hd hbase
  let M := N + 2
  let b := 4 * a - 1
  let d := (n + 1) * n
  let C := M.choose (k + 2)
  have hm : M = 2 ^ (j + 3) - 1 := by
    dsimp [M, N, n, a]
    rw [pow_add]
    change 4 * (2 * 2 ^ j - 1) + 1 + 2 = 2 ^ j * 8 - 1
    dsimp [a] at ha
    omega
  have ho : Odd C := by
    dsimp [C]
    rw [hm]
    apply odd_row
    rw [pow_add]
    change n - 1 + 2 < 2 ^ j * 8
    change 2 * 2 ^ j - 1 - 1 + 2 < 2 ^ j * 8
    dsimp [a] at ha
    omega
  have hb : N + 1 = 2 * b := by dsimp [N, n, b]; omega
  have e : (M * b) * (2 * c) = d * C := by
    have e1 := H N k
    have e2 := H (N + 1) (k + 1)
    change M * (N + 1).choose (k + 1) = (k + 2) * C at e2
    have hk2 : k + 2 = n + 1 := by omega
    change (N + 1) * c = (k + 1) * (N + 1).choose (k + 1) at e1
    conv at e1 => lhs; rw [hb]
    have e1' : (2 * b) * c = n * (N + 1).choose (k + 1) := by
      exact e1.trans (congrArg (fun x => x * (N + 1).choose (k + 1)) hk)
    rw [hk2] at e2
    calc
      _ = M * ((2 * b) * c) := by ring
      _ = n * (M * (N + 1).choose (k + 1)) := by rw [e1']; ring
      _ = d * C := by rw [e2]; dsimp [d]; ring
  have hd : d ∣ 2 * c := by
    have hp : Nat.Coprime (M * b) (n + 1) := by
      have h1 : Nat.Coprime M (n + 1) := by
        apply Nat.Coprime.symm
        rw [show M = 4 * (n + 1) - 1 by dsimp [M, N]; omega]
        exact coprime_mul_pred _ _ (by omega)
      have h2 : Nat.Coprime b (n + 1) := by
        apply Nat.Coprime.symm
        rw [show b = 2 * (n + 1) - 1 by dsimp [b, n]; omega]
        exact coprime_mul_pred _ _ (by omega)
      exact h1.mul_left h2
    have hv : (n + 1) ∣ (M * b) * (2 * c) := by
      rw [e]
      exact ⟨n * C, by dsimp [d]; ring⟩
    have hv' := hp.symm.dvd_of_dvd_mul_left hv
    have hcop : Nat.Coprime (n + 1) n := by simp
    exact hcop.mul_dvd_of_dvd_of_dvd hv' hc
  obtain ⟨q, hq⟩ := hd
  have hdpos : 0 < d := Nat.mul_pos (by omega) hn
  have he : (M * b) * q = C := by
    apply Nat.eq_of_mul_eq_mul_left hdpos
    calc
      d * ((M * b) * q) = (M * b) * (2 * c) := by rw [hq]; ring
      _ = _ := e
  have hqodd : Odd q := (Nat.odd_mul.mp (he ▸ ho)).2
  change Odd (2 * (4 * (2 ^ (j + 1) - 1) + 1).choose (2 ^ (j + 1) - 1 - 1) /
    ((2 ^ (j + 1) - 1) * (2 ^ (j + 1) - 1 + 1)))
  rw [pow_succ, mul_comm (2 ^ j) 2]
  change Odd (2 * c / (n * (n + 1)))
  rw [mul_comm n, ← show d = (n + 1) * n from rfl, hq, Nat.mul_div_cancel_left _ hdpos]
  exact hqodd
