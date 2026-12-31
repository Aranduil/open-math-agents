import OMAStatements.S_oeis_a165025_c2
import Mathlib

/-!
Proof of the corrected edition of A165025.

Plan. (1) A digit string is described by a state (j, q, l, z): the numbers of digit pairs
(i-th largest digit, i-th smallest digit) with difference 3, 2, 1, and the number z of middle
digits. The Kaprekar map acts on states by a map G with 21 linear pieces. (2) The periodic
states of G are listed (Per), and from every state the orbit reaches a periodic or dead state:
within five steps it is periodic or z has dropped. That part is a generated case tree in which
every branch is closed by linear arithmetic. (3) The value of the Kaprekar map is the explicit
digit list of the state, proved through sums of powers of 4. (4) The least members of the
cycles of n-digit numbers are the values of the fixed states and of one state per longer cycle;
counting them gives a(n), and the claims are arithmetic.
-/

namespace OMA.P_oeis_a165025_c2

open OMA.S_oeis_a165025_c2

/-- The Kaprekar map on states (j, q, l, z): numbers of digit pairs with difference 3, 2, 1 and
the number of middle digits. A state with j + q + l = 0 is dead and stays where it is. -/
def G : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (j, q, l, z) =>
    if 0 < j ∧ 0 < l then
      (if z ≤ q + l then (j, z, q + l - z, z)
       else if z ≤ 2 * (q + l) then (j, q + l, z - (q + l), 2 * (q + l) - z)
       else (j, q + l, q + l, z - 2 * (q + l)))
    else if 0 < j ∧ 0 < q then
      (if z = 0 then (j - 1, 1, q - 1, 2)
       else if z = 1 then (j - 1, 2, q - 1, 1)
       else if z ≤ q + 1 then (j - 1, z + 1, q + 1 - z, z - 2)
       else if z ≤ 2 * q then (j - 1, q + 2, z - q - 1, 2 * q - z)
       else (j - 1, q + 2, q - 1, z - 2 * q))
    else if 0 < j then
      (if z = 0 then (j - 1, 0, 1, 0)
       else if z = 1 then (j - 1, 1, 0, 1)
       else (j - 1, 1, 1, z - 2))
    else if 0 < q ∧ 0 < l then
      (if z = 0 then (0, 1, q + l - 2, 2)
       else if z + 1 ≤ q + l then (1, z - 1, q + l - 1 - z, z + 2)
       else if z ≤ 2 * (q + l) then (1, q + l - 2, z + 1 - (q + l), 2 * (q + l) - z)
       else (1, q + l - 2, q + l + 1, z - 2 * (q + l)))
    else if 0 < q then
      (if z ≤ q then (0, z, q - z, z)
       else if z ≤ 2 * q then (0, q, z - q, 2 * q - z)
       else (0, q, q, z - 2 * q))
    else if 0 < l then
      (if z + 1 ≤ l then (1, z, l - z - 1, z)
       else if z + 2 ≤ 2 * l then (1, l - 1, z + 1 - l, 2 * l - z - 2)
       else (1, l - 1, l - 1, z + 2 - 2 * l))
    else (j, q, l, z)

/-- The periodic states. -/
def Per : ℕ × ℕ × ℕ × ℕ → Prop
  | (j, q, l, z) =>
    (1 ≤ j ∧ 1 ≤ l ∧ q = z) ∨ (j = 0 ∧ l = 0 ∧ 1 ≤ q ∧ z = q) ∨
    (j = 1 ∧ l = 3 ∧ z = q + 3) ∨ (j = 1 ∧ l = 0 ∧ z = q ∧ 3 ≤ q) ∨
    (j = 0 ∧ l = 1 ∧ 4 ≤ q ∧ z + 3 = q) ∨
    (j = 1 ∧ q = 1 ∧ l = 0 ∧ z = 4) ∨ (j = 0 ∧ q = 3 ∧ l = 0 ∧ z = 2) ∨
    (j = 0 ∧ q = 2 ∧ l = 1 ∧ z = 2) ∨ (j = 0 ∧ q = 1 ∧ l = 1 ∧ z = 1) ∨
    (j = 1 ∧ q = 0 ∧ l = 0 ∧ z = 3) ∨ (j = 0 ∧ q = 1 ∧ l = 1 ∧ z = 0) ∨
    (j = 0 ∧ q = 1 ∧ l = 0 ∧ z = 2) ∨ (j = 1 ∧ q = 0 ∧ l = 0 ∧ z = 0) ∨
    (j = 0 ∧ q = 0 ∧ l = 1 ∧ z = 0)

def Good (z0 : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (j, q, l, z) => Per (j, q, l, z) ∨ j + q + l = 0 ∨ z < z0

/-- From s the orbit reaches a state that is periodic, dead, or has z below z0. -/
inductive Rc (z0 : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | good (s : ℕ × ℕ × ℕ × ℕ) : Good z0 s → Rc z0 s
  | step (s : ℕ × ℕ × ℕ × ℕ) : Rc z0 (G s) → Rc z0 s

theorem gd_P1 (z0 j q l z : ℕ) (h0 : 1 ≤ j) (h1 : 1 ≤ l) (h2 : q = z) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inl ⟨h0, h1, h2⟩)

theorem gd_P2 (z0 j q l z : ℕ) (h0 : j = 0) (h1 : l = 0) (h2 : 1 ≤ q) (h3 : z = q) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))

theorem gd_P3 (z0 j q l z : ℕ) (h0 : j = 1) (h1 : l = 3) (h2 : z = q + 3) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩)))

theorem gd_P4 (z0 j q l z : ℕ) (h0 : j = 1) (h1 : l = 0) (h2 : z = q) (h3 : 3 ≤ q) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))

theorem gd_P5 (z0 j q l z : ℕ) (h0 : j = 0) (h1 : l = 1) (h2 : 4 ≤ q) (h3 : z + 3 = q) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))

theorem gd_P6 (z0 j q l z : ℕ) (h0 : j = 1) (h1 : q = 1) (h2 : l = 0) (h3 : z = 4) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))))

theorem gd_P7 (z0 j q l z : ℕ) (h0 : j = 0) (h1 : q = 3) (h2 : l = 0) (h3 : z = 2) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))))

theorem gd_P8 (z0 j q l z : ℕ) (h0 : j = 0) (h1 : q = 2) (h2 : l = 1) (h3 : z = 2) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))))))

theorem gd_P9 (z0 j q l z : ℕ) (h0 : j = 0) (h1 : q = 1) (h2 : l = 1) (h3 : z = 1) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))))))

theorem gd_P10 (z0 j q l z : ℕ) (h0 : j = 1) (h1 : q = 0) (h2 : l = 0) (h3 : z = 3) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))))))))

theorem gd_P11 (z0 j q l z : ℕ) (h0 : j = 0) (h1 : q = 1) (h2 : l = 1) (h3 : z = 0) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))))))))

theorem gd_P12 (z0 j q l z : ℕ) (h0 : j = 0) (h1 : q = 1) (h2 : l = 0) (h3 : z = 2) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))))))))))

theorem gd_P13 (z0 j q l z : ℕ) (h0 : j = 1) (h1 : q = 0) (h2 : l = 0) (h3 : z = 0) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))))))))))

theorem gd_P14 (z0 j q l z : ℕ) (h0 : j = 0) (h1 : q = 0) (h2 : l = 1) (h3 : z = 0) : Good z0 (j, q, l, z) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h0, h1, h2, h3⟩))))))))))))))

theorem gd_Z (z0 j q l z : ℕ) (h0 : z < z0) : Good z0 (j, q, l, z) :=
  Or.inr (Or.inr h0)

theorem gd_P1' (j q l z : ℕ) (h0 : 1 ≤ j) (h1 : 1 ≤ l) (h2 : q = z) : Per (j, q, l, z) :=
  Or.inl ⟨h0, h1, h2⟩

theorem gd_P2' (j q l z : ℕ) (h0 : j = 0) (h1 : l = 0) (h2 : 1 ≤ q) (h3 : z = q) : Per (j, q, l, z) :=
  Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)

theorem gd_P3' (j q l z : ℕ) (h0 : j = 1) (h1 : l = 3) (h2 : z = q + 3) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inl ⟨h0, h1, h2⟩))

theorem gd_P4' (j q l z : ℕ) (h0 : j = 1) (h1 : l = 0) (h2 : z = q) (h3 : 3 ≤ q) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))

theorem gd_P5' (j q l z : ℕ) (h0 : j = 0) (h1 : l = 1) (h2 : 4 ≤ q) (h3 : z + 3 = q) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))

theorem gd_P6' (j q l z : ℕ) (h0 : j = 1) (h1 : q = 1) (h2 : l = 0) (h3 : z = 4) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))

theorem gd_P7' (j q l z : ℕ) (h0 : j = 0) (h1 : q = 3) (h2 : l = 0) (h3 : z = 2) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))))

theorem gd_P8' (j q l z : ℕ) (h0 : j = 0) (h1 : q = 2) (h2 : l = 1) (h3 : z = 2) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))))

theorem gd_P9' (j q l z : ℕ) (h0 : j = 0) (h1 : q = 1) (h2 : l = 1) (h3 : z = 1) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))))))

theorem gd_P10' (j q l z : ℕ) (h0 : j = 1) (h1 : q = 0) (h2 : l = 0) (h3 : z = 3) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))))))

theorem gd_P11' (j q l z : ℕ) (h0 : j = 0) (h1 : q = 1) (h2 : l = 1) (h3 : z = 0) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))))))))

theorem gd_P12' (j q l z : ℕ) (h0 : j = 0) (h1 : q = 1) (h2 : l = 0) (h3 : z = 2) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)))))))))))

theorem gd_P13' (j q l z : ℕ) (h0 : j = 1) (h1 : q = 0) (h2 : l = 0) (h3 : z = 0) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))))))))))))

theorem gd_P14' (j q l z : ℕ) (h0 : j = 0) (h1 : q = 0) (h2 : l = 1) (h3 : z = 0) : Per (j, q, l, z) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h0, h1, h2, h3⟩)))))))))))))

set_option maxHeartbeats 4000000 in
theorem Rc_split (z0 j q l z : ℕ)
    (hAa : 0 < j ∧ 0 < l ∧ z ≤ q + l → Rc z0 (j, z, q + l - z, z))
    (hAb : 0 < j ∧ 0 < l ∧ q + l < z ∧ z ≤ 2 * (q + l) → Rc z0 (j, q + l, z - (q + l), 2 * (q + l) - z))
    (hAc : 0 < j ∧ 0 < l ∧ 2 * (q + l) < z → Rc z0 (j, q + l, q + l, z - 2 * (q + l)))
    (hB0 : 0 < j ∧ l = 0 ∧ 0 < q ∧ z = 0 → Rc z0 (j - 1, 1, q - 1, 2))
    (hB1 : 0 < j ∧ l = 0 ∧ 0 < q ∧ z = 1 → Rc z0 (j - 1, 2, q - 1, 1))
    (hB2a : 0 < j ∧ l = 0 ∧ 0 < q ∧ 2 ≤ z ∧ z ≤ q + 1 → Rc z0 (j - 1, z + 1, q + 1 - z, z - 2))
    (hB2b : 0 < j ∧ l = 0 ∧ 0 < q ∧ q + 1 < z ∧ z ≤ 2 * q → Rc z0 (j - 1, q + 2, z - q - 1, 2 * q - z))
    (hB2c : 0 < j ∧ l = 0 ∧ 0 < q ∧ 2 ≤ z ∧ 2 * q < z → Rc z0 (j - 1, q + 2, q - 1, z - 2 * q))
    (hC0 : 0 < j ∧ l = 0 ∧ q = 0 ∧ z = 0 → Rc z0 (j - 1, 0, 1, 0))
    (hC1 : 0 < j ∧ l = 0 ∧ q = 0 ∧ z = 1 → Rc z0 (j - 1, 1, 0, 1))
    (hC2 : 0 < j ∧ l = 0 ∧ q = 0 ∧ 2 ≤ z → Rc z0 (j - 1, 1, 1, z - 2))
    (hD0 : j = 0 ∧ 0 < q ∧ 0 < l ∧ z = 0 → Rc z0 (0, 1, q + l - 2, 2))
    (hDa : j = 0 ∧ 0 < q ∧ 0 < l ∧ 0 < z ∧ z + 1 ≤ q + l → Rc z0 (1, z - 1, q + l - 1 - z, z + 2))
    (hDb : j = 0 ∧ 0 < q ∧ 0 < l ∧ q + l ≤ z ∧ z ≤ 2 * (q + l) → Rc z0 (1, q + l - 2, z + 1 - (q + l), 2 * (q + l) - z))
    (hDc : j = 0 ∧ 0 < q ∧ 0 < l ∧ 2 * (q + l) < z → Rc z0 (1, q + l - 2, q + l + 1, z - 2 * (q + l)))
    (hEa : j = 0 ∧ 0 < q ∧ l = 0 ∧ z ≤ q → Rc z0 (0, z, q - z, z))
    (hEb : j = 0 ∧ 0 < q ∧ l = 0 ∧ q < z ∧ z ≤ 2 * q → Rc z0 (0, q, z - q, 2 * q - z))
    (hEc : j = 0 ∧ 0 < q ∧ l = 0 ∧ 2 * q < z → Rc z0 (0, q, q, z - 2 * q))
    (hFa : j = 0 ∧ q = 0 ∧ 0 < l ∧ z + 1 ≤ l → Rc z0 (1, z, l - z - 1, z))
    (hFb : j = 0 ∧ q = 0 ∧ 0 < l ∧ l < z + 1 ∧ z + 2 ≤ 2 * l → Rc z0 (1, l - 1, z + 1 - l, 2 * l - z - 2))
    (hFc : j = 0 ∧ q = 0 ∧ 0 < l ∧ 2 * l < z + 2 → Rc z0 (1, l - 1, l - 1, z + 2 - 2 * l)) :
    Rc z0 (j, q, l, z) := by
  by_cases hd : j + q + l = 0
  · exact Rc.good _ (by simp only [Good]; omega)
  apply Rc.step
  simp only [G]
  split_ifs <;>
    first | exact hAa (by omega) | exact hAb (by omega) | exact hAc (by omega) | exact hB0 (by omega) | exact hB1 (by omega) | exact hB2a (by omega) | exact hB2b (by omega) | exact hB2c (by omega) | exact hC0 (by omega) | exact hC1 (by omega) | exact hC2 (by omega) | exact hD0 (by omega) | exact hDa (by omega) | exact hDb (by omega) | exact hDc (by omega) | exact hEa (by omega) | exact hEb (by omega) | exact hEc (by omega) | exact hFa (by omega) | exact hFb (by omega) | exact hFc (by omega) | omega

set_option maxHeartbeats 4000000 in
theorem stepA (j q l z : ℕ) (hc : 0 < j ∧ 0 < l) : Rc z (j, q, l, z) := by
  refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h1
      exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h3
          refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro h; omega
          · intro h; omega
          · intro h4
            exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        exact Rc.good _ (gd_P9 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h1
      rcases (show ((((j)) - 1) = 0 ∧ (((z)) + 1 - ((z))) = 1 ∧ 4 ≤ (((z)) + 1) ∧ (((z)) - 2) + 3 = (((z)) + 1)) ∨ ((((z)) - 2) < z) from by omega) with hg | hg
      · exact Rc.good _ (gd_P5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  · intro h0
    exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h0
    rcases (show (1 ≤ ((j)) ∧ 1 ≤ ((q) + (l)) ∧ ((q) + (l)) = ((z) - 2 * ((q) + (l)))) ∨ (((j)) = 1 ∧ ((q) + (l)) = 3 ∧ ((z) - 2 * ((q) + (l))) = ((q) + (l)) + 3) ∨ (((z) - 2 * ((q) + (l))) < z) from by omega) with hg | hg | hg
    · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P3 _ _ _ _ _ (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega

set_option maxHeartbeats 4000000 in
theorem stepB (j q l z : ℕ) (hc : 0 < j ∧ l = 0 ∧ 0 < q) : Rc z (j, q, l, z) := by
  refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h2
        exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h3
          refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h4
            exact Rc.good _ (gd_P6 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h3
          exact Rc.good _ (gd_P6 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h2
        rcases (show (1 ≤ ((1)) ∧ 1 ≤ (((2) - 1) + ((1) + ((q) - 1) - 1 - (2)) - ((2) + 2)) ∧ (((2) + 2)) = (((2) + 2))) ∨ (((1)) = 1 ∧ (((2) - 1) + ((1) + ((q) - 1) - 1 - (2)) - ((2) + 2)) = 0 ∧ (((2) + 2)) = (((2) + 2)) ∧ 3 ≤ (((2) + 2))) from by omega) with hg | hg
        · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · exact Rc.good _ (gd_P4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        exact Rc.good _ (gd_P7 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; omega
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      exact Rc.good _ (gd_P11 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h1
      exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h2
        exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h; omega
        · intro h; omega
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h2
        rcases (show (1 ≤ ((1)) ∧ 1 ≤ (((1) - 1) + ((2) + ((q) - 1) - 1 - (1)) - ((1) + 2)) ∧ (((1) + 2)) = (((1) + 2))) ∨ (((1)) = 1 ∧ (((1) - 1) + ((2) + ((q) - 1) - 1 - (1)) - ((1) + 2)) = 0 ∧ (((1) + 2)) = (((1) + 2)) ∧ 3 ≤ (((1) + 2))) from by omega) with hg | hg
        · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · exact Rc.good _ (gd_P4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h2
        exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      exact Rc.good _ (gd_P9 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  · intro h0
    rcases (show (((j) - 1) = 0 ∧ ((q) + 1 - (z)) = 1 ∧ 4 ≤ ((z) + 1) ∧ ((z) - 2) + 3 = ((z) + 1)) ∨ (((z) - 2) < z) from by omega) with hg | hg
    · exact Rc.good _ (gd_P5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h0
    exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h0
    rcases (show (1 ≤ ((j) - 1) ∧ 1 ≤ ((q) - 1) ∧ ((q) + 2) = ((z) - 2 * (q))) ∨ (((j) - 1) = 0 ∧ ((q) - 1) = 0 ∧ 1 ≤ ((q) + 2) ∧ ((z) - 2 * (q)) = ((q) + 2)) ∨ (((j) - 1) = 1 ∧ ((q) - 1) = 3 ∧ ((z) - 2 * (q)) = ((q) + 2) + 3) ∨ (((j) - 1) = 1 ∧ ((q) - 1) = 0 ∧ ((z) - 2 * (q)) = ((q) + 2) ∧ 3 ≤ ((q) + 2)) ∨ (((j) - 1) = 0 ∧ ((q) - 1) = 1 ∧ 4 ≤ ((q) + 2) ∧ ((z) - 2 * (q)) + 3 = ((q) + 2)) ∨ (((j) - 1) = 0 ∧ ((q) + 2) = 3 ∧ ((q) - 1) = 0 ∧ ((z) - 2 * (q)) = 2) ∨ (((z) - 2 * (q)) < z) from by omega) with hg | hg | hg | hg | hg | hg | hg
    · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P2 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P3 _ _ _ _ _ (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P7 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega

set_option maxHeartbeats 4000000 in
theorem stepC (j q l z : ℕ) (hc : 0 < j ∧ l = 0 ∧ q = 0) : Rc z (j, q, l, z) := by
  refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h0
    rcases (show (1 ≤ ((j) - 1) ∧ 1 ≤ (1) ∧ (0) = (0)) ∨ (((j) - 1) = 0 ∧ (0) = 0 ∧ (1) = 1 ∧ (0) = 0) from by omega) with hg | hg
    · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P14 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h3
          refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · intro h; omega
          · intro h; omega
          · intro h4
            exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
          · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        exact Rc.good _ (gd_P9 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      exact Rc.good _ (gd_P2 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  · intro h0
    rcases (show (1 ≤ ((j) - 1) ∧ 1 ≤ (1) ∧ (1) = ((z) - 2)) ∨ (((j) - 1) = 0 ∧ (1) = 1 ∧ (1) = 1 ∧ ((z) - 2) = 0) ∨ (((j) - 1) = 0 ∧ (1) = 1 ∧ (1) = 1 ∧ ((z) - 2) = 1) ∨ (((z) - 2) < z) from by omega) with hg | hg | hg | hg
    · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P11 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P9 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega

set_option maxHeartbeats 4000000 in
theorem stepD (j q l z : ℕ) (hc : j = 0 ∧ 0 < q ∧ 0 < l) : Rc z (j, q, l, z) := by
  refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h2
        rcases (show (1 ≤ ((1)) ∧ 1 ≤ (((2) - 1) + ((1) + ((q) + (l) - 2) - 1 - (2)) - ((2) + 2)) ∧ (((2) + 2)) = (((2) + 2))) ∨ (((1)) = 1 ∧ (((2) - 1) + ((1) + ((q) + (l) - 2) - 1 - (2)) - ((2) + 2)) = 0 ∧ (((2) + 2)) = (((2) + 2)) ∧ 3 ≤ (((2) + 2))) from by omega) with hg | hg
        · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · exact Rc.good _ (gd_P4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        exact Rc.good _ (gd_P7 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; omega
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      exact Rc.good _ (gd_P11 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h1
      rcases (show (1 ≤ ((1)) ∧ 1 ≤ (((z) - 1) + ((q) + (l) - 1 - (z)) - ((z) + 2)) ∧ (((z) + 2)) = (((z) + 2))) ∨ (((1)) = 1 ∧ (((z) - 1) + ((q) + (l) - 1 - (z)) - ((z) + 2)) = 0 ∧ (((z) + 2)) = (((z) + 2)) ∧ 3 ≤ (((z) + 2))) from by omega) with hg | hg
      · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_P4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h2
        exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h1
      exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
    · intro h1
      rcases (show (((1) - 1) = 0 ∧ (((z) - 1) - 1) = 1 ∧ 4 ≤ (((z) - 1) + 2) ∧ (((z) + 2) - 2 * ((z) - 1)) + 3 = (((z) - 1) + 2)) ∨ (((1) - 1) = 0 ∧ (((z) - 1) + 2) = 3 ∧ (((z) - 1) - 1) = 0 ∧ (((z) + 2) - 2 * ((z) - 1)) = 2) from by omega) with hg | hg
      · exact Rc.good _ (gd_P5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_P7 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h1
      exact Rc.good _ (gd_P9 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h1
      exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · intro h1
      exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  · intro h0
    rcases (show (1 ≤ (1) ∧ 1 ≤ ((q) + (l) + 1) ∧ ((q) + (l) - 2) = ((z) - 2 * ((q) + (l)))) ∨ ((1) = 1 ∧ ((q) + (l) + 1) = 3 ∧ ((z) - 2 * ((q) + (l))) = ((q) + (l) - 2) + 3) ∨ (((z) - 2 * ((q) + (l))) < z) from by omega) with hg | hg | hg
    · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_P3 _ _ _ _ _ (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega

set_option maxHeartbeats 4000000 in
theorem stepE (j q l z : ℕ) (hc : j = 0 ∧ 0 < q ∧ l = 0) : Rc z (j, q, l, z) := by
  refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h2
        rcases (show (1 ≤ ((1)) ∧ 1 ≤ ((((z)) - 1) + (((z)) + ((q) - (z)) - 1 - ((z))) - (((z)) + 2)) ∧ ((((z)) + 2)) = ((((z)) + 2))) ∨ (((1)) = 1 ∧ ((((z)) - 1) + (((z)) + ((q) - (z)) - 1 - ((z))) - (((z)) + 2)) = 0 ∧ ((((z)) + 2)) = ((((z)) + 2)) ∧ 3 ≤ ((((z)) + 2))) from by omega) with hg | hg
        · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · exact Rc.good _ (gd_P4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h2
        refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro h3
          exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
        · intro h; omega
      · intro h2
        exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
      · intro h2
        rcases (show (((1) - 1) = 0 ∧ ((((z)) - 1) - 1) = 1 ∧ 4 ≤ ((((z)) - 1) + 2) ∧ ((((z)) + 2) - 2 * (((z)) - 1)) + 3 = ((((z)) - 1) + 2)) ∨ (((1) - 1) = 0 ∧ ((((z)) - 1) + 2) = 3 ∧ ((((z)) - 1) - 1) = 0 ∧ ((((z)) + 2) - 2 * (((z)) - 1)) = 2) from by omega) with hg | hg
        · exact Rc.good _ (gd_P5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
        · exact Rc.good _ (gd_P7 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h2
        exact Rc.good _ (gd_P9 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      exact Rc.good _ (gd_P2 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h1
      rcases (show (1 ≤ (1) ∧ 1 ≤ (((q) - (z)) - ((z)) - 1) ∧ (((z))) = (((z)))) ∨ ((1) = 1 ∧ (((z))) = 0 ∧ (((q) - (z)) - ((z)) - 1) = 0 ∧ (((z))) = 0) from by omega) with hg | hg
      · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_P13 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
  · intro h0
    rcases (show ((0) = 0 ∧ ((q)) = 1 ∧ ((z) - (q)) = 1 ∧ (2 * (q) - (z)) = 0) ∨ ((2 * (q) - (z)) < z) from by omega) with hg | hg
    · exact Rc.good _ (gd_P11 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h0
    rcases (show ((0) = 0 ∧ ((q)) = 1 ∧ ((q)) = 1 ∧ ((z) - 2 * (q)) = 1) ∨ (((z) - 2 * (q)) < z) from by omega) with hg | hg
    · exact Rc.good _ (gd_P9 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h; omega
  · intro h; omega
  · intro h; omega

set_option maxHeartbeats 4000000 in
theorem stepF (j q l z : ℕ) (hc : j = 0 ∧ q = 0 ∧ 0 < l) : Rc z (j, q, l, z) := by
  refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h; omega
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h1
      exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h2
        exact Rc.good _ (gd_P9 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
      · intro h; omega
    · intro h1
      rcases (show (((1) - 1) = 0 ∧ (((z)) + 1 - ((z))) = 1 ∧ 4 ≤ (((z)) + 1) ∧ (((z)) - 2) + 3 = (((z)) + 1)) ∨ ((((z)) - 2) < z) from by omega) with hg | hg
      · exact Rc.good _ (gd_P5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
    · intro h; omega
    · intro h; omega
    · intro h1
      exact Rc.good _ (gd_P14 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
  · intro h0
    exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
  · intro h0
    refine Rc_split _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro h1
      rcases (show (1 ≤ ((1)) ∧ 1 ≤ (((l) - 1) + ((l) - 1) - ((z) + 2 - 2 * (l))) ∧ (((z) + 2 - 2 * (l))) = (((z) + 2 - 2 * (l)))) ∨ (((1)) = 1 ∧ (((l) - 1) + ((l) - 1) - ((z) + 2 - 2 * (l))) = 0 ∧ (((z) + 2 - 2 * (l))) = (((z) + 2 - 2 * (l))) ∧ 3 ≤ (((z) + 2 - 2 * (l)))) ∨ ((((z) + 2 - 2 * (l))) < z) from by omega) with hg | hg | hg
      · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_P4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
    · intro h1
      exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
    · intro h1
      rcases (show (1 ≤ ((1)) ∧ 1 ≤ (((l) - 1) + ((l) - 1)) ∧ (((l) - 1) + ((l) - 1)) = (((z) + 2 - 2 * (l)) - 2 * (((l) - 1) + ((l) - 1)))) ∨ ((((z) + 2 - 2 * (l)) - 2 * (((l) - 1) + ((l) - 1))) < z) from by omega) with hg | hg
      · exact Rc.good _ (gd_P1 _ _ _ _ _ (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h1
      exact Rc.good _ (gd_P2 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    · intro h1
      rcases (show (((1) - 1) = 0 ∧ (1) = 1 ∧ (1) = 1 ∧ (((z) + 2 - 2 * (l)) - 2) = 0) ∨ (((1) - 1) = 0 ∧ (1) = 1 ∧ (1) = 1 ∧ (((z) + 2 - 2 * (l)) - 2) = 1) ∨ ((((z) + 2 - 2 * (l)) - 2) < z) from by omega) with hg | hg | hg
      · exact Rc.good _ (gd_P11 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_P9 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      · exact Rc.good _ (gd_Z _ _ _ _ _ (by omega))
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega
    · intro h; omega


/-! ### Every orbit reaches a periodic or dead state -/

theorem step_all (j q l z : ℕ) : Rc z (j, q, l, z) := by
  by_cases hd : j + q + l = 0
  · exact Rc.good _ (Or.inr (Or.inl hd))
  by_cases hj : 0 < j
  · by_cases hl : 0 < l
    · exact stepA j q l z ⟨hj, hl⟩
    · by_cases hq : 0 < q
      · exact stepB j q l z ⟨hj, by omega, hq⟩
      · exact stepC j q l z ⟨hj, by omega, by omega⟩
  · by_cases hq : 0 < q
    · by_cases hl : 0 < l
      · exact stepD j q l z ⟨by omega, hq, hl⟩
      · exact stepE j q l z ⟨by omega, hq, by omega⟩
    · exact stepF j q l z ⟨by omega, by omega, by omega⟩

/-- Dead states: no digit pair with a nonzero difference. -/
def Dead : ℕ × ℕ × ℕ × ℕ → Prop
  | (j, q, l, _) => j + q + l = 0

theorem Rc_iter (z0 : ℕ) (s : ℕ × ℕ × ℕ × ℕ) (h : Rc z0 s) : ∃ i, Good z0 (G^[i] s) := by
  induction h with
  | good s hs => exact ⟨0, hs⟩
  | step s _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i + 1, by rwa [Function.iterate_succ_apply]⟩

theorem reach : ∀ (z j q l : ℕ), ∃ i, Per (G^[i] (j, q, l, z)) ∨ Dead (G^[i] (j, q, l, z)) := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    intro j q l
    obtain ⟨i, hi⟩ := Rc_iter z _ (step_all j q l z)
    rcases hs : G^[i] (j, q, l, z) with ⟨j', q', l', z'⟩
    rw [hs] at hi
    rcases hi with hP | hD | hz
    · exact ⟨i, by rw [hs]; exact Or.inl hP⟩
    · exact ⟨i, by rw [hs]; exact Or.inr hD⟩
    · obtain ⟨i', hi'⟩ := ih z' hz j' q' l'
      exact ⟨i' + i, by rw [Function.iterate_add_apply, hs]; exact hi'⟩

/-! ### The map on the periodic states -/

theorem G_fixA (j l z : ℕ) (hj : 1 ≤ j) (hl : 1 ≤ l) : G (j, z, l, z) = (j, z, l, z) := by
  simp only [G]
  split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega)

theorem G_fixT (q : ℕ) (hq : 1 ≤ q) : G (0, q, 0, q) = (0, q, 0, q) := by
  simp only [G]
  split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega)

theorem G_c1 (q : ℕ) : G (1, q, 3, q + 3) = (1, q + 3, 0, q + 3) := by
  simp only [G]
  split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega)

theorem G_c2 (q : ℕ) (hq : 3 ≤ q) : G (1, q, 0, q) = (0, q + 1, 1, q - 2) := by
  simp only [G]
  split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega)

theorem G_c3 (q : ℕ) (hq : 4 ≤ q) : G (0, q, 1, q - 3) = (1, q - 4, 3, q - 1) := by
  simp only [G]
  split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega)

theorem G_dead (j q l z : ℕ) (h : j + q + l = 0) : G (j, q, l, z) = (j, q, l, z) := by
  simp only [G]
  split_ifs <;> first | omega | rfl

theorem Per_G (s : ℕ × ℕ × ℕ × ℕ) (h : Per s) : Per (G s) := by
  obtain ⟨j, q, l, z⟩ := s
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · subst h3; rw [G_fixA _ _ _ h1 h2]; exact gd_P1' _ _ _ _ h1 h2 rfl
  · subst h1 h2 h4; rw [G_fixT _ h3]; exact gd_P2' _ _ _ _ rfl rfl h3 rfl
  · subst h1 h2 h3; rw [G_c1]; exact gd_P4' _ _ _ _ rfl rfl rfl (by omega)
  · subst h1 h2 h3; rw [G_c2 _ h4]; exact gd_P5' _ _ _ _ rfl rfl (by omega) (by omega)
  · subst h1 h2
    have hz : z = q - 3 := by omega
    subst hz
    rw [G_c3 q h3]; exact gd_P3' _ _ _ _ rfl rfl (by omega)
  · subst h1 h2 h3 h4; exact gd_P7' _ _ _ _ rfl rfl rfl rfl
  · subst h1 h2 h3 h4; exact gd_P8' _ _ _ _ rfl rfl rfl rfl
  · subst h1 h2 h3 h4; exact gd_P6' _ _ _ _ rfl rfl rfl rfl
  · subst h1 h2 h3 h4; exact gd_P10' _ _ _ _ rfl rfl rfl rfl
  · subst h1 h2 h3 h4; exact gd_P9' _ _ _ _ rfl rfl rfl rfl
  · subst h1 h2 h3 h4; exact gd_P12' _ _ _ _ rfl rfl rfl rfl
  · subst h1 h2 h3 h4; exact gd_P11' _ _ _ _ rfl rfl rfl rfl
  · subst h1 h2 h3 h4; exact gd_P14' _ _ _ _ rfl rfl rfl rfl
  · subst h1 h2 h3 h4; exact gd_P13' _ _ _ _ rfl rfl rfl rfl

theorem Fin_G (s : ℕ × ℕ × ℕ × ℕ) (h : Per s ∨ Dead s) : Per (G s) ∨ Dead (G s) := by
  rcases h with h | h
  · exact Or.inl (Per_G s h)
  · obtain ⟨j, q, l, z⟩ := s
    rw [G_dead j q l z h]; exact Or.inr h

theorem Fin_iter (s : ℕ × ℕ × ℕ × ℕ) (h : Per s ∨ Dead s) (i : ℕ) :
    Per (G^[i] s) ∨ Dead (G^[i] s) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact Fin_G _ ih

theorem periodic_fin (s : ℕ × ℕ × ℕ × ℕ) (k : ℕ) (h : G^[k] s = s) (hk : 0 < k) :
    Per s ∨ Dead s := by
  obtain ⟨j, q, l, z⟩ := s
  obtain ⟨i, hi⟩ := reach z j q l
  have hm : ∀ m, G^[k * m] (j, q, l, z) = (j, q, l, z) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  have h1 : i ≤ k * i := Nat.le_mul_of_pos_left i hk
  have h2 := Fin_iter _ hi (k * i - i)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel h1, hm i] at h2
  exact h2

/-! ### Digit lists written in blocks -/

/-- The digit list (least significant first) made of blocks (length, digit). -/
def fl : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (m, d) :: r => List.replicate m d ++ fl r

/-- Three times the base-4 value of a block list. -/
def E4 : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (m, d) :: r => (d : ℤ) * (4 ^ m - 1) + 4 ^ m * E4 r

def tot : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: r => m + tot r

def cntb (a : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, d) :: r => (if d = a then m else 0) + cntb a r

theorem three_rep (m d : ℕ) :
    (3 : ℤ) * (Nat.ofDigits 4 (List.replicate m d) : ℕ) = d * (4 ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [pow_succ]
    linear_combination 4 * ih

theorem three_fl (bs : List (ℕ × ℕ)) : (3 : ℤ) * (Nat.ofDigits 4 (fl bs) : ℕ) = E4 bs := by
  induction bs with
  | nil => simp [fl, E4]
  | cons b r ih =>
    obtain ⟨m, d⟩ := b
    simp only [fl, E4, Nat.ofDigits_append, List.length_replicate]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linear_combination three_rep m d + 4 ^ m * ih

theorem length_fl (bs : List (ℕ × ℕ)) : (fl bs).length = tot bs := by
  induction bs with
  | nil => rfl
  | cons b r ih => obtain ⟨m, d⟩ := b; simp [fl, tot, ih]

theorem count_fl (a : ℕ) (bs : List (ℕ × ℕ)) : (fl bs).count a = cntb a bs := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
    obtain ⟨m, d⟩ := b
    simp only [fl, cntb, List.count_append, List.count_replicate, ih, beq_iff_eq]

theorem fl_lt (bs : List (ℕ × ℕ)) (h : ∀ d ∈ bs.map Prod.snd, d < 4) : ∀ x ∈ fl bs, x < 4 := by
  induction bs with
  | nil => intro x hx; simp [fl] at hx
  | cons b r ih =>
    obtain ⟨m, d⟩ := b
    intro x hx
    simp only [fl, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · exact h x (by simp)
    · exact ih (fun d hd => h d (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hd)) x hx

/-- The blocks of the image of a state under the Kaprekar map. -/
def Rb : ℕ × ℕ × ℕ × ℕ → List (ℕ × ℕ)
  | (j, q, l, z) =>
    if 0 < j ∧ 0 < l then
      [(1, 1), (j - 1, 0), (q, 1), (l, 2), (z, 3), (1, 0), (l - 1, 1), (q, 2), (j, 3)]
    else if 0 < j ∧ 0 < q then [(1, 1), (j - 1, 0), (q, 1), (z, 3), (1, 1), (q - 1, 2), (j, 3)]
    else if 0 < j then [(1, 1), (j - 1, 0), (z, 3), (1, 2), (j - 1, 3)]
    else if 0 < q ∧ 0 < l then [(1, 2), (q - 1, 1), (l, 2), (z, 3), (1, 0), (l - 1, 1), (q, 2)]
    else if 0 < q then [(1, 2), (q - 1, 1), (z, 3), (1, 1), (q - 1, 2)]
    else if 0 < l then [(1, 3), (l - 1, 2), (z, 3), (1, 0), (l - 1, 1)]
    else [(z, 0)]

/-- The number of digits of a state. -/
def Nd : ℕ × ℕ × ℕ × ℕ → ℕ
  | (j, q, l, z) => 2 * (j + q + l) + z

theorem tot_Rb (s : ℕ × ℕ × ℕ × ℕ) : tot (Rb s) = Nd s := by
  obtain ⟨j, q, l, z⟩ := s
  simp only [Rb, Nd]
  split_ifs <;> simp only [tot] <;> omega

theorem Rb_lt (s : ℕ × ℕ × ℕ × ℕ) : ∀ d ∈ (Rb s).map Prod.snd, d < 4 := by
  obtain ⟨j, q, l, z⟩ := s
  simp only [Rb]
  split_ifs <;> (intro d hd; simp only [List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hd; omega)

theorem E_Rb (j q l z : ℕ) :
    E4 (Rb (j, q, l, z)) = 3 * 4 ^ (2 * (j + q + l) + z) + 3 -
      (4 ^ j + 4 ^ (j + q) + 4 ^ (j + q + l) + 4 ^ (j + q + l + z) + 4 ^ (j + q + l + z + l) +
        4 ^ (j + q + l + z + l + q)) := by
  simp only [Rb]
  split_ifs with h1 h2 h3 h4 h5 h6
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    simp only [E4, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    have hl : l = 0 := by omega
    subst hl
    simp only [E4, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have hl : l = 0 := by omega
    have hq : q = 0 := by omega
    subst hl hq
    simp only [E4, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    push_cast
    ring
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    have hj : j = 0 := by omega
    subst hj
    simp only [E4, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    push_cast
    ring
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    have hj : j = 0 := by omega
    have hl : l = 0 := by omega
    subst hj hl
    simp only [E4, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    push_cast
    ring
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    have hj : j = 0 := by omega
    have hq : q = 0 := by omega
    subst hj hq
    simp only [E4, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    push_cast
    ring
  · have hj : j = 0 := by omega
    have hq : q = 0 := by omega
    have hl : l = 0 := by omega
    subst hj hq hl
    simp only [E4]
    push_cast
    ring

/-- The state of a digit string with digit counts (c0, c1, c2, c3). -/
def st : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (c0, c1, c2, c3) =>
    (min (min c0 (c1 + c2 + c3)) (min (min c3 (c0 + c1 + c2)) (min (c0 + c1) (c2 + c3))),
     min c0 (c1 + c2 + c3) + min c3 (c0 + c1 + c2) + min (c0 + c1) (c2 + c3) -
       min (min c0 (c1 + c2 + c3)) (min (min c3 (c0 + c1 + c2)) (min (c0 + c1) (c2 + c3))) -
       max (min c0 (c1 + c2 + c3)) (max (min c3 (c0 + c1 + c2)) (min (c0 + c1) (c2 + c3))) -
       min (min c0 (c1 + c2 + c3)) (min (min c3 (c0 + c1 + c2)) (min (c0 + c1) (c2 + c3))),
     max (min c0 (c1 + c2 + c3)) (max (min c3 (c0 + c1 + c2)) (min (c0 + c1) (c2 + c3))) -
       (min c0 (c1 + c2 + c3) + min c3 (c0 + c1 + c2) + min (c0 + c1) (c2 + c3) -
       min (min c0 (c1 + c2 + c3)) (min (min c3 (c0 + c1 + c2)) (min (c0 + c1) (c2 + c3))) -
       max (min c0 (c1 + c2 + c3)) (max (min c3 (c0 + c1 + c2)) (min (c0 + c1) (c2 + c3)))),
     c0 + c1 + c2 + c3 -
       2 * max (min c0 (c1 + c2 + c3)) (max (min c3 (c0 + c1 + c2)) (min (c0 + c1) (c2 + c3))))

/-- The digit counts of the image of a state. -/
def cv (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (cntb 0 (Rb s), cntb 1 (Rb s), cntb 2 (Rb s), cntb 3 (Rb s))

set_option maxHeartbeats 4000000 in
theorem st_cv (s : ℕ × ℕ × ℕ × ℕ) : st (cv s) = G s := by
  obtain ⟨j, q, l, z⟩ := s
  simp only [cv, Rb, G]
  split_ifs <;>
    (simp only [cntb, st, Nat.reduceEqDiff, ↓reduceIte, Prod.mk.injEq, OfNat.ofNat_ne_zero,
       OfNat.zero_ne_ofNat, zero_ne_one, one_ne_zero, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat]
     refine ⟨?_, ?_, ?_, ?_⟩ <;> omega)

/-! ### The Kaprekar map on digit lists -/

theorem digs_succ (n d m : ℕ) (hd : d < 4) : digs (n + 1) (d + 4 * m) = d :: digs n m := by
  unfold digs
  rw [List.ofFn_succ]
  congr 1
  · simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
  · congr 1; funext i
    simp only [Fin.val_succ]
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    congr 2; omega

theorem digs_ofDigits (L : List ℕ) (h : ∀ x ∈ L, x < 4) :
    digs L.length (Nat.ofDigits 4 L) = L := by
  induction L with
  | nil => simp [digs]
  | cons d r ih =>
    rw [List.length_cons, Nat.ofDigits_cons, digs_succ _ _ _ (h d (by simp)),
      ih (fun x hx => h x (by simp [hx]))]

theorem digs_lt (n x : ℕ) : ∀ d ∈ digs n x, d < 4 := by
  intro d hd
  simp only [digs, List.mem_ofFn] at hd
  obtain ⟨i, rfl⟩ := hd
  exact Nat.mod_lt _ (by norm_num)

theorem digs_len (n x : ℕ) : (digs n x).length = n := by simp [digs]

theorem count_ge (L : List ℕ) (h : ∀ x ∈ L, x < 4) (a : ℕ) (ha : 4 ≤ a) : L.count a = 0 :=
  List.count_eq_zero.mpr (fun hm => by have := h a hm; omega)

theorem perm_blocks (L : List ℕ) (h : ∀ x ∈ L, x < 4) (bs : List (ℕ × ℕ))
    (hb : ∀ d ∈ bs.map Prod.snd, d < 4) (hc : ∀ a < 4, cntb a bs = L.count a) :
    (fl bs).Perm L := by
  rw [List.perm_iff_count]
  intro a
  rcases lt_or_ge a 4 with ha | ha
  · rw [count_fl, hc a ha]
  · rw [count_ge L h a ha, count_ge _ (fl_lt bs hb) a ha]

theorem asc_eq (L : List ℕ) (h : ∀ x ∈ L, x < 4) :
    L.mergeSort (fun a b => decide (a ≤ b)) =
      fl [(L.count 0, 0), (L.count 1, 1), (L.count 2, 2), (L.count 3, 3)] := by
  have hp : (fl [(L.count 0, 0), (L.count 1, 1), (L.count 2, 2), (L.count 3, 3)]).Perm L := by
    apply perm_blocks L h
    · intro d hd; simp at hd; omega
    · intro a ha; interval_cases a <;> simp [cntb]
  refine List.Perm.eq_of_pairwise (le := fun a b => a ≤ b) ?_ ?_ ?_ ((List.mergeSort_perm _ _).trans hp.symm)
  · intro a b _ _ h1 h2; omega
  · have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
    simpa using this
  · simp [fl, List.pairwise_append]
    omega

theorem desc_eq (L : List ℕ) (h : ∀ x ∈ L, x < 4) :
    L.mergeSort (fun a b => decide (b ≤ a)) =
      fl [(L.count 3, 3), (L.count 2, 2), (L.count 1, 1), (L.count 0, 0)] := by
  have hp : (fl [(L.count 3, 3), (L.count 2, 2), (L.count 1, 1), (L.count 0, 0)]).Perm L := by
    apply perm_blocks L h
    · intro d hd; simp at hd; omega
    · intro a ha; interval_cases a <;> simp [cntb]
  refine List.Perm.eq_of_pairwise (le := fun a b => b ≤ a) ?_ ?_ ?_ ((List.mergeSort_perm _ _).trans hp.symm)
  · intro a b _ _ h1 h2; omega
  · have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
    simpa using this
  · simp [fl, List.pairwise_append]
    constructor <;> (intros; omega)

theorem six (g : ℕ → ℤ) (n f1 f2 f3 m M e1 e2 e3 e4 e5 e6 : ℕ) (hm : min f2 f3 = m)
    (hM : max f2 f3 = M) (h1 : e1 = min f1 m)
    (h3 : e3 = max f1 M) (h2 : e1 + e2 + e3 = f1 + f2 + f3) (h4 : e4 = n - e3)
    (h5 : e5 = n - e2) (h6 : e6 = n - e1) :
    g e1 + g e2 + g e3 + g e4 + g e5 + g e6 =
      g f1 + g f2 + g f3 + g (n - f1) + g (n - f2) + g (n - f3) := by
  subst h4 h5 h6
  rcases le_total f1 f2 with a | a <;> rcases le_total f2 f3 with b | b <;>
    rcases le_total f1 f3 with c | c
  · obtain ⟨rfl, rfl, rfl⟩ : e1 = f1 ∧ e2 = f2 ∧ e3 = f3 := by omega
    ring
  · obtain ⟨rfl, rfl, rfl⟩ : e1 = f1 ∧ e2 = f2 ∧ e3 = f3 := by omega
    ring
  · obtain ⟨rfl, rfl, rfl⟩ : e1 = f1 ∧ e2 = f3 ∧ e3 = f2 := by omega
    ring
  · obtain ⟨rfl, rfl, rfl⟩ : e1 = f3 ∧ e2 = f1 ∧ e3 = f2 := by omega
    ring
  · obtain ⟨rfl, rfl, rfl⟩ : e1 = f2 ∧ e2 = f1 ∧ e3 = f3 := by omega
    ring
  · obtain ⟨rfl, rfl, rfl⟩ : e1 = f2 ∧ e2 = f3 ∧ e3 = f1 := by omega
    ring
  · obtain ⟨rfl, rfl, rfl⟩ : e1 = f1 ∧ e2 = f2 ∧ e3 = f3 := by omega
    ring
  · obtain ⟨rfl, rfl, rfl⟩ : e1 = f3 ∧ e2 = f2 ∧ e3 = f1 := by omega
    ring

theorem pair (g : ℕ → ℤ) (a b n f : ℕ) (hn : a + b = n) (hf : f = min a b) :
    g f + g (n - f) = g a + g b := by
  rcases le_total a b with h | h
  · obtain rfl : f = a := by omega
    rw [show n - f = b by omega]
  · obtain rfl : f = b := by omega
    rw [show n - f = a by omega]; ring

theorem key (c0 c1 c2 c3 : ℕ) :
    E4 [(c0, 0), (c1, 1), (c2, 2), (c3, 3)] - E4 [(c3, 3), (c2, 2), (c1, 1), (c0, 0)] =
      E4 (Rb (st (c0, c1, c2, c3))) := by
  rcases hs : st (c0, c1, c2, c3) with ⟨j, q, l, z⟩
  simp only [st, Prod.mk.injEq] at hs
  obtain ⟨hj, hq, hl, hz⟩ := hs
  obtain ⟨f1, hf1⟩ : ∃ f, f = min c0 (c1 + c2 + c3) := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f, f = min c3 (c0 + c1 + c2) := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ f, f = min (c0 + c1) (c2 + c3) := ⟨_, rfl⟩
  rw [← hf1, ← hf2, ← hf3] at hj hq hl hz
  generalize hm : min f2 f3 = m at hj hq hl hz
  generalize hM : max f2 f3 = M at hj hq hl hz
  have h3 : j + q + l = max f1 M := by omega
  have h2 : j + (j + q) + (j + q + l) = f1 + f2 + f3 := by omega
  have h4 : j + q + l + z = c0 + c1 + c2 + c3 - (j + q + l) := by omega
  have h5 : j + q + l + z + l = c0 + c1 + c2 + c3 - (j + q) := by omega
  have h6 : j + q + l + z + l + q = c0 + c1 + c2 + c3 - j := by omega
  have s := six (fun e => (4 : ℤ) ^ e) (c0 + c1 + c2 + c3) f1 f2 f3 m M j (j + q) (j + q + l)
    (j + q + l + z) (j + q + l + z + l) (j + q + l + z + l + q) hm hM hj.symm h3 h2 h4 h5 h6
  have p1 := pair (fun e => (4 : ℤ) ^ e) c0 (c1 + c2 + c3) (c0 + c1 + c2 + c3) f1 (by omega) hf1
  have p2 := pair (fun e => (4 : ℤ) ^ e) c3 (c0 + c1 + c2) (c0 + c1 + c2 + c3) f2 (by omega) hf2
  have p3 := pair (fun e => (4 : ℤ) ^ e) (c0 + c1) (c2 + c3) (c0 + c1 + c2 + c3) f3 (by omega) hf3
  beta_reduce at s p1 p2 p3
  rw [E_Rb, show 2 * (j + q + l) + z = c0 + c1 + c2 + c3 by omega]
  simp only [E4]
  push_cast
  linear_combination s + p1 + p2 + p3

/-- The digit counts of a list. -/
def cnt4 (L : List ℕ) : ℕ × ℕ × ℕ × ℕ := (L.count 0, L.count 1, L.count 2, L.count 3)

/-- The state of the n-digit string of x. -/
def sig (n x : ℕ) : ℕ × ℕ × ℕ × ℕ := st (cnt4 (digs n x))

/-- The value of the image of a state. -/
def V (s : ℕ × ℕ × ℕ × ℕ) : ℕ := Nat.ofDigits 4 (fl (Rb s))

theorem kap_eq (n x : ℕ) : kap n x = V (sig n x) := by
  have h := digs_lt n x
  unfold kap
  rw [asc_eq _ h, desc_eq _ h]
  have k := key ((digs n x).count 0) ((digs n x).count 1) ((digs n x).count 2) ((digs n x).count 3)
  rw [← three_fl, ← three_fl, ← three_fl] at k
  have : Nat.ofDigits 4 (fl [((digs n x).count 0, 0), ((digs n x).count 1, 1),
      ((digs n x).count 2, 2), ((digs n x).count 3, 3)]) =
      V (sig n x) + Nat.ofDigits 4 (fl [((digs n x).count 3, 3), ((digs n x).count 2, 2),
      ((digs n x).count 1, 1), ((digs n x).count 0, 0)]) := by
    have : (3 : ℤ) * (Nat.ofDigits 4 (fl [((digs n x).count 0, 0), ((digs n x).count 1, 1),
      ((digs n x).count 2, 2), ((digs n x).count 3, 3)]) : ℕ) =
      3 * ((V (sig n x) + Nat.ofDigits 4 (fl [((digs n x).count 3, 3), ((digs n x).count 2, 2),
      ((digs n x).count 1, 1), ((digs n x).count 0, 0)]) : ℕ) : ℤ) := by
      rw [Nat.cast_add]
      unfold V sig cnt4
      linarith
    exact_mod_cast mul_left_cancel₀ (by norm_num) this
  rw [this, Nat.add_sub_cancel]

theorem cntb_sum (bs : List (ℕ × ℕ)) (h : ∀ d ∈ bs.map Prod.snd, d < 4) :
    cntb 0 bs + cntb 1 bs + cntb 2 bs + cntb 3 bs = tot bs := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
    obtain ⟨m, d⟩ := b
    have hd : d < 4 := h d (by simp)
    have := ih (fun d hd => h d (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hd))
    simp only [cntb, tot]
    interval_cases d <;> simp <;> omega

theorem Nd_st (c0 c1 c2 c3 : ℕ) : Nd (st (c0, c1, c2, c3)) = c0 + c1 + c2 + c3 := by
  simp only [st, Nd]
  generalize hf1 : min c0 (c1 + c2 + c3) = f1
  generalize hf2 : min c3 (c0 + c1 + c2) = f2
  generalize hf3 : min (c0 + c1) (c2 + c3) = f3
  generalize hm : min f2 f3 = m
  generalize hM : max f2 f3 = M
  omega

theorem Nd_G (s : ℕ × ℕ × ℕ × ℕ) : Nd (G s) = Nd s := by
  rw [← st_cv, cv, Nd_st, cntb_sum _ (Rb_lt s), tot_Rb]

theorem sig_V (n : ℕ) (s : ℕ × ℕ × ℕ × ℕ) (h : Nd s = n) : sig n (V s) = G s := by
  have hl : (fl (Rb s)).length = n := by rw [length_fl, tot_Rb, h]
  have : digs n (V s) = fl (Rb s) := by
    rw [← hl]; exact digs_ofDigits _ (fl_lt _ (Rb_lt s))
  rw [sig, this, cnt4, count_fl, count_fl, count_fl, count_fl, ← st_cv, cv]

theorem kap_V (n : ℕ) (s : ℕ × ℕ × ℕ × ℕ) (h : Nd s = n) : kap n (V s) = V (G s) := by
  rw [kap_eq, sig_V n s h]

theorem kap_iter (n : ℕ) (s : ℕ × ℕ × ℕ × ℕ) (h : Nd s = n) (i : ℕ) :
    (kap n)^[i] (V s) = V (G^[i] s) ∧ Nd (G^[i] s) = n := by
  induction i with
  | zero => exact ⟨rfl, h⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, kap_V n _ ih.2, Nd_G]
    exact ⟨rfl, ih.2⟩

theorem Nd_sig (n x : ℕ) : Nd (sig n x) = n := by
  have h := digs_lt n x
  have hp : (fl [((digs n x).count 0, 0), ((digs n x).count 1, 1), ((digs n x).count 2, 2),
      ((digs n x).count 3, 3)]).Perm (digs n x) := by
    apply perm_blocks _ h
    · intro d hd; simp at hd; omega
    · intro a ha; interval_cases a <;> simp [cntb]
  have hl := hp.length_eq
  rw [length_fl, digs_len] at hl
  simp only [tot] at hl
  rw [sig, cnt4, Nd_st]; omega

/-! ### Size of the image of a state -/

theorem V_lt (s : ℕ × ℕ × ℕ × ℕ) : V s < 4 ^ Nd s := by
  have := Nat.ofDigits_lt_base_pow_length (b := 4) (l := fl (Rb s)) (by norm_num)
    (fl_lt _ (Rb_lt s))
  rwa [length_fl, tot_Rb] at this

theorem three_V (j q l z : ℕ) :
    (3 : ℤ) * (V (j, q, l, z) : ℕ) = 3 * 4 ^ (2 * (j + q + l) + z) + 3 -
      (4 ^ j + 4 ^ (j + q) + 4 ^ (j + q + l) + 4 ^ (j + q + l + z) + 4 ^ (j + q + l + z + l) +
        4 ^ (j + q + l + z + l + q)) := by
  rw [V, three_fl, E_Rb]

theorem pow4 (n e : ℕ) (h : e ≤ n) : (4 : ℤ) ^ e ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) h

theorem V_low (j q l z : ℕ) (h : 1 ≤ j + q) :
    4 ^ (2 * (j + q + l) + z - 1) ≤ V (j, q, l, z) := by
  have e := three_V j q l z
  obtain ⟨n, hn⟩ : ∃ n, 2 * (j + q + l) + z = n + 1 := ⟨2 * (j + q + l) + z - 1, by omega⟩
  rw [hn] at e ⊢
  rw [Nat.add_sub_cancel]
  have h1 := pow4 n j (by omega)
  have h2 := pow4 n (j + q) (by omega)
  have h3 := pow4 n (j + q + l) (by omega)
  have h4 := pow4 n (j + q + l + z) (by omega)
  have h5 := pow4 n (j + q + l + z + l) (by omega)
  have h6 := pow4 (n + 1) (j + q + l + z + l + q) (by omega)
  have p1 : (4 : ℤ) ^ (n + 1) = 4 * 4 ^ n := by ring
  rw [p1] at h6 e
  have : (4 : ℤ) ^ n ≤ (V (j, q, l, z) : ℕ) := by linarith
  exact_mod_cast this

theorem nd_of_bounds (y n : ℕ) (hn : 1 ≤ n) (h1 : 4 ^ (n - 1) ≤ y) (h2 : y < 4 ^ n) :
    nDigits y = n := by
  have a := (Nat.digits_length_le_iff (b := 4) (k := n) (by norm_num) y).mpr h2
  have b := (Nat.lt_digits_length_iff (b := 4) (k := n - 1) (by norm_num) y).mpr h1
  unfold nDigits
  omega

theorem nd_V (j q l z : ℕ) (h : 1 ≤ j + q) :
    nDigits (V (j, q, l, z)) = 2 * (j + q + l) + z :=
  nd_of_bounds _ _ (by omega) (V_low j q l z h) (V_lt (j, q, l, z))

theorem low_of_nd (y n : ℕ) (hn : 2 ≤ n) (h : nDigits y = n) : 4 ^ (n - 1) ≤ y := by
  unfold nDigits at h
  exact (Nat.lt_digits_length_iff (b := 4) (k := n - 1) (by norm_num) y).mp (by omega)

theorem V_hi (q l z : ℕ) :
    (3 : ℤ) * (V (0, q, l, z) : ℕ) + 2 ≤ 2 * 4 ^ (2 * (0 + q + l) + z) := by
  have e := three_V 0 q l z
  have h : ∀ e : ℕ, (1 : ℤ) ≤ 4 ^ e := fun e => one_le_pow₀ (by norm_num)
  have h1 := h 0
  have h2 := h (0 + q)
  have h3 := h (0 + q + l)
  have h4 := h (0 + q + l + z)
  have h5 := h (0 + q + l + z + l)
  rw [show 0 + q + l + z + l + q = 2 * (0 + q + l) + z by omega] at e
  linarith

theorem V_lo2 (j q l z : ℕ) (hj : 1 ≤ j) (hk : 2 ≤ j + q + l) :
    (36 : ℤ) * 4 ^ (2 * (j + q + l) + z - 2) + 3 ≤ 3 * (V (j, q, l, z) : ℕ) := by
  have e := three_V j q l z
  obtain ⟨n, hn⟩ : ∃ n, 2 * (j + q + l) + z = n + 2 := ⟨2 * (j + q + l) + z - 2, by omega⟩
  rw [hn] at e ⊢
  rw [Nat.add_sub_cancel]
  have h1 := pow4 n j (by omega)
  have h2 := pow4 n (j + q) (by omega)
  have h3 := pow4 n (j + q + l) (by omega)
  have h4 := pow4 n (j + q + l + z) (by omega)
  have h5 := pow4 (n + 1) (j + q + l + z + l) (by omega)
  have h6 := pow4 (n + 1) (j + q + l + z + l + q) (by omega)
  have p1 : (4 : ℤ) ^ (n + 1) = 4 * 4 ^ n := by ring
  have p2 : (4 : ℤ) ^ (n + 2) = 16 * 4 ^ n := by ring
  rw [p1] at h5 h6
  rw [p2] at e
  linarith

theorem V_cmp (q l z j' q' l' z' : ℕ) (hj : 1 ≤ j') (hk : 2 ≤ j' + q' + l')
    (hn : 2 * (0 + q + l) + z = 2 * (j' + q' + l') + z') :
    V (0, q, l, z) < V (j', q', l', z') := by
  have a := V_hi q l z
  have b := V_lo2 j' q' l' z' hj hk
  rw [hn] at a
  obtain ⟨n, hn'⟩ : ∃ n, 2 * (j' + q' + l') + z' = n + 2 :=
    ⟨2 * (j' + q' + l') + z' - 2, by omega⟩
  rw [hn'] at a b
  rw [Nat.add_sub_cancel] at b
  have p2 : (4 : ℤ) ^ (n + 2) = 16 * 4 ^ n := by ring
  rw [p2] at a
  have : (0 : ℤ) < 4 ^ n := by positivity
  have : ((V (0, q, l, z) : ℕ) : ℤ) < (V (j', q', l', z') : ℕ) := by linarith
  exact_mod_cast this

theorem V_dead (z : ℕ) : V (0, 0, 0, z) = 0 := by
  have e := three_V 0 0 0 z
  simp only [add_zero, mul_zero, zero_add, pow_zero] at e
  have : ((V (0, 0, 0, z) : ℕ) : ℤ) = 0 := by linarith
  exact_mod_cast this

/-! ### The cycles of states -/

theorem G5a (m : ℕ) : G (0, m + 4, 1, m + 1) = (1, m, 3, m + 3) := by
  simp only [G]
  split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega)

theorem G5c (m : ℕ) : G (1, m + 3, 0, m + 3) = (0, m + 4, 1, m + 1) := by
  simp only [G]
  split_ifs <;> first | omega | (simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | omega)

theorem G8a : G (0, 2, 1, 2) = (1, 1, 0, 4) := by decide
theorem G8b : G (1, 1, 0, 4) = (0, 3, 0, 2) := by decide
theorem G8c : G (0, 3, 0, 2) = (0, 2, 1, 2) := by decide
theorem G5x : G (0, 1, 1, 1) = (1, 0, 0, 3) := by decide
theorem G5y : G (1, 0, 0, 3) = (0, 1, 1, 1) := by decide
theorem G4x : G (0, 1, 0, 2) = (0, 1, 1, 0) := by decide
theorem G4y : G (0, 1, 1, 0) = (0, 1, 0, 2) := by decide
theorem G2x : G (1, 0, 0, 0) = (0, 0, 1, 0) := by decide

theorem V8a : V (0, 2, 1, 2) < V (1, 1, 0, 4) := by decide
theorem V8b : V (0, 2, 1, 2) < V (0, 3, 0, 2) := by decide
theorem V5x : V (0, 1, 1, 1) < V (1, 0, 0, 3) := by decide
theorem V4x : V (0, 1, 0, 2) < V (0, 1, 1, 0) := by decide
theorem V2x : V (0, 0, 1, 0) < V (1, 0, 0, 0) := by decide
theorem V2y : V (0, 0, 1, 0) = 3 := by decide

/-! ### The least members of the cycles -/

theorem rep_of_cycle (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) (hN : Nd t = n) (k : ℕ) (hk : 1 ≤ k)
    (hp : G^[k] t = t) (hd : ∀ i < k, nDigits (V (G^[i] t)) = n)
    (hle : ∀ i < k, V t ≤ V (G^[i] t)) : IsRep n (V t) := by
  refine ⟨hd 0 (by omega), ⟨k, hk, ?_, ?_⟩, ?_⟩
  · rw [(kap_iter n t hN k).1, hp]
  · intro j hj; rw [(kap_iter n t hN j).1]; exact hd j hj
  · intro j
    rw [(kap_iter n t hN j).1]
    have : G^[j % k] t = G^[j] t := Function.IsPeriodicPt.iterate_mod_apply hp j
    rw [← this]; exact hle _ (Nat.mod_lt _ (by omega))

/-- The states whose values are the least members of the cycles of n-digit numbers. -/
def Rep (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (j, q, l, z) => 2 * (j + q + l) + z = n ∧
    ((1 ≤ j ∧ 1 ≤ l ∧ q = z) ∨ (j = 0 ∧ l = 0 ∧ 1 ≤ q ∧ z = q) ∨
     (j = 0 ∧ l = 1 ∧ 4 ≤ q ∧ z + 3 = q) ∨ (j = 0 ∧ q = 2 ∧ l = 1 ∧ z = 2) ∨
     (j = 0 ∧ q = 1 ∧ l = 1 ∧ z = 1) ∨ (j = 0 ∧ q = 1 ∧ l = 0 ∧ z = 2) ∨
     (j = 0 ∧ q = 0 ∧ l = 0 ∧ z = 1))

theorem isRep_of_Rep (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) (h : Rep n t) : IsRep n (V t) := by
  obtain ⟨j, q, l, z⟩ := t
  obtain ⟨hn, h⟩ := h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · subst h3
    refine rep_of_cycle n _ hn 1 le_rfl (G_fixA j l q h1 h2) ?_ ?_
    · intro i hi
      obtain rfl : i = 0 := by omega
      show nDigits (V (j, q, l, q)) = n
      rw [nd_V _ _ _ _ (by omega)]; exact hn
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact le_rfl
  · subst h1 h2
    rw [h4] at hn ⊢
    refine rep_of_cycle n _ hn 1 le_rfl (G_fixT q h3) ?_ ?_
    · intro i hi
      obtain rfl : i = 0 := by omega
      show nDigits (V (0, q, 0, q)) = n
      rw [nd_V _ _ _ _ (by omega)]; exact hn
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact le_rfl
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 4 := ⟨q - 4, by omega⟩
    obtain rfl : z = m + 1 := by omega
    subst h1 h2
    refine rep_of_cycle n _ hn 3 (by norm_num) ?_ ?_ ?_
    · show G (G (G (0, m + 4, 1, m + 1))) = _
      rw [G5a, G_c1, G5c]
    · intro i hi
      interval_cases i
      · show nDigits (V (0, m + 4, 1, m + 1)) = n
        rw [nd_V _ _ _ _ (by omega)]; exact hn
      · show nDigits (V (G (0, m + 4, 1, m + 1))) = n
        rw [G5a, nd_V _ _ _ _ (by omega)]; omega
      · show nDigits (V (G (G (0, m + 4, 1, m + 1)))) = n
        rw [G5a, G_c1, nd_V _ _ _ _ (by omega)]; omega
    · intro i hi
      interval_cases i
      · exact le_rfl
      · show V _ ≤ V (G (0, m + 4, 1, m + 1))
        rw [G5a]; exact (V_cmp _ _ _ _ _ _ _ (by omega) (by omega) (by omega)).le
      · show V _ ≤ V (G (G (0, m + 4, 1, m + 1)))
        rw [G5a, G_c1]; exact (V_cmp _ _ _ _ _ _ _ (by omega) (by omega) (by omega)).le
  · subst h1 h2 h3 h4
    refine rep_of_cycle n _ hn 3 (by norm_num) ?_ ?_ ?_
    · show G (G (G (0, 2, 1, 2))) = _
      rw [G8a, G8b, G8c]
    · intro i hi
      interval_cases i
      · show nDigits (V (0, 2, 1, 2)) = n
        rw [nd_V _ _ _ _ (by omega)]; exact hn
      · show nDigits (V (G (0, 2, 1, 2))) = n
        rw [G8a, nd_V _ _ _ _ (by omega)]; omega
      · show nDigits (V (G (G (0, 2, 1, 2)))) = n
        rw [G8a, G8b, nd_V _ _ _ _ (by omega)]; omega
    · intro i hi
      interval_cases i
      · exact le_rfl
      · show V _ ≤ V (G (0, 2, 1, 2))
        rw [G8a]; exact V8a.le
      · show V _ ≤ V (G (G (0, 2, 1, 2)))
        rw [G8a, G8b]; exact V8b.le
  · subst h1 h2 h3 h4
    refine rep_of_cycle n _ hn 2 (by norm_num) ?_ ?_ ?_
    · show G (G (0, 1, 1, 1)) = _
      rw [G5x, G5y]
    · intro i hi
      interval_cases i
      · show nDigits (V (0, 1, 1, 1)) = n
        rw [nd_V _ _ _ _ (by omega)]; exact hn
      · show nDigits (V (G (0, 1, 1, 1))) = n
        rw [G5x, nd_V _ _ _ _ (by omega)]; omega
    · intro i hi
      interval_cases i
      · exact le_rfl
      · show V _ ≤ V (G (0, 1, 1, 1))
        rw [G5x]; exact V5x.le
  · subst h1 h2 h3 h4
    refine rep_of_cycle n _ hn 2 (by norm_num) ?_ ?_ ?_
    · show G (G (0, 1, 0, 2)) = _
      rw [G4x, G4y]
    · intro i hi
      interval_cases i
      · show nDigits (V (0, 1, 0, 2)) = n
        rw [nd_V _ _ _ _ (by omega)]; exact hn
      · show nDigits (V (G (0, 1, 0, 2))) = n
        rw [G4x, nd_V _ _ _ _ (by omega)]; omega
    · intro i hi
      interval_cases i
      · exact le_rfl
      · show V _ ≤ V (G (0, 1, 0, 2))
        rw [G4x]; exact V4x.le
  · subst h1 h2 h3 h4
    refine rep_of_cycle n _ hn 1 le_rfl (G_dead 0 0 0 1 rfl) ?_ ?_
    · intro i hi
      obtain rfl : i = 0 := by omega
      show nDigits (V (0, 0, 0, 1)) = n
      rw [V_dead, ← hn]; simp [nDigits]
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact le_rfl

theorem periodic_state (n x k : ℕ) (hk : 1 ≤ k) (hp : (kap n)^[k] x = x) :
    ∃ t, Nd t = n ∧ (Per t ∨ Dead t) ∧ x = V t := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hu : Nd (sig n ((kap n)^[k'] x)) = n := Nd_sig _ _
  have hx : x = V (sig n ((kap n)^[k'] x)) := by
    rw [← kap_eq, ← Function.iterate_succ_apply' (kap n) k' x, hp]
  generalize sig n ((kap n)^[k'] x) = u at hu hx
  have h1 := kap_iter n u hu (k' + 1)
  rw [← hx, hp] at h1
  obtain ⟨h1, h2⟩ := h1
  have h3 : G (G^[k' + 1] u) = G u := by
    rw [← sig_V n (G^[k' + 1] u) h2, ← h1, ← sig_V n u hu, ← hx]
  refine ⟨G^[k' + 1] u, h2, periodic_fin _ (k' + 1) ?_ (by omega), h1⟩
  rw [Function.iterate_succ_apply G k' (G^[k' + 1] u), h3, ← Function.iterate_succ_apply G k' u]

theorem Rep_of_isRep (n x : ℕ) (h : IsRep n x) : ∃ t, Rep n t ∧ x = V t := by
  obtain ⟨hnd, ⟨k, hk, hp, -⟩, hle⟩ := h
  obtain ⟨t, hN, hper, rfl⟩ := periodic_state n x k hk hp
  have hle1 : V t ≤ V (G t) := by
    have := hle 1
    rwa [(kap_iter n t hN 1).1] at this
  have hle2 : V t ≤ V (G (G t)) := by
    have := hle 2
    rwa [(kap_iter n t hN 2).1] at this
  obtain ⟨j, q, l, z⟩ := t
  have hN' : 2 * (j + q + l) + z = n := hN
  rcases hper with hper | hper
  · simp only [Per] at hper
    rcases hper with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact ⟨_, ⟨hN', Or.inl ⟨h1, h2, h3⟩⟩, rfl⟩
    · exact ⟨_, ⟨hN', Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)⟩, rfl⟩
    · subst h1 h2 h3
      rw [G_c1, G5c] at hle2
      have := V_cmp (q + 4) 1 (q + 1) 1 q 3 (q + 3) (by omega) (by omega) (by omega)
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
      subst h1 h2 h3
      rw [G5c] at hle1
      have := V_cmp (m + 4) 1 (m + 1) 1 (m + 3) 0 (m + 3) (by omega) (by omega) (by omega)
      omega
    · exact ⟨_, ⟨hN', Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))⟩, rfl⟩
    · subst h1 h2 h3 h4
      rw [G8b, G8c] at hle2
      have := V8a
      omega
    · subst h1 h2 h3 h4
      rw [G8c] at hle1
      have := V8b
      omega
    · exact ⟨_, ⟨hN', Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))⟩, rfl⟩
    · exact ⟨_, ⟨hN', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩))))⟩, rfl⟩
    · subst h1 h2 h3 h4
      rw [G5y] at hle1
      have := V5x
      omega
    · subst h1 h2 h3 h4
      rw [G4y] at hle1
      have := V4x
      omega
    · exact ⟨_, ⟨hN', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))))⟩, rfl⟩
    · subst h1 h2 h3 h4
      rw [G2x] at hle1
      have := V2x
      omega
    · subst h1 h2 h3 h4
      have := low_of_nd _ n (by omega) hnd
      rw [V2y, ← hN'] at this
      norm_num at this
  · have hd : j + q + l = 0 := hper
    obtain rfl : j = 0 := by omega
    obtain rfl : q = 0 := by omega
    obtain rfl : l = 0 := by omega
    rw [V_dead] at hnd
    have h0 : nDigits 0 = 1 := by simp [nDigits]
    rw [h0] at hnd
    have hz : z = 1 := by omega
    exact ⟨_, ⟨hN', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hz⟩)))))⟩, rfl⟩

theorem isRep_iff (n x : ℕ) : IsRep n x ↔ ∃ t, Rep n t ∧ V t = x := by
  constructor
  · intro h
    obtain ⟨t, h1, h2⟩ := Rep_of_isRep n x h
    exact ⟨t, h1, h2.symm⟩
  · rintro ⟨t, h1, rfl⟩
    exact isRep_of_Rep n t h1

/-! ### Counting the least members -/

theorem rep6 (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) (h : Rep n t) : G^[6] t = t := by
  obtain ⟨j, q, l, z⟩ := t
  obtain ⟨hn, h⟩ := h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · subst h3; exact Function.iterate_fixed (G_fixA j l q h1 h2) 6
  · subst h1 h2; rw [h4]; exact Function.iterate_fixed (G_fixT q h3) 6
  · obtain ⟨m, rfl⟩ : ∃ m, q = m + 4 := ⟨q - 4, by omega⟩
    obtain rfl : z = m + 1 := by omega
    subst h1 h2
    show G (G (G (G (G (G (0, m + 4, 1, m + 1)))))) = _
    rw [G5a, G_c1, G5c, G5a, G_c1, G5c]
  · subst h1 h2 h3 h4; decide
  · subst h1 h2 h3 h4; decide
  · subst h1 h2 h3 h4; decide
  · subst h1 h2 h3 h4; exact Function.iterate_fixed (G_dead 0 0 0 1 rfl) 6

theorem Rep_Nd (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) (h : Rep n t) : Nd t = n := by
  obtain ⟨j, q, l, z⟩ := t
  exact h.1

theorem V_injOn (n : ℕ) : Set.InjOn V {t | Rep n t} := by
  intro t ht t' ht' hV
  have h1 := sig_V n t (Rep_Nd n t ht)
  have h2 := sig_V n t' (Rep_Nd n t' ht')
  rw [hV, h2] at h1
  have a : G^[5] (G t) = t := rep6 n t ht
  have b : G^[5] (G t') = t' := rep6 n t' ht'
  calc t = G^[5] (G t) := a.symm
    _ = G^[5] (G t') := by rw [h1]
    _ = t' := b

theorem a_eq_ncard (n : ℕ) : a n = {t | Rep n t}.ncard := by
  unfold a
  have : {x | IsRep n x} = V '' {t | Rep n t} := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_image, isRep_iff]
  rw [this, Set.ncard_image_of_injOn (V_injOn n)]

/-- The number of (j, l) with j, l ≥ 1 and 2j + 2l = m. -/
def e (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 - 1 else 0

/-- The number of (j, q, l) with j, l ≥ 1 and 2j + 2l + 3q = n. -/
def cnt : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => cnt n + e (n + 3)

/-- The number of cycles other than fixed points with two kinds of digit pairs. -/
def ex (n : ℕ) : ℕ :=
  if n = 1 ∨ n = 4 ∨ (n % 3 = 0 ∧ 3 ≤ n) ∨ (n % 3 = 2 ∧ 5 ≤ n) then 1 else 0

def Bp (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (j, q, l, z) => 1 ≤ j ∧ 1 ≤ l ∧ q = z ∧ 2 * (j + q + l) + z = n

def Ep (n : ℕ) : ℕ × ℕ × ℕ × ℕ → Prop
  | (j, q, l, z) => 2 * (j + q + l) + z = n ∧ j = 0 ∧
    ((l = 0 ∧ 1 ≤ q ∧ z = q) ∨ (l = 1 ∧ 4 ≤ q ∧ z + 3 = q) ∨ (q = 2 ∧ l = 1 ∧ z = 2) ∨
     (q = 1 ∧ l = 1 ∧ z = 1) ∨ (q = 1 ∧ l = 0 ∧ z = 2) ∨ (q = 0 ∧ l = 0 ∧ z = 1))

theorem Rep_split (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Rep n t ↔ Bp n t ∨ Ep n t := by
  obtain ⟨j, q, l, z⟩ := t
  simp only [Rep, Bp, Ep]
  constructor
  · rintro ⟨hn, h⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
    · exact Or.inl ⟨h1, h2, h3, hn⟩
    · exact Or.inr ⟨hn, h1, Or.inl h⟩
    · exact Or.inr ⟨hn, h1, Or.inr (Or.inl h)⟩
    · exact Or.inr ⟨hn, h1, Or.inr (Or.inr (Or.inl h))⟩
    · exact Or.inr ⟨hn, h1, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact Or.inr ⟨hn, h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
    · exact Or.inr ⟨hn, h1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
  · rintro (⟨h1, h2, h3, hn⟩ | ⟨hn, h1, h⟩)
    · exact ⟨hn, Or.inl ⟨h1, h2, h3⟩⟩
    · refine ⟨hn, Or.inr ?_⟩
      rcases h with h | h | h | h | h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr (Or.inl ⟨h1, h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h⟩))))

def sh : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (j, q, l, z) => (j, q + 1, l, z + 1)

theorem sh_inj : Function.Injective sh := by
  rintro ⟨j, q, l, z⟩ ⟨j', q', l', z'⟩ h
  simp only [sh, Prod.mk.injEq] at h
  obtain ⟨rfl, h2, rfl, h4⟩ := h
  obtain rfl : q = q' := by omega
  obtain rfl : z = z' := by omega
  rfl

def ef (m : ℕ) : Finset ℕ := if m % 2 = 0 then Finset.Icc 1 (m / 2 - 1) else ∅

theorem mem_ef (m i : ℕ) : i ∈ ef m ↔ m % 2 = 0 ∧ 1 ≤ i ∧ i ≤ m / 2 - 1 := by
  unfold ef
  split_ifs with h <;> simp [h]

theorem card_ef (m : ℕ) : (ef m).card = e m := by
  unfold ef e
  split_ifs with h <;> simp

def zf (m : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ := fun j => (j, 0, m / 2 - j, 0)

theorem zf_inj (m : ℕ) : Function.Injective (zf m) := by
  intro i i' h
  simp only [zf, Prod.mk.injEq] at h
  exact h.1

theorem B_small (n : ℕ) (h : n < 4) : {t | Bp n t} = ∅ := by
  ext ⟨j, q, l, z⟩
  simp only [Set.mem_setOf_eq, Bp, Set.mem_empty_iff_false, iff_false]
  omega

theorem B_step (n : ℕ) :
    {t | Bp (n + 3) t} = sh '' {t | Bp n t} ∪ zf (n + 3) '' (ef (n + 3) : Set ℕ) := by
  ext ⟨j, q, l, z⟩
  constructor
  · intro h
    have h' : 1 ≤ j ∧ 1 ≤ l ∧ q = z ∧ 2 * (j + q + l) + z = n + 3 := h
    obtain ⟨h1, h2, h3, h4⟩ := h'
    clear h
    rcases Nat.eq_zero_or_pos q with hq | hq
    · right
      refine ⟨j, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_ef]; omega
      · obtain rfl : z = 0 := by omega
        obtain rfl : q = 0 := hq
        obtain rfl : l = (n + 3) / 2 - j := by omega
        rfl
    · left
      refine ⟨(j, q - 1, l, z - 1), ?_, ?_⟩
      · show 1 ≤ j ∧ 1 ≤ l ∧ q - 1 = z - 1 ∧ 2 * (j + (q - 1) + l) + (z - 1) = n
        omega
      · show (j, q - 1 + 1, l, z - 1 + 1) = (j, q, l, z)
        rw [Nat.sub_add_cancel hq, Nat.sub_add_cancel (show 1 ≤ z by omega)]
  · rintro (⟨⟨j', q', l', z'⟩, h, heq⟩ | ⟨i, hi, heq⟩)
    · have h' : 1 ≤ j' ∧ 1 ≤ l' ∧ q' = z' ∧ 2 * (j' + q' + l') + z' = n := h
      clear h
      simp only [sh, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      show 1 ≤ j' ∧ 1 ≤ l' ∧ q' + 1 = z' + 1 ∧ 2 * (j' + (q' + 1) + l') + (z' + 1) = n + 3
      omega
    · rw [Finset.mem_coe, mem_ef] at hi
      simp only [zf, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      show 1 ≤ i ∧ 1 ≤ (n + 3) / 2 - i ∧ 0 = 0 ∧ 2 * (i + 0 + ((n + 3) / 2 - i)) + 0 = n + 3
      omega

theorem B_disj (n : ℕ) :
    Disjoint (sh '' {t | Bp n t}) (zf (n + 3) '' (ef (n + 3) : Set ℕ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨j', q', l', z'⟩, -, rfl⟩ ⟨i, -, heq⟩
  simp only [sh, zf, Prod.mk.injEq] at heq
  omega

theorem B_card : ∀ n, {t | Bp n t}.Finite ∧ {t | Bp n t}.ncard = cnt n
  | 0 => by rw [B_small 0 (by norm_num)]; exact ⟨Set.finite_empty, by simp [cnt]⟩
  | 1 => by rw [B_small 1 (by norm_num)]; exact ⟨Set.finite_empty, by simp [cnt]⟩
  | 2 => by rw [B_small 2 (by norm_num)]; exact ⟨Set.finite_empty, by simp [cnt]⟩
  | n + 3 => by
    obtain ⟨hf, hc⟩ := B_card n
    rw [B_step]
    have hz : (zf (n + 3) '' (ef (n + 3) : Set ℕ)).Finite := (Finset.finite_toSet _).image _
    refine ⟨(hf.image _).union hz, ?_⟩
    rw [Set.ncard_union_eq (B_disj n) (hf.image _) hz, Set.ncard_image_of_injective _ sh_inj, hc,
      Set.ncard_image_of_injective _ (zf_inj _), Set.ncard_coe_finset, card_ef]
    rfl

theorem E_card (n : ℕ) : {t | Ep n t}.Finite ∧ {t | Ep n t}.ncard = ex n := by
  by_cases h : n = 1 ∨ n = 4 ∨ (n % 3 = 0 ∧ 3 ≤ n) ∨ (n % 3 = 2 ∧ 5 ≤ n)
  · have hex : ∃ t, Ep n t := by
      rcases h with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨(0, 0, 0, 1), by simp [Ep]⟩
      · exact ⟨(0, 1, 0, 2), by simp [Ep]⟩
      · exact ⟨(0, n / 3, 0, n / 3), by omega, rfl, Or.inl ⟨rfl, by omega, rfl⟩⟩
      · by_cases h5 : n = 5
        · subst h5; exact ⟨(0, 1, 1, 1), by simp [Ep]⟩
        by_cases h8 : n = 8
        · subst h8; exact ⟨(0, 2, 1, 2), by simp [Ep]⟩
        exact ⟨(0, (n + 1) / 3, 1, (n + 1) / 3 - 3), by omega, rfl,
          Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
    obtain ⟨t0, ht0⟩ := hex
    have huniq : ∀ t, Ep n t → t = t0 := by
      rintro ⟨j, q, l, z⟩ ⟨hn, rfl, hh⟩
      obtain ⟨j', q', l', z'⟩ := t0
      obtain ⟨hn', rfl, hh'⟩ := ht0
      rcases hh with hh | hh | hh | hh | hh | hh <;>
        rcases hh' with hh' | hh' | hh' | hh' | hh' | hh' <;>
        (simp only [Prod.mk.injEq, true_and]; omega)
    have hs : {t | Ep n t} = {t0} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨huniq t, fun h => h ▸ ht0⟩
    rw [hs]
    exact ⟨Set.finite_singleton _, by rw [Set.ncard_singleton, ex, if_pos h]⟩
  · have hs : {t | Ep n t} = ∅ := by
      ext ⟨j, q, l, z⟩
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hn, rfl, hh⟩
      apply h
      rcases hh with hh | hh | hh | hh | hh | hh <;> omega
    rw [hs]
    exact ⟨Set.finite_empty, by rw [Set.ncard_empty, ex, if_neg h]⟩

theorem a_val (n : ℕ) : a n = cnt n + ex n := by
  rw [a_eq_ncard]
  have hs : {t | Rep n t} = {t | Bp n t} ∪ {t | Ep n t} := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_union, Rep_split]
  have hd : Disjoint {t | Bp n t} {t | Ep n t} := by
    rw [Set.disjoint_left]
    rintro ⟨j, q, l, z⟩ ⟨h1, -⟩ ⟨-, h2, -⟩
    omega
  rw [hs, Set.ncard_union_eq hd (B_card n).1 (E_card n).1, (B_card n).2, (E_card n).2]

/-! ### The generating function and the recurrence -/

theorem a_step (m : ℕ) : a (m + 8) = a (m + 5) + e (m + 8) := by
  rw [a_val, a_val]
  have h1 : cnt (m + 8) = cnt (m + 5) + e (m + 8) := rfl
  have h2 : ex (m + 8) = ex (m + 5) := by
    simp only [ex]; split_ifs <;> omega
  omega

theorem e_lin (j : ℕ) : e (j + 12) + e (j + 8) = 2 * e (j + 10) := by
  simp only [e]; split_ifs <;> omega

theorem recur (j : ℕ) :
    (a (j + 12) : ℤ) = 2 * a (j + 10) + a (j + 9) - a (j + 8) - 2 * a (j + 7) + a (j + 5) := by
  have h1 := a_step (j + 4)
  have h2 := a_step (j + 2)
  have h3 := a_step j
  have h4 := e_lin j
  rw [show j + 4 + 8 = j + 12 by omega, show j + 4 + 5 = j + 9 by omega] at h1
  rw [show j + 2 + 8 = j + 10 by omega, show j + 2 + 5 = j + 7 by omega] at h2
  omega

theorem a0 : a 0 = 0 := by rw [a_val]; decide
theorem a1 : a 1 = 1 := by rw [a_val]; decide
theorem a2 : a 2 = 0 := by rw [a_val]; decide
theorem a3 : a 3 = 1 := by rw [a_val]; decide
theorem a4 : a 4 = 2 := by rw [a_val]; decide
theorem a5 : a 5 = 1 := by rw [a_val]; decide
theorem a6 : a 6 = 3 := by rw [a_val]; decide
theorem a7 : a 7 = 1 := by rw [a_val]; decide
theorem a8 : a 8 = 4 := by rw [a_val]; decide
theorem a9 : a 9 = 3 := by rw [a_val]; decide
theorem a10 : a 10 = 5 := by rw [a_val]; decide
theorem a11 : a 11 = 4 := by rw [a_val]; decide

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X + X ^ 2)) =
    (X * (1 - X ^ 2 + X ^ 3 - 2 * X ^ 6 + 3 * X ^ 8 - X ^ 10) : PowerSeries ℤ) := by
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X + X ^ 2) : PowerSeries ℤ) =
      1 - X ^ 2 - X ^ 2 - X ^ 3 + X ^ 4 + X ^ 5 + X ^ 5 - X ^ 7 by ring,
    show (X * (1 - X ^ 2 + X ^ 3 - 2 * X ^ 6 + 3 * X ^ 8 - X ^ 10) : PowerSeries ℤ) =
      X ^ 1 - X ^ 3 + X ^ 4 - X ^ 7 - X ^ 7 + X ^ 9 + X ^ 9 + X ^ 9 - X ^ 11 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  rcases lt_or_ge n 12 with h | h
  · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 12 := ⟨n - 12, by omega⟩
    have r := recur j
    rw [if_pos (show 2 ≤ j + 12 by omega), if_pos (show 3 ≤ j + 12 by omega),
      if_pos (show 4 ≤ j + 12 by omega), if_pos (show 5 ≤ j + 12 by omega),
      if_pos (show 7 ≤ j + 12 by omega), show j + 12 - 2 = j + 10 by omega,
      show j + 12 - 3 = j + 9 by omega, show j + 12 - 4 = j + 8 by omega,
      show j + 12 - 5 = j + 7 by omega, show j + 12 - 7 = j + 5 by omega,
      if_neg (show ¬ j + 12 = 1 by omega), if_neg (show ¬ j + 12 = 3 by omega),
      if_neg (show ¬ j + 12 = 4 by omega), if_neg (show ¬ j + 12 = 7 by omega),
      if_neg (show ¬ j + 12 = 9 by omega), if_neg (show ¬ j + 12 = 11 by omega)]
    linarith

theorem main_proof : type_of% @OMA.S_oeis_a165025_c2.main := by
  refine ⟨gf, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 12 := ⟨n - 12, by omega⟩
    exact recur j
  · simp [a8, a6, a5, a4, a3, a1]
  · simp [a10, a8, a7, a6, a5, a3]
  · simp [a9, a7, a6, a5, a4, a2]
  · simp [a11, a9, a8, a7, a6, a4]

end OMA.P_oeis_a165025_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a165025_c2.main := OMA.P_oeis_a165025_c2.main_proof
