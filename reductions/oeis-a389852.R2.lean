import OMAStatements.S_oeis_a389852
import Mathlib

namespace OMA.R_oeis_a389852_R2

-- We verify 66 affine progressions with positive integer cube bases.
-- The list rederives the eight progressions in R1 and adds further classes.

private theorem coefficients (start modulus a b c d u v w h : ℕ)
    (positive : 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < h)
    (identity :
      a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 ∧
      (a ^ 2 * u + b ^ 2 * v + c ^ 2 * w) * 3 = d ^ 2 * h * 3 ∧
      (a * u ^ 2 + b * v ^ 2 + c * w ^ 2) * 3 = modulus + d * h ^ 2 * 3 ∧
      u ^ 3 + v ^ 3 + w ^ 3 = start + h ^ 3) (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      start + modulus * t + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  obtain ⟨hu, hv, hw, hh⟩ := positive
  obtain ⟨h3, h2, h1, h0⟩ := identity
  refine ⟨d * t + h, a * t + u, b * t + v, c * t + w,
    by omega, by omega, by omega, by omega, ?_⟩
  calc
    _ = d ^ 3 * t ^ 3 + (d ^ 2 * h * 3) * t ^ 2 +
        (modulus + d * h ^ 2 * 3) * t + (start + h ^ 3) := by ring
    _ = _ := by rw [← h3, ← h2, ← h1, ← h0]; ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2000 in
private theorem progression (start modulus : ℕ)
    (membership : (start, modulus) ∈ ([(25, 18), (47, 18), (37, 36), (35, 36), (304, 72),
        (128, 72), (116, 90), (154, 90), (189, 126), (152, 144),
        (136, 144), (351, 162), (945, 162), (955, 216), (341, 216),
        (234, 234), (566, 234), (344, 234), (358, 234), (136, 234),
        (351, 288), (513, 288), (1005, 312), (243, 312), (406, 378),
        (3178, 378), (1358, 378), (1484, 378), (513, 396), (675, 396),
        (415, 414), (1726, 414), (1027, 414), (629, 414), (3656, 414),
        (827, 414), (1062, 468), (810, 468), (152, 486), (334, 486),
        (189, 492), (795, 492), (1008, 504), (640, 576), (1088, 576),
        (2808, 648), (6912, 648), (1334, 666), (792, 666), (1656, 666),
        (1008, 666), (5202, 666), (1330, 666), (1387, 684), (1349, 684),
        (936, 750), (1314, 750), (894, 798), (702, 798), (1000, 810),
        (620, 810), (10639, 864), (2071, 864), (8297, 864), (5777, 864),
        (1209, 1092)] : List (ℕ × ℕ)))
    (t : ℕ) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      start + modulus * t + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at membership
  rcases membership with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact coefficients 25 18 1 6 8 9 3 5 6 7 (by decide) (by decide) t
  · exact coefficients 47 18 1 6 8 9 1 19 26 29 (by decide) (by decide) t
  · exact coefficients 37 36 3 4 5 6 4 5 4 6 (by decide) (by decide) t
  · exact coefficients 35 36 3 4 5 6 2 3 6 6 (by decide) (by decide) t
  · exact coefficients 304 72 1 6 8 9 1 32 44 49 (by decide) (by decide) t
  · exact coefficients 128 72 1 6 8 9 5 4 4 5 (by decide) (by decide) t
  · exact coefficients 116 90 3 4 5 6 6 3 6 7 (by decide) (by decide) t
  · exact coefficients 154 90 3 4 5 6 3 9 9 11 (by decide) (by decide) t
  · exact coefficients 189 126 3 4 5 6 7 4 5 7 (by decide) (by decide) t
  · exact coefficients 152 144 3 4 5 6 5 6 3 6 (by decide) (by decide) t
  · exact coefficients 136 144 3 4 5 6 1 2 7 6 (by decide) (by decide) t
  · exact coefficients 351 162 1 6 8 9 7 3 2 3 (by decide) (by decide) t
  · exact coefficients 945 162 1 6 8 9 1 45 62 69 (by decide) (by decide) t
  · exact coefficients 955 216 1 6 8 9 1 30 35 41 (by decide) (by decide) t
  · exact coefficients 341 216 1 6 8 9 5 6 13 13 (by decide) (by decide) t
  · exact coefficients 234 234 3 4 5 6 4 1 8 7 (by decide) (by decide) t
  · exact coefficients 566 234 1 6 8 9 1 17 17 21 (by decide) (by decide) t
  · exact coefficients 344 234 3 4 5 6 1 7 11 11 (by decide) (by decide) t
  · exact coefficients 358 234 3 4 5 6 8 5 4 7 (by decide) (by decide) t
  · exact coefficients 136 234 1 6 8 9 2 1 7 6 (by decide) (by decide) t
  · exact coefficients 351 288 1 6 8 9 2 10 7 10 (by decide) (by decide) t
  · exact coefficients 513 288 1 6 8 9 1 8 17 17 (by decide) (by decide) t
  · exact coefficients 1005 312 2 17 40 41 2 65 149 153 (by decide) (by decide) t
  · exact coefficients 243 312 2 17 40 41 6 3 11 11 (by decide) (by decide) t
  · exact coefficients 406 378 1 6 8 9 4 9 5 8 (by decide) (by decide) t
  · exact coefficients 3178 378 1 6 8 9 1 69 89 101 (by decide) (by decide) t
  · exact coefficients 1358 378 1 6 8 9 11 3 7 7 (by decide) (by decide) t
  · exact coefficients 1484 378 1 6 8 9 1 21 35 37 (by decide) (by decide) t
  · exact coefficients 513 396 3 4 5 6 8 1 8 8 (by decide) (by decide) t
  · exact coefficients 675 396 3 4 5 6 1 11 7 10 (by decide) (by decide) t
  · exact coefficients 415 414 3 4 5 6 3 8 1 5 (by decide) (by decide) t
  · exact coefficients 1726 414 1 71 138 144 12 24 47 49 (by decide) (by decide) t
  · exact coefficients 1027 414 3 4 5 6 3 10 17 17 (by decide) (by decide) t
  · exact coefficients 629 414 3 4 5 6 9 6 3 7 (by decide) (by decide) t
  · exact coefficients 3656 414 1 71 138 144 1 899 1747 1823 (by decide) (by decide) t
  · exact coefficients 827 414 3 4 5 6 6 4 14 13 (by decide) (by decide) t
  · exact coefficients 1062 468 3 10 18 19 2 31 55 58 (by decide) (by decide) t
  · exact coefficients 810 468 3 10 18 19 10 9 17 18 (by decide) (by decide) t
  · exact coefficients 152 486 11 15 27 29 6 3 5 6 (by decide) (by decide) t
  · exact coefficients 334 486 11 15 27 29 5 12 22 23 (by decide) (by decide) t
  · exact coefficients 189 492 4 17 22 25 5 6 4 6 (by decide) (by decide) t
  · exact coefficients 795 492 4 17 22 25 3 28 40 44 (by decide) (by decide) t
  · exact coefficients 1008 504 3 4 5 6 11 4 5 8 (by decide) (by decide) t
  · exact coefficients 640 576 3 4 5 6 7 8 1 6 (by decide) (by decide) t
  · exact coefficients 1088 576 3 4 5 6 2 4 14 12 (by decide) (by decide) t
  · exact coefficients 2808 648 1 6 8 9 14 6 4 6 (by decide) (by decide) t
  · exact coefficients 6912 648 1 6 8 9 1 84 116 129 (by decide) (by decide) t
  · exact coefficients 1334 666 3 4 5 6 7 13 5 11 (by decide) (by decide) t
  · exact coefficients 792 666 1 6 8 9 8 7 1 4 (by decide) (by decide) t
  · exact coefficients 1656 666 3 4 5 6 2 9 18 17 (by decide) (by decide) t
  · exact coefficients 1008 666 3 4 5 6 10 7 2 7 (by decide) (by decide) t
  · exact coefficients 5202 666 1 6 8 9 1 47 71 77 (by decide) (by decide) t
  · exact coefficients 1330 666 3 4 5 6 5 3 15 13 (by decide) (by decide) t
  · exact coefficients 1387 684 3 4 5 6 9 3 15 14 (by decide) (by decide) t
  · exact coefficients 1349 684 3 4 5 6 3 13 5 10 (by decide) (by decide) t
  · exact coefficients 936 750 4 17 22 25 9 17 27 29 (by decide) (by decide) t
  · exact coefficients 1314 750 4 17 22 25 3 34 39 46 (by decide) (by decide) t
  · exact coefficients 894 798 7 14 17 20 6 13 22 23 (by decide) (by decide) t
  · exact coefficients 702 798 7 14 17 20 8 15 12 17 (by decide) (by decide) t
  · exact coefficients 1000 810 6 179 216 251 3 270 325 378 (by decide) (by decide) t
  · exact coefficients 620 810 6 179 216 251 9 88 107 124 (by decide) (by decide) t
  · exact coefficients 10639 864 1 6 8 9 1 108 143 161 (by decide) (by decide) t
  · exact coefficients 2071 864 1 6 8 9 11 12 7 11 (by decide) (by decide) t
  · exact coefficients 8297 864 1 6 8 9 1 60 89 97 (by decide) (by decide) t
  · exact coefficients 5777 864 1 6 8 9 18 6 9 10 (by decide) (by decide) t
  · exact coefficients 1209 1092 7 14 17 20 10 12 22 23 (by decide) (by decide) t

private theorem recover_progression (start modulus n : ℕ)
    (hstart : start ≤ n) (hresidue : n % modulus = start % modulus) :
    start + modulus * (n / modulus - start / modulus) = n := by
  have hn := Nat.mod_add_div n modulus
  have hs := Nat.mod_add_div start modulus
  rw [Nat.mul_sub_left_distrib]
  omega

-- Residues 4 and 5 modulo 9 are obstructed for nonconstant affine identities.
-- This hypothesis handles those residues with the original positivity constraints.
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (n % 9 = 4 ∨ n % 9 = 5) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

-- Each listed pair is the start and positive modulus of a verified progression.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 9 ≠ 4 → n % 9 ≠ 5 →
    (¬ ∃ p ∈ ([(25, 18), (47, 18), (37, 36), (35, 36), (304, 72),
        (128, 72), (116, 90), (154, 90), (189, 126), (152, 144),
        (136, 144), (351, 162), (945, 162), (955, 216), (341, 216),
        (234, 234), (566, 234), (344, 234), (358, 234), (136, 234),
        (351, 288), (513, 288), (1005, 312), (243, 312), (406, 378),
        (3178, 378), (1358, 378), (1484, 378), (513, 396), (675, 396),
        (415, 414), (1726, 414), (1027, 414), (629, 414), (3656, 414),
        (827, 414), (1062, 468), (810, 468), (152, 486), (334, 486),
        (189, 492), (795, 492), (1008, 504), (640, 576), (1088, 576),
        (2808, 648), (6912, 648), (1334, 666), (792, 666), (1656, 666),
        (1008, 666), (5202, 666), (1330, 666), (1387, 684), (1349, 684),
        (936, 750), (1314, 750), (894, 798), (702, 798), (1000, 810),
        (620, 810), (10639, 864), (2071, 864), (8297, 864), (5777, 864),
        (1209, 1092)] : List (ℕ × ℕ)),
      p.1 ≤ n ∧ n % p.2 = p.1 % p.2) →
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389852.main := by
  intro exceptional other n hn
  by_cases h : n % 9 = 4 ∨ n % 9 = 5
  · exact exceptional n hn h
  · by_contra missing
    apply missing
    apply other n hn (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
    rintro ⟨⟨start, modulus⟩, membership, hstart, hresidue⟩
    apply missing
    rw [← recover_progression start modulus n hstart hresidue]
    exact progression start modulus membership _

end OMA.R_oeis_a389852_R2
