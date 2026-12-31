import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-!
Bisect H1 band (1, 301] at n = 151.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 151 → n % 2 = 1 →
    n % 16384 ∈ ([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199] : List ℕ) →
    (0x726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62eb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffc888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408e5959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6af0100010100110001011000100101000101110001001100010110000100000001011101010001000101100011010100010111010100110001001000110101000164474157616564416065057460572545646741574165605160672454605765416467414461454451606325746054654560670117606564516067217020476444ffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbe282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b032a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb : ℕ).testBit (([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199] : List ℕ).findIdx (· == n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 151 < n → n ≤ 301 → n % 2 = 1 →
    n % 16384 ∈ ([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199] : List ℕ) →
    (0x726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62eb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffc888c88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408e5959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d81959145819c85c0811d9111911d055d8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbbaf9f9bedabae9ff9abfbbfbf8b3e8eefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6af0100010100110001011000100101000101110001001100010110000100000001011101010001000101100011010100010111010100110001001000110101000164474157616564416065057460572545646741574165605160672454605765416467414461454451606325746054654560670117606564516067217020476444ffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffbe282ba302b92a2b233a0aba0b2b028b033922a302bb2a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b032a0b233a0a230a2a228b03192ba302a32a2b033808bb032b228b03390b81023b2223223a0abb0b2b220b03282ba302b92a2b233a0aba0b2b028b033922a302bb : ℕ).testBit (([91, 155, 639, 1115, 1383, 1663, 1919, 2175, 2671, 2943, 3199] : List ℕ).findIdx (· == n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 151
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
