import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 16384 ∈ ([11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999] : List ℕ) →
    (0xffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5f65644160650574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764446447415761bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3efebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaff819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d1815195157ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fffff7dff7dffff6f7f77ffee7fffffff7ff775ff88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c9145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d8195af9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbb5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebcffffffff7fffffff77ffffffffffffffffffffff7fffdfffffffffffffffffffffffffff7fffffffffffffff7f7fffffffffffff7fff7fffffffffffffbfffffeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffb : ℕ).testBit (([11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999] : List ℕ).findIdx (· == n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 16384 ∈ ([11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999] : List ℕ) →
    (0xffffdfffffdf7fdf7fffdbdfddfffb9fffffffdffddd7fdfffff53dffcdfdddfffffffffffdf7fdfffffdbdffdffffdffdfffbfbffdf7fdfffdfdbdff9ff7f5f65644160650574605725456467415741656051606724546057654164674144614544516063257460546545606701176065645160672170204764446447415761bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3efebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebc5e2fb62e726feeaff819c045d81959145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d1815195157ffffd4f7ff37f777fffffffffff7dff7fffff6f7ff7ffff7ff7ffefefff7dff7fff7f6f7fe7fdfd7fffff7fffff7dff7dffff6f7f77ffee7fffffff7ff775ff88e82aec2cac882c0ca0ae8c0ae4a8ac8ce82ae82cac0a2c0ce48a8c0aeca82c8ce8288c28a88a2c0c64ae8c0a8ca8ac0ce022ec0cac8a2c0ce42e0408ec888c9145819c85c0811d9111911d055d85959105819415d1815c9515919d055d05958145819c9151815d9505919d051185151145818c95d181519515819c045d8195af9f9bedabae9ff9abfbbfbf8b3e8eff8b9f9bedab3e0feaab9fbbbb9b3f8f7faf9f9b8dabbe9ffbabfe9fbd993f8fffaf178bed8b9c9bfbabffbfaf9b3f8fbb5e2fb62e726feeaffefebe6cfe3eeebe7e6fb6aeba7fe6afeefefe2cfa3bfe2e7e6fb6acf83faaae7eeeee6cfe3dfebe7e6e36aefa7feeaffa7ef664fe3ffebcffffffff7fffffff77ffffffffffffffffffffff7fffdfffffffffffffffffffffffffff7fffffffffffffff7f7fffffffffffff7fff7fffffffffffffbfffffeffffb7bfbbfff73fffffffbffbbaffbffffea7bff9bfbbbfffffffffffbeffbfffffb7bffbffffbffbfff7f7ffbeffbfffbfb7bff3fefebfffffbfffffbeffb : ℕ).testBit (([11623, 12135, 12891, 13183, 13439, 13951, 14427, 14695, 14959, 15463, 15719, 15999] : List ℕ).findIdx (· == n % 16384) * 512 + n / 16384 % 512) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H1_R1_H4_R1_H2_R1_H2_R1
