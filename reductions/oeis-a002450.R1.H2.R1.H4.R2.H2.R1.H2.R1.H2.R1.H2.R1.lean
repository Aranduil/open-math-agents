import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a002450

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 1 →
    n % 1024 = 239 →
    (0xff2ffeee3caf3eebfebe68eeaaff7ce6fe3e685e7e7f7ea7aabe68b0feaf3ee7ffbffeee3eff7caebebe68ee28ae6aeeff3ffeee3e7f7ea6ffbffefefeaf7eafbf3f7c4e3eaf3ee7769e68bafeae68eeff3b7c5ef6ff7ea7fe36eaaaaaaf7ea6ffaffeee3e777ea736be684eaaff7eeefe3eeaba7e7f7ea6ff377cf4feae6aeeff2ffeee2aff7eedfebe68fe7c2e6aaefe3e684ebeff7ea774be68b0feaf76afffbffeee3eae2ae7763668ee28ff7ceeff2fbeee3e7f7ea7ff37fefefeaf7ee676aeeaee3eaf3eafbebe68f4feae68eefe34eafefeff7ea6ffaf7cf47caf7ea7ff3ffeee3eff7ea736be68fe7cff5eeeff3f7c44beaf3ea6fe36eabafeaf7c4e : ℕ).testBit (n / 1024 % 2048) = true →
    ∃ t : ℕ, collatz^[t] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 1 →
    n % 1024 = 239 →
    (0xff2ffeee3caf3eebfebe68eeaaff7ce6fe3e685e7e7f7ea7aabe68b0feaf3ee7ffbffeee3eff7caebebe68ee28ae6aeeff3ffeee3e7f7ea6ffbffefefeaf7eafbf3f7c4e3eaf3ee7769e68bafeae68eeff3b7c5ef6ff7ea7fe36eaaaaaaf7ea6ffaffeee3e777ea736be684eaaff7eeefe3eeaba7e7f7ea6ff377cf4feae6aeeff2ffeee2aff7eedfebe68fe7c2e6aaefe3e684ebeff7ea774be68b0feaf76afffbffeee3eae2ae7763668ee28ff7ceeff2fbeee3e7f7ea7ff37fefefeaf7ee676aeeaee3eaf3eafbebe68f4feae68eefe34eafefeff7ea6ffaf7cf47caf7ea7ff3ffeee3eff7ea736be68fe7cff5eeeff3f7c44beaf3ea6fe36eabafeaf7c4e : ℕ).testBit (n / 1024 % 2048) = true →
    ∃ t : ℕ, collatz^[t] n < n

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H2_R1_H2_R1_H2_R1
