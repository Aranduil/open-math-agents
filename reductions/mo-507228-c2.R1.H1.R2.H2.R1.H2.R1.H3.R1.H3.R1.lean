import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1
-- Scott Patterson with OpenAI Codex. Split the original conjunction.
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H3_R1
open Finset
def H1 : Prop :=
  let k : ℕ := 14
  let T : ℕ := 5443200000
  let hit : ℕ → Prop := fun z => ∃ P R : ℕ, ∃ a : Fin k→ℕ, 0 < P∧R < P∧(∀ i, 0 < a i∧a i ∣ i.val.factorial*(k-1-i.val).factorial)∧(∀ p : ℕ, p.Prime→p < k→∀ i : Fin k, Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val→p ^ (i.val.factorial*(k-1-i.val).factorial).factorization p ∣ a i)∧(∑ i, a i) ≤ (k-1).factorial∧(∑ i, a i)*P ∣ T∧z ≡ (∑ i, a i)*R + (∑ i, a i*i.val) [MOD (∑ i, a i)*P]
  let F := fun (d a b : ℕ) => ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → hit z
  ((((F 6 30005259 30017547∧F 6 201910119 207454839)∧(F 6 331420371 335374899∧(F 6 155119065 160517220∧F 6 71986592 77717792)))∧((F 6 45342356 50880812∧F 6 207761532 212931708)∧(F 6 233083891 238686796∧(F 6 227780550 227842290∧F 6 227912850 227958525))))∧(((F 6 228020580 228059640∧F 6 304679173 310073233)∧(F 6 259627168 261891253∧(F 6 256719962 258864977∧F 4 200419821 214986051)))∧((F 4 370519566 385084851∧F 4 44548023 58875735)∧(F 4 394282592 408898880∧(F 4 564350625 578976417∧F 4 354721328 369146888)))))
def H2 : Prop :=
  let k : ℕ := 14
  let T : ℕ := 5443200000
  let hit : ℕ → Prop := fun z => ∃ P R : ℕ, ∃ a : Fin k→ℕ, 0 < P∧R < P∧(∀ i, 0 < a i∧a i ∣ i.val.factorial*(k-1-i.val).factorial)∧(∀ p : ℕ, p.Prime→p < k→∀ i : Fin k, Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val→p ^ (i.val.factorial*(k-1-i.val).factorial).factorization p ∣ a i)∧(∑ i, a i) ≤ (k-1).factorial∧(∑ i, a i)*P ∣ T∧z ≡ (∑ i, a i)*R + (∑ i, a i*i.val) [MOD (∑ i, a i)*P]
  let F := fun (d a b : ℕ) => ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → hit z
  ((((F 4 158022863 166977683∧F 4 282614286 294018222)∧(F 4 126343261 137536381∧(F 4 320516071 333234151∧F 4 514642963 527677267)))∧((F 4 17696368 27965872∧F 4 57897913 69363193)∧(F 4 85741582 99029902∧(F 4 648723828 655787703∧F 4 257348273 268134833))))∧(((F 4 256524593 257347313∧F 4 125453185 137412865)∧(F 4 524826299 535652219∧(F 4 436370136 447974520∧F 4 442486228 457727188)))∧((F 4 244253599 254929399∧F 4 505812651 506749611)∧(F 4 506862507 507272619∧(F 4 660736168 667508200∧F 4 76502484 84738564)))))
theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1.H3 := fun a b => ⟨a,b⟩
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H3_R1
