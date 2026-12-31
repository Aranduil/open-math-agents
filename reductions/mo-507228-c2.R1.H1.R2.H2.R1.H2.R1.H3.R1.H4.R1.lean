import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1
-- Scott Patterson with OpenAI Codex. Split the original conjunction.
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1
open Finset
def H1 : Prop :=
  let k : ℕ := 14
  let T : ℕ := 5443200000
  let hit : ℕ → Prop := fun z => ∃ P R : ℕ, ∃ a : Fin k→ℕ, 0 < P∧R < P∧(∀ i, 0 < a i∧a i ∣ i.val.factorial*(k-1-i.val).factorial)∧(∀ p : ℕ, p.Prime→p < k→∀ i : Fin k, Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val→p ^ (i.val.factorial*(k-1-i.val).factorial).factorization p ∣ a i)∧(∑ i, a i) ≤ (k-1).factorial∧(∑ i, a i)*P ∣ T∧z ≡ (∑ i, a i)*R + (∑ i, a i*i.val) [MOD (∑ i, a i)*P]
  let F := fun (d a b : ℕ) => ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → hit z
  ((((F 4 638703741 650691741∧F 4 505376136 505834920)∧(F 4 506616840 506885544∧F 4 509697801 524216025))∧((F 4 612832279 625729207∧F 4 462208974 472424046)∧(F 4 472429230 472569198∧(F 4 543104937 553766049∧F 4 430038923 437944523))))∧(((F 4 117693497 126951257∧F 4 454506493 465235753)∧(F 4 578057759 583011071∧(F 4 192935013 200632983∧F 4 581982598 589447342)))∧((F 4 382839247 390296647∧F 4 16564644 22073076)∧(F 4 192284928 194430348∧(F 5 140338216 151954984∧F 5 264221441 275930936)))))
def H2 : Prop :=
  let k : ℕ := 14
  let T : ℕ := 5443200000
  let hit : ℕ → Prop := fun z => ∃ P R : ℕ, ∃ a : Fin k→ℕ, 0 < P∧R < P∧(∀ i, 0 < a i∧a i ∣ i.val.factorial*(k-1-i.val).factorial)∧(∀ p : ℕ, p.Prime→p < k→∀ i : Fin k, Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val→p ^ (i.val.factorial*(k-1-i.val).factorial).factorization p ∣ a i)∧(∑ i, a i) ≤ (k-1).factorial∧(∑ i, a i)*P ∣ T∧z ≡ (∑ i, a i)*R + (∑ i, a i*i.val) [MOD (∑ i, a i)*P]
  let F := fun (d a b : ℕ) => ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → hit z
  ((((F 5 254967337 266522797∧F 5 387963015 394898343)∧(F 5 79358789 85668869∧(F 5 535218863 543764687∧F 5 544414091 544476839)))∧((F 5 543765443 543785855∧F 5 287735237 291531977)∧(F 5 462948281 466663211∧(F 3 906665635 906796315∧F 3 907257475 907293115))))∧(((F 3 906765395 907078739∧F 3 907083347 907123667)∧(F 3 906620243 906652499∧(F 3 515496778 527619238∧F 3 509075879 521008583)))∧((F 8 4527260 10209020∧F 8 10168107 16368747)∧(F 8 16369227 16537707∧(F 1 2721528787 2721632467∧F 1 5434015669 5444882917)))))
theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1.H4 := fun a b => ⟨a,b⟩
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1
