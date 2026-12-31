import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1
-- Scott Patterson with OpenAI Codex. Split the original conjunction.
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H2_R1
open Finset
def H1 : Prop :=
  let k : ℕ := 14
  let T : ℕ := 5443200000
  let hit : ℕ → Prop := fun z => ∃ P R : ℕ, ∃ a : Fin k→ℕ, 0 < P∧R < P∧(∀ i, 0 < a i∧a i ∣ i.val.factorial*(k-1-i.val).factorial)∧(∀ p : ℕ, p.Prime→p < k→∀ i : Fin k, Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val→p ^ (i.val.factorial*(k-1-i.val).factorial).factorization p ∣ a i)∧(∑ i, a i) ≤ (k-1).factorial∧(∑ i, a i)*P ∣ T∧z ≡ (∑ i, a i)*R + (∑ i, a i*i.val) [MOD (∑ i, a i)*P]
  let F := fun (d a b : ℕ) => ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → hit z
  ((((F 6 192907652 200847812∧F 6 140042418 143349938)∧(F 6 143083659 148679139∧(F 6 295145824 305091004∧F 6 17697391 18859471)))∧((F 6 18861091 19454011∧F 6 16297171 16469971)∧(F 6 16471051 16610371∧(F 6 436127151 443915841∧F 6 74720082 83257842))))∧(((F 6 333920082 342457842∧F 6 50545044 56049300)∧(F 6 426014314 434807134∧(F 6 112376597 120570017∧F 6 444675408 450210948)))∧((F 6 341791653 349985073∧F 6 278903699 286270379)∧(F 6 19255369 28032529∧(F 6 102781046 110928566∧F 6 149195897 158362937)))))
def H2 : Prop :=
  let k : ℕ := 14
  let T : ℕ := 5443200000
  let hit : ℕ → Prop := fun z => ∃ P R : ℕ, ∃ a : Fin k→ℕ, 0 < P∧R < P∧(∀ i, 0 < a i∧a i ∣ i.val.factorial*(k-1-i.val).factorial)∧(∀ p : ℕ, p.Prime→p < k→∀ i : Fin k, Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val→p ^ (i.val.factorial*(k-1-i.val).factorial).factorization p ∣ a i)∧(∑ i, a i) ≤ (k-1).factorial∧(∑ i, a i)*P ∣ T∧z ≡ (∑ i, a i)*R + (∑ i, a i*i.val) [MOD (∑ i, a i)*P]
  let F := fun (d a b : ℕ) => ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → hit z
  ((((F 6 408565484 417719024∧F 6 176806903 185257903)∧(F 6 98104512 104118528∧(F 6 442270077 445568829∧F 6 284001262 291420862)))∧((F 6 153564430 160457854∧F 6 24202108 29697580)∧(F 6 29698012 30008620∧(F 6 30015964 30181420∧F 6 30363292 30482092))))∧(((F 6 30181852 30247084∧F 6 30283804 30334348)∧(F 6 30247516 30274300∧(F 6 309360102 315209814∧F 6 228039221 234349013)))∧((F 6 227976581 228038357∧F 6 227768789 227786933)∧(F 6 362791269 368942085∧(F 6 179436457 185662873∧F 6 29685771 29700747)))))
theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1.H2 := fun a b => ⟨a,b⟩
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H2_R1
