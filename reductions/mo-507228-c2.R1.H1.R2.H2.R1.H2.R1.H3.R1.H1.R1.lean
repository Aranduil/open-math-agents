import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1
-- Scott Patterson with OpenAI Codex. Split the original conjunction.
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H1_R1
open Finset
def H1 : Prop :=
  let k : ℕ := 14
  let T : ℕ := 5443200000
  let hit : ℕ → Prop := fun z => ∃ P R : ℕ, ∃ a : Fin k→ℕ, 0 < P∧R < P∧(∀ i, 0 < a i∧a i ∣ i.val.factorial*(k-1-i.val).factorial)∧(∀ p : ℕ, p.Prime→p < k→∀ i : Fin k, Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val→p ^ (i.val.factorial*(k-1-i.val).factorial).factorization p ∣ a i)∧(∑ i, a i) ≤ (k-1).factorial∧(∑ i, a i)*P ∣ T∧z ≡ (∑ i, a i)*R + (∑ i, a i*i.val) [MOD (∑ i, a i)*P]
  let F := fun (d a b : ℕ) => ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → hit z
  ((((F 6 393616471 400262551∧F 6 132594549 142815669)∧(F 6 245984470 256205590∧(F 6 116519976 126559016∧F 6 30365681 37857101)))∧((F 6 30175061 30230681∧F 6 30269561 30313841)∧(F 6 30326261 30365141∧(F 6 30242561 30268481∧F 6 143858562 151222542))))∧(((F 6 288619053 296133153∧F 6 401795494 409486174)∧(F 6 350743161 358157901∧(F 6 262227819 272398539∧F 6 375648652 385822732)))∧((F 6 236113568 246576608∧F 6 106852696 114317116)∧(F 6 220218137 227779757∧(F 6 227828357 227933657∧F 6 227936897 228003317)))))
def H2 : Prop :=
  let k : ℕ := 14
  let T : ℕ := 5443200000
  let hit : ℕ → Prop := fun z => ∃ P R : ℕ, ∃ a : Fin k→ℕ, 0 < P∧R < P∧(∀ i, 0 < a i∧a i ∣ i.val.factorial*(k-1-i.val).factorial)∧(∀ p : ℕ, p.Prime→p < k→∀ i : Fin k, Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val→p ^ (i.val.factorial*(k-1-i.val).factorial).factorization p ∣ a i)∧(∑ i, a i) ≤ (k-1).factorial∧(∑ i, a i)*P ∣ T∧z ≡ (∑ i, a i)*R + (∑ i, a i*i.val) [MOD (∑ i, a i)*P]
  let F := fun (d a b : ℕ) => ∀ x, a ≤ x → x < b → ∀ z, (z ≡ x [MOD 5443200000/d] ∨ 5443200000/d ∣ x+z) → hit z
  ((((F 6 92616061 100980121∧F 6 162991757 169123457)∧(F 6 276153078 282485658∧(F 6 84762334 94752874∧F 6 268926502 276800782)))∧((F 6 216315541 221672981∧F 6 345885096 351241896)∧(F 6 446189591 450687791∧(F 6 35292397 45576697∧F 6 314723449 322217569))))∧(((F 6 185560951 192425971∧F 6 64908145 72489745)∧(F 6 55205129 64847369∧(F 6 367177731 374507151∧F 6 194934878 203386078)))∧((F 6 417391225 427985485∧F 6 211469669 219856869)∧(F 6 433070913 437167893∧(F 6 168714145 178216525∧F 6 81669635 91278935)))))
theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1.H1 := fun a b => ⟨a,b⟩
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H3_R1_H1_R1
