import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1

-- Credit: @para1lel
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R5

/-- Recover a finite set of odd primes from its product of abundancy ratios. -/
def H1 : Prop :=
  let peel := Nat.rec (motive := fun _ => ℕ → ℕ → Finset ℕ) (fun _ _ => ∅)
    (fun _ prev u v =>
      let E := u.primeFactors.filter fun p => p ≠ 2 ∧ v.factorization p < u.factorization p
      if h : E.Nonempty then
        let p := E.max' h
        insert p (prev (u * (p+1)) (v*p))
      else ∅)
  ∀ (u v : ℕ) (P : Finset ℕ), u ≠ 0 → v ≠ 0 → (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2) →
    u * (∏ p ∈ P, (p+1)) = v * (∏ p ∈ P, p) → peel u u v = P

/-- Split off all simple odd factors. The surviving integer carries the entire dyadic exponent. -/
def H2 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∃ (c : ℕ) (P : Finset ℕ), c ≠ 0 ∧
    (∀ q ∈ c.primeFactors, q ≠ 2 → 2 ≤ c.factorization q) ∧
    (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2) ∧
    n = c * (∏ p ∈ P, p) ∧ padicValNat 2 n = padicValNat 2 c ∧
    (∏ q ∈ c.primeFactors, (q ^ c.factorization q + 1)) * (∏ p ∈ P, (p+1)) =
      (2*c) * (∏ p ∈ P, p)

/-- Test only cores with repeated odd factors. Each core has a single computed completion. -/
def H3 : Prop :=
  let peel := Nat.rec (motive := fun _ => ℕ → ℕ → Finset ℕ) (fun _ _ => ∅)
    (fun _ prev u v =>
      let E := u.primeFactors.filter fun p => p ≠ 2 ∧ v.factorization p < u.factorization p
      if h : E.Nonempty then
        let p := E.max' h
        insert p (prev (u * (p+1)) (v*p))
      else ∅)
  ∃ A : ℕ, ∀ c : ℕ, c ≠ 0 → (∀ q ∈ c.primeFactors, q ≠ 2 → 2 ≤ c.factorization q) →
    let u := ∏ q ∈ c.primeFactors, (q ^ c.factorization q + 1)
    let m := c * (∏ p ∈ peel u u (2*c), p)
    Erdos1052.IsUnitaryPerfect m → 5 ≤ m.primeFactors.card → padicValNat 2 c ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1.H2 := by
  intro recover split bound
  obtain ⟨A,hA⟩ := bound
  refine ⟨A,fun n hn hr => ?_⟩
  obtain ⟨c,P,hc,hrep,hP,hnc,he,hbal⟩ := split n hn
  let u := ∏ q ∈ c.primeFactors, (q ^ c.factorization q + 1)
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => Nat.succ_ne_zero _
  have h := recover u (2*c) P hu (mul_ne_zero (by decide) hc) hP hbal
  have hb := hA c hc hrep
  dsimp only at hb h
  rw [h, ← hnc] at hb
  rw [he]
  exact hb hn hr

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R5
