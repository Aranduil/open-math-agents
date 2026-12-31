import OMAStatements.S_g_pac_learn_dfa_uniform

-- Credit: @iKzN
/-!
A finite counting reduction for improper PAC learning with imperfect empirical fits.
The size constraint is on semantic prediction functions averaged over the coins.
For each fixed target and coin string the pool is independent of the sampled words.
This is an Occam bound. Efficient fitting, including the output encoding, stays in H2.
-/

namespace OMA.R_g_pac_learn_dfa_uniform_R1

open Finset OMA.S_g_pac_learn_dfa_uniform
open scoped Classical

/-- A fixed error set of density above 1/a is hit at most l times on at most
a 2^(-j) fraction of the ordered samples, with replacement. -/
def H1 : Prop :=
  ∀ (X : Type) [Fintype X] (E : Finset X) (m a j l : ℕ),
    Fintype.card X < a * E.card → 2 * a * (j + l) ≤ m →
    2 ^ j * (univ.filter fun S : Fin m → X =>
      (univ.filter fun i => S i ∈ E).card ≤ l).card ≤ Fintype.card X ^ m

/-- Polynomial-time empirical fitting. Only sample predictions matter for the
fit test. The pools can depend on the target, but must be fixed before sampling.
The total budget counts functions separately for different coin strings. -/
def H2 : Prop :=
  ∃ (f : List Bool → List Bool) (p t : Polynomial ℕ),
    (∃ machine : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) f,
      ∀ k, Finite (machine.tm.Γ k)) ∧
    ∀ q n s a b : ℕ, 1 ≤ q → 1 ≤ n → 1 ≤ s → 1 ≤ a → 1 ≤ b →
      ∀ M : DFA (Fin q) (Fin s),
        let m := p.eval (q + n + s + a + b)
        let r := t.eval (q + n + s + a + b)
        letI := Classical.decPred (· ∈ M.accept)
        let y := fun w : Fin n → Fin q => decide (M.eval (List.ofFn w) ∈ M.accept)
        ∃ (d j l : ℕ) (pool : (Fin r → Bool) → Finset ((Fin n → Fin q) → Bool))
          (skip : Finset ((Fin m → Fin n → Fin q) × (Fin r → Bool))),
          2 * b ≤ 2 ^ j ∧ 2 * a * (d + j + l) ≤ m ∧
          (∑ z, (pool z).card) ≤ 2 ^ d * 2 ^ r ∧
          2 * b * skip.card ≤ q ^ (m * n) * 2 ^ r ∧
          ∀ pair, pair ∉ skip → ∃ C : Circuit (n * q),
            f (encodeInput s a b pair.1 (fun i => y (pair.1 i)) ++ List.ofFn pair.2) =
              encCircuit C ∧
            (fun w => evalCircuit C (oneHot w)) ∈ pool pair.2 ∧
            (univ.filter fun i => evalCircuit C (oneHot (pair.1 i)) ≠ y (pair.1 i)).card ≤ l

lemma uniform_bound (tail : H1) {X Z : Type} [Fintype X] [Fintype Z]
    (y : X → Bool) (pool : Z → Finset (X → Bool)) {m a b d j l : ℕ}
    (hj : 2 * b ≤ 2 ^ j) (hm : 2 * a * (d + j + l) ≤ m)
    (hp : (∑ z, (pool z).card) ≤ 2 ^ d * Fintype.card Z) :
    ∃ B : Finset ((Fin m → X) × Z),
      2 * b * B.card ≤ Fintype.card X ^ m * Fintype.card Z ∧
      ∀ pair, pair ∉ B → ∀ g ∈ pool pair.2,
        (univ.filter fun i => g (pair.1 i) ≠ y (pair.1 i)).card ≤ l →
        a * (univ.filter fun x => g x ≠ y x).card ≤ Fintype.card X := by
  let E (g : X → Bool) := univ.filter fun x => g x ≠ y x
  let bad (z : Z) (g : X → Bool) : Finset ((Fin m → X) × Z) :=
    if Fintype.card X < a * (E g).card then
      (univ.filter fun S : Fin m → X => (univ.filter fun i => S i ∈ E g).card ≤ l) ×ˢ {z}
    else ∅
  let B := univ.biUnion fun z => (pool z).biUnion (bad z)
  have each (z : Z) (g : X → Bool) :
      2 ^ (d + j) * (bad z g).card ≤ Fintype.card X ^ m := by
    unfold bad
    split
    · rename_i h
      rw [card_product, card_singleton, mul_one]
      exact tail X (E g) m a (d+j) l h hm
    · simp
  refine ⟨B, ?_, ?_⟩
  · have hB : B.card ≤ ∑ z, ∑ g ∈ pool z, (bad z g).card :=
      card_biUnion_le.trans (sum_le_sum fun z _ => card_biUnion_le)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^d by positivity)
    calc
      _ ≤ 2 ^ d * (2 ^ j * ∑ z, ∑ g ∈ pool z, (bad z g).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hj hB)
      _ = ∑ z, ∑ g ∈ pool z, 2 ^ (d+j) * (bad z g).card := by
        rw [← mul_assoc, ← pow_add]
        simp only [mul_sum]
      _ ≤ ∑ z, ∑ _g ∈ pool z, Fintype.card X ^ m :=
        sum_le_sum fun z _ => sum_le_sum fun g _ => each z g
      _ = (∑ z, (pool z).card) * Fintype.card X ^ m := by
        simp only [sum_const, smul_eq_mul, sum_mul]
      _ ≤ (2 ^ d * Fintype.card Z) * Fintype.card X ^ m := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  · intro pair hpair g hg hfit
    by_contra! h
    apply hpair
    refine mem_biUnion.mpr ⟨pair.2, mem_univ _, mem_biUnion.mpr ⟨g, hg, ?_⟩⟩
    change Fintype.card X < a * (E g).card at h
    rw [show bad pair.2 g = _ from if_pos h]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simpa [E] using hfit⟩,
      mem_singleton.mpr rfl⟩

lemma success_fraction {W : Type} [Fintype W] {b : ℕ} (hb : 1 ≤ b)
    (skip B good : Finset W)
    (hskip : 2 * b * skip.card ≤ Fintype.card W)
    (hB : 2 * b * B.card ≤ Fintype.card W)
    (ok : ∀ w, w ∉ skip → w ∉ B → w ∈ good) :
    (1 - (1:ℝ) / b) * Fintype.card W ≤ good.card := by
  have sub : univ ⊆ skip ∪ B ∪ good := by
    intro w _
    by_cases hs : w ∈ skip
    · exact mem_union_left _ (mem_union_left _ hs)
    by_cases he : w ∈ B
    · exact mem_union_left _ (mem_union_right _ he)
    exact mem_union_right _ (ok w hs he)
  have hc : Fintype.card W ≤ skip.card + B.card + good.card := by
    rw [← card_univ]
    exact (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hz : b * Fintype.card W ≤ Fintype.card W + b * good.card := by
    have hu := Nat.mul_le_mul_left b hc
    simp only [mul_add] at hu
    rw [mul_assoc] at hskip hB
    omega
  have hr : (b:ℝ) * Fintype.card W ≤ Fintype.card W + (b:ℝ) * good.card := by
    exact_mod_cast hz
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  field_simp
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_g_pac_learn_dfa_uniform.main := by
  intro tail fit
  obtain ⟨f, p, t, machine, fit⟩ := fit
  refine ⟨f, p, t, machine, ?_⟩
  intro q n s a b hq hn hs ha hb M
  let m := p.eval (q + n + s + a + b)
  let r := t.eval (q + n + s + a + b)
  let _ := Classical.decPred (· ∈ M.accept)
  let y (w : Fin n → Fin q) := decide (M.eval (List.ofFn w) ∈ M.accept)
  obtain ⟨d, j, l, pool, skip, hj, hm, hp, hskip, hk⟩ :=
    fit q n s a b hq hn hs ha hb M
  have hx : Fintype.card (Fin n → Fin q) = q ^ n := by simp
  have hz : Fintype.card (Fin r → Bool) = 2 ^ r := by simp
  have hw : Fintype.card ((Fin m → Fin n → Fin q) × (Fin r → Bool)) =
      q ^ (m * n) * 2 ^ r := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hx, hz, ← pow_mul, mul_comm n]
  obtain ⟨B,hB,hout⟩ := uniform_bound tail y pool (m := m) (a := a) (b := b) (d := d)
    (j := j) (l := l) hj hm (by rw [hz]; exact hp)
  have he : 2 * b * B.card ≤ Fintype.card ((Fin m → Fin n → Fin q) × (Fin r → Bool)) := by
    rw [hw]
    rwa [hx, hz, ← pow_mul, mul_comm n] at hB
  have ht : 2 * b * skip.card ≤ Fintype.card ((Fin m → Fin n → Fin q) × (Fin r → Bool)) :=
    hskip.trans (le_of_eq hw.symm)
  have hwr : (Fintype.card ((Fin m → Fin n → Fin q) × (Fin r → Bool)) : ℝ) =
      (q:ℝ) ^ (m * n) * (2:ℝ) ^ r := by exact_mod_cast hw
  change (1 - (1:ℝ) / b) * ((q:ℝ) ^ (m * n) * (2:ℝ) ^ r) ≤ _
  rw [← hwr]
  refine success_fraction hb skip B _ ht he ?_
  intro pair h₁ h₂
  obtain ⟨C, hC, hpool, hfit⟩ := hk pair h₁
  refine mem_filter.mpr ⟨mem_univ _, C, hC, ?_⟩
  have count := hout pair h₂ (fun w => evalCircuit C (oneHot w)) hpool hfit
  rw [hx, mul_comm] at count
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  unfold uniformError
  apply (div_le_div_iff₀ (pow_pos hq' n) ha').mpr
  rw [one_mul]
  exact_mod_cast count

end OMA.R_g_pac_learn_dfa_uniform_R1
