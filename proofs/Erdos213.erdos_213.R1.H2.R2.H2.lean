import OMAReductions.R_Erdos213_erdos_213_R1_H2_R2

-- Step Erdos213.erdos_213.R1.H2.R2.H2
-- Credit: @charlesbreeze
-- Credit: @connoranderson (finite selection criterion)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/275892
-- Credit: @PetrouilFan (first reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6fe8c84e9b3ed369b87b0af465130b40db90468/reductions/Erdos213.erdos_213.R1.lean
-- Credit: @walterreade (finite-range splits that led to this general proof)
-- Source: https://lefttosolve.com/r/148880
-- Source: https://lefttosolve.com/r/170494
-- Credit: Gemini Neon (counting argument, Lean draft and repairs), GPT-6 (review, edits and verification)

-- For a uniform map into Fin m, count bad ordered quadruples and triples.
-- Two forbidden extensions of the same pair force a bad quadruple. Cauchy-Schwarz
-- then controls the triple count. With L = 4*n^6 the two expected counts sum
-- to less than one, so some map avoids both failures.

open Finset

private lemma sq_sum_le_card_mul_sum_sq_nat {α : Type*} [Fintype α] (f : α → ℕ) :
    (∑ a : α, f a) ^ 2 ≤ Fintype.card α * ∑ a : α, f a ^ 2 := by
  have h2 : 2 * (∑ a : α, f a) ^ 2 ≤ 2 * (Fintype.card α * ∑ a : α, f a ^ 2) := by
    calc
      2 * (∑ a : α, f a) ^ 2
          = ∑ a : α, ∑ b : α, 2 * (f a * f b) := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp_rw [Finset.mul_sum]
      _ ≤ ∑ a : α, ∑ b : α, (f a ^ 2 + f b ^ 2) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            zify
            nlinarith [sq_nonneg ((f a : ℤ) - (f b : ℤ))]
      _ = ∑ a : α, (Fintype.card α * f a ^ 2 + ∑ b : α, f b ^ 2) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = 2 * (Fintype.card α * ∑ a : α, f a ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, smul_eq_mul]
            ring
  omega

private lemma sum_eval_four {n m : ℕ} (a b c d : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (g : Fin m → Fin m → Fin m → Fin m → ℕ) :
    ∑ f : Fin n → Fin m, g (f a) (f b) (f c) (f d) =
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m, g i j k l) * m ^ (n - 4) := by
  let S : Finset (Fin n) := {a, b, c, d}
  have hScard : S.card = 4 := by
    simp [S, hab, hac, had, hbc, hbd, hcd]
  have hcompl_card : Fintype.card {x : Fin n // x ∉ S} = n - 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hScard]
  let e : (Fin n → Fin m) ≃
      (Fin m × Fin m × Fin m × Fin m) × ({x : Fin n // x ∉ S} → Fin m) :=
    { toFun := fun f => ((f a, f b, f c, f d), fun x => f x.1)
      invFun := fun p x =>
        if hxa : x = a then p.1.1
        else if hxb : x = b then p.1.2.1
        else if hxc : x = c then p.1.2.2.1
        else if hxd : x = d then p.1.2.2.2
        else p.2 ⟨x, by simp [S, hxa, hxb, hxc, hxd]⟩
      left_inv := fun f => by
        funext x
        by_cases hxa : x = a
        · simp [hxa]
        · by_cases hxb : x = b
          · subst hxb; simp [Ne.symm hab]
          · by_cases hxc : x = c
            · subst hxc; simp [Ne.symm hac, Ne.symm hbc]
            · by_cases hxd : x = d
              · subst hxd; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd]
              · simp [hxa, hxb, hxc, hxd]
      right_inv := fun p => by
        rcases p with ⟨⟨i, j, k, l⟩, r⟩
        refine Prod.ext ?_ ?_
        · simp [Ne.symm hab, Ne.symm hac, Ne.symm had,
            Ne.symm hbc, Ne.symm hbd, Ne.symm hcd]
        · funext ⟨x, hx⟩
          have hxa : x ≠ a := fun h => hx (by simp [S, h])
          have hxb : x ≠ b := fun h => hx (by simp [S, h])
          have hxc : x ≠ c := fun h => hx (by simp [S, h])
          have hxd : x ≠ d := fun h => hx (by simp [S, h])
          simp [hxa, hxb, hxc, hxd] }
  rw [Fintype.sum_equiv e (fun f => g (f a) (f b) (f c) (f d))
    (fun p => g p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, hcompl_card]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  simp only [Fintype.sum_prod_type]

private lemma sum_eval_three {n m : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : Fin m → Fin m → Fin m → ℕ) :
    ∑ f : Fin n → Fin m, g (f a) (f b) (f c) =
      (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, g i j k) * m ^ (n - 3) := by
  let S : Finset (Fin n) := {a, b, c}
  have hScard : S.card = 3 := by
    simp [S, hab, hac, hbc]
  have hcompl_card : Fintype.card {x : Fin n // x ∉ S} = n - 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hScard]
  let e : (Fin n → Fin m) ≃
      (Fin m × Fin m × Fin m) × ({x : Fin n // x ∉ S} → Fin m) :=
    { toFun := fun f => ((f a, f b, f c), fun x => f x.1)
      invFun := fun p x =>
        if hxa : x = a then p.1.1
        else if hxb : x = b then p.1.2.1
        else if hxc : x = c then p.1.2.2
        else p.2 ⟨x, by simp [S, hxa, hxb, hxc]⟩
      left_inv := fun f => by
        funext x
        by_cases hxa : x = a
        · simp [hxa]
        · by_cases hxb : x = b
          · subst hxb; simp [Ne.symm hab]
          · by_cases hxc : x = c
            · subst hxc; simp [Ne.symm hac, Ne.symm hbc]
            · simp [hxa, hxb, hxc]
      right_inv := fun p => by
        rcases p with ⟨⟨i, j, k⟩, r⟩
        refine Prod.ext ?_ ?_
        · simp [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
        · funext ⟨x, hx⟩
          have hxa : x ≠ a := fun h => hx (by simp [S, h])
          have hxb : x ≠ b := fun h => hx (by simp [S, h])
          have hxc : x ≠ c := fun h => hx (by simp [S, h])
          simp [hxa, hxb, hxc] }
  rw [Fintype.sum_equiv e (fun f => g (f a) (f b) (f c))
    (fun p => g p.1.1 p.1.2.1 p.1.2.2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, hcompl_card]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  simp only [Fintype.sum_prod_type]

theorem OMA.solution : OMA.R_Erdos213_erdos_213_R1_H2_R2.H2 := by
  intro n hn4
  refine ⟨4 * n ^ 6, ?_⟩
  intro m P T G hTG hL
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp at hL
  classical
  let bad4 : ℕ :=
    ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ∑ l : Fin m,
      @ite ℕ (P i j ∧ G i j k l) (Classical.propDecidable _) 0 1
  let s : Fin m → Fin m → ℕ :=
    fun i j => ∑ k : Fin m, if T i j k then 1 else 0
  let bad3 : ℕ := ∑ i : Fin m, ∑ j : Fin m, s i j
  have hsum_sq : ∑ i : Fin m, ∑ j : Fin m, s i j ^ 2 ≤ bad4 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    change (∑ k : Fin m, if T i j k then 1 else 0) ^ 2 ≤
      ∑ k : Fin m, ∑ l : Fin m, @ite ℕ (P i j ∧ G i j k l) (Classical.propDecidable _) 0 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases hk : T i j k <;> by_cases hl : T i j l <;> by_cases hpg : P i j ∧ G i j k l
    · exact absurd hpg.2 (hTG i j k l hk hl)
    · simp [hk, hl, hpg]
    · simp [hk, hl, hpg]
    · simp [hk, hl, hpg]
    · simp [hk, hl, hpg]
    · simp [hk, hl, hpg]
    · simp [hk, hl, hpg]
    · simp [hk, hl, hpg]
  have hcs : bad3 ^ 2 ≤ m ^ 2 * bad4 := by
    have h1 := sq_sum_le_card_mul_sum_sq_nat (fun p : Fin m × Fin m => s p.1 p.2)
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin] at h1
    have h2 : m * m * ∑ i : Fin m, ∑ j : Fin m, s i j ^ 2 ≤ m ^ 2 * bad4 := by
      rw [sq]
      exact Nat.mul_le_mul_left (m * m) hsum_sq
    exact le_trans h1 h2
  have harith : n ^ 4 * bad4 + n ^ 3 * bad3 * m < m ^ 4 := by
    have h1 : 2 * n ^ 4 * bad4 < m ^ 4 := by
      have hcoef : 2 * n ^ 4 ≤ 4 * n ^ 6 := by
        have hn1 : 2 ≤ 4 * n ^ 2 := by nlinarith
        calc 2 * n ^ 4 ≤ (4 * n ^ 2) * n ^ 4 := Nat.mul_le_mul_right (n ^ 4) hn1
          _ = 4 * n ^ 6 := by ring
      exact lt_of_le_of_lt (Nat.mul_le_mul_right bad4 hcoef) hL
    have h2 : 2 * n ^ 3 * bad3 * m < m ^ 4 := by
      have hm4 : 0 < m ^ 4 := pow_pos hm 4
      have hsq : (2 * n ^ 3 * bad3 * m) ^ 2 < (m ^ 4) ^ 2 := by
        calc (2 * n ^ 3 * bad3 * m) ^ 2
            = 4 * n ^ 6 * bad3 ^ 2 * m ^ 2 := by ring
          _ ≤ 4 * n ^ 6 * (m ^ 2 * bad4) * m ^ 2 := by
              have := Nat.mul_le_mul_left (4 * n ^ 6) hcs
              exact Nat.mul_le_mul_right (m ^ 2) this
          _ = (4 * n ^ 6 * bad4) * m ^ 4 := by ring
          _ < m ^ 4 * m ^ 4 := Nat.mul_lt_mul_of_pos_right hL hm4
          _ = (m ^ 4) ^ 2 := by ring
      nlinarith
    have h1' : 2 * (n ^ 4 * bad4) < m ^ 4 := by
      convert h1 using 1; ring
    have h2' : 2 * (n ^ 3 * bad3 * m) < m ^ 4 := by
      convert h2 using 1; ring
    omega
  have hex : ∃ f : Fin n → Fin m,
      (∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) ∧
      (∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → ¬ T (f a) (f b) (f c)) := by
    by_contra hno
    push Not at hno
    let ind4 : (Fin n → Fin m) → ℕ := fun f =>
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
          @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
        else 0
    let ind3 : (Fin n → Fin m) → ℕ := fun f =>
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        if a ≠ b ∧ b ≠ c ∧ a ≠ c then
          if T (f a) (f b) (f c) then 1 else 0
        else 0
    have hge1 : ∀ f : Fin n → Fin m, 1 ≤ ind4 f + ind3 f := by
      intro f
      by_cases h1 : ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)
      · rcases hno f h1 with ⟨a, b, c, hab, hbc, hac, hT⟩
        have hle : 1 ≤ ind3 f := by
          have hterm : (if a ≠ b ∧ b ≠ c ∧ a ≠ c then if T (f a) (f b) (f c) then 1 else 0 else 0) = 1 := by
            simp [hab, hbc, hac, hT]
          rw [← hterm]
          dsimp only [ind3]
          refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b : Fin n, ∑ c : Fin n,
            if a ≠ b ∧ b ≠ c ∧ a ≠ c then if T (f a) (f b) (f c) then 1 else 0 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
          refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ c : Fin n,
            if a ≠ b ∧ b ≠ c ∧ a ≠ c then if T (f a) (f b) (f c) then 1 else 0 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
          exact Finset.single_le_sum (f := fun c =>
            if a ≠ b ∧ b ≠ c ∧ a ≠ c then if T (f a) (f b) (f c) then 1 else 0 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        omega
      · push Not at h1
        rcases h1 with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hbad⟩
        have hle : 1 ≤ ind4 f := by
          have hterm : (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
              @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
            else 0) = 1 := by
            have hnot : ¬ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) := fun h => hbad h.1 h.2
            simp [hab, hac, had, hbc, hbd, hcd, hnot]
          rw [← hterm]
          dsimp only [ind4]
          refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
              @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
            else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
          refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ c : Fin n, ∑ d : Fin n,
            if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
              @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
            else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))
          refine le_trans ?_ (Finset.single_le_sum (f := fun c => ∑ d : Fin n,
            if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
              @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
            else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
          exact Finset.single_le_sum (f := fun d =>
            if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
              @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
            else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ d)
        omega
    have htotal : m ^ n ≤ (∑ f : Fin n → Fin m, ind4 f) + (∑ f : Fin n → Fin m, ind3 f) := by
      have hcard : m ^ n = ∑ _f : Fin n → Fin m, (1 : ℕ) := by
        simp [Fintype.card_fin]
      rw [hcard, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun f _ => hge1 f
    have hsum4 : ∑ f : Fin n → Fin m, ind4 f ≤ n ^ 4 * (bad4 * m ^ (n - 4)) := by
      dsimp only [ind4]
      rw [Finset.sum_comm]
      have hstep : ∀ a : Fin n,
          ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ f : Fin n → Fin m,
            (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
              @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
            else 0) ≤ n ^ 3 * (bad4 * m ^ (n - 4)) := by
        intro a
        have hb : ∀ b : Fin n,
            ∑ c : Fin n, ∑ d : Fin n, ∑ f : Fin n → Fin m,
              (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
                @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
              else 0) ≤ n ^ 2 * (bad4 * m ^ (n - 4)) := by
          intro b
          have hc : ∀ c : Fin n,
              ∑ d : Fin n, ∑ f : Fin n → Fin m,
                (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
                  @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
                else 0) ≤ n * (bad4 * m ^ (n - 4)) := by
            intro c
            calc ∑ d : Fin n, ∑ f : Fin n → Fin m,
                  (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
                    @ite ℕ (P (f a) (f b) ∧ G (f a) (f b) (f c) (f d)) (Classical.propDecidable _) 0 1
                  else 0)
                ≤ ∑ _d : Fin n, (bad4 * m ^ (n - 4)) := by
                  refine Finset.sum_le_sum fun d _ => ?_
                  by_cases hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
                  · simp_rw [if_pos hdist]
                    rcases hdist with ⟨hab, hac, had, hbc, hbd, hcd⟩
                    rw [sum_eval_four a b c d hab hac had hbc hbd hcd
                      (fun i j k l => @ite ℕ (P i j ∧ G i j k l) (Classical.propDecidable _) 0 1)]
                  · simp [hdist]
              _ = n * (bad4 * m ^ (n - 4)) := by
                  simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          calc ∑ c : Fin n, ∑ d : Fin n, ∑ f : Fin n → Fin m, _
              ≤ ∑ _c : Fin n, (n * (bad4 * m ^ (n - 4))) := Finset.sum_le_sum fun c _ => hc c
            _ = n ^ 2 * (bad4 * m ^ (n - 4)) := by
                simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
                ring
        calc ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ f : Fin n → Fin m, _
            ≤ ∑ _b : Fin n, (n ^ 2 * (bad4 * m ^ (n - 4))) := Finset.sum_le_sum fun b _ => hb b
          _ = n ^ 3 * (bad4 * m ^ (n - 4)) := by
              simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
              ring
      calc ∑ a : Fin n, ∑ f : Fin n → Fin m, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, _
          = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ f : Fin n → Fin m, _ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
        _ ≤ ∑ _a : Fin n, (n ^ 3 * (bad4 * m ^ (n - 4))) := Finset.sum_le_sum fun a _ => hstep a
        _ = n ^ 4 * (bad4 * m ^ (n - 4)) := by
            simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            ring
    have hsum3 : ∑ f : Fin n → Fin m, ind3 f ≤ n ^ 3 * (bad3 * m ^ (n - 3)) := by
      dsimp only [ind3]
      rw [Finset.sum_comm]
      have hstep : ∀ a : Fin n,
          ∑ b : Fin n, ∑ c : Fin n, ∑ f : Fin n → Fin m,
            (if a ≠ b ∧ b ≠ c ∧ a ≠ c then if T (f a) (f b) (f c) then 1 else 0 else 0) ≤
            n ^ 2 * (bad3 * m ^ (n - 3)) := by
        intro a
        have hb : ∀ b : Fin n,
            ∑ c : Fin n, ∑ f : Fin n → Fin m,
              (if a ≠ b ∧ b ≠ c ∧ a ≠ c then if T (f a) (f b) (f c) then 1 else 0 else 0) ≤
              n * (bad3 * m ^ (n - 3)) := by
          intro b
          calc ∑ c : Fin n, ∑ f : Fin n → Fin m,
                (if a ≠ b ∧ b ≠ c ∧ a ≠ c then if T (f a) (f b) (f c) then 1 else 0 else 0)
              ≤ ∑ _c : Fin n, (bad3 * m ^ (n - 3)) := by
                refine Finset.sum_le_sum fun c _ => ?_
                by_cases hdist : a ≠ b ∧ b ≠ c ∧ a ≠ c
                · simp_rw [if_pos hdist]
                  rcases hdist with ⟨hab, hbc, hac⟩
                  rw [sum_eval_three a b c hab hac hbc (fun i j k => if T i j k then 1 else 0)]
                · simp [hdist]
            _ = n * (bad3 * m ^ (n - 3)) := by
                simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        calc ∑ b : Fin n, ∑ c : Fin n, ∑ f : Fin n → Fin m, _
            ≤ ∑ _b : Fin n, (n * (bad3 * m ^ (n - 3))) := Finset.sum_le_sum fun b _ => hb b
          _ = n ^ 2 * (bad3 * m ^ (n - 3)) := by
              simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
              ring
      calc ∑ a : Fin n, ∑ f : Fin n → Fin m, ∑ b : Fin n, ∑ c : Fin n, _
          = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ f : Fin n → Fin m, _ := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
        _ ≤ ∑ _a : Fin n, (n ^ 2 * (bad3 * m ^ (n - 3))) := Finset.sum_le_sum fun a _ => hstep a
        _ = n ^ 3 * (bad3 * m ^ (n - 3)) := by
            simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
            ring
    have hpow3 : m ^ (n - 3) = m * m ^ (n - 4) := by
      have hsub : n - 3 = (n - 4) + 1 := by omega
      rw [hsub, pow_succ, mul_comm]
    have hpow4 : m ^ 4 * m ^ (n - 4) = m ^ n := by
      rw [← pow_add]
      congr 1
      omega
    have hlt : n ^ 4 * (bad4 * m ^ (n - 4)) + n ^ 3 * (bad3 * m ^ (n - 3)) < m ^ n := by
      rw [hpow3, ← hpow4]
      have heq : n ^ 4 * (bad4 * m ^ (n - 4)) + n ^ 3 * (bad3 * (m * m ^ (n - 4))) =
          (n ^ 4 * bad4 + n ^ 3 * bad3 * m) * m ^ (n - 4) := by ring
      rw [heq]
      exact Nat.mul_lt_mul_of_pos_right harith (pow_pos hm (n - 4))
    omega
  rcases hex with ⟨f, hf1, hf2⟩
  refine ⟨f, ?_, hf2, fun i j k l hij hik hil hjk hjl hkl => (hf1 i j k l hij hik hil hjk hjl hkl).2⟩
  intro i j hij
  have hcard2 : 2 ≤ ((Finset.univ.erase i).erase j).card := by
    have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
    have hj : j ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hcard2) with ⟨k, hk, l, hl, hkl⟩
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
  have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
  exact (hf1 i j k l hij hki.symm hli.symm hkj.symm hlj.symm hkl).1
