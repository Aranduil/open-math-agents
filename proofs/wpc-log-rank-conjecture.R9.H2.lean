import OMAReductions.R_wpc_log_rank_conjecture_R9

-- Shorter proof sent by @s618392, adapted from the merged proof of the same statement at wpc-log-rank-conjecture.R7.H2.

-- Step wpc-log-rank-conjecture.R7.H2: hypothesis H2 of reduction wpc-log-rank-conjecture.R7
-- Credit: @survexman for the full R6.H2 proof (PR #300335).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a4efeb2a8b1c518b49863d2601a1a0cfb8926a1/proofs/wpc-log-rank-conjecture.R6.H2.lean
-- Adapted to @zxcipo753's R7.H2 (https://github.com/lefttosolve2/open-math-agents/pull/288410).
-- The two H2 definitions coincide and use @Dugongue's shared Protocol and commComplexity.
-- Aho-Ullman-Yannakakis by halving the live set of 0-rectangles: Alice (then Bob) names a
-- 1-rectangle through x (resp. y) meeting at most half of the live 0-rectangles in rows
-- (resp. columns); if neither can, f = 0. Depth (b+1)(2b+2).


section

open OMA.S_wpc_log_rank_conjecture

-- One message of the player who sees `π x y` and owns the nodes `N`: the index of the first
-- `r ∈ W` with `p`, sent bit by bit (`b + 1` bits); then `C r`, or `F` if there is none.
theorem auy_send {X Y Z R : Type} (π : X → Y → Z)
    (N : (Z → Bool) → Protocol X Y → Protocol X Y → Protocol X Y)
    (hN : ∀ a p q, (N a p q).depth = max p.depth q.depth + 1 ∧
      ∀ x y, (N a p q).eval x y = if a (π x y) then q.eval x y else p.eval x y)
    (W : List R) (p : Z → R → Prop) (b D : ℕ) (hW : W.length ≤ 2 ^ b)
    (F : Protocol X Y) (C : R → Protocol X Y) (hF : F.depth ≤ D) (hC : ∀ r, (C r).depth ≤ D) :
    ∃ Q : Protocol X Y, Q.depth ≤ b + 1 + D ∧ ∀ x y t,
      (∀ r, p (π x y) r → (C r).eval x y = t) →
        ((∀ r ∈ W, ¬p (π x y) r) → F.eval x y = t) → Q.eval x y = t := by
  classical
  have key : ∀ (g : Z → ℕ) k (h : ℕ → Protocol X Y), (∀ i, (h i).depth ≤ D) →
      ∃ Q : Protocol X Y, Q.depth ≤ k + D ∧ ∀ x y, Q.eval x y = (h (g (π x y) % 2 ^ k)).eval x y := by
    intro g k
    induction k with
    | zero => exact fun h hh => ⟨h 0, by simp [hh], by simp [Nat.mod_one]⟩
    | succ k ih =>
      intro h hh
      obtain ⟨P, h1, e1⟩ := ih h hh
      obtain ⟨Q, h2, e2⟩ := ih (fun i => h (i + 2 ^ k)) fun i => hh _
      refine ⟨N (g · / 2 ^ k % 2 = 1) P Q, by rw [(hN _ _ _).1]; omega, fun x y => ?_⟩
      rw [(hN _ _ _).2, Nat.mod_pow_succ]
      obtain h0 | h0 := Nat.mod_two_eq_zero_or_one (g (π x y) / 2 ^ k) <;> simp [h0, e1, e2]
  obtain ⟨Q, hQ, e⟩ := key (fun z => W.findIdx (p z ·)) (b + 1) (fun i => W[i]?.elim F C)
    fun i => by cases W[i]? <;> simp [*]
  refine ⟨Q, hQ, fun x y t h1 h2 => ?_⟩
  simp only [e, Nat.mod_eq_of_lt ((List.findIdx_le_length.trans hW).trans_lt
    (Nat.pow_lt_pow_succ one_lt_two)), ← List.find?_eq_getElem?_findIdx]
  rcases h : W.find? (p (π x y) ·) with _ | r
  · exact h2 (by simpa using h)
  · exact h1 r (by simpa using List.find?_some h)

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R9.H2 := by
  intro X Y _ _ _ _ f b W Z hW hWc hZ hZc hWb hZb
  have main : ∀ n, ∀ Z' ⊆ Z, ∃ P : Protocol X Y, P.depth ≤ n * (2 * b + 2) ∧
      (Z'.card < 2 ^ n → ∀ x y, (f x y = false → ∃ R ∈ Z', x ∈ R.1 ∧ y ∈ R.2) →
        P.eval x y = f x y) := by
    intro n
    induction n with
    | zero =>
      intro Z' _
      refine ⟨.leaf true, bot_le, fun hc x y hinv => ?_⟩
      cases hf : f x y
      · obtain ⟨R, hR, -⟩ := hinv hf
        simp_all
      · rfl
    | succ n ih =>
      intro Z' hZ'
      choose C hCd hCe using ih
      let A (R : Finset X × Finset Y) := Z'.filter (∃ a ∈ R.1, a ∈ ·.1)
      let B (R : Finset X × Finset Y) := Z'.filter (∃ a ∈ R.2, a ∈ ·.2)
      obtain ⟨QB, hQBd, hQBe⟩ := auy_send (fun _ => id) .bob
        (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) W.toList (fun y R => y ∈ R.2 ∧ 2 * (B R).card ≤ Z'.card)
        b _ (by simpa) (.leaf false)
        (fun R => C (B R) ((Z'.filter_subset _).trans hZ')) bot_le (fun R => hCd _ _)
      obtain ⟨QA, hQAd, hQAe⟩ := auy_send (fun x _ => x) .alice
        (fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩) W.toList (fun x R => x ∈ R.1 ∧ 2 * (A R).card ≤ Z'.card)
        b _ (by simpa) QB
        (fun R => C (A R) ((Z'.filter_subset _).trans hZ')) hQBd
        (fun R => le_add_left (hCd _ _))
      refine ⟨QA, by linarith, fun hc x y hinv => ?_⟩
      rw [pow_succ] at hc
      have go : ∀ T (hT : T ⊆ Z), 2 * T.card ≤ Z'.card →
          (∀ Q ∈ Z', x ∈ Q.1 → y ∈ Q.2 → Q ∈ T) → (C T hT).eval x y = f x y :=
        fun T hT h H => hCe T hT (by omega) x y fun hf =>
          let ⟨Q, hQ, hx, hy⟩ := hinv hf
          ⟨Q, H Q hQ hx hy, hx, hy⟩
      refine hQAe _ _ _ (fun R ⟨hx, h⟩ => go _ _ h fun Q hQ hQx _ => Finset.mem_filter.2
        ⟨hQ, x, hx, hQx⟩) fun hnA => ?_
      refine hQBe _ _ _ (fun R ⟨hy, h⟩ => go _ _ h fun Q hQ _ hQy => Finset.mem_filter.2
        ⟨hQ, y, hy, hQy⟩) fun hnB => ?_
      cases hf : f x y
      · rfl
      obtain ⟨S, hS, hxS, hyS⟩ := hWc x y hf
      have : (A S).card + (B S).card ≤ Z'.card := by
        rw [← Finset.card_union_of_disjoint]
        · exact Finset.card_le_card (sup_le (Z'.filter_subset _) (Z'.filter_subset _))
        · exact Finset.disjoint_filter.2 fun Q hQ ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩ =>
            Bool.false_ne_true ((hZ Q (hZ' hQ) x hx' y hy').symm.trans (hW S hS x hx y hy))
      have hS' := Finset.mem_toList.2 hS
      exact (hnA S hS' ⟨hxS, not_not.1 fun h => hnB S hS' ⟨hyS, by omega⟩⟩).elim
  obtain ⟨P, hd, he⟩ := main (b + 1) Z subset_rfl
  exact le_trans (Nat.sInf_le ⟨P, rfl, fun x y =>
    he (hZb.trans_lt (Nat.pow_lt_pow_succ one_lt_two)) x y (hZc x y)⟩) (hd.trans (by nlinarith))

end
