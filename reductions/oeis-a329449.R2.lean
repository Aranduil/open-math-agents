import OMAStatements.S_oeis_a329449

-- Reduction oeis-a329449.R2 of M. F. Hasler's prime sums problem
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A329449 (idea of Eric Angelini).
-- Statement by Sudharsan Rajendiran. The prefix lemmas below use
-- @perturbedmuffin's R1, https://github.com/lefttosolve2/open-math-agents/pull/305702.
-- Thanks to @wzwzwz9394 for the idea of building layers from pools
-- of common neighbors and to @theopavlove for the parity discussion.

namespace OMA.R_oeis_a329449_R2
open OMA.S_oeis_a329449

-- The pair may be selected after the pool U is given. On paper this
-- follows from Maynard, Small gaps between primes, Propositions 4.2–4.3,
-- https://arxiv.org/abs/1311.4600: take K large elements of U congruent
-- modulo K! to get an admissible tuple, then keep a recurring pair.
def H1 : Prop :=
  ∀ U : ℕ → Prop, (∀ b : ℕ, ∃ z : ℕ, b < z ∧ U z) →
    ∀ b : ℕ, ∃ x y : ℕ, b < x ∧ x < y ∧ U x ∧ U y ∧
      ∀ c : ℕ, ∃ z : ℕ, c < z ∧ (x+z).Prime ∧ (y+z).Prime

-- The six incident sums at sites of arbitrarily large value repeat
-- the primality indicators obtained by substituting any fixed m.
def H2 : Prop :=
  Valid a → ∀ m B : ℕ, ∃ i : ℕ, 3 ≤ i ∧ B < a i ∧
    ∀ j : ℕ, j ≠ i → j ≤ i+3 → i ≤ j+3 →
      ((m + a j).Prime ↔ (a i + a j).Prime)

lemma shared (x y z : ℕ) (hx : 2 < x) (hy : 2 < y)
    (h : (x+z).Prime) (h' : (y+z).Prime) : ¬ (x+y).Prime := by
  intro hp
  have := h.eq_two_or_odd
  have e := h'.eq_two_or_odd
  have f := hp.eq_two_or_odd
  omega

-- Choose successive pairs above all previous entries. A four-term window
-- meets two or three layers according to the parity of its first index.
lemma layers (h : H1) : Extendable [] := by
  let T := {p : ℕ × ℕ // 2 < p.1 ∧ p.1 < p.2 ∧
    ∀ c : ℕ, ∃ z : ℕ, c < z ∧ (p.1+z).Prime ∧ (p.2+z).Prime}
  obtain ⟨x,y,hx,hy,_,_,hu⟩ := h (fun _ => True)
    (fun b => ⟨b+1, by omega, trivial⟩) 2
  let start : T := ⟨(x,y),hx,hy,hu⟩
  have extend (p : T) : ∃ q : T, p.val.2 < q.val.1 ∧
      ((p.val.1+q.val.1).Prime ∧ (p.val.2+q.val.1).Prime) ∧
      ((p.val.1+q.val.2).Prime ∧ (p.val.2+q.val.2).Prime) := by
    obtain ⟨u,v,huv,hv,fu,fv,hnew⟩ := h
      (fun z => (p.val.1+z).Prime ∧ (p.val.2+z).Prime) p.property.2.2 p.val.2
    have hbig := p.property.1.trans (p.property.2.1.trans huv)
    exact ⟨⟨(u,v),hbig,hv,hnew⟩,huv,fu,fv⟩
  choose g hg using extend
  let L (k : ℕ) := g^[k] start
  let X (k : ℕ) := (L k).val.1
  let Y (k : ℕ) := (L k).val.2
  have large (k : ℕ) : 2 < X k := (L k).property.1
  have within (k : ℕ) : X k < Y k := (L k).property.2.1
  have cross (k : ℕ) : Y k < X (k+1) ∧
      ((X k+X (k+1)).Prime ∧ (Y k+X (k+1)).Prime) ∧
      ((X k+Y (k+1)).Prime ∧ (Y k+Y (k+1)).Prime) := by
    have eq : L (k+1) = g (L k) := Function.iterate_succ_apply' g k start
    dsimp only [X, Y]
    rw [eq]
    exact hg (L k)
  have same (k : ℕ) : ¬ (X k+Y k).Prime :=
    shared _ _ _ (large k) ((large k).trans (within k))
      (cross k).2.1.1 (cross k).2.1.2
  let f (n : ℕ) := if n%2=0 then X (n/2) else Y (n/2)
  have ev (k : ℕ) : f (2*k) = X k := by
    dsimp only [f]
    rw [if_pos (by omega), show 2*k/2 = k by omega]
  have od (k : ℕ) : f (2*k+1) = Y k := by
    dsimp only [f]
    rw [if_neg (by omega), show (2*k+1)/2 = k by omega]
  have cases2 (n : ℕ) : ∃ k : ℕ, n = 2*k ∨ n = 2*k+1 := ⟨n/2, by omega⟩
  have strict : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    obtain ⟨k,rfl|rfl⟩ := cases2 n
    · rw [ev k, od k]
      exact within k
    · rw [od k, show 2*k+1+1 = 2*(k+1) by omega, ev (k+1)]
      exact (cross k).1
  refine ⟨f, ⟨strict.injective, ?_⟩, by simp⟩
  intro n
  obtain ⟨k,rfl|rfl⟩ := cases2 n
  · rw [show 2*k+2 = 2*(k+1) by omega, show 2*k+3 = 2*(k+1)+1 by omega,
        ev k, od k, ev (k+1), od (k+1)]
    simp [primeSums, same k, same (k+1), (cross k).2.1.1, (cross k).2.1.2,
      (cross k).2.2.1, (cross k).2.2.2]
  · rw [show 2*k+1+1 = 2*(k+1) by omega, show 2*k+1+2 = 2*(k+1)+1 by omega,
        show 2*k+1+3 = 2*(k+2) by omega, od k, ev (k+1), od (k+1), ev (k+2)]
    have outer : ¬ (Y k+X (k+2)).Prime :=
      shared _ _ (X (k+1)) ((large k).trans (within k)) (large (k+2))
        (cross k).2.1.2 (by rw [Nat.add_comm]; exact (cross (k+1)).2.1.1)
    simp [primeSums, outer, same (k+1), (cross k).2.1.2, (cross k).2.2.2,
      (cross (k+1)).2.1.1, (cross (k+1)).2.1.2]

-- Prefix facts adapted from @perturbedmuffin, PR 305702.
lemma terms_length : ∀ k, (terms k).length = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_prefix : ∀ {k m : ℕ}, k ≤ m → terms k <+: terms m := by
  intro k m h
  induction m with
  | zero => simp [Nat.le_zero.1 h]
  | succ m ih =>
    rcases Nat.lt_or_ge k (m + 1) with hk | hk
    · exact (ih (Nat.lt_succ_iff.1 hk)).trans (by simp [terms])
    · have hkm : k = m + 1 := le_antisymm h hk
      subst hkm
      exact List.prefix_rfl

lemma getD_of_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {n : ℕ} (hn : n < l₁.length) :
    l₂.getD n 0 = l₁.getD n 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hn]

/-- Extendability propagates along the construction: the witnessing sequence's own next value is
a legal continuation, so the set whose infimum defines the next term is nonempty. -/
lemma extendable_terms (h1 : Extendable []) : ∀ k, Extendable (terms k) := by
  intro k
  induction k with
  | zero => exact h1
  | succ k ih =>
    obtain ⟨f, hf, hfa⟩ := ih
    have hmem : f k ∈ {m : ℕ | Extendable (terms k ++ [m])} := by
      refine ⟨f, hf, ?_⟩
      intro i hi
      rw [List.length_append, terms_length] at hi
      simp only [List.length_singleton] at hi
      rcases Nat.lt_or_ge i k with hik | hik
      · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hik)]
        exact hfa i (by rw [terms_length]; exact hik)
      · have hik' : i = k := by omega
        subst hik'
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [terms_length]), terms_length]
        simp
    exact Nat.sInf_mem ⟨f k, hmem⟩

lemma a_eq {n k : ℕ} (hn : n < k) : (terms k).getD n 0 = a n := by
  rw [a]
  exact getD_of_prefix (terms_prefix hn) (by rw [terms_length]; omega)

lemma valid_a (h : Extendable []) : Valid a := by
  have witness (k : ℕ) : ∃ f, Valid f ∧ ∀ i < k, f i = a i := by
    obtain ⟨f,hf,agree⟩ := extendable_terms h k
    refine ⟨f,hf,fun i hi => ?_⟩
    exact (agree i (by rw [terms_length]; exact hi)).trans (a_eq hi)
  constructor
  · intro i j eq
    obtain ⟨f,hf,agree⟩ := witness (i+j+1)
    apply hf.1
    rw [agree i (by omega), agree j (by omega), eq]
  · intro i
    obtain ⟨f,hf,agree⟩ := witness (i+4)
    have e := hf.2 i
    rw [agree i (by omega), agree (i+1) (by omega),
        agree (i+2) (by omega), agree (i+3) (by omega)] at e
    exact e

lemma least_at (f : ℕ → ℕ) (hf : Valid f) (k : ℕ)
    (agree : ∀ i < k, f i = a i) : a k ≤ f k := by
  have hm : Extendable (terms k ++ [f k]) := by
    refine ⟨f, hf, ?_⟩
    intro i hi
    rw [List.length_append, terms_length, List.length_singleton] at hi
    by_cases h : i < k
    · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact h), a_eq h]
      exact agree i h
    · have e : i = k := by omega
      subst i
      rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [terms_length]), terms_length]
      simp
  rw [a, terms, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [terms_length]), terms_length]
  simpa using (Nat.sInf_le (s := {m : ℕ | Extendable (terms k ++ [m])}) (m := f k) hm)

lemma count_head (x : ℕ) (l : List ℕ) :
    ((x::l).filter (fun u => decide u.Prime)).length =
      (l.filter (fun u => decide u.Prime)).length + (if x.Prime then 1 else 0) := by
  by_cases h : x.Prime <;> simp [h]

-- Replacing one entry preserves every pair's primality in every window,
-- so the entire modified sequence witnesses extendibility.
lemma replace_one (ha : Valid a) (m i : ℕ) (miss : ∀ n, a n ≠ m)
    (matches_at : ∀ j : ℕ, j ≠ i → j ≤ i+3 → i ≤ j+3 →
      ((m + a j).Prime ↔ (a i + a j).Prime)) : a i ≤ m := by
  let f (n : ℕ) := if n = i then m else a n
  have pair (u v : ℕ) (lt : u < v) (near : v ≤ u+3) :
      (f u + f v).Prime ↔ (a u + a v).Prime := by
    by_cases hu : u = i
    · subst u
      rw [show f i = m by simp [f], show f v = a v by simp [f, lt.ne']]
      exact matches_at v lt.ne' near (by omega)
    by_cases hv : v = i
    · subst v
      rw [show f i = m by simp [f], show f u = a u by simp [f, hu],
          Nat.add_comm (a u) m, Nat.add_comm (a u) (a i)]
      exact matches_at u hu (by omega) near
    simp [f, hu, hv]
  have hf : Valid f := by
    constructor
    · intro u v eq
      by_cases hu : u = i
      · by_cases hv : v = i
        · exact hu.trans hv.symm
        · simp only [f, if_pos hu, if_neg hv] at eq
          exact False.elim (miss v eq.symm)
      by_cases hv : v = i
      · simp only [f, if_neg hu, if_pos hv] at eq
        exact False.elim (miss u eq)
      apply ha.1
      simpa [f, hu, hv] using eq
    · intro n
      apply Eq.trans _ (ha.2 n)
      simp only [primeSums, count_head, pair n (n+1) (by omega) (by omega),
        pair n (n+2) (by omega) (by omega), pair n (n+3) (by omega) (by omega),
        pair (n+1) (n+2) (by omega) (by omega), pair (n+1) (n+3) (by omega) (by omega),
        pair (n+2) (n+3) (by omega) (by omega)]
  have le := least_at f hf i (fun n hn => by simp [f, hn.ne])
  simpa [f] using le

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329449.main := by
  intro h1 h2
  have ha := valid_a (layers h1)
  refine ⟨ha.1, ?_⟩
  intro m
  by_contra miss
  obtain ⟨i,_,high,agree⟩ := h2 ha m m
  exact high.not_ge (replace_one ha m i (fun n eq => miss ⟨n,eq⟩) agree)

end OMA.R_oeis_a329449_R2

