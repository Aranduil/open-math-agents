import OMAStatements.S_mo_359628
-- Credit: @Qwert-ly

open OMA.S_mo_359628 Gun Action Player

noncomputable section

private def hit : Gun → ℝ
  | g1 => 1 / 19
  | g2 => 1 / 10
  | g3 => 3 / 22

-- Expected value for p when g shoots its more dangerous opponent.
private def shot (g p : Gun) (v : ℝ) : ℝ :=
  match g with
  | g1 => (if p = g1 then 9 / 532 else if p = g2 then 1 / 28 else 0) + 18 / 19 * v
  | g2 => (if p = g2 then 9 / 140 else if p = g1 then 1 / 28 else 0) + 9 / 10 * v
  | g3 => (if p = g3 then 81 / 836 else if p = g1 then 3 / 76 else 0) + 19 / 22 * v

private def rank : Gun → ℕ
  | g1 => 1
  | g2 => 2
  | g3 => 3

-- A miss resets the pass count. The first subsequent shot may come
-- from any of the three guns, or three passes may end the game.
private def options (p g h i : Gun) (x y z : ℝ) : Prop :=
  x = shot g p y ∨ rank h ≤ rank p ∧
    (x = shot g p z ∨ rank i ≤ rank p ∧ (x = shot g p x ∨ x = shot g p 0))

private lemma dominates (a b c : Gun) (x y z : ℝ)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (u : options a a b c x y z) (v : options a b c a y z x) (w : options a c a b z x y) :
    0 < x ∧ y < x ∧ (rank b ≤ rank a → z < x) := by
  cases a <;> cases b <;> cases c <;> try contradiction
  all_goals norm_num [options, rank, shot] at u v w ⊢
  all_goals grind (splits := 15)

private abbrev Turn := Fin 3
private def succT (t : Turn) := t + 1

private lemma cycle (t : Turn) : succT (succT (succT t)) = t := by
  fin_cases t <;> rfl

private lemma distinct {f : Turn → Gun} (hf : Function.Injective f) (t : Turn) :
    f t ≠ f (succT t) ∧ f (succT t) ≠ f (succT (succT t)) ∧ f (succT (succT t)) ≠ f t := by
  simp only [ne_eq, hf.eq_iff]
  fin_cases t <;> decide

-- Eliminate passing in descending order of gun strength.
private lemma forced (D : Player → Gun) (o : Turn ≃ Player)
    (V : Turn → Turn → Player → ℝ)
    (hf : Function.Injective (D ∘ o))
    (S : Turn → Player → ℝ)
    (hs : ∀ t p, S t p = shot (D (o t)) (D p) (V (succT t) 0 p))
    (opt : ∀ t k, S t (o t) ≤ V t k (o t))
    (step : ∀ t k, (∀ p, V t k p = S t p) ∨
      ∀ p, V t k p = if k = 2 then 0 else V (succT t) (k + 1) p) :
    ∀ t k p, V t k p = S t p := by
  let f := D ∘ o
  intro t
  induction hd : 3 - rank (f t) using Nat.strong_induction_on generalizing t with
  | h d ih =>
    let p := o t
    have alt (i k) : V i k p = S i p ∨ rank (f i) ≤ rank (f t) ∧
        V i k p = if k = 2 then 0 else V (succT i) (k + 1) p := by
      by_cases h : rank (f i) ≤ rank (f t)
      · exact (step i k).imp (· p) (fun e => ⟨h, e p⟩)
      have ht : rank (f t) ≤ 3 := by cases f t <;> decide
      have hi : rank (f i) ≤ 3 := by cases f i <;> decide
      exact .inl (ih _ (show 3 - rank (f i) < d by omega) i rfl k p)
    have eqn (i) : options (f t) (f i) (f (succT i)) (f (succT (succT i)))
        (S i p) (S (succT i) p) (S (succT (succT i)) p) := by
      unfold options
      have E := hs i p
      rcases alt (succT i) 0 with h | ⟨r,h⟩
      · exact .inl (by rw [h] at E; exact E)
      refine .inr ⟨r, ?_⟩
      change V (succT i) 0 p = V (succT (succT i)) 1 p at h
      rw [h] at E
      rcases alt (succT (succT i)) 1 with j | ⟨s,j⟩
      · exact .inl (by rw [j] at E; exact E)
      refine .inr ⟨s, ?_⟩
      change V (succT (succT i)) 1 p = V (succT (succT (succT i))) 2 p at j
      rw [j, cycle] at E
      rcases alt i 2 with l | ⟨_,l⟩
      · exact .inl (by rw [l] at E; exact E)
      · exact .inr (by rw [l] at E; exact E)
    obtain ⟨ab,bc,ca⟩ := distinct hf t
    have v := eqn (succT t)
    have w := eqn (succT (succT t))
    simp only [cycle] at v w
    obtain ⟨hx,hy,hz⟩ := dominates _ _ _ _ _ _ ab bc ca (eqn t) v w
    intro k
    rcases step t k with e | e
    · exact e
    exfalso
    have h : S t p ≤ V t k p := opt t k
    rw [e p] at h
    split at h
    · exact hx.not_ge h
    rcases alt (succT t) (k + 1) with j | ⟨r,j⟩
    · exact hy.not_ge (h.trans_eq j)
    rw [j] at h
    split at h
    · exact hx.not_ge h
    have hk : k + 1 + 1 = 2 := by fin_cases k <;> first | rfl | contradiction
    rw [hk] at h
    rcases alt (succT (succT t)) 2 with l | ⟨_,l⟩
    · exact (hz r).not_ge (h.trans_eq l)
    · exact hx.not_ge (h.trans_eq l)

private def aim (b c : Gun) : Action :=
  if rank b < rank c then shootPrev else shootNext

private def gain (a b c : Gun) (s : Action) (p : Gun) (v : ℝ) :=
  let q := if s = shootPrev then b else c
  hit a * (if p = q then duel (hit q) (hit a)
    else if p = a then 1 - duel (hit q) (hit a) else 0) + (1 - hit a) * v

private lemma best (a b c p : Gun) (v : ℝ)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    gain a b c (aim b c) p v = shot a p v := by
  cases a <;> cases b <;> cases c <;> try contradiction
  all_goals cases p <;> simp [gain, aim, rank, hit, duel, shot] <;> norm_num

private lemma worse (a b c : Gun) (s : Action) (v : ℝ)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (hp : s ≠ pass) (hs : s ≠ aim b c) :
    gain a b c s a v < shot a a v := by
  cases a <;> cases b <;> cases c <;> try contradiction
  all_goals cases s <;> first | contradiction | exact (hs rfl).elim |
    (simp [gain, hit, duel, shot]; norm_num)

private def policy (f : Turn → Gun) (t : Turn) :=
  aim (f (succT t)) (f (succT (succT t)))

private lemma shooting {D : Player → Gun} (hd : Function.Injective D)
    (o : Turn ≃ Player) (V : Turn → Turn → Player → ℝ) (t k : Turn) :
    (∀ p, actionPayoff hit D o V t k (policy (D ∘ o) t) p =
      shot (D (o t)) (D p) (V (succT t) 0 p)) ∧
    ∀ s, s ≠ pass → s ≠ policy (D ∘ o) t →
      actionPayoff hit D o V t k s (o t) < shot (D (o t)) (D (o t)) (V (succT t) 0 (o t)) := by
  obtain ⟨ab,bc,ca⟩ := distinct (hd.comp o.injective) t
  have h (s : Action) (hs : s ≠ pass) (p : Player) :
      actionPayoff hit D o V t k s p =
        gain (D (o t)) (D (o (succT t))) (D (o (succT (succT t)))) s (D p) (V (succT t) 0 p) := by
    have e : succT (succT t) = t + 2 := by fin_cases t <;> rfl
    rw [e]
    cases s <;> first | contradiction | simp [actionPayoff, gain, hd.eq_iff, succT]
  constructor
  · intro p
    rw [h _ (by unfold policy aim; split <;> decide)]
    exact best _ _ _ _ _ ab bc ca
  · intro s hp hs
    rw [h s hp]
    exact worse _ _ _ _ _ ab bc ca hp hs

-- Rows are indexed by the current and next guns. Columns are g1, g2, g3.
private def row (x y z : ℝ) : Gun → ℝ
  | g1 => x
  | g2 => y
  | g3 => z

private def value : Gun → Gun → Gun → ℝ
  | g1, g2 => row (23463 / 73283) (2827 / 7714) (6561 / 20938)
  | g2, g3 => row (1411 / 4408) (81 / 232) (729 / 2204)
  | g3, g1 => row (4875 / 15428) (257 / 812) (405 / 1102)
  | g1, g3 => row (23220 / 73283) (68 / 203) (3645 / 10469)
  | g3, g2 => row (9769 / 30856) (513 / 1624) (405 / 1102)
  | g2, g1 => row (94061 / 293132) (297 / 812) (6561 / 20938)
  | _, _ => fun _ => 0

private lemma table (a b c p : Gun) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    value a b p = shot a p (value b c p) := by
  cases a <;> cases b <;> cases c <;> try contradiction
  all_goals cases p <;> simp [value, row, shot] <;> norm_num

private lemma passBound (a b c : Gun) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    0 ≤ value a b a ∧ value b c a ≤ value a b a := by
  cases a <;> cases b <;> cases c <;> try contradiction
  all_goals norm_num [value, row]

-- Every shot strictly contracts a positive maximal difference.
private lemma comparePay (f : Turn → Gun) (p : Gun) (X Y : Turn → ℝ)
    (hx : ∀ t, X t = shot (f t) p (X (succT t)))
    (hy : ∀ t, Y t = shot (f t) p (Y (succT t))) (t : Turn) : X t ≤ Y t := by
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => X j - Y j)
  have h := hi (succT i)
  have l := hi t
  have a := hx i
  have b := hy i
  cases e : f i <;> rw [e, shot] at a b <;> linarith

private def payoff (D : Player → Gun) (o : Turn ≃ Player) (t _ : Turn) (p : Player) :=
  value (D (o t)) (D (o (succT t))) (D p)

private lemma equilibrium {D : Player → Gun} (hd : Function.Injective D) (o : Turn ≃ Player) :
    IsTruelSPE hit D o (fun t _ => policy (D ∘ o) t) (payoff D o) ∧
    ∀ π V, IsTruelSPE hit D o π V → ∀ t k p, V t k p = payoff D o t k p := by
  have hf := hd.comp o.injective
  have recV (t k p) : payoff D o t k p =
      shot (D (o t)) (D p) (payoff D o (succT t) 0 p) := by
    obtain ⟨ab,bc,ca⟩ := distinct hf t
    exact table _ _ _ _ ab bc ca
  constructor
  · constructor
    · intro t k p
      rw [(shooting hd o _ t k).1, recV t k]
    · intro t k s
      by_cases hp : s = pass
      · subst s
        obtain ⟨ab,bc,ca⟩ := distinct hf t
        have h := passBound _ _ _ ab bc ca
        rw [actionPayoff]
        split
        · exact h.1
        · exact h.2
      rw [recV t k]
      by_cases ha : s = policy (D ∘ o) t
      · subst s
        exact ((shooting hd o _ t k).1 _).le
      exact ((shooting hd o _ t k).2 s hp ha).le
  · rintro π V ⟨bell,opt⟩
    let S := fun t p => shot (D (o t)) (D p) (V (succT t) 0 p)
    have lb (t k) : S t (o t) ≤ V t k (o t) :=
      ((shooting hd o V t k).1 _).symm.le.trans (opt t k _)
    have eqV : ∀ t k p, V t k p = S t p := by
      apply forced D o V hf S (fun _ _ => rfl) lb
      intro t k
      by_cases hp : π t k = pass
      · right
        intro p
        rw [bell t k, hp]
        rfl
      by_cases ha : π t k = policy (D ∘ o) t
      · left
        intro p
        rw [bell t k, ha]
        exact (shooting hd o V t k).1 p
      have h := lb t k
      rw [bell t k] at h
      exact ((shooting hd o V t k).2 _ hp ha).not_ge h |>.elim
    intro t k p
    have e : V t k p = V t 0 p := (eqV t k p).trans (eqV t 0 p).symm
    rw [e]
    let X := fun i => V i 0 p
    let Y := fun i => payoff D o i 0 p
    exact le_antisymm
      (comparePay (D ∘ o) (D p) X Y (fun i => eqV i 0 p) (fun i => recV i 0 p) t)
      (comparePay (D ∘ o) (D p) Y X (fun i => recV i 0 p) (fun i => eqV i 0 p) t)

private def acb : Turn ≃ Player where
  toFun
    | 0 => alice
    | 1 => carol
    | 2 => bob
  invFun
    | alice => 0
    | carol => 1
    | bob => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by cases p <;> rfl

-- With g3 Carol goes first and Alice second, breaking a tie.
-- Otherwise the other weak gun goes first and Carol second.
private def order (a b : Gun) :=
  if a = g3 then acb.trans (Equiv.swap alice bob)
  else if b = g3 then acb else acb.trans (Equiv.swap alice carol)

private def pick (a : Gun) := if a = g2 then g1 else g2

private lemma bound (a b p : Gun) :
    value a b p ≤ row (94061 / 293132) (2827 / 7714) (405 / 1102) p := by
  cases a <;> cases b <;> cases p <;> norm_num [value, row]

private lemma optimal (a b : Gun) (h : a ≠ b) (o : Turn ≃ Player) :
    payoff (assignOf a b) o 0 0 carol ≤ payoff (assignOf a b) (order a b) 0 0 carol := by
  refine (bound _ _ (otherGun a b)).trans ?_
  cases a <;> cases b <;> first | contradiction | exact le_rfl

private lemma injective (a b : Gun) (h : a ≠ b) : Function.Injective (assignOf a b) := by
  intro p q
  cases a <;> cases b <;> try contradiction
  all_goals cases p <;> cases q <;> decide

end

theorem OMA.solution : type_of% @OMA.S_mo_359628.main := by
  refine ⟨hit, fun a b _ o t _ => policy (assignOf a b ∘ o) t, fun a b _ => payoff (assignOf a b),
    fun a b _ => order a b, pick, by intro a; cases a <;> decide, g1,
    ?_, ?_, ?_, ?_, fun a b h => equilibrium (injective a b h), optimal, ?_, ?_, ?_, ?_⟩
  · norm_num [hit]
  · norm_num [hit]
  · norm_num [hit]
  · norm_num [hit]
  · intro a b h
    cases a <;> cases b <;> try contradiction
    all_goals simp [payoff, order, acb, Equiv.swap_apply_def, succT, pick, assignOf, otherGun, value, row] <;> norm_num
  · intro a
    cases a <;> simp [payoff, order, acb, Equiv.swap_apply_def, succT, pick, assignOf, otherGun, value, row] <;> norm_num
  · change (4875 : ℝ) / 15428 < 257 / 812
    norm_num
  · change (4875 : ℝ) / 15428 < 405 / 1102
    norm_num
