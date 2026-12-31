import OMAReductions.R_mo_506584_R1

-- Credit: @Suaffeng
/-! Symmetry of tableau content via the classical Bender–Knuth involution.
For two adjacent labels, an active cell shares its column with another active cell exactly
when the pair in that column is locked. The switch leaves locked cells fixed and reverses
and exchanges the two labels in the remaining active cells of each row. -/

namespace OMA.BK506584

open Finset Equiv OMA.S_mo_506584

/-- Reverse every fibre of `key` with respect to the injective rank `f`. -/
private theorem exists_mirror {α K β : Type*} [Fintype α] [LinearOrder β] (key : α → K) (f : α → β)
    (hf : f.Injective) : ∃ m : α → α, (∀ x, key (m x) = key x) ∧ m.Involutive ∧
      ∀ x y, key y = key x → f x ≤ f y → f (m y) ≤ f (m x) := by
  classical
  let _ := LinearOrder.lift' f hf
  let e := fun k => monoEquivOfFin {a // key a = k} rfl
  let R := fun k a => e k ((e k).symm a).rev
  have hR : ∀ k (a : {a // key a = k}), (R (key a.1) ⟨a.1, rfl⟩).1 = (R k a).1 := by
    rintro k ⟨a, rfl⟩
    rfl
  refine ⟨fun x => (R _ ⟨x, rfl⟩).1, fun x => (R _ _).2,
    fun x => (hR _ (R _ _)).trans (by simp [R]),
    fun x y hk h => (congrArg f (hR _ ⟨y, hk⟩)).trans_le ?_⟩
  exact (e _).monotone (Fin.rev_le_rev.mpr ((e _).symm.monotone
    (show (⟨x, rfl⟩ : {a // key a = key x}) ≤ ⟨y, hk⟩ from h)))

variable {n : ℕ} {p : Nat.Partition n}

/-- Semistandard fillings: rows weakly increase and columns strictly increase. -/
def Good (T : cells p → Fin n) : Prop :=
  (∀ c d : cells p, c.1.1 = d.1.1 → c.1.2 ≤ d.1.2 → T c ≤ T d) ∧
  (∀ c d : cells p, c.1.2 = d.1.2 → c.1.1 < d.1.1 → T c < T d)

/-- The diagram is closed under moving up and to the left. -/
private def cell (x : cells p) {i j : ℕ} (hi : i ≤ x.1.1) (hj : j ≤ x.1.2) : cells p :=
  ⟨(i, j), by
    have h := x.2
    have : row p x.1.1 ≤ row p i := card_le_card (monotone_filter_right _ fun _ _ => hi.trans_lt)
    simp only [cells, mem_filter, mem_product, mem_range] at h ⊢
    omega⟩

/-- The Bender–Knuth switch of two adjacent labels. -/
private theorem exists_switch (u v : Fin n) (hv : v.val = u.val + 1) :
    ∃ S : (cells p → Fin n) → cells p → Fin n, S.Involutive ∧ ∀ T, Good T →
      Good (S T) ∧ ∀ k, (univ.filter (S T · = k)).card = (univ.filter (T · = swap u v k)).card := by
  classical
  choose m hk hm ha using fun K : cells p → cells p ⊕ ℕ ⊕ ℕ =>
    exists_mirror K (fun x => toLex x.1) (toLex.injective.comp Subtype.val_injective)
  let L := fun (P : cells p → Prop) (x : cells p) => ∃ y : cells p, y.1.2 = x.1.2 ∧ y ≠ x ∧ P y
  let key := fun (P : cells p → Prop) x => if P x then if L P x then .inr (.inr x.1.2)
    else .inr (.inl x.1.1) else (.inl x : cells p ⊕ ℕ ⊕ ℕ)
  let act := fun (T : cells p → Fin n) x => T x = u ∨ T x = v
  let M := fun T => m (key (act T))
  have keyP : ∀ P x y, key P y = key P x → (P y ↔ P x) ∧ (¬P x → y = x) ∧
      (P x → if L P x then y.1.2 = x.1.2 else y.1.1 = x.1.1) := fun P x y h => by
    simp only [key] at h
    split_ifs at h ⊢ <;> simp_all
  have sw : ∀ a, swap u v a = u ∨ swap u v a = v ↔ a = u ∨ a = v := fun a => by
    rw [swap_apply_eq_iff, swap_apply_eq_iff, swap_apply_left, swap_apply_right, or_comm]
  have hM : ∀ T, M (fun x => swap u v (T (M T x))) = M T := fun T =>
    congrArg (fun P => m (key P)) <| funext fun x => propext <|
      (sw _).trans (keyP (act T) x _ (hk _ x)).1
  refine ⟨fun T x => swap u v (T (M T x)), fun T => funext fun x => ?_, fun T g => ⟨?_, fun k =>
    card_equiv ((hm (key (act T))).toPerm _) fun x => by simp [swap_apply_eq_iff, M]⟩⟩
  · dsimp only
    rw [hM, swap_apply_self]
    exact congrArg T (hm _ x)
  have k := fun x => keyP (act T) x _ (hk _ x)
  have two : ∀ a b : Fin n, a = u ∨ a = v → b = u ∨ b = v → a < b → a = u ∧ b = v := by
    intro a b ha hb h
    simp only [Fin.ext_iff, Fin.lt_def] at *
    omega
  have mid : ∀ a b c : Fin n, a = u ∨ a = v → c = u ∨ c = v → a ≤ b → b ≤ c → b = u ∨ b = v := by
    intro a b c ha hc h1 h2
    simp only [Fin.ext_iff, Fin.le_def] at *
    omega
  have pair : ∀ x y : cells p, x.1.2 = y.1.2 → x.1.1 < y.1.1 → act T x → act T y →
      swap u v (T (M T x)) = T x ∧ swap u v (T (M T y)) = T y := fun x y hc hr hx hy => by
    have lx : L (act T) x := ⟨y, hc.symm, fun e => hr.ne' (congrArg (·.1.1) e), hy⟩
    have ly : L (act T) y := ⟨x, hc, fun e => hr.ne (congrArg (·.1.1) e), hx⟩
    have mx : (M T x).1.2 = x.1.2 := by simpa [lx] using (k x).2.2 hx
    have my : (M T y).1.2 = y.1.2 := by simpa [ly] using (k y).2.2 hy
    have h := Prod.Lex.toLex_le_toLex.1 (ha (key (act T)) x y (by simp [key, hx, hy, lx, ly, hc])
      (Prod.Lex.toLex_le_toLex.2 (.inl hr)))
    have hc' : (M T y).1.2 = (M T x).1.2 := my.trans (hc.symm.trans mx.symm)
    have : (M T y).1.1 ≠ (M T x).1.1 := fun e =>
      hr.ne' (congrArg (·.1.1) ((hm _).injective (Subtype.ext (Prod.ext e hc'))))
    obtain ⟨h1, h2⟩ := two _ _ hx hy (g.2 x y hc hr)
    obtain ⟨h3, h4⟩ := two _ _ ((k y).1.2 hy) ((k x).1.2 hx)
      (g.2 _ _ hc' (lt_of_le_of_ne (h.elim le_of_lt fun h => h.1.le) this))
    simp [M, h1, h2, h3, h4]
  have locked : ∀ x, act T x → L (act T) x → swap u v (T (M T x)) = T x := fun x hx ⟨y, hc, hne, hy⟩ => by
    rcases lt_or_gt_of_ne (show y.1.1 ≠ x.1.1 from fun h => hne (Subtype.ext (Prod.ext h hc))) with h | h
    exacts [(pair y x hc h hy hx).2, (pair x y hc.symm h hx hy).1]
  have free : ∀ x y, act T x → act T y → ¬L (act T) x → ¬L (act T) y → x.1.1 = y.1.1 → x.1.2 ≤ y.1.2 →
      swap u v (T (M T x)) ≤ swap u v (T (M T y)) := fun x y hx hy lx ly hr hc => by
    have mx : (M T x).1.1 = x.1.1 := by simpa [lx] using (k x).2.2 hx
    have my : (M T y).1.1 = y.1.1 := by simpa [ly] using (k y).2.2 hy
    have h := Prod.Lex.toLex_le_toLex.1 (ha (key (act T)) x y (by simp [key, hx, hy, lx, ly, hr])
      (Prod.Lex.toLex_le_toLex.2 (.inr ⟨hr, hc⟩)))
    have hr' : (M T y).1.1 = (M T x).1.1 := my.trans (hr.symm.trans mx.symm)
    have := g.1 _ _ hr' (h.elim (fun h => (h.ne hr').elim) And.right)
    rcases (k x).1.2 hx with h1 | h1 <;> rcases (k y).1.2 hy with h2 | h2 <;>
      simp only [M, h1, h2, Fin.le_def, swap_apply_left, swap_apply_right] at this ⊢ <;> omega
  have rect : ∀ x z : cells p, act T x → act T z → x.1.1 < z.1.1 → x.1.2 ≤ z.1.2 →
      L (act T) x ∧ L (act T) z := fun x z hx hz hr hc =>
    ⟨⟨cell z le_rfl hc, rfl, fun e => hr.ne' (congrArg (·.1.1) e),
        mid _ _ _ hx hz (g.2 x (cell z le_rfl hc) rfl hr).le (g.1 (cell z le_rfl hc) z rfl hc)⟩,
      ⟨cell z hr.le le_rfl, rfl, fun e => hr.ne (congrArg (·.1.1) e),
        mid _ _ _ hx hz (g.1 x (cell z hr.le le_rfl) rfl hc) (g.2 (cell z hr.le le_rfl) z rfl hr).le⟩⟩
  have side : ∀ x y, act T x → act T y → x.1.1 = y.1.1 → x.1.2 ≤ y.1.2 →
      (L (act T) x → ¬L (act T) y → T x = u) ∧ (¬L (act T) x → L (act T) y → T y = v) :=
      fun x y hx hy hr hc => by
    constructor
    · rintro ⟨w, hw, hne, ht⟩ ly
      rcases lt_or_gt_of_ne (show w.1.1 ≠ x.1.1 from fun h => hne (Subtype.ext (Prod.ext h hw))) with h | h
      · exact absurd (rect w y ht hy (h.trans_eq hr) (hw.trans_le hc)).2 ly
      · exact (two _ _ hx ht (g.2 x w hw.symm h)).1
    · rintro lx ⟨w, hw, hne, ht⟩
      rcases lt_or_gt_of_ne (show w.1.1 ≠ y.1.1 from fun h => hne (Subtype.ext (Prod.ext h hw))) with h | h
      · exact (two _ _ ht hy (g.2 w y hw h)).2
      · exact absurd (rect x w hx ht (hr.trans_lt h) (hc.trans_eq hw.symm)).1 lx
  have out : ∀ x, ¬act T x → swap u v (T (M T x)) = T x := fun x h => by
    rw [show M T x = x from (k x).2.1 h]
    exact swap_apply_of_ne_of_ne (not_or.1 h).1 (not_or.1 h).2
  have huv : u ≤ v := Fin.le_def.2 (by omega)
  have rng : ∀ a, a = u ∨ a = v → u ≤ a ∧ a ≤ v := by
    rintro a (rfl | rfl)
    exacts [⟨le_rfl, huv⟩, ⟨huv, le_rfl⟩]
  refine ⟨fun x y hr hc => ?_, fun x y hc hr => ?_⟩
  · have h0 := g.1 x y hr hc
    dsimp only
    by_cases hx : act T x <;> by_cases hy : act T y
    · have hs := side x y hx hy hr hc
      by_cases lx : L (act T) x <;> by_cases ly : L (act T) y
      · rwa [locked x hx lx, locked y hy ly]
      · rw [locked x hx lx, hs.1 lx ly]
        exact (rng _ ((sw _).2 ((k y).1.2 hy))).1
      · rw [locked y hy ly, hs.2 lx ly]
        exact (rng _ ((sw _).2 ((k x).1.2 hx))).2
      · exact free x y hx hy lx ly hr hc
    · rw [out y hy]
      exact le_of_not_gt fun h => hy (mid _ _ _ hx ((sw _).2 ((k x).1.2 hx)) h0 h.le)
    · rw [out x hx]
      exact le_of_not_gt fun h => hx (mid _ _ _ ((sw _).2 ((k y).1.2 hy)) hy h.le h0)
    · rwa [out x hx, out y hy]
  · have h0 := g.2 x y hc hr
    dsimp only
    by_cases hx : act T x <;> by_cases hy : act T y
    · have h := pair x y hc hr hx hy
      rwa [h.1, h.2]
    · rw [out y hy]
      exact lt_of_not_ge fun h => hy (mid _ _ _ hx ((sw _).2 ((k x).1.2 hx)) h0.le h)
    · rw [out x hx]
      exact lt_of_not_ge fun h => hx (mid _ _ _ ((sw _).2 ((k y).1.2 hy)) hy h h0.le)
    · rwa [out x hx, out y hy]

end OMA.BK506584

open Finset Equiv OMA.S_mo_506584 OMA.BK506584 in
theorem OMA.solution : OMA.R_mo_506584_R1.H1 := by
  classical
  intro n p w a b ha hb
  rcases n with _ | n
  · omega
  let F := fun W : Fin (n+1) → ℕ => (univ.filter fun T : cells p → Fin (n+1) =>
    Good T ∧ ∀ k, (univ.filter (T · = k)).card = W k).card
  have hF : ∀ W : ℕ → ℕ, kostka p W = F fun k => W k := fun W => by
    unfold kostka
    simp only [F]
    congr 1
    ext T
    simp [Good, and_assoc]
  have sym : ∀ σ : Perm (Fin (n+1)), ∀ W, F (W ∘ σ) = F W := fun σ => by
    refine Submonoid.induction_of_closure_eq_top_right (motive := fun σ : Perm (Fin (n+1)) => ∀ W, F (W ∘ σ) = F W)
      (Perm.mclosure_swap_castSucc_succ n) σ (fun _ => rfl) ?_
    rintro σ _ ⟨i, rfl⟩ ih W
    refine Eq.trans ?_ (ih W)
    obtain ⟨S, hS, h⟩ := exists_switch (p := p) i.castSucc i.succ (by simp)
    refine card_nbij' S S ?_ ?_ (fun T _ => hS T) fun T _ => hS T
    all_goals
      intro T hT
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hT ⊢
      exact ⟨(h T hT.1).1, fun k => ((h T hT.1).2 k).trans ((hT.2 _).trans (by simp))⟩
  rw [hF, hF]
  refine Eq.trans (congrArg F (funext fun k => ?_)) (sym (swap ⟨a, ha⟩ ⟨b, hb⟩) _)
  simp only [Function.comp, swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl
