import OMAStatements.S_mo_252088_c2

open OMA.S_mo_252088_c2
open scoped Classical
noncomputable section

private def border {q n : ℕ} (w : Fin n → Fin q) (k : ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i < k) (hk : k ≤ n),
    w ⟨i, by omega⟩ = w ⟨n - k + i, by omega⟩

private def good {q n : ℕ} (w : Fin n → Fin q) : Prop :=
  ∀ k, 0 < k → k < n → ¬ border w k

private def short {q n : ℕ} (w : Fin n → Fin q) : Prop :=
  ∀ k, 0 < k → 2 * k ≤ n → ¬ border w k

private def eligible {q n : ℕ} (w : Fin n → Fin q) : Prop :=
  ∀ k, 0 < k → 2 * k < n → ¬ border w k

private theorem good_short {q n : ℕ} (w : Fin n → Fin q) :
    good w ↔ short w := by
  constructor
  · intro h k hk hn
    exact h k hk (by omega)
  · intro h k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk hn hb
      by_cases hs : 2 * k ≤ n
      · exact h k hk hs hb
      · apply ih (2 * k - n) (by omega) (by omega) (by omega)
        intro i hi _
        have e₁ := hb i (by omega) (by omega)
        have e₂ := hb (n - k + i) (by omega) (by omega)
        convert e₁.trans e₂ using 2 <;> (apply Fin.ext; dsimp; omega)

private theorem card_good (q n : ℕ) :
    Fintype.card {w : Fin n → Fin q // good w} = a q n := by
  unfold a
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  refine Equiv.subtypeEquivRight (fun w => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k hk hp
    by_contra hn
    apply h k hp hk
    intro i hi hn'
    by_contra hd
    exact hn ⟨⟨i, by omega⟩, ⟨n - k + i, by omega⟩, hi, rfl, hd⟩
  · intro h k hp hk hb
    obtain ⟨i, j, hi, hj, hd⟩ := h k hk hp
    apply hd
    convert hb i.val hi (by omega) using 2
    exact Fin.ext hj

private def place {n : ℕ} (i : Fin n) : Fin (n + 1) :=
  ⟨if i.val < (n + 1) / 2 then i.val else i.val + 1, by split <;> omega⟩

private def cut {q n : ℕ} (w : Fin (n + 1) → Fin q) (i : Fin n) : Fin q :=
  w (place i)

private def mid (n : ℕ) : Fin (n + 1) := ⟨(n + 1) / 2, by omega⟩

private def put {q n : ℕ} (x : Fin q) (w : Fin n → Fin q)
    (i : Fin (n + 1)) : Fin q :=
  if h : i.val < (n + 1) / 2 then w ⟨i.val, by omega⟩
  else if h' : (n + 1) / 2 < i.val then w ⟨i.val - 1, by omega⟩
  else x

private theorem cut_put {q n : ℕ} (x : Fin q) (w : Fin n → Fin q) :
    cut (put x w) = w := by
  funext i
  by_cases h : i.val < (n + 1) / 2
  · simp [cut, put, place, h]
  · have h' : (n + 1) / 2 < i.val + 1 := by omega
    have h'' : ¬ i.val + 1 < (n + 1) / 2 := by omega
    simp [cut, put, place, h, h', h'']

private theorem put_mid {q n : ℕ} (x : Fin q) (w : Fin n → Fin q) :
    put x w (mid n) = x := by simp [put, mid]

private theorem put_cut {q n : ℕ} (w : Fin (n + 1) → Fin q) :
    put (w (mid n)) (cut w) = w := by
  funext i
  unfold put
  split
  · rename_i h
    simp [cut, place, h]
  · rename_i h
    split
    · rename_i h'
      have hh : ¬ i.val - 1 < (n + 1) / 2 := by omega
      simp only [cut, place, dif_neg hh, if_neg hh]
      congr 1
      apply Fin.ext
      simp
      omega
    · rename_i h'
      congr 1
      exact Fin.ext (by simp [mid]; omega)

private theorem border_cut {q n k : ℕ} (w : Fin (n + 1) → Fin q)
    (hk : 2 * k ≤ n) : border (cut w) k ↔ border w k := by
  have left (i : ℕ) (hi : i < k) : i < (n + 1) / 2 := by omega
  have right (i : ℕ) (_ : i < k) : ¬ n - k + i < (n + 1) / 2 := by omega
  have eq (i : ℕ) : n - k + i + 1 = n + 1 - k + i := by omega
  constructor
  · intro h i hi _
    simpa [cut, place, left i hi, right i hi, eq i] using h i hi (by omega)
  · intro h i hi _
    simpa [cut, place, left i hi, right i hi, eq i] using h i hi (by omega)

private theorem eligible_cut {q n : ℕ} (w : Fin (n + 1) → Fin q) :
    eligible w ↔ good (cut w) := by
  rw [good_short]
  constructor
  · intro h k hk hn hb
    exact h k hk (by omega) ((border_cut w hn).mp hb)
  · intro h k hk hn hb
    exact h k hk (by omega) ((border_cut w (by omega)).mpr hb)

private def eligibleEquiv (q n : ℕ) :
    {w : Fin (n + 1) → Fin q // eligible w} ≃
      Fin q × {w : Fin n → Fin q // good w} where
  toFun w := (w.val (mid n), ⟨cut w.val, (eligible_cut w.val).mp w.property⟩)
  invFun p := ⟨put p.1 p.2.val, (eligible_cut _).mpr (by simpa only [cut_put] using p.2.property)⟩
  left_inv w := Subtype.ext (put_cut w.val)
  right_inv p := Prod.ext (put_mid p.1 p.2.val) (Subtype.ext (cut_put p.1 p.2.val))

private def half {q n m : ℕ} (hn : 2 * m = n) (w : Fin n → Fin q)
    (i : Fin m) : Fin q := w ⟨i.val, by have := i.isLt; omega⟩

private def dup {q n m : ℕ} (hn : 2 * m = n) (v : Fin m → Fin q)
    (i : Fin n) : Fin q :=
  if h : i.val < m then v ⟨i.val, h⟩ else v ⟨i.val - m, by have := i.isLt; omega⟩

private theorem half_dup {q n m : ℕ} (hn : 2 * m = n) (v : Fin m → Fin q) :
    half hn (dup hn v) = v := by
  funext i
  simp [half, dup, i.isLt]

private theorem dup_half {q n m : ℕ} (hn : 2 * m = n) (w : Fin n → Fin q)
    (hb : border w m) : dup hn (half hn w) = w := by
  funext i
  unfold dup
  split
  · rfl
  · rename_i hi
    have e : n - m + (i.val - m) = i.val := by omega
    simpa [half, e] using hb (i.val - m) (by omega) (by omega)

private theorem border_dup {q n m k : ℕ} (hn : 2 * m = n) (v : Fin m → Fin q)
    (hk : k ≤ m) : border (dup hn v) k ↔ border v k := by
  have l (i : ℕ) (hi : i < k) : i < m := by omega
  have r (i : ℕ) : ¬ n - k + i < m := by omega
  have e (i : ℕ) : n - k + i - m = m - k + i := by omega
  constructor
  · intro h i hi _
    simpa [dup, l i hi, r i, e i] using h i hi (by omega)
  · intro h i hi _
    simpa [dup, l i hi, r i, e i] using h i hi hk

private theorem eligible_dup {q n m : ℕ} (hn : 2 * m = n) (v : Fin m → Fin q) :
    eligible (dup hn v) ↔ good v := by
  constructor
  · intro h k hk hm hb
    exact h k hk (by omega) ((border_dup hn v (by omega)).mpr hb)
  · intro h k hk hm hb
    exact h k hk (by omega) ((border_dup hn v (by omega)).mp hb)

private theorem bad_border {q n m : ℕ} (hn : 2 * m = n) (w : Fin n → Fin q)
    (he : eligible w) (hg : ¬ good w) : border w m := by
  by_contra hb
  apply hg
  rw [good_short]
  intro k hk hkn
  by_cases e : k = m
  · simpa [e] using hb
  · exact he k hk (by omega)

private def badEquiv (q n m : ℕ) (hn : 2 * m = n) (hm : 0 < m) :
    {w : Fin n → Fin q // eligible w ∧ ¬ good w} ≃
      {v : Fin m → Fin q // good v} where
  toFun w := ⟨half hn w.val, (eligible_dup hn _).mp
    (by simpa only [dup_half hn w.val (bad_border hn w.val w.property.1 w.property.2)]
        using w.property.1)⟩
  invFun v := ⟨dup hn v.val, (eligible_dup hn _).mpr v.property, by
    intro h
    apply h m hm (by omega)
    apply (border_dup hn _ (le_refl m)).mpr
    intro i hi _
    simp⟩
  left_inv w := Subtype.ext (dup_half hn w.val (bad_border hn w.val w.property.1 w.property.2))
  right_inv v := Subtype.ext (half_dup hn v.val)

private theorem good_eligible {q n : ℕ} {w : Fin n → Fin q} (h : good w) : eligible w :=
  fun k hk hn => h k hk (by omega)

private def partition (q n : ℕ) :
    {w : Fin n → Fin q // good w} ⊕ {w : Fin n → Fin q // eligible w ∧ ¬ good w} ≃
      {w : Fin n → Fin q // eligible w} where
  toFun := Sum.elim (fun w => ⟨w.val, good_eligible w.property⟩)
    (fun w => ⟨w.val, w.property.1⟩)
  invFun w := if h : good w.val then Sum.inl ⟨w.val, h⟩ else Sum.inr ⟨w.val, w.property, h⟩
  left_inv := by
    intro w
    cases w with
    | inl w => simp [w.property]
    | inr w => simp [w.property.2]
  right_inv := by
    intro w
    dsimp only
    split <;> exact Subtype.ext rfl

theorem OMA.solution : type_of% @OMA.S_mo_252088_c2.main := by
  intro q n hn
  by_cases h₁ : n = 1
  · subst n
    simp only [if_pos]
    rw [← card_good]
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin q)
    exact {
      toFun := fun w => w.val 0
      invFun := fun x => ⟨fun _ => x, by intro k h hk; omega⟩
      left_inv := fun w => Subtype.ext (funext fun i => congrArg w.val (Subsingleton.elim 0 i))
      right_inv := fun _ => rfl }
  · cases n with
    | zero => omega
    | succ n =>
      rw [if_neg h₁]
      have c := Fintype.card_congr (eligibleEquiv q n)
      rw [Fintype.card_prod, card_good, Fintype.card_fin] at c
      change a q (n + 1) = q * a q n - _
      by_cases he : (n + 1) % 2 = 0
      · rw [if_pos he]
        have hn' : 2 * ((n + 1) / 2) = n + 1 := by omega
        have b := Fintype.card_congr (badEquiv q (n + 1) ((n + 1) / 2) hn' (by omega))
        rw [card_good] at b
        have p := Fintype.card_congr (partition q (n + 1))
        rw [Fintype.card_sum, card_good, b, c] at p
        omega
      · rw [if_neg he, Nat.sub_zero, ← c, ← card_good]
        apply Fintype.card_congr
        apply Equiv.subtypeEquivRight
        intro w
        refine ⟨good_eligible, fun h => (good_short w).mpr ?_⟩
        exact fun k hk hn => h k hk (by omega)
