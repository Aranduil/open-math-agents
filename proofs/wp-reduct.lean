-- Source: Roberto Carnevale, Roman Feller, Leopold Karl, Michael Pinsker, "Encodings into finitely homogeneous structures: Thomas' Conjecture", arXiv:2612.46848v1 [math.LO] (29 Dec 2026).
import OMAStatements.S_wp_reduct

namespace OMA

section Disproof

noncomputable section

open OMA.S_wp_reduct
open scoped Classical

/-! ### Part 1: The base linear order `L = {⊥} ∪ ℚ ∪ {⊤}` -/

private abbrev L := WithBot (WithTop ℚ)

private def ofQ (q : ℚ) : L := ((q : WithTop ℚ) : L)

private lemma ofQ_strictMono : StrictMono ofQ := by
  intro a b h
  exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)

private lemma ofQ_inj {a b : ℚ} (h : ofQ a = ofQ b) : a = b :=
  ofQ_strictMono.injective h

private lemma bot_lt_ofQ (q : ℚ) : (⊥ : L) < ofQ q :=
  WithBot.bot_lt_coe _

private lemma ofQ_lt_top (q : ℚ) : ofQ q < (⊤ : L) :=
  WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top q)

private lemma L_eq_cases (x : L) : x = ⊥ ∨ x = ⊤ ∨ ∃ q : ℚ, x = ofQ q := by
  cases x with
  | none => exact Or.inl rfl
  | some y =>
    cases y with
    | top => exact Or.inr (Or.inl rfl)
    | coe q => exact Or.inr (Or.inr ⟨q, rfl⟩)

private lemma ofQ_ne_bot (q : ℚ) : ofQ q ≠ ⊥ := (bot_lt_ofQ q).ne'
private lemma ofQ_ne_top (q : ℚ) : ofQ q ≠ ⊤ := (ofQ_lt_top q).ne

private def shiftIso (c : ℚ) : ℚ ≃o ℚ where
  toFun x := x + c
  invFun x := x - c
  left_inv x := by ring
  right_inv x := by ring
  map_rel_iff' := by intro x y; simp

/-- Order automorphism of `ℚ` fixing `[b, ∞)` and sending `a < b` to `a₀ < b`. -/
private def bendBelow (a a₀ b : ℚ) (ha : a < b) (ha₀ : a₀ < b) : ℚ ≃o ℚ where
  toFun x := if b ≤ x then x else a₀ + (b - a₀) / (b - a) * (x - a)
  invFun y := if b ≤ y then y else a + (b - a) / (b - a₀) * (y - a₀)
  left_inv x := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr ha.ne'
    have hba₀ : b - a₀ ≠ 0 := sub_ne_zero.mpr ha₀.ne'
    by_cases hx : b ≤ x
    · simp [hx]
    · push_neg at hx
      have hval : a₀ + (b - a₀) / (b - a) * (x - a) < b := by
        have hpos : 0 < (b - a₀) / (b - a) := div_pos (sub_pos.mpr ha₀) (sub_pos.mpr ha)
        have hmul : (b - a₀) / (b - a) * (x - a) < (b - a₀) / (b - a) * (b - a) :=
          mul_lt_mul_of_pos_left (by linarith) hpos
        have hcancel : (b - a₀) / (b - a) * (b - a) = b - a₀ := div_mul_cancel₀ _ hba
        linarith
      simp only [hx.not_ge, ↓reduceIte, hval.not_ge]
      field_simp
      ring
  right_inv y := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr ha.ne'
    have hba₀ : b - a₀ ≠ 0 := sub_ne_zero.mpr ha₀.ne'
    by_cases hy : b ≤ y
    · simp [hy]
    · push_neg at hy
      have hval : a + (b - a) / (b - a₀) * (y - a₀) < b := by
        have hpos : 0 < (b - a) / (b - a₀) := div_pos (sub_pos.mpr ha) (sub_pos.mpr ha₀)
        have hmul : (b - a) / (b - a₀) * (y - a₀) < (b - a) / (b - a₀) * (b - a₀) :=
          mul_lt_mul_of_pos_left (by linarith) hpos
        have hcancel : (b - a) / (b - a₀) * (b - a₀) = b - a := div_mul_cancel₀ _ hba₀
        linarith
      simp only [hy.not_ge, ↓reduceIte, hval.not_ge]
      field_simp
      ring
  map_rel_iff' := by
    intro x y
    have hpos : 0 < (b - a₀) / (b - a) := div_pos (sub_pos.mpr ha₀) (sub_pos.mpr ha)
    have hba : b - a ≠ 0 := sub_ne_zero.mpr ha.ne'
    have hlt : ∀ z, z < b → a₀ + (b - a₀) / (b - a) * (z - a) < b := by
      intro z hz
      have hmul : (b - a₀) / (b - a) * (z - a) < (b - a₀) / (b - a) * (b - a) :=
        mul_lt_mul_of_pos_left (by linarith) hpos
      rw [div_mul_cancel₀ _ hba] at hmul
      linarith
    show (if b ≤ x then x else a₀ + (b - a₀) / (b - a) * (x - a)) ≤
      (if b ≤ y then y else a₀ + (b - a₀) / (b - a) * (y - a)) ↔ x ≤ y
    by_cases hx : b ≤ x <;> by_cases hy : b ≤ y
    · rw [if_pos hx, if_pos hy]
    · push Not at hy
      rw [if_pos hx, if_neg hy.not_ge]
      constructor
      · intro h; linarith [hlt y hy]
      · intro h; linarith
    · push Not at hx
      rw [if_neg hx.not_ge, if_pos hy]
      constructor
      · intro _; linarith
      · intro _; linarith [hlt x hx]
    · push Not at hx hy
      rw [if_neg hx.not_ge, if_neg hy.not_ge]
      constructor
      · intro h
        have : (b - a₀) / (b - a) * (x - a) ≤ (b - a₀) / (b - a) * (y - a) := by linarith
        linarith [le_of_mul_le_mul_left this hpos]
      · intro h
        linarith [mul_le_mul_of_nonneg_left (show x - a ≤ y - a by linarith) hpos.le]

private lemma extQ_list : ∀ (l : List ℚ) (g : ℚ → ℚ),
    l.Pairwise (· < ·) →
    (∀ a ∈ l, ∀ b ∈ l, a < b → g a < g b) →
    ∃ φ : ℚ ≃o ℚ, ∀ a ∈ l, φ a = g a
  | [], _, _, _ => ⟨OrderIso.refl ℚ, by simp⟩
  | [a], g, _, _ => ⟨shiftIso (g a - a), by intro x hx; simp at hx; subst hx; simp [shiftIso]⟩
  | a :: b :: rest, g, hpw, hmono => by
    have hab : a < b := List.rel_of_pairwise_cons hpw (by simp)
    have hpw' : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hmono' : ∀ x ∈ b :: rest, ∀ y ∈ b :: rest, x < y → g x < g y :=
      fun x hx y hy hxy => hmono x (by simp [hx]) y (by simp [hy]) hxy
    obtain ⟨φ, hφ⟩ := extQ_list (b :: rest) g hpw' hmono'
    have hgb : φ b = g b := hφ b (by simp)
    have hga_lt : g a < g b := hmono a (by simp) b (by simp) hab
    have ha₀_lt : φ.symm (g a) < b := by
      have : φ (φ.symm (g a)) < φ b := by simp [hgb, hga_lt]
      exact φ.lt_iff_lt.mp this
    let ψ := bendBelow a (φ.symm (g a)) b hab ha₀_lt
    refine ⟨ψ.trans φ, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hxa | hx'
    · subst hxa
      have hψa : ψ x = φ.symm (g x) := by
        show (if b ≤ x then x else φ.symm (g x) + (b - φ.symm (g x)) / (b - x) * (x - x)) = φ.symm (g x)
        rw [if_neg hab.not_ge]; ring
      rw [OrderIso.trans_apply, hψa, φ.apply_symm_apply]
    · have hbx : b ≤ x := by
        rcases List.mem_cons.mp hx' with hxb | hx''
        · exact hxb.symm.le
        · exact (List.rel_of_pairwise_cons hpw' hx'').le
      have hψx : ψ x = x := by
        show (if b ≤ x then x else φ.symm (g a) + (b - φ.symm (g a)) / (b - a) * (x - a)) = x
        exact if_pos hbx
      rw [OrderIso.trans_apply, hψx, hφ x hx']

private def liftQ (φ : ℚ ≃o ℚ) : L ≃o L where
  toFun x := match x with
    | ⊥ => ⊥
    | (y : WithTop ℚ) => match y with
      | ⊤ => ⊤
      | (q : ℚ) => ofQ (φ q)
  invFun x := match x with
    | ⊥ => ⊥
    | (y : WithTop ℚ) => match y with
      | ⊤ => ⊤
      | (q : ℚ) => ofQ (φ.symm q)
  left_inv x := by
    rcases L_eq_cases x with rfl | rfl | ⟨q, rfl⟩ <;> simp [ofQ]
  right_inv x := by
    rcases L_eq_cases x with rfl | rfl | ⟨q, rfl⟩ <;> simp [ofQ]
  map_rel_iff' := by
    intro x y
    rcases L_eq_cases x with rfl | rfl | ⟨p, rfl⟩ <;>
    rcases L_eq_cases y with rfl | rfl | ⟨q, rfl⟩
    · simp
    · simp
    · simp [ofQ, bot_lt_ofQ]
    · simp
    · simp
    · simp [ofQ, not_le_of_gt (ofQ_lt_top _)]
    · simp [ofQ, not_le_of_gt (bot_lt_ofQ _)]
    · simp [ofQ, (ofQ_lt_top _).le]
    · simp [ofQ, ofQ_strictMono.le_iff_le]

private lemma extL (A : Finset L) (f : L → L)
    (hmono : ∀ a ∈ A, ∀ b ∈ A, a < b → f a < f b)
    (hbot : ∀ a ∈ A, f a = ⊥ ↔ a = ⊥)
    (htop : ∀ a ∈ A, f a = ⊤ ↔ a = ⊤) :
    ∃ α : L ≃o L, ∀ a ∈ A, α a = f a := by
  let Aq : Finset ℚ := A.filterMap (fun x => match x with
    | ⊥ => none
    | (y : WithTop ℚ) => match y with
      | ⊤ => none
      | (q : ℚ) => some q) (by
        intro a b c ha hb
        rcases L_eq_cases a with rfl | rfl | ⟨p, rfl⟩ <;>
        rcases L_eq_cases b with rfl | rfl | ⟨q, rfl⟩ <;>
        simp [ofQ] at ha hb ⊢
        exact ha.trans hb.symm)
  let g : ℚ → ℚ := fun q => match f (ofQ q) with
    | (y : WithTop ℚ) => match y with
      | (r : ℚ) => r
      | ⊤ => 0
    | ⊥ => 0
  have hg_spec : ∀ q, ofQ q ∈ A → ofQ (g q) = f (ofQ q) := by
    intro q hq
    have hnb : f (ofQ q) ≠ ⊥ := mt (hbot _ hq).mp (ofQ_ne_bot q)
    have hnt : f (ofQ q) ≠ ⊤ := mt (htop _ hq).mp (ofQ_ne_top q)
    rcases L_eq_cases (f (ofQ q)) with h | h | ⟨r, hr⟩
    · exact absurd h hnb
    · exact absurd h hnt
    · dsimp [g]; rw [hr]; rfl
  have hmem_Aq : ∀ q, q ∈ Aq ↔ ofQ q ∈ A := by
    intro q
    simp only [Aq, Finset.mem_filterMap]
    constructor
    · rintro ⟨a, ha, hfa⟩
      rcases L_eq_cases a with rfl | rfl | ⟨p, rfl⟩ <;> simp [ofQ] at hfa
      subst hfa; exact ha
    · intro hq
      exact ⟨ofQ q, hq, by simp [ofQ]⟩
  let l : List ℚ := Aq.sort (· ≤ ·)
  have hpw : l.Pairwise (· < ·) := by
    have h1 := Aq.pairwise_sort (· ≤ ·)
    have h2 := Aq.sort_nodup (· ≤ ·)
    exact (h1.and h2).imp (fun {x y} ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)
  have hmg : ∀ a ∈ l, ∀ b ∈ l, a < b → g a < g b := by
    intro a ha b hb hab
    rw [Finset.mem_sort, hmem_Aq] at ha hb
    apply ofQ_strictMono.lt_iff_lt.mp
    rw [hg_spec a ha, hg_spec b hb]
    exact hmono _ ha _ hb (ofQ_strictMono hab)
  obtain ⟨φ, hφ⟩ := extQ_list l g hpw hmg
  refine ⟨liftQ φ, ?_⟩
  intro a ha
  rcases L_eq_cases a with rfl | rfl | ⟨q, rfl⟩
  · exact ((hbot ⊥ ha).mpr rfl).symm
  · exact ((htop ⊤ ha).mpr rfl).symm
  · have hql : q ∈ l := (Finset.mem_sort (· ≤ ·)).mpr ((hmem_Aq q).mpr ha)
    show ofQ (φ q) = f (ofQ q)
    rw [hφ q hql, hg_spec q ha]

/-! ### Part 2: Binary trees as `Finset α`, splits, extension and realization lemmas -/

private def split {α : Type} [LinearOrder α] (x y : Finset α) (h : x ≠ y) : α :=
  (symmDiff x y).min' (by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact h (symmDiff_eq_bot.mp he))

private lemma split_mem_symmDiff {α : Type} [LinearOrder α] (x y : Finset α) (h : x ≠ y) :
    split x y h ∈ symmDiff x y :=
  Finset.min'_mem _ _

private lemma split_comm {α : Type} [LinearOrder α] (x y : Finset α) (h : x ≠ y) :
    split x y h = split y x h.symm := by
  simp only [split]
  congr 1
  exact symmDiff_comm x y

private lemma mem_iff_of_lt_split {α : Type} [LinearOrder α] {x y : Finset α} (h : x ≠ y)
    {e : α} (he : e < split x y h) : e ∈ x ↔ e ∈ y := by
  by_contra hne
  have hmem : e ∈ symmDiff x y := by
    rw [Finset.mem_symmDiff]
    tauto
  exact not_le_of_gt he (Finset.min'_le _ _ hmem)

private lemma split_congr {α : Type} [LinearOrder α] {x1 y1 x2 y2 : Finset α}
    (h1 : x1 ≠ y1) (h2 : x2 ≠ y2) (heq : symmDiff x1 y1 = symmDiff x2 y2) :
    split x1 y1 h1 = split x2 y2 h2 := by
  apply le_antisymm
  · exact Finset.le_min' (symmDiff x2 y2) _ (split x1 y1 h1) fun e he =>
      Finset.min'_le (symmDiff x1 y1) e (heq.symm ▸ he)
  · exact Finset.le_min' (symmDiff x1 y1) _ (split x2 y2 h2) fun e he =>
      Finset.min'_le (symmDiff x2 y2) e (heq ▸ he)

private lemma split_eq_iff {α : Type} [LinearOrder α] {x y : Finset α} (h : x ≠ y) (d : α) :
    split x y h = d ↔ d ∈ symmDiff x y ∧ ∀ e < d, (e ∈ x ↔ e ∈ y) := by
  constructor
  · rintro rfl
    exact ⟨split_mem_symmDiff x y h, fun e he => mem_iff_of_lt_split h he⟩
  · rintro ⟨hd, hlt⟩
    apply le_antisymm
    · exact Finset.min'_le _ _ hd
    · apply Finset.le_min'
      intro e he
      by_contra hlt'
      push_neg at hlt'
      rw [Finset.mem_symmDiff] at he
      have := hlt e hlt'
      tauto

private lemma split_ultrametric {α : Type} [LinearOrder α] {x y z : Finset α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    min (split x y hxy) (split y z hyz) ≤ split x z hxz := by
  by_contra hlt
  push_neg at hlt
  have h1 : split x z hxz < split x y hxy := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : split x z hxz < split y z hyz := lt_of_lt_of_le hlt (min_le_right _ _)
  have hm := split_mem_symmDiff x z hxz
  rw [Finset.mem_symmDiff] at hm
  have e1 := mem_iff_of_lt_split hxy h1
  have e2 := mem_iff_of_lt_split hyz h2
  tauto

private lemma split_no_triple_eq {α : Type} [LinearOrder α] {x y z : Finset α}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ¬(split x y hxy = split y z hyz ∧ split y z hyz = split x z hxz) := by
  rintro ⟨h1, h2⟩
  set d := split x y hxy
  have m1 := split_mem_symmDiff x y hxy
  have m2 := split_mem_symmDiff y z hyz
  have m3 := split_mem_symmDiff x z hxz
  rw [← h1] at m2
  rw [← h2, ← h1] at m3
  rw [Finset.mem_symmDiff] at m1 m2 m3
  tauto

private lemma split_map_orderIso {α β : Type} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) {x y : Finset α} (h : x ≠ y) :
    split (x.map e.toEmbedding) (y.map e.toEmbedding)
      (fun heq => h (Finset.map_injective e.toEmbedding heq)) = e (split x y h) := by
  rw [split_eq_iff]
  constructor
  · have hm := split_mem_symmDiff x y h
    rw [Finset.mem_symmDiff] at hm ⊢
    simpa [Finset.mem_map] using hm
  · intro b hb
    have hlt : e.symm b < split x y h := by
      have : e (e.symm b) < e (split x y h) := by simpa using hb
      exact e.lt_iff_lt.mp this
    have := mem_iff_of_lt_split h hlt
    constructor
    · intro hmem
      rcases Finset.mem_map.mp hmem with ⟨a, ha, rfl⟩
      have ha' : e.symm (e a) ∈ x := by simpa using ha
      exact Finset.mem_map.mpr ⟨a, by simpa using this.mp ha', rfl⟩
    · intro hmem
      rcases Finset.mem_map.mp hmem with ⟨a, ha, rfl⟩
      have ha' : e.symm (e a) ∈ y := by simpa using ha
      exact Finset.mem_map.mpr ⟨a, by simpa using this.mpr ha', rfl⟩

/-- Helper: extension lemma for subsets of a strictly increasing list `ds`. -/
private lemma ext_split_list {α : Type} [LinearOrder α] :
    ∀ (ds : List α), ds.Pairwise (· < ·) →
      ∀ (A : Finset (Finset α)) (f : Finset α → Finset α),
        (hsub : ∀ x ∈ A, x ⊆ ds.toFinset) →
        (∀ x ∈ A, f x ⊆ ds.toFinset) →
        (∀ x ∈ A, ∀ y ∈ A, (h : x ≠ y) → ∃ h' : f x ≠ f y, split (f x) (f y) h' = split x y h) →
        ∃ η : Equiv.Perm {x : Finset α // x ⊆ ds.toFinset},
          (∀ x (hx : x ∈ A), (η ⟨x, hsub x hx⟩).1 = f x) ∧
          (∀ x y (h : x ≠ y),
            split (η x).1 (η y).1 (by intro heq; exact h (η.injective (Subtype.ext heq))) =
              split x.1 y.1 (fun heq => h (Subtype.ext heq)))
  | [], _, A, f, hsub, hfsub, _ => by
    refine ⟨Equiv.refl _, ?_, ?_⟩
    · intro x hx
      have h1 : x = ∅ := Finset.subset_empty.mp (by simpa using hsub x hx)
      have h2 : f x = ∅ := Finset.subset_empty.mp (by simpa using hfsub x hx)
      exact h1.trans h2.symm
    · intro x y h
      have hx : x.1 = ∅ := Finset.subset_empty.mp (by simpa using x.2)
      have hy : y.1 = ∅ := Finset.subset_empty.mp (by simpa using y.2)
      exact absurd (Subtype.ext (hx.trans hy.symm)) h
  | d :: rest, hpw, A, f, hsub, hfsub, hsp => by
    have hd_lt : ∀ e ∈ rest, d < e := (List.pairwise_cons.mp hpw).1
    have hpw' : rest.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hd_not_rest : d ∉ rest.toFinset := by
      intro hm; exact lt_irrefl d (hd_lt d (List.mem_toFinset.mp hm))
    let A0 : Finset (Finset α) := A.filter (d ∉ ·)
    let A1 : Finset (Finset α) := (A.filter (d ∈ ·)).image (fun x => x.erase d)
    let flip : Bool :=
      if h0 : A0.Nonempty then decide (d ∈ f h0.choose)
      else if h1 : (A.filter (d ∈ ·)).Nonempty then !(decide (d ∈ f h1.choose))
      else false
    have hflip : ∀ x ∈ A, decide (d ∈ f x) = xor flip (decide (d ∈ x)) := by
      intro x hx
      have hagree : ∀ u ∈ A, ∀ v ∈ A, (d ∈ u ↔ d ∈ v) → (d ∈ f u ↔ d ∈ f v) := by
        intro u hu v hv huv
        by_cases heq : u = v
        · subst heq; rfl
        · obtain ⟨h', hs⟩ := hsp u hu v hv heq
          have hsd : d < split u v heq := by
            apply lt_of_le_of_ne
            · have hm := split_mem_symmDiff u v heq
              have hmem : split u v heq ∈ (d :: rest).toFinset := by
                rw [Finset.mem_symmDiff] at hm
                rcases hm with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact hsub u hu h1
                · exact hsub v hv h2
              rw [List.toFinset_cons, Finset.mem_insert] at hmem
              rcases hmem with h_eq | h_in
              · rw [h_eq] at hm; rw [Finset.mem_symmDiff] at hm; tauto
              · exact (hd_lt _ (List.mem_toFinset.mp h_in)).le
            · intro heq'
              have hm := split_mem_symmDiff u v heq
              rw [← heq', Finset.mem_symmDiff] at hm; tauto
          rw [← hs] at hsd
          exact mem_iff_of_lt_split h' hsd
      have hdiff : ∀ u ∈ A, ∀ v ∈ A, (d ∈ u ↔ d ∉ v) → (d ∈ f u ↔ d ∉ f v) := by
        intro u hu v hv huv
        have hne : u ≠ v := by intro heq; subst heq; tauto
        obtain ⟨h', hs⟩ := hsp u hu v hv hne
        have hsd : split u v hne = d := by
          rw [split_eq_iff]
          constructor
          · rw [Finset.mem_symmDiff]; tauto
          · intro e he
            have hu_e : e ∉ u := by
              intro h1
              have hm := hsub u hu h1
              rw [List.toFinset_cons, Finset.mem_insert] at hm
              rcases hm with rfl | h2
              · exact lt_irrefl _ he
              · exact not_lt_of_gt (hd_lt e (List.mem_toFinset.mp h2)) he
            have hv_e : e ∉ v := by
              intro h1
              have hm := hsub v hv h1
              rw [List.toFinset_cons, Finset.mem_insert] at hm
              rcases hm with rfl | h2
              · exact lt_irrefl _ he
              · exact not_lt_of_gt (hd_lt e (List.mem_toFinset.mp h2)) he
            simp [hu_e, hv_e]
        rw [hsd] at hs
        have hm := split_mem_symmDiff (f u) (f v) h'
        rw [hs, Finset.mem_symmDiff] at hm; tauto
      by_cases h0 : A0.Nonempty
      · have h0_mem : h0.choose ∈ A ∧ d ∉ h0.choose := Finset.mem_filter.mp h0.choose_spec
        have hf_def : flip = decide (d ∈ f h0.choose) := by simp [flip, h0]
        rw [hf_def]
        by_cases hdx : d ∈ x
        · have := hdiff h0.choose h0_mem.1 x hx (by tauto)
          simp only [hdx, decide_true, Bool.xor_true]
          by_cases hd0 : d ∈ f h0.choose <;> simp_all
        · have := hagree h0.choose h0_mem.1 x hx (by tauto)
          simp only [hdx, decide_false, Bool.xor_false]
          by_cases hd0 : d ∈ f h0.choose <;> simp_all
      · have hx_in : d ∈ x := by
          by_contra hdx; exact h0 ⟨x, Finset.mem_filter.mpr ⟨hx, hdx⟩⟩
        have h1 : (A.filter (d ∈ ·)).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hx_in⟩⟩
        have h1_mem : h1.choose ∈ A ∧ d ∈ h1.choose := Finset.mem_filter.mp h1.choose_spec
        have hf_def : flip = !decide (d ∈ f h1.choose) := by simp [flip, h0, h1]
        have := hagree h1.choose h1_mem.1 x hx (by tauto)
        rw [hf_def]
        simp only [hx_in, decide_true, Bool.xor_true]
        by_cases hd1 : d ∈ f h1.choose <;> simp_all
    let f0 : Finset α → Finset α := fun x => (f x).erase d
    let f1 : Finset α → Finset α := fun x => (f (insert d x)).erase d
    have hsp0 : ∀ x ∈ A0, ∀ y ∈ A0, (h : x ≠ y) →
        ∃ h' : f0 x ≠ f0 y, split (f0 x) (f0 y) h' = split x y h := by
      intro x hx y hy hxy
      obtain ⟨hxA, hdx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hdy⟩ := Finset.mem_filter.mp hy
      obtain ⟨h', hs⟩ := hsp x hxA y hyA hxy
      have hfd : d ∈ f x ↔ d ∈ f y := by
        have hx' := hflip x hxA
        have hy' := hflip y hyA
        simp only [hdx, hdy, decide_false, Bool.xor_false] at hx' hy'
        rw [← decide_eq_decide]; exact hx'.trans hy'.symm
      have hsd : symmDiff (f0 x) (f0 y) = symmDiff (f x) (f y) := by
        ext e; simp only [f0, Finset.mem_symmDiff, Finset.mem_erase]
        by_cases he : e = d
        · subst he; tauto
        · simp [he]
      have hne' : f0 x ≠ f0 y := by
        intro heq; apply h'
        apply symmDiff_eq_bot.mp
        rw [← hsd]; exact symmDiff_eq_bot.mpr heq
      refine ⟨hne', ?_⟩
      simp only [split, hsd]
      exact hs
    have hsp1 : ∀ x ∈ A1, ∀ y ∈ A1, (h : x ≠ y) →
        ∃ h' : f1 x ≠ f1 y, split (f1 x) (f1 y) h' = split x y h := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
      obtain ⟨hxA, hdx⟩ := Finset.mem_filter.mp hx'
      obtain ⟨hyA, hdy⟩ := Finset.mem_filter.mp hy'
      have hx_ins : insert d (x'.erase d) = x' := Finset.insert_erase hdx
      have hy_ins : insert d (y'.erase d) = y' := Finset.insert_erase hdy
      have hne' : x' ≠ y' := by intro heq; subst heq; exact hxy rfl
      obtain ⟨h', hs⟩ := hsp x' hxA y' hyA hne'
      have hfd : d ∈ f x' ↔ d ∈ f y' := by
        have hx'' := hflip x' hxA
        have hy'' := hflip y' hyA
        simp only [hdx, hdy, decide_true, Bool.xor_true] at hx'' hy''
        rw [← decide_eq_decide]; exact hx''.trans hy''.symm
      have hsd_f : symmDiff (f1 (x'.erase d)) (f1 (y'.erase d)) = symmDiff (f x') (f y') := by
        ext e; simp only [f1, hx_ins, hy_ins, Finset.mem_symmDiff, Finset.mem_erase]
        by_cases he : e = d
        · subst he; tauto
        · simp [he]
      have hsd_x : symmDiff (x'.erase d) (y'.erase d) = symmDiff x' y' := by
        ext e; simp only [Finset.mem_symmDiff, Finset.mem_erase]
        by_cases he : e = d
        · subst he; tauto
        · simp [he]
      have hne_f : f1 (x'.erase d) ≠ f1 (y'.erase d) := by
        intro heq; apply h'
        apply symmDiff_eq_bot.mp
        rw [← hsd_f]; exact symmDiff_eq_bot.mpr heq
      refine ⟨hne_f, ?_⟩
      simp only [split, hsd_f, hsd_x]
      exact hs
    have hsub0 : ∀ x ∈ A0, x ⊆ rest.toFinset := by
      intro x hx e he
      obtain ⟨hxA, hdx⟩ := Finset.mem_filter.mp hx
      have hm := hsub x hxA he
      rw [List.toFinset_cons, Finset.mem_insert] at hm
      exact hm.resolve_left (fun h => hdx (h ▸ he))
    have hfsub0 : ∀ x ∈ A0, f0 x ⊆ rest.toFinset := by
      intro x hx e he
      obtain ⟨hxA, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨hne, he'⟩ := Finset.mem_erase.mp he
      have hm := hfsub x hxA he'
      rw [List.toFinset_cons, Finset.mem_insert] at hm
      exact hm.resolve_left hne
    have hsub1 : ∀ x ∈ A1, x ⊆ rest.toFinset := by
      intro x hx e he
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      obtain ⟨hxA, _⟩ := Finset.mem_filter.mp hx'
      obtain ⟨hne, he'⟩ := Finset.mem_erase.mp he
      have hm := hsub x' hxA he'
      rw [List.toFinset_cons, Finset.mem_insert] at hm
      exact hm.resolve_left hne
    have hfsub1 : ∀ x ∈ A1, f1 x ⊆ rest.toFinset := by
      intro x hx e he
      rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
      obtain ⟨hxA, hdx⟩ := Finset.mem_filter.mp hx'
      obtain ⟨hne, he'⟩ := Finset.mem_erase.mp he
      have hx_ins : insert d (x'.erase d) = x' := Finset.insert_erase hdx
      have hm := hfsub x' hxA (by simpa [f1, hx_ins] using he')
      rw [List.toFinset_cons, Finset.mem_insert] at hm
      exact hm.resolve_left hne
    obtain ⟨η0, hη0_eq, hη0_sp⟩ := ext_split_list rest hpw' A0 f0 hsub0 hfsub0 hsp0
    obtain ⟨η1, hη1_eq, hη1_sp⟩ := ext_split_list rest hpw' A1 f1 hsub1 hfsub1 hsp1
    have hsub_erase : ∀ (x : {s : Finset α // s ⊆ (d :: rest).toFinset}),
        x.1.erase d ⊆ rest.toFinset := by
      intro x e he
      obtain ⟨hne, he'⟩ := Finset.mem_erase.mp he
      have hm := x.2 he'
      rw [List.toFinset_cons, Finset.mem_insert] at hm
      exact hm.resolve_left hne
    have hsub_ins : ∀ (b : Bool) (t : {s : Finset α // s ⊆ rest.toFinset}),
        (if b then insert d t.1 else t.1) ⊆ (d :: rest).toFinset := by
      intro b t e he
      rw [List.toFinset_cons, Finset.mem_insert]
      cases b
      · simp at he; exact Or.inr (t.2 he)
      · simp at he; rcases he with rfl | h
        · exact Or.inl rfl
        · exact Or.inr (t.2 h)
    let toF : {s : Finset α // s ⊆ (d :: rest).toFinset} →
        {s : Finset α // s ⊆ (d :: rest).toFinset} := fun x =>
      let b := xor flip (decide (d ∈ x.1))
      let tail := if d ∈ x.1 then η1 ⟨x.1.erase d, hsub_erase x⟩ else η0 ⟨x.1.erase d, hsub_erase x⟩
      ⟨if b then insert d tail.1 else tail.1, hsub_ins b tail⟩
    let invF : {s : Finset α // s ⊆ (d :: rest).toFinset} →
        {s : Finset α // s ⊆ (d :: rest).toFinset} := fun y =>
      let b := xor flip (decide (d ∈ y.1))
      let tail := if b then η1.symm ⟨y.1.erase d, hsub_erase y⟩ else η0.symm ⟨y.1.erase d, hsub_erase y⟩
      ⟨if b then insert d tail.1 else tail.1, hsub_ins b tail⟩
    let η : Equiv.Perm {s : Finset α // s ⊆ (d :: rest).toFinset} :=
      { toFun := toF
        invFun := invF
        left_inv := fun x => by
          apply Subtype.ext
          dsimp [toF, invF]
          by_cases hx : d ∈ x.1
          · have hnot : d ∉ (η1 ⟨x.1.erase d, hsub_erase x⟩).1 :=
              fun hm => hd_not_rest ((η1 ⟨x.1.erase d, hsub_erase x⟩).2 hm)
            have hxor : xor flip (decide (d ∈ if xor flip true then insert d (η1 ⟨x.1.erase d, hsub_erase x⟩).1 else (η1 ⟨x.1.erase d, hsub_erase x⟩).1)) = true := by
              cases flip <;> simp [hnot]
            have hmem_d : decide (d ∈ if xor flip true then insert d (η1 ⟨x.1.erase d, hsub_erase x⟩).1 else (η1 ⟨x.1.erase d, hsub_erase x⟩).1) = !flip := by
              cases flip <;> simp [hnot]
            have her : (if xor flip true then insert d (η1 ⟨x.1.erase d, hsub_erase x⟩).1 else (η1 ⟨x.1.erase d, hsub_erase x⟩).1).erase d = (η1 ⟨x.1.erase d, hsub_erase x⟩).1 := by
              cases flip <;> simp [Finset.erase_insert hnot, Finset.erase_eq_of_notMem hnot]
            simp only [hx, decide_true, ↓reduceIte, hmem_d]
            have hfx : xor flip (!flip) = true := by cases flip <;> rfl
            simp only [hfx, ↓reduceIte]
            have hsub1 : (if xor flip true then insert d (η1 ⟨x.1.erase d, hsub_erase x⟩).1 else (η1 ⟨x.1.erase d, hsub_erase x⟩).1).erase d ⊆ rest.toFinset := by
              rw [her]; exact (η1 ⟨x.1.erase d, hsub_erase x⟩).2
            have heq : (⟨(if xor flip true then insert d (η1 ⟨x.1.erase d, hsub_erase x⟩).1 else (η1 ⟨x.1.erase d, hsub_erase x⟩).1).erase d, hsub1⟩ : {s : Finset α // s ⊆ rest.toFinset}) = η1 ⟨x.1.erase d, hsub_erase x⟩ := Subtype.ext her
            rw [heq, Equiv.symm_apply_apply]
            exact Finset.insert_erase hx
          · have hnot : d ∉ (η0 ⟨x.1.erase d, hsub_erase x⟩).1 :=
              fun hm => hd_not_rest ((η0 ⟨x.1.erase d, hsub_erase x⟩).2 hm)
            have hmem_d : decide (d ∈ if xor flip false then insert d (η0 ⟨x.1.erase d, hsub_erase x⟩).1 else (η0 ⟨x.1.erase d, hsub_erase x⟩).1) = flip := by
              cases flip <;> simp [hnot]
            have her : (if xor flip false then insert d (η0 ⟨x.1.erase d, hsub_erase x⟩).1 else (η0 ⟨x.1.erase d, hsub_erase x⟩).1).erase d = (η0 ⟨x.1.erase d, hsub_erase x⟩).1 := by
              cases flip <;> simp [Finset.erase_insert hnot, Finset.erase_eq_of_notMem hnot]
            simp only [hx, decide_false, ↓reduceIte, hmem_d]
            have hfx : xor flip flip = false := by cases flip <;> rfl
            simp only [hfx, Bool.false_eq_true, ↓reduceIte]
            have hsub0' : (if xor flip false then insert d (η0 ⟨x.1.erase d, hsub_erase x⟩).1 else (η0 ⟨x.1.erase d, hsub_erase x⟩).1).erase d ⊆ rest.toFinset := by
              rw [her]; exact (η0 ⟨x.1.erase d, hsub_erase x⟩).2
            have heq : (⟨(if xor flip false then insert d (η0 ⟨x.1.erase d, hsub_erase x⟩).1 else (η0 ⟨x.1.erase d, hsub_erase x⟩).1).erase d, hsub0'⟩ : {s : Finset α // s ⊆ rest.toFinset}) = η0 ⟨x.1.erase d, hsub_erase x⟩ := Subtype.ext her
            rw [heq, Equiv.symm_apply_apply]
            exact Finset.erase_eq_of_notMem hx
        right_inv := fun y => by
          apply Subtype.ext
          dsimp [toF, invF]
          by_cases hb : xor flip (decide (d ∈ y.1)) = true
          · have hnot : d ∉ (η1.symm ⟨y.1.erase d, hsub_erase y⟩).1 :=
              fun hm => hd_not_rest ((η1.symm ⟨y.1.erase d, hsub_erase y⟩).2 hm)
            have hmem : d ∈ insert d (η1.symm ⟨y.1.erase d, hsub_erase y⟩).1 := Finset.mem_insert_self _ _
            simp only [hb, ↓reduceIte, hmem, decide_true]
            have her : (insert d (η1.symm ⟨y.1.erase d, hsub_erase y⟩).1).erase d = (η1.symm ⟨y.1.erase d, hsub_erase y⟩).1 :=
              Finset.erase_insert hnot
            have hsub1 : (insert d (η1.symm ⟨y.1.erase d, hsub_erase y⟩).1).erase d ⊆ rest.toFinset := by
              rw [her]; exact (η1.symm ⟨y.1.erase d, hsub_erase y⟩).2
            have heq : (⟨(insert d (η1.symm ⟨y.1.erase d, hsub_erase y⟩).1).erase d, hsub1⟩ : {s : Finset α // s ⊆ rest.toFinset}) = η1.symm ⟨y.1.erase d, hsub_erase y⟩ := Subtype.ext her
            rw [heq, Equiv.apply_symm_apply]
            by_cases hfl : xor flip true = true
            · simp only [hfl, ↓reduceIte]
              have hd' : d ∈ y.1 := by
                cases h : flip
                · rw [h] at hb; exact of_decide_eq_true (by simpa [Bool.false_xor] using hb)
                · rw [h] at hfl; cases hfl
              exact Finset.insert_erase hd'
            · simp only [hfl, Bool.false_eq_true, ↓reduceIte]
              have hd' : d ∉ y.1 := by
                cases h : flip
                · rw [h] at hfl; exact absurd rfl hfl
                · rw [h] at hb; exact of_decide_eq_false (by simpa [Bool.true_xor] using hb)
              exact Finset.erase_eq_of_notMem hd'
          · have hbf : xor flip (decide (d ∈ y.1)) = false := Bool.eq_false_iff.mpr hb
            have hnot : d ∉ (η0.symm ⟨y.1.erase d, hsub_erase y⟩).1 :=
              fun hm => hd_not_rest ((η0.symm ⟨y.1.erase d, hsub_erase y⟩).2 hm)
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, hnot, decide_false]
            have her : (η0.symm ⟨y.1.erase d, hsub_erase y⟩).1.erase d = (η0.symm ⟨y.1.erase d, hsub_erase y⟩).1 :=
              Finset.erase_eq_of_notMem hnot
            have hsub0' : (η0.symm ⟨y.1.erase d, hsub_erase y⟩).1.erase d ⊆ rest.toFinset := by
              rw [her]; exact (η0.symm ⟨y.1.erase d, hsub_erase y⟩).2
            have heq : (⟨(η0.symm ⟨y.1.erase d, hsub_erase y⟩).1.erase d, hsub0'⟩ : {s : Finset α // s ⊆ rest.toFinset}) = η0.symm ⟨y.1.erase d, hsub_erase y⟩ := Subtype.ext her
            rw [heq, Equiv.apply_symm_apply]
            by_cases hfl : xor flip false = true
            · simp only [hfl, ↓reduceIte]
              have hd' : d ∈ y.1 := by
                cases h : flip
                · rw [h] at hfl; cases hfl
                · rw [h] at hbf; exact of_decide_eq_true (by simpa [Bool.true_xor] using hbf)
              exact Finset.insert_erase hd'
            · simp only [hfl, Bool.false_eq_true, ↓reduceIte]
              have hd' : d ∉ y.1 := by
                cases h : flip
                · rw [h] at hbf; exact of_decide_eq_false (by simpa [Bool.false_xor] using hbf)
                · rw [h] at hfl; exact absurd rfl hfl
              exact Finset.erase_eq_of_notMem hd' }
    refine ⟨η, ?_, ?_⟩
    · intro x hx
      show (toF ⟨x, hsub x hx⟩).1 = f x
      dsimp [toF]
      have hfd := hflip x hx
      by_cases hdx : d ∈ x
      · have hx1 : x.erase d ∈ A1 := Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hdx⟩, rfl⟩
        have htail : (η1 ⟨x.erase d, hsub_erase ⟨x, hsub x hx⟩⟩).1 = (f x).erase d := by
          have := hη1_eq (x.erase d) hx1
          simpa [f1, Finset.insert_erase hdx] using this
        simp only [hdx, decide_true, ↓reduceIte, htail]
        have hfd' : (flip ^^ true) = decide (d ∈ f x) := by simpa [hdx] using hfd.symm
        rw [hfd']
        by_cases hdf : d ∈ f x
        · simp [hdf, Finset.insert_erase hdf]
        · simp [hdf, Finset.erase_eq_of_notMem hdf]
      · have hx0 : x ∈ A0 := Finset.mem_filter.mpr ⟨hx, hdx⟩
        have htail : (η0 ⟨x.erase d, hsub_erase ⟨x, hsub x hx⟩⟩).1 = (f x).erase d := by
          have heq : (⟨x.erase d, hsub_erase ⟨x, hsub x hx⟩⟩ : {s : Finset α // s ⊆ rest.toFinset}) =
              ⟨x, hsub0 x hx0⟩ := Subtype.ext (Finset.erase_eq_of_notMem hdx)
          rw [heq]
          exact hη0_eq x hx0
        simp only [hdx, decide_false, ↓reduceIte, htail]
        have hfd' : (flip ^^ false) = decide (d ∈ f x) := by simpa [hdx] using hfd.symm
        rw [hfd']
        by_cases hdf : d ∈ f x
        · simp [hdf, Finset.insert_erase hdf]
        · simp [hdf, Finset.erase_eq_of_notMem hdf]
    · intro x y hxy
      have hx_ne_y : x.1 ≠ y.1 := fun heq => hxy (Subtype.ext heq)
      have hd_min : ∀ z : {s : Finset α // s ⊆ (d :: rest).toFinset}, ∀ e < d, e ∉ z.1 := by
        intro z e he hm
        have hmem := z.2 hm
        rw [List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with rfl | hr
        · exact lt_irrefl _ he
        · exact not_lt_of_gt (hd_lt e (List.mem_toFinset.mp hr)) he
      by_cases hdx : d ∈ x.1 <;> by_cases hdy : d ∈ y.1
      · -- Both contain d
        have her_ne : (⟨x.1.erase d, hsub_erase x⟩ : {s : Finset α // s ⊆ rest.toFinset}) ≠
            ⟨y.1.erase d, hsub_erase y⟩ := by
          intro heq; apply hx_ne_y
          have h1 : x.1.erase d = y.1.erase d := congrArg Subtype.val heq
          rw [← Finset.insert_erase hdx, ← Finset.insert_erase hdy, h1]
        have hsp_tail := hη1_sp ⟨x.1.erase d, hsub_erase x⟩ ⟨y.1.erase d, hsub_erase y⟩ her_ne
        have hsd1 : symmDiff (η x).1 (η y).1 =
            symmDiff (η1 ⟨x.1.erase d, hsub_erase x⟩).1 (η1 ⟨y.1.erase d, hsub_erase y⟩).1 := by
          ext e; simp only [η, Equiv.coe_fn_mk, toF, hdx, hdy, decide_true, ↓reduceIte,
            Finset.mem_symmDiff]
          by_cases hed : e = d
          · subst hed
            have hn1 : e ∉ (η1 ⟨x.1.erase e, hsub_erase x⟩).1 :=
              fun hm => hd_not_rest ((η1 ⟨x.1.erase e, hsub_erase x⟩).2 hm)
            have hn2 : e ∉ (η1 ⟨y.1.erase e, hsub_erase y⟩).1 :=
              fun hm => hd_not_rest ((η1 ⟨y.1.erase e, hsub_erase y⟩).2 hm)
            cases flip
            · simp only [Bool.false_xor, ↓reduceIte, Finset.mem_insert, true_or, not_true_eq_false, and_false, or_self]
              exact iff_of_false id fun h => h.elim (fun ⟨h1, _⟩ => hn1 h1) (fun ⟨h2, _⟩ => hn2 h2)
            · simp only [Bool.true_xor, Bool.false_eq_true, ↓reduceIte]
              exact iff_of_false (fun h => h.elim (fun ⟨h1, _⟩ => hn1 h1) (fun ⟨h2, _⟩ => hn2 h2))
                                 (fun h => h.elim (fun ⟨h1, _⟩ => hn1 h1) (fun ⟨h2, _⟩ => hn2 h2))
          · cases flip <;> simp [Bool.xor_true, Bool.xor_false, Finset.mem_insert, hed]
        have hsd2 : symmDiff x.1 y.1 = symmDiff (x.1.erase d) (y.1.erase d) := by
          ext e; simp only [Finset.mem_symmDiff, Finset.mem_erase]
          by_cases he : e = d
          · subst he; simp [hdx, hdy]
          · simp [he]
        exact (split_congr _ _ hsd1).trans (hsp_tail.trans (split_congr _ _ hsd2.symm))
      · -- d ∈ x, d ∉ y -> split = d on both sides
        have hs1 : split x.1 y.1 hx_ne_y = d := by
          rw [split_eq_iff]
          exact ⟨by rw [Finset.mem_symmDiff]; tauto, fun e he => by simp [hd_min x e he, hd_min y e he]⟩
        rw [hs1, split_eq_iff]
        refine ⟨?_, fun e he => by simp [hd_min (η x) e he, hd_min (η y) e he]⟩
        have hn1 : d ∉ (η1 ⟨x.1.erase d, hsub_erase x⟩).1 :=
          fun hm => hd_not_rest ((η1 ⟨x.1.erase d, hsub_erase x⟩).2 hm)
        have hn0 : d ∉ (η0 ⟨y.1.erase d, hsub_erase y⟩).1 :=
          fun hm => hd_not_rest ((η0 ⟨y.1.erase d, hsub_erase y⟩).2 hm)
        simp only [η, Equiv.coe_fn_mk, toF, hdx, hdy, decide_true, decide_false, ↓reduceIte,
          Finset.mem_symmDiff]
        cases flip <;> simp [hn1, hn0]
      · -- d ∉ x, d ∈ y -> split = d on both sides
        have hs1 : split x.1 y.1 hx_ne_y = d := by
          rw [split_eq_iff]
          exact ⟨by rw [Finset.mem_symmDiff]; tauto, fun e he => by simp [hd_min x e he, hd_min y e he]⟩
        rw [hs1, split_eq_iff]
        refine ⟨?_, fun e he => by simp [hd_min (η x) e he, hd_min (η y) e he]⟩
        have hn0 : d ∉ (η0 ⟨x.1.erase d, hsub_erase x⟩).1 :=
          fun hm => hd_not_rest ((η0 ⟨x.1.erase d, hsub_erase x⟩).2 hm)
        have hn1 : d ∉ (η1 ⟨y.1.erase d, hsub_erase y⟩).1 :=
          fun hm => hd_not_rest ((η1 ⟨y.1.erase d, hsub_erase y⟩).2 hm)
        simp only [η, Equiv.coe_fn_mk, toF, hdx, hdy, decide_true, decide_false, ↓reduceIte,
          Finset.mem_symmDiff]
        cases flip <;> simp [hn0, hn1]
      · -- Neither contains d
        have her_ne : (⟨x.1.erase d, hsub_erase x⟩ : {s : Finset α // s ⊆ rest.toFinset}) ≠
            ⟨y.1.erase d, hsub_erase y⟩ := by
          intro heq; apply hx_ne_y
          have h1 : x.1.erase d = y.1.erase d := congrArg Subtype.val heq
          rw [← Finset.erase_eq_of_notMem hdx, ← Finset.erase_eq_of_notMem hdy, h1]
        have hsp_tail := hη0_sp ⟨x.1.erase d, hsub_erase x⟩ ⟨y.1.erase d, hsub_erase y⟩ her_ne
        have hsd1 : symmDiff (η x).1 (η y).1 =
            symmDiff (η0 ⟨x.1.erase d, hsub_erase x⟩).1 (η0 ⟨y.1.erase d, hsub_erase y⟩).1 := by
          ext e; simp only [η, Equiv.coe_fn_mk, toF, hdx, hdy, decide_false, ↓reduceIte,
            Finset.mem_symmDiff]
          by_cases hed : e = d
          · subst hed
            have hn1 : e ∉ (η0 ⟨x.1.erase e, hsub_erase x⟩).1 :=
              fun hm => hd_not_rest ((η0 ⟨x.1.erase e, hsub_erase x⟩).2 hm)
            have hn2 : e ∉ (η0 ⟨y.1.erase e, hsub_erase y⟩).1 :=
              fun hm => hd_not_rest ((η0 ⟨y.1.erase e, hsub_erase y⟩).2 hm)
            cases flip
            · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
            · simp only [Bool.true_xor, Bool.not_false, ↓reduceIte, Finset.mem_insert, true_or, not_true_eq_false, and_false, or_self]
              exact iff_of_false id fun h => h.elim (fun ⟨h1, _⟩ => hn1 h1) (fun ⟨h2, _⟩ => hn2 h2)
          · cases flip <;> simp [Bool.xor_false, Finset.mem_insert, hed]
        have hsd2 : symmDiff x.1 y.1 = symmDiff (x.1.erase d) (y.1.erase d) := by
          ext e; simp only [Finset.mem_symmDiff, Finset.mem_erase]
          by_cases he : e = d
          · subst he; tauto
          · simp [he]
        exact (split_congr _ _ hsd1).trans (hsp_tail.trans (split_congr _ _ hsd2.symm))

/-- Lemma 2.2: Every finite split-preserving map on `Finset α` extends to a split-preserving
permutation of `Finset α`. -/
private lemma ext_split {α : Type} [LinearOrder α] (A : Finset (Finset α))
    (f : Finset α → Finset α)
    (hsp : ∀ x ∈ A, ∀ y ∈ A, (h : x ≠ y) → ∃ h' : f x ≠ f y, split (f x) (f y) h' = split x y h) :
    ∃ σ : Equiv.Perm (Finset α),
      (∀ x ∈ A, σ x = f x) ∧
      (∀ x y (h : x ≠ y), split (σ x) (σ y) (σ.injective.ne h) = split x y h) := by
  let S : Finset α := A.biUnion (fun x => x ∪ f x)
  let ds : List α := S.sort (· ≤ ·)
  have hds_set : ds.toFinset = S := Finset.sort_toFinset _ _
  have hpw : ds.Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp (fun {x y} ⟨hle, hne⟩ => lt_of_le_of_ne hle hne)
  have hsub : ∀ x ∈ A, x ⊆ ds.toFinset := by
    intro x hx e he; rw [hds_set]
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_union_left _ he⟩
  have hfsub : ∀ x ∈ A, f x ⊆ ds.toFinset := by
    intro x hx e he; rw [hds_set]
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_union_right _ he⟩
  obtain ⟨η, hη_eq, hη_sp⟩ := ext_split_list ds hpw A f hsub hfsub hsp
  let σ : Equiv.Perm (Finset α) :=
    { toFun := fun x => (η ⟨x ∩ ds.toFinset, Finset.inter_subset_right⟩).1 ∪ (x \ ds.toFinset)
      invFun := fun y => (η.symm ⟨y ∩ ds.toFinset, Finset.inter_subset_right⟩).1 ∪ (y \ ds.toFinset)
      left_inv := fun x => by
        dsimp only
        have hdisj := (η ⟨x ∩ ds.toFinset, Finset.inter_subset_right⟩).2
        have h1 : ((η ⟨x ∩ ds.toFinset, Finset.inter_subset_right⟩).1 ∪ (x \ ds.toFinset)) ∩ ds.toFinset =
            (η ⟨x ∩ ds.toFinset, Finset.inter_subset_right⟩).1 := by
          ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨h | ⟨_, hn⟩, hs⟩
            · exact h
            · exact absurd hs hn
          · intro h; exact ⟨Or.inl h, hdisj h⟩
        have h2 : ((η ⟨x ∩ ds.toFinset, Finset.inter_subset_right⟩).1 ∪ (x \ ds.toFinset)) \ ds.toFinset =
            x \ ds.toFinset := by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hn⟩
            · exact absurd (hdisj h) hn
            · exact h
          · rintro ⟨hx, hn⟩; exact ⟨Or.inr ⟨hx, hn⟩, hn⟩
        rw [h2]
        have heq : (⟨_, Finset.inter_subset_right⟩ : {s : Finset α // s ⊆ ds.toFinset}) =
            η ⟨x ∩ ds.toFinset, Finset.inter_subset_right⟩ := Subtype.ext h1
        rw [heq, Equiv.symm_apply_apply]
        ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      right_inv := fun y => by
        dsimp only
        have hdisj := (η.symm ⟨y ∩ ds.toFinset, Finset.inter_subset_right⟩).2
        have h1 : ((η.symm ⟨y ∩ ds.toFinset, Finset.inter_subset_right⟩).1 ∪ (y \ ds.toFinset)) ∩ ds.toFinset =
            (η.symm ⟨y ∩ ds.toFinset, Finset.inter_subset_right⟩).1 := by
          ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨h | ⟨_, hn⟩, hs⟩
            · exact h
            · exact absurd hs hn
          · intro h; exact ⟨Or.inl h, hdisj h⟩
        have h2 : ((η.symm ⟨y ∩ ds.toFinset, Finset.inter_subset_right⟩).1 ∪ (y \ ds.toFinset)) \ ds.toFinset =
            y \ ds.toFinset := by
          ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hn⟩
            · exact absurd (hdisj h) hn
            · exact h
          · rintro ⟨hy, hn⟩; exact ⟨Or.inr ⟨hy, hn⟩, hn⟩
        rw [h2]
        have heq : (⟨_, Finset.inter_subset_right⟩ : {s : Finset α // s ⊆ ds.toFinset}) =
            η.symm ⟨y ∩ ds.toFinset, Finset.inter_subset_right⟩ := Subtype.ext h1
        rw [heq, Equiv.apply_symm_apply]
        ext e; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto }
  refine ⟨σ, ?_, ?_⟩
  · intro x hx
    have hxs : x ⊆ ds.toFinset := hsub x hx
    have h1 : x ∩ ds.toFinset = x := Finset.inter_eq_left.mpr hxs
    have h2 : x \ ds.toFinset = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hxs
    show (η ⟨x ∩ ds.toFinset, _⟩).1 ∪ (x \ ds.toFinset) = f x
    rw [h2, Finset.union_empty]
    have heq : (⟨x ∩ ds.toFinset, Finset.inter_subset_right⟩ : {s : Finset α // s ⊆ ds.toFinset}) =
        ⟨x, hxs⟩ := Subtype.ext h1
    rw [heq, hη_eq x hx]
  · intro x y hxy
    let xs : {s : Finset α // s ⊆ ds.toFinset} := ⟨x ∩ ds.toFinset, Finset.inter_subset_right⟩
    let ys : {s : Finset α // s ⊆ ds.toFinset} := ⟨y ∩ ds.toFinset, Finset.inter_subset_right⟩
    have hsd_in : ∀ e ∈ ds.toFinset, e ∈ symmDiff (σ x) (σ y) ↔ e ∈ symmDiff (η xs).1 (η ys).1 := by
      intro e he
      simp [σ, xs, ys, Finset.mem_symmDiff, he]
    have hsd_out : ∀ e ∉ ds.toFinset, e ∈ symmDiff (σ x) (σ y) ↔ e ∈ symmDiff x y := by
      intro e he
      have hn1 : e ∉ (η xs).1 := fun hm => he ((η xs).2 hm)
      have hn2 : e ∉ (η ys).1 := fun hm => he ((η ys).2 hm)
      simp [σ, xs, ys, Finset.mem_symmDiff, he, hn1, hn2]
    have hsd_x_in : ∀ e ∈ ds.toFinset, e ∈ symmDiff x y ↔ e ∈ symmDiff xs.1 ys.1 := by
      intro e he; simp [xs, ys, Finset.mem_symmDiff, he]
    by_cases hsi : xs = ys
    · have hηeq : η xs = η ys := congrArg η hsi
      have hsd_eq : symmDiff (σ x) (σ y) = symmDiff x y := by
        ext e
        by_cases he : e ∈ ds.toFinset
        · have : η xs = η ys := hηeq
          have h1 : (η xs).1 = (η ys).1 := congrArg Subtype.val this
          have h2 : xs.1 = ys.1 := congrArg Subtype.val hsi
          rw [hsd_in e he, hsd_x_in e he, h1, h2]
          simp [Finset.mem_symmDiff]
        · exact hsd_out e he
      simp only [split, hsd_eq]
    · have hs_eq := hη_sp xs ys hsi
      have hmem_s := split_mem_symmDiff xs.1 ys.1 (fun h => hsi (Subtype.ext h))
      have hmem_d : split xs.1 ys.1 (fun h => hsi (Subtype.ext h)) ∈ ds.toFinset := by
        rw [Finset.mem_symmDiff] at hmem_s
        rcases hmem_s with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact xs.2 h1
        · exact ys.2 h2
      have hmem_ηs := split_mem_symmDiff (η xs).1 (η ys).1 (fun h => hsi (η.injective (Subtype.ext h)))
      have hmem_ηd : split (η xs).1 (η ys).1 (fun h => hsi (η.injective (Subtype.ext h))) ∈ ds.toFinset := by
        rw [Finset.mem_symmDiff] at hmem_ηs
        rcases hmem_ηs with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact (η xs).2 h1
        · exact (η ys).2 h2
      rw [split_eq_iff]
      set d0 := split x y hxy
      constructor
      · by_cases hd0 : d0 ∈ ds.toFinset
        · rw [hsd_in d0 hd0]
          have hm0 : d0 ∈ symmDiff xs.1 ys.1 := (hsd_x_in d0 hd0).mp (split_mem_symmDiff x y hxy)
          have hd0_eq : d0 = split xs.1 ys.1 (fun h => hsi (Subtype.ext h)) := by
            apply le_antisymm
            · apply Finset.le_min'; intro e he
              have hes : e ∈ ds.toFinset := by
                rw [Finset.mem_symmDiff] at he
                rcases he with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact xs.2 h1
                · exact ys.2 h2
              exact Finset.min'_le _ _ ((hsd_x_in e hes).mpr he)
            · exact Finset.min'_le _ _ hm0
          rw [hd0_eq, ← hs_eq]; exact hmem_ηs
        · exact (hsd_out d0 hd0).mpr (split_mem_symmDiff x y hxy)
      · intro e he
        by_contra hdiff
        have hmem_sym : e ∈ symmDiff (σ x) (σ y) := by rw [Finset.mem_symmDiff]; tauto
        by_cases hes : e ∈ ds.toFinset
        · have heη : e ∈ symmDiff (η xs).1 (η ys).1 := (hsd_in e hes).mp hmem_sym
          have hle1 : split (η xs).1 (η ys).1 (fun h => hsi (η.injective (Subtype.ext h))) ≤ e :=
            Finset.min'_le _ _ heη
          rw [hs_eq] at hle1
          have hmem_xy : split xs.1 ys.1 (fun h => hsi (Subtype.ext h)) ∈ symmDiff x y :=
            (hsd_x_in _ hmem_d).mpr hmem_s
          have hle2 : d0 ≤ split xs.1 ys.1 (fun h => hsi (Subtype.ext h)) := Finset.min'_le _ _ hmem_xy
          exact not_le_of_gt he (hle2.trans hle1)
        · have hexy : e ∈ symmDiff x y := (hsd_out e hes).mp hmem_sym
          exact not_le_of_gt he (Finset.min'_le _ _ hexy)

/-- Realization of a binary ultrametric on a finite set `U` inside `Finset α`. -/
private lemma realize_ultrametric_aux {α β : Type} [LinearOrder α]
    (δ : β → β → α)
    (hsym : ∀ u v, δ u v = δ v u)
    (hult : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → min (δ u v) (δ v w) ≤ δ u w)
    (hnotri : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → ¬(δ u v = δ v w ∧ δ v w = δ u w)) :
    ∀ n (U : Finset β), U.card ≤ n →
      ∃ x : β → Finset α,
        (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ h : x u ≠ x v, split (x u) (x v) h = δ u v) ∧
        (∀ u ∈ U, ∀ d ∈ x u, ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ δ a b ≤ d)
  | 0, U, hcard => by
    have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hU; exact ⟨fun _ => ∅, by simp, by simp⟩
  | n + 1, U, hcard => by
    by_cases hle1 : U.card ≤ 1
    · refine ⟨fun _ => ∅, ?_, by simp⟩
      intro u hu v hv huv
      exact absurd (Finset.card_le_one.mp hle1 u hu v hv) huv
    · push_neg at hle1
      let P : Finset (β × β) := (U ×ˢ U).filter (fun p => p.1 ≠ p.2)
      have hPne : P.Nonempty := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hle1
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩
      let vals : Finset α := P.image (fun p => δ p.1 p.2)
      let d0 : α := vals.min' (hPne.image _)
      have hd0_le : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → d0 ≤ δ u v := fun u hu v hv huv =>
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(u, v),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩, rfl⟩)
      obtain ⟨⟨a0, b0⟩, hab_mem, hab_eq⟩ := Finset.mem_image.mp (Finset.min'_mem vals (hPne.image _))
      obtain ⟨hab_prod, ha0b0⟩ := Finset.mem_filter.mp hab_mem
      obtain ⟨ha0, hb0⟩ := Finset.mem_product.mp hab_prod
      let U0 : Finset β := U.filter (fun u => u = a0 ∨ d0 < δ a0 u)
      let U1 : Finset β := U.filter (fun u => ¬(u = a0 ∨ d0 < δ a0 u))
      have ha0_U0 : a0 ∈ U0 := Finset.mem_filter.mpr ⟨ha0, Or.inl rfl⟩
      have hb0_U1 : b0 ∈ U1 := Finset.mem_filter.mpr ⟨hb0, by
        rintro (rfl | hlt)
        · exact ha0b0 rfl
        · change d0 < δ a0 b0 at hlt
          change δ a0 b0 = d0 at hab_eq
          exact lt_irrefl d0 (hab_eq ▸ hlt)⟩
      have hU0_lt : U0.card ≤ n := by
        have hss : U0 ⊂ U := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq => by
            have := heq ▸ hb0
            have h1 := (Finset.mem_filter.mp this).2
            have h2 := (Finset.mem_filter.mp hb0_U1).2
            exact h2 h1⟩
        exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hss).trans_le hcard)
      have hU1_lt : U1.card ≤ n := by
        have hss : U1 ⊂ U := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq => by
            have := heq ▸ ha0
            have h1 := (Finset.mem_filter.mp this).2
            have h2 := (Finset.mem_filter.mp ha0_U0).2
            exact h1 h2⟩
        exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hss).trans_le hcard)
      have hU0_gt : ∀ u ∈ U0, ∀ v ∈ U0, u ≠ v → d0 < δ u v := by
        intro u hu v hv huv
        obtain ⟨huU, huP⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvU, hvP⟩ := Finset.mem_filter.mp hv
        rcases huP with rfl | hdu
        · rcases hvP with rfl | hdv
          · exact absurd rfl huv
          · exact hdv
        · rcases hvP with rfl | hdv
          · rw [hsym]; exact hdu
          · by_cases hua : u = a0
            · subst hua; exact hdv
            · by_cases hva : v = a0
              · subst hva; rw [hsym]; exact hdu
              · have h1 := hult u a0 v hua (Ne.symm hva) huv
                rw [hsym u a0] at h1
                exact lt_of_lt_of_le (lt_min hdu hdv) h1
      have hU1_gt : ∀ u ∈ U1, ∀ v ∈ U1, u ≠ v → d0 < δ u v := by
        intro u hu v hv huv
        obtain ⟨huU, huP⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvU, hvP⟩ := Finset.mem_filter.mp hv
        push_neg at huP hvP
        have hau : δ a0 u = d0 := le_antisymm huP.2 (hd0_le a0 ha0 u huU huP.1.symm)
        have hav : δ a0 v = d0 := le_antisymm hvP.2 (hd0_le a0 ha0 v hvU hvP.1.symm)
        refine lt_of_le_of_ne (hd0_le u huU v hvU huv) ?_
        intro heq
        exact hnotri a0 u v huP.1.symm huv hvP.1.symm ⟨hau.trans heq, heq.symm.trans hav.symm⟩
      have hcross : ∀ u ∈ U0, ∀ v ∈ U1, δ u v = d0 := by
        intro u hu v hv
        obtain ⟨huU, huP⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvU, hvP⟩ := Finset.mem_filter.mp hv
        push_neg at hvP
        have huv' : u ≠ v := by rintro rfl; exact (Finset.mem_filter.mp hv).2 huP
        have hav : δ a0 v = d0 := le_antisymm hvP.2 (hd0_le a0 ha0 v hvU hvP.1.symm)
        apply le_antisymm _ (hd0_le u huU v hvU huv')
        by_contra hlt
        push_neg at hlt
        rcases huP with rfl | hdu
        · exact not_lt_of_ge hav.le hlt
        · by_cases hua : u = a0
          · subst hua; exact not_lt_of_ge hav.le hlt
          · have h1 := hult a0 u v (Ne.symm hua) huv' hvP.1.symm
            rw [hav] at h1
            exact not_lt_of_ge h1 (lt_min hdu hlt)
      obtain ⟨x0, hx0_sp, hx0_el⟩ := realize_ultrametric_aux δ hsym hult hnotri n U0 hU0_lt
      obtain ⟨x1, hx1_sp, hx1_el⟩ := realize_ultrametric_aux δ hsym hult hnotri n U1 hU1_lt
      have hx0_gt : ∀ u ∈ U0, ∀ d ∈ x0 u, d0 < d := by
        intro u hu d hd
        obtain ⟨a, ha, b, hb, hab, hle⟩ := hx0_el u hu d hd
        exact lt_of_lt_of_le (hU0_gt a ha b hb hab) hle
      have hx1_gt : ∀ u ∈ U1, ∀ d ∈ x1 u, d0 < d := by
        intro u hu d hd
        obtain ⟨a, ha, b, hb, hab, hle⟩ := hx1_el u hu d hd
        exact lt_of_lt_of_le (hU1_gt a ha b hb hab) hle
      let x : β → Finset α := fun u => if u ∈ U0 then x0 u else insert d0 (x1 u)
      refine ⟨x, ?_, ?_⟩
      · intro u hu v hv huv
        by_cases hu0 : u ∈ U0 <;> by_cases hv0 : v ∈ U0
        · obtain ⟨h', hs⟩ := hx0_sp u hu0 v hv0 huv
          exact ⟨by simpa [x, hu0, hv0] using h', by simpa [x, hu0, hv0] using hs⟩
        · have hv1 : v ∈ U1 := Finset.mem_filter.mpr ⟨hv, fun h => hv0 (Finset.mem_filter.mpr ⟨hv, h⟩)⟩
          have hd_not_u : d0 ∉ x0 u := fun hm => lt_irrefl d0 (hx0_gt u hu0 d0 hm)
          have hne : x u ≠ x v := by
            intro heq; apply hd_not_u
            have : d0 ∈ x v := by simp [x, hv0]
            rw [← heq] at this; simpa [x, hu0] using this
          refine ⟨hne, ?_⟩
          rw [split_eq_iff, hcross u hu0 v hv1]
          refine ⟨by rw [Finset.mem_symmDiff]; simp [x, hu0, hv0, hd_not_u], ?_⟩
          intro e he
          have h1 : e ∉ x0 u := fun hm => not_lt_of_gt (hx0_gt u hu0 e hm) he
          have h2 : e ∉ x1 v := fun hm => not_lt_of_gt (hx1_gt v hv1 e hm) he
          simp [x, hu0, hv0, h1, h2, he.ne]
        · have hu1 : u ∈ U1 := Finset.mem_filter.mpr ⟨hu, fun h => hu0 (Finset.mem_filter.mpr ⟨hu, h⟩)⟩
          have hd_not_v : d0 ∉ x0 v := fun hm => lt_irrefl d0 (hx0_gt v hv0 d0 hm)
          have hne : x u ≠ x v := by
            intro heq; apply hd_not_v
            have : d0 ∈ x u := by simp [x, hu0]
            rw [heq] at this; simpa [x, hv0] using this
          refine ⟨hne, ?_⟩
          rw [split_eq_iff, hsym, hcross v hv0 u hu1]
          refine ⟨by rw [Finset.mem_symmDiff]; simp [x, hu0, hv0, hd_not_v], ?_⟩
          intro e he
          have h1 : e ∉ x1 u := fun hm => not_lt_of_gt (hx1_gt u hu1 e hm) he
          have h2 : e ∉ x0 v := fun hm => not_lt_of_gt (hx0_gt v hv0 e hm) he
          simp [x, hu0, hv0, h1, h2, he.ne]
        · have hu1 : u ∈ U1 := Finset.mem_filter.mpr ⟨hu, fun h => hu0 (Finset.mem_filter.mpr ⟨hu, h⟩)⟩
          have hv1 : v ∈ U1 := Finset.mem_filter.mpr ⟨hv, fun h => hv0 (Finset.mem_filter.mpr ⟨hv, h⟩)⟩
          obtain ⟨h', hs⟩ := hx1_sp u hu1 v hv1 huv
          have hnu : d0 ∉ x1 u := fun hm => lt_irrefl d0 (hx1_gt u hu1 d0 hm)
          have hnv : d0 ∉ x1 v := fun hm => lt_irrefl d0 (hx1_gt v hv1 d0 hm)
          have hsd : symmDiff (insert d0 (x1 u)) (insert d0 (x1 v)) = symmDiff (x1 u) (x1 v) := by
            ext e; simp only [Finset.mem_symmDiff, Finset.mem_insert]
            by_cases he : e = d0
            · subst he; tauto
            · simp [he]
          have hne : x u ≠ x v := by
            intro heq; apply h'
            simp only [x, hu0, hv0, ↓reduceIte] at heq
            exact symmDiff_eq_bot.mp (hsd ▸ symmDiff_eq_bot.mpr heq)
          refine ⟨hne, ?_⟩
          simp only [split, x, hu0, hv0, ↓reduceIte, hsd]
          exact hs
      · intro u hu d hd
        by_cases hu0 : u ∈ U0
        · simp only [x, hu0, ↓reduceIte] at hd
          obtain ⟨a, ha, b, hb, hab, hle⟩ := hx0_el u hu0 d hd
          exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, hab, hle⟩
        · have hu1 : u ∈ U1 := Finset.mem_filter.mpr ⟨hu, fun h => hu0 (Finset.mem_filter.mpr ⟨hu, h⟩)⟩
          simp only [x, hu0, ↓reduceIte, Finset.mem_insert] at hd
          rcases hd with rfl | hd'
          · exact ⟨a0, ha0, b0, hb0, ha0b0, hab_eq.le⟩
          · obtain ⟨a, ha, b, hb, hab, hle⟩ := hx1_el u hu1 d hd'
            exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, hab, hle⟩

private lemma realize_ultrametric {α β : Type} [LinearOrder α] [Fintype β]
    (δ : β → β → α)
    (hsym : ∀ u v, δ u v = δ v u)
    (hult : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → min (δ u v) (δ v w) ≤ δ u w)
    (hnotri : ∀ u v w, u ≠ v → v ≠ w → u ≠ w → ¬(δ u v = δ v w ∧ δ v w = δ u w)) :
    ∃ x : β → Finset α,
      ∀ u v (h : u ≠ v), ∃ h' : x u ≠ x v, split (x u) (x v) h' = δ u v := by
  obtain ⟨x, hx, _⟩ := realize_ultrametric_aux δ hsym hult hnotri
    (Finset.univ : Finset β).card Finset.univ le_rfl
  exact ⟨x, fun u v h => hx u (Finset.mem_univ u) v (Finset.mem_univ v) h⟩

/-! ### Part 3: Red and blue orders on `L × L`, chains, blocks, Separation Lemma -/

private structure DRed where
  toD : L × L
deriving DecidableEq

private structure DBlue where
  toD : L × L
deriving DecidableEq

private instance : LinearOrder DRed where
  le a b := a.toD.1 < b.toD.1 ∨ (a.toD.1 = b.toD.1 ∧ a.toD.2 ≤ b.toD.2)
  lt a b := a.toD.1 < b.toD.1 ∨ (a.toD.1 = b.toD.1 ∧ a.toD.2 < b.toD.2)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c h1 h2 := by
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩
  le_antisymm a b h1 h2 := by
    cases a with | mk a =>
    cases b with | mk b =>
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    dsimp at h1 h2
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (e2 ▸ h1) (lt_irrefl _)
    · exact absurd (e1 ▸ h2) (lt_irrefl _)
    · cases e1; cases le_antisymm h1 h2; rfl
  le_total a b := by
    rcases lt_trichotomy a.toD.1 b.toD.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.toD.2 b.toD.2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨e, h⟩)
      · refine ⟨Or.inl h, ?_⟩; rintro (h' | ⟨e', _⟩)
        · exact lt_asymm h h'
        · exact (e' ▸ h).ne rfl
      · refine ⟨Or.inr ⟨e, h.le⟩, ?_⟩; rintro (h' | ⟨_, h'⟩)
        · exact (e ▸ h').ne rfl
        · exact not_le_of_gt h h'
    · rintro ⟨h1, h2⟩
      rcases h1 with h1 | ⟨e1, h1⟩
      · exact Or.inl h1
      · refine Or.inr ⟨e1, lt_of_le_of_ne h1 ?_⟩
        intro e2; exact h2 (Or.inr ⟨e1.symm, e2.symm.le⟩)
  toDecidableLE := Classical.decRel _
  toDecidableEq := instDecidableEqDRed

private instance : LinearOrder DBlue where
  le a b := a.toD.1 < b.toD.1 ∨ (a.toD.1 = b.toD.1 ∧ b.toD.2 ≤ a.toD.2)
  lt a b := a.toD.1 < b.toD.1 ∨ (a.toD.1 = b.toD.1 ∧ b.toD.2 < a.toD.2)
  le_refl a := Or.inr ⟨rfl, le_rfl⟩
  le_trans a b c h1 h2 := by
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, h2.trans h1⟩
  le_antisymm a b h1 h2 := by
    cases a with | mk a =>
    cases b with | mk b =>
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    dsimp at h1 h2
    rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (e2 ▸ h1) (lt_irrefl _)
    · exact absurd (e1 ▸ h2) (lt_irrefl _)
    · cases e1; cases le_antisymm h2 h1; rfl
  le_total a b := by
    rcases lt_trichotomy a.toD.1 b.toD.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total b.toD.2 a.toD.2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    constructor
    · rintro (h | ⟨e, h⟩)
      · refine ⟨Or.inl h, ?_⟩; rintro (h' | ⟨e', _⟩)
        · exact lt_asymm h h'
        · exact (e' ▸ h).ne rfl
      · refine ⟨Or.inr ⟨e, h.le⟩, ?_⟩; rintro (h' | ⟨_, h'⟩)
        · exact (e ▸ h').ne rfl
        · exact not_le_of_gt h h'
    · rintro ⟨h1, h2⟩
      rcases h1 with h1 | ⟨e1, h1⟩
      · exact Or.inl h1
      · refine Or.inr ⟨e1, lt_of_le_of_ne h1 ?_⟩
        intro e2; exact h2 (Or.inr ⟨e1.symm, e2.symm.le⟩)
  toDecidableLE := Classical.decRel _
  toDecidableEq := instDecidableEqDBlue

private lemma dRed_inj : Function.Injective DRed.toD := fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl
private lemma dBlue_inj : Function.Injective DBlue.toD := fun ⟨_⟩ ⟨_⟩ h => by cases h; rfl

private lemma dRed_mk_inj : Function.Injective DRed.mk := fun _ _ h => congrArg DRed.toD h
private lemma dBlue_mk_inj : Function.Injective DBlue.mk := fun _ _ h => congrArg DBlue.toD h

private def liftDRed_orderIso (α : L ≃o L) : DRed ≃o DRed where
  toFun a := ⟨(α a.toD.1, α a.toD.2)⟩
  invFun a := ⟨(α.symm a.toD.1, α.symm a.toD.2)⟩
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp
  map_rel_iff' := by
    intro a b
    show α a.toD.1 < α b.toD.1 ∨ (α a.toD.1 = α b.toD.1 ∧ α a.toD.2 ≤ α b.toD.2) ↔
      a.toD.1 < b.toD.1 ∨ (a.toD.1 = b.toD.1 ∧ a.toD.2 ≤ b.toD.2)
    simp [α.lt_iff_lt, α.le_iff_le, α.injective.eq_iff]

private def liftDBlue_orderIso (α : L ≃o L) : DBlue ≃o DBlue where
  toFun a := ⟨(α a.toD.1, α a.toD.2)⟩
  invFun a := ⟨(α.symm a.toD.1, α.symm a.toD.2)⟩
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp
  map_rel_iff' := by
    intro a b
    show α a.toD.1 < α b.toD.1 ∨ (α a.toD.1 = α b.toD.1 ∧ α b.toD.2 ≤ α a.toD.2) ↔
      a.toD.1 < b.toD.1 ∨ (a.toD.1 = b.toD.1 ∧ b.toD.2 ≤ a.toD.2)
    simp [α.lt_iff_lt, α.le_iff_le, α.injective.eq_iff]

private def IsChain (s : Finset L) : Prop := (⊥ : L) ∈ s ∧ (⊤ : L) ∈ s

private def chainPairs (s : Finset L) : Finset (L × L) :=
  (s ×ˢ s).filter (fun p => p.2 < p.1 ∧ ∀ r ∈ s, ¬(p.2 < r ∧ r < p.1))

private lemma chain_snd_eq_of_fst_eq {s : Finset L} {p q1 q2 : L}
    (h1 : (p, q1) ∈ chainPairs s) (h2 : (p, q2) ∈ chainPairs s) : q1 = q2 := by
  simp only [chainPairs, Finset.mem_filter, Finset.mem_product] at h1 h2
  rcases lt_trichotomy q1 q2 with h | h | h
  · exact absurd ⟨h, h2.2.1⟩ (h1.2.2 q2 h2.1.2)
  · exact h
  · exact absurd ⟨h, h1.2.1⟩ (h2.2.2 q1 h1.1.2)

private lemma chain_exists_succ {s : Finset L} (hs : IsChain s) {x : L} (hx : x ∈ s) (hxt : x < ⊤) :
    ∃ p : L, (p, x) ∈ chainPairs s := by
  let U : Finset L := s.filter (x < ·)
  have hUne : U.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨hs.2, hxt⟩⟩
  let p := U.min' hUne
  obtain ⟨hp_s, hxp⟩ := Finset.mem_filter.mp (Finset.min'_mem U hUne)
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp_s, hx⟩, hxp, ?_⟩⟩
  intro r hr ⟨hxr, hrp⟩
  exact not_le_of_gt hrp (Finset.min'_le U r (Finset.mem_filter.mpr ⟨hr, hxr⟩))

private lemma chain_exists_pred {s : Finset L} (hs : IsChain s) {p : L} (hp : p ∈ s) (hpb : ⊥ < p) :
    ∃ q : L, (p, q) ∈ chainPairs s := by
  let U : Finset L := s.filter (· < p)
  have hUne : U.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨hs.1, hpb⟩⟩
  let q := U.max' hUne
  obtain ⟨hq_s, hqp⟩ := Finset.mem_filter.mp (Finset.max'_mem U hUne)
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq_s⟩, hqp, ?_⟩⟩
  intro r hr ⟨hqr, hrp⟩
  exact not_le_of_gt hqr (Finset.le_max' U r (Finset.mem_filter.mpr ⟨hr, hrp⟩))

private lemma chainPairs_card {s : Finset L} (hs : IsChain s) :
    (chainPairs s).card + 1 = s.card := by
  have hbij : (chainPairs s).card = (s.erase ⊤).card := by
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      simp only [chainPairs, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_erase.mpr ⟨(lt_of_lt_of_le hp.2.1 le_top).ne, hp.1.2⟩
    · intro p1 hp1 p2 hp2 heq
      simp only [chainPairs, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      ext
      · rcases lt_trichotomy p1.1 p2.1 with h | h | h
        · exact absurd ⟨heq ▸ hp1.2.1, h⟩ (hp2.2.2 p1.1 hp1.1.1)
        · exact h
        · exact absurd ⟨heq.symm ▸ hp2.2.1, h⟩ (hp1.2.2 p2.1 hp2.1.1)
      · exact heq
    · intro x hx
      obtain ⟨hxt, hxs⟩ := Finset.mem_erase.mp hx
      obtain ⟨p, hp⟩ := chain_exists_succ hs hxs (lt_top_iff_ne_top.mpr hxt)
      exact ⟨(p, x), hp, rfl⟩
  rw [hbij, Finset.card_erase_add_one hs.2]

private lemma chainPairs_inj {s t : Finset L} (hs : IsChain s) (ht : IsChain t)
    (heq : chainPairs s = chainPairs t) : s = t := by
  ext x
  by_cases hxt : x = ⊤
  · subst hxt; simp [hs.2, ht.2]
  · constructor
    · intro hx
      obtain ⟨p, hp⟩ := chain_exists_succ hs hx (lt_top_iff_ne_top.mpr hxt)
      rw [heq] at hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    · intro hx
      obtain ⟨p, hp⟩ := chain_exists_succ ht hx (lt_top_iff_ne_top.mpr hxt)
      rw [← heq] at hp
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2

private lemma chainPairs_orderIso (α : L ≃o L) (s : Finset L) :
    chainPairs (s.image α) = (chainPairs s).image (Prod.map α α) := by
  ext ⟨a, b⟩
  simp only [chainPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, hlt, hno⟩
    refine ⟨p, q, ⟨⟨hp, hq⟩, α.lt_iff_lt.mp hlt, ?_⟩, rfl⟩
    intro r hr ⟨h1, h2⟩
    exact hno (α r) ⟨r, hr, rfl⟩ ⟨α.lt_iff_lt.mpr h1, α.lt_iff_lt.mpr h2⟩
  · rintro ⟨p, q, ⟨⟨hp, hq⟩, hlt, hno⟩, heq⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩, α.lt_iff_lt.mpr hlt, ?_⟩
    rintro _ ⟨r, hr, rfl⟩ ⟨h1, h2⟩
    exact hno r hr ⟨α.lt_iff_lt.mp h1, α.lt_iff_lt.mp h2⟩

private def stdChain (n : ℕ) : Finset L :=
  insert ⊥ (insert ⊤ ((Finset.range (n - 1)).image (fun k => ofQ (k : ℚ))))

private lemma stdChain_isChain (n : ℕ) : IsChain (stdChain n) :=
  ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩

private lemma stdChain_card {n : ℕ} (hn : 1 ≤ n) : (stdChain n).card = n + 1 := by
  have hinj : Function.Injective (fun k : ℕ => ofQ (k : ℚ)) := fun a b h => by exact_mod_cast ofQ_inj h
  have hmid_eq : stdChain n = insert ⊥ (insert ⊤ ((Finset.range (n - 1)).image (fun k : ℕ => ofQ (k : ℚ)))) := by
    ext x; simp [stdChain]
  have hcard : ((Finset.range (n - 1)).image (fun k : ℕ => ofQ (k : ℚ))).card = n - 1 := by
    rw [Finset.card_image_of_injective (Finset.range (n - 1)) hinj, Finset.card_range]
  rw [hmid_eq,
      Finset.card_insert_of_notMem (by simp [ofQ_ne_bot]),
      Finset.card_insert_of_notMem (by simp [ofQ_ne_top]),
      hcard]
  omega

/-- Lemma 3.3: For distinct chains `s ≠ t`, the max of `symmDiff Ds Dt` under red and blue
lie on opposite sides of the symmetric difference. -/
private lemma chain_sep {s t : Finset L} (hs : IsChain s) (ht : IsChain t) (hne : s ≠ t) :
    ∃ d_r d_b : L × L,
      d_r ∈ symmDiff (chainPairs s) (chainPairs t) ∧
      d_b ∈ symmDiff (chainPairs s) (chainPairs t) ∧
      (∀ e ∈ symmDiff (chainPairs s) (chainPairs t), DRed.mk e ≤ DRed.mk d_r) ∧
      (∀ e ∈ symmDiff (chainPairs s) (chainPairs t), DBlue.mk e ≤ DBlue.mk d_b) ∧
      ((d_r ∈ chainPairs s \ chainPairs t ∧ d_b ∈ chainPairs t \ chainPairs s) ∨
       (d_r ∈ chainPairs t \ chainPairs s ∧ d_b ∈ chainPairs s \ chainPairs t)) := by
  have hsd_ne : (symmDiff s t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro he; exact hne (symmDiff_eq_bot.mp he)
  let m := (symmDiff s t).max' hsd_ne
  have hm_mem := Finset.max'_mem (symmDiff s t) hsd_ne
  have hagree : ∀ x, m < x → (x ∈ s ↔ x ∈ t) := by
    intro x hx; by_contra hc
    have : x ∈ symmDiff s t := by rw [Finset.mem_symmDiff]; tauto
    exact not_le_of_gt hx (Finset.le_max' _ x this)
  have hm_lt_top : m < ⊤ := by
    apply lt_of_le_of_ne le_top; intro heq
    have : (⊤ : L) ∈ symmDiff s t := heq ▸ hm_mem
    rw [Finset.mem_symmDiff] at this
    exact absurd ht.2 (by have := hs.2; tauto)
  have hcore : ∀ (a b : Finset L), IsChain a → IsChain b →
      m ∈ a \ b → (∀ x, m < x → (x ∈ a ↔ x ∈ b)) →
      ∃ d1 d2 : L × L,
        d1 ∈ chainPairs a \ chainPairs b ∧ d2 ∈ chainPairs b \ chainPairs a ∧
        d1.1 = d2.1 ∧ d2.2 < d1.2 ∧
        (∀ e ∈ symmDiff (chainPairs a) (chainPairs b), e.1 ≤ d1.1) := by
    intro a b ha hb hma hab
    obtain ⟨hm_a, hm_nb⟩ := Finset.mem_sdiff.mp hma
    obtain ⟨p, hp⟩ := chain_exists_succ ha hm_a hm_lt_top
    have hmp : m < p := (Finset.mem_filter.mp hp).2.1
    have hp_a : p ∈ a := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hp_b : p ∈ b := (hab p hmp).mp hp_a
    have hmb : (⊥ : L) < p := lt_of_le_of_lt bot_le hmp
    obtain ⟨q, hq⟩ := chain_exists_pred hb hp_b hmb
    have hqp : q < p := (Finset.mem_filter.mp hq).2.1
    have hq_b : q ∈ b := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
    have hqm : q < m := by
      rcases lt_trichotomy q m with h | h | h
      · exact h
      · exact absurd (h ▸ hq_b) hm_nb
      · have hqa := (hab q h).mpr hq_b
        exact absurd ⟨h, hqp⟩ ((Finset.mem_filter.mp hp).2.2 q hqa)
    have h1 : (p, m) ∈ chainPairs a \ chainPairs b := by
      refine Finset.mem_sdiff.mpr ⟨hp, fun h => hm_nb (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2⟩
    have h2 : (p, q) ∈ chainPairs b \ chainPairs a := by
      refine Finset.mem_sdiff.mpr ⟨hq, fun h => by
        have := chain_snd_eq_of_fst_eq hp h
        exact hqm.ne this.symm⟩
    refine ⟨(p, m), (p, q), h1, h2, rfl, hqm, ?_⟩
    intro ⟨e1, e2⟩ he
    by_contra hgt; push_neg at hgt
    have he1_m : m < e1 := hmp.trans hgt
    have h_iff : (e1, e2) ∈ chainPairs a ↔ (e1, e2) ∈ chainPairs b := by
      constructor
      · intro hmem
        simp only [chainPairs, Finset.mem_filter, Finset.mem_product] at hmem ⊢
        have he2_ge : p ≤ e2 := by
          by_contra hlt; push_neg at hlt
          exact hmem.2.2 p hp_a ⟨hlt, hgt⟩
        have he2_m : m < e2 := lt_of_lt_of_le hmp he2_ge
        refine ⟨⟨(hab e1 he1_m).mp hmem.1.1, (hab e2 he2_m).mp hmem.1.2⟩, hmem.2.1, ?_⟩
        intro r hr ⟨h1', h2'⟩
        exact hmem.2.2 r ((hab r (he2_m.trans h1')).mpr hr) ⟨h1', h2'⟩
      · intro hmem
        simp only [chainPairs, Finset.mem_filter, Finset.mem_product] at hmem ⊢
        have he2_ge : p ≤ e2 := by
          by_contra hlt; push_neg at hlt
          exact hmem.2.2 p hp_b ⟨hlt, hgt⟩
        have he2_m : m < e2 := lt_of_lt_of_le hmp he2_ge
        refine ⟨⟨(hab e1 he1_m).mpr hmem.1.1, (hab e2 he2_m).mpr hmem.1.2⟩, hmem.2.1, ?_⟩
        intro r hr ⟨h1', h2'⟩
        exact hmem.2.2 r ((hab r (he2_m.trans h1')).mp hr) ⟨h1', h2'⟩
    rw [Finset.mem_symmDiff] at he; tauto
  have hmax_pair : ∀ (a b : Finset L) (d1 d2 : L × L),
      d1 ∈ chainPairs a \ chainPairs b → d2 ∈ chainPairs b \ chainPairs a →
      d1.1 = d2.1 → d2.2 < d1.2 →
      (∀ e ∈ symmDiff (chainPairs a) (chainPairs b), e.1 ≤ d1.1) →
      (∀ e ∈ symmDiff (chainPairs a) (chainPairs b), DRed.mk e ≤ DRed.mk d1) ∧
      (∀ e ∈ symmDiff (chainPairs a) (chainPairs b), DBlue.mk e ≤ DBlue.mk d2) := by
    intro a b d1 d2 hd1 hd2 hf hlt hbound
    constructor
    · intro e he
      rcases lt_or_eq_of_le (hbound e he) with h | h
      · exact Or.inl h
      · rw [Finset.mem_symmDiff] at he
        rcases he with ⟨hea, hnb⟩ | ⟨heb, hna⟩
        · have h1m : (d1.1, e.2) ∈ chainPairs a := by rwa [← h]
          have h2m : (d1.1, d1.2) ∈ chainPairs a := (Finset.mem_sdiff.mp hd1).1
          have heq := chain_snd_eq_of_fst_eq h1m h2m
          have : e = d1 := Prod.ext h heq
          subst this; exact le_rfl
        · have h1m : (d2.1, e.2) ∈ chainPairs b := by rwa [← hf, ← h]
          have h2m : (d2.1, d2.2) ∈ chainPairs b := (Finset.mem_sdiff.mp hd2).1
          have heq := chain_snd_eq_of_fst_eq h1m h2m
          exact Or.inr ⟨h, heq ▸ hlt.le⟩
    · intro e he
      rcases lt_or_eq_of_le (hbound e he) with h | h
      · exact Or.inl (hf ▸ h)
      · rw [Finset.mem_symmDiff] at he
        rcases he with ⟨hea, hnb⟩ | ⟨heb, hna⟩
        · have h1m : (d1.1, e.2) ∈ chainPairs a := by rwa [← h]
          have h2m : (d1.1, d1.2) ∈ chainPairs a := (Finset.mem_sdiff.mp hd1).1
          have heq := chain_snd_eq_of_fst_eq h1m h2m
          exact Or.inr ⟨h.trans hf, heq ▸ hlt.le⟩
        · have h1m : (d2.1, e.2) ∈ chainPairs b := by rwa [← hf, ← h]
          have h2m : (d2.1, d2.2) ∈ chainPairs b := (Finset.mem_sdiff.mp hd2).1
          have heq := chain_snd_eq_of_fst_eq h1m h2m
          have : e = d2 := Prod.ext (h.trans hf) heq
          subst this; exact le_rfl
  rw [Finset.mem_symmDiff] at hm_mem
  rcases hm_mem with ⟨hms, hmnt⟩ | ⟨hmt, hmns⟩
  · obtain ⟨d1, d2, hd1, hd2, hf, hlt, hbound⟩ := hcore s t hs ht (Finset.mem_sdiff.mpr ⟨hms, hmnt⟩) hagree
    obtain ⟨hmr, hmb⟩ := hmax_pair s t d1 d2 hd1 hd2 hf hlt hbound
    exact ⟨d1, d2, Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hd1)),
      Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hd2)), hmr, hmb, Or.inl ⟨hd1, hd2⟩⟩
  · have hagree' : ∀ x, m < x → (x ∈ t ↔ x ∈ s) := fun x hx => (hagree x hx).symm
    obtain ⟨d1, d2, hd1, hd2, hf, hlt, hbound⟩ := hcore t s ht hs (Finset.mem_sdiff.mpr ⟨hmt, hmns⟩) hagree'
    obtain ⟨hmr, hmb⟩ := hmax_pair t s d1 d2 hd1 hd2 hf hlt hbound
    rw [symmDiff_comm] at hmr hmb
    exact ⟨d1, d2, Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hd1)),
      Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hd2)), hmr, hmb, Or.inr ⟨hd1, hd2⟩⟩

/-- A `Δ`-block inside `Finset α`. -/
private def IsDeltaBlock {α : Type} [LinearOrder α] (Δ : Finset α) (U : Finset (Finset α)) : Prop :=
  U.card = 2 ^ Δ.card ∧ ∀ x ∈ U, ∀ y ∈ U, (h : x ≠ y) → split x y h ∈ Δ

private lemma deltaBlock_bij {α : Type} [LinearOrder α] {Δ : Finset α} {U : Finset (Finset α)}
    (hU : IsDeltaBlock Δ U) :
    ∀ T ⊆ Δ, ∃! x, x ∈ U ∧ x ∩ Δ = T := by
  have hinj : Set.InjOn (fun x : Finset α => x ∩ Δ) (U : Set (Finset α)) := by
    intro x hx y hy hxy
    by_contra hne
    have hmem := split_mem_symmDiff x y hne
    have hd : split x y hne ∈ Δ := hU.2 x hx y hy hne
    dsimp only at hxy
    have : split x y hne ∈ x ∩ Δ ↔ split x y hne ∈ y ∩ Δ := by rw [hxy]
    simp only [Finset.mem_inter, Finset.mem_symmDiff] at this hmem
    tauto
  have hsub : U.image (fun x => x ∩ Δ) ⊆ Δ.powerset := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨x, _, rfl⟩
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  have hcard : (U.image (fun x => x ∩ Δ)).card = Δ.powerset.card := by
    rw [Finset.card_image_of_injOn hinj, hU.1, Finset.card_powerset]
  have heq : U.image (fun x => x ∩ Δ) = Δ.powerset := Finset.eq_of_subset_of_card_le hsub hcard.ge
  intro T hT
  have hTm : T ∈ U.image (fun x => x ∩ Δ) := heq.symm ▸ Finset.mem_powerset.mpr hT
  rcases Finset.mem_image.mp hTm with ⟨x, hxU, hxT⟩
  refine ⟨x, ⟨hxU, hxT⟩, ?_⟩
  intro y ⟨hyU, hyT⟩
  exact hinj hyU hxU (hyT.trans hxT.symm)

/-- Fixed-point-free involution on a `Δ`-block flipping coordinate `d ∈ Δ`. -/
private lemma deltaBlock_flip_even {α : Type} [LinearOrder α]
    {Δ Γ : Finset α} {U : Finset (Finset α)} (hU : IsDeltaBlock Δ U)
    {d : α} (hdΔ : d ∈ Δ) (hdΓ : d ∉ Γ)
    (hmax : ∀ e ∈ Γ, e ∉ Δ → e < d) :
    Even (U.filter (fun u => Γ ⊆ u)).card := by
  have hsub_sd : ∀ u : Finset α, symmDiff (u ∩ Δ) {d} ⊆ Δ := fun u e he => by
    rw [Finset.mem_symmDiff, Finset.mem_singleton] at he
    rcases he with ⟨h1, _⟩ | ⟨rfl, _⟩
    · exact (Finset.mem_inter.mp h1).2
    · exact hdΔ
  let flipOf : Finset α → Finset α := fun u =>
    (deltaBlock_bij hU (symmDiff (u ∩ Δ) {d}) (hsub_sd u)).choose
  have hflip_spec : ∀ u, flipOf u ∈ U ∧ flipOf u ∩ Δ = symmDiff (u ∩ Δ) {d} :=
    fun u => (deltaBlock_bij hU (symmDiff (u ∩ Δ) {d}) (hsub_sd u)).choose_spec.1
  have hflip_uniq : ∀ u v, v ∈ U → v ∩ Δ = symmDiff (u ∩ Δ) {d} → v = flipOf u :=
    fun u v hv heq => (deltaBlock_bij hU (symmDiff (u ∩ Δ) {d}) (hsub_sd u)).choose_spec.2 v ⟨hv, heq⟩
  have hflip_ne : ∀ u ∈ U, flipOf u ≠ u := by
    intro u _ heq
    have := (hflip_spec u).2
    rw [heq] at this
    have hmem : d ∈ u ∩ Δ ↔ d ∈ symmDiff (u ∩ Δ) {d} := by rw [← this]
    rw [Finset.mem_symmDiff, Finset.mem_singleton] at hmem; tauto
  have hflip_invol : ∀ u ∈ U, flipOf (flipOf u) = u := by
    intro u hu
    apply (hflip_uniq (flipOf u) u hu ?_).symm
    rw [(hflip_spec u).2]
    ext e; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto
  have hflip_split : ∀ u (hu : u ∈ U), split u (flipOf u) (hflip_ne u hu).symm = d := by
    intro u hu
    have hne : u ≠ flipOf u := (hflip_ne u hu).symm
    have hsd : split u (flipOf u) hne ∈ Δ := hU.2 u hu (flipOf u) (hflip_spec u).1 hne
    have hmem := split_mem_symmDiff u (flipOf u) hne
    have hinter := (hflip_spec u).2
    by_contra hne_d
    have h1 : split u (flipOf u) hne ∈ u ∩ Δ ↔ split u (flipOf u) hne ∈ flipOf u ∩ Δ := by
      rw [hinter, Finset.mem_symmDiff, Finset.mem_singleton]
      simp [hne_d]
    simp only [Finset.mem_inter, hsd, and_true] at h1
    rw [Finset.mem_symmDiff] at hmem; tauto
  have hflip_pres : ∀ u ∈ U, Γ ⊆ u → Γ ⊆ flipOf u := by
    intro u hu hsub e heΓ
    by_cases heΔ : e ∈ Δ
    · have hed : e ≠ d := fun h => hdΓ (h ▸ heΓ)
      have h1 : e ∈ flipOf u ∩ Δ ↔ e ∈ u ∩ Δ := by
        rw [(hflip_spec u).2, Finset.mem_symmDiff, Finset.mem_singleton]; simp [hed]
      exact (Finset.mem_inter.mp (h1.mpr (Finset.mem_inter.mpr ⟨hsub heΓ, heΔ⟩))).1
    · have helt : e < split u (flipOf u) (hflip_ne u hu).symm := by
        rw [hflip_split u hu]; exact hmax e heΓ heΔ
      exact (mem_iff_of_lt_split (hflip_ne u hu).symm helt).mp (hsub heΓ)
  -- Fixed-point-free involution on `S := U.filter (Γ ⊆ ·)` -> even card
  let S := U.filter (fun u => Γ ⊆ u)
  have h_even_aux : ∀ (T : Finset (Finset α)), T ⊆ S → (∀ u ∈ T, flipOf u ∈ T) → Even T.card := by
    intro T
    induction hn : T.card using Nat.strongRecOn generalizing T with
    | ind k ih =>
      intro hTS hcl
      by_cases hne : T.Nonempty
      · obtain ⟨u, huT⟩ := hne
        have huU : u ∈ U := (Finset.mem_filter.mp (hTS huT)).1
        let v := flipOf u
        have hvT : v ∈ T := hcl u huT
        have hvu : v ≠ u := hflip_ne u huU
        let T' := (T.erase u).erase v
        have hT'_sub : T' ⊆ S := fun x hx =>
          hTS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
        have hT'_cl : ∀ x ∈ T', flipOf x ∈ T' := by
          intro x hx
          obtain ⟨hxv, hxu_mem⟩ := Finset.mem_erase.mp hx
          obtain ⟨hxu, hxT⟩ := Finset.mem_erase.mp hxu_mem
          have hxU : x ∈ U := (Finset.mem_filter.mp (hTS hxT)).1
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hcl x hxT⟩⟩
          · intro heq; apply hxu
            have := congrArg flipOf heq
            rw [hflip_invol x hxU, hflip_invol u huU] at this; exact this
          · intro heq; apply hxv
            have := congrArg flipOf heq
            rw [hflip_invol x hxU] at this; exact this
        have hcard' : T'.card + 2 = T.card := by
          have h1 : v ∈ T.erase u := Finset.mem_erase.mpr ⟨hvu, hvT⟩
          rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem huT]
          have : 2 ≤ T.card := by
            have := Finset.one_lt_card.mpr ⟨u, huT, v, hvT, hvu.symm⟩
            omega
          omega
        have hev' : Even T'.card := ih T'.card (by omega) T' rfl hT'_sub hT'_cl
        obtain ⟨r, hr⟩ := hev'
        exact ⟨r + 1, by omega⟩
      · rw [← hn, show T = ∅ from Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact ⟨0, rfl⟩
  exact h_even_aux S Finset.Subset.rfl (fun u hu => by
    obtain ⟨huU, hsub⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(hflip_spec u).1, hflip_pres u huU hsub⟩)

private lemma deltaBlock_unique_eq {α : Type} [LinearOrder α]
    {Δ Γ : Finset α} {U : Finset (Finset α)} (hU : IsDeltaBlock Δ U) (heq : Γ = Δ) :
    (U.filter (fun u => Γ ⊆ u)).card = 1 := by
  subst heq
  obtain ⟨x, ⟨hxU, hxΔ⟩, huniq⟩ := deltaBlock_bij hU Γ Finset.Subset.rfl
  have : U.filter (fun u => Γ ⊆ u) = {x} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hyU, hsub⟩
      exact huniq y ⟨hyU, Finset.inter_eq_right.mpr hsub⟩
    · rintro rfl
      exact ⟨hxU, Finset.inter_eq_right.mp hxΔ⟩
  rw [this, Finset.card_singleton]

private lemma deltaBlock_splits_eq {α : Type} [LinearOrder α]
    {Δ : Finset α} {U : Finset (Finset α)} (hU : IsDeltaBlock Δ U) (d : α) :
    d ∈ Δ ↔ ∃ x ∈ U, ∃ y ∈ U, ∃ h : x ≠ y, split x y h = d := by
  constructor
  · intro hd
    obtain ⟨x, ⟨hxU, hx⟩, _⟩ := deltaBlock_bij hU ∅ (Finset.empty_subset _)
    obtain ⟨y, ⟨hyU, hy⟩, _⟩ := deltaBlock_bij hU {d} (Finset.singleton_subset_iff.mpr hd)
    have hne : x ≠ y := by
      intro heq; subst heq
      have : d ∈ (∅ : Finset α) := hx ▸ (hy.symm ▸ Finset.mem_singleton_self d)
      simp at this
    refine ⟨x, hxU, y, hyU, hne, ?_⟩
    have hsd : split x y hne ∈ Δ := hU.2 x hxU y hyU hne
    have hmem := split_mem_symmDiff x y hne
    have hmem' : split x y hne ∈ symmDiff (x ∩ Δ) (y ∩ Δ) := by
      simp only [Finset.mem_symmDiff, Finset.mem_inter, hsd, and_true] at hmem ⊢; exact hmem
    rw [hx, hy] at hmem'
    simpa [Finset.mem_symmDiff] using hmem'
  · rintro ⟨x, hx, y, hy, h, rfl⟩
    exact hU.2 x hx y hy h

private abbrev WDom := Finset DRed × Finset DBlue

private def IsBlock (s : Finset L) (B : Finset WDom) : Prop :=
  ∃ (U1 : Finset (Finset DRed)) (U2 : Finset (Finset DBlue)),
    B = U1 ×ˢ U2 ∧
    IsDeltaBlock ((chainPairs s).image DRed.mk) U1 ∧
    IsDeltaBlock ((chainPairs s).image DBlue.mk) U2

private lemma block_card {s : Finset L} {B : Finset WDom} (hB : IsBlock s B) :
    B.card = 4 ^ (chainPairs s).card := by
  obtain ⟨U1, U2, rfl, h1, h2⟩ := hB
  rw [Finset.card_product, h1.1, h2.1,
    Finset.card_image_of_injective _ dRed_mk_inj,
    Finset.card_image_of_injective _ dBlue_mk_inj, ← pow_add,
    show (chainPairs s).card + (chainPairs s).card = 2 * (chainPairs s).card by ring,
    pow_mul]
  norm_num

private lemma block_exists (s : Finset L) : ∃ B : Finset WDom, IsBlock s B := by
  let Δ1 := (chainPairs s).image DRed.mk
  let Δ2 := (chainPairs s).image DBlue.mk
  refine ⟨Δ1.powerset ×ˢ Δ2.powerset, Δ1.powerset, Δ2.powerset, rfl, ?_, ?_⟩
  · refine ⟨Finset.card_powerset _, ?_⟩
    intro x hx y hy hxy
    have hm := split_mem_symmDiff x y hxy
    rw [Finset.mem_symmDiff] at hm
    rcases hm with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.mem_powerset.mp hx h1
    · exact Finset.mem_powerset.mp hy h2
  · refine ⟨Finset.card_powerset _, ?_⟩
    intro x hx y hy hxy
    have hm := split_mem_symmDiff x y hxy
    rw [Finset.mem_symmDiff] at hm
    rcases hm with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Finset.mem_powerset.mp hx h1
    · exact Finset.mem_powerset.mp hy h2

private lemma block_unique_chain {s t : Finset L} {B : Finset WDom}
    (hs : IsChain s) (ht : IsChain t) (hBs : IsBlock s B) (hBt : IsBlock t B) : s = t := by
  obtain ⟨U1s, U2s, rfl, h1s, h2s⟩ := hBs
  obtain ⟨U1t, U2t, heq, h1t, h2t⟩ := hBt
  have hU1_ne : U1s.Nonempty := Finset.card_pos.mp (by rw [h1s.1]; positivity)
  have hU2_ne : U2s.Nonempty := Finset.card_pos.mp (by rw [h2s.1]; positivity)
  have hU1_eq : U1s = U1t := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hU2_ne
      have : (x, y) ∈ U1t ×ˢ U2t := heq ▸ Finset.mem_product.mpr ⟨hx, hy⟩
      exact (Finset.mem_product.mp this).1
    · intro hx
      have hne2 : U2t.Nonempty := Finset.card_pos.mp (by rw [h2t.1]; positivity)
      obtain ⟨y, hy⟩ := hne2
      have : (x, y) ∈ U1s ×ˢ U2s := heq.symm ▸ Finset.mem_product.mpr ⟨hx, hy⟩
      exact (Finset.mem_product.mp this).1
  apply chainPairs_inj hs ht
  ext p
  constructor
  · intro hp
    have h1 := (deltaBlock_splits_eq h1s (DRed.mk p)).mp (Finset.mem_image_of_mem _ hp)
    rw [hU1_eq] at h1
    have h2 := (deltaBlock_splits_eq h1t (DRed.mk p)).mpr h1
    rcases Finset.mem_image.mp h2 with ⟨q, hq, hqe⟩
    exact (dRed_mk_inj hqe) ▸ hq
  · intro hp
    have h1 := (deltaBlock_splits_eq h1t (DRed.mk p)).mp (Finset.mem_image_of_mem _ hp)
    rw [← hU1_eq] at h1
    have h2 := (deltaBlock_splits_eq h1s (DRed.mk p)).mpr h1
    rcases Finset.mem_image.mp h2 with ⟨q, hq, hqe⟩
    exact (dRed_mk_inj hqe) ▸ hq

/-- Lemma 3.5 (Separation Lemma): For chains `s, t` and a `t`-block `B`, the number of
elements `w ∈ B` with `D_s ⊆ w.1` and `D_s ⊆ w.2` is odd iff `s = t`. -/
private lemma separation_lemma {s t : Finset L} {B : Finset WDom}
    (hs : IsChain s) (ht : IsChain t) (hB : IsBlock t B) :
    Odd (B.filter (fun w => (chainPairs s).image DRed.mk ⊆ w.1 ∧
      (chainPairs s).image DBlue.mk ⊆ w.2)).card ↔ s = t := by
  obtain ⟨U1, U2, rfl, h1, h2⟩ := hB
  have hfact : (U1 ×ˢ U2).filter (fun w => (chainPairs s).image DRed.mk ⊆ w.1 ∧
      (chainPairs s).image DBlue.mk ⊆ w.2) =
      U1.filter (fun u => (chainPairs s).image DRed.mk ⊆ u) ×ˢ
      U2.filter (fun v => (chainPairs s).image DBlue.mk ⊆ v) := by
    ext ⟨u, v⟩; simp [Finset.mem_filter, Finset.mem_product]; tauto
  rw [hfact, Finset.card_product]
  constructor
  · intro hodd
    by_contra hne
    obtain ⟨dr, db, hmr, hmb, hmaxr, hmaxb, hside⟩ := chain_sep hs ht hne
    rcases hside with ⟨_, hdb⟩ | ⟨hdr, _⟩
    · obtain ⟨hdb_t, hdb_ns⟩ := Finset.mem_sdiff.mp hdb
      have hev : Even (U2.filter (fun v => (chainPairs s).image DBlue.mk ⊆ v)).card :=
        deltaBlock_flip_even h2 (Finset.mem_image_of_mem _ hdb_t)
          (fun hm => by rcases Finset.mem_image.mp hm with ⟨q, hq, hqe⟩; exact hdb_ns (dBlue_mk_inj hqe ▸ hq))
          (fun e heΓ heΔ => by
            rcases Finset.mem_image.mp heΓ with ⟨q, hq, rfl⟩
            have hqnt : q ∉ chainPairs t := fun ht' => heΔ (Finset.mem_image_of_mem _ ht')
            have hle := hmaxb q (Finset.mem_symmDiff.mpr (Or.inl ⟨hq, hqnt⟩))
            exact lt_of_le_of_ne hle (fun heq => hdb_ns (dBlue_mk_inj heq ▸ hq)))
      have : Even ((U1.filter (fun u => (chainPairs s).image DRed.mk ⊆ u)).card *
          (U2.filter (fun v => (chainPairs s).image DBlue.mk ⊆ v)).card) := hev.mul_left _
      exact (Nat.not_odd_iff_even.mpr this) hodd
    · obtain ⟨hdr_t, hdr_ns⟩ := Finset.mem_sdiff.mp hdr
      have hev : Even (U1.filter (fun u => (chainPairs s).image DRed.mk ⊆ u)).card :=
        deltaBlock_flip_even h1 (Finset.mem_image_of_mem _ hdr_t)
          (fun hm => by rcases Finset.mem_image.mp hm with ⟨q, hq, hqe⟩; exact hdr_ns (dRed_mk_inj hqe ▸ hq))
          (fun e heΓ heΔ => by
            rcases Finset.mem_image.mp heΓ with ⟨q, hq, rfl⟩
            have hqnt : q ∉ chainPairs t := fun ht' => heΔ (Finset.mem_image_of_mem _ ht')
            have hle := hmaxr q (Finset.mem_symmDiff.mpr (Or.inl ⟨hq, hqnt⟩))
            exact lt_of_le_of_ne hle (fun heq => hdr_ns (dRed_mk_inj heq ▸ hq)))
      have : Even ((U1.filter (fun u => (chainPairs s).image DRed.mk ⊆ u)).card *
          (U2.filter (fun v => (chainPairs s).image DBlue.mk ⊆ v)).card) := hev.mul_right _
      exact (Nat.not_odd_iff_even.mpr this) hodd
  · rintro rfl
    rw [deltaBlock_unique_eq h1 rfl, deltaBlock_unique_eq h2 rfl]
    exact odd_one

/-! ### Part 4: The homogeneous, finitely bounded structure `M` -/

private abbrev MDom := WDom × Bool

private def lam (i : Fin 4) (w w' : WDom) : Option L :=
  match i with
  | ⟨0, _⟩ => if h : w.1 ≠ w'.1 then some (split w.1 w'.1 h).toD.1 else none
  | ⟨1, _⟩ => if h : w.1 ≠ w'.1 then some (split w.1 w'.1 h).toD.2 else none
  | ⟨2, _⟩ => if h : w.2 ≠ w'.2 then some (split w.2 w'.2 h).toD.1 else none
  | ⟨3, _⟩ => if h : w.2 ≠ w'.2 then some (split w.2 w'.2 h).toD.2 else none

private def arM : Fin 25 → ℕ := fun i => if i.val < 16 then 4 else 2

private abbrev idxC (p q : Fin 4) : Fin 25 := ⟨p.val * 4 + q.val, by omega⟩
private abbrev idxD (p : Fin 4) (isTop : Bool) : Fin 25 :=
  ⟨16 + p.val * 2 + isTop.toNat, by cases isTop <;> simp [Bool.toNat] <;> omega⟩
private abbrev idxE : Fin 25 := ⟨24, by decide⟩

private def mk4 {α : Type} (n : ℕ) (a0 a1 a2 a3 : α) : Fin n → α := fun k =>
  match k.val with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

private def mk2 {α : Type} (n : ℕ) (a0 a1 : α) : Fin n → α := fun k =>
  if k.val = 0 then a0 else a1

private lemma comp_mk4 {α β : Type} (f : α → β) (n : ℕ) (a0 a1 a2 a3 : α) :
    f ∘ mk4 n a0 a1 a2 a3 = mk4 n (f a0) (f a1) (f a2) (f a3) := by
  funext k; dsimp only [Function.comp_apply, mk4]
  cases k.val with
  | zero => rfl
  | succ m => cases m with | zero => rfl | succ r => cases r <;> rfl

private lemma comp_mk2 {α β : Type} (f : α → β) (n : ℕ) (a0 a1 : α) :
    f ∘ mk2 n a0 a1 = mk2 n (f a0) (f a1) := by
  funext k; dsimp only [Function.comp_apply, mk2]; split_ifs <;> rfl

private def MBase : Str 25 arM MDom := fun i t =>
  if hi : i.val < 16 then
    let p : Fin 4 := ⟨i.val / 4, by omega⟩
    let q : Fin 4 := ⟨i.val % 4, by omega⟩
    match lam p (t ⟨0, by simp [arM, hi]⟩).1 (t ⟨1, by simp [arM, hi]⟩).1,
          lam q (t ⟨2, by simp [arM, hi]⟩).1 (t ⟨3, by simp [arM, hi]⟩).1 with
    | some a, some b => a ≤ b
    | _, _ => False
  else if hi2 : i.val < 24 then
    let p : Fin 4 := ⟨(i.val - 16) / 2, by omega⟩
    let e : L := if (i.val - 16) % 2 = 0 then ⊥ else ⊤
    lam p (t ⟨0, by simp [arM, hi]⟩).1 (t ⟨1, by simp [arM, hi]⟩).1 = some e
  else
    (t ⟨0, by simp [arM, hi]⟩).2 = (t ⟨1, by simp [arM, hi]⟩).2

private lemma MBase_C (p q : Fin 4) (z0 z1 z2 z3 : MDom) :
    mk4 (arM (idxC p q)) z0 z1 z2 z3 ∈ MBase (idxC p q) ↔
    ∃ a b : L, lam p z0.1 z1.1 = some a ∧ lam q z2.1 z3.1 = some b ∧ a ≤ b := by
  have hlt : p.val * 4 + q.val < 16 := by omega
  have hp : (p.val * 4 + q.val) / 4 = p.val := by omega
  have hq : (p.val * 4 + q.val) % 4 = q.val := by omega
  change (if hi : p.val * 4 + q.val < 16 then _ else _) ↔ _
  rw [dif_pos hlt]
  have hpeq : (⟨(p.val * 4 + q.val) / 4, by omega⟩ : Fin 4) = p := Fin.ext hp
  have hqeq : (⟨(p.val * 4 + q.val) % 4, by omega⟩ : Fin 4) = q := Fin.ext hq
  rw [hpeq, hqeq]
  change (match lam p z0.1 z1.1, lam q z2.1 z3.1 with | some a, some b => a ≤ b | _, _ => False) ↔ _
  cases lam p z0.1 z1.1 <;> cases lam q z2.1 z3.1 <;> simp

private lemma MBase_D (p : Fin 4) (isTop : Bool) (z0 z1 : MDom) :
    mk2 (arM (idxD p isTop)) z0 z1 ∈ MBase (idxD p isTop) ↔
    lam p z0.1 z1.1 = some (if isTop then ⊤ else ⊥) := by
  have hn16 : ¬(16 + p.val * 2 + isTop.toNat < 16) := by cases isTop <;> simp [Bool.toNat] <;> omega
  have h24 : 16 + p.val * 2 + isTop.toNat < 24 := by cases isTop <;> simp [Bool.toNat] <;> omega
  have hp : (16 + p.val * 2 + isTop.toNat - 16) / 2 = p.val := by cases isTop <;> simp [Bool.toNat] <;> omega
  have he : (if (16 + p.val * 2 + isTop.toNat - 16) % 2 = 0 then (⊥ : L) else ⊤) =
      (if isTop then ⊤ else ⊥) := by
    cases isTop
    · have : (16 + p.val * 2 + Bool.toNat false - 16) % 2 = 0 := by dsimp [Bool.toNat]; omega
      rw [if_pos this]; rfl
    · have : (16 + p.val * 2 + Bool.toNat true - 16) % 2 ≠ 0 := by dsimp [Bool.toNat]; omega
      rw [if_neg this]; rfl
  change (if hi : 16 + p.val * 2 + isTop.toNat < 16 then _ else if hi2 : 16 + p.val * 2 + isTop.toNat < 24 then _ else _) ↔ _
  rw [dif_neg hn16, dif_pos h24]
  have hpeq : (⟨(16 + p.val * 2 + isTop.toNat - 16) / 2, by omega⟩ : Fin 4) = p := Fin.ext hp
  rw [hpeq, he]
  rfl

private lemma MBase_E (z0 z1 : MDom) :
    mk2 (arM idxE) z0 z1 ∈ MBase idxE ↔ z0.2 = z1.2 := by
  show MBase idxE (mk2 (arM idxE) z0 z1) ↔ z0.2 = z1.2
  unfold MBase
  rw [dif_neg (by decide), dif_neg (by decide)]
  rfl

private lemma lam_isSome_iff_C (p : Fin 4) (z0 z1 : MDom) :
    (lam p z0.1 z1.1).isSome ↔
    mk4 (arM (idxC p p)) z0 z1 z0 z1 ∈ MBase (idxC p p) := by
  rw [MBase_C]
  cases lam p z0.1 z1.1 <;> simp

private lemma map_lam_orderIso (α : L ≃o L) (p : Fin 4) (w w' : WDom) :
    lam p (w.1.map (liftDRed_orderIso α).toEmbedding, w.2.map (liftDBlue_orderIso α).toEmbedding)
          (w'.1.map (liftDRed_orderIso α).toEmbedding, w'.2.map (liftDBlue_orderIso α).toEmbedding) =
    (lam p w w').map α := by
  fin_cases p
  · by_cases h : w.1 ≠ w'.1
    · have h' : w.1.map (liftDRed_orderIso α).toEmbedding ≠ w'.1.map (liftDRed_orderIso α).toEmbedding :=
        fun heq => h (Finset.map_injective (liftDRed_orderIso α).toEmbedding heq)
      change (if h'' : _ then some _ else none) = Option.map α (if h'' : _ then some _ else none)
      rw [dif_pos h', dif_pos h, Option.map_some, split_map_orderIso (liftDRed_orderIso α) h]; rfl
    · have heq : w.1 = w'.1 := not_not.mp h
      change (if h'' : _ then some _ else none) = Option.map α (if h'' : _ then some _ else none)
      rw [dif_neg (by simp [heq]), dif_neg h]; rfl
  · by_cases h : w.1 ≠ w'.1
    · have h' : w.1.map (liftDRed_orderIso α).toEmbedding ≠ w'.1.map (liftDRed_orderIso α).toEmbedding :=
        fun heq => h (Finset.map_injective (liftDRed_orderIso α).toEmbedding heq)
      change (if h'' : _ then some _ else none) = Option.map α (if h'' : _ then some _ else none)
      rw [dif_pos h', dif_pos h, Option.map_some, split_map_orderIso (liftDRed_orderIso α) h]; rfl
    · have heq : w.1 = w'.1 := not_not.mp h
      change (if h'' : _ then some _ else none) = Option.map α (if h'' : _ then some _ else none)
      rw [dif_neg (by simp [heq]), dif_neg h]; rfl
  · by_cases h : w.2 ≠ w'.2
    · have h' : w.2.map (liftDBlue_orderIso α).toEmbedding ≠ w'.2.map (liftDBlue_orderIso α).toEmbedding :=
        fun heq => h (Finset.map_injective (liftDBlue_orderIso α).toEmbedding heq)
      change (if h'' : _ then some _ else none) = Option.map α (if h'' : _ then some _ else none)
      rw [dif_pos h', dif_pos h, Option.map_some, split_map_orderIso (liftDBlue_orderIso α) h]; rfl
    · have heq : w.2 = w'.2 := not_not.mp h
      change (if h'' : _ then some _ else none) = Option.map α (if h'' : _ then some _ else none)
      rw [dif_neg (by simp [heq]), dif_neg h]; rfl
  · by_cases h : w.2 ≠ w'.2
    · have h' : w.2.map (liftDBlue_orderIso α).toEmbedding ≠ w'.2.map (liftDBlue_orderIso α).toEmbedding :=
        fun heq => h (Finset.map_injective (liftDBlue_orderIso α).toEmbedding heq)
      change (if h'' : _ then some _ else none) = Option.map α (if h'' : _ then some _ else none)
      rw [dif_pos h', dif_pos h, Option.map_some, split_map_orderIso (liftDBlue_orderIso α) h]; rfl
    · have heq : w.2 = w'.2 := not_not.mp h
      change (if h'' : _ then some _ else none) = Option.map α (if h'' : _ then some _ else none)
      rw [dif_neg (by simp [heq]), dif_neg h]; rfl

private def alphaHat (α : L ≃o L) : Equiv.Perm MDom where
  toFun z := ((z.1.1.map (liftDRed_orderIso α).toEmbedding,
               z.1.2.map (liftDBlue_orderIso α).toEmbedding), z.2)
  invFun z := ((z.1.1.map (liftDRed_orderIso α.symm).toEmbedding,
                z.1.2.map (liftDBlue_orderIso α.symm).toEmbedding), z.2)
  left_inv z := by
    apply Prod.ext
    · apply Prod.ext
      · ext d; simp [liftDRed_orderIso]
      · ext d; simp [liftDBlue_orderIso]
    · rfl
  right_inv z := by
    apply Prod.ext
    · apply Prod.ext
      · ext d; simp [liftDRed_orderIso]
      · ext d; simp [liftDBlue_orderIso]
    · rfl

private lemma alphaHat_isAut (α : L ≃o L) : IsEmb MBase MBase (alphaHat α) := by
  refine ⟨(alphaHat α).injective, ?_⟩
  intro i t
  show MBase i t ↔ MBase i (alphaHat α ∘ t)
  unfold MBase
  by_cases hi : i.val < 16
  · rw [dif_pos hi, dif_pos hi]
    dsimp only [Function.comp_apply, alphaHat, Equiv.coe_fn_mk]
    have h1 := map_lam_orderIso α ⟨i.val / 4, by omega⟩ (t ⟨0, by simp [arM, hi]⟩).1 (t ⟨1, by simp [arM, hi]⟩).1
    have h2 := map_lam_orderIso α ⟨i.val % 4, by omega⟩ (t ⟨2, by simp [arM, hi]⟩).1 (t ⟨3, by simp [arM, hi]⟩).1
    rw [h1, h2]
    cases lam ⟨i.val / 4, by omega⟩ (t ⟨0, by simp [arM, hi]⟩).1 (t ⟨1, by simp [arM, hi]⟩).1 <;>
    cases lam ⟨i.val % 4, by omega⟩ (t ⟨2, by simp [arM, hi]⟩).1 (t ⟨3, by simp [arM, hi]⟩).1 <;>
    simp [α.le_iff_le]
  · by_cases hi2 : i.val < 24
    · rw [dif_neg hi, dif_neg hi, dif_pos hi2, dif_pos hi2]
      dsimp only [Function.comp_apply, alphaHat, Equiv.coe_fn_mk]
      have h1 := map_lam_orderIso α ⟨(i.val - 16) / 2, by omega⟩ (t ⟨0, by simp [arM, hi]⟩).1 (t ⟨1, by simp [arM, hi]⟩).1
      have hfix : α (if (i.val - 16) % 2 = 0 then ⊥ else ⊤) =
          (if (i.val - 16) % 2 = 0 then ⊥ else ⊤) := by
        by_cases hmod : (i.val - 16) % 2 = 0
        · rw [if_pos hmod]; exact α.map_bot
        · rw [if_neg hmod]; exact α.map_top
      rw [h1]
      cases lam ⟨(i.val - 16) / 2, by omega⟩ (t ⟨0, by simp [arM, hi]⟩).1 (t ⟨1, by simp [arM, hi]⟩).1 with
      | none => simp
      | some a =>
        simp only [Option.map_some, Option.some.injEq]
        rw [← hfix, α.injective.eq_iff, hfix]
    · rw [dif_neg hi, dif_neg hi, dif_neg hi2, dif_neg hi2]
      rfl

private lemma prod_perm_isAut (g : Equiv.Perm (Finset DRed)) (h : Equiv.Perm (Finset DBlue))
    (k : Equiv.Perm Bool)
    (hg : ∀ x y (hne : x ≠ y), split (g x) (g y) (g.injective.ne hne) = split x y hne)
    (hh : ∀ x y (hne : x ≠ y), split (h x) (h y) (h.injective.ne hne) = split x y hne) :
    IsEmb MBase MBase (fun z : MDom => ((g z.1.1, h z.1.2), k z.2)) := by
  have hlam : ∀ p w w', lam p (g w.1, h w.2) (g w'.1, h w'.2) = lam p w w' := by
    intro p w w'
    fin_cases p
    · by_cases hne : w.1 ≠ w'.1
      · simp [lam, hne, g.injective.ne hne, hg w.1 w'.1 hne]
      · push_neg at hne; simp [lam, hne]
    · by_cases hne : w.1 ≠ w'.1
      · simp [lam, hne, g.injective.ne hne, hg w.1 w'.1 hne]
      · push_neg at hne; simp [lam, hne]
    · by_cases hne : w.2 ≠ w'.2
      · simp [lam, hne, h.injective.ne hne, hh w.2 w'.2 hne]
      · push_neg at hne; simp [lam, hne]
    · by_cases hne : w.2 ≠ w'.2
      · simp [lam, hne, h.injective.ne hne, hh w.2 w'.2 hne]
      · push_neg at hne; simp [lam, hne]
  have hinj : Function.Injective (fun z : MDom => ((g z.1.1, h z.1.2), k z.2)) := by
    rintro ⟨⟨a1, a2⟩, a3⟩ ⟨⟨b1, b2⟩, b3⟩ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Prod.ext (g.injective heq.1.1) (h.injective heq.1.2)) (k.injective heq.2)
  refine ⟨hinj, ?_⟩
  intro i t
  show MBase i t ↔ MBase i ((fun z : MDom => ((g z.1.1, h z.1.2), k z.2)) ∘ t)
  unfold MBase
  by_cases hi : i.val < 16
  · rw [dif_pos hi, dif_pos hi]
    dsimp only [Function.comp_apply]
    rw [hlam, hlam]
  · by_cases hi2 : i.val < 24
    · rw [dif_neg hi, dif_neg hi, dif_pos hi2, dif_pos hi2]
      dsimp only [Function.comp_apply]
      rw [hlam]
    · rw [dif_neg hi, dif_neg hi, dif_neg hi2, dif_neg hi2]
      dsimp only [Function.comp_apply]
      exact k.injective.eq_iff.symm

/-- Proposition 4.2 + 4.6: `MBase` is homogeneous. -/
private lemma homogeneous_MBase :
    ∀ (A : Finset MDom) (f : MDom → MDom), Set.InjOn f A →
      (∀ i (t : Fin (arM i) → MDom), (∀ j, t j ∈ A) → (t ∈ MBase i ↔ f ∘ t ∈ MBase i)) →
      ∃ σ : Equiv.Perm MDom, IsEmb MBase MBase σ ∧ ∀ a ∈ A, σ a = f a := by
  intro A f hinj hpres
  have hC : ∀ p q : Fin 4, ∀ z0 ∈ A, ∀ z1 ∈ A, ∀ z2 ∈ A, ∀ z3 ∈ A,
      (∃ a b, lam p z0.1 z1.1 = some a ∧ lam q z2.1 z3.1 = some b ∧ a ≤ b) ↔
      (∃ a b, lam p (f z0).1 (f z1).1 = some a ∧ lam q (f z2).1 (f z3).1 = some b ∧ a ≤ b) := by
    intro p q z0 h0 z1 h1 z2 h2 z3 h3
    rw [← MBase_C p q z0 z1 z2 z3, ← MBase_C p q (f z0) (f z1) (f z2) (f z3), ← comp_mk4]
    exact hpres ⟨p.val * 4 + q.val, by omega⟩ _ (fun j => by
      dsimp only [mk4]
      cases j.val with
      | zero => exact h0
      | succ m => cases m with | zero => exact h1 | succ r => cases r <;> assumption)
  have hD : ∀ p : Fin 4, ∀ isTop : Bool, ∀ z0 ∈ A, ∀ z1 ∈ A,
      lam p z0.1 z1.1 = some (if isTop then ⊤ else ⊥) ↔
      lam p (f z0).1 (f z1).1 = some (if isTop then ⊤ else ⊥) := by
    intro p isTop z0 h0 z1 h1
    rw [← MBase_D p isTop z0 z1, ← MBase_D p isTop (f z0) (f z1), ← comp_mk2]
    exact hpres ⟨16 + p.val * 2 + isTop.toNat, by cases isTop <;> dsimp [Bool.toNat] <;> omega⟩ _ (fun j => by
      dsimp only [mk2]; split_ifs <;> assumption)
  have hE : ∀ z0 ∈ A, ∀ z1 ∈ A, z0.2 = z1.2 ↔ (f z0).2 = (f z1).2 := by
    intro z0 h0 z1 h1
    rw [← MBase_E z0 z1, ← MBase_E (f z0) (f z1), ← comp_mk2]
    exact hpres ⟨24, by omega⟩ _ (fun j => by dsimp only [mk2]; split_ifs <;> assumption)
  have hdef : ∀ p : Fin 4, ∀ z0 ∈ A, ∀ z1 ∈ A, ∀ a, lam p z0.1 z1.1 = some a →
      ∃ b, lam p (f z0).1 (f z1).1 = some b := by
    intro p z0 h0 z1 h1 a ha
    have := (hC p p z0 h0 z1 h1 z0 h0 z1 h1).mp ⟨a, a, ha, ha, le_rfl⟩
    rcases this with ⟨b, _, hb, _, _⟩
    exact ⟨b, hb⟩
  have hdef_iff : ∀ p : Fin 4, ∀ z0 ∈ A, ∀ z1 ∈ A,
      (lam p z0.1 z1.1).isSome ↔ (lam p (f z0).1 (f z1).1).isSome := by
    intro p z0 h0 z1 h1
    rw [lam_isSome_iff_C p z0 z1, lam_isSome_iff_C p (f z0) (f z1), ← comp_mk4]
    exact hpres ⟨p.val * 4 + p.val, by omega⟩ _ (fun j => by
      dsimp only [mk4]
      cases j.val with
      | zero => exact h0
      | succ m => cases m with | zero => exact h1 | succ r => cases r <;> assumption)
  -- Collect Λ(A)
  let Λ : Finset L := (Finset.univ : Finset (Fin 4)).biUnion fun p =>
    (A ×ˢ A).biUnion fun pair =>
      match lam p pair.1.1 pair.2.1 with
      | some a => {a}
      | none => ∅
  -- Build a partial order-preserving map gL : L → L
  let gL : L → L := fun a =>
    if h : ∃ (p : Fin 4) (z0 : MDom) (_ : z0 ∈ A) (z1 : MDom) (_ : z1 ∈ A), lam p z0.1 z1.1 = some a then
      (lam h.choose (f h.choose_spec.choose).1 (f h.choose_spec.choose_spec.choose_spec.choose).1).getD ⊥
    else a
  have hgL_spec : ∀ p z0 z1, z0 ∈ A → z1 ∈ A → ∀ a, lam p z0.1 z1.1 = some a →
      lam p (f z0).1 (f z1).1 = some (gL a) := by
    intro p z0 z1 h0 h1 a ha
    have hex : ∃ (p' : Fin 4) (w0 : MDom) (_ : w0 ∈ A) (w1 : MDom) (_ : w1 ∈ A), lam p' w0.1 w1.1 = some a :=
      ⟨p, z0, h0, z1, h1, ha⟩
    obtain ⟨b, hb⟩ := hdef p z0 h0 z1 h1 a ha
    rw [hb]; congr 1
    dsimp [gL]; rw [dif_pos hex]
    let p' := hex.choose
    let w0 := hex.choose_spec.choose
    let hw0 := hex.choose_spec.choose_spec.choose
    let w1 := hex.choose_spec.choose_spec.choose_spec.choose
    let hw1 := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
    have hlam' : lam p' w0.1 w1.1 = some a := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨c, hc⟩ := hdef p' w0 hw0 w1 hw1 a hlam'
    have hbc : b ≤ c := by
      rcases (hC p p' z0 h0 z1 h1 w0 hw0 w1 hw1).mp ⟨a, a, ha, hlam', le_rfl⟩ with ⟨b', c', hb', hc', hle⟩
      rw [hb] at hb'; rw [hc] at hc'
      cases hb'; cases hc'; exact hle
    have hcb : c ≤ b := by
      rcases (hC p' p w0 hw0 w1 hw1 z0 h0 z1 h1).mp ⟨a, a, hlam', ha, le_rfl⟩ with ⟨c', b', hc', hb', hle⟩
      rw [hb] at hb'; rw [hc] at hc'
      cases hb'; cases hc'; exact hle
    have heq_cb : c = b := le_antisymm hcb hbc
    change b = (lam p' (f w0).1 (f w1).1).getD ⊥
    rw [hc, heq_cb]; rfl
  have hmem_Λ : ∀ a ∈ Λ, ∃ p z0 z1, z0 ∈ A ∧ z1 ∈ A ∧ lam p z0.1 z1.1 = some a := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨p, _, hp⟩
    rcases Finset.mem_biUnion.mp hp with ⟨⟨z0, z1⟩, hz, hlam⟩
    obtain ⟨h0, h1⟩ := Finset.mem_product.mp hz
    cases hl : lam p z0.1 z1.1 with
    | none => simp [hl] at hlam
    | some b =>
      simp [hl] at hlam; subst hlam
      exact ⟨p, z0, z1, h0, h1, hl⟩
  obtain ⟨α, hα⟩ := extL Λ gL
    (by
      intro a ha b hb hab
      obtain ⟨p, z0, z1, h0, h1, hlp⟩ := hmem_Λ a ha
      obtain ⟨q, w0, w1, hw0, hw1, hlq⟩ := hmem_Λ b hb
      have hfp := hgL_spec p z0 z1 h0 h1 a hlp
      have hfq := hgL_spec q w0 w1 hw0 hw1 b hlq
      have hle : gL a ≤ gL b := by
        rcases (hC p q z0 h0 z1 h1 w0 hw0 w1 hw1).mp ⟨a, b, hlp, hlq, hab.le⟩ with ⟨a', b', ha', hb', hle'⟩
        rw [hfp] at ha'; rw [hfq] at hb'; cases ha'; cases hb'; exact hle'
      refine lt_of_le_of_ne hle ?_
      intro heq
      rcases (hC q p w0 hw0 w1 hw1 z0 h0 z1 h1).mpr ⟨gL b, gL a, hfq, hfp, heq.symm.le⟩ with ⟨b', a', hb', ha', hle'⟩
      rw [hlq] at hb'; rw [hlp] at ha'; cases hb'; cases ha'; exact not_le_of_gt hab hle')
    (by
      intro a ha
      obtain ⟨p, z0, z1, h0, h1, hlp⟩ := hmem_Λ a ha
      have hfp := hgL_spec p z0 z1 h0 h1 a hlp
      constructor
      · intro hgb
        have h := (hD p false z0 h0 z1 h1).mpr (by simpa [hgb] using hfp)
        rw [hlp] at h; simpa using h
      · rintro rfl
        have h := (hD p false z0 h0 z1 h1).mp (by simpa using hlp)
        rw [hfp] at h; simpa using h)
    (by
      intro a ha
      obtain ⟨p, z0, z1, h0, h1, hlp⟩ := hmem_Λ a ha
      have hfp := hgL_spec p z0 z1 h0 h1 a hlp
      constructor
      · intro hgt
        have h := (hD p true z0 h0 z1 h1).mpr (by simpa [hgt] using hfp)
        rw [hlp] at h; simpa using h
      · rintro rfl
        have h := (hD p true z0 h0 z1 h1).mp (by simpa using hlp)
        rw [hfp] at h; simpa using h)
  -- ψ := (alphaHat α)⁻¹ ∘ f preserves all defined lam values!
  let ψ : MDom → MDom := fun z => (alphaHat α).symm (f z)
  have hψ_lam : ∀ p z0 z1, z0 ∈ A → z1 ∈ A → lam p (ψ z0).1 (ψ z1).1 = lam p z0.1 z1.1 := by
    intro p z0 z1 h0 h1
    have hmap : lam p (ψ z0).1 (ψ z1).1 = (lam p (f z0).1 (f z1).1).map α.symm :=
      map_lam_orderIso α.symm p (f z0).1 (f z1).1
    rw [hmap]
    cases hl : lam p z0.1 z1.1 with
    | none =>
      have hn : ¬(lam p (f z0).1 (f z1).1).isSome := by
        rw [← hdef_iff p z0 h0 z1 h1, hl]; simp
      cases hf : lam p (f z0).1 (f z1).1 with
      | none => rfl
      | some b => simp [hf] at hn
    | some a =>
      have haΛ : a ∈ Λ := Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p,
        Finset.mem_biUnion.mpr ⟨(z0, z1), Finset.mem_product.mpr ⟨h0, h1⟩, by simp [hl]⟩⟩
      rw [hgL_spec p z0 z1 h0 h1 a hl, ← hα a haΛ]
      simp only [Option.map_some, OrderIso.symm_apply_apply]
  -- Project ψ onto T_red, T_blue, Bool
  let A1 : Finset (Finset DRed) := A.image (fun z => z.1.1)
  let A2 : Finset (Finset DBlue) := A.image (fun z => z.1.2)
  let g1 : Finset DRed → Finset DRed := fun x =>
    if h : ∃ z ∈ A, z.1.1 = x then (ψ h.choose).1.1 else x
  let g2 : Finset DBlue → Finset DBlue := fun y =>
    if h : ∃ z ∈ A, z.1.2 = y then (ψ h.choose).1.2 else y
  have hg1_eq : ∀ z ∈ A, g1 z.1.1 = (ψ z).1.1 := by
    intro z hz
    have hex : ∃ w ∈ A, w.1.1 = z.1.1 := ⟨z, hz, rfl⟩
    dsimp [g1]; rw [dif_pos hex]
    have h0 := hψ_lam 0 hex.choose z hex.choose_spec.1 hz
    have hnone : lam 0 hex.choose.1 z.1 = none := by simp [lam, hex.choose_spec.2]
    rw [hnone] at h0
    by_contra hne; simp [lam, hne] at h0
  have hg2_eq : ∀ z ∈ A, g2 z.1.2 = (ψ z).1.2 := by
    intro z hz
    have hex : ∃ w ∈ A, w.1.2 = z.1.2 := ⟨z, hz, rfl⟩
    dsimp [g2]; rw [dif_pos hex]
    have h2 := hψ_lam 2 hex.choose z hex.choose_spec.1 hz
    have hnone : lam 2 hex.choose.1 z.1 = none := by simp [lam, hex.choose_spec.2]
    rw [hnone] at h2
    by_contra hne; simp [lam, hne] at h2
  obtain ⟨σ1, hσ1_eq, hσ1_sp⟩ := ext_split A1 g1 (by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨zx, hzx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨zy, hzy, rfl⟩
    rw [hg1_eq zx hzx, hg1_eq zy hzy]
    have h0 := hψ_lam 0 zx zy hzx hzy
    have h1 := hψ_lam 1 zx zy hzx hzy
    have hne' : (ψ zx).1.1 ≠ (ψ zy).1.1 := by
      intro heq; simp [lam, hxy, heq] at h0
    refine ⟨hne', ?_⟩
    dsimp only [lam] at h0 h1
    rw [dif_pos hne', dif_pos hxy] at h0 h1
    cases h_a : split (ψ zx).1.1 (ψ zy).1.1 hne' with | mk a =>
    cases h_b : split zx.1.1 zy.1.1 hxy with | mk b =>
    rw [h_a, h_b] at h0 h1
    exact congrArg DRed.mk (Prod.ext (Option.some.inj h0) (Option.some.inj h1)))
  obtain ⟨σ2, hσ2_eq, hσ2_sp⟩ := ext_split A2 g2 (by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨zx, hzx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨zy, hzy, rfl⟩
    rw [hg2_eq zx hzx, hg2_eq zy hzy]
    have h2 := hψ_lam 2 zx zy hzx hzy
    have h3 := hψ_lam 3 zx zy hzx hzy
    have hne' : (ψ zx).1.2 ≠ (ψ zy).1.2 := by
      intro heq; simp [lam, hxy, heq] at h2
    refine ⟨hne', ?_⟩
    dsimp only [lam] at h2 h3
    rw [dif_pos hne', dif_pos hxy] at h2 h3
    cases h_a : split (ψ zx).1.2 (ψ zy).1.2 hne' with | mk a =>
    cases h_b : split zx.1.2 zy.1.2 hxy with | mk b =>
    rw [h_a, h_b] at h2 h3
    exact congrArg DBlue.mk (Prod.ext (Option.some.inj h2) (Option.some.inj h3)))
  let k : Equiv.Perm Bool :=
    if h : ∃ z ∈ A, z.2 ≠ (ψ z).2 then Equiv.swap false true else Equiv.refl Bool
  have hk_eq : ∀ z ∈ A, k z.2 = (ψ z).2 := by
    intro z hz
    have hEψ : ∀ w ∈ A, w.2 = z.2 ↔ (ψ w).2 = (ψ z).2 := by
      intro w hw; exact hE w hw z hz
    by_cases h : ∃ w ∈ A, w.2 ≠ (ψ w).2
    · have hk_val : k = Equiv.swap false true := dif_pos h
      rw [hk_val]
      obtain ⟨w, hw, hne⟩ := h
      by_cases hzw : z.2 = w.2
      · have hpw : (ψ z).2 = (ψ w).2 := (hEψ w hw).mp hzw.symm |>.symm
        rw [hzw, hpw]
        cases hw' : w.2 <;> cases hpw' : (ψ w).2
        · exfalso; exact hne (hw'.trans hpw'.symm)
        · rfl
        · rfl
        · exfalso; exact hne (hw'.trans hpw'.symm)
      · have hpw : (ψ z).2 ≠ (ψ w).2 := fun he => hzw ((hEψ w hw).mpr he.symm).symm
        cases hz' : z.2 <;> cases hw' : w.2 <;> cases hpw' : (ψ w).2 <;> cases hpz' : (ψ z).2
        all_goals first
          | rfl
          | exact absurd (hz'.trans hw'.symm) hzw
          | exact absurd (hw'.trans hpw'.symm) hne
          | exact absurd (hpz'.trans hpw'.symm) hpw
    · have hk_val : k = Equiv.refl Bool := dif_neg h
      rw [hk_val]; dsimp only [Equiv.refl_apply]
      by_contra hne; exact h ⟨z, hz, hne⟩
  let τ : Equiv.Perm MDom :=
    { toFun := fun z => ((σ1 z.1.1, σ2 z.1.2), k z.2)
      invFun := fun z => ((σ1.symm z.1.1, σ2.symm z.1.2), k.symm z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  refine ⟨τ.trans (alphaHat α), ?_, ?_⟩
  · -- Composition of two automorphisms is an automorphism
    have h1 := prod_perm_isAut σ1 σ2 k hσ1_sp hσ2_sp
    have h2 := alphaHat_isAut α
    refine ⟨(τ.trans (alphaHat α)).injective, ?_⟩
    intro i t
    exact (h1.2 i t).trans (h2.2 i (τ ∘ t))
  · intro a ha
    have hτa : τ a = ψ a := by
      apply Prod.ext
      · apply Prod.ext
        · exact (hσ1_eq a.1.1 (Finset.mem_image_of_mem _ ha)).trans (hg1_eq a ha)
        · exact (hσ2_eq a.1.2 (Finset.mem_image_of_mem _ ha)).trans (hg2_eq a ha)
      · exact hk_eq a ha
    simp [Equiv.trans_apply, hτa, ψ]

/-! ### Part 5: `Aut(MBase)` preserves `Q_n`, and `MBase` has infinitely many closed supergroups -/

private def QRel (n : ℕ) (t : Fin (4 ^ n) → MDom) : Prop :=
  Function.Injective (fun i => (t i).1) ∧
  (∃ s : Finset L, IsChain s ∧ (chainPairs s).card = n ∧
    IsBlock s (Finset.univ.image (fun i => (t i).1))) ∧
  Even (Finset.univ.filter (fun i => (t i).2 = true)).card

private lemma parity_flip_set {ι : Type} [Fintype ι] (b : ι → Bool) (F : Finset ι) :
    Even (Finset.univ.filter (fun i => (if i ∈ F then !b i else b i) = true)).card ↔
    (Even (Finset.univ.filter (fun i => b i = true)).card ↔ Even F.card) := by
  let A := Finset.univ.filter (fun i => b i = true)
  have hsd : Finset.univ.filter (fun i => (if i ∈ F then !b i else b i) = true) = symmDiff A F := by
    ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
    by_cases hi : i ∈ F <;> cases b i <;> simp [hi]
  rw [hsd]
  have hcard : (symmDiff A F).card + 2 * (A ∩ F).card = A.card + F.card := by
    have h1 : symmDiff A F = (A \ F) ∪ (F \ A) := rfl
    have hdisj : Disjoint (A \ F) (F \ A) :=
      Finset.disjoint_left.mpr fun x hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
    rw [h1, Finset.card_union_of_disjoint hdisj]
    have ha := Finset.card_sdiff_add_card_inter A F
    have hf := Finset.card_sdiff_add_card_inter F A
    rw [Finset.inter_comm F A] at hf
    omega
  have hsum : (symmDiff A F).card % 2 = (A.card + F.card) % 2 := by
    have := congrArg (· % 2) hcard
    simpa [Nat.add_mul_mod_self_left] using this
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]
  change (symmDiff A F).card % 2 = 0 ↔ (A.card % 2 = 0 ↔ F.card % 2 = 0)
  rw [hsum]
  set a := A.card
  set f := F.card
  omega

private lemma aut_preserves_Q (σ : Equiv.Perm MDom) (hσ : IsEmb MBase MBase σ) (n : ℕ) (hn : 1 ≤ n) :
    ∀ t : Fin (4 ^ n) → MDom, QRel n t ↔ QRel n (σ ∘ t) := by
  have hpres_C : ∀ p q z0 z1 z2 z3,
      (∃ a b, lam p z0.1 z1.1 = some a ∧ lam q z2.1 z3.1 = some b ∧ a ≤ b) ↔
      (∃ a b, lam p (σ z0).1 (σ z1).1 = some a ∧ lam q (σ z2).1 (σ z3).1 = some b ∧ a ≤ b) := by
    intro p q z0 z1 z2 z3
    rw [← MBase_C p q z0 z1 z2 z3, ← MBase_C p q (σ z0) (σ z1) (σ z2) (σ z3), ← comp_mk4]
    exact hσ.2 ⟨p.val * 4 + q.val, by omega⟩ _
  have hpres_D : ∀ p (isTop : Bool) z0 z1,
      lam p z0.1 z1.1 = some (if isTop then ⊤ else ⊥) ↔
      lam p (σ z0).1 (σ z1).1 = some (if isTop then ⊤ else ⊥) := by
    intro p isTop z0 z1
    rw [← MBase_D p isTop z0 z1, ← MBase_D p isTop (σ z0) (σ z1), ← comp_mk2]
    exact hσ.2 ⟨16 + p.val * 2 + isTop.toNat, by cases isTop <;> dsimp [Bool.toNat] <;> omega⟩ _
  have hpres_E : ∀ z0 z1, z0.2 = z1.2 ↔ (σ z0).2 = (σ z1).2 := by
    intro z0 z1; rw [← MBase_E z0 z1, ← MBase_E (σ z0) (σ z1), ← comp_mk2]
    exact hσ.2 ⟨24, by omega⟩ _
  have hsurj_lam : ∀ a : L, ∃ z0 z1 : MDom, lam 0 z0.1 z1.1 = some a := by
    intro a
    refine ⟨((∅, ∅), false), (({⟨(a, a)⟩}, ∅), false), ?_⟩
    have hne : (∅ : Finset DRed) ≠ {⟨(a, a)⟩} := by simp
    dsimp only [lam]; rw [dif_pos hne]
    have hsd : split (∅ : Finset DRed) {⟨(a, a)⟩} hne = ⟨(a, a)⟩ := by
      rw [split_eq_iff]; exact ⟨by simp [Finset.mem_symmDiff], fun e he => by
        simp only [Finset.notMem_empty, Finset.mem_singleton, false_iff]
        intro heq; subst heq; exact lt_irrefl _ he⟩
    rw [hsd]
  have hdef_iff : ∀ p z0 z1, (lam p z0.1 z1.1).isSome ↔ (lam p (σ z0).1 (σ z1).1).isSome := by
    intro p z0 z1
    rw [lam_isSome_iff_C p z0 z1, lam_isSome_iff_C p (σ z0) (σ z1), ← comp_mk4]
    exact hσ.2 ⟨p.val * 4 + p.val, by omega⟩ _
  -- Extract α : L ≃o L such that lam p (σ z0) (σ z1) = (lam p z0 z1).map α
  let αFun : L → L := fun a =>
    let h := hsurj_lam a
    (lam 0 (σ h.choose).1 (σ h.choose_spec.choose).1).getD ⊥
  have hα_spec : ∀ p z0 z1 a, lam p z0.1 z1.1 = some a →
      lam p (σ z0).1 (σ z1).1 = some (αFun a) := by
    intro p z0 z1 a ha
    have hdef : (lam p (σ z0).1 (σ z1).1).isSome := by rw [← hdef_iff, ha]; simp
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hdef
    rw [hb]; congr 1
    let w0 := (hsurj_lam a).choose
    let w1 := (hsurj_lam a).choose_spec.choose
    have hw : lam 0 w0.1 w1.1 = some a := (hsurj_lam a).choose_spec.choose_spec
    have hdw : (lam 0 (σ w0).1 (σ w1).1).isSome := by rw [← hdef_iff, hw]; simp
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hdw
    have hbc : b ≤ c := by
      rcases (hpres_C p 0 z0 z1 w0 w1).mp ⟨a, a, ha, hw, le_rfl⟩ with ⟨b', c', hb', hc', hle⟩
      rw [hb] at hb'; rw [hc] at hc'; cases hb'; cases hc'; exact hle
    have hcb : c ≤ b := by
      rcases (hpres_C 0 p w0 w1 z0 z1).mp ⟨a, a, hw, ha, le_rfl⟩ with ⟨c', b', hc', hb', hle⟩
      rw [hb] at hb'; rw [hc] at hc'; cases hb'; cases hc'; exact hle
    dsimp [αFun]; rw [hc]; exact le_antisymm hbc hcb
  have hα_le : ∀ a b : L, a ≤ b ↔ αFun a ≤ αFun b := by
    intro a b
    obtain ⟨z0, z1, h0⟩ := hsurj_lam a
    obtain ⟨w0, w1, h1⟩ := hsurj_lam b
    have hf0 := hα_spec 0 z0 z1 a h0
    have hf1 := hα_spec 0 w0 w1 b h1
    constructor
    · intro hle
      rcases (hpres_C 0 0 z0 z1 w0 w1).mp ⟨a, b, h0, h1, hle⟩ with ⟨a', b', ha', hb', hle'⟩
      rw [hf0] at ha'; rw [hf1] at hb'; cases ha'; cases hb'; exact hle'
    · intro hle
      rcases (hpres_C 0 0 z0 z1 w0 w1).mpr ⟨αFun a, αFun b, hf0, hf1, hle⟩ with ⟨a', b', ha', hb', hle'⟩
      rw [h0] at ha'; rw [h1] at hb'; cases ha'; cases hb'; exact hle'
  have hα_surj : Function.Surjective αFun := by
    intro b
    obtain ⟨w0, w1, hw⟩ := hsurj_lam b
    have h0 : lam 0 (σ (σ.symm w0)).1 (σ (σ.symm w1)).1 = some b := by simpa using hw
    have hdef : (lam 0 (σ.symm w0).1 (σ.symm w1).1).isSome := by rw [hdef_iff, h0]; simp
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hdef
    have := hα_spec 0 (σ.symm w0) (σ.symm w1) a ha
    rw [h0] at this; exact ⟨a, Option.some.inj this.symm⟩
  let α : L ≃o L :=
    OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff αFun (fun {a b} => (hα_le a b).symm)) hα_surj
  -- Extract coordinate bijections g1, g2, k
  have hcoord1 : ∀ z w : MDom, z.1.1 = w.1.1 ↔ (σ z).1.1 = (σ w).1.1 := by
    intro z w
    have h := hdef_iff 0 z w
    by_cases h1 : z.1.1 = w.1.1 <;> by_cases h2 : (σ z).1.1 = (σ w).1.1
    · simp [h1, h2]
    · dsimp only [lam] at h; rw [dif_neg (not_not.mpr h1), dif_pos h2] at h; simp at h
    · dsimp only [lam] at h; rw [dif_pos h1, dif_neg (not_not.mpr h2)] at h; simp at h
    · simp [h1, h2]
  have hcoord2 : ∀ z w : MDom, z.1.2 = w.1.2 ↔ (σ z).1.2 = (σ w).1.2 := by
    intro z w
    have h := hdef_iff 2 z w
    by_cases h1 : z.1.2 = w.1.2 <;> by_cases h2 : (σ z).1.2 = (σ w).1.2
    · simp [h1, h2]
    · dsimp only [lam] at h; rw [dif_neg (not_not.mpr h1), dif_pos h2] at h; simp at h
    · dsimp only [lam] at h; rw [dif_pos h1, dif_neg (not_not.mpr h2)] at h; simp at h
    · simp [h1, h2]
  let g1 : Finset DRed → Finset DRed := fun x => (σ ((x, ∅), false)).1.1
  let g2 : Finset DBlue → Finset DBlue := fun y => (σ ((∅, y), false)).1.2
  have hg1_eq : ∀ z : MDom, (σ z).1.1 = g1 z.1.1 := fun z => (hcoord1 z ((z.1.1, ∅), false)).mp rfl
  have hg2_eq : ∀ z : MDom, (σ z).1.2 = g2 z.1.2 := fun z => (hcoord2 z ((∅, z.1.2), false)).mp rfl
  have hg1_inj : Function.Injective g1 := fun x y h =>
    (hcoord1 ((x, ∅), false) ((y, ∅), false)).mpr h
  have hg2_inj : Function.Injective g2 := fun x y h =>
    (hcoord2 ((∅, x), false) ((∅, y), false)).mpr h
  have hg1_sp : ∀ x y (h : x ≠ y),
      (split (g1 x) (g1 y) (hg1_inj.ne h)).toD = Prod.map α α (split x y h).toD := by
    intro x y h
    have h0 := hα_spec 0 ((x, ∅), false) ((y, ∅), false) (split x y h).toD.1 (by dsimp only [lam]; rw [dif_pos h])
    have h1 := hα_spec 1 ((x, ∅), false) ((y, ∅), false) (split x y h).toD.2 (by dsimp only [lam]; rw [dif_pos h])
    have hne' : g1 x ≠ g1 y := hg1_inj.ne h
    dsimp only [lam] at h0 h1
    rw [dif_pos (show (σ ((x, ∅), false)).1.1 ≠ (σ ((y, ∅), false)).1.1 from hne')] at h0 h1
    exact Prod.ext (Option.some.inj h0) (Option.some.inj h1)
  have hg2_sp : ∀ x y (h : x ≠ y),
      (split (g2 x) (g2 y) (hg2_inj.ne h)).toD = Prod.map α α (split x y h).toD := by
    intro x y h
    have h2 := hα_spec 2 ((∅, x), false) ((∅, y), false) (split x y h).toD.1 (by dsimp only [lam]; rw [dif_pos h])
    have h3 := hα_spec 3 ((∅, x), false) ((∅, y), false) (split x y h).toD.2 (by dsimp only [lam]; rw [dif_pos h])
    have hne' : g2 x ≠ g2 y := hg2_inj.ne h
    dsimp only [lam] at h2 h3
    rw [dif_pos (show (σ ((∅, x), false)).1.2 ≠ (σ ((∅, y), false)).1.2 from hne')] at h2 h3
    exact Prod.ext (Option.some.inj h2) (Option.some.inj h3)
  have hQ_fwd : ∀ (τ : Equiv.Perm MDom) (β : L ≃o L)
      (f1 : Finset DRed → Finset DRed) (f2 : Finset DBlue → Finset DBlue)
      (hf1_inj : Function.Injective f1) (hf2_inj : Function.Injective f2)
      (hf1_eq : ∀ z, (τ z).1.1 = f1 z.1.1) (hf2_eq : ∀ z, (τ z).1.2 = f2 z.1.2)
      (hf1_sp : ∀ x y (h : x ≠ y), (split (f1 x) (f1 y) (hf1_inj.ne h)).toD = Prod.map β β (split x y h).toD)
      (hf2_sp : ∀ x y (h : x ≠ y), (split (f2 x) (f2 y) (hf2_inj.ne h)).toD = Prod.map β β (split x y h).toD)
      (hEτ : ∀ z w, z.2 = w.2 ↔ (τ z).2 = (τ w).2),
      ∀ t : Fin (4 ^ n) → MDom, QRel n t → QRel n (τ ∘ t) := by
    intro τ β f1 f2 hf1_inj hf2_inj hf1_eq hf2_eq hf1_sp hf2_sp hEτ t ⟨hinj, ⟨s, hs, hscard, U1, U2, hBeq, hU1, hU2⟩, hev⟩
    have hπτ : ∀ z, (τ z).1 = (f1 z.1.1, f2 z.1.2) := fun z => Prod.ext (hf1_eq z) (hf2_eq z)
    have hπ_inj : Function.Injective (fun i => ((τ ∘ t) i).1) := by
      intro i j hij
      dsimp [Function.comp] at hij
      rw [hπτ, hπτ, Prod.mk.injEq] at hij
      exact hinj (Prod.ext (hf1_inj hij.1) (hf2_inj hij.2))
    let s' := s.image β
    have hs' : IsChain s' :=
      ⟨Finset.mem_image.mpr ⟨⊥, hs.1, β.map_bot⟩, Finset.mem_image.mpr ⟨⊤, hs.2, β.map_top⟩⟩
    have hcp' : chainPairs s' = (chainPairs s).image (Prod.map β β) := chainPairs_orderIso β s
    have hcard' : (chainPairs s').card = n := by
      rw [hcp', Finset.card_image_of_injective _ (Prod.map_injective.mpr ⟨β.injective, β.injective⟩), hscard]
    have himg : Finset.univ.image (fun i => ((τ ∘ t) i).1) = (U1.image f1) ×ˢ (U2.image f2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Function.comp_apply, hπτ]
      constructor
      · rintro ⟨i, heq⟩
        have hm : (t i).1 ∈ U1 ×ˢ U2 := hBeq ▸ Finset.mem_image_of_mem (fun j => (t j).1) (Finset.mem_univ i)
        obtain ⟨h1m, h2m⟩ := Finset.mem_product.mp hm
        exact ⟨⟨(t i).1.1, h1m, (Prod.mk.inj heq).1⟩, ⟨(t i).1.2, h2m, (Prod.mk.inj heq).2⟩⟩
      · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
        have hm : (x, y) ∈ Finset.univ.image (fun i => (t i).1) := hBeq.symm ▸ Finset.mem_product.mpr ⟨hx, hy⟩
        rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
        exact ⟨i, by rw [hi]⟩
    have hblk' : IsBlock s' (Finset.univ.image (fun i => ((τ ∘ t) i).1)) := by
      refine ⟨U1.image f1, U2.image f2, himg, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective _ hf1_inj, hU1.1,
            Finset.card_image_of_injective _ dRed_mk_inj,
            Finset.card_image_of_injective _ dRed_mk_inj, hcard', hscard]
        · intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
          have hxy : x ≠ y := fun h => hab (h ▸ rfl)
          have hsxy := hU1.2 x hx y hy hxy
          rw [hcp']
          rcases Finset.mem_image.mp hsxy with ⟨p, hp, hpe⟩
          refine Finset.mem_image.mpr ⟨Prod.map β β p, Finset.mem_image_of_mem _ hp, ?_⟩
          apply dRed_inj
          rw [hf1_sp x y hxy, ← hpe]
      · refine ⟨?_, ?_⟩
        · rw [Finset.card_image_of_injective _ hf2_inj, hU2.1,
            Finset.card_image_of_injective _ dBlue_mk_inj,
            Finset.card_image_of_injective _ dBlue_mk_inj, hcard', hscard]
        · intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
          have hxy : x ≠ y := fun h => hab (h ▸ rfl)
          have hsxy := hU2.2 x hx y hy hxy
          rw [hcp']
          rcases Finset.mem_image.mp hsxy with ⟨p, hp, hpe⟩
          refine Finset.mem_image.mpr ⟨Prod.map β β p, Finset.mem_image_of_mem _ hp, ?_⟩
          apply dBlue_inj
          rw [hf2_sp x y hxy, ← hpe]
    have hev' : Even (Finset.univ.filter (fun i => ((τ ∘ t) i).2 = true)).card := by
      let b0 := (τ ((∅, ∅), false)).2
      let b1 := (τ ((∅, ∅), true)).2
      have hne_b : b0 ≠ b1 := fun he => by
        have := (hEτ ((∅, ∅), false) ((∅, ∅), true)).mpr he
        simp at this
      have hb_eq : ∀ z : MDom, (τ z).2 = if z.2 then b1 else b0 := by
        intro z; cases hz : z.2
        · exact (hEτ z ((∅, ∅), false)).mp hz
        · exact (hEτ z ((∅, ∅), true)).mp hz
      by_cases hfl : b0 = false
      · have hbt : b1 = true := by
          cases hb1 : b1 with | false => exact absurd (hfl.trans hb1.symm) hne_b | true => rfl
        have : Finset.univ.filter (fun i => ((τ ∘ t) i).2 = true) =
            Finset.univ.filter (fun i => (t i).2 = true) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, hb_eq]
          cases (t i).2 <;> simp [hfl, hbt]
        rw [this]; exact hev
      · have hbf : b0 = true := by
          cases hb0 : b0 with | false => exact absurd hb0 hfl | true => rfl
        have hbt : b1 = false := by
          cases hb1 : b1 with | false => rfl | true => exact absurd (hbf.trans hb1.symm) hne_b
        have hcomp : Finset.univ.filter (fun i => ((τ ∘ t) i).2 = true) =
            (Finset.univ.filter (fun i => (t i).2 = true))ᶜ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
            Function.comp_apply, hb_eq]
          cases (t i).2 <;> simp [hbf, hbt]
        rw [hcomp, Finset.card_compl, Fintype.card_fin]
        have h4even : Even (4 ^ n) := Even.pow_of_ne_zero (by norm_num : Even 4) (by omega)
        have hle : (Finset.univ.filter (fun i : Fin (4 ^ n) => (t i).2 = true)).card ≤ 4 ^ n :=
          (Finset.card_filter_le _ _).trans (by simp)
        rw [Nat.even_iff] at hev h4even ⊢; omega
    exact ⟨hπ_inj, ⟨s', hs', hcard', hblk'⟩, hev'⟩
  -- For σ⁻¹, prove the inverse direction directly using α.symm, g1.symm, g2.symm!
  have hg1_surj : Function.Surjective g1 := fun y =>
    ⟨(σ.symm ((y, ∅), false)).1.1, by
      have := hg1_eq (σ.symm ((y, ∅), false))
      simp only [Equiv.apply_symm_apply] at this; exact this.symm⟩
  have hg2_surj : Function.Surjective g2 := fun y =>
    ⟨(σ.symm ((∅, y), false)).1.2, by
      have := hg2_eq (σ.symm ((∅, y), false))
      simp only [Equiv.apply_symm_apply] at this; exact this.symm⟩
  let g1e := Equiv.ofBijective g1 ⟨hg1_inj, hg1_surj⟩
  let g2e := Equiv.ofBijective g2 ⟨hg2_inj, hg2_surj⟩
  intro t
  constructor
  · exact hQ_fwd σ α g1 g2 hg1_inj hg2_inj hg1_eq hg2_eq hg1_sp hg2_sp hpres_E t
  · intro ht
    have hres := hQ_fwd σ.symm α.symm g1e.symm g2e.symm g1e.symm.injective g2e.symm.injective
      (fun z => by
        apply g1e.injective
        have := hg1_eq (σ.symm z); simp only [Equiv.apply_symm_apply] at this
        change g1 (σ.symm z).1.1 = g1 (g1e.symm z.1.1)
        rw [← this, show g1 (g1e.symm z.1.1) = z.1.1 from g1e.apply_symm_apply z.1.1])
      (fun z => by
        apply g2e.injective
        have := hg2_eq (σ.symm z); simp only [Equiv.apply_symm_apply] at this
        change g2 (σ.symm z).1.2 = g2 (g2e.symm z.1.2)
        rw [← this, show g2 (g2e.symm z.1.2) = z.1.2 from g2e.apply_symm_apply z.1.2])
      (fun x y h => by
        have hsp := hg1_sp (g1e.symm x) (g1e.symm y) (g1e.symm.injective.ne h)
        have h1 : g1 (g1e.symm x) = x := g1e.apply_symm_apply x
        have h2 : g1 (g1e.symm y) = y := g1e.apply_symm_apply y
        have heq_s : split (g1 (g1e.symm x)) (g1 (g1e.symm y)) (hg1_inj.ne (g1e.symm.injective.ne h)) =
            split x y h := by simp [split, h1, h2]
        rw [heq_s] at hsp
        apply Prod.ext
        · exact (α.symm_apply_eq.mpr (congrArg Prod.fst hsp)).symm
        · exact (α.symm_apply_eq.mpr (congrArg Prod.snd hsp)).symm)
      (fun x y h => by
        have hsp := hg2_sp (g2e.symm x) (g2e.symm y) (g2e.symm.injective.ne h)
        have h1 : g2 (g2e.symm x) = x := g2e.apply_symm_apply x
        have h2 : g2 (g2e.symm y) = y := g2e.apply_symm_apply y
        have heq_s : split (g2 (g2e.symm x)) (g2 (g2e.symm y)) (hg2_inj.ne (g2e.symm.injective.ne h)) =
            split x y h := by simp [split, h1, h2]
        rw [heq_s] at hsp
        apply Prod.ext
        · exact (α.symm_apply_eq.mpr (congrArg Prod.fst hsp)).symm
        · exact (α.symm_apply_eq.mpr (congrArg Prod.snd hsp)).symm)
      (fun z w => by
        have := hpres_E (σ.symm z) (σ.symm w)
        simp only [Equiv.apply_symm_apply] at this; exact this.symm)
      (σ ∘ t) ht
    simpa [Function.comp_def] using hres

private def stabQ (n : ℕ) : Subgroup (Equiv.Perm MDom) where
  carrier := {σ | ∀ t : Fin (4 ^ n) → MDom, QRel n t ↔ QRel n (σ ∘ t)}
  one_mem' _ := Iff.rfl
  mul_mem' {a b} ha hb t := (hb t).trans (ha (b ∘ t))
  inv_mem' {a} ha t := by
    have h := (ha (a.symm ∘ t)).symm
    have hcomp : a ∘ (a.symm ∘ t) = t := by funext i; simp
    simpa [hcomp] using h

private lemma stabQ_closed (n : ℕ) :
    ∀ σ : Equiv.Perm MDom, (∀ A : Finset MDom, ∃ h ∈ stabQ n, ∀ a ∈ A, h a = σ a) → σ ∈ stabQ n := by
  intro σ hloc t
  obtain ⟨h, hh, heq⟩ := hloc (Finset.univ.image t)
  have hcomp : h ∘ t = σ ∘ t := by
    funext i; exact heq (t i) (Finset.mem_image_of_mem t (Finset.mem_univ i))
  rw [← hcomp]; exact hh t

private lemma stabQ_inj : Function.Injective (fun n : ℕ => stabQ (n + 1)) := by
  intro n m hnm
  dsimp only at hnm
  by_contra hne
  let s := stdChain (m + 1)
  have hs : IsChain s := stdChain_isChain (m + 1)
  have hscard : (chainPairs s).card = m + 1 := by
    have h1 : (chainPairs s).card + 1 = s.card := chainPairs_card hs
    have h2 : s.card = m + 1 + 1 := stdChain_card (Nat.succ_pos m)
    rw [h2] at h1
    omega
  let inS : WDom → Prop := fun w =>
    (chainPairs s).image DRed.mk ⊆ w.1 ∧ (chainPairs s).image DBlue.mk ⊆ w.2
  let h : Equiv.Perm MDom :=
    { toFun := fun z => (z.1, if inS z.1 then !z.2 else z.2)
      invFun := fun z => (z.1, if inS z.1 then !z.2 else z.2)
      left_inv := fun z => by apply Prod.ext; rfl; by_cases hz : inS z.1 <;> simp [hz]
      right_inv := fun z => by apply Prod.ext; rfl; by_cases hz : inS z.1 <;> simp [hz] }
  -- h ∈ stabQ (n + 1)
  have hh_in : h ∈ stabQ (n + 1) := by
    intro t
    have hπ : (fun i => ((h ∘ t) i).1) = (fun i => (t i).1) := rfl
    have hF_eq : ∀ (hblk : ∃ s', IsChain s' ∧ (chainPairs s').card = n + 1 ∧
          IsBlock s' (Finset.univ.image (fun i => (t i).1))),
        Function.Injective (fun i => (t i).1) →
        Even (Finset.univ.filter (fun i => inS (t i).1)).card := by
      rintro ⟨s', hs', hs'card, hblk⟩ hinj
      have hs_ne : s ≠ s' := by intro heq; rw [heq, hs'card] at hscard; omega
      have hodd : ¬Odd (Finset.univ.image (fun i => (t i).1) |>.filter inS).card := by
        rw [separation_lemma hs hs' hblk]; exact hs_ne
      have hev := Nat.not_odd_iff_even.mp hodd
      have hcard_eq : (Finset.univ.filter (fun i => inS (t i).1)).card =
          ((Finset.univ.image (fun i => (t i).1)).filter inS).card := by
        apply Finset.card_bij (fun i _ => (t i).1)
        · intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),
            (Finset.mem_filter.mp hi).2⟩
        · intro i _ j _ hij; exact hinj hij
        · intro w hw
          obtain ⟨hwI, hwS⟩ := Finset.mem_filter.mp hw
          rcases Finset.mem_image.mp hwI with ⟨i, _, hi⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ hwS⟩, hi⟩
      rw [hcard_eq]; exact hev
    simp only [QRel, hπ]
    have hpar_t : Even (Finset.univ.filter (fun i => ((h ∘ t) i).2 = true)).card ↔
        (Even (Finset.univ.filter (fun i => (t i).2 = true)).card ↔
          Even (Finset.univ.filter (fun i => inS (t i).1)).card) := by
      have hp := parity_flip_set (fun i => (t i).2) (Finset.univ.filter (fun i => inS (t i).1))
      refine (iff_of_eq (congrArg (fun s : Finset _ => Even s.card) ?_)).trans (by convert hp)
      ext i; by_cases hi : inS (t i).1 <;> simp [h, Function.comp, hi]
    constructor
    · rintro ⟨hinj, hblk, hev⟩
      refine ⟨hinj, hblk, ?_⟩
      rw [hpar_t]; exact ⟨fun _ => hF_eq hblk hinj, fun _ => hev⟩
    · rintro ⟨hinj, hblk, hev⟩
      refine ⟨hinj, hblk, ?_⟩
      rw [hpar_t] at hev
      exact hev.mpr (hF_eq hblk hinj)
  -- h ∉ stabQ (m + 1)
  have hh_out : h ∉ stabQ (m + 1) := by
    intro hh_mem
    obtain ⟨B, hB⟩ := block_exists s
    have hBcard : B.card = 4 ^ (m + 1) := by rw [block_card hB, hscard]
    let e : Fin (4 ^ (m + 1)) ≃ {w : WDom // w ∈ B} :=
      Fintype.equivOfCardEq (by simp [hBcard])
    let t0 : Fin (4 ^ (m + 1)) → MDom := fun i => ((e i).1, false)
    have ht0_inj : Function.Injective (fun i => (t0 i).1) := fun i j hij =>
      e.injective (Subtype.ext hij)
    have ht0_img : Finset.univ.image (fun i => (t0 i).1) = B := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, t0]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hw; exact ⟨e.symm ⟨w, hw⟩, by simp⟩
    have ht0_Q : QRel (m + 1) t0 :=
      ⟨ht0_inj, ⟨s, hs, hscard, ht0_img ▸ hB⟩, by simp [t0]⟩
    have hht0_Q : QRel (m + 1) (h ∘ t0) := (hh_mem t0).mp ht0_Q
    have hev := hht0_Q.2.2
    have hcard_eq : (Finset.univ.filter (fun i => ((h ∘ t0) i).2 = true)).card = (B.filter inS).card := by
      apply Finset.card_bij (fun i _ => (t0 i).1)
      · intro i hi
        have hin : inS (t0 i).1 := by
          have hmem := (Finset.mem_filter.mp hi).2
          change (if inS (t0 i).1 then !false else false) = true at hmem
          by_contra hc; rw [if_neg hc] at hmem; cases hmem
        exact Finset.mem_filter.mpr ⟨ht0_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i), hin⟩
      · intro i _ j _ hij; exact ht0_inj hij
      · intro w hw
        obtain ⟨hwB, hwS⟩ := Finset.mem_filter.mp hw
        refine ⟨e.symm ⟨w, hwB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [t0]⟩
        simp [h, t0, Function.comp, hwS]
    rw [hcard_eq] at hev
    have hodd : Odd (B.filter inS).card := (separation_lemma hs hs hB).mpr rfl
    exact (Nat.not_odd_iff_even.mpr hev) hodd
  rw [hnm] at hh_in
  exact hh_out hh_in

/-! ### Part 6: `MBase` is finitely bounded (bound `6`) -/

private lemma exists_fin_order_L {ι : Type} [Fintype ι] [LinearOrder ι]
    (botEl topEl : Option ι)
    (hbot : ∀ b, botEl = some b → ∀ x, b ≤ x)
    (htop : ∀ t, topEl = some t → ∀ x, x ≤ t)
    (hne : ∀ b t, botEl = some b → topEl = some t → b ≠ t) :
    ∃ φ : ι → L, (∀ x y, x ≤ y ↔ φ x ≤ φ y) ∧
      (∀ x, φ x = ⊥ ↔ botEl = some x) ∧
      (∀ x, φ x = ⊤ ↔ topEl = some x) := by
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let φ : ι → L := fun x =>
    if botEl = some x then ⊥
    else if topEl = some x then ⊤
    else ofQ ((e x).val : ℚ)
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x y
    by_cases hxb : botEl = some x <;> by_cases hyb : botEl = some y
    · have : x = y := Option.some.inj (hxb.symm.trans hyb); subst this; simp [φ, hxb]
    · simp only [φ, hxb, hyb, ↓reduceIte, bot_le, iff_true]
      exact hbot x hxb y
    · simp only [φ, hxb, hyb, ↓reduceIte]
      have hlt : y < x := lt_of_le_of_ne (hbot y hyb x) (by rintro rfl; exact hxb hyb)
      have hyx : ¬(some y = some x) := fun he => hlt.ne (Option.some.inj he)
      by_cases hxt : topEl = some x
      · simp only [hxt, hyx, ↓reduceIte]
        exact iff_of_false (not_le_of_gt hlt) (not_le_of_gt (bot_lt_top : (⊥ : L) < ⊤))
      · simp only [hxt, hyx, ↓reduceIte]
        exact iff_of_false (not_le_of_gt hlt) (not_le_of_gt (bot_lt_ofQ _))
    · by_cases hxt : topEl = some x <;> by_cases hyt : topEl = some y
      · have : x = y := Option.some.inj (hxt.symm.trans hyt); subst this; simp [φ, hxb, hxt]
      · simp only [φ, hxb, hyb, hxt, hyt, ↓reduceIte]
        have hlt : y < x := lt_of_le_of_ne (htop x hxt y) (by rintro rfl; exact hyt hxt)
        have hxy : ¬(some x = some y) := fun he => hlt.ne' (Option.some.inj he)
        simp only [hxy, ↓reduceIte]
        exact iff_of_false (not_le_of_gt hlt) (not_le_of_gt (ofQ_lt_top _))
      · simp only [φ, hxb, hyb, hxt, hyt, ↓reduceIte, le_top, iff_true]
        exact htop y hyt x
      · simp only [φ, hxb, hyb, hxt, hyt, ↓reduceIte, ofQ_strictMono.le_iff_le]
        exact (e.le_iff_le.symm).trans (by norm_cast)
  · intro x
    by_cases hxb : botEl = some x
    · simp [φ, hxb]
    · by_cases hxt : topEl = some x
      · simp [φ, hxb, hxt, top_ne_bot]
      · simp [φ, hxb, hxt, ofQ_ne_bot]
  · intro x
    by_cases hxb : botEl = some x
    · have hxt : topEl ≠ some x := fun ht => hne x x hxb ht rfl
      simp [φ, hxb, hxt, bot_ne_top]
    · by_cases hxt : topEl = some x
      · simp [φ, hxb, hxt]
      · simp [φ, hxb, hxt, ofQ_ne_top]

/-- Every finite structure `A` whose substructures of size ≤ 6 embed into `MBase` embeds into `MBase`. -/
private lemma embed_of_local_six {k : ℕ} (A : Str 25 arM (Fin k))
    (hloc : ∀ S : Finset (Fin k), S.card ≤ 6 →
      ∃ f : Fin k → MDom, Set.InjOn f S ∧
        ∀ i (t : Fin (arM i) → Fin k), (∀ j, t j ∈ S) → (t ∈ A i ↔ f ∘ t ∈ MBase i)) :
    ∃ f : Fin k → MDom, IsEmb A MBase f := by
  let AC (p q : Fin 4) (u0 u1 u2 u3 : Fin k) : Prop :=
    mk4 (arM (idxC p q)) u0 u1 u2 u3 ∈ A (idxC p q)
  let AD (p : Fin 4) (isTop : Bool) (u0 u1 : Fin k) : Prop :=
    mk2 (arM (idxD p isTop)) u0 u1 ∈ A (idxD p isTop)
  let AE (u0 u1 : Fin k) : Prop :=
    mk2 (arM idxE) u0 u1 ∈ A idxE
  have hC_loc : ∀ S : Finset (Fin k), S.card ≤ 6 → ∃ f : Fin k → MDom,
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u ≠ f v) ∧
      (∀ p q u0 u1 u2 u3, u0 ∈ S → u1 ∈ S → u2 ∈ S → u3 ∈ S →
        (AC p q u0 u1 u2 u3 ↔ ∃ a b, lam p (f u0).1 (f u1).1 = some a ∧ lam q (f u2).1 (f u3).1 = some b ∧ a ≤ b)) ∧
      (∀ p isTop u0 u1, u0 ∈ S → u1 ∈ S →
        (AD p isTop u0 u1 ↔ lam p (f u0).1 (f u1).1 = some (if isTop then ⊤ else ⊥))) ∧
      (∀ u0 u1, u0 ∈ S → u1 ∈ S → (AE u0 u1 ↔ (f u0).2 = (f u1).2)) := by
    intro S hS
    obtain ⟨f, hinj, hpres⟩ := hloc S hS
    refine ⟨f, fun u hu v hv huv => hinj.ne hu hv huv, ?_, ?_, ?_⟩
    · intro p q u0 u1 u2 u3 h0 h1 h2 h3
      rw [← MBase_C p q (f u0) (f u1) (f u2) (f u3), ← comp_mk4]
      exact hpres ⟨p.val * 4 + q.val, by omega⟩ _ (fun j => by
        dsimp only [mk4]
        cases j.val with
        | zero => exact h0
        | succ m => cases m with | zero => exact h1 | succ r => cases r <;> assumption)
    · intro p isTop u0 u1 h0 h1
      rw [← MBase_D p isTop (f u0) (f u1), ← comp_mk2]
      exact hpres ⟨16 + p.val * 2 + isTop.toNat, by cases isTop <;> dsimp [Bool.toNat] <;> omega⟩ _ (fun j => by
        dsimp only [mk2]; split_ifs <;> assumption)
    · intro u0 u1 h0 h1
      rw [← MBase_E (f u0) (f u1), ← comp_mk2]
      exact hpres ⟨24, by omega⟩ _ (fun j => by dsimp only [mk2]; split_ifs <;> assumption)
  have hS1 : ∀ a : Fin k, ({a} : Finset (Fin k)).card ≤ 6 := fun _ => by simp
  have hS2 : ∀ a b : Fin k, ({a, b} : Finset (Fin k)).card ≤ 6 := fun a b => by
    calc ({a, b} : Finset _).card ≤ 2 := Finset.card_le_two
      _ ≤ 6 := by omega
  have hS3 : ∀ a b c : Fin k, ({a, b, c} : Finset (Fin k)).card ≤ 6 := fun a b c => by
    calc ({a, b, c} : Finset _).card ≤ 3 := Finset.card_le_three
      _ ≤ 6 := by omega
  have hS4 : ∀ a b c d : Fin k, ({a, b, c, d} : Finset (Fin k)).card ≤ 6 := fun a b c d => by
    calc ({a, b, c, d} : Finset _).card ≤ ({b, c, d} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 + 1 := Nat.add_le_add_right Finset.card_le_three 1
      _ ≤ 6 := by omega
  have hS6 : ∀ a b c d e g : Fin k, ({a, b, c, d, e, g} : Finset (Fin k)).card ≤ 6 := fun a b c d e g => by
    calc ({a, b, c, d, e, g} : Finset _).card ≤ ({b, c, d, e, g} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, d, e, g} : Finset _).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({d, e, g} : Finset _).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ ≤ 3 + 1 + 1 + 1 := by have := Finset.card_le_three (a := d) (b := e) (c := g); omega
      _ = 6 := by omega
  -- Step 1: E is an equivalence relation with ≤ 2 classes -> ε : Fin k → Bool
  let ε : Fin k → Bool := fun u =>
    if h : ∃ u0 : Fin k, True then decide (AE h.choose u) else false
  have hε_iff : ∀ u v : Fin k, AE u v ↔ ε u = ε v := by
    intro u v
    have hex : ∃ u0 : Fin k, True := ⟨u, trivial⟩
    let u0 := hex.choose
    obtain ⟨f, _, _, _, hfE⟩ := hC_loc {u0, u, v} (hS3 u0 u v)
    have h0 : u0 ∈ ({u0, u, v} : Finset _) := by simp
    have hu : u ∈ ({u0, u, v} : Finset _) := by simp
    have hv : v ∈ ({u0, u, v} : Finset _) := by simp
    dsimp [ε]; simp only [dif_pos hex]
    rw [hfE u v hu hv, hfE u0 u h0 hu, hfE u0 v h0 hv]
    cases (f u0).2 <;> cases (f u).2 <;> cases (f v).2 <;> simp
  -- Step 2: Defined splitting coordinates `I` and preorder `≤`
  let Idx := {x : Fin 4 × Fin k × Fin k // AC x.1 x.1 x.2.1 x.2.2 x.2.1 x.2.2}
  let leI : Idx → Idx → Prop := fun x y => AC x.1.1 y.1.1 x.1.2.1 x.1.2.2 y.1.2.1 y.1.2.2
  have hC_dom : ∀ p q u0 u1 u2 u3, AC p q u0 u1 u2 u3 →
      AC p p u0 u1 u0 u1 ∧ AC q q u2 u3 u2 u3 := by
    intro p q u0 u1 u2 u3 h
    obtain ⟨f, _, hfC, _, _⟩ := hC_loc {u0, u1, u2, u3} (hS4 u0 u1 u2 u3)
    rcases (hfC p q u0 u1 u2 u3 (by simp) (by simp) (by simp) (by simp)).mp h with ⟨a, b, ha, hb, _⟩
    exact ⟨(hfC p p u0 u1 u0 u1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨a, a, ha, ha, le_rfl⟩,
           (hfC q q u2 u3 u2 u3 (by simp) (by simp) (by simp) (by simp)).mpr ⟨b, b, hb, hb, le_rfl⟩⟩
  have hI_refl : ∀ x : Idx, leI x x := fun x => x.2
  have hI_trans : ∀ x y z : Idx, leI x y → leI y z → leI x z := by
    intro ⟨⟨p, u0, u1⟩, _⟩ ⟨⟨q, v0, v1⟩, _⟩ ⟨⟨r, w0, w1⟩, _⟩ h1 h2
    obtain ⟨f, _, hfC, _, _⟩ := hC_loc {u0, u1, v0, v1, w0, w1} (hS6 u0 u1 v0 v1 w0 w1)
    rcases (hfC p q u0 u1 v0 v1 (by simp) (by simp) (by simp) (by simp)).mp h1 with ⟨a, b, ha, hb, hab⟩
    rcases (hfC q r v0 v1 w0 w1 (by simp) (by simp) (by simp) (by simp)).mp h2 with ⟨b', c, hb', hc, hbc⟩
    rw [hb] at hb'; cases hb'
    exact (hfC p r u0 u1 w0 w1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨a, c, ha, hc, hab.trans hbc⟩
  have hI_total : ∀ x y : Idx, leI x y ∨ leI y x := by
    intro ⟨⟨p, u0, u1⟩, hx⟩ ⟨⟨q, v0, v1⟩, hy⟩
    obtain ⟨f, _, hfC, _, _⟩ := hC_loc {u0, u1, v0, v1} (hS4 u0 u1 v0 v1)
    rcases (hfC p p u0 u1 u0 u1 (by simp) (by simp) (by simp) (by simp)).mp hx with ⟨a, _, ha, _, _⟩
    rcases (hfC q q v0 v1 v0 v1 (by simp) (by simp) (by simp) (by simp)).mp hy with ⟨b, _, hb, _, _⟩
    rcases le_total a b with h | h
    · exact Or.inl ((hfC p q u0 u1 v0 v1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨a, b, ha, hb, h⟩)
    · exact Or.inr ((hfC q p v0 v1 u0 u1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨b, a, hb, ha, h⟩)
  let eqI : Setoid Idx :=
    ⟨fun x y => leI x y ∧ leI y x,
     ⟨fun x => ⟨hI_refl x, hI_refl x⟩,
      fun ⟨h1, h2⟩ => ⟨h2, h1⟩,
      fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨hI_trans _ _ _ h1 h3, hI_trans _ _ _ h4 h2⟩⟩⟩
  let Q := Quotient eqI
  have hleQ_wd : ∀ (a1 b1 a2 b2 : Idx), eqI.r a1 a2 → eqI.r b1 b2 → leI a1 b1 = leI a2 b2 :=
    fun _ _ _ _ ha hb => propext
      ⟨fun h => hI_trans _ _ _ ha.2 (hI_trans _ _ _ h hb.1),
       fun h => hI_trans _ _ _ ha.1 (hI_trans _ _ _ h hb.2)⟩
  let leQ : Q → Q → Prop := Quotient.lift₂ leI hleQ_wd
  letI : LinearOrder Q :=
    { le := leQ
      lt := fun a b => leQ a b ∧ ¬leQ b a
      le_refl := Quotient.ind hI_refl
      le_trans := Quotient.ind fun a => Quotient.ind fun b => Quotient.ind fun c => hI_trans a b c
      le_antisymm := Quotient.ind₂ (fun a b h1 h2 => Quotient.sound ⟨h1, h2⟩)
      le_total := Quotient.ind₂ hI_total
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      toDecidableLE := Classical.decRel _ }
  have hD_dom : ∀ p isTop u0 u1, AD p isTop u0 u1 → AC p p u0 u1 u0 u1 := by
    intro p isTop u0 u1 h
    obtain ⟨f, _, hfC, hfD, _⟩ := hC_loc {u0, u1} (hS2 u0 u1)
    have hd := (hfD p isTop u0 u1 (by simp) (by simp)).mp h
    exact (hfC p p u0 u1 u0 u1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨_, _, hd, hd, le_rfl⟩
  let botEl : Option Q :=
    if h : ∃ x : Idx, AD x.1.1 false x.1.2.1 x.1.2.2 then some (Quotient.mk eqI h.choose) else none
  let topEl : Option Q :=
    if h : ∃ x : Idx, AD x.1.1 true x.1.2.1 x.1.2.2 then some (Quotient.mk eqI h.choose) else none
  obtain ⟨φQ, hφQ_le, hφQ_bot, hφQ_top⟩ := exists_fin_order_L botEl topEl
    (by
      intro b hb x
      dsimp [botEl] at hb
      split_ifs at hb with hex
      · cases hb
        refine Quotient.inductionOn x fun ⟨⟨q, v0, v1⟩, hq⟩ => ?_
        rcases hch : hex.choose with ⟨⟨p, u0, u1⟩, hp⟩
        have hd : AD p false u0 u1 := by have := hex.choose_spec; rw [hch] at this; exact this
        obtain ⟨f, _, hfC, hfD, _⟩ := hC_loc {u0, u1, v0, v1} (hS4 u0 u1 v0 v1)
        have hfb := (hfD p false u0 u1 (by simp) (by simp)).mp hd
        rcases (hfC q q v0 v1 v0 v1 (by simp) (by simp) (by simp) (by simp)).mp hq with ⟨a, _, ha, _, _⟩
        show leI ⟨(p, u0, u1), hp⟩ ⟨(q, v0, v1), hq⟩
        exact (hfC p q u0 u1 v0 v1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨⊥, a, by simpa using hfb, ha, bot_le⟩)
    (by
      intro t ht x
      dsimp [topEl] at ht
      split_ifs at ht with hex
      · cases ht
        refine Quotient.inductionOn x fun ⟨⟨q, v0, v1⟩, hq⟩ => ?_
        rcases hch : hex.choose with ⟨⟨p, u0, u1⟩, hp⟩
        have hd : AD p true u0 u1 := by have := hex.choose_spec; rw [hch] at this; exact this
        obtain ⟨f, _, hfC, hfD, _⟩ := hC_loc {u0, u1, v0, v1} (hS4 u0 u1 v0 v1)
        have hft := (hfD p true u0 u1 (by simp) (by simp)).mp hd
        rcases (hfC q q v0 v1 v0 v1 (by simp) (by simp) (by simp) (by simp)).mp hq with ⟨a, _, ha, _, _⟩
        show leI ⟨(q, v0, v1), hq⟩ ⟨(p, u0, u1), hp⟩
        exact (hfC q p v0 v1 u0 u1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨a, ⊤, ha, by simpa using hft, le_top⟩)
    (by
      intro b t hb ht heq
      dsimp [botEl] at hb; dsimp [topEl] at ht
      split_ifs at hb with hb_ex; split_ifs at ht with ht_ex
      · cases hb; cases ht
        have hle := (Quotient.exact heq).2
        rcases hchb : hb_ex.choose with ⟨⟨p, u0, u1⟩, hp⟩
        have hdb : AD p false u0 u1 := by have := hb_ex.choose_spec; rw [hchb] at this; exact this
        rcases hcht : ht_ex.choose with ⟨⟨q, v0, v1⟩, hq⟩
        have hdt : AD q true v0 v1 := by have := ht_ex.choose_spec; rw [hcht] at this; exact this
        rw [hchb, hcht] at hle
        obtain ⟨f, _, hfC, hfD, _⟩ := hC_loc {u0, u1, v0, v1} (hS4 u0 u1 v0 v1)
        have h1 := (hfD p false u0 u1 (by simp) (by simp)).mp hdb
        have h2 := (hfD q true v0 v1 (by simp) (by simp)).mp hdt
        rcases (hfC q p v0 v1 u0 u1 (by simp) (by simp) (by simp) (by simp)).mp hle with ⟨a, c, ha, hc, hac⟩
        rw [h2] at ha; rw [h1] at hc; cases ha; cases hc
        exact not_le_of_gt bot_lt_top hac)
  let ℓ : (p : Fin 4) → (u v : Fin k) → Option L := fun p u v =>
    if h : AC p p u v u v then some (φQ (Quotient.mk eqI ⟨(p, u, v), h⟩)) else none
  have hℓ_C : ∀ p q u0 u1 u2 u3,
      AC p q u0 u1 u2 u3 ↔ ∃ a b, ℓ p u0 u1 = some a ∧ ℓ q u2 u3 = some b ∧ a ≤ b := by
    intro p q u0 u1 u2 u3
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := hC_dom p q u0 u1 u2 u3 h
      refine ⟨φQ (Quotient.mk eqI ⟨(p, u0, u1), h1⟩), φQ (Quotient.mk eqI ⟨(q, u2, u3), h2⟩),
        by dsimp only [ℓ]; rw [dif_pos h1], by dsimp only [ℓ]; rw [dif_pos h2],
        (hφQ_le (Quotient.mk eqI ⟨(p, u0, u1), h1⟩) (Quotient.mk eqI ⟨(q, u2, u3), h2⟩)).mp h⟩
    · rintro ⟨a, b, ha, hb, hle⟩
      dsimp [ℓ] at ha hb
      split_ifs at ha with h1; split_ifs at hb with h2
      · cases ha; cases hb
        exact (hφQ_le _ _).mpr hle
  have hℓ_D : ∀ p isTop u0 u1,
      AD p isTop u0 u1 ↔ ℓ p u0 u1 = some (if isTop then ⊤ else ⊥) := by
    intro p isTop u0 u1
    constructor
    · intro h
      have hd := hD_dom p isTop u0 u1 h
      simp only [ℓ, hd, ↓reduceDIte, Option.some.injEq]
      cases isTop
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hφQ_bot]; dsimp [botEl]
        have hex : ∃ x : Idx, AD x.1.1 false x.1.2.1 x.1.2.2 := ⟨⟨(p, u0, u1), hd⟩, h⟩
        rw [dif_pos hex]; congr 1; apply Quotient.sound
        rcases hch : hex.choose with ⟨⟨q, v0, v1⟩, hq_i⟩
        have hq : AD q false v0 v1 := by have := hex.choose_spec; rw [hch] at this; exact this
        obtain ⟨f, _, hfC, hfD, _⟩ := hC_loc {u0, u1, v0, v1} (hS4 u0 u1 v0 v1)
        have h1 := (hfD p false u0 u1 (by simp) (by simp)).mp h
        have h2 := (hfD q false v0 v1 (by simp) (by simp)).mp hq
        exact ⟨(hfC q p v0 v1 u0 u1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨⊥, ⊥, h2, h1, le_rfl⟩,
               (hfC p q u0 u1 v0 v1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨⊥, ⊥, h1, h2, le_rfl⟩⟩
      · simp only [↓reduceIte]
        rw [hφQ_top]; dsimp [topEl]
        have hex : ∃ x : Idx, AD x.1.1 true x.1.2.1 x.1.2.2 := ⟨⟨(p, u0, u1), hd⟩, h⟩
        rw [dif_pos hex]; congr 1; apply Quotient.sound
        rcases hch : hex.choose with ⟨⟨q, v0, v1⟩, hq_i⟩
        have hq : AD q true v0 v1 := by have := hex.choose_spec; rw [hch] at this; exact this
        obtain ⟨f, _, hfC, hfD, _⟩ := hC_loc {u0, u1, v0, v1} (hS4 u0 u1 v0 v1)
        have h1 := (hfD p true u0 u1 (by simp) (by simp)).mp h
        have h2 := (hfD q true v0 v1 (by simp) (by simp)).mp hq
        exact ⟨(hfC q p v0 v1 u0 u1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨⊤, ⊤, h2, h1, le_rfl⟩,
               (hfC p q u0 u1 v0 v1 (by simp) (by simp) (by simp) (by simp)).mpr ⟨⊤, ⊤, h1, h2, le_rfl⟩⟩
    · intro h
      by_cases hd : AC p p u0 u1 u0 u1
      · simp only [ℓ, hd, ↓reduceDIte, Option.some.injEq] at h
        cases isTop
        · have hbq : φQ (Quotient.mk eqI ⟨(p, u0, u1), hd⟩) = ⊥ := by simpa using h
          rw [hφQ_bot] at hbq; dsimp [botEl] at hbq
          split_ifs at hbq with hex
          · have heq := Quotient.exact (Option.some.inj hbq)
            rcases hch : hex.choose with ⟨⟨q, v0, v1⟩, hq_i⟩
            have hq : AD q false v0 v1 := by have := hex.choose_spec; rw [hch] at this; exact this
            have hle2 : leI ⟨(p, u0, u1), hd⟩ ⟨(q, v0, v1), hq_i⟩ := by
              have := heq.2; rw [hch] at this; exact this
            obtain ⟨f, _, hfC, hfD, _⟩ := hC_loc {u0, u1, v0, v1} (hS4 u0 u1 v0 v1)
            have h2 := (hfD q false v0 v1 (by simp) (by simp)).mp hq
            rcases (hfC p q u0 u1 v0 v1 (by simp) (by simp) (by simp) (by simp)).mp hle2 with ⟨a, b, ha, hb, hab⟩
            rw [h2] at hb; cases hb
            exact (hfD p false u0 u1 (by simp) (by simp)).mpr (by simpa [le_bot_iff.mp hab] using ha)
        · have htq : φQ (Quotient.mk eqI ⟨(p, u0, u1), hd⟩) = ⊤ := by simpa using h
          rw [hφQ_top] at htq; dsimp [topEl] at htq
          split_ifs at htq with hex
          · have heq := Quotient.exact (Option.some.inj htq)
            rcases hch : hex.choose with ⟨⟨q, v0, v1⟩, hq_i⟩
            have hq : AD q true v0 v1 := by have := hex.choose_spec; rw [hch] at this; exact this
            have hle1 : leI ⟨(q, v0, v1), hq_i⟩ ⟨(p, u0, u1), hd⟩ := by
              have := heq.1; rw [hch] at this; exact this
            obtain ⟨f, _, hfC, hfD, _⟩ := hC_loc {u0, u1, v0, v1} (hS4 u0 u1 v0 v1)
            have h2 := (hfD q true v0 v1 (by simp) (by simp)).mp hq
            rcases (hfC q p v0 v1 u0 u1 (by simp) (by simp) (by simp) (by simp)).mp hle1 with ⟨a, b, ha, hb, hab⟩
            rw [h2] at ha; cases ha
            exact (hfD p true u0 u1 (by simp) (by simp)).mpr (by simpa [top_le_iff.mp hab] using hb)
      · simp only [ℓ, hd, ↓reduceDIte] at h
        cases h
  have hℓ_eq_of_loc : ∀ (S : Finset (Fin k)) (hS : S.card ≤ 6) (f : Fin k → MDom),
      (∀ p q u0 u1 u2 u3, u0 ∈ S → u1 ∈ S → u2 ∈ S → u3 ∈ S →
        (AC p q u0 u1 u2 u3 ↔ ∃ a b, lam p (f u0).1 (f u1).1 = some a ∧ lam q (f u2).1 (f u3).1 = some b ∧ a ≤ b)) →
      ∀ p q u0 u1 u2 u3, u0 ∈ S → u1 ∈ S → u2 ∈ S → u3 ∈ S →
      ∀ a b c d, ℓ p u0 u1 = some a → ℓ q u2 u3 = some b →
      lam p (f u0).1 (f u1).1 = some c → lam q (f u2).1 (f u3).1 = some d →
      (a ≤ b ↔ c ≤ d) := by
    intro S _ f hfC p q u0 u1 u2 u3 h0 h1 h2 h3 a b c d ha hb hc hd
    have h1' : a ≤ b ↔ AC p q u0 u1 u2 u3 := by
      rw [hℓ_C]; constructor
      · intro h; exact ⟨a, b, ha, hb, h⟩
      · rintro ⟨a', b', ha', hb', h⟩; rw [ha] at ha'; rw [hb] at hb'; cases ha'; cases hb'; exact h
    have h2' : c ≤ d ↔ AC p q u0 u1 u2 u3 := by
      rw [hfC p q u0 u1 u2 u3 h0 h1 h2 h3]; constructor
      · intro h; exact ⟨c, d, hc, hd, h⟩
      · rintro ⟨c', d', hc', hd', h⟩; rw [hc] at hc'; rw [hd] at hd'; cases hc'; cases hd'; exact h
    exact h1'.trans h2'.symm
  -- Step 3: Realize red tree (p=0,1) and blue tree (p=2,3) using `realize_ultrametric`
  have hrealize : ∀ (off : Fin 2) (α : Type) [LinearOrder α]
      (mkα : L × L → α) (toL : α → L × L)
      (hmk_to : ∀ p, toL (mkα p) = p)
      (hto_mk : ∀ s, mkα (toL s) = s)
      (hmk_le : ∀ p q : L × L, mkα p ≤ mkα q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ (if off.val = 0 then p.2 ≤ q.2 else q.2 ≤ p.2)))
      (proj : WDom → Finset α)
      (hlam_proj : ∀ w w' : WDom,
        (lam ⟨off.val * 2, by omega⟩ w w' = if h : proj w ≠ proj w' then some (toL (split (proj w) (proj w') h)).1 else none) ∧
        (lam ⟨off.val * 2 + 1, by omega⟩ w w' = if h : proj w ≠ proj w' then some (toL (split (proj w) (proj w') h)).2 else none)),
      ∃ x : Fin k → Finset α,
        ∀ u v : Fin k,
          (ℓ ⟨off.val * 2, by omega⟩ u v = if h : x u ≠ x v then some (toL (split (x u) (x v) h)).1 else none) ∧
          (ℓ ⟨off.val * 2 + 1, by omega⟩ u v = if h : x u ≠ x v then some (toL (split (x u) (x v) h)).2 else none) := by
    intro off α _ mkα toL hmk_to hto_mk hmk_le proj hlam_proj
    let p0 : Fin 4 := ⟨off.val * 2, by omega⟩
    let p1 : Fin 4 := ⟨off.val * 2 + 1, by omega⟩
    have h01 : ∀ u v, (ℓ p0 u v).isSome ↔ (ℓ p1 u v).isSome := by
      intro u v
      obtain ⟨f, _, hfC, _, _⟩ := hC_loc {u, v} (hS2 u v)
      have h1 : (ℓ p0 u v).isSome ↔ AC p0 p0 u v u v := by simp [ℓ]
      have h2 : (ℓ p1 u v).isSome ↔ AC p1 p1 u v u v := by simp [ℓ]
      rw [h1, h2, hfC p0 p0 u v u v (by simp) (by simp) (by simp) (by simp),
          hfC p1 p1 u v u v (by simp) (by simp) (by simp) (by simp)]
      have hl0 := (hlam_proj (f u).1 (f v).1).1
      have hl1 := (hlam_proj (f u).1 (f v).1).2
      by_cases hne : proj (f u).1 ≠ proj (f v).1 <;> simp [p0, p1, hl0, hl1, hne]
    let eqv : Setoid (Fin k) :=
      ⟨fun u v => ℓ p0 u v = none,
       ⟨fun u => by
          obtain ⟨f, _, hfC, _, _⟩ := hC_loc {u} (hS1 u)
          have h := hfC p0 p0 u u u u (by simp) (by simp) (by simp) (by simp)
          have hl := (hlam_proj (f u).1 (f u).1).1
          by_contra hne
          rcases Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hne) with ⟨a, ha⟩
          have ha' : AC p0 p0 u u u u := (hℓ_C p0 p0 u u u u).mpr ⟨a, a, ha, ha, le_rfl⟩
          rcases h.mp ha' with ⟨c, _, hc, _, _⟩
          simp [p0, hl] at hc,
        fun {u v} huv => by
          obtain ⟨f, _, hfC, _, _⟩ := hC_loc {u, v} (hS2 u v)
          by_contra hne
          rcases Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hne) with ⟨a, ha⟩
          have h1 := (hfC p0 p0 v u v u (by simp) (by simp) (by simp) (by simp)).mp
            ((hℓ_C p0 p0 v u v u).mpr ⟨a, a, ha, ha, le_rfl⟩)
          have hne_f : proj (f u).1 ≠ proj (f v).1 := by
            rcases h1 with ⟨c, _, hc, _, _⟩
            have hl := (hlam_proj (f v).1 (f u).1).1
            intro heq
            dsimp only [p0] at hc; rw [hl, dif_neg (not_not.mpr heq.symm)] at hc; cases hc
          have h2 : AC p0 p0 u v u v := (hfC p0 p0 u v u v (by simp) (by simp) (by simp) (by simp)).mpr
            ⟨(toL (split (proj (f u).1) (proj (f v).1) hne_f)).1,
             (toL (split (proj (f u).1) (proj (f v).1) hne_f)).1,
             by dsimp only [p0]; rw [(hlam_proj (f u).1 (f v).1).1, dif_pos hne_f],
             by dsimp only [p0]; rw [(hlam_proj (f u).1 (f v).1).1, dif_pos hne_f], le_rfl⟩
          rcases (hℓ_C p0 p0 u v u v).mp h2 with ⟨b, _, hb, _, _⟩
          rw [huv] at hb; simp at hb,
        fun {u v w} huv hvw => by
          obtain ⟨f, _, hfC, _, _⟩ := hC_loc {u, v, w} (hS3 u v w)
          have heq_f : ∀ a b, a ∈ ({u, v, w} : Finset _) → b ∈ ({u, v, w} : Finset _) →
              (ℓ p0 a b = none ↔ proj (f a).1 = proj (f b).1) := by
            intro a b ha hb
            have hl := (hlam_proj (f a).1 (f b).1).1
            have hc := hfC p0 p0 a b a b ha hb ha hb
            constructor
            · intro hn; by_contra hne
              have : AC p0 p0 a b a b := hc.mpr
                ⟨(toL (split (proj (f a).1) (proj (f b).1) hne)).1,
                 (toL (split (proj (f a).1) (proj (f b).1) hne)).1,
                 by dsimp only [p0]; rw [hl, dif_pos hne],
                 by dsimp only [p0]; rw [hl, dif_pos hne], le_rfl⟩
              rcases (hℓ_C p0 p0 a b a b).mp this with ⟨x, _, hx, _, _⟩
              rw [hn] at hx; simp at hx
            · intro heq; by_contra hne
              rcases Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hne) with ⟨x, hx⟩
              rcases hc.mp ((hℓ_C p0 p0 a b a b).mpr ⟨x, x, hx, hx, le_rfl⟩) with ⟨y, _, hy, _, _⟩
              simp [p0, hl, heq] at hy
          rw [heq_f u w (by simp) (by simp)]
          exact ((heq_f u v (by simp) (by simp)).mp huv).trans ((heq_f v w (by simp) (by simp)).mp hvw)⟩⟩
    let δ : Quotient eqv → Quotient eqv → α :=
      Quotient.lift₂ (fun u v =>
        match ℓ p0 u v, ℓ p1 u v with
        | some a, some b => mkα (a, b)
        | _, _ => mkα (⊥, ⊥))
      (by
        intro u1 v1 u2 v2 hu hv
        by_cases h1 : ℓ p0 u1 v1 = none
        · have h2 : ℓ p0 u2 v2 = none :=
            eqv.trans (eqv.symm hu) (eqv.trans h1 hv)
          simp [h1, h2]
        · have h2 : ℓ p0 u2 v2 ≠ none := fun h2 =>
            h1 (eqv.trans hu (eqv.trans h2 (eqv.symm hv)))
          obtain ⟨a1, ha1⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp h1)
          obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp ((h01 u1 v1).mp (by simp [ha1]))
          obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp h2)
          obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp ((h01 u2 v2).mp (by simp [ha2]))
          obtain ⟨f, _, hfC, _, _⟩ := hC_loc {u1, v1, u2, v2} (hS4 u1 v1 u2 v2)
          have hfeq : ∀ a b, a ∈ ({u1, v1, u2, v2} : Finset _) → b ∈ ({u1, v1, u2, v2} : Finset _) →
              ℓ p0 a b = none → proj (f a).1 = proj (f b).1 := by
            intro a b ha hb hn; by_contra hne
            have hl := (hlam_proj (f a).1 (f b).1).1
            have := (hfC p0 p0 a b a b ha hb ha hb).mpr
              ⟨(toL (split (proj (f a).1) (proj (f b).1) hne)).1,
               (toL (split (proj (f a).1) (proj (f b).1) hne)).1,
               by dsimp only [p0]; rw [hl, dif_pos hne],
               by dsimp only [p0]; rw [hl, dif_pos hne], le_rfl⟩
            rcases (hℓ_C p0 p0 a b a b).mp this with ⟨x, _, hx, _, _⟩
            rw [hn] at hx; simp at hx
          have hfu := hfeq u1 u2 (by simp) (by simp) hu
          have hfv := hfeq v1 v2 (by simp) (by simp) hv
          have hne_f : proj (f u1).1 ≠ proj (f v1).1 := by
            intro heq
            have hl := (hlam_proj (f u1).1 (f v1).1).1
            rcases (hfC p0 p0 u1 v1 u1 v1 (by simp) (by simp) (by simp) (by simp)).mp
              ((hℓ_C p0 p0 u1 v1 u1 v1).mpr ⟨a1, a1, ha1, ha1, le_rfl⟩) with ⟨x, _, hx, _, _⟩
            simp [p0, hl, heq] at hx
          have hne_f' : proj (f u2).1 ≠ proj (f v2).1 := by rwa [← hfu, ← hfv]
          have hs_eq : split (proj (f u1).1) (proj (f v1).1) hne_f =
              split (proj (f u2).1) (proj (f v2).1) hne_f' := by
            simp [split, hfu, hfv]
          have hl0_1 : lam p0 (f u1).1 (f v1).1 = some (toL (split (proj (f u1).1) (proj (f v1).1) hne_f)).1 := by
            simp [p0, (hlam_proj (f u1).1 (f v1).1).1, hne_f]
          have hl0_2 : lam p0 (f u2).1 (f v2).1 = some (toL (split (proj (f u1).1) (proj (f v1).1) hne_f)).1 := by
            simp [p0, (hlam_proj (f u2).1 (f v2).1).1, hne_f', hs_eq]
          have hl1_1 : lam p1 (f u1).1 (f v1).1 = some (toL (split (proj (f u1).1) (proj (f v1).1) hne_f)).2 := by
            simp [p1, (hlam_proj (f u1).1 (f v1).1).2, hne_f]
          have hl1_2 : lam p1 (f u2).1 (f v2).1 = some (toL (split (proj (f u1).1) (proj (f v1).1) hne_f)).2 := by
            simp [p1, (hlam_proj (f u2).1 (f v2).1).2, hne_f', hs_eq]
          have ha_eq : a1 = a2 := le_antisymm
            ((hℓ_eq_of_loc {u1, v1, u2, v2} (hS4 u1 v1 u2 v2) f hfC p0 p0 u1 v1 u2 v2 (by simp) (by simp) (by simp) (by simp) _ _ _ _ ha1 ha2 hl0_1 hl0_2).mpr le_rfl)
            ((hℓ_eq_of_loc {u1, v1, u2, v2} (hS4 u1 v1 u2 v2) f hfC p0 p0 u2 v2 u1 v1 (by simp) (by simp) (by simp) (by simp) _ _ _ _ ha2 ha1 hl0_2 hl0_1).mpr le_rfl)
          have hb_eq : b1 = b2 := le_antisymm
            ((hℓ_eq_of_loc {u1, v1, u2, v2} (hS4 u1 v1 u2 v2) f hfC p1 p1 u1 v1 u2 v2 (by simp) (by simp) (by simp) (by simp) _ _ _ _ hb1 hb2 hl1_1 hl1_2).mpr le_rfl)
            ((hℓ_eq_of_loc {u1, v1, u2, v2} (hS4 u1 v1 u2 v2) f hfC p1 p1 u2 v2 u1 v1 (by simp) (by simp) (by simp) (by simp) _ _ _ _ hb2 hb1 hl1_2 hl1_1).mpr le_rfl)
          simp [ha1, hb1, ha2, hb2, ha_eq, hb_eq])
    -- Helper linking δ with f's split on any 3-element set
    have hδ_f : ∀ (u v w : Fin k),
        ∃ f : Fin k → MDom,
          (∀ x ∈ ({u, v, w} : Finset _), ∀ y ∈ ({u, v, w} : Finset _),
            ℓ p0 x y = none ↔ proj (f x).1 = proj (f y).1) ∧
          (∀ x ∈ ({u, v, w} : Finset _), ∀ y ∈ ({u, v, w} : Finset _),
            ∀ (hne : proj (f x).1 ≠ proj (f y).1),
            ∀ x' ∈ ({u, v, w} : Finset _), ∀ y' ∈ ({u, v, w} : Finset _),
            ∀ (hne' : proj (f x').1 ≠ proj (f y').1),
              δ (Quotient.mk eqv x) (Quotient.mk eqv y) ≤ δ (Quotient.mk eqv x') (Quotient.mk eqv y') ↔
              split (proj (f x).1) (proj (f y).1) hne ≤ split (proj (f x').1) (proj (f y').1) hne') := by
      intro u v w
      obtain ⟨f, _, hfC, _, _⟩ := hC_loc {u, v, w} (hS3 u v w)
      have heq_f : ∀ x ∈ ({u, v, w} : Finset _), ∀ y ∈ ({u, v, w} : Finset _),
          ℓ p0 x y = none ↔ proj (f x).1 = proj (f y).1 := by
        intro x hx y hy
        have hl := (hlam_proj (f x).1 (f y).1).1
        have hc := hfC p0 p0 x y x y hx hy hx hy
        constructor
        · intro hn; by_contra hne
          rcases (hℓ_C p0 p0 x y x y).mp (hc.mpr
            ⟨(toL (split (proj (f x).1) (proj (f y).1) hne)).1,
             (toL (split (proj (f x).1) (proj (f y).1) hne)).1,
             by dsimp only [p0]; rw [hl, dif_pos hne],
             by dsimp only [p0]; rw [hl, dif_pos hne], le_rfl⟩) with ⟨a, _, ha, _, _⟩
          rw [hn] at ha; simp at ha
        · intro heq; by_contra hne
          rcases Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hne) with ⟨a, ha⟩
          rcases hc.mp ((hℓ_C p0 p0 x y x y).mpr ⟨a, a, ha, ha, le_rfl⟩) with ⟨b, _, hb, _, _⟩
          simp [p0, hl, heq] at hb
      refine ⟨f, heq_f, ?_⟩
      intro x hx y hy hne x' hx' y' hy' hne'
      have hnx : ℓ p0 x y ≠ none := mt (heq_f x hx y hy).mp hne
      have hnx' : ℓ p0 x' y' ≠ none := mt (heq_f x' hx' y' hy').mp hne'
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hnx)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((h01 x y).mp (by simp [ha]))
      obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp hnx')
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ((h01 x' y').mp (by simp [ha']))
      have hl0_1 : lam p0 (f x).1 (f y).1 = some (toL (split (proj (f x).1) (proj (f y).1) hne)).1 := by
        simp [p0, (hlam_proj (f x).1 (f y).1).1, hne]
      have hl1_1 : lam p1 (f x).1 (f y).1 = some (toL (split (proj (f x).1) (proj (f y).1) hne)).2 := by
        simp [p1, (hlam_proj (f x).1 (f y).1).2, hne]
      have hl0_2 : lam p0 (f x').1 (f y').1 = some (toL (split (proj (f x').1) (proj (f y').1) hne')).1 := by
        simp [p0, (hlam_proj (f x').1 (f y').1).1, hne']
      have hl1_2 : lam p1 (f x').1 (f y').1 = some (toL (split (proj (f x').1) (proj (f y').1) hne')).2 := by
        simp [p1, (hlam_proj (f x').1 (f y').1).2, hne']
      have he1 := hℓ_eq_of_loc {u, v, w} (hS3 u v w) f hfC p0 p0 x y x' y' hx hy hx' hy' _ _ _ _ ha ha' hl0_1 hl0_2
      have he2 := hℓ_eq_of_loc {u, v, w} (hS3 u v w) f hfC p0 p0 x' y' x y hx' hy' hx hy _ _ _ _ ha' ha hl0_2 hl0_1
      have he3 := hℓ_eq_of_loc {u, v, w} (hS3 u v w) f hfC p1 p1 x y x' y' hx hy hx' hy' _ _ _ _ hb hb' hl1_1 hl1_2
      have he4 := hℓ_eq_of_loc {u, v, w} (hS3 u v w) f hfC p1 p1 x' y' x y hx' hy' hx hy _ _ _ _ hb' hb hl1_2 hl1_1
      have hδ1 : δ (Quotient.mk eqv x) (Quotient.mk eqv y) = mkα (a, b) := by
        simp only [δ, Quotient.lift₂_mk, ha, hb]
      have hδ2 : δ (Quotient.mk eqv x') (Quotient.mk eqv y') = mkα (a', b') := by
        simp only [δ, Quotient.lift₂_mk, ha', hb']
      rw [hδ1, hδ2]
      have hrhs : split (proj (f x).1) (proj (f y).1) hne ≤ split (proj (f x').1) (proj (f y').1) hne' ↔
          mkα (toL (split (proj (f x).1) (proj (f y).1) hne)) ≤ mkα (toL (split (proj (f x').1) (proj (f y').1) hne')) := by
        rw [hto_mk, hto_mk]
      rw [hmk_le, hrhs, hmk_le]
      simp only [lt_iff_le_not_ge, he1, he2, he3, he4]
      have h_eq : a = a' ↔ (toL (split (proj (f x).1) (proj (f y).1) hne)).1 =
          (toL (split (proj (f x').1) (proj (f y').1) hne')).1 := by
        simp [le_antisymm_iff, he1, he2]
      rw [h_eq]
    -- Apply realize_ultrametric!
    obtain ⟨xQ, hxQ⟩ := realize_ultrametric δ
      (Quotient.ind₂ fun u v => by
        obtain ⟨f, heq_f, hcmp⟩ := hδ_f u v u
        by_cases h : ℓ p0 u v = none
        · have h' : ℓ p0 v u = none := eqv.symm h
          simp [δ, h, h']
        · have hne : proj (f u).1 ≠ proj (f v).1 := mt (heq_f u (by simp) v (by simp)).mpr h
          have h1 := (hcmp u (by simp) v (by simp) hne v (by simp) u (by simp) hne.symm).mpr (split_comm _ _ hne).le
          have h2 := (hcmp v (by simp) u (by simp) hne.symm u (by simp) v (by simp) hne).mpr (split_comm _ _ hne.symm).le
          exact le_antisymm h1 h2)
      (Quotient.ind fun u => Quotient.ind fun v => Quotient.ind fun w => fun huv hvw huw => by
        obtain ⟨f, heq_f, hcmp⟩ := hδ_f u v w
        have h1 : proj (f u).1 ≠ proj (f v).1 := mt (heq_f u (by simp) v (by simp)).mpr (fun h => huv (Quotient.sound h))
        have h2 : proj (f v).1 ≠ proj (f w).1 := mt (heq_f v (by simp) w (by simp)).mpr (fun h => hvw (Quotient.sound h))
        have h3 : proj (f u).1 ≠ proj (f w).1 := mt (heq_f u (by simp) w (by simp)).mpr (fun h => huw (Quotient.sound h))
        have hu := split_ultrametric h1 h2 h3
        rcases min_cases (split (proj (f u).1) (proj (f v).1) h1) (split (proj (f v).1) (proj (f w).1) h2) with ⟨hm, _⟩ | ⟨hm, _⟩
        · exact (min_le_left _ _).trans ((hcmp u (by simp) v (by simp) h1 u (by simp) w (by simp) h3).mpr (hm ▸ hu))
        · exact (min_le_right _ _).trans ((hcmp v (by simp) w (by simp) h2 u (by simp) w (by simp) h3).mpr (hm ▸ hu)))
      (Quotient.ind fun u => Quotient.ind fun v => Quotient.ind fun w => fun huv hvw huw ⟨e1, e2⟩ => by
        obtain ⟨f, heq_f, hcmp⟩ := hδ_f u v w
        have h1 : proj (f u).1 ≠ proj (f v).1 := mt (heq_f u (by simp) v (by simp)).mpr (fun h => huv (Quotient.sound h))
        have h2 : proj (f v).1 ≠ proj (f w).1 := mt (heq_f v (by simp) w (by simp)).mpr (fun h => hvw (Quotient.sound h))
        have h3 : proj (f u).1 ≠ proj (f w).1 := mt (heq_f u (by simp) w (by simp)).mpr (fun h => huw (Quotient.sound h))
        have s1 : split (proj (f u).1) (proj (f v).1) h1 = split (proj (f v).1) (proj (f w).1) h2 :=
          le_antisymm ((hcmp _ (by simp) _ (by simp) h1 _ (by simp) _ (by simp) h2).mp e1.le)
                      ((hcmp _ (by simp) _ (by simp) h2 _ (by simp) _ (by simp) h1).mp e1.symm.le)
        have s2 : split (proj (f v).1) (proj (f w).1) h2 = split (proj (f u).1) (proj (f w).1) h3 :=
          le_antisymm ((hcmp _ (by simp) _ (by simp) h2 _ (by simp) _ (by simp) h3).mp e2.le)
                      ((hcmp _ (by simp) _ (by simp) h3 _ (by simp) _ (by simp) h2).mp e2.symm.le)
        exact split_no_triple_eq h1 h2 h3 ⟨s1, s2⟩)
    refine ⟨fun u => xQ (Quotient.mk eqv u), ?_⟩
    intro u v
    by_cases h : ℓ p0 u v = none
    · have hq : Quotient.mk eqv u = Quotient.mk eqv v := Quotient.sound h
      have h1 : ℓ p1 u v = none := by
        by_contra hn; exact Option.not_isSome_iff_eq_none.mpr h ((h01 u v).mpr (Option.ne_none_iff_isSome.mp hn))
      simp [p0, p1, h, h1, hq]
    · have hq : Quotient.mk eqv u ≠ Quotient.mk eqv v := fun he => h (Quotient.exact he)
      obtain ⟨hne, hsp⟩ := hxQ (Quotient.mk eqv u) (Quotient.mk eqv v) hq
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Option.ne_none_iff_isSome.mp h)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((h01 u v).mp (by simp [ha]))
      have hsp' : toL (split (xQ (Quotient.mk eqv u)) (xQ (Quotient.mk eqv v)) hne) = (a, b) := by
        rw [hsp]; simp [δ, ha, hb, hmk_to]
      simp [p0, p1, hne, ha, hb, hsp']
  obtain ⟨x1, hx1⟩ := hrealize 0 DRed DRed.mk DRed.toD (fun _ => rfl) (fun ⟨_⟩ => rfl) (fun _ _ => Iff.rfl) Prod.fst
    (fun w w' => ⟨rfl, rfl⟩)
  obtain ⟨x2, hx2⟩ := hrealize 1 DBlue DBlue.mk DBlue.toD (fun _ => rfl) (fun ⟨_⟩ => rfl) (fun _ _ => Iff.rfl) Prod.snd
    (fun w w' => ⟨rfl, rfl⟩)
  let f : Fin k → MDom := fun u => ((x1 u, x2 u), ε u)
  have hlam_f : ∀ p : Fin 4, ∀ u v : Fin k, lam p (f u).1 (f v).1 = ℓ p u v := by
    intro p u v
    fin_cases p
    · exact ((hx1 u v).1).symm
    · exact ((hx1 u v).2).symm
    · exact ((hx2 u v).1).symm
    · exact ((hx2 u v).2).symm
  refine ⟨f, ?_, ?_⟩
  · -- Injectivity of f
    intro u v hfv
    by_contra hne
    obtain ⟨g, hginj, hgC, _, hgE⟩ := hC_loc {u, v} (hS2 u v)
    have h1 : x1 u = x1 v := congrArg (fun z : MDom => z.1.1) hfv
    have h2 : x2 u = x2 v := congrArg (fun z : MDom => z.1.2) hfv
    have h3 : ε u = ε v := congrArg Prod.snd hfv
    have hl0 : ℓ 0 u v = none := by rw [← hlam_f 0 u v]; simp [lam, f, h1]
    have hl2 : ℓ 2 u v = none := by rw [← hlam_f 2 u v]; simp [lam, f, h2]
    have hg1 : (g u).1.1 = (g v).1.1 := by
      by_contra hne1
      rcases (hℓ_C 0 0 u v u v).mp ((hgC 0 0 u v u v (by simp) (by simp) (by simp) (by simp)).mpr
        ⟨(split (g u).1.1 (g v).1.1 hne1).toD.1, (split (g u).1.1 (g v).1.1 hne1).toD.1,
         by dsimp only [lam]; rw [dif_pos hne1], by dsimp only [lam]; rw [dif_pos hne1], le_rfl⟩) with ⟨a, _, ha, _, _⟩
      rw [hl0] at ha; simp at ha
    have hg2 : (g u).1.2 = (g v).1.2 := by
      by_contra hne2
      rcases (hℓ_C 2 2 u v u v).mp ((hgC 2 2 u v u v (by simp) (by simp) (by simp) (by simp)).mpr
        ⟨(split (g u).1.2 (g v).1.2 hne2).toD.1, (split (g u).1.2 (g v).1.2 hne2).toD.1,
         by dsimp only [lam]; rw [dif_pos hne2], by dsimp only [lam]; rw [dif_pos hne2], le_rfl⟩) with ⟨a, _, ha, _, _⟩
      rw [hl2] at ha; simp at ha
    have hg3 : (g u).2 = (g v).2 := (hgE u v (by simp) (by simp)).mp ((hε_iff u v).mpr h3)
    exact hginj u (by simp) v (by simp) hne (Prod.ext (Prod.ext hg1 hg2) hg3)
  · -- Preserves all 25 relations
    intro i t
    by_cases hi : i.val < 16
    · have hpq : ∃ (p q : Fin 4), i = idxC p q :=
        ⟨⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩, Fin.ext (by dsimp [idxC]; omega)⟩
      rcases hpq with ⟨p, q, hpq_eq⟩
      revert t hi; rw [hpq_eq]; intro t hi
      have hteq : t = mk4 (arM (idxC p q))
          (t ⟨0, by simp [arM, hi]⟩) (t ⟨1, by simp [arM, hi]⟩)
          (t ⟨2, by simp [arM, hi]⟩) (t ⟨3, by simp [arM, hi]⟩) := by
        funext j; dsimp only [mk4]
        have hj : j.val < 4 := by have := j.isLt; simp [arM, hi] at this; exact this
        match j with
        | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
      rw [hteq, comp_mk4]
      change AC p q _ _ _ _ ↔ _
      rw [hℓ_C, MBase_C]
      simp [hlam_f]
    · by_cases hi2 : i.val < 24
      · have hpi : ∃ (p : Fin 4) (isTop : Bool), i = idxD p isTop :=
          ⟨⟨(i.val - 16) / 2, by omega⟩, decide ((i.val - 16) % 2 = 1),
           Fin.ext (by dsimp [idxD]; by_cases h : (i.val - 16) % 2 = 1 <;> simp [h, Bool.toNat] <;> omega)⟩
        rcases hpi with ⟨p, isTop, hpi_eq⟩
        revert t hi hi2; rw [hpi_eq]; intro t hi hi2
        have hteq : t = mk2 (arM (idxD p isTop))
            (t ⟨0, by simp [arM, hi]⟩) (t ⟨1, by simp [arM, hi]⟩) := by
          funext j; dsimp only [mk2]
          have hj : j.val < 2 := by have := j.isLt; simp [arM, hi] at this; omega
          match j with
          | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        rw [hteq, comp_mk2]
        change AD p isTop _ _ ↔ _
        rw [hℓ_D, MBase_D, hlam_f]
      · have hi24 : i = idxE := Fin.ext (by dsimp [idxE]; have := i.isLt; omega)
        revert t hi hi2; rw [hi24]; intro t hi hi2
        have hteq : t = mk2 (arM idxE) (t ⟨0, by simp [arM, hi]⟩) (t ⟨1, by simp [arM, hi]⟩) := by
          funext j; dsimp only [mk2]
          have hj : j.val < 2 := by have := j.isLt; simp [arM, hi] at this; omega
          match j with
          | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        rw [hteq, comp_mk2]
        change AE _ _ ↔ _
        rw [hε_iff, MBase_E]

private lemma finitelyBounded_MBase :
    ∃ (r : ℕ) (sz : Fin r → ℕ) (F : ∀ j : Fin r, Str 25 arM (Fin (sz j))),
      ∀ (k : ℕ) (A : Str 25 arM (Fin k)),
        (∃ f : Fin k → MDom, IsEmb A MBase f) ↔ ∀ j, ¬ ∃ f : Fin (sz j) → Fin k, IsEmb (F j) A f := by
  let AllSmall := Σ d : Fin 7, Str 25 arM (Fin d.val)
  let Forb := {x : AllSmall // ¬ ∃ f : Fin x.1.val → MDom, IsEmb x.2 MBase f}
  haveI : Fintype Forb := Fintype.ofFinite Forb
  let r := Fintype.card Forb
  let ef : Fin r ≃ Forb := (Fintype.equivFin Forb).symm
  let sz : Fin r → ℕ := fun j => (ef j).1.1.val
  let F : ∀ j : Fin r, Str 25 arM (Fin (sz j)) := fun j => (ef j).1.2
  refine ⟨r, sz, F, ?_⟩
  intro k A
  constructor
  · rintro ⟨f, hf⟩ j ⟨g, hg⟩
    apply (ef j).2
    refine ⟨f ∘ g, hf.1.comp hg.1, ?_⟩
    intro i t
    exact (hg.2 i t).trans (hf.2 i (g ∘ t))
  · intro hno
    apply embed_of_local_six A
    intro S hS
    have hcard : S.card < 7 := by omega
    let es : Fin S.card ≃ {u : Fin k // u ∈ S} := Fintype.equivOfCardEq (by simp)
    let subA : Str 25 arM (Fin S.card) := fun i t => (fun j => (es (t j)).1) ∈ A i
    have h_emb : ∃ f : Fin S.card → MDom, IsEmb subA MBase f := by
      by_contra hnot
      let x : Forb := ⟨⟨⟨S.card, hcard⟩, subA⟩, hnot⟩
      let j : Fin r := ef.symm x
      have hx : ef j = x := ef.apply_symm_apply x
      apply hno j
      have hgen : ∀ (y : Forb), y = x → ∃ f : Fin y.1.1.val → Fin k, IsEmb y.1.2 A f := by
        rintro _ rfl
        refine ⟨fun a => (es a).1, fun a b hab => es.injective (Subtype.ext hab), fun i t => Iff.rfl⟩
      exact hgen (ef j) hx
    obtain ⟨f0, hf0⟩ := h_emb
    let default : MDom := ((∅, ∅), false)
    let f : Fin k → MDom := fun u =>
      if hu : u ∈ S then f0 (es.symm ⟨u, hu⟩) else default
    refine ⟨f, ?_, ?_⟩
    · intro u hu v hv hfv
      simp only [f, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv, ↓reduceDIte] at hfv
      have := congrArg (fun x => (es x).1) (hf0.1 hfv)
      simpa using this
    · intro i t ht
      let t0 : Fin (arM i) → Fin S.card := fun j => es.symm ⟨t j, ht j⟩
      have h1 : t ∈ A i ↔ t0 ∈ subA i := by
        change t ∈ A i ↔ (fun j => (es (es.symm ⟨t j, ht j⟩)).1) ∈ A i
        simp only [Equiv.apply_symm_apply]
      have h2 : f ∘ t = f0 ∘ t0 := by
        funext j; simp [f, t0, ht j]
      rw [h1, h2]
      exact hf0.2 i t0

/-! ### Part 7: Transport from `MDom` to `ℕ` and refute Thomas' conjecture -/

private lemma MDom_equiv_nat : Nonempty (MDom ≃ ℕ) := by
  haveI : Infinite MDom := Infinite.of_injective (fun n : ℕ => (({DRed.mk (ofQ n, ⊥)}, ∅), false)) (by
    intro a b h
    have h1 : ({DRed.mk (ofQ a, ⊥)} : Finset DRed) = {DRed.mk (ofQ b, ⊥)} :=
      congrArg (fun z : MDom => z.1.1) h
    have h2 : DRed.mk (ofQ a, ⊥) = DRed.mk (ofQ b, ⊥) := Finset.singleton_injective h1
    have h3 : ofQ (a : ℚ) = ofQ (b : ℚ) := congrArg (fun x : DRed => x.toD.1) h2
    exact_mod_cast ofQ_inj h3)
  haveI : Countable L := inferInstance
  haveI : Countable DRed := Function.Injective.countable dRed_inj
  haveI : Countable DBlue := Function.Injective.countable dBlue_inj
  haveI : Countable MDom := inferInstance
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat MDom
  exact Function.Embedding.antisymm ⟨g, hg⟩ (Infinite.natEmbedding MDom)

private def conjPerm {α β : Type} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toFun σ := e.symm.trans (σ.trans e)
  invFun τ := e.trans (τ.trans e.symm)
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' σ τ := by ext x; simp [Equiv.Perm.mul_apply]

private theorem disproof_aux : ¬ (∀ (m : ℕ) (ar : Fin m → ℕ) (M : Str m ar ℕ), Homogeneous M → FinitelyBounded M →
    {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧ ∀ σ, IsAut M σ → σ ∈ H}.Finite) := by
  intro hmain
  obtain ⟨e⟩ := MDom_equiv_nat
  let MNat : Str 25 arM ℕ := fun i t => (e.symm ∘ t) ∈ MBase i
  have hEmb_iff : ∀ {α : Type} (A : Str 25 arM α) (f : α → MDom),
      IsEmb A MBase f ↔ IsEmb A MNat (e ∘ f) := by
    intro α A f
    constructor
    · rintro ⟨hi, hp⟩
      refine ⟨e.injective.comp hi, fun i t => ?_⟩
      change t ∈ A i ↔ (e.symm ∘ (e ∘ f ∘ t)) ∈ MBase i
      have hcomp : e.symm ∘ (e ∘ f ∘ t) = f ∘ t := by funext j; simp
      rw [hcomp]; exact hp i t
    · rintro ⟨hi, hp⟩
      refine ⟨fun a b hab => hi (by simp [hab]), fun i t => ?_⟩
      have h := hp i t
      change t ∈ A i ↔ (e.symm ∘ (e ∘ f ∘ t)) ∈ MBase i at h
      have hcomp : e.symm ∘ (e ∘ f ∘ t) = f ∘ t := by funext j; simp
      rw [hcomp] at h; exact h
  have hHom : Homogeneous MNat := by
    intro A f hinj hpres
    let A0 : Finset MDom := A.image e.symm
    let f0 : MDom → MDom := fun z => e.symm (f (e z))
    have hinj0 : Set.InjOn f0 A0 := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      simp only [f0, Equiv.apply_symm_apply] at hxy
      exact congrArg e.symm (hinj ha hb (e.symm.injective hxy))
    have hpres0 : ∀ i (t : Fin (arM i) → MDom), (∀ j, t j ∈ A0) → (t ∈ MBase i ↔ f0 ∘ t ∈ MBase i) := by
      intro i t ht
      have h1 : ∀ j, e (t j) ∈ A := by
        intro j; rcases Finset.mem_image.mp (ht j) with ⟨a, ha, he⟩
        rw [← he, Equiv.apply_symm_apply]; exact ha
      have h := hpres i (e ∘ t) h1
      change (e.symm ∘ (e ∘ t)) ∈ MBase i ↔ (e.symm ∘ (f ∘ (e ∘ t))) ∈ MBase i at h
      have hc1 : e.symm ∘ (e ∘ t) = t := by funext j; simp
      rw [hc1] at h; exact h
    obtain ⟨σ0, hσ0_aut, hσ0_eq⟩ := homogeneous_MBase A0 f0 hinj0 hpres0
    refine ⟨conjPerm e σ0, ?_, ?_⟩
    · refine ⟨(conjPerm e σ0).injective, fun i t => ?_⟩
      change (e.symm ∘ t) ∈ MBase i ↔ (e.symm ∘ (conjPerm e σ0 ∘ t)) ∈ MBase i
      have hc : e.symm ∘ (conjPerm e σ0 ∘ t) = σ0 ∘ (e.symm ∘ t) := by funext j; simp [conjPerm]
      rw [hc]; exact hσ0_aut.2 i (e.symm ∘ t)
    · intro a ha
      have h := hσ0_eq (e.symm a) (Finset.mem_image_of_mem _ ha)
      simp [conjPerm, f0, h]
  have hFB : FinitelyBounded MNat := by
    obtain ⟨r, sz, F, hF⟩ := finitelyBounded_MBase
    refine ⟨r, sz, F, fun k A => ?_⟩
    rw [← hF k A]
    constructor
    · rintro ⟨f, hf⟩; exact ⟨e.symm ∘ f, (hEmb_iff A (e.symm ∘ f)).mpr (by
        have hc : e ∘ (e.symm ∘ f) = f := by funext j; simp
        rwa [hc])⟩
    · rintro ⟨f, hf⟩; exact ⟨e ∘ f, (hEmb_iff A f).mp hf⟩
  have hfin := hmain 25 arM MNat hHom hFB
  let embH : ℕ → Subgroup (Equiv.Perm ℕ) := fun n => (stabQ (n + 1)).map (conjPerm e).toMonoidHom
  have hsub : Set.range embH ⊆ {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧ ∀ σ, IsAut MNat σ → σ ∈ H} := by
    rintro _ ⟨n, rfl⟩
    refine ⟨?_, ?_⟩
    · intro σ hloc
      refine ⟨(conjPerm e).symm σ, stabQ_closed (n + 1) ((conjPerm e).symm σ) (fun A0 => ?_),
        (conjPerm e).apply_symm_apply σ⟩
      obtain ⟨h, hh, heq⟩ := hloc (A0.image e)
      rcases hh with ⟨h0, hh0, rfl⟩
      refine ⟨h0, hh0, fun a ha => ?_⟩
      have := heq (e a) (Finset.mem_image_of_mem _ ha)
      have := congrArg e.symm this
      simpa [conjPerm] using this
    · intro σ hσ
      refine ⟨(conjPerm e).symm σ, ?_, (conjPerm e).apply_symm_apply σ⟩
      have h0 : IsEmb MBase MBase ((conjPerm e).symm σ) := by
        refine ⟨((conjPerm e).symm σ).injective, fun i t => ?_⟩
        have h := hσ.2 i (e ∘ t)
        change (e.symm ∘ (e ∘ t)) ∈ MBase i ↔ (e.symm ∘ (σ ∘ (e ∘ t))) ∈ MBase i at h
        have hc1 : e.symm ∘ (e ∘ t) = t := by funext j; simp
        have hc2 : e.symm ∘ (σ ∘ (e ∘ t)) = ((conjPerm e).symm σ) ∘ t := by funext j; simp [conjPerm]
        rw [hc1, hc2] at h; exact h
      exact aut_preserves_Q ((conjPerm e).symm σ) h0 (n + 1) (Nat.succ_pos n)
  have hinjH : Function.Injective embH := by
    intro n m hnm
    apply stabQ_inj
    ext σ
    have hmem := SetLike.ext_iff.mp hnm (conjPerm e σ)
    constructor
    · intro hs
      rcases hmem.mp ⟨σ, hs, rfl⟩ with ⟨τ, hτ, heq⟩
      exact (conjPerm e).injective heq ▸ hτ
    · intro hs
      rcases hmem.mpr ⟨σ, hs, rfl⟩ with ⟨τ, hτ, heq⟩
      exact (conjPerm e).injective heq ▸ hτ
  exact (Set.infinite_range_of_injective hinjH).not_finite (hfin.subset hsub)

end

end Disproof

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_reduct.main) := by
  exact OMA.disproof_aux
