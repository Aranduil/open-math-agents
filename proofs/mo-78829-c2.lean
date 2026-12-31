import OMAStatements.S_mo_78829_c2
import Mathlib

namespace P78829

open OMA.S_mo_78829_c2 Finset

/-- common out-neighbours -/
def C {n : ℕ} (R : Finset (Fin n × Fin n)) (A : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun y => ∀ x ∈ A, (x, y) ∈ R)

lemma mem_C {n : ℕ} {R : Finset (Fin n × Fin n)} {A : Finset (Fin n)} {y : Fin n} :
    y ∈ C R A ↔ ∀ x ∈ A, (x, y) ∈ R := by simp [C]

lemma C_ne {n k : ℕ} (hn : 1 ≤ n) {R : Finset (Fin n × Fin n)} (h : HasS k R)
    (A : Finset (Fin n)) (hA : A.card ≤ k) : (C R A).Nonempty := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e := A.equivFin
  obtain ⟨y, hy⟩ := h (fun i => if hi : i.1 < A.card then (e.symm ⟨i.1, hi⟩ : Fin n)
    else Classical.arbitrary _)
  refine ⟨y, mem_C.2 fun x hx => ?_⟩
  have := hy ⟨(e ⟨x, hx⟩).1, lt_of_lt_of_le (e ⟨x, hx⟩).2 hA⟩
  simpa using this

lemma C_big {n k : ℕ} (hn : 1 ≤ n) {R : Finset (Fin n × Fin n)} (ha : Asymm R) (h : HasS k R)
    (A : Finset (Fin n)) (hA : A.card + 1 ≤ k) : k + 1 ≤ (C R A).card := by
  classical
  by_contra hc
  obtain ⟨y, hy⟩ := C_ne hn h (C R A) (by omega)
  obtain ⟨z, hz⟩ := C_ne hn h (insert y A) ((card_insert_le _ _).trans hA)
  rw [mem_C] at hy hz
  have h1 := hz y (mem_insert_self _ _)
  exact ha _ _ h1 (hy z (mem_C.2 fun x hx => hz x (mem_insert_of_mem hx)))

lemma two_card {n : ℕ} {R : Finset (Fin n × Fin n)} (ha : Asymm R) (V : Finset (Fin n)) :
    2 * (∑ v ∈ V, (V.filter (fun y => (v, y) ∈ R)).card) + V.card ≤ V.card * V.card := by
  classical
  have h1 : ∑ v ∈ V, (V.filter (fun y => (v, y) ∈ R)).card
      = ((V ×ˢ V).filter (fun p => (p.1, p.2) ∈ R)).card := by
    simp only [card_filter, sum_product]
  have h2 : ∑ v ∈ V, (V.filter (fun y => (v, y) ∈ R)).card
      = ((V ×ˢ V).filter (fun p => (p.2, p.1) ∈ R)).card := by
    simp only [card_filter, sum_product_right]
  have h3 : V.card = ((V ×ˢ V).filter (fun p => p.1 = p.2)).card := by
    simp only [card_filter, sum_product]
    simp
  have d1 : Disjoint ((V ×ˢ V).filter (fun p => (p.1, p.2) ∈ R))
      ((V ×ˢ V).filter (fun p => (p.2, p.1) ∈ R)) := by
    rw [disjoint_filter]
    intro p _ h h'
    exact ha _ _ h h'
  have d2 : Disjoint ((V ×ˢ V).filter (fun p => (p.1, p.2) ∈ R) ∪
      (V ×ˢ V).filter (fun p => (p.2, p.1) ∈ R)) ((V ×ˢ V).filter (fun p => p.1 = p.2)) := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h h'
    simp only [mem_union, mem_filter] at h h'
    obtain ⟨_, rfl⟩ := h'
    rcases h with h | h <;> exact ha _ _ h.2 h.2
  have h4 : ((((V ×ˢ V).filter (fun p => (p.1, p.2) ∈ R)) ∪
      (V ×ˢ V).filter (fun p => (p.2, p.1) ∈ R)) ∪ ((V ×ˢ V).filter (fun p => p.1 = p.2))).card
      ≤ (V ×ˢ V).card := by
    apply card_le_card
    intro p hp
    simp only [mem_union, mem_filter] at hp
    tauto
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, ← h1, ← h2, ← h3, card_product] at h4
  omega

lemma half {n b : ℕ} {R : Finset (Fin n × Fin n)} (ha : Asymm R) (V : Finset (Fin n))
    (hV : V.Nonempty) (hb : ∀ v ∈ V, b ≤ (V.filter (fun y => (v, y) ∈ R)).card) :
    2 * b + 1 ≤ V.card := by
  have h1 := two_card ha V
  have h2 : V.card * b ≤ ∑ v ∈ V, (V.filter (fun y => (v, y) ∈ R)).card := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hb
  have h3 : 0 < V.card := card_pos.2 hV
  refine Nat.le_of_mul_le_mul_left (?_ : V.card * (2 * b + 1) ≤ _) h3
  nlinarith

lemma C_insert {n : ℕ} (R : Finset (Fin n × Fin n)) (A : Finset (Fin n)) (v : Fin n) :
    (C R A).filter (fun y => (v, y) ∈ R) = C R (insert v A) := by
  ext y; simp [mem_C, and_comm]

lemma szek {n k : ℕ} (hn : 1 ≤ n) {R : Finset (Fin n × Fin n)} (ha : Asymm R) (h : HasS k R)
    (j : ℕ) : ∀ A : Finset (Fin n), A.card + (j + 1) ≤ k →
      (k + 2) * 2 ^ j ≤ (C R A).card + 1 := by
  induction j with
  | zero => intro A hA; have := C_big hn ha h A (by omega); omega
  | succ j ih =>
    intro A hA
    have h1 : ∀ v ∈ C R A, (k + 2) * 2 ^ j - 1 ≤ ((C R A).filter (fun y => (v, y) ∈ R)).card := by
      intro v _
      rw [C_insert]
      have := ih (insert v A) (by have := card_insert_le v A; omega)
      omega
    have h2 := half ha _ (C_ne hn h A (by omega)) h1
    have h3 : 0 < (k + 2) * 2 ^ j := by positivity
    have h4 : (k + 2) * 2 ^ (j + 1) = 2 * ((k + 2) * 2 ^ j) := by ring
    omega

lemma C_single {n : ℕ} (R : Finset (Fin n × Fin n)) (x : Fin n) :
    C R {x} = univ.filter (fun y => (x, y) ∈ R) := by simp [C]

lemma card_eq_sum {n : ℕ} (R : Finset (Fin n × Fin n)) :
    R.card = ∑ x : Fin n, (univ.filter (fun y => (x, y) ∈ R)).card := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type' (fun x y => if (x, y) ∈ R then 1 else 0)]
  simp

lemma lower_n {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {R : Finset (Fin n × Fin n)} (ha : Asymm R)
    (h : HasS k R) : (k + 2) * 2 ^ k ≤ 2 * (n + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := szek hn ha h j ∅ (by simp)
  have h2 := card_le_univ (C R ∅)
  rw [Fintype.card_fin] at h2
  have h4 : (j + 1 + 2) * 2 ^ (j + 1) = 2 * ((j + 1 + 2) * 2 ^ j) := by ring
  omega

lemma outdeg {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {R : Finset (Fin n × Fin n)} (ha : Asymm R)
    (h : HasS k R) (x : Fin n) :
    1 ≤ (univ.filter (fun y => (x, y) ∈ R)).card ∧
    (k + 2) * 2 ^ k ≤ 4 * ((univ.filter (fun y => (x, y) ∈ R)).card + 1) := by
  rw [← C_single]
  have h1 := card_pos.2 (C_ne hn h {x} (by simpa using hk))
  refine ⟨h1, ?_⟩
  obtain rfl | ⟨j, rfl⟩ : k = 1 ∨ ∃ j, k = j + 2 := by
    rcases Nat.lt_or_ge k 2 with h | h
    · left; omega
    · right; exact ⟨k - 2, by omega⟩
  · omega
  · have := szek hn ha h j {x} (by simp; omega)
    have h4 : (j + 2 + 2) * 2 ^ (j + 2) = 4 * ((j + 2 + 2) * 2 ^ j) := by ring
    omega

lemma lower_card {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {R : Finset (Fin n × Fin n)} (ha : Asymm R)
    (h : HasS k R) : n ≤ R.card ∧ (k + 2) * 2 ^ k * n ≤ 4 * (R.card + n) := by
  have e := card_eq_sum R
  constructor
  · have := card_nsmul_le_sum univ _ 1 (fun x _ => (outdeg hk hn ha h x).1)
    rw [← e] at this; simpa using this
  · have := card_nsmul_le_sum univ _ ((k + 2) * 2 ^ k) (fun x _ => (outdeg hk hn ha h x).2)
    rw [← mul_sum, sum_add_distrib, ← e] at this
    simp only [card_univ, Fintype.card_fin, smul_eq_mul, sum_const, mul_one] at this
    linarith

/-- cloning a vertex of least out-degree -/
lemma clone {m r k : ℕ} (hm : 1 ≤ m) {R : Finset (Fin m × Fin m)} (ha : Asymm R) (h : HasS k R) :
    ∃ R' : Finset (Fin (m + r) × Fin (m + r)), Asymm R' ∧ HasS k R' ∧
      2 * R'.card + (m + r) ≤ m * (m + r) := by
  classical
  have hne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  let d : Fin m → ℕ := fun x => (univ.filter (fun y => (x, y) ∈ R)).card
  obtain ⟨x0, -, hx0⟩ := exists_min_image univ d hne
  let p : Fin (m + r) → Fin m := Fin.addCases id (fun _ => x0)
  have p1 : ∀ a : Fin m, p (Fin.castAdd r a) = a := fun a => by simp [p]
  have p2 : ∀ a : Fin r, p (Fin.natAdd m a) = x0 := fun a => by simp [p]
  let R' : Finset (Fin (m + r) × Fin (m + r)) :=
    univ.filter (fun q => ∃ b : Fin m, q.2 = Fin.castAdd r b ∧ (p q.1, b) ∈ R)
  have hR : ∀ a b, (a, b) ∈ R' ↔ ∃ c : Fin m, b = Fin.castAdd r c ∧ (p a, c) ∈ R := by
    intro a b; simp [R']
  refine ⟨R', ?_, ?_, ?_⟩
  · intro x y h1 h2
    rw [hR] at h1 h2
    obtain ⟨c, rfl, hc⟩ := h1
    obtain ⟨e, rfl, he⟩ := h2
    rw [p1] at hc he
    exact ha _ _ hc he
  · intro x
    obtain ⟨y, hy⟩ := h (fun i => p (x i))
    exact ⟨Fin.castAdd r y, fun i => (hR _ _).2 ⟨y, rfl, hy i⟩⟩
  · have hdeg : ∀ a, (univ.filter (fun y => (a, y) ∈ R')).card = d (p a) := by
      intro a
      have : univ.filter (fun y => (a, y) ∈ R')
          = (univ.filter (fun y => (p a, y) ∈ R)).map (Fin.castAddEmb r) := by
        ext y
        simp only [mem_filter, mem_univ, true_and, hR, mem_map, Fin.castAddEmb_apply]
        constructor
        · rintro ⟨c, rfl, hc⟩; exact ⟨c, hc, rfl⟩
        · rintro ⟨c, hc, rfl⟩; exact ⟨c, rfl, hc⟩
      rw [this, card_map]
    have e1 : R'.card = R.card + r * d x0 := by
      rw [card_eq_sum R']
      simp only [hdeg]
      rw [Fin.sum_univ_add]
      simp only [p1, p2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [card_eq_sum R]
    have e2 : 2 * R.card + m ≤ m * m := by
      have := two_card ha (univ : Finset (Fin m))
      rw [← card_eq_sum R] at this
      simpa using this
    have e3 : m * d x0 ≤ R.card := by
      rw [card_eq_sum R]
      have := card_nsmul_le_sum univ d (d x0) hx0
      simpa using this
    have e4 : 2 * d x0 + 1 ≤ m := by
      refine Nat.le_of_mul_le_mul_left (?_ : m * (2 * d x0 + 1) ≤ _) hm
      nlinarith
    rw [e1]
    nlinarith

lemma f_le {k n : ℕ} {R : Finset (Fin n × Fin n)} (ha : Asymm R) (h : HasS k R) :
    f k n ≤ R.card := Nat.sInf_le ⟨R, ha, h, rfl⟩

lemma f_least {k n : ℕ} (h : (sizes k n).Nonempty) : IsLeast (sizes k n) (f k n) :=
  ⟨Nat.sInf_mem h, fun _ hs => Nat.sInf_le hs⟩

lemma upper {k m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h : (sizes k m).Nonempty) :
    (sizes k n).Nonempty ∧ 2 * f k n + n ≤ m * n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨s, R, ha, hS, -⟩ := h
  obtain ⟨R', ha', hS', hc⟩ := clone (r := r) hm ha hS
  refine ⟨⟨_, R', ha', hS', rfl⟩, ?_⟩
  have := f_le ha' hS'
  omega

lemma f_lower {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (h : (sizes k n).Nonempty) :
    n ≤ f k n ∧ (k + 2) * 2 ^ k * n ≤ 4 * (f k n + n) := by
  obtain ⟨R, ha, hS, hc⟩ := Nat.sInf_mem h
  have := lower_card hk hn ha hS
  rw [hc] at this
  exact this

/-! small examples -/

lemma ex3 : (sizes 1 3).Nonempty := by
  refine ⟨_, univ.filter (fun p : Fin 3 × Fin 3 => p.2 = p.1 + 1), ?_, ?_, rfl⟩
  · unfold Asymm; decide
  · intro x; exact ⟨x 0 + 1, fun i => by rw [Subsingleton.elim i 0]; simp⟩

lemma ex7 : (sizes 2 7).Nonempty := by
  let R : Finset (Fin 7 × Fin 7) :=
    univ.filter (fun p => p.2 - p.1 = 1 ∨ p.2 - p.1 = 2 ∨ p.2 - p.1 = 4)
  refine ⟨_, R, ?_, ?_, rfl⟩
  · simp only [Asymm, R, mem_filter, mem_univ, true_and]
    decide +kernel
  · have : ∀ a b : Fin 7, ∃ y : Fin 7, (y - a = 1 ∨ y - a = 2 ∨ y - a = 4) ∧
        (y - b = 1 ∨ y - b = 2 ∨ y - b = 4) := by decide +kernel
    intro x
    obtain ⟨y, h0, h1⟩ := this (x 0) (x 1)
    refine ⟨y, fun i => ?_⟩
    simp only [R, mem_filter, mem_univ, true_and]
    fin_cases i
    · exact h0
    · exact h1

def Q19 (a : Fin 19) : Bool :=
  a = 1 || a = 4 || a = 5 || a = 6 || a = 7 || a = 9 || a = 11 || a = 16 || a = 17

lemma q19 : ∀ b c : Fin 19, ∃ y : Fin 19, Q19 y = true ∧ Q19 (y - b) = true ∧ Q19 (y - c) = true := by
  decide +kernel

lemma ex19 : (sizes 3 19).Nonempty := by
  let R : Finset (Fin 19 × Fin 19) := univ.filter (fun p => Q19 (p.2 - p.1) = true)
  refine ⟨_, R, ?_, ?_, rfl⟩
  · simp only [Asymm, R, mem_filter, mem_univ, true_and]
    decide +kernel
  · intro x
    obtain ⟨y, h0, h1, h2⟩ := q19 (x 1 - x 0) (x 2 - x 0)
    refine ⟨y + x 0, fun i => ?_⟩
    simp only [R, mem_filter, mem_univ, true_and]
    fin_cases i
    · simpa using h0
    · have e : y + x 0 - x 1 = y - (x 1 - x 0) := by abel
      simpa [e] using h1
    · have e : y + x 0 - x 2 = y - (x 2 - x 0) := by abel
      simpa [e] using h2

lemma distinct {k n : ℕ} (hkn : k ≤ n) (R : Finset (Fin n × Fin n)) :
    HasS k R ↔ ∀ s : Finset (Fin n), s.card = k → ∃ y : Fin n, ∀ x ∈ s, (x, y) ∈ R := by
  classical
  constructor
  · intro h s hs
    obtain ⟨y, hy⟩ := h (fun i => s.equivFin.symm (Fin.cast hs.symm i))
    refine ⟨y, fun x hx => ?_⟩
    simpa using hy (Fin.cast hs (s.equivFin ⟨x, hx⟩))
  · intro h x
    obtain ⟨s, h1, h2⟩ := exists_superset_card_eq (s := univ.image x) (n := k)
      (card_image_le.trans (by simp)) (by simpa using hkn)
    obtain ⟨y, hy⟩ := h s h2
    exact ⟨y, fun i => hy _ (h1 (mem_image_of_mem _ (mem_univ i)))⟩

/-! Erdos's counting argument -/

/-- the tournament coded by `c` -/
def T {m : ℕ} (c : Sym2 (Fin m) → Bool) : Finset (Fin m × Fin m) :=
  univ.filter (fun p => p.1 ≠ p.2 ∧ c s(p.1, p.2) = decide (p.1 < p.2))

lemma T_asymm {m : ℕ} (c : Sym2 (Fin m) → Bool) : Asymm (T c) := by
  intro x y h h'
  simp only [T, mem_filter, mem_univ, true_and] at h h'
  rw [Sym2.eq_swap, h.2, decide_eq_decide] at h'
  have := h.1
  omega

lemma count {E Y S : Type*} [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y]
    [Fintype S] [DecidableEq S] (j : Y × S → E) (hj : Function.Injective j) (w : Y → S → Bool) :
    (univ.filter (fun c : E → Bool => ∀ y, (fun s => c (j (y, s))) ≠ w y)).card *
      (2 ^ Fintype.card S) ^ Fintype.card Y =
    2 ^ Fintype.card E * (2 ^ Fintype.card S - 1) ^ Fintype.card Y := by
  classical
  let e : (Y × S) ⊕ {x // x ∉ Set.range j} ≃ E :=
    (Equiv.sumCongr (Equiv.ofInjective j hj) (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range j))
  have he : ∀ q, e (Sum.inl q) = j q := fun q => by
    simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl]
    rw [Equiv.Set.sumCompl_apply_inl, Equiv.ofInjective_apply]
  let F : (E → Bool) ≃ (Y → S → Bool) × ({x // x ∉ Set.range j} → Bool) :=
    ((Equiv.arrowCongr e (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
      (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))
  have hF : ∀ c y s, (F c).1 y s = c (j (y, s)) := by
    intro c y s; rw [← he]; rfl
  have h1 : (univ.filter (fun c : E → Bool => ∀ y, (fun s => c (j (y, s))) ≠ w y)).card
      = ((Fintype.piFinset (fun y : Y => univ.erase (w y))) ×ˢ
        (univ : Finset ({x // x ∉ Set.range j} → Bool))).card := by
    refine card_equiv F ?_
    intro c
    simp only [mem_filter, mem_univ, true_and, mem_product, Fintype.mem_piFinset, mem_erase,
      and_true]
    refine forall_congr' fun y => ?_
    have : (F c).1 y = fun s => c (j (y, s)) := by ext s; exact hF c y s
    rw [this]
  have h2 : Fintype.card E = Fintype.card Y * Fintype.card S
      + Fintype.card {x // x ∉ Set.range j} := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod]
  rw [h1, card_product, Fintype.card_piFinset]
  simp only [card_erase_of_mem (mem_univ _), card_univ, prod_const, Fintype.card_fun,
    Fintype.card_bool]
  rw [h2, pow_add, pow_mul' 2 (Fintype.card Y)]
  ring

lemma bad_count {m k : ℕ} (s : Finset (Fin m)) (hs : s.card = k) :
    (univ.filter (fun c : Sym2 (Fin m) → Bool => ¬ ∃ y, ∀ x ∈ s, (x, y) ∈ T c)).card *
      (2 ^ k) ^ (m - k) ≤ 2 ^ Fintype.card (Sym2 (Fin m)) * (2 ^ k - 1) ^ (m - k) := by
  classical
  let j : {y // y ∉ s} × {x // x ∈ s} → Sym2 (Fin m) := fun q => s(q.2.1, q.1.1)
  have hj : Function.Injective j := by
    rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ ⟨⟨y', hy'⟩, ⟨x', hx'⟩⟩ h
    simp only [j, Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hx hy'
  have := count j hj (fun y x => decide (x.1 < y.1))
  have cS : Fintype.card {x // x ∈ s} = k := by simp [hs]
  have cY : Fintype.card {y // y ∉ s} = m - k := by
    rw [Fintype.card_subtype_compl]; simp [hs]
  rw [cS, cY] at this
  rw [← this]
  refine Nat.mul_le_mul_right _ (card_le_card ?_)
  intro c
  simp only [mem_filter, mem_univ, true_and]
  intro h y hy
  refine h ⟨y.1, fun x hx => ?_⟩
  simp only [T, mem_filter, mem_univ, true_and]
  refine ⟨fun e => y.2 (e ▸ hx), congrFun hy ⟨x, hx⟩⟩

lemma erdos {m k : ℕ} (hkm : k ≤ m) (h : m.choose k * (2 ^ k - 1) ^ (m - k) < (2 ^ k) ^ (m - k)) :
    (sizes k m).Nonempty := by
  classical
  by_contra hne
  have hbad : ∀ c : Sym2 (Fin m) → Bool, ∃ s ∈ powersetCard k (univ : Finset (Fin m)),
      ¬ ∃ y, ∀ x ∈ s, (x, y) ∈ T c := by
    intro c
    by_contra hc
    refine hne ⟨_, T c, T_asymm c, (distinct hkm _).2 fun s hs => ?_, rfl⟩
    by_contra h'
    exact hc ⟨s, by simp [mem_powersetCard, hs], h'⟩
  have h1 : (univ : Finset (Sym2 (Fin m) → Bool)) ⊆ (powersetCard k univ).biUnion
      (fun s => univ.filter (fun c => ¬ ∃ y, ∀ x ∈ s, (x, y) ∈ T c)) := by
    intro c _
    obtain ⟨s, hs, hc⟩ := hbad c
    exact mem_biUnion.2 ⟨s, hs, by simpa using hc⟩
  have h2 := (card_le_card h1).trans card_biUnion_le
  rw [card_univ, Fintype.card_fun, Fintype.card_bool] at h2
  have h3 := Nat.mul_le_mul_right ((2 ^ k) ^ (m - k)) h2
  rw [sum_mul] at h3
  have h4 := h3.trans (sum_le_card_nsmul _ _ _
    (fun s hs => bad_count s (mem_powersetCard.1 hs).2))
  rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul] at h4
  have h5 : 0 < 2 ^ Fintype.card (Sym2 (Fin m)) := by positivity
  have h6 := Nat.mul_lt_mul_of_pos_left h h5
  have h7 : m.choose k * (2 ^ Fintype.card (Sym2 (Fin m)) * (2 ^ k - 1) ^ (m - k))
    = 2 ^ Fintype.card (Sym2 (Fin m)) * (m.choose k * (2 ^ k - 1) ^ (m - k)) := by ring
  omega

lemma real_ineq (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log ((k : ℝ) ^ 2 * 2 ^ (k + 1)) < 2 * (k : ℝ) ^ 2 - 1 / 2 := by
  have h2 := Real.log_two_lt_d9
  have h2' := Real.log_two_gt_d9
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
  · norm_num; linarith
  · have h3 : Real.log k ≤ k / 2 - 1 + Real.log 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k / 2 by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at this
      linarith
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have h4 : 2 * Real.log k + (k + 1) * Real.log 2 ≤ k - 0.6137 + 0.0001 + k * 0.6932 + 0.6932 := by
      nlinarith
    calc (k : ℝ) * (2 * Real.log k + (k + 1) * Real.log 2)
        ≤ k * (k - 0.6137 + 0.0001 + k * 0.6932 + 0.6932) :=
          mul_le_mul_of_nonneg_left h4 hk0.le
      _ < _ := by nlinarith

lemma thr_ge (k : ℕ) (hk : 1 ≤ k) : k ≤ k ^ 2 * 2 ^ (k + 1) := by
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  nlinarith

lemma erdos_ineq (k m : ℕ) (hk : 1 ≤ k) (hm : m = k ^ 2 * 2 ^ (k + 1)) :
    m.choose k * (2 ^ k - 1) ^ (m - k) < (2 ^ k) ^ (m - k) := by
  have hkm : k ≤ m := hm ▸ thr_ge k hk
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmr : (m : ℝ) = (k : ℝ) ^ 2 * 2 ^ (k + 1) := by rw [hm]; push_cast; ring
  have hsub : ((2 ^ k - 1 : ℕ) : ℝ) = 2 ^ k - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  have a1 : (m.choose k : ℝ) ≤ Real.exp (k * Real.log m) := by
    have : (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow m k
    rwa [mul_comm, Real.exp_mul, Real.exp_log hm0, Real.rpow_natCast]
  have a2 : (2 : ℝ) ^ k - 1 ≤ 2 ^ k * Real.exp (-(1 / 2 ^ k)) := by
    have := Real.add_one_le_exp (-(1 / 2 ^ k : ℝ))
    calc (2 : ℝ) ^ k - 1 = 2 ^ k * (-(1 / 2 ^ k) + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hp.le
  have a3 : ((2 : ℝ) ^ k - 1) ^ (m - k)
      ≤ (2 ^ k) ^ (m - k) * Real.exp (((m - k : ℕ) : ℝ) * (-(1 / 2 ^ k))) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by have := one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k); linarith) a2 _
  have a4 : ((m - k : ℕ) : ℝ) * (-(1 / 2 ^ k)) ≤ -(2 * (k : ℝ) ^ 2) + 1 / 2 := by
    rw [Nat.cast_sub hkm, hmr, pow_succ 2 k]
    have : (k : ℝ) / 2 ^ k ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp (by norm_num)]
      have : k * 2 ≤ 1 * 2 ^ k := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have := Nat.lt_two_pow_self (n := j)
        rw [pow_succ]; omega
      exact_mod_cast this
    have e : ((k : ℝ) ^ 2 * (2 ^ k * 2) - k) * (-(1 / 2 ^ k)) = -(2 * (k : ℝ) ^ 2) + k / 2 ^ k := by
      field_simp; ring
    rw [e]; linarith
  have a5 := real_ineq k hk
  rw [← hmr] at a5
  have key : (m.choose k : ℝ) * ((2 : ℝ) ^ k - 1) ^ (m - k) < (2 ^ k) ^ (m - k) := by
    have hpp : (0 : ℝ) < (2 ^ k) ^ (m - k) := by positivity
    have hge : (0 : ℝ) ≤ ((2 : ℝ) ^ k - 1) ^ (m - k) :=
      pow_nonneg (by have := one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := k); linarith) _
    calc (m.choose k : ℝ) * ((2 : ℝ) ^ k - 1) ^ (m - k)
        ≤ Real.exp (k * Real.log m) *
          ((2 ^ k) ^ (m - k) * Real.exp (((m - k : ℕ) : ℝ) * (-(1 / 2 ^ k)))) :=
          mul_le_mul a1 a3 hge (Real.exp_pos _).le
      _ = (2 ^ k) ^ (m - k) *
          Real.exp (k * Real.log m + ((m - k : ℕ) : ℝ) * (-(1 / 2 ^ k))) := by
          rw [Real.exp_add]; ring
      _ < (2 ^ k) ^ (m - k) * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hpp
          rw [Real.exp_lt_one_iff]
          linarith
      _ = _ := mul_one _
  rw [← hsub] at key
  exact_mod_cast key

lemma ex_thr (k : ℕ) (hk : 1 ≤ k) : (sizes k (k ^ 2 * 2 ^ (k + 1))).Nonempty :=
  erdos (thr_ge k hk) (erdos_ineq k _ hk rfl)

lemma small {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (h : (sizes k n).Nonempty) :
    (k + 2) * 2 ^ k ≤ 2 * (n + 1) ∧ 3 ≤ n := by
  obtain ⟨s, R, ha, hS, -⟩ := h
  refine ⟨lower_n hk hn ha hS, ?_⟩
  have := half (b := 1) ha univ ⟨⟨0, hn⟩, mem_univ _⟩ (fun v _ => (outdeg hk hn ha hS v).1)
  simpa using this

lemma f_upper {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (h : (sizes k n).Nonempty) :
    f k n < k ^ 2 * 2 ^ k * n := by
  have h1 : 2 * f k n + n ≤ k ^ 2 * 2 ^ (k + 1) * n := by
    have ht := thr_ge k hk
    rcases le_total (k ^ 2 * 2 ^ (k + 1)) n with h' | h'
    · exact (upper (by omega) h' (ex_thr k hk)).2
    · exact (upper hn le_rfl h).2.trans (Nat.mul_le_mul_right _ h')
  have h2 : k ^ 2 * 2 ^ (k + 1) * n = 2 * (k ^ 2 * 2 ^ k * n) := by ring
  omega

end P78829

open P78829 OMA.S_mo_78829_c2
theorem P78829.all : type_of% @OMA.S_mo_78829_c2.main := by
  refine ⟨fun k hk => ⟨fun n hn => ?_, fun n hn h => (small hk hn h).1, fun n hn h => ?_,
    fun m n hm hmn h => upper hm hmn h, fun n hn R => distinct hn R⟩, fun n hn => ?_⟩
  · have ht := thr_ge k hk
    exact (upper (by omega) hn (ex_thr k hk)).1
  · exact ⟨f_least h, (f_lower hk hn h).2, f_upper hk hn h⟩
  · refine ⟨⟨fun h => (small le_rfl hn h).2, fun h => (upper (by norm_num) h ex3).1⟩, fun h => ?_,
      ⟨fun h => ?_, fun h => (upper (by norm_num) h ex7).1⟩, fun h => ?_,
      ⟨fun h => ?_, fun h => (upper (by norm_num) h ex19).1⟩, fun h => ?_⟩
    · have a := upper (by norm_num) h ex3
      have b := (f_lower le_rfl hn a.1).1
      omega
    · have := (small (by norm_num) hn h).1; norm_num at this; omega
    · have a := upper (by norm_num) h ex7
      have b := (f_lower (by norm_num) hn a.1).2
      norm_num at b
      omega
    · have := (small (by norm_num) hn h).1; norm_num at this; omega
    · have a := upper (by norm_num) h ex19
      have b := (f_lower (by norm_num) hn a.1).2
      norm_num at b
      omega

theorem OMA.solution : type_of% @OMA.S_mo_78829_c2.main := P78829.all
