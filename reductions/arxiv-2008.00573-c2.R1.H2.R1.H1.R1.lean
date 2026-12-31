import OMAReductions.R_arxiv_2008_00573_c2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
The unrestricted problem is confined to small surplus. The second problem
concerns only three consecutive surplus values and asks for a spare edge
with both sides on each sufficiently large active face. Subdivision, a
pendant branch and a doubled middle segment restore arbitrary surplus.
Vertices of degree zero in the proof are unused labels.
-/

namespace OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m < e →
    3 ≤ m → (∀ i, d i ≤ 3) → ((d x = 2 ∧ 3 ≤ t y) ∨ (d x = 3 ∧ 2 ≤ t y ∧ t y ≤ 5)) →
    (∀ (S : Finset (Fin m)) (c : Fin m → Fin m), y ∈ S →
      (∀ j, j ∉ S → c j ∉ S ∧ c (c j) = c j ∧
      (c j ≠ j → t j = 1 ∨ t j = 2) ∧
      (c j = j → t j = 6 + ∑ z ∈ univ.filter (fun z => z ∉ S ∧ c z = j ∧ z ≠ j), (6 - t z))) → e < 3 * m + 20 * S.card) →
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y

def H2 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m < e →
    3 ≤ m → (∀ i, d i ≤ 3) → ((d x = 2 ∧ 3 ≤ t y) ∨ (d x = 3 ∧ 2 ≤ t y ∧ t y ≤ 5)) →
    ∀ (S : Finset (Fin m)) (c : Fin m → Fin m), y ∈ S →
    (∀ j, j ∉ S → c j ∉ S ∧ c (c j) = c j ∧
      (c j ≠ j → t j = 1 ∨ t j = 2) ∧
      (c j = j → t j = 6 + ∑ z ∈ univ.filter (fun z => z ∉ S ∧ c z = j ∧ z ≠ j), (6 - t z))) →
    e < 3 * m + 20 * S.card → 3 * m + 20 * S.card ≤ e + 3 →
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧
      ∀ j ∈ S, 40 ≤ t j → ∃ k, F k false = j ∧ F k true = j

section Proof

variable {n m e : ℕ}

private def Neutral (t : Fin m → ℕ) (S : Finset (Fin m)) (c : Fin m → Fin m) : Prop :=
  (∀ j, j ∉ S → c j ∉ S ∧ c (c j) = c j ∧
      (c j ≠ j → t j = 1 ∨ t j = 2) ∧
      (c j = j → t j = 6 + ∑ z ∈ univ.filter (fun z => z ∉ S ∧ c z = j ∧ z ≠ j), (6 - t z)))

private def Rich (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (x : Fin n) (y : Fin m) (S : Finset (Fin m)) : Prop :=
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧
      ∀ j ∈ S, 40 ≤ t j → ∃ k, F k false = j ∧ F k true = j

private theorem sum_fin_eq_list_map_sum {α : Type} (L : List α) (f : α → ℕ) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun k : Fin (a :: t).length => f ((a :: t).get k))

private theorem card_filter_prod_bool {e : ℕ} {α : Type} [DecidableEq α]
    (V : Fin e → Bool → α) (i : α) :
    (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card =
      ∑ k : Fin e, ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private theorem card_filter_prod_bool_bool {e : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (V : Fin e → Bool → α) (F : Fin e → Bool → β) (i : α) (j : β) :
    (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card =
      ∑ k : Fin e,
        ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) *
        ((if F k false = j then 1 else 0) + (if F k true = j then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : V k false = i <;> by_cases h2 : V k true = i <;>
    by_cases h3 : F k false = j <;> by_cases h4 : F k true = j <;>
    simp [h1, h2, h3, h4]

private def hit {α : Type} [DecidableEq α] (a b : α) : ℕ := if a = b then 1 else 0

private def ends {α : Type} [DecidableEq α] (p : Bool → α) (i : α) : ℕ :=
  hit (p false) i + hit (p true) i

private theorem weighted {q : ℕ} (V : Fin e → Bool → Fin n) (l : Fin e)
    (z : Fin n) (B : Fin q → Bool → Fin n) (i : Fin n) (r : ℕ)
    (hb : hit z i + ∑ k, ends (B k) i = hit (V l true) i + r)
    (w : Fin e → ℕ) :
    (∑ k, ends (fun b => if k = l ∧ b = true then z else V k b) i * w k) +
      (∑ k, ends (B k) i * w l) = (∑ k, ends (V k) i * w k) + r * w l := by
  let f := fun k => ends (fun b => if k = l ∧ b = true then z else V k b) i * w k
  let g := fun k => ends (V k) i * w k
  have he : ∑ k ∈ univ.erase l, f k = ∑ k ∈ univ.erase l, g k := by
    refine sum_congr rfl fun k hk => ?_
    simp [f, g, ne_of_mem_erase hk]
  rw [← sum_erase_add _ f (mem_univ l), ← sum_erase_add _ g (mem_univ l), he,
    add_assoc, add_assoc, ← Finset.sum_mul]
  congr 1
  rw [show f l = (hit (V l false) i + hit z i) * w l by simp [f, ends],
    show g l = (hit (V l false) i + hit (V l true) i) * w l from rfl,
    ← add_mul, ← add_mul, add_assoc, hb, add_assoc]

private def Branch {q : ℕ} (v z : Fin n) (B : Fin q → Bool → Fin n)
    (r : Fin n → ℕ) : Prop :=
  (∀ i, hit z i + ∑ k, ends (B k) i = hit v i + r i) ∧
  (∀ a : Fin n → Bool, (∀ k, a (B k false) = a (B k true)) →
    a z = a v ∧ ∀ k b, a (B k b) = a v) ∧
  (∃ k b, B k b = v)

private theorem expand {q : ℕ} {d r : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y A : Fin m} {S : Finset (Fin m)}
    (old : Rich e d t x y S) (hA : A ∈ S) (htA : 40 ≤ t A)
    (fresh : ∀ i, 0 < r i → d i = 0)
    (block : ∀ v : Fin n, ∃ (z : Fin n) (B : Fin q → Bool → Fin n), Branch v z B r) :
    Rich (e + q) (fun i => d i + r i) (fun j => t j + 2 * q * hit A j) x y S := by
  obtain ⟨V, F, hd, ht, ev, lv, lf, lc, cor, spare⟩ := old
  obtain ⟨l, hl, hr⟩ := spare A hA htA
  have side : ∀ b, F l b = A := by rintro (_ | _) <;> assumption
  obtain ⟨z, B, hb, path, back⟩ := block (V l true)
  let U := fun k b => if k = l ∧ b = true then z else V k b
  let W : Fin (e + q) → Bool → Fin n := Fin.addCases (motive := fun _ => Bool → Fin n) U B
  let G : Fin (e + q) → Bool → Fin m := Fin.addCases (motive := fun _ => Bool → Fin m) F (fun _ _ => A)
  have w1 : ∀ k b, W (Fin.castAdd q k) b = U k b := by simp [W]
  have w2 : ∀ k b, W (Fin.natAdd e k) b = B k b := by simp [W]
  have g1 : ∀ k b, G (Fin.castAdd q k) b = F k b := by simp [G]
  have g2 : ∀ k b, G (Fin.natAdd e k) b = A := by simp [G]
  have pos (k : Fin e) (b : Bool) : 0 < d (V k b) := by
    rw [← hd]
    exact card_pos.mpr ⟨(k,b), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have orig (i : Fin n) (hi : 0 < d i) (hi' : i ≠ V l true) :
      z ≠ i ∧ ∀ k b, B k b ≠ i := by
    have hz : r i = 0 := by by_contra! h; have := fresh i (by omega); omega
    have h := hb i
    rw [hz, show hit (V l true) i = 0 by simp [hit, Ne.symm hi']] at h
    constructor
    · rintro rfl
      simp [hit] at h
    intro k b hki
    have he : ends (B k) i ≤ ∑ j, ends (B j) i :=
      single_le_sum (f := fun j => ends (B j) i) (fun _ _ => Nat.zero_le _) (mem_univ k)
    have he0 : ends (B k) i = 0 := by omega
    cases b <;> simp [ends, hit, hki] at he0
  refine ⟨W, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [card_filter_prod_bool, Fin.sum_univ_add, ← hd, card_filter_prod_bool]
    simp only [w1, w2]
    simpa only [mul_one, ends, hit, U] using weighted V l z B i (r i) (hb i) (fun _ => 1)
  · intro j
    dsimp only
    rw [card_filter_prod_bool, Fin.sum_univ_add, ← ht, card_filter_prod_bool]
    simp only [g1, g2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hit]
    ring
  · intro i j
    have h := ev i j
    rw [card_filter_prod_bool_bool] at h
    rw [card_filter_prod_bool_bool, Fin.sum_univ_add]
    have aux := weighted V l z B i (r i) (hb i) (fun k => ends (F k) j)
    have h2 : Even (r i * ends (F l) j) := by
      unfold ends
      rw [hl, hr]
      exact Even.mul_left ⟨_, rfl⟩ _
    unfold ends hit at h2
    have result := Even.add h h2
    unfold ends hit at aux
    rw [← aux] at result
    simp only [w1, w2, g1, g2]
    rw [hl, hr] at result
    exact result
  · intro g hg
    have ho : ∀ k b, g (V k b) (F k false) = g (V k b) (F k true) := by
      intro k b
      by_cases hk : k = l
      · rw [hk, hl, hr]
      simpa [w1, g1, U, hk] using hg (Fin.castAdd q k) b
    have lift (k : Fin (e + q)) (b c : Bool) (hi : 0 < d (W k b)) :
        ∃ i p s, V i p = W k b ∧ F i s = G k c := by
      by_cases hv : W k b = V l true
      · revert hv
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k
        · rw [w1, g1]
          intro h
          by_cases h' : i = l ∧ b = true
          · exact ⟨l,true,c,h.symm,by rw [h'.1]⟩
          exact ⟨i,b,c,by simp [U,h'],rfl⟩
        · intro h
          exact ⟨l,true,false,h.symm,by rw [g2, hl]⟩
      have hn := orig _ hi hv
      revert hn
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [w1, g1]
        intro h
        by_cases h' : i = l ∧ b = true
        · exact (h.1 (by simp [U,h'])).elim
        exact ⟨i,b,c,by simp [U,h'],rfl⟩
      · rw [w2]
        exact fun h => (h.2 i b rfl).elim
    have newSide : ∀ k b c, d (W k b) = 0 → G k c = A := by
      intro k b c
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [w1, g1]
        intro h
        by_cases h' : i = l ∧ b = true
        · rw [h'.1, side]
        simp only [U, if_neg h'] at h
        exact (Nat.ne_of_gt (pos i b) h).elim
      · exact fun _ => g2 i c
    intro k b c k' b' c' he
    by_cases hi : d (W k b) = 0
    · rw [newSide k b c hi, newSide k' b' c' (he ▸ hi), he]
    obtain ⟨i,p,s,hi1,hi2⟩ := lift k b c (Nat.pos_of_ne_zero hi)
    obtain ⟨j,u,v,hj1,hj2⟩ := lift k' b' c' (by rw [← he]; omega)
    rw [← hi1, ← hi2, ← hj1, ← hj2]
    exact lv g ho i p s j u v (hi1.trans (he.trans hj1.symm))
  · intro g hg
    have hk := path (fun i => g i A) (fun k => by simpa only [w2,g2] using hg (Fin.natAdd e k) false)
    have same (k : Fin e) (b c : Bool) : g (U k b) (F k c) = g (V k b) (F k c) := by
      unfold U
      split
      · next h => rw [h.1, h.2, side]; exact hk.1
      · rfl
    have ho : ∀ k c, g (V k false) (F k c) = g (V k true) (F k c) := by
      intro k c
      rw [← same, ← same k true]
      simpa only [w1,g1] using hg (Fin.castAdd q k) c
    have lift : ∀ k b c, ∃ i p s, F i s = G k c ∧ g (W k b) (G k c) = g (V i p) (F i s) := by
      intro k b c
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · rw [w1, g1]
        exact ⟨i,b,c,rfl,same i b c⟩
      · rw [w2, g2]
        exact ⟨l,true,false,hl,by rw [hl]; exact hk.2 i b⟩
    intro k b c k' b' c' he
    obtain ⟨i,p,s,hi1,hi2⟩ := lift k b c
    obtain ⟨j,u,v,hj1,hj2⟩ := lift k' b' c'
    rw [hi2, hj2]
    exact lf g ho i p s j u v (hi1.trans (he.trans hj1.symm))
  · intro a b hab
    obtain ⟨u,p,hu⟩ := back
    have ho : ∀ k p s, a (V k p) = b (F k s) := by
      intro k j s
      by_cases h : k = l ∧ j = true
      · rw [h.1, h.2, side, ← hu]
        simpa only [w2,g2] using hab (Fin.natAdd e u) p false
      simpa [w1,g1,U,h] using hab (Fin.castAdd q k) j s
    have hall : ∀ k, a (W k false) = a (V l false) := by
      intro k
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simpa [w1,U] using lc a b ho i l
      · rw [hab _ _ false, g2, ho l false false, hl]
    exact fun k k' => (hall k).trans (hall k').symm
  · obtain ⟨k,b,c,hv,hf⟩ := cor
    by_cases h : k = l ∧ b = true
    · obtain ⟨u,p,hu⟩ := back
      rw [h.1, h.2] at hv
      rw [h.1, side] at hf
      exact ⟨Fin.natAdd e u,p,false,by rw [w2,hu,hv],by rw [g2,hf]⟩
    exact ⟨Fin.castAdd q k,b,c,by simp [w1,U,h,hv], by rw [g1,hf]⟩
  · intro j hj h40
    by_cases h : A = j
    · subst j
      exact ⟨Fin.castAdd q l,by rw [g1,hl],by rw [g1,hr]⟩
    simp [hit,h] at h40
    obtain ⟨k,hk,hk'⟩ := spare j hj h40
    exact ⟨Fin.castAdd q k,by rw [g1,hk],by rw [g1,hk']⟩

private theorem single (u : Fin n) :
    ∀ v : Fin n, ∃ (z : Fin n) (B : Fin 1 → Bool → Fin n),
      Branch v z B (fun i => 2 * hit u i) := by
  intro v
  refine ⟨u, ![fun b => bif b then v else u], ?_, ?_, 0, true, rfl⟩
  · intro i
    simp [ends]
    omega
  · intro a h
    have hv : a u = a v := h 0
    refine ⟨hv, ?_⟩
    intro k b
    fin_cases k
    cases b
    · exact hv
    · rfl

private theorem pendant (u w : Fin n) :
    ∀ v : Fin n, ∃ (z : Fin n) (B : Fin 2 → Bool → Fin n),
      Branch v z B (fun i => 3 * hit u i + 1 * hit w i) := by
  intro v
  refine ⟨u, ![fun b => bif b then v else u, fun b => bif b then w else u],
    ?_, ?_, 0, true, rfl⟩
  · intro i
    simp [Fin.sum_univ_succ, ends]
    omega
  · intro a h
    have hv : a u = a v := h 0
    have hw : a u = a w := h 1
    refine ⟨hv, ?_⟩
    intro k b
    fin_cases k <;> cases b
    · exact hv
    · rfl
    · exact hv
    · exact hw.symm.trans hv

private theorem doubled (u w : Fin n) :
    ∀ v : Fin n, ∃ (z : Fin n) (B : Fin 3 → Bool → Fin n),
      Branch v z B (fun i => 3 * hit u i + 3 * hit w i) := by
  intro v
  refine ⟨u, ![fun b => bif b then v else w, fun b => bif b then w else u,
    fun b => bif b then w else u], ?_, ?_, 0, true, rfl⟩
  · intro i
    simp [Fin.sum_univ_succ, ends]
    omega
  · intro a h
    have hv : a w = a v := h 0
    have hw : a u = a w := h 1
    refine ⟨hw.trans hv, ?_⟩
    intro k b
    fin_cases k <;> cases b
    · exact hv
    · rfl
    · exact hw.trans hv
    · exact hv
    · exact hw.trans hv
    · exact hv

private def Pop (d : Fin n → ℕ) : ℕ := (univ.filter fun i => 0 < d i).card

private def cut (d : Fin n → ℕ) (u : Fin n) : Fin n → ℕ :=
  fun i => if u = i then 0 else d i

private theorem cut_pop (d : Fin n → ℕ) (u : Fin n) (hu : 0 < d u) :
    Pop (cut d u) + 1 = Pop d := by
  unfold Pop
  have he : (univ.filter fun i => 0 < cut d u i) =
      (univ.filter fun i => 0 < d i).erase u := by
    ext i
    rw [mem_filter,mem_erase,mem_filter]
    by_cases h : u = i
    · subst i; simp [cut]
    simp [cut, h, Ne.symm h]
  rw [he, card_erase_add_one (by simp [hu])]

private theorem cut_sum (d : Fin n → ℕ) (u : Fin n) :
    ∑ i, cut d u i + d u = ∑ i, d i := by
  rw [← sum_erase_add _ (cut d u) (mem_univ u), ← sum_erase_add _ d (mem_univ u)]
  have he : ∑ i ∈ univ.erase u, cut d u i = ∑ i ∈ univ.erase u, d i :=
    sum_congr rfl fun i hi => if_neg (Ne.symm (ne_of_mem_erase hi))
  rw [he]
  simp [cut]

private theorem cut_le (d : Fin n → ℕ) (u i : Fin n) : cut d u i ≤ d i := by
  unfold cut
  split <;> omega

private theorem plenty (d : Fin n → ℕ) (hd : ∀ i, d i ≤ 3)
    (sd : ∑ i, d i = 2 * e) (h : Pop d + m < e) (hm : 3 ≤ m) (x : Fin n) :
    ∃ u, u ≠ x ∧ d u = 3 ∧ ∃ w, w ≠ x ∧ w ≠ u ∧ d w = 3 := by
  let T := univ.filter fun i => i ≠ x ∧ d i = 3
  have hle : 2 * e ≤ 2 * Pop d + T.card + 1 := by
    have hx : (∑ i : Fin n, if i = x then 1 else 0) = 1 := by simp
    unfold Pop T
    rw [← sd, ← hx, card_filter, card_filter, Finset.mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := hd i
    split_ifs <;> omega
  obtain ⟨u,hu,w,hw,hne⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  exact ⟨u,(mem_filter.mp hu).2.1,(mem_filter.mp hu).2.2,w,(mem_filter.mp hw).2.1,
    Ne.symm hne,(mem_filter.mp hw).2.2⟩

private theorem active_sum {t : Fin m → ℕ} {S : Finset (Fin m)} {c : Fin m → Fin m}
    (hn : Neutral t S c) (ht : ∑ j, t j = 2 * e) :
    (∑ j ∈ S, t j) + 6 * m = 2 * e + 6 * S.card := by
  let T := Sᶜ
  let f (j z : Fin m) := if c z = j ∧ z ≠ j then 6 - t z else 0
  have row (j) (hj : j ∈ T) : t j + (∑ i ∈ T, f i j) = 6 + ∑ z ∈ T, f j z := by
    have hj' := mem_compl.mp hj
    obtain ⟨hc, _, hs, hl⟩ := hn j hj'
    have col : (∑ i ∈ T, f i j) = f (c j) j := by
      apply sum_eq_single_of_mem _ (mem_compl.mpr hc)
      intro i _ hi
      simp [f, Ne.symm hi]
    rw [col]
    by_cases h : c j = j
    · rw [hl h]
      have hfil : (univ.filter fun z => z ∉ S ∧ c z = j ∧ z ≠ j) =
          T.filter (fun z => c z = j ∧ z ≠ j) := by ext; simp [T]
      rw [hfil, sum_filter]
      simp [f,h]
    have no : ∑ z ∈ T, f j z = 0 := by
      refine sum_eq_zero fun z hz => ?_
      have hne : c z ≠ j := by
        intro he
        have hh := (hn z (mem_compl.mp hz)).2.1
        rw [he] at hh
        exact h hh
      simp [f,hne]
    rw [no]
    simp [f, Ne.symm h]
    have := hs h
    omega
  have hh := sum_congr (s₁ := T) rfl row
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := T) (t := T) (f := fun j i => f i j),
    sum_const, smul_eq_mul] at hh
  have h1 : (∑ j ∈ S, t j) + ∑ j ∈ T, t j = 2 * e := (sum_add_sum_compl S t).trans ht
  have h2 : S.card + T.card = m := by simp [T, card_add_card_compl]
  omega

private theorem shrink (d : Fin n → ℕ) (x : Fin n) (hd : ∀ i, d i ≤ 3)
    (sd : ∑ i, d i = 2 * e) (h : Pop d + m < e) (hm : 3 ≤ m) (he : 3 * m + 20 ≤ e) :
    ∃ (q : ℕ) (d' r : Fin n → ℕ), 1 ≤ q ∧ q ≤ 3 ∧ d' x = d x ∧
      Pop d' + m + q < e ∧ (∀ i, d' i ≤ 3) ∧
      (∑ i, d' i) + 2 * q = 2 * e ∧
      (∀ i, d' i + r i = d i) ∧ (∀ i, 0 < r i → d' i = 0) ∧
      ∀ v : Fin n, ∃ (z : Fin n) (B : Fin q → Bool → Fin n), Branch v z B r := by
  obtain ⟨u,hux,hu,w,hwx,hwu,hw⟩ := plenty d hd sd h hm x
  have cp := cut_pop d u (by omega)
  have cs := cut_sum d u
  by_cases hk : Pop d + m + 1 < e
  · have hw' : cut d u w = 3 := by simp [cut,Ne.symm hwu,hw]
    have cp' := cut_pop (cut d u) w (by omega)
    have cs' := cut_sum (cut d u) w
    refine ⟨3,cut (cut d u) w,_,by decide,le_rfl,by simp [cut,hux,hwx],by omega,
      fun i => (cut_le _ _ _).trans ((cut_le _ _ _).trans (hd i)),by omega,?_,?_,doubled u w⟩
    · intro i
      by_cases hi : u = i
      · subst i; simp [cut,hit,hwu,hu]
      by_cases hj : w = i
      · subst i; simp [cut,hit,hi,hw]
      simp [cut,hit,hi,hj]
    · intro i hi
      simp only [hit] at hi
      unfold cut
      split_ifs at hi ⊢ <;> omega
  by_cases h2 : ∃ v, v ≠ x ∧ d v = 2
  · obtain ⟨v,hvx,hv⟩ := h2
    have cp' := cut_pop d v (by omega)
    have cs' := cut_sum d v
    refine ⟨1,cut d v,_,le_rfl,by decide,by simp [cut,hvx],by omega,
      fun i => (cut_le _ _ _).trans (hd i),by omega,?_,?_,single v⟩
    · intro i
      by_cases hi : v = i
      · subst i; simp [cut,hit,hv]
      simp [cut,hit,hi]
    · intro i hi
      simp only [hit] at hi
      unfold cut
      split_ifs at hi ⊢ <;> omega
  have h1 : ∃ v, v ≠ x ∧ d v = 1 := by
    by_contra hn
    have ub : 3 * Pop d ≤ 2 * e + 3 := by
      have hx : (∑ i : Fin n, if i = x then 3 else 0) = 3 := by simp
      rw [← sd, Pop, card_filter, Finset.mul_sum, ← hx, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i = x
      · simp [hi]; split <;> omega
      have hne : d i ≠ 1 := fun heq => hn ⟨i,hi,heq⟩
      have hne' : d i ≠ 2 := fun heq => h2 ⟨i,hi,heq⟩
      simp only [if_neg hi]
      split <;> omega
    omega
  obtain ⟨v,hvx,hv⟩ := h1
  have hvu : v ≠ u := by rintro rfl; omega
  have hv' : cut d u v = 1 := by simp [cut,Ne.symm hvu,hv]
  have cp' := cut_pop (cut d u) v (by omega)
  have cs' := cut_sum (cut d u) v
  refine ⟨2,cut (cut d u) v,_,by decide,by decide,by simp [cut,hux,hvx],by omega,
    fun i => (cut_le _ _ _).trans ((cut_le _ _ _).trans (hd i)),by omega,?_,?_,pendant u v⟩
  · intro i
    by_cases hi : u = i
    · subst i; simp [cut,hit,hvu,hu]
    by_cases hj : v = i
    · subst i; simp [cut,hit,hi,hv]
    simp [cut,hit,hi,hj]
  · intro i hi
    simp only [hit] at hi
    unfold cut
    split_ifs at hi ⊢ <;> omega

private theorem neutral_update {t t' : Fin m → ℕ} {S : Finset (Fin m)} {c : Fin m → Fin m}
    (hn : Neutral t S c) (h : ∀ j, j ∉ S → t' j = t j) : Neutral t' S c := by
  intro j hj
  obtain ⟨ha,hb,hc,hd⟩ := hn j hj
  rw [h j hj]
  refine ⟨ha,hb,hc,fun he => ?_⟩
  rw [hd he]
  congr 1
  exact sum_congr rfl fun i hi => by rw [h i (mem_filter.mp hi).2.1]

private theorem boundary (base : H2) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (ht : ∀ j, 0 < t j) (sd : ∑ i, d i = 2 * e) (st : ∑ j, t j = 2 * e)
    (h : Pop d + m < e) (hm : 3 ≤ m) (hd : ∀ i, d i ≤ 3)
    (mark : (d x = 2 ∧ 3 ≤ t y) ∨ (d x = 3 ∧ 2 ≤ t y ∧ t y ≤ 5))
    (S : Finset (Fin m)) (c : Fin m → Fin m) (hy : y ∈ S) (hn : Neutral t S c)
    (he : e < 3 * m + 20 * S.card) (hb : 3 * m + 20 * S.card ≤ e + 3) :
    Rich e d t x y S := by
  obtain ⟨σ,inj,sur,pos,sum⟩ := OMA.R_arxiv_2008_00573_c2_R1.support_labels d
  obtain ⟨x',hx⟩ := sur x (by omega)
  obtain ⟨V,F,c1,c2,c3,c4,c5,c6,⟨k,b,p,hv,hf⟩,sp⟩ :=
    base _ m e (fun i => d (σ i)) t x' y pos ht (sum.trans sd) st h hm
      (fun i => hd _) (by simpa only [hx] using mark) S c hy hn he hb
  refine ⟨fun k b => σ (V k b), F, ?_, c2, ?_, ?_, ?_, ?_,
    ⟨k,b,p,(congrArg σ hv).trans hx,hf⟩,sp⟩
  · intro i
    by_cases hi : ∃ v, σ v = i
    · obtain ⟨v,rfl⟩ := hi
      simpa only [inj.eq_iff] using c1 v
    have hz : d i = 0 := by by_contra! ht'; exact hi (sur i (by omega))
    rw [hz,card_eq_zero,filter_eq_empty_iff]
    exact fun s _ hs => hi ⟨_,hs⟩
  · intro i j
    by_cases hi : ∃ v, σ v = i
    · obtain ⟨v,rfl⟩ := hi
      simpa only [inj.eq_iff] using c3 v j
    rw [filter_eq_empty_iff.mpr]
    · simp
    exact fun s _ hs => hi ⟨_,hs.1⟩
  · intro g hg k b p k' b' p' h'
    exact c4 (fun i j => g (σ i) j) hg k b p k' b' p' (inj h')
  · intro g hg
    exact c5 (fun i j => g (σ i) j) hg
  · intro a b hab
    exact c6 (fun i => a (σ i)) b hab

private theorem build (base : H2) (S : Finset (Fin m)) (c : Fin m → Fin m)
    (x : Fin n) (y : Fin m) (hy : y ∈ S) (hm : 3 ≤ m) :
    ∀ (E : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ),
    (∀ j, 0 < t j) → ∑ i, d i = 2 * E → ∑ j, t j = 2 * E → Pop d + m < E →
    (∀ i, d i ≤ 3) → ((d x = 2 ∧ 3 ≤ t y) ∨ (d x = 3 ∧ 2 ≤ t y ∧ t y ≤ 5)) →
    Neutral t S c → 3 * m + 20 * S.card ≤ E + 3 → Rich E d t x y S := by
  intro E
  induction E using Nat.strong_induction_on with
  | h E ih =>
    intro d t ht sd st hp hd mark hn hb
    by_cases h : E < 3 * m + 20 * S.card
    · exact boundary base d t x y ht sd st hp hm hd mark S c hy hn h hb
    have hs : 0 < S.card := card_pos.mpr ⟨_,hy⟩
    obtain ⟨A,hA,h46⟩ : ∃ A ∈ S, 46 ≤ t A := by
      by_contra! hsmall
      have hl : ∑ j ∈ S, t j ≤ ∑ _j ∈ S, 45 :=
        sum_le_sum fun j hj => Nat.le_of_lt_succ (hsmall j hj)
      rw [sum_const,smul_eq_mul] at hl
      have := active_sum hn st
      omega
    obtain ⟨q,d',r,hq,hq',hx,hp',hd',sd',hr,hfresh,hblock⟩ :=
      shrink d x hd sd hp hm (by omega)
    let t' := fun j => t j - 2 * q * hit A j
    have ha : 40 ≤ t' A := by simp [t',hit]; omega
    have hoff (j) (hj : A ≠ j) : t' j = t j := by simp [t',hit,hj]
    have hplus (j) : t' j + 2 * q * hit A j = t j := by
      by_cases hj : A = j
      · subst j; simp [t',hit]; omega
      simp [t',hit,hj]
    have ht' (j) : 0 < t' j := by
      by_cases hj : A = j
      · subst j; omega
      rw [hoff j hj]
      exact ht j
    have st' : ∑ j, t' j = 2 * (E - q) := by
      have hs' : ∑ j, (t' j + 2 * q * hit A j) = 2 * E :=
        (sum_congr rfl fun j _ => hplus j).trans st
      rw [sum_add_distrib, ← Finset.mul_sum] at hs'
      simp [hit] at hs'
      omega
    have hm' : (d' x = 2 ∧ 3 ≤ t' y) ∨ (d' x = 3 ∧ 2 ≤ t' y ∧ t' y ≤ 5) := by
      rw [hx]
      by_cases hj : A = y
      · subst y; omega
      rw [hoff y hj]
      exact mark
    have hn' := neutral_update (t' := t') hn (fun j hj =>
      hoff j (fun he => hj (he ▸ hA)))
    have recD := ih (E - q) (by omega) d' t' ht' (by omega) st' (by omega) hd' hm' hn' (by omega)
    have result := expand recD hA ha hfresh hblock
    rw [Nat.sub_add_cancel (by omega : q ≤ E),funext hr,funext hplus] at result
    exact result

theorem main : H1 → H2 → OMA.R_arxiv_2008_00573_c2_R1_H2_R1.H1 := by
  intro small base n m E d t x y hd ht sd st hp hm hu mark
  by_cases h : ∀ (S : Finset (Fin m)) (c : Fin m → Fin m), y ∈ S →
      Neutral t S c → E < 3 * m + 20 * S.card
  · exact small n m E d t x y hd ht sd st hp hm hu mark h
  push Not at h
  obtain ⟨S,c,hy,hn,hb⟩ := h
  have he : Pop d = n := by simp [Pop,hd]
  obtain ⟨V,F,h1,h2,h3,h4,h5,h6,h7,_⟩ :=
    build base S c x y hy hm E d t ht sd st (by omega) hu mark hn (by omega)
  exact ⟨V,F,h1,h2,h3,h4,h5,h6,h7⟩


end Proof

end OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H1_R1
