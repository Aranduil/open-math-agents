import OMAReductions.R_arxiv_2008_00573_c2_R1

-- Reduction arxiv-2008.00573-c2.R1.H2.R1 of step arxiv-2008.00573-c2.R1.H2
-- Credit: @PythonProgrammer77

/-!
# Structural reduction of the negative-characteristic bounded step `R1.H2`

We prove four infinite families of `OMA.R_arxiv_2008_00573_c2_R1.H2` unconditionally:
1. All single-face instances (`m = 1`, arbitrary `n, e, d`) via `multigraph_connect_to`.
2. All two-face instances (`m = 2`, arbitrary `n, e, d, t`) via an `r`-cycle separating the two
   faces together with face-internal F-loops, and dually all two-vertex instances (`n = 2`,
   arbitrary `m, e, d, t`) via `OMA.R_arxiv_2008_00573_c2_R1.dual_design`.
3. All high-degree bounded instances (`∀ i ≠ x, 7 ≤ d i` and `∀ j ≠ y, 7 ≤ t j`) via rooted
   block extension (`attach_row`, `attach_square`, `budget_induction`, adapted to the incidence
   design model).
4. By duality, the two unbounded low-degree branches (`∀ i, d i ≤ 3` and `∀ j, t j ≤ 3`) unify
   into a single cubic-bounded hypothesis `H1` with `3 ≤ m` (hence `8 ≤ n` and `12 ≤ e`).

The remaining open core with `3 ≤ n`, `3 ≤ m`, all degrees `≤ 10`, non-cubic on both sides, and
at least one non-marked degree `≤ 6` is split into:
- `H2`: the tight `χ = -1` (`n + m + 1 = e`) core;
- `H3`: the strict `χ ≤ -2` (`n + m + 1 < e`) core.
-/

namespace OMA.R_arxiv_2008_00573_c2_R1_H2_R1

open Finset Function

def H1 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m < e →
    3 ≤ m → (∀ i, d i ≤ 3) → ((d x = 2 ∧ 3 ≤ t y) ∨ (d x = 3 ∧ 2 ≤ t y ∧ t y ≤ 5)) →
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
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m + 1 = e →
    3 ≤ n → 3 ≤ m → (d x = 2 ∨ d x = 3 ∧ t y ≤ 5) → 3 ≤ t y → t y ≤ 5 →
    (∀ i, d i ≤ 10) → (∀ j, t j ≤ 10) → (∃ i, 4 ≤ d i) → (∃ j, 4 ≤ t j) →
    ((∃ i, i ≠ x ∧ d i ≤ 6) ∨ ∃ j, j ≠ y ∧ t j ≤ 6) →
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

def H3 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m + 1 < e →
    3 ≤ n → 3 ≤ m → (d x = 2 ∨ d x = 3 ∧ t y ≤ 5) → 3 ≤ t y → t y ≤ 5 →
    (∀ i, d i ≤ 10) → (∀ j, t j ≤ 10) → (∃ i, 4 ≤ d i) → (∃ j, 4 ≤ t j) →
    ((∃ i, i ≠ x ∧ d i ≤ 6) ∨ ∃ j, j ≠ y ∧ t j ≤ 6) →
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

/-! ## Section 1: List-of-edges incidence designs and connected multigraphs -/

section ListDesigns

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

private theorem des_of_list {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (C : Fin n → Fin m → Prop)
    (hlen : L.length = e)
    (hd : ∀ i, (L.map fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)).sum = d i)
    (ht : ∀ j, (L.map fun r => (if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0)).sum = t j)
    (hev : ∀ i j, Even (L.map fun r =>
      ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
      ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).sum)
    (hC : ∀ r ∈ L, C r.1.1 r.2.1 ∧ C r.1.1 r.2.2 ∧ C r.1.2 r.2.1 ∧ C r.1.2 r.2.2)
    (hV : ∀ g : Fin n → Fin m → Bool,
      (∀ r ∈ L, g r.1.1 r.2.1 = g r.1.1 r.2.2 ∧ g r.1.2 r.2.1 = g r.1.2 r.2.2) →
      ∀ i j j', C i j → C i j' → g i j = g i j')
    (hF : ∀ g : Fin n → Fin m → Bool,
      (∀ r ∈ L, g r.1.1 r.2.1 = g r.1.2 r.2.1 ∧ g r.1.1 r.2.2 = g r.1.2 r.2.2) →
      ∀ j i i', C i j → C i' j → g i j = g i' j)
    (hG : ∀ (a : Fin n → Bool) (b : Fin m → Bool),
      (∀ r ∈ L, a r.1.1 = b r.2.1 ∧ a r.1.1 = b r.2.2 ∧ a r.1.2 = b r.2.1 ∧ a r.1.2 = b r.2.2) →
      ∀ i j i' j', C i j → C i' j' → a i = a i')
    (hcor : ∃ r ∈ L, (r.1.1 = x ∨ r.1.2 = x) ∧ (r.2.1 = y ∨ r.2.2 = y)) :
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
      ∃ k b c, V k b = x ∧ F k c = y := by
  subst hlen
  let V : Fin L.length → Bool → Fin n := fun k b => bif b then (L.get k).1.2 else (L.get k).1.1
  let F : Fin L.length → Bool → Fin m := fun k c => bif c then (L.get k).2.2 else (L.get k).2.1
  have hCVF : ∀ k b c, C (V k b) (F k c) := by
    intro k b c
    have hm := hC (L.get k) (List.get_mem L k)
    cases b <;> cases c <;> simp only [V, F, cond_false, cond_true] <;> tauto
  refine ⟨V, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [card_filter_prod_bool]
    simpa [V] using (sum_fin_eq_list_map_sum L
      (fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0))).trans (hd i)
  · intro j
    rw [card_filter_prod_bool]
    simpa [F] using (sum_fin_eq_list_map_sum L
      (fun r => (if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).trans (ht j)
  · intro i j
    rw [card_filter_prod_bool_bool]
    have hs := sum_fin_eq_list_map_sum L (fun r =>
      ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
      ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0)))
    change Even (∑ k : Fin L.length,
      ((if (L.get k).1.1 = i then 1 else 0) + (if (L.get k).1.2 = i then 1 else 0)) *
      ((if (L.get k).2.1 = j then 1 else 0) + (if (L.get k).2.2 = j then 1 else 0)))
    rw [hs]
    exact hev i j
  · intro g hg k b c k' b' c' hvv
    rw [hvv]
    refine hV g ?_ (V k' b') (F k c) (F k' c') (hvv ▸ hCVF k b c) (hCVF k' b' c')
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro g hg k b c k' b' c' hff
    rw [hff]
    refine hF g ?_ (F k' c') (V k b) (V k' b') (hff ▸ hCVF k b c) (hCVF k' b' c')
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro a b hab k k'
    refine hG a b ?_ (V k false) (F k false) (V k' false) (F k' false)
      (hCVF k false false) (hCVF k' false false)
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hab k0 false false,
           by simpa [V, F] using hab k0 false true,
           by simpa [V, F] using hab k0 true false,
           by simpa [V, F] using hab k0 true true⟩
  · obtain ⟨r, hr, hx, hy⟩ := hcor
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ⟨k, false, false, hx, hy⟩
    · exact ⟨k, false, true, hx, hy⟩
    · exact ⟨k, true, false, hx, hy⟩
    · exact ⟨k, true, true, hx, hy⟩

private theorem sum_update_sub {α : Type} [Fintype α] [DecidableEq α]
    (d : α → ℕ) (u : α) (k : ℕ) (hk : k ≤ d u) :
    (∑ i, Function.update d u (d u - k) i) + k = ∑ i, d i := by
  classical
  have h1 := Finset.add_sum_erase univ (Function.update d u (d u - k)) (mem_univ u)
  have h2 := Finset.add_sum_erase univ d (mem_univ u)
  have heq : ∑ x ∈ univ.erase u, Function.update d u (d u - k) x = ∑ x ∈ univ.erase u, d x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_erase hx) _ _
  simp only [Function.update_self] at h1
  omega

private theorem any_multigraph {n e : ℕ} (d : Fin n → ℕ) (sd : ∑ i, d i = 2 * e) :
    ∃ E : List (Fin n × Fin n),
      E.length = e ∧
      ∀ i, (E.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum = d i := by
  induction e generalizing d with
  | zero =>
    refine ⟨[], rfl, fun i => ?_⟩
    have h0 : ∑ x, d x = 0 := by simpa using sd
    have hi := Finset.sum_eq_zero_iff.mp h0 i (mem_univ i)
    simp [hi]
  | succ e ih =>
    have hpos : ∃ u : Fin n, 0 < d u := by
      by_contra! h
      have h0 : ∑ i, d i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
      omega
    obtain ⟨u, hu⟩ := hpos
    let d1 := Function.update d u (d u - 1)
    have sd1 : ∑ i, d1 i = 2 * e + 1 := by
      have h := sum_update_sub d u 1 (by omega)
      change (∑ i, d1 i) + 1 = ∑ i, d i at h
      omega
    have hpos2 : ∃ v : Fin n, 0 < d1 v := by
      by_contra! h
      have h0 : ∑ i, d1 i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
      omega
    obtain ⟨v, hv⟩ := hpos2
    let d2 := Function.update d1 v (d1 v - 1)
    have sd2 : ∑ i, d2 i = 2 * e := by
      have h := sum_update_sub d1 v 1 (by omega)
      change (∑ i, d2 i) + 1 = ∑ i, d1 i at h
      omega
    obtain ⟨E, hlen, hdeg⟩ := ih d2 sd2
    refine ⟨(u, v) :: E, by simp [hlen], fun i => ?_⟩
    simp only [List.map_cons, List.sum_cons, hdeg i]
    by_cases hiu : u = i <;> by_cases hiv : v = i
    · subst hiu; subst hiv
      simp only [d2, d1, Function.update_self, ↓reduceIte] at hv ⊢
      omega
    · subst hiu
      simp only [d2, d1, Function.update_of_ne (Ne.symm hiv), Function.update_self, ↓reduceIte, hiv]
      omega
    · subst hiv
      simp only [d2, d1, Function.update_self, Function.update_of_ne (Ne.symm hiu), ↓reduceIte, hiu] at hv ⊢
      omega
    · simp only [d2, d1, Function.update_of_ne (Ne.symm hiv), Function.update_of_ne (Ne.symm hiu), hiu, hiv, ↓reduceIte]
      omega

private theorem multigraph_connect_to {n : ℕ} :
    ∀ (k e : ℕ) (C : Finset (Fin n)) (d : Fin n → ℕ),
      (univ.filter fun i => i ∉ C ∧ 0 < d i).card = k →
      ∑ i, d i = 2 * e →
      (∃ c ∈ C, 0 < d c) →
      k ≤ e →
      ∃ E : List (Fin n × Fin n),
        E.length = e ∧
        (∀ i, (E.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum = d i) ∧
        (∀ a : Fin n → Bool, (∀ p ∈ E, a p.1 = a p.2) →
          (∀ c₁ ∈ C, ∀ c₂ ∈ C, a c₁ = a c₂) →
          ∀ i, 0 < d i → ∀ c ∈ C, a i = a c) := by
  intro k
  induction k with
  | zero =>
    intro e C d hk sd _ _
    obtain ⟨E, hlen, hdeg⟩ := any_multigraph d sd
    refine ⟨E, hlen, hdeg, fun a _ hCa i hi c hc => ?_⟩
    have hiC : i ∈ C := by
      by_contra hni
      have hmem : i ∈ univ.filter (fun j => j ∉ C ∧ 0 < d j) := by simp [hni, hi]
      have hpos : 0 < (univ.filter fun j => j ∉ C ∧ 0 < d j).card := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    exact hCa i hiC c hc
  | succ k ih =>
    intro e C d hk sd ⟨c0, hc0C, hc0d⟩ hle
    have hO_ne : (univ.filter fun i => i ∉ C ∧ 0 < d i).Nonempty :=
      Finset.card_pos.mp (by omega)
    by_cases hge2 : ∃ u, u ∉ C ∧ 2 ≤ d u
    · obtain ⟨u, huC, hdu⟩ := hge2
      have hcu : c0 ≠ u := fun h => huC (h ▸ hc0C)
      let d1 := Function.update (Function.update d c0 (d c0 - 1)) u (d u - 1)
      have sd1 : ∑ i, d1 i = 2 * (e - 1) := by
        have s1 := sum_update_sub d c0 1 (by omega)
        have hdu' : Function.update d c0 (d c0 - 1) u = d u := Function.update_of_ne hcu.symm _ _
        have s2 := sum_update_sub (Function.update d c0 (d c0 - 1)) u 1 (by rw [hdu']; omega)
        rw [hdu'] at s2
        change (∑ i, d1 i) + 1 = ∑ i, Function.update d c0 (d c0 - 1) i at s2
        omega
      let C' := insert u C
      have hO' : (univ.filter fun i => i ∉ C' ∧ 0 < d1 i) =
          (univ.filter fun i => i ∉ C ∧ 0 < d i).erase u := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_erase, mem_insert, not_or, C']
        by_cases hiu : i = u
        · subst hiu; simp
        · by_cases hic : i = c0
          · subst hic; simp [hc0C]
          · simp [d1, Function.update_of_ne hic, hiu]
      have hk' : (univ.filter fun i => i ∉ C' ∧ 0 < d1 i).card = k := by
        rw [hO', Finset.card_erase_of_mem (by simp [huC]; omega), hk]
        omega
      have hC'd : ∃ c ∈ C', 0 < d1 c := ⟨u, mem_insert_self u C, by
        simp [d1]; omega⟩
      obtain ⟨E, hlen, hdeg, hconn⟩ := ih (e - 1) C' d1 hk' sd1 hC'd (by omega)
      refine ⟨(c0, u) :: E, by simp [hlen]; omega, fun i => ?_, fun a ha hCa i hi c hc => ?_⟩
      · simp only [List.map_cons, List.sum_cons, hdeg i]
        by_cases hiu : u = i
        · subst hiu; simp [d1, hcu]; omega
        · by_cases hic : c0 = i
          · subst hic; simp [d1, Function.update_of_ne hcu, hiu]; omega
          · simp [d1, Function.update_of_ne (Ne.symm hiu), Function.update_of_ne (Ne.symm hic), hiu, hic]
      · have hcu_eq : a c0 = a u := ha (c0, u) (List.mem_cons_self ..)
        have hC'a : ∀ c₁ ∈ C', ∀ c₂ ∈ C', a c₁ = a c₂ := by
          intro c₁ hc₁ c₂ hc₂
          rcases mem_insert.mp (show c₁ ∈ insert u C from hc₁) with h1 | hc₁' <;>
            rcases mem_insert.mp (show c₂ ∈ insert u C from hc₂) with h2 | hc₂'
          · rw [h1, h2]
          · rw [h1]; exact hcu_eq.symm.trans (hCa c0 hc0C c₂ hc₂')
          · rw [h2]; exact (hCa c₁ hc₁' c0 hc0C).trans hcu_eq
          · exact hCa c₁ hc₁' c₂ hc₂'
        by_cases hiC' : i ∈ C'
        · exact hC'a i hiC' c (mem_insert_of_mem hc)
        · have hdi1 : 0 < d1 i := by
            have hiu : i ≠ u := fun h => hiC' (h ▸ mem_insert_self u C)
            have hic : i ≠ c0 := fun h => hiC' (h ▸ mem_insert_of_mem hc0C)
            simpa [d1, Function.update_of_ne hiu, Function.update_of_ne hic] using hi
          exact hconn a (fun p hp => ha p (List.mem_cons_of_mem _ hp)) hC'a i hdi1 c
            (mem_insert_of_mem hc)
    · push Not at hge2
      obtain ⟨v, hv⟩ := hO_ne
      simp only [mem_filter, mem_univ, true_and] at hv
      have hdv1 : d v = 1 := by have := hge2 v hv.1; omega
      have hcv : c0 ≠ v := fun h => hv.1 (h ▸ hc0C)
      let d1 := Function.update (Function.update d c0 (d c0 - 1)) v 0
      have sd1 : ∑ i, d1 i = 2 * (e - 1) := by
        have s1 := sum_update_sub d c0 1 (by omega)
        have hdv' : Function.update d c0 (d c0 - 1) v = 1 := by
          rw [Function.update_of_ne hcv.symm, hdv1]
        have s2 := sum_update_sub (Function.update d c0 (d c0 - 1)) v 1 (by omega)
        have heq : Function.update (Function.update d c0 (d c0 - 1)) v (Function.update d c0 (d c0 - 1) v - 1) = d1 := by
          funext i
          by_cases h : i = v
          · subst h; simp [d1, hdv']
          · simp [d1, Function.update_of_ne h]
        rw [heq] at s2
        omega
      have hO' : (univ.filter fun i => i ∉ C ∧ 0 < d1 i) =
          (univ.filter fun i => i ∉ C ∧ 0 < d i).erase v := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hiv : i = v
        · subst hiv; simp [d1]
        · by_cases hic : i = c0
          · subst hic; simp [hc0C]
          · simp [d1, Function.update_of_ne hic, hiv]
      have hk' : (univ.filter fun i => i ∉ C ∧ 0 < d1 i).card = k := by
        rw [hO', Finset.card_erase_of_mem (by simp [hv.1, hv.2]), hk]
        omega
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨E, hlen, hdeg⟩ := any_multigraph d1 sd1
        refine ⟨(c0, v) :: E, by simp [hlen]; omega, fun i => ?_, fun a ha hCa i hi c hc => ?_⟩
        · simp only [List.map_cons, List.sum_cons, hdeg i]
          by_cases hiv : v = i
          · subst hiv; simp [d1, hcv, hdv1]
          · by_cases hic : c0 = i
            · subst hic; simp [d1, Function.update_of_ne hcv, hiv]; omega
            · simp [d1, Function.update_of_ne (Ne.symm hiv), Function.update_of_ne (Ne.symm hic), hiv, hic]
        · by_cases hiC : i ∈ C
          · exact hCa i hiC c hc
          · by_cases hiv : i = v
            · rw [hiv]
              exact (ha (c0, v) (List.mem_cons_self ..)).symm.trans (hCa c0 hc0C c hc)
            · exfalso
              have hmem : i ∈ (univ.filter fun j => j ∉ C ∧ 0 < d1 j) := by
                have hic : i ≠ c0 := fun h => hiC (h ▸ hc0C)
                simp [d1, Function.update_of_ne hiv, Function.update_of_ne hic, hiC, hi]
              have hpos : 0 < (univ.filter fun j => j ∉ C ∧ 0 < d1 j).card :=
                Finset.card_pos.mpr ⟨i, hmem⟩
              omega
      · have hCd1 : ∃ c ∈ C, 0 < d1 c := by
          by_contra! h0
          have hsumC : ∑ i ∈ C, d1 i = 0 :=
            Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (h0 i hi)
          have hsumO : ∑ i ∈ univ.filter (fun j => j ∉ C ∧ 0 < d1 j), d1 i = k := by
            have : ∑ i ∈ univ.filter (fun j => j ∉ C ∧ 0 < d1 j), d1 i =
                ∑ _i ∈ univ.filter (fun j => j ∉ C ∧ 0 < d1 j), 1 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hO'] at hi
              simp only [mem_erase, mem_filter, mem_univ, true_and] at hi
              have hic : i ≠ c0 := fun h => hi.2.1 (h ▸ hc0C)
              have h1 := hge2 i hi.2.1
              simp only [d1, Function.update_of_ne hi.1, Function.update_of_ne hic]
              omega
            rw [this, Finset.sum_const, smul_eq_mul, mul_one, hk']
          have htot : ∑ i, d1 i = (∑ i ∈ C, d1 i) +
              ∑ i ∈ univ.filter (fun j => j ∉ C ∧ 0 < d1 j), d1 i := by
            rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => j ∈ C) d1]
            congr 1
            · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
            · refine (Finset.sum_subset (fun i hi => by
                simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1) ?_).symm
              intro i hi hni
              simp only [mem_filter, mem_univ, true_and] at hi hni
              by_contra h0
              exact hni ⟨hi, Nat.pos_of_ne_zero h0⟩
          omega
        obtain ⟨E, hlen, hdeg, hconn⟩ := ih (e - 1) C d1 hk' sd1 hCd1 (by omega)
        refine ⟨(c0, v) :: E, by simp [hlen]; omega, fun i => ?_, fun a ha hCa i hi c hc => ?_⟩
        · simp only [List.map_cons, List.sum_cons, hdeg i]
          by_cases hiv : v = i
          · subst hiv; simp [d1, hcv, hdv1]
          · by_cases hic : c0 = i
            · subst hic; simp [d1, Function.update_of_ne hcv, hiv]; omega
            · simp [d1, Function.update_of_ne (Ne.symm hiv), Function.update_of_ne (Ne.symm hic), hiv, hic]
        · by_cases hiC : i ∈ C
          · exact hCa i hiC c hc
          · by_cases hiv : i = v
            · rw [hiv]
              exact (ha (c0, v) (List.mem_cons_self ..)).symm.trans (hCa c0 hc0C c hc)
            · have hdi1 : 0 < d1 i := by
                have hic : i ≠ c0 := fun h => hiC (h ▸ hc0C)
                simpa [d1, Function.update_of_ne hiv, Function.update_of_ne hic] using hi
              exact hconn a (fun p hp => ha p (List.mem_cons_of_mem _ hp)) hCa i hdi1 c hc

private theorem des_one_face {n e : ℕ} (d : Fin n → ℕ) (t : Fin 1 → ℕ) (x : Fin n) (y : Fin 1)
    (hd : ∀ i, 0 < d i) (sd : ∑ i, d i = 2 * e) (st : ∑ j, t j = 2 * e)
    (he : n ≤ e + 1) (he0 : 0 < e) :
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin 1),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin 1 → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin 1 → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin 1 → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y := by
  have hk_le : (univ.filter fun i : Fin n => i ∉ ({x} : Finset (Fin n)) ∧ 0 < d i).card ≤ e := by
    have hsub : (univ.filter fun i : Fin n => i ∉ ({x} : Finset (Fin n)) ∧ 0 < d i) ⊆ univ.erase x := by
      intro i hi; simp only [mem_filter, mem_singleton, mem_erase, mem_univ, and_true] at hi ⊢; exact hi.2.1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_univ x), Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨E, hlen, hdeg, hconn⟩ :=
    multigraph_connect_to _ e {x} d rfl sd ⟨x, mem_singleton_self x, hd x⟩ hk_le
  let L : List ((Fin n × Fin n) × (Fin 1 × Fin 1)) := E.map fun p => (p, (y, y))
  refine des_of_list L (fun _ _ => True) (by simp [L, hlen]) ?_ ?_ ?_
    (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩) ?_ ?_ ?_ ?_
  · intro i
    simpa [L, List.map_map, Function.comp_def] using hdeg i
  · intro j
    have hj : j = y := Subsingleton.elim j y
    rw [hj]
    have ht0 : t y = 2 * e := by
      rw [← st, Fin.sum_univ_one]
      congr 1; exact Subsingleton.elim y 0
    simp [L, List.map_map, Function.comp_def, hlen, ht0, mul_comm]
  · intro i j
    have hj : j = y := Subsingleton.elim j y
    rw [hj]
    have : (L.map fun r => ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
        ((if r.2.1 = y then 1 else 0) + (if r.2.2 = y then 1 else 0))).sum = 2 * d i := by
      have h1 : (L.map fun r => ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
          ((if r.2.1 = y then 1 else 0) + (if r.2.2 = y then 1 else 0))).sum =
          (E.map fun p => 2 * ((if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0))).sum := by
        simp only [L, List.map_map, Function.comp_def]
        refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        simp only [↓reduceIte]; omega
      rw [h1, List.sum_map_mul_left, hdeg i]
    rw [this]; exact even_two_mul _
  · intro g _ i j j' _ _
    rw [Subsingleton.elim j j']
  · intro g hg j i i' _ _
    have h1 := hconn (fun v => g v j) (fun p hp => by
      have := hg (p, (y, y)) (List.mem_map_of_mem hp)
      have hj : j = y := Subsingleton.elim j y
      subst hj; exact this.1) (fun c₁ hc₁ c₂ hc₂ => by
        rw [mem_singleton.mp hc₁, mem_singleton.mp hc₂])
    exact (h1 i (hd i) x (mem_singleton_self x)).trans (h1 i' (hd i') x (mem_singleton_self x)).symm
  · intro a b hab i j i' j' _ _
    have hene : E ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil E hene
    have h1 := hconn a (fun q hq => by
      have hq' := hab (q, (y, y)) (List.mem_map_of_mem hq)
      exact hq'.1.trans hq'.2.2.1.symm) (fun c₁ hc₁ c₂ hc₂ => by
        rw [mem_singleton.mp hc₁, mem_singleton.mp hc₂])
    exact (h1 i (hd i) x (mem_singleton_self x)).trans (h1 i' (hd i') x (mem_singleton_self x)).symm
  · have hpos : 0 < (E.map fun p => (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0)).sum := by
      rw [hdeg x]; exact hd x
    have hex : ∃ p ∈ E, p.1 = x ∨ p.2 = x := by
      by_contra! h
      have h0 : (E.map fun p => (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0)).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro a ha
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        obtain ⟨h1, h2⟩ := h p hp
        simp [h1, h2]
      omega
    obtain ⟨p, hp, hpx⟩ := hex
    exact ⟨(p, (y, y)), List.mem_map_of_mem hp, hpx, Or.inl rfl⟩

end ListDesigns

/-! ## Section 2: All two-face instances (`m = 2`) -/

section TwoFaces

private theorem list_map_add_sum {α : Type} (L : List α) (f g : α → ℕ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_finRange_map : ∀ {r : ℕ} (f : Fin r → ℕ),
    ((List.finRange r).map f).sum = ∑ k : Fin r, f k
  | 0, _ => by simp
  | r + 1, f => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ,
      sum_finRange_map (f ∘ Fin.succ)]
    rfl

private theorem cycle_multigraph {n r : ℕ} (hr : 1 ≤ r) (c : Fin r → Fin n)
    (hc : Function.Injective c) :
    ∃ E : List (Fin n × Fin n),
      E.length = r ∧
      (∀ i, (E.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum =
        if i ∈ univ.image c then 2 else 0) ∧
      (∀ p ∈ E, p.1 ∈ univ.image c ∧ p.2 ∈ univ.image c) ∧
      (∀ a : Fin n → Bool, (∀ p ∈ E, a p.1 = a p.2) →
        ∀ i ∈ univ.image c, ∀ j ∈ univ.image c, a i = a j) := by
  classical
  have : NeZero r := ⟨by omega⟩
  let E : List (Fin n × Fin n) := (List.finRange r).map fun k => (c k, c (k + 1))
  refine ⟨E, by simp [E], ?_, ?_, ?_⟩
  · intro i
    rw [list_map_add_sum]
    have h1 : (E.map fun p => if p.1 = i then 1 else 0).sum =
        ∑ k : Fin r, if c k = i then 1 else 0 := by
      simp only [E, List.map_map, Function.comp_def]
      exact sum_finRange_map _
    have h2 : (E.map fun p => if p.2 = i then 1 else 0).sum =
        ∑ k : Fin r, if c (k + 1) = i then 1 else 0 := by
      simp only [E, List.map_map, Function.comp_def]
      exact sum_finRange_map _
    have h2' : (∑ k : Fin r, if c (k + 1) = i then 1 else 0) =
        ∑ k : Fin r, if c k = i then 1 else 0 :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin r)) (fun k => if c k = i then 1 else 0)
    have h3 : (∑ k : Fin r, if c k = i then 1 else 0) = if i ∈ univ.image c then 1 else 0 := by
      by_cases hi : i ∈ univ.image c
      · rw [if_pos hi]
        simp only [mem_image, mem_univ, true_and] at hi
        obtain ⟨k, rfl⟩ := hi
        simp [hc.eq_iff]
      · rw [if_neg hi]
        refine Finset.sum_eq_zero fun k _ => if_neg fun h => hi (mem_image.mpr ⟨k, mem_univ k, h⟩)
    rw [h1, h2, h2', h3]
    split_ifs <;> omega
  · intro p hp
    simp only [E, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨k, rfl⟩ := hp
    exact ⟨mem_image_of_mem c (mem_univ k), mem_image_of_mem c (mem_univ (k + 1))⟩
  · intro a ha i hi j hj
    have hstep : ∀ t (ht : t < r), a (c ⟨0, by omega⟩) = a (c ⟨t, ht⟩) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        have hr2 : 2 ≤ r := by omega
        have hmem : (c ⟨t, by omega⟩, c (⟨t, by omega⟩ + (1 : Fin r))) ∈ E :=
          List.mem_map.mpr ⟨⟨t, by omega⟩, List.mem_finRange _, rfl⟩
        have heq : (⟨t, by omega⟩ : Fin r) + (1 : Fin r) = ⟨t + 1, ht⟩ := by
          apply Fin.ext
          change (t + 1 % r) % r = t + 1
          rw [Nat.mod_eq_of_lt (by omega : 1 < r), Nat.mod_eq_of_lt ht]
        exact (ih (by omega)).trans (by simpa [heq] using ha _ hmem)
    simp only [mem_image, mem_univ, true_and] at hi hj
    obtain ⟨ki, rfl⟩ := hi
    obtain ⟨kj, rfl⟩ := hj
    exact (hstep ki.1 ki.2).symm.trans (hstep kj.1 kj.2)

private theorem cycle_of_finset {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) :
    ∃ E : List (Fin n × Fin n),
      E.length = C.card ∧
      (∀ i, (E.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum =
        if i ∈ C then 2 else 0) ∧
      (∀ p ∈ E, p.1 ∈ C ∧ p.2 ∈ C) ∧
      (∀ a : Fin n → Bool, (∀ p ∈ E, a p.1 = a p.2) →
        ∀ i ∈ C, ∀ j ∈ C, a i = a j) := by
  classical
  let c : Fin C.card → Fin n := C.orderEmbOfFin rfl
  have hc : Function.Injective c := (C.orderEmbOfFin rfl).injective
  have him : univ.image c = C := by
    ext i
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact C.orderEmbOfFin_mem rfl k
    · intro hi
      have : i ∈ Set.range (C.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
  obtain ⟨E, h1, h2, h3, h4⟩ := cycle_multigraph (Finset.card_pos.mpr hC) c hc
  rw [him] at h2 h3 h4
  exact ⟨E, h1, h2, h3, h4⟩

private theorem split_nat_fn {n : ℕ} :
    ∀ (a b : ℕ) (f : Fin n → ℕ), ∑ i, f i = a + b →
      ∃ f0 f1 : Fin n → ℕ, (∀ i, f0 i + f1 i = f i) ∧ ∑ i, f0 i = a ∧ ∑ i, f1 i = b := by
  intro a
  induction a with
  | zero =>
    intro b f hf
    exact ⟨fun _ => 0, f, fun _ => Nat.zero_add _, by simp, by simpa using hf⟩
  | succ a ih =>
    intro b f hf
    have hpos : ∃ u : Fin n, 0 < f u := by
      by_contra! h
      have h0 : ∑ i, f i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
      omega
    obtain ⟨u, hu⟩ := hpos
    let f' := Function.update f u (f u - 1)
    have hf' : ∑ i, f' i = a + b := by
      have h := sum_update_sub f u 1 (by omega)
      change (∑ i, f' i) + 1 = ∑ i, f i at h
      omega
    obtain ⟨g0, g1, hg, hs0, hs1⟩ := ih b f' hf'
    refine ⟨Function.update g0 u (g0 u + 1), g1, ?_, ?_, hs1⟩
    · intro i
      by_cases hi : i = u
      · rw [hi]
        have := hg u
        simp only [f', Function.update_self] at this ⊢
        omega
      · have := hg i
        simp only [f', Function.update_of_ne hi] at this ⊢
        exact this
    · have h1 := Finset.add_sum_erase univ (Function.update g0 u (g0 u + 1)) (mem_univ u)
      have h2 := Finset.add_sum_erase univ g0 (mem_univ u)
      have heq : ∑ i ∈ univ.erase u, Function.update g0 u (g0 u + 1) i =
          ∑ i ∈ univ.erase u, g0 i :=
        Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _
      simp only [Function.update_self] at h1
      omega

private theorem multigraph_connect_to_opt {n : ℕ} (e : ℕ) (C : Finset (Fin n)) (d : Fin n → ℕ)
    (sd : ∑ i, d i = 2 * e)
    (hle : (univ.filter fun i => i ∉ C ∧ 0 < d i).card ≤ e)
    (hC : (∃ i, i ∉ C ∧ 0 < d i) → ∃ c ∈ C, 0 < d c) :
    ∃ E : List (Fin n × Fin n),
      E.length = e ∧
      (∀ i, (E.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum = d i) ∧
      (∀ a : Fin n → Bool, (∀ p ∈ E, a p.1 = a p.2) →
        (∀ c₁ ∈ C, ∀ c₂ ∈ C, a c₁ = a c₂) →
        ∀ i, 0 < d i → ∀ c ∈ C, a i = a c) := by
  by_cases hex : ∃ i, i ∉ C ∧ 0 < d i
  · exact multigraph_connect_to _ e C d rfl sd (hC hex) hle
  · push Not at hex
    obtain ⟨E, hlen, hdeg⟩ := any_multigraph d sd
    refine ⟨E, hlen, hdeg, fun a _ hCa i hi c hc => ?_⟩
    have hiC : i ∈ C := by by_contra hni; have := hex i hni; omega
    exact hCa i hiC c hc

private theorem exists_mem_of_deg_pos {n : ℕ} (E : List (Fin n × Fin n)) (i : Fin n)
    (h : 0 < (E.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum) :
    ∃ p ∈ E, p.1 = i ∨ p.2 = i := by
  by_contra! hall
  have h0 : (E.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum = 0 := by
    rw [List.sum_eq_zero_iff]
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h1, h2⟩ := hall p hp
    simp [h1, h2]
  omega

private theorem fin2_eq_or_eq (f0 f1 j : Fin 2) (hf : f0 ≠ f1) : j = f0 ∨ j = f1 := by
  fin_cases f0 <;> fin_cases f1 <;> fin_cases j <;> simp_all

private theorem des_two_faces_of_sep {n e r e0 e1 : ℕ} {d : Fin n → ℕ} {t : Fin 2 → ℕ}
    {x : Fin n} {y f0 f1 : Fin 2} (hf : f0 ≠ f1)
    (C : Finset (Fin n)) (hCne : C.Nonempty)
    (S E0 E1 : List (Fin n × Fin n))
    (hSlen : S.length = r) (hE0len : E0.length = e0) (hE1len : E1.length = e1)
    (he : r + e0 + e1 = e) (ht0 : r + 2 * e0 = t f0) (ht1 : r + 2 * e1 = t f1)
    (hSsub : ∀ p ∈ S, p.1 ∈ C ∧ p.2 ∈ C)
    (hScov : ∀ i ∈ C, 0 < (S.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum)
    (hSev : ∀ i, Even (S.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum)
    (hSconn : ∀ a : Fin n → Bool, (∀ p ∈ S, a p.1 = a p.2) →
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, a c₁ = a c₂)
    (hdeg : ∀ i,
      (S.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum +
      (E0.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum +
      (E1.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum = d i)
    (hdisj : ∀ i, i ∉ C →
      (E0.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum = 0 ∨
      (E1.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum = 0)
    (hE0conn : ∀ a : Fin n → Bool, (∀ p ∈ E0, a p.1 = a p.2) →
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, a c₁ = a c₂) →
      ∀ i, 0 < (E0.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum →
      ∀ c ∈ C, a i = a c)
    (hE1conn : ∀ a : Fin n → Bool, (∀ p ∈ E1, a p.1 = a p.2) →
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, a c₁ = a c₂) →
      ∀ i, 0 < (E1.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum →
      ∀ c ∈ C, a i = a c)
    (hxy : x ∈ C ∨
      (y = f0 ∧ 0 < (E0.map fun p => (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0)).sum) ∨
      (y = f1 ∧ 0 < (E1.map fun p => (if p.1 = x then 1 else 0) + (if p.2 = x then 1 else 0)).sum)) :
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin 2),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin 2 → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin 2 → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin 2 → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y := by
  let L : List ((Fin n × Fin n) × (Fin 2 × Fin 2)) :=
    S.map (fun p => (p, (f0, f1))) ++
    E0.map (fun p => (p, (f0, f0))) ++
    E1.map (fun p => (p, (f1, f1)))
  let R : Fin n → Fin 2 → Prop := fun i j =>
    i ∈ C ∨
    (j = f0 ∧ 0 < (E0.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum) ∨
    (j = f1 ∧ 0 < (E1.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum)
  have hmem_deg : ∀ (E : List (Fin n × Fin n)) (p : Fin n × Fin n), p ∈ E →
      0 < (E.map fun q => (if q.1 = p.1 then 1 else 0) + (if q.2 = p.1 then 1 else 0)).sum ∧
      0 < (E.map fun q => (if q.1 = p.2 then 1 else 0) + (if q.2 = p.2 then 1 else 0)).sum := by
    intro E p hp
    constructor
    · exact Nat.pos_of_ne_zero fun h0 => by
        have := List.sum_eq_zero_iff.mp h0 _ (List.mem_map_of_mem hp)
        simp at this
    · exact Nat.pos_of_ne_zero fun h0 => by
        have := List.sum_eq_zero_iff.mp h0 _ (List.mem_map_of_mem hp)
        simp at this
  refine des_of_list L R ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [L, List.length_append, List.length_map, hSlen, hE0len, hE1len]; omega
  · intro i
    simp only [L, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    exact hdeg i
  · intro j
    simp only [L, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rcases fin2_eq_or_eq f0 f1 j hf with hj | hj
    · rw [hj]; simp only [↓reduceIte, hf.symm, List.map_const', List.sum_replicate, smul_eq_mul,
        hSlen, hE0len, hE1len]; omega
    · rw [hj]; simp only [↓reduceIte, hf, List.map_const', List.sum_replicate, smul_eq_mul,
        hSlen, hE0len, hE1len]; omega
  · intro i j
    simp only [L, List.map_append, List.sum_append, List.map_map, Function.comp_def]
    rcases fin2_eq_or_eq f0 f1 j hf with hj | hj
    · rw [hj]
      have hS1 : (S.map fun p => ((if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)) *
          ((if f0 = f0 then 1 else 0) + (if f1 = f0 then 1 else 0))).sum =
          (S.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum :=
        congrArg List.sum (List.map_congr_left fun p _ => by simp [hf.symm])
      have hE0' : (E0.map fun p => ((if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)) *
          ((if f0 = f0 then 1 else 0) + (if f0 = f0 then 1 else 0))).sum =
          2 * (E0.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum := by
        rw [← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun p _ => by simp only [↓reduceIte]; omega)
      have hE1' : (E1.map fun p => ((if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)) *
          ((if f1 = f0 then 1 else 0) + (if f1 = f0 then 1 else 0))).sum = 0 := by
        simp [hf.symm]
      rw [hS1, hE0', hE1', add_zero]
      exact (hSev i).add (even_two_mul _)
    · rw [hj]
      have hS1 : (S.map fun p => ((if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)) *
          ((if f0 = f1 then 1 else 0) + (if f1 = f1 then 1 else 0))).sum =
          (S.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum :=
        congrArg List.sum (List.map_congr_left fun p _ => by simp [hf])
      have hE0' : (E0.map fun p => ((if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)) *
          ((if f0 = f1 then 1 else 0) + (if f0 = f1 then 1 else 0))).sum = 0 := by
        simp [hf]
      have hE1' : (E1.map fun p => ((if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)) *
          ((if f1 = f1 then 1 else 0) + (if f1 = f1 then 1 else 0))).sum =
          2 * (E1.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum := by
        rw [← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun p _ => by simp only [↓reduceIte]; omega)
      rw [hS1, hE0', hE1', add_zero]
      exact (hSev i).add (even_two_mul _)
  · intro r hr
    simp only [L, List.mem_append, List.mem_map] at hr
    rcases hr with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · have := hSsub p hp
      exact ⟨Or.inl this.1, Or.inl this.1, Or.inl this.2, Or.inl this.2⟩
    · have := hmem_deg E0 p hp
      exact ⟨Or.inr (Or.inl ⟨rfl, this.1⟩), Or.inr (Or.inl ⟨rfl, this.1⟩),
             Or.inr (Or.inl ⟨rfl, this.2⟩), Or.inr (Or.inl ⟨rfl, this.2⟩)⟩
    · have := hmem_deg E1 p hp
      exact ⟨Or.inr (Or.inr ⟨rfl, this.1⟩), Or.inr (Or.inr ⟨rfl, this.1⟩),
             Or.inr (Or.inr ⟨rfl, this.2⟩), Or.inr (Or.inr ⟨rfl, this.2⟩)⟩
  · intro g hg i j j' hij hij'
    by_cases hiC : i ∈ C
    · obtain ⟨p, hp, hp1 | hp2⟩ := exists_mem_of_deg_pos S i (hScov i hiC)
      · have hmem : (p, (f0, f1)) ∈ L :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))
        have hgf := (hg _ hmem).1
        rw [hp1] at hgf
        rcases fin2_eq_or_eq f0 f1 j hf with hj | hj <;>
          rcases fin2_eq_or_eq f0 f1 j' hf with hj' | hj' <;> rw [hj, hj'] <;> simp [hgf]
      · have hmem : (p, (f0, f1)) ∈ L :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))
        have hgf := (hg _ hmem).2
        rw [hp2] at hgf
        rcases fin2_eq_or_eq f0 f1 j hf with hj | hj <;>
          rcases fin2_eq_or_eq f0 f1 j' hf with hj' | hj' <;> rw [hj, hj'] <;> simp [hgf]
    · rcases hij with h | ⟨hj, h0⟩ | ⟨hj, h1⟩
      · exact absurd h hiC
      · rcases hij' with h | ⟨hj', _⟩ | ⟨hj', h1⟩
        · exact absurd h hiC
        · rw [hj, hj']
        · rcases hdisj i hiC with hz | hz <;> omega
      · rcases hij' with h | ⟨hj', h0⟩ | ⟨hj', _⟩
        · exact absurd h hiC
        · rcases hdisj i hiC with hz | hz <;> omega
        · rw [hj, hj']
  · intro g hg j i i' hij hi'j
    obtain ⟨c0, hc0⟩ := hCne
    have hCa : ∀ c₁ ∈ C, ∀ c₂ ∈ C, g c₁ j = g c₂ j :=
      hSconn (fun v => g v j) fun p hp => by
        have hmem : (p, (f0, f1)) ∈ L :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))
        rcases fin2_eq_or_eq f0 f1 j hf with hj | hj <;> rw [hj]
        · exact (hg _ hmem).1
        · exact (hg _ hmem).2
    have hto : ∀ v, R v j → g v j = g c0 j := by
      intro v hv
      rcases hv with hvC | ⟨hj, hv0⟩ | ⟨hj, hv1⟩
      · exact hCa v hvC c0 hc0
      · rw [hj]
        exact hE0conn (fun u => g u f0) (fun p hp => (hg _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem hp)))).1) (by simpa [hj] using hCa) v hv0 c0 hc0
      · rw [hj]
        exact hE1conn (fun u => g u f1) (fun p hp => (hg _ (List.mem_append_right _
          (List.mem_map_of_mem hp))).1) (by simpa [hj] using hCa) v hv1 c0 hc0
    exact (hto i hij).trans (hto i' hi'j).symm
  · intro a b hab i j i' j' hij hi'j'
    obtain ⟨c0, hc0⟩ := hCne
    have hCa : ∀ c₁ ∈ C, ∀ c₂ ∈ C, a c₁ = a c₂ :=
      hSconn a fun p hp => by
        have hm := hab _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp)))
        exact hm.1.trans hm.2.2.1.symm
    have hto : ∀ v w, R v w → a v = a c0 := by
      intro v w hvw
      rcases hvw with hvC | ⟨_, hv0⟩ | ⟨_, hv1⟩
      · exact hCa v hvC c0 hc0
      · exact hE0conn a (fun p hp => by
          have hm := hab _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp)))
          exact hm.1.trans hm.2.2.1.symm) hCa v hv0 c0 hc0
      · exact hE1conn a (fun p hp => by
          have hm := hab _ (List.mem_append_right _ (List.mem_map_of_mem hp))
          exact hm.1.trans hm.2.2.1.symm) hCa v hv1 c0 hc0
    exact (hto i j hij).trans (hto i' j' hi'j').symm
  · rcases hxy with hxC | ⟨hy, hx0⟩ | ⟨hy, hx1⟩
    · obtain ⟨p, hp, hpx⟩ := exists_mem_of_deg_pos S x (hScov x hxC)
      refine ⟨(p, (f0, f1)), List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp)),
        hpx, ?_⟩
      rcases fin2_eq_or_eq f0 f1 y hf with hy | hy
      · exact Or.inl hy.symm
      · exact Or.inr hy.symm
    · obtain ⟨p, hp, hpx⟩ := exists_mem_of_deg_pos E0 x hx0
      exact ⟨(p, (f0, f0)), List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp)),
        hpx, Or.inl hy.symm⟩
    · obtain ⟨p, hp, hpx⟩ := exists_mem_of_deg_pos E1 x hx1
      exact ⟨(p, (f1, f1)), List.mem_append_right _ (List.mem_map_of_mem hp),
        hpx, Or.inl hy.symm⟩

private theorem des_two_faces {n e : ℕ} (d : Fin n → ℕ) (t : Fin 2 → ℕ) (x : Fin n) (y : Fin 2)
    (hd : ∀ i, 0 < d i) (ht : ∀ j, 0 < t j)
    (sd : ∑ i, d i = 2 * e) (st : ∑ j, t j = 2 * e)
    (hchi : n + 2 < e) (hdx : 2 ≤ d x) (hty : 2 ≤ t y) :
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin 2),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin 2 → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin 2 → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin 2 → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = x ∧ F k c = y := by
  classical
  obtain ⟨f0, f1, hf, hle_t, hsum_t⟩ :
      ∃ f0 f1 : Fin 2, f0 ≠ f1 ∧ t f0 ≤ t f1 ∧ t f0 + t f1 = 2 * e := by
    have h01 : t 0 + t 1 = 2 * e := by simpa [Fin.sum_univ_two] using st
    by_cases h : t 0 ≤ t 1
    · exact ⟨0, 1, by decide, h, h01⟩
    · exact ⟨1, 0, by decide, by omega, by omega⟩
  let a := t f0
  let b := t f1
  have ha_def : a = t f0 := rfl
  have hb_def : b = t f1 := rfl
  have ha1 : 1 ≤ a := ht f0
  let G2 : Finset (Fin n) := univ.filter fun i => 2 ≤ d i
  let G1 : Finset (Fin n) := univ.filter fun i => d i = 1
  have hxG2 : x ∈ G2 := by simp [G2, hdx]
  have hpart : G1.card + G2.card = n := by
    have h1 : G1 = univ.filter fun i => ¬ (2 ≤ d i) := by
      ext i; simp only [G1, mem_filter, mem_univ, true_and]; have := hd i; omega
    have h2 := Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => 2 ≤ d i) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h2
    rw [← h1] at h2
    change G2.card + G1.card = n at h2
    omega
  have hsum_G1 : ∑ i ∈ G1, d i = G1.card := by
    have : ∑ i ∈ G1, d i = ∑ _i ∈ G1, 1 :=
      Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2
    rw [this, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_G2 : ∑ i ∈ G2, d i + G1.card = 2 * e := by
    have h1 : G1 = univ.filter fun i => ¬ (2 ≤ d i) := by
      ext i; simp only [G1, mem_filter, mem_univ, true_and]; have := hd i; omega
    have h2 := Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => 2 ≤ d i) d
    rw [← h1, hsum_G1, sd] at h2
    exact h2
  have hsum_excess : ∑ i ∈ G2, (d i - 2) + 2 * G2.card + G1.card = 2 * e := by
    have h2 : ∑ i ∈ G2, (d i - 2) + ∑ _i ∈ G2, 2 = ∑ i ∈ G2, d i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (mem_filter.mp hi).2
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2
    omega
  have hex3 : ∃ u ∈ G2, 3 ≤ d u := by
    by_contra! hall
    have hle2 : ∑ i ∈ G2, (d i - 2) = 0 :=
      Finset.sum_eq_zero fun i hi => by have := hall i hi; omega
    omega
  -- Case 1: a = 1
  by_cases ha_eq1 : a = 1
  · obtain ⟨u, huG2, hdu3⟩ := hex3
    let d1 : Fin n → ℕ := Function.update d u (d u - 2)
    have sd1 : ∑ i, d1 i = 2 * (e - 1) := by
      have h := sum_update_sub d u 2 (by omega)
      change (∑ i, d1 i) + 2 = ∑ i, d i at h
      omega
    have hle1 : (univ.filter fun i => i ∉ ({u} : Finset (Fin n)) ∧ 0 < d1 i).card ≤ e - 1 := by
      have hsub : (univ.filter fun i => i ∉ ({u} : Finset (Fin n)) ∧ 0 < d1 i) ⊆ univ := subset_univ _
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hC1 : (∃ i, i ∉ ({u} : Finset (Fin n)) ∧ 0 < d1 i) → ∃ c ∈ ({u} : Finset (Fin n)), 0 < d1 c :=
      fun _ => ⟨u, mem_singleton_self u, by simp [d1]; omega⟩
    obtain ⟨E1, hE1len, hE1deg, hE1conn⟩ := multigraph_connect_to_opt (e - 1) {u} d1 sd1 hle1 hC1
    refine des_two_faces_of_sep (r := 1) (e0 := 0) (e1 := e - 1) hf {u} ⟨u, mem_singleton_self u⟩ [(u, u)] [] E1
      rfl rfl hE1len (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp at hp; subst hp; exact ⟨mem_singleton_self u, mem_singleton_self u⟩
    · intro i hi; rw [mem_singleton.mp hi]; simp
    · intro i; by_cases hi : u = i <;> simp [hi]
    · intro a _ c₁ hc₁ c₂ hc₂; rw [mem_singleton.mp hc₁, mem_singleton.mp hc₂]
    · intro i
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hE1deg i]
      by_cases hi : u = i
      · subst hi; simp [d1]; omega
      · simp [d1, Function.update_of_ne (Ne.symm hi), hi]
    · intro i _; exact Or.inl (by simp)
    · intro _ _ _ i hi; simp at hi
    · intro a ha hCa i hi c hc
      exact hE1conn a ha hCa i (by simpa [hE1deg i] using hi) c hc
    · have hy1 : y = f1 := by
        rcases fin2_eq_or_eq f0 f1 y hf with rfl | rfl
        · omega
        · rfl
      refine Or.inr (Or.inr ⟨hy1, ?_⟩)
      rw [hE1deg x]
      by_cases hxu : x = u
      · subst hxu; simp [d1]; omega
      · simp [d1, Function.update_of_ne hxu]; omega
  -- Case 2: 2 ≤ a ≤ G2.card
  by_cases ha_le : a ≤ G2.card
  · obtain ⟨u, huG2, hdu3⟩ := hex3
    have hCex : ∃ C : Finset (Fin n), C ⊆ G2 ∧ C.card = a ∧ x ∈ C ∧ u ∈ C := by
      let B : Finset (Fin n) := {x, u}
      have hBG2 : B ⊆ G2 := by
        intro i hi; simp only [B, mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> assumption
      have hBcard : B.card ≤ a := by
        by_cases hxu : x = u
        · subst hxu; simp [B]; omega
        · rw [Finset.card_pair hxu]; omega
      have hrem : a - B.card ≤ (G2 \ B).card := by
        rw [Finset.card_sdiff_of_subset hBG2]; omega
      obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hrem
      refine ⟨B ∪ D, Finset.union_subset hBG2 (hDsub.trans sdiff_subset), ?_,
        mem_union_left D (by simp [B]), mem_union_left D (by simp [B])⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hDsub), hDcard]
      omega
    obtain ⟨C, hCG2, hCcard, hxC, huC⟩ := hCex
    obtain ⟨S, hSlen, hSdeg, hSsub, hSconn⟩ := cycle_of_finset C ⟨x, hxC⟩
    let d1 : Fin n → ℕ := fun i => if i ∈ C then d i - 2 else d i
    have sd1 : ∑ i, d1 i = 2 * (e - a) := by
      have h1 : ∑ i, d1 i + ∑ i, (if i ∈ C then 2 else 0) = ∑ i, d i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ C
        · have hdi : 2 ≤ d i := (mem_filter.mp (hCG2 hi)).2
          simp [d1, hi]; omega
        · simp [d1, hi]
      have h2 : ∑ i : Fin n, (if i ∈ C then 2 else 0) = 2 * a := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, hCcard, mul_comm]
      omega
    have hle1 : (univ.filter fun i => i ∉ C ∧ 0 < d1 i).card ≤ e - a := by
      have hsub : (univ.filter fun i => i ∉ C ∧ 0 < d1 i) ⊆ univ \ C := by
        intro i hi; simp only [mem_filter, mem_sdiff, mem_univ, true_and] at hi ⊢; exact hi.1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (subset_univ C), Finset.card_univ, Fintype.card_fin, hCcard] at hc
      omega
    have hC1 : (∃ i, i ∉ C ∧ 0 < d1 i) → ∃ c ∈ C, 0 < d1 c :=
      fun _ => ⟨u, huC, by simp [d1, huC]; omega⟩
    obtain ⟨E1, hE1len, hE1deg, hE1conn⟩ := multigraph_connect_to_opt (e - a) C d1 sd1 hle1 hC1
    refine des_two_faces_of_sep (r := a) (e0 := 0) (e1 := e - a) hf C ⟨x, hxC⟩ S [] E1
      (hSlen.trans hCcard) rfl hE1len (by omega) (by omega) (by omega)
      hSsub (fun i hi => by rw [hSdeg i, if_pos hi]; omega)
      (fun i => by rw [hSdeg i]; split_ifs <;> decide)
      hSconn ?_ (fun _ _ => Or.inl (by simp))
      (fun _ _ _ i hi => by simp at hi)
      (fun a ha hCa i hi c hc => hE1conn a ha hCa i (by simpa [hE1deg i] using hi) c hc)
      (Or.inl hxC)
    intro i
    simp only [hSdeg i, hE1deg i, List.map_nil, List.sum_nil, add_zero]
    by_cases hi : i ∈ C
    · have hdi : 2 ≤ d i := (mem_filter.mp (hCG2 hi)).2
      simp [d1, hi]; omega
    · simp [d1, hi]
  -- Case 3: G2.card < a
  have ha_gt : G2.card < a := by omega
  let g := G2.card
  let n1 := G1.card
  have hg_def : g = G2.card := rfl
  have hn1_def : n1 = G1.card := rfl
  -- Helper for splitting G1 and stubs on C into E0 and E1
  -- Subcase 3a: (a - g) is even
  by_cases hpar : (a - g) % 2 = 0
  · obtain ⟨S, hSlen, hSdeg, hSsub, hSconn⟩ := cycle_of_finset G2 ⟨x, hxG2⟩
    let e0 := (a - g) / 2
    let e1 := (b - g) / 2
    have he01 : e0 + e1 = e - g := by omega
    let k0 := min n1 e0
    let k1 := n1 - k0
    have hk0_le_n1 : k0 ≤ n1 := Nat.min_le_left _ _
    have hk0_le_e0 : k0 ≤ e0 := Nat.min_le_right _ _
    have hk1_le_e1 : k1 ≤ e1 := by omega
    obtain ⟨A0, hA0sub, hA0card⟩ := Finset.exists_subset_card_eq hk0_le_n1
    let A1 := G1 \ A0
    have hA1card : A1.card = k1 := by rw [Finset.card_sdiff_of_subset hA0sub, hA0card]
    let drem : Fin n → ℕ := fun i => if i ∈ G2 then d i - 2 else 0
    have sdrem : ∑ i, drem i = (2 * e0 - k0) + (2 * e1 - k1) := by
      have h1 : ∑ i, drem i = ∑ i ∈ G2, (d i - 2) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      omega
    obtain ⟨d0C, d1C, hdC, hs0C, hs1C⟩ := split_nat_fn (2 * e0 - k0) (2 * e1 - k1) drem sdrem
    have hd0C_off : ∀ i, i ∉ G2 → d0C i = 0 := fun i hi => by
      have := hdC i; simp [drem, hi] at this; omega
    have hd1C_off : ∀ i, i ∉ G2 → d1C i = 0 := fun i hi => by
      have := hdC i; simp [drem, hi] at this; omega
    let d0 : Fin n → ℕ := fun i => d0C i + if i ∈ A0 then 1 else 0
    let d1 : Fin n → ℕ := fun i => d1C i + if i ∈ A1 then 1 else 0
    have sd0 : ∑ i, d0 i = 2 * e0 := by
      rw [Finset.sum_add_distrib, hs0C, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul, mul_one, hA0card]
      omega
    have sd1 : ∑ i, d1 i = 2 * e1 := by
      rw [Finset.sum_add_distrib, hs1C, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul, mul_one, hA1card]
      omega
    have hle0 : (univ.filter fun i => i ∉ G2 ∧ 0 < d0 i).card ≤ e0 := by
      have hsub : (univ.filter fun i => i ∉ G2 ∧ 0 < d0 i) ⊆ A0 := by
        intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
        by_contra hni; have := hd0C_off i hi.1; simp [d0, hni, this] at hi
      exact (Finset.card_le_card hsub).trans (by omega)
    have hle1 : (univ.filter fun i => i ∉ G2 ∧ 0 < d1 i).card ≤ e1 := by
      have hsub : (univ.filter fun i => i ∉ G2 ∧ 0 < d1 i) ⊆ A1 := by
        intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
        by_contra hni; have := hd1C_off i hi.1; simp [d1, hni, this] at hi
      exact (Finset.card_le_card hsub).trans (by omega)
    have hC0 : (∃ i, i ∉ G2 ∧ 0 < d0 i) → ∃ c ∈ G2, 0 < d0 c := by
      rintro ⟨i, hiG2, hi0⟩
      have hiA0 : i ∈ A0 := by
        by_contra hni; have := hd0C_off i hiG2; simp [d0, hni, this] at hi0
      have hk0pos : 0 < k0 := by rw [← hA0card]; exact Finset.card_pos.mpr ⟨i, hiA0⟩
      have hpos : ∃ c : Fin n, 0 < d0C c := by
        by_contra! hall
        have h0 : ∑ j, d0C j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      obtain ⟨c, hc⟩ := hpos
      have hcG2 : c ∈ G2 := by by_contra hni; have := hd0C_off c hni; omega
      exact ⟨c, hcG2, by simp [d0]; omega⟩
    have hC1 : (∃ i, i ∉ G2 ∧ 0 < d1 i) → ∃ c ∈ G2, 0 < d1 c := by
      rintro ⟨i, hiG2, hi1⟩
      have hiA1 : i ∈ A1 := by
        by_contra hni; have := hd1C_off i hiG2; simp [d1, hni, this] at hi1
      have hk1pos : 0 < k1 := by rw [← hA1card]; exact Finset.card_pos.mpr ⟨i, hiA1⟩
      have hpos : ∃ c : Fin n, 0 < d1C c := by
        by_contra! hall
        have h0 : ∑ j, d1C j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      obtain ⟨c, hc⟩ := hpos
      have hcG2 : c ∈ G2 := by by_contra hni; have := hd1C_off c hni; omega
      exact ⟨c, hcG2, by simp [d1]; omega⟩
    obtain ⟨E0, hE0len, hE0deg, hE0conn⟩ := multigraph_connect_to_opt e0 G2 d0 sd0 hle0 hC0
    obtain ⟨E1, hE1len, hE1deg, hE1conn⟩ := multigraph_connect_to_opt e1 G2 d1 sd1 hle1 hC1
    refine des_two_faces_of_sep hf G2 ⟨x, hxG2⟩ S E0 E1
      hSlen hE0len hE1len (by omega) (by omega) (by omega)
      hSsub (fun i hi => by rw [hSdeg i, if_pos hi]; omega)
      (fun i => by rw [hSdeg i]; split_ifs <;> decide)
      hSconn ?_ ?_
      (fun a ha hCa i hi c hc => hE0conn a ha hCa i (by simpa [hE0deg i] using hi) c hc)
      (fun a ha hCa i hi c hc => hE1conn a ha hCa i (by simpa [hE1deg i] using hi) c hc)
      (Or.inl hxG2)
    · intro i
      rw [hSdeg i, hE0deg i, hE1deg i]
      by_cases hi : i ∈ G2
      · have hdi : 2 ≤ d i := (mem_filter.mp hi).2
        have hniA0 : i ∉ A0 := fun h => by have := (mem_filter.mp (hA0sub h)).2; omega
        have hniA1 : i ∉ A1 := fun h => by have := (mem_filter.mp (sdiff_subset h)).2; omega
        have := hdC i
        simp only [d0, d1, drem, hi, hniA0, hniA1, ↓reduceIte, add_zero] at this ⊢
        omega
      · have hiG1 : i ∈ G1 := by
          simp only [G2, G1, mem_filter, mem_univ, true_and] at hi ⊢
          have := hd i; omega
        have hdi1 : d i = 1 := (mem_filter.mp hiG1).2
        have h0c := hd0C_off i hi
        have h1c := hd1C_off i hi
        by_cases hA0 : i ∈ A0
        · have hniA1 : i ∉ A1 := fun h => (mem_sdiff.mp h).2 hA0
          simp [d0, d1, hi, h0c, h1c, hA0, hniA1, hdi1]
        · have hiA1 : i ∈ A1 := mem_sdiff.mpr ⟨hiG1, hA0⟩
          simp [d0, d1, hi, h0c, h1c, hA0, hiA1, hdi1]
    · intro i hi
      rw [hE0deg i, hE1deg i]
      have h0c := hd0C_off i hi
      have h1c := hd1C_off i hi
      by_cases hA0 : i ∈ A0
      · exact Or.inr (by simp [d1, h1c, show i ∉ A1 from fun h => (mem_sdiff.mp h).2 hA0])
      · exact Or.inl (by simp [d0, h0c, hA0])
  -- Subcase 3b: (a - g) is odd
  by_cases hge4 : ∃ u ∈ G2, 4 ≤ d u
  · obtain ⟨u, huG2, hdu4⟩ := hge4
    obtain ⟨S0, hS0len, hS0deg, hS0sub, hS0conn⟩ := cycle_of_finset G2 ⟨x, hxG2⟩
    let S := (u, u) :: S0
    have hSlen : S.length = g + 1 := by simp [S, hS0len, g]
    have hSdeg : ∀ i, (S.map fun p => (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)).sum =
        (if i ∈ G2 then 2 else 0) + (if i = u then 2 else 0) := by
      intro i
      simp only [S, List.map_cons, List.sum_cons, hS0deg i]
      by_cases h : i = u <;> simp [h, eq_comm] <;> omega
    let e0 := (a - g - 1) / 2
    let e1 := (b - g - 1) / 2
    let k0 := min n1 e0
    let k1 := n1 - k0
    have hk0_le_n1 : k0 ≤ n1 := Nat.min_le_left _ _
    have hk0_le_e0 : k0 ≤ e0 := Nat.min_le_right _ _
    have hk1_le_e1 : k1 ≤ e1 := by omega
    obtain ⟨A0, hA0sub, hA0card⟩ := Finset.exists_subset_card_eq hk0_le_n1
    let A1 := G1 \ A0
    have hA1card : A1.card = k1 := by rw [Finset.card_sdiff_of_subset hA0sub, hA0card]
    let drem : Fin n → ℕ := fun i => if i ∈ G2 then d i - (if i = u then 4 else 2) else 0
    have sdrem : ∑ i, drem i = (2 * e0 - k0) + (2 * e1 - k1) := by
      have h1 : ∑ i, drem i + 2 = ∑ i ∈ G2, (d i - 2) := by
        have hsum : ∑ i, drem i = ∑ i ∈ G2, drem i := by
          rw [← Finset.sum_subset (subset_univ G2)]
          intro i _ hi; simp [drem, hi]
        rw [hsum, ← Finset.add_sum_erase _ _ huG2, ← Finset.add_sum_erase _ (fun i => d i - 2) huG2]
        have heq : ∑ i ∈ G2.erase u, drem i = ∑ i ∈ G2.erase u, (d i - 2) :=
          Finset.sum_congr rfl fun i hi => by
            simp [drem, mem_of_mem_erase hi, ne_of_mem_erase hi]
        rw [heq]
        simp only [drem, huG2, ↓reduceIte]
        omega
      omega
    obtain ⟨d0C, d1C, hdC, hs0C, hs1C⟩ := split_nat_fn (2 * e0 - k0) (2 * e1 - k1) drem sdrem
    have hd0C_off : ∀ i, i ∉ G2 → d0C i = 0 := fun i hi => by
      have := hdC i; simp [drem, hi] at this; omega
    have hd1C_off : ∀ i, i ∉ G2 → d1C i = 0 := fun i hi => by
      have := hdC i; simp [drem, hi] at this; omega
    let d0 : Fin n → ℕ := fun i => d0C i + if i ∈ A0 then 1 else 0
    let d1 : Fin n → ℕ := fun i => d1C i + if i ∈ A1 then 1 else 0
    have sd0 : ∑ i, d0 i = 2 * e0 := by
      rw [Finset.sum_add_distrib, hs0C, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul, mul_one, hA0card]
      omega
    have sd1 : ∑ i, d1 i = 2 * e1 := by
      rw [Finset.sum_add_distrib, hs1C, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        smul_eq_mul, mul_one, hA1card]
      omega
    have hle0 : (univ.filter fun i => i ∉ G2 ∧ 0 < d0 i).card ≤ e0 := by
      have hsub : (univ.filter fun i => i ∉ G2 ∧ 0 < d0 i) ⊆ A0 := by
        intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
        by_contra hni; have := hd0C_off i hi.1; simp [d0, hni, this] at hi
      exact (Finset.card_le_card hsub).trans (by omega)
    have hle1 : (univ.filter fun i => i ∉ G2 ∧ 0 < d1 i).card ≤ e1 := by
      have hsub : (univ.filter fun i => i ∉ G2 ∧ 0 < d1 i) ⊆ A1 := by
        intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
        by_contra hni; have := hd1C_off i hi.1; simp [d1, hni, this] at hi
      exact (Finset.card_le_card hsub).trans (by omega)
    have hC0 : (∃ i, i ∉ G2 ∧ 0 < d0 i) → ∃ c ∈ G2, 0 < d0 c := by
      rintro ⟨i, hiG2, hi0⟩
      have hiA0 : i ∈ A0 := by
        by_contra hni; have := hd0C_off i hiG2; simp [d0, hni, this] at hi0
      have hk0pos : 0 < k0 := by rw [← hA0card]; exact Finset.card_pos.mpr ⟨i, hiA0⟩
      have hpos : ∃ c : Fin n, 0 < d0C c := by
        by_contra! hall
        have h0 : ∑ j, d0C j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      obtain ⟨c, hc⟩ := hpos
      have hcG2 : c ∈ G2 := by by_contra hni; have := hd0C_off c hni; omega
      exact ⟨c, hcG2, by simp [d0]; omega⟩
    have hC1 : (∃ i, i ∉ G2 ∧ 0 < d1 i) → ∃ c ∈ G2, 0 < d1 c := by
      rintro ⟨i, hiG2, hi1⟩
      have hiA1 : i ∈ A1 := by
        by_contra hni; have := hd1C_off i hiG2; simp [d1, hni, this] at hi1
      have hk1pos : 0 < k1 := by rw [← hA1card]; exact Finset.card_pos.mpr ⟨i, hiA1⟩
      have hpos : ∃ c : Fin n, 0 < d1C c := by
        by_contra! hall
        have h0 : ∑ j, d1C j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
        omega
      obtain ⟨c, hc⟩ := hpos
      have hcG2 : c ∈ G2 := by by_contra hni; have := hd1C_off c hni; omega
      exact ⟨c, hcG2, by simp [d1]; omega⟩
    obtain ⟨E0, hE0len, hE0deg, hE0conn⟩ := multigraph_connect_to_opt e0 G2 d0 sd0 hle0 hC0
    obtain ⟨E1, hE1len, hE1deg, hE1conn⟩ := multigraph_connect_to_opt e1 G2 d1 sd1 hle1 hC1
    refine des_two_faces_of_sep hf G2 ⟨x, hxG2⟩ S E0 E1
      hSlen hE0len hE1len (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      (fun a ha hCa i hi c hc => hE0conn a ha hCa i (by simpa [hE0deg i] using hi) c hc)
      (fun a ha hCa i hi c hc => hE1conn a ha hCa i (by simpa [hE1deg i] using hi) c hc)
      (Or.inl hxG2)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨huG2, huG2⟩
      · exact hS0sub p hp'
    · intro i hi; rw [hSdeg i, if_pos hi]; omega
    · intro i; rw [hSdeg i]; split_ifs <;> decide
    · intro a ha; exact hS0conn a fun p hp => ha p (List.mem_cons_of_mem _ hp)
    · intro i
      rw [hSdeg i, hE0deg i, hE1deg i]
      by_cases hi : i ∈ G2
      · have hdi : 2 ≤ d i := (mem_filter.mp hi).2
        have hniA0 : i ∉ A0 := fun h => by have := (mem_filter.mp (hA0sub h)).2; omega
        have hniA1 : i ∉ A1 := fun h => by have := (mem_filter.mp (sdiff_subset h)).2; omega
        have := hdC i
        by_cases hiu : i = u
        · subst hiu
          simp only [d0, d1, drem, hi, hniA0, hniA1, ↓reduceIte, add_zero] at this ⊢
          omega
        · simp only [d0, d1, drem, hi, hniA0, hniA1, hiu, ↓reduceIte, add_zero] at this ⊢
          omega
      · have hiG1 : i ∈ G1 := by
          simp only [G2, G1, mem_filter, mem_univ, true_and] at hi ⊢
          have := hd i; omega
        have hdi1 : d i = 1 := (mem_filter.mp hiG1).2
        have hiu : i ≠ u := fun h => hi (h ▸ huG2)
        have h0c := hd0C_off i hi
        have h1c := hd1C_off i hi
        by_cases hA0 : i ∈ A0
        · have hniA1 : i ∉ A1 := fun h => (mem_sdiff.mp h).2 hA0
          simp [d0, d1, hi, hiu, h0c, h1c, hA0, hniA1, hdi1]
        · have hiA1 : i ∈ A1 := mem_sdiff.mpr ⟨hiG1, hA0⟩
          simp [d0, d1, hi, hiu, h0c, h1c, hA0, hiA1, hdi1]
    · intro i hi
      rw [hE0deg i, hE1deg i]
      have h0c := hd0C_off i hi
      have h1c := hd1C_off i hi
      by_cases hA0 : i ∈ A0
      · exact Or.inr (by simp [d1, h1c, show i ∉ A1 from fun h => (mem_sdiff.mp h).2 hA0])
      · exact Or.inl (by simp [d0, h0c, hA0])
  -- Subcase 3b-ii: ∀ i ∈ G2, d i ≤ 3 (hence g ≥ 6)
  push Not at hge4
  have hg6 : 6 ≤ g := by
    have hle1 : ∑ i ∈ G2, (d i - 2) ≤ G2.card := by
      calc ∑ i ∈ G2, (d i - 2) ≤ ∑ _i ∈ G2, 1 :=
            Finset.sum_le_sum fun i hi => by have := hge4 i hi; omega
        _ = G2.card := by simp
    omega
  have hex_w : ∃ w ∈ G2, w ≠ x := by
    have hne : (G2.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxG2]; omega)
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, mem_of_mem_erase hw, ne_of_mem_erase hw⟩
  obtain ⟨w, hwG2, hwx⟩ := hex_w
  have hdw2 : 2 ≤ d w := (mem_filter.mp hwG2).2
  have hdw3 : d w ≤ 3 := by have := hge4 w hwG2; omega
  let C' := G2.erase w
  have hxC' : x ∈ C' := mem_erase.mpr ⟨hwx.symm, hxG2⟩
  have hC'card : C'.card = g - 1 := Finset.card_erase_of_mem hwG2
  obtain ⟨S, hSlen, hSdeg, hSsub, hSconn⟩ := cycle_of_finset C' ⟨x, hxC'⟩
  let e0 := (a - g + 1) / 2
  let e1 := (b - g + 1) / 2
  have he1_ge2 : 2 ≤ e1 := by omega
  let k0 := min n1 e0
  let k1 := n1 - k0
  have hk0_le_n1 : k0 ≤ n1 := Nat.min_le_left _ _
  have hk0_le_e0 : k0 ≤ e0 := Nat.min_le_right _ _
  have hk1_le_e1 : k1 + 2 ≤ e1 := by omega
  obtain ⟨A0, hA0sub, hA0card⟩ := Finset.exists_subset_card_eq hk0_le_n1
  let A1 := G1 \ A0
  have hA1card : A1.card = k1 := by rw [Finset.card_sdiff_of_subset hA0sub, hA0card]
  let drem : Fin n → ℕ := fun i => if i ∈ C' then d i - 2 else 0
  have sdrem : ∑ i, drem i = (2 * e0 - k0) + (2 * e1 - k1 - d w) := by
    have h1 : ∑ i, drem i = ∑ i ∈ C', (d i - 2) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h2 := Finset.add_sum_erase G2 (fun i => d i - 2) hwG2
    change (d w - 2) + ∑ i ∈ C', (d i - 2) = ∑ i ∈ G2, (d i - 2) at h2
    have he0_def : 2 * e0 = a - g + 1 := by omega
    have he1_def : 2 * e1 = b - g + 1 := by omega
    omega
  obtain ⟨d0C, d1C, hdC, hs0C, hs1C⟩ := split_nat_fn (2 * e0 - k0) (2 * e1 - k1 - d w) drem sdrem
  have hd0C_off : ∀ i, i ∉ C' → d0C i = 0 := fun i hi => by
    have := hdC i; simp [drem, hi] at this; omega
  have hd1C_off : ∀ i, i ∉ C' → d1C i = 0 := fun i hi => by
    have := hdC i; simp [drem, hi] at this; omega
  let d0 : Fin n → ℕ := fun i => d0C i + if i ∈ A0 then 1 else 0
  let d1 : Fin n → ℕ := fun i => d1C i + (if i = w then d w else 0) + if i ∈ A1 then 1 else 0
  have sd0 : ∑ i, d0 i = 2 * e0 := by
    rw [Finset.sum_add_distrib, hs0C, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      smul_eq_mul, mul_one, hA0card]
    omega
  have sd1 : ∑ i, d1 i = 2 * e1 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs1C, Finset.sum_ite_eq', if_pos (mem_univ w),
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one, hA1card]
    omega
  have hle0 : (univ.filter fun i => i ∉ C' ∧ 0 < d0 i).card ≤ e0 := by
    have hsub : (univ.filter fun i => i ∉ C' ∧ 0 < d0 i) ⊆ A0 := by
      intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
      by_contra hni; have := hd0C_off i hi.1; simp [d0, hni, this] at hi
    exact (Finset.card_le_card hsub).trans (by omega)
  have hle1 : (univ.filter fun i => i ∉ C' ∧ 0 < d1 i).card ≤ e1 := by
    have hsub : (univ.filter fun i => i ∉ C' ∧ 0 < d1 i) ⊆ insert w A1 := by
      intro i hi; simp only [mem_filter, mem_univ, true_and, mem_insert] at hi ⊢
      by_cases hiw : i = w
      · exact Or.inl hiw
      · right; by_contra hni; have := hd1C_off i hi.1; simp [d1, hiw, hni, this] at hi
    have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le w A1)
    omega
  have hC0 : (∃ i, i ∉ C' ∧ 0 < d0 i) → ∃ c ∈ C', 0 < d0 c := by
    rintro ⟨i, hiC', hi0⟩
    have hiA0 : i ∈ A0 := by
      by_contra hni; have := hd0C_off i hiC'; simp [d0, hni, this] at hi0
    have hk0pos : 0 < k0 := by rw [← hA0card]; exact Finset.card_pos.mpr ⟨i, hiA0⟩
    have hpos : ∃ c : Fin n, 0 < d0C c := by
      by_contra! hall
      have h0 : ∑ j, d0C j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
      omega
    obtain ⟨c, hc⟩ := hpos
    have hcC' : c ∈ C' := by by_contra hni; have := hd0C_off c hni; omega
    exact ⟨c, hcC', by simp [d0]; omega⟩
  have hC1 : (∃ i, i ∉ C' ∧ 0 < d1 i) → ∃ c ∈ C', 0 < d1 c := by
    intro _
    have hpos : ∃ c : Fin n, 0 < d1C c := by
      by_contra! hall
      have h0 : ∑ j, d1C j = 0 := Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
      omega
    obtain ⟨c, hc⟩ := hpos
    have hcC' : c ∈ C' := by by_contra hni; have := hd1C_off c hni; omega
    exact ⟨c, hcC', by simp [d1]; omega⟩
  obtain ⟨E0, hE0len, hE0deg, hE0conn⟩ := multigraph_connect_to_opt e0 C' d0 sd0 hle0 hC0
  obtain ⟨E1, hE1len, hE1deg, hE1conn⟩ := multigraph_connect_to_opt e1 C' d1 sd1 hle1 hC1
  refine des_two_faces_of_sep hf C' ⟨x, hxC'⟩ S E0 E1
    (hSlen.trans hC'card) hE0len hE1len (by omega) (by omega) (by omega)
    hSsub (fun i hi => by rw [hSdeg i, if_pos hi]; omega)
    (fun i => by rw [hSdeg i]; split_ifs <;> decide)
    hSconn ?_ ?_
    (fun a ha hCa i hi c hc => hE0conn a ha hCa i (by simpa [hE0deg i] using hi) c hc)
    (fun a ha hCa i hi c hc => hE1conn a ha hCa i (by simpa [hE1deg i] using hi) c hc)
    (Or.inl hxC')
  · intro i
    rw [hSdeg i, hE0deg i, hE1deg i]
    by_cases hi : i ∈ C'
    · have hiG2 : i ∈ G2 := mem_of_mem_erase hi
      have hiw : i ≠ w := ne_of_mem_erase hi
      have hdi : 2 ≤ d i := (mem_filter.mp hiG2).2
      have hniA0 : i ∉ A0 := fun h => by have := (mem_filter.mp (hA0sub h)).2; omega
      have hniA1 : i ∉ A1 := fun h => by have := (mem_filter.mp (sdiff_subset h)).2; omega
      have := hdC i
      simp only [d0, d1, drem, hi, hiw, hniA0, hniA1, ↓reduceIte, add_zero] at this ⊢
      omega
    · have h0c := hd0C_off i hi
      have h1c := hd1C_off i hi
      by_cases hiw : i = w
      · rw [hiw]
        have hniA0 : w ∉ A0 := fun h => by have := (mem_filter.mp (hA0sub h)).2; omega
        have hniA1 : w ∉ A1 := fun h => by have := (mem_filter.mp (sdiff_subset h)).2; omega
        simp [d0, d1, hiw ▸ hi, hiw ▸ h0c, hiw ▸ h1c, hniA0, hniA1]
      · have hiG1 : i ∈ G1 := by
          have hniG2 : i ∉ G2 := fun h => hi (mem_erase.mpr ⟨hiw, h⟩)
          simp only [G2, G1, mem_filter, mem_univ, true_and] at hniG2 ⊢
          have := hd i; omega
        have hdi1 : d i = 1 := (mem_filter.mp hiG1).2
        by_cases hA0 : i ∈ A0
        · have hniA1 : i ∉ A1 := fun h => (mem_sdiff.mp h).2 hA0
          simp [d0, d1, hi, hiw, h0c, h1c, hA0, hniA1, hdi1]
        · have hiA1 : i ∈ A1 := mem_sdiff.mpr ⟨hiG1, hA0⟩
          simp [d0, d1, hi, hiw, h0c, h1c, hA0, hiA1, hdi1]
  · intro i hi
    rw [hE0deg i, hE1deg i]
    have h0c := hd0C_off i hi
    have h1c := hd1C_off i hi
    by_cases hiw : i = w
    · rw [hiw]
      have hniA0 : w ∉ A0 := fun h => by have := (mem_filter.mp (hA0sub h)).2; omega
      exact Or.inl (by simp [d0, hiw ▸ h0c, hniA0])
    · by_cases hA0 : i ∈ A0
      · exact Or.inr (by simp [d1, h1c, hiw, show i ∉ A1 from fun h => (mem_sdiff.mp h).2 hA0])
      · exact Or.inl (by simp [d0, h0c, hA0])

end TwoFaces

/-! ## Section 3: High-degree bounded instances (`∀ i ≠ x, 7 ≤ d i` and `∀ j ≠ y, 7 ≤ t j`) -/

section HighDegree

private theorem clean_keep {V : Type} [DecidableEq V] (I : Finset V) (d : V → ℕ) (x : V)
    (hx : x ∉ I) (hd0 : ∀ i, i ≠ x → i ∉ I → d i = 0) (v : ℕ) :
    (∀ i, i ≠ x → i ∉ I → Function.update d x v i = 0) ∧
    (∀ i ∈ I, Function.update d x v i = d i) ∧
    (∑ i ∈ I, Function.update d x v i = ∑ i ∈ I, d i) := by
  refine ⟨fun i hix hiI => by rw [Function.update_of_ne hix]; exact hd0 i hix hiI,
    fun i hi => Function.update_of_ne (fun (h : i = x) => hx (h ▸ hi)) _ _, ?_⟩
  exact Finset.sum_congr rfl fun i hi => Function.update_of_ne (fun (h : i = x) => hx (h ▸ hi)) _ _

private theorem clean_erase {V : Type} [DecidableEq V] (I : Finset V) (d : V → ℕ) (x u : V)
    (hu : u ∈ I) (hx : x ∉ I) (hd0 : ∀ i, i ≠ x → i ∉ I → d i = 0) (v : ℕ) :
    (∀ i, i ≠ u → i ∉ I.erase u → Function.update (Function.update d x 0) u v i = 0) ∧
    (∀ i ∈ I.erase u, Function.update (Function.update d x 0) u v i = d i) ∧
    (∑ i ∈ I.erase u, Function.update (Function.update d x 0) u v i + d u = ∑ i ∈ I, d i) ∧
    (I.erase u).card + 1 = I.card := by
  have heq : ∀ i ∈ I.erase u, Function.update (Function.update d x 0) u v i = d i := fun i hi => by
    rw [Function.update_of_ne (ne_of_mem_erase hi),
      Function.update_of_ne (fun (h : i = x) => hx (h ▸ mem_of_mem_erase hi))]
  refine ⟨fun i hiu hiI => ?_, heq, ?_, ?_⟩
  · rw [Function.update_of_ne hiu]
    by_cases hix : i = x
    · rw [hix, Function.update_self]
    · rw [Function.update_of_ne hix]
      exact hd0 i hix fun hi => hiI (mem_erase.mpr ⟨hiu, hi⟩)
  · rw [Finset.sum_congr rfl heq, Finset.sum_erase_add _ _ hu]
  · have := Finset.card_erase_of_mem hu
    have := Finset.card_pos.mpr ⟨u, hu⟩
    omega

private theorem budget_induction_high {V F : Type} [DecidableEq V] [DecidableEq F]
    (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Pbase : ∀ (d : V → ℕ) (t : F → ℕ) (x : V) (y : F),
      (∀ i, i ≠ x → d i = 0) → (∀ j, j ≠ y → t j = 0) →
      0 < d x → d x = t y → Even (d x) → P d t x y)
    (Prow : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y : F) (c : ℕ),
      x ≠ u → 0 < d x → c = 2 - d x % 2 → c < d u → d x + c < t y →
      P (Function.update (Function.update d x 0) u (d u - c))
        (Function.update t y (t y - (d x + c))) u y →
      P d t x y ∧ P d t u y)
    (Pcol : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x : V) (c : ℕ),
      y ≠ w → 0 < t y → c = 2 - t y % 2 → c < t w → t y + c < d x →
      P (Function.update d x (d x - (t y + c)))
        (Function.update (Function.update t y 0) w (t w - c)) x w →
      P d t x y ∧ P d t x w)
    (Psq : ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y w : F),
      x ≠ u → y ≠ w → 2 ≤ d x → d x ≤ t y → t y ≤ d x + (2 - d x % 2) →
      7 ≤ d u → 7 ≤ t w →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → d x + a = t y + b → Even (d x + a) →
        P (Function.update (Function.update d x 0) u (d u - a))
          (Function.update (Function.update t y 0) w (t w - b)) u w) →
      P d t x y)
    (PsqT : ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x u : V),
      y ≠ w → x ≠ u → 2 ≤ t y → t y ≤ d x → d x ≤ t y + (2 - t y % 2) →
      7 ≤ t w → 7 ≤ d u →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → t y + a = d x + b → Even (t y + a) →
        P (Function.update (Function.update d x 0) u (d u - b))
          (Function.update (Function.update t y 0) w (t w - a)) u w) →
      P d t x y)
    (N : ℕ) (I : Finset V) (J : Finset F) (d : V → ℕ) (t : F → ℕ) (x : V) (y : F)
    (hN : I.card + J.card = N) (hx : x ∉ I) (hy : y ∉ J)
    (hd0 : ∀ i, i ≠ x → i ∉ I → d i = 0) (ht0 : ∀ j, j ≠ y → j ∉ J → t j = 0)
    (hI7 : ∀ i ∈ I, 7 ≤ d i) (hJ7 : ∀ j ∈ J, 7 ≤ t j)
    (hd : 0 < d x) (ht : 0 < t y)
    (hr : 3 ≤ d x ∨ 3 ≤ t y ∨ (2 ≤ d x ∧ 2 ≤ t y))
    (s : ℕ) (sd : d x + (∑ i ∈ I, d i) = s) (st : t y + (∑ j ∈ J, t j) = s)
    (hs : Even s) :
    P d t x y := by
  induction N using Nat.strong_induction_on generalizing I J d t x y s with
  | h N ih =>
    rw [Nat.even_iff] at hs
    have hdx_le : d x ≤ s := by omega
    have hty_le : t y ≤ s := by omega
    by_cases he : s = d x ∧ s = t y
    · have hi : I = ∅ := by
        by_contra h
        obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h
        have := single_le_sum (f := d) (fun a _ => Nat.zero_le _) hi
        have := hI7 i hi
        omega
      have hj : J = ∅ := by
        by_contra h
        obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr h
        have := single_le_sum (f := t) (fun a _ => Nat.zero_le _) hj
        have := hJ7 j hj
        omega
      apply Pbase d t x y (fun i h => hd0 i h (by simp [hi])) (fun j h => ht0 j h (by simp [hj])) hd
      · omega
      · rw [Nat.even_iff]; omega
    rcases le_total (d x) (t y) with hle | hle
    · have hds : d x < s := by omega
      have hIne : I.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        simp [h] at sd; omega
      obtain ⟨i, hi⟩ := hIne
      have hdi := hI7 i hi
      have hix : x ≠ i := fun h => hx (h ▸ hi)
      let c := 2 - d x % 2
      have hc_def : c = 2 - d x % 2 := rfl
      by_cases hf : d x + c < t y
      · obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_erase I d x i hi hx hd0 (d i - c)
        obtain ⟨ht1, ht2, ht3⟩ := clean_keep J t y hy ht0 (t y - (d x + c))
        refine (Prow d t x i y c hix hd rfl (by omega) hf ?_).1
        refine ih ((I.erase i).card + J.card) (by omega) (I.erase i) J _ _ i y rfl
          (notMem_erase _ _) hy hd1 ht1
          (fun a hm => (hd2 a hm).symm ▸ hI7 _ (mem_of_mem_erase hm))
          (fun a hm => (ht2 a hm).symm ▸ hJ7 _ hm)
          ?_ ?_ ?_ (s - (d x + c)) ?_ ?_ ?_
        all_goals (simp only [Function.update_self, Nat.even_iff]; omega)
      · have hts : t y < s := by
          have := single_le_sum (f := d) (fun a _ => Nat.zero_le _) hi
          omega
        have hJne : J.Nonempty := by
          by_contra h
          rw [not_nonempty_iff_eq_empty] at h
          simp [h] at st; omega
        obtain ⟨j, hj⟩ := hJne
        have htj := hJ7 j hj
        have hjy : y ≠ j := fun h => hy (h ▸ hj)
        apply Psq d t x i y j hix hjy (by omega) hle (by omega) hdi htj
        intro a b ha hb hab hev
        rw [Nat.even_iff] at hev
        obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_erase I d x i hi hx hd0 (d i - a)
        obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_erase J t y j hj hy ht0 (t j - b)
        refine ih ((I.erase i).card + (J.erase j).card) (by omega) (I.erase i) (J.erase j) _ _ i j rfl
          (notMem_erase _ _) (notMem_erase _ _) hd1 ht1
          (fun z hm => (hd2 z hm).symm ▸ hI7 _ (mem_of_mem_erase hm))
          (fun z hm => (ht2 z hm).symm ▸ hJ7 _ (mem_of_mem_erase hm))
          ?_ ?_ ?_ (s - (d x + a)) ?_ ?_ ?_
        all_goals (simp only [Function.update_self, Nat.even_iff]; omega)
    · have hts : t y < s := by omega
      have hJne : J.Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty] at h
        simp [h] at st; omega
      obtain ⟨j, hj⟩ := hJne
      have htj := hJ7 j hj
      have hjy : y ≠ j := fun h => hy (h ▸ hj)
      let c := 2 - t y % 2
      have hc_def : c = 2 - t y % 2 := rfl
      by_cases hf : t y + c < d x
      · obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_erase J t y j hj hy ht0 (t j - c)
        obtain ⟨hd1, hd2, hd3⟩ := clean_keep I d x hx hd0 (d x - (t y + c))
        refine (Pcol t d y j x c hjy ht rfl (by omega) hf ?_).1
        refine ih (I.card + (J.erase j).card) (by omega) I (J.erase j) _ _ x j rfl
          hx (notMem_erase _ _) hd1 ht1
          (fun a hm => (hd2 a hm).symm ▸ hI7 _ hm)
          (fun a hm => (ht2 a hm).symm ▸ hJ7 _ (mem_of_mem_erase hm))
          ?_ ?_ ?_ (s - (t y + c)) ?_ ?_ ?_
        all_goals (simp only [Function.update_self, Nat.even_iff]; omega)
      · have hds : d x < s := by
          have := single_le_sum (f := t) (fun a _ => Nat.zero_le _) hj
          omega
        have hIne : I.Nonempty := by
          by_contra h
          rw [not_nonempty_iff_eq_empty] at h
          simp [h] at sd; omega
        obtain ⟨i, hi⟩ := hIne
        have hdi := hI7 i hi
        have hix : x ≠ i := fun h => hx (h ▸ hi)
        apply PsqT t d y j x i hjy hix (by omega) hle (by omega) htj hdi
        intro a b ha hb hab hev
        rw [Nat.even_iff] at hev
        obtain ⟨ht1, ht2, ht3, ht4⟩ := clean_erase J t y j hj hy ht0 (t j - a)
        obtain ⟨hd1, hd2, hd3, hd4⟩ := clean_erase I d x i hi hx hd0 (d i - b)
        refine ih ((I.erase i).card + (J.erase j).card) (by omega) (I.erase i) (J.erase j) _ _ i j rfl
          (notMem_erase _ _) (notMem_erase _ _) hd1 ht1
          (fun z hm => (hd2 z hm).symm ▸ hI7 _ (mem_of_mem_erase hm))
          (fun z hm => (ht2 z hm).symm ▸ hJ7 _ (mem_of_mem_erase hm))
          ?_ ?_ ?_ (s - (t y + a)) ?_ ?_ ?_
        all_goals (simp only [Function.update_self, Nat.even_iff]; omega)

private theorem start_map {V F : Type} [DecidableEq V] [DecidableEq F]
    (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Q : (V → ℕ) → (F → ℕ) → (V → F → Prop) → Prop)
    (root : ∀ d t x y, P d t x y ↔ ∃ S, Q d t S ∧ S x y)
    (add : ∀ {d t S} (u x : V) (w y : F) (k : ℕ), Q d t S →
      S u w → (d x = 0 ∨ S x w) → (t y = 0 ∨ S u y) → (u = x ∨ w = y ∨ Even k) →
      ∀ S' : V → F → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = x then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = y then k else 0)) S')
    (Qstart : ∀ (x : V) (y : F),
      Q (fun i => if i = x then 2 else 0) (fun j => if j = y then 2 else 0)
        (fun i j => i = x ∧ j = y))
    (d : V → ℕ) (t : F → ℕ) (x : V) (y : F)
    (hd : ∀ i, i ≠ x → d i = 0) (ht : ∀ j, j ≠ y → t j = 0)
    (hpos : 0 < d x) (he : d x = t y) (hv : Even (d x)) : P d t x y := by
  obtain ⟨k, hk⟩ := hv
  let S := fun (i : V) (j : F) => i = x ∧ j = y
  have hs : S x y := ⟨rfl, rfl⟩
  have h := add x x y y (k - 1) (Qstart x y) hs (.inr hs) (.inr hs) (.inl rfl)
    S (fun _ _ a => .inl a)
  refine (root _ _ _ _).mpr ⟨S, ?_, hs⟩
  convert h using 1
  · funext i
    by_cases hi : i = x
    · simp [hi]; omega
    · simp [hi, hd i hi]
  · funext j
    by_cases hj : j = y
    · simp [hj]; omega
    · simp [hj, ht j hj]

private theorem attach_row {V F : Type} [DecidableEq V] [DecidableEq F]
    (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Q : (V → ℕ) → (F → ℕ) → (V → F → Prop) → Prop)
    (root : ∀ d t x y, P d t x y ↔ ∃ S, Q d t S ∧ S x y)
    (add : ∀ {d t S} (u x : V) (w y : F) (k : ℕ), Q d t S →
      S u w → (d x = 0 ∨ S x w) → (t y = 0 ∨ S u y) → (u = x ∨ w = y ∨ Even k) →
      ∀ S' : V → F → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = x then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = y then k else 0)) S') :
    ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y : F) (c : ℕ),
      x ≠ u → 0 < d x → c = 2 - d x % 2 → c < d u → d x + c < t y →
      P (Function.update (Function.update d x 0) u (d u - c))
        (Function.update t y (t y - (d x + c))) u y →
      P d t x y ∧ P d t u y := by
  intro d t x u y c hxu hx hc hu hy prev
  obtain ⟨S, h, hS⟩ := (root _ _ _ _).mp prev
  let B := fun i j => (i = u ∨ i = x) ∧ j = y
  have hB : B x y := ⟨.inr rfl, rfl⟩
  have h1 := add u x y y c h hS (.inl (by simp [hxu])) (.inr hS) (.inr (.inl rfl))
    B (fun i j hij => .inr ⟨by omega, hij.1, .inl hij.2⟩)
  let k := (d x - c) / 2
  have hk : c + k + k = d x := by unfold k; omega
  have h2 := add x x y y k h1 hB (.inr hB) (.inr hB) (.inl rfl)
    B (fun _ _ a => .inl a)
  have h3 : Q d t B := by
    convert h2 using 1
    · funext i
      by_cases hi : i = x
      · simp [hi, hxu]; omega
      by_cases hi' : i = u
      · simp [hi', Ne.symm hxu]; omega
      simp [hi, hi']
    · funext j
      by_cases hj : j = y
      · simp [hj]; omega
      simp [hj]
  exact ⟨(root _ _ _ _).mpr ⟨B, h3, hB⟩, (root _ _ _ _).mpr ⟨B, h3, ⟨.inl rfl, rfl⟩⟩⟩

private theorem attach_square {V F : Type} [DecidableEq V] [DecidableEq F]
    (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Q : (V → ℕ) → (F → ℕ) → (V → F → Prop) → Prop)
    (root : ∀ d t x y, P d t x y ↔ ∃ S, Q d t S ∧ S x y)
    (add : ∀ {d t S} (u x : V) (w y : F) (k : ℕ), Q d t S →
      S u w → (d x = 0 ∨ S x w) → (t y = 0 ∨ S u y) → (u = x ∨ w = y ∨ Even k) →
      ∀ S' : V → F → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = x then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = y then k else 0)) S') :
    ∀ (d : V → ℕ) (t : F → ℕ) (x u : V) (y w : F),
      x ≠ u → y ≠ w → 2 ≤ d x → d x ≤ t y → t y ≤ d x + (2 - d x % 2) →
      7 ≤ d u → 7 ≤ t w →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → d x + a = t y + b → Even (d x + a) →
        P (Function.update (Function.update d x 0) u (d u - a))
          (Function.update (Function.update t y 0) w (t w - b)) u w) →
      P d t x y := by
  intro d t x u y w hxu hyw hx hle hgap hu hw prev
  let p := d x % 2
  let q := t y % 2
  let r := t y / 2 - d x / 2
  let k := d x / 2 - 1
  let a := 2 + p + q + q + r + r
  let b := 2 + p + p + q
  have hh : a ≤ 5 ∧ b ≤ 5 ∧ d x + a = t y + b ∧ Even (d x + a) ∧
      d x = 2 + p + k + k ∧ t y = 2 + q + r + r + k + k := by
    rw [Nat.even_iff]
    unfold a b p q r k
    omega
  obtain ⟨ha, hb, hab, hev, hk, hr⟩ := hh
  obtain ⟨S, h, hS⟩ := (root _ _ _ _).mp (prev a b ha hb hab hev)
  let B := fun i j => (i = u ∨ i = x) ∧ (j = w ∨ j = y)
  have h1 := add u x w y 2 h hS (.inl (by simp [hxu])) (.inl (by simp [hyw]))
    (.inr (.inr (by decide))) B (fun _ _ a => .inr ⟨by decide, a⟩)
  have huw : B u w := ⟨.inl rfl, .inl rfl⟩
  have hxw : B x w := ⟨.inr rfl, .inl rfl⟩
  have huy : B u y := ⟨.inl rfl, .inr rfl⟩
  have hxy : B x y := ⟨.inr rfl, .inr rfl⟩
  have h2 := add u x w w p h1 huw (.inr hxw) (.inr huw) (.inr (.inl rfl))
    B (fun _ _ a => .inl a)
  have h3 := add u u w y q h2 huw (.inr huw) (.inr huy) (.inl rfl)
    B (fun _ _ a => .inl a)
  have h4 := add u u y y r h3 huy (.inr huy) (.inr huy) (.inl rfl)
    B (fun _ _ a => .inl a)
  have h5 := add x x y y k h4 hxy (.inr hxy) (.inr hxy) (.inl rfl)
    B (fun _ _ a => .inl a)
  refine (root _ _ _ _).mpr ⟨B, ?_, hxy⟩
  convert h5 using 1
  · funext i
    by_cases hi : i = x
    · simp [hi, hxu]; omega
    by_cases hi' : i = u
    · simp [hi', Ne.symm hxu]; unfold a at *; omega
    simp [hi, hi']
  · funext j
    by_cases hj : j = y
    · simp [hj, hyw]; omega
    by_cases hj' : j = w
    · simp [hj', Ne.symm hyw]; unfold b at *; omega
    simp [hj, hj']

private theorem attach_duals {V F : Type} [DecidableEq V] [DecidableEq F]
    (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Q : (V → ℕ) → (F → ℕ) → (V → F → Prop) → Prop)
    (root : ∀ d t x y, P d t x y ↔ ∃ S, Q d t S ∧ S x y)
    (add : ∀ {d t S} (u x : V) (w y : F) (k : ℕ), Q d t S →
      S u w → (d x = 0 ∨ S x w) → (t y = 0 ∨ S u y) → (u = x ∨ w = y ∨ Even k) →
      ∀ S' : V → F → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = x then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = y then k else 0)) S') :
    ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x : V) (c : ℕ),
      y ≠ w → 0 < t y → c = 2 - t y % 2 → c < t w → t y + c < d x →
      P (Function.update d x (d x - (t y + c)))
        (Function.update (Function.update t y 0) w (t w - c)) x w →
      P d t x y ∧ P d t x w := by
  apply attach_row (fun t d y x => P d t x y) (fun t d S => Q d t (fun i j => S j i))
  · intro t d y x
    rw [root]
    exact ⟨fun ⟨S, h, g⟩ => ⟨fun i j => S j i, h, g⟩, fun ⟨S, h, g⟩ => ⟨fun i j => S j i, h, g⟩⟩
  · intro t d S w y u x k h hs ht hd he S' hS'
    apply add u x w y k h hs hd ht (by tauto)
    intro i j hij
    specialize hS' j i hij
    exact hS'.imp_right fun a => ⟨a.1, a.2.2, a.2.1⟩

private theorem attach_dual_square {V F : Type} [DecidableEq V] [DecidableEq F]
    (P : (V → ℕ) → (F → ℕ) → V → F → Prop)
    (Q : (V → ℕ) → (F → ℕ) → (V → F → Prop) → Prop)
    (root : ∀ d t x y, P d t x y ↔ ∃ S, Q d t S ∧ S x y)
    (add : ∀ {d t S} (u x : V) (w y : F) (k : ℕ), Q d t S →
      S u w → (d x = 0 ∨ S x w) → (t y = 0 ∨ S u y) → (u = x ∨ w = y ∨ Even k) →
      ∀ S' : V → F → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = x) ∧ (j = w ∨ j = y))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = x then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = y then k else 0)) S') :
    ∀ (t : F → ℕ) (d : V → ℕ) (y w : F) (x u : V),
      y ≠ w → x ≠ u → 2 ≤ t y → t y ≤ d x → d x ≤ t y + (2 - t y % 2) →
      7 ≤ t w → 7 ≤ d u →
      (∀ a b : ℕ, a ≤ 5 → b ≤ 5 → t y + a = d x + b → Even (t y + a) →
        P (Function.update (Function.update d x 0) u (d u - b))
          (Function.update (Function.update t y 0) w (t w - a)) u w) →
      P d t x y := by
  apply attach_square (fun t d y x => P d t x y) (fun t d S => Q d t (fun i j => S j i))
  · intro t d y x
    rw [root]
    exact ⟨fun ⟨S, h, g⟩ => ⟨fun i j => S j i, h, g⟩, fun ⟨S, h, g⟩ => ⟨fun i j => S j i, h, g⟩⟩
  · intro t d S w y u x k h hs ht hd he S' hS'
    apply add u x w y k h hs hd ht (by tauto)
    intro i j hij
    specialize hS' j i hij
    exact hS'.imp_right fun a => ⟨a.1, a.2.2, a.2.1⟩

private theorem list_sum_vdeg {n m : ℕ} (L : List ((Fin n × Fin n) × (Fin m × Fin m))) :
    (∑ i : Fin n, (L.map fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)).sum) =
      2 * L.length := by
  induction L with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have h1 : (∑ i : Fin n, if r.1.1 = i then 1 else 0) = 1 := by simp
    have h2 : (∑ i : Fin n, if r.1.2 = i then 1 else 0) = 1 := by simp
    omega

private theorem des_high_deg {n m e : ℕ} (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (hd : ∀ i, 0 < d i) (ht : ∀ j, 0 < t j)
    (sd : ∑ i, d i = 2 * e) (st : ∑ j, t j = 2 * e)
    (hdx : 2 ≤ d x) (hty : 2 ≤ t y)
    (hI7 : ∀ i, i ≠ x → 7 ≤ d i) (hJ7 : ∀ j, j ≠ y → 7 ≤ t j) :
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
      ∃ k b c, V k b = x ∧ F k c = y := by
  let Q : (Fin n → ℕ) → (Fin m → ℕ) → (Fin n → Fin m → Prop) → Prop := fun d t S =>
    ∃ (L : List ((Fin n × Fin n) × (Fin m × Fin m))) (C : Fin n → Fin m → Prop),
      (∀ i j, S i j → C i j) ∧
      (∀ i, (L.map fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)).sum = d i) ∧
      (∀ j, (L.map fun r => (if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0)).sum = t j) ∧
      (∀ i j, Even (L.map fun r =>
        ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
        ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).sum) ∧
      (∀ r ∈ L, C r.1.1 r.2.1 ∧ C r.1.1 r.2.2 ∧ C r.1.2 r.2.1 ∧ C r.1.2 r.2.2) ∧
      (∀ i j, C i j → ∃ r ∈ L, (r.1.1 = i ∨ r.1.2 = i) ∧ (r.2.1 = j ∨ r.2.2 = j)) ∧
      (∀ g : Fin n → Fin m → Bool,
        (∀ r ∈ L, g r.1.1 r.2.1 = g r.1.1 r.2.2 ∧ g r.1.2 r.2.1 = g r.1.2 r.2.2) →
        ∀ i j j', C i j → C i j' → g i j = g i j') ∧
      (∀ g : Fin n → Fin m → Bool,
        (∀ r ∈ L, g r.1.1 r.2.1 = g r.1.2 r.2.1 ∧ g r.1.1 r.2.2 = g r.1.2 r.2.2) →
        ∀ j i i', C i j → C i' j → g i j = g i' j) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool),
        (∀ r ∈ L, a r.1.1 = b r.2.1 ∧ a r.1.1 = b r.2.2 ∧ a r.1.2 = b r.2.1 ∧ a r.1.2 = b r.2.2) →
        ∀ i j i' j', C i j → C i' j' → a i = a i')
  let P : (Fin n → ℕ) → (Fin m → ℕ) → Fin n → Fin m → Prop := fun d t x y =>
    ∃ S, Q d t S ∧ S x y
  have hQstart : ∀ (x0 : Fin n) (y0 : Fin m),
      Q (fun i => if i = x0 then 2 else 0) (fun j => if j = y0 then 2 else 0)
        (fun i j => i = x0 ∧ j = y0) := by
    intro x0 y0
    refine ⟨[((x0, x0), (y0, y0))], fun i j => i = x0 ∧ j = y0,
      fun _ _ h => h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases h : i = x0 <;> simp [h, eq_comm]
    · intro j; by_cases h : j = y0 <;> simp [h, eq_comm]
    · intro i j; by_cases hi : x0 = i <;> by_cases hj : y0 = j <;> simp [hi, hj]; decide
    · intro r hr; simp at hr; rw [hr]; exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · intro i j ⟨hi, hj⟩; exact ⟨((x0, x0), (y0, y0)), List.mem_cons_self .., Or.inl hi.symm, Or.inl hj.symm⟩
    · intro g _ i j j' ⟨_, hj⟩ ⟨_, hj'⟩; rw [hj, hj']
    · intro g _ j i i' ⟨hi, _⟩ ⟨hi', _⟩; rw [hi, hi']
    · intro a b _ i j i' j' ⟨hi, _⟩ ⟨hi', _⟩; rw [hi, hi']
  have hadd : ∀ {d t S} (u v : Fin n) (w z : Fin m) (k : ℕ), Q d t S →
      S u w → (d v = 0 ∨ S v w) → (t z = 0 ∨ S u z) → (u = v ∨ w = z ∨ Even k) →
      ∀ S' : Fin n → Fin m → Prop,
        (∀ i j, S' i j → S i j ∨ (0 < k ∧ (i = u ∨ i = v) ∧ (j = w ∨ j = z))) →
        Q (fun i => d i + (if i = u then k else 0) + (if i = v then k else 0))
          (fun j => t j + (if j = w then k else 0) + (if j = z then k else 0)) S' := by
    intro d0 t0 S u v w z k hQ hSuw hdv htz hev S' hS'
    obtain ⟨L, C, hSC, hdL, htL, hevL, hCL, hCmem, hVL, hFL, hGL⟩ := hQ
    let L' := List.replicate k ((u, v), (w, z)) ++ L
    let C' : Fin n → Fin m → Prop := fun i j => C i j ∨ (0 < k ∧ (i = u ∨ i = v) ∧ (j = w ∨ j = z))
    have hCuw : C u w := hSC u w hSuw
    refine ⟨L', C', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h; rcases hS' i j h with h1 | h2
      · exact Or.inl (hSC i j h1)
      · exact Or.inr h2
    · intro i
      simp only [L', List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        smul_eq_mul, hdL i]
      by_cases h1 : i = u <;> by_cases h2 : i = v
      · rw [if_pos h1, if_pos h2, if_pos h1.symm, if_pos h2.symm]; omega
      · rw [if_pos h1, if_neg h2, if_pos h1.symm, if_neg (Ne.symm h2)]; omega
      · rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_pos h2.symm]; omega
      · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; omega
    · intro j
      simp only [L', List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        smul_eq_mul, htL j]
      by_cases h1 : j = w <;> by_cases h2 : j = z
      · rw [if_pos h1, if_pos h2, if_pos h1.symm, if_pos h2.symm]; omega
      · rw [if_pos h1, if_neg h2, if_pos h1.symm, if_neg (Ne.symm h2)]; omega
      · rw [if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_pos h2.symm]; omega
      · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; omega
    · intro i j
      simp only [L', List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
        smul_eq_mul]
      refine Even.add ?_ (hevL i j)
      rcases hev with rfl | rfl | hk
      · by_cases hi : u = i
        · rw [hi]; simp only [↓reduceIte]; exact Even.mul_left (Even.mul_right ⟨1, rfl⟩ _) _
        · simp [hi]
      · by_cases hj : w = j
        · rw [hj]; simp only [↓reduceIte]; exact Even.mul_left (Even.mul_left ⟨1, rfl⟩ _) _
        · simp [hj]
      · exact hk.mul_right _
    · intro r hr
      rcases List.mem_append.mp hr with hr1 | hr2
      · have hk0 : 0 < k := Nat.pos_of_ne_zero (List.mem_replicate.mp hr1).1
        have hreq : r = ((u, v), (w, z)) := List.eq_of_mem_replicate hr1
        rw [hreq]
        exact ⟨Or.inr ⟨hk0, Or.inl rfl, Or.inl rfl⟩, Or.inr ⟨hk0, Or.inl rfl, Or.inr rfl⟩,
               Or.inr ⟨hk0, Or.inr rfl, Or.inl rfl⟩, Or.inr ⟨hk0, Or.inr rfl, Or.inr rfl⟩⟩
      · have := hCL r hr2
        exact ⟨Or.inl this.1, Or.inl this.2.1, Or.inl this.2.2.1, Or.inl this.2.2.2⟩
    · intro i j hij
      rcases hij with h1 | ⟨hk0, hi, hj⟩
      · obtain ⟨r, hr, hr1, hr2⟩ := hCmem i j h1
        exact ⟨r, List.mem_append_right _ hr, hr1, hr2⟩
      · refine ⟨((u, v), (w, z)), List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩), ?_, ?_⟩
        · exact hi.imp Eq.symm Eq.symm
        · exact hj.imp Eq.symm Eq.symm
    · intro g hg i j j' hij hij'
      have hgL : ∀ r ∈ L, g r.1.1 r.2.1 = g r.1.1 r.2.2 ∧ g r.1.2 r.2.1 = g r.1.2 r.2.2 :=
        fun r hr => hg r (List.mem_append_right _ hr)
      by_cases hk0 : k = 0
      · have h1 : C i j := by rcases hij with h | h; exact h; omega
        have h2 : C i j' := by rcases hij' with h | h; exact h; omega
        exact hVL g hgL i j j' h1 h2
      · have hrep : ((u, v), (w, z)) ∈ L' :=
          List.mem_append_left _ (List.mem_replicate.mpr ⟨hk0, rfl⟩)
        have ⟨hgu, hgv⟩ := hg _ hrep
        by_cases hiu : i = u
        · rw [hiu]
          have hto : ∀ j0, C' u j0 → g u j0 = g u w := fun j0 hj0 => by
            rcases hj0 with hc | ⟨_, _, rfl | rfl⟩
            · exact hVL g hgL u j0 w hc hCuw
            · rfl
            · exact hgu.symm
          exact (hto j (hiu ▸ hij)).trans (hto j' (hiu ▸ hij')).symm
        · by_cases hiv : i = v
          · rw [hiv]
            have hto : ∀ j0, C' v j0 → g v j0 = g v w := fun j0 hj0 => by
              rcases hj0 with hc | ⟨_, _, rfl | rfl⟩
              · rcases hdv with h0 | hSvw
                · obtain ⟨r, hr, hr1, _⟩ := hCmem v j0 hc
                  have hpos : 0 < d0 v := by
                    rw [← hdL v]
                    exact Nat.pos_of_ne_zero fun hz => by
                      have := List.sum_eq_zero_iff.mp hz _ (List.mem_map_of_mem hr)
                      rcases hr1 with h | h <;> simp [h] at this
                  omega
                · exact hVL g hgL v j0 w hc (hSC v w hSvw)
              · rfl
              · exact hgv.symm
            exact (hto j (hiv ▸ hij)).trans (hto j' (hiv ▸ hij')).symm
          · have h1 : C i j := by rcases hij with h | ⟨_, h | h, _⟩; exact h; exact absurd h hiu; exact absurd h hiv
            have h2 : C i j' := by rcases hij' with h | ⟨_, h | h, _⟩; exact h; exact absurd h hiu; exact absurd h hiv
            exact hVL g hgL i j j' h1 h2
    · intro g hg j i i' hij hi'j
      have hgL : ∀ r ∈ L, g r.1.1 r.2.1 = g r.1.2 r.2.1 ∧ g r.1.1 r.2.2 = g r.1.2 r.2.2 :=
        fun r hr => hg r (List.mem_append_right _ hr)
      by_cases hk0 : k = 0
      · have h1 : C i j := by rcases hij with h | h; exact h; omega
        have h2 : C i' j := by rcases hi'j with h | h; exact h; omega
        exact hFL g hgL j i i' h1 h2
      · have hrep : ((u, v), (w, z)) ∈ L' :=
          List.mem_append_left _ (List.mem_replicate.mpr ⟨hk0, rfl⟩)
        have ⟨hgw, hgz⟩ := hg _ hrep
        by_cases hjw : j = w
        · rw [hjw]
          have hto : ∀ i0, C' i0 w → g i0 w = g u w := fun i0 hi0 => by
            rcases hi0 with hc | ⟨_, rfl | rfl, _⟩
            · exact hFL g hgL w i0 u hc hCuw
            · rfl
            · exact hgw.symm
          exact (hto i (hjw ▸ hij)).trans (hto i' (hjw ▸ hi'j)).symm
        · by_cases hjz : j = z
          · rw [hjz]
            have hto : ∀ i0, C' i0 z → g i0 z = g u z := fun i0 hi0 => by
              rcases hi0 with hc | ⟨_, rfl | rfl, _⟩
              · rcases htz with h0 | hSuz
                · obtain ⟨r, hr, _, hr2⟩ := hCmem i0 z hc
                  have hpos : 0 < t0 z := by
                    rw [← htL z]
                    exact Nat.pos_of_ne_zero fun hz => by
                      have := List.sum_eq_zero_iff.mp hz _ (List.mem_map_of_mem hr)
                      rcases hr2 with h | h <;> simp [h] at this
                  omega
                · exact hFL g hgL z i0 u hc (hSC u z hSuz)
              · rfl
              · exact hgz.symm
            exact (hto i (hjz ▸ hij)).trans (hto i' (hjz ▸ hi'j)).symm
          · have h1 : C i j := by rcases hij with h | ⟨_, _, h | h⟩; exact h; exact absurd h hjw; exact absurd h hjz
            have h2 : C i' j := by rcases hi'j with h | ⟨_, _, h | h⟩; exact h; exact absurd h hjw; exact absurd h hjz
            exact hFL g hgL j i i' h1 h2
    · intro a b hab i j i' j' hij hi'j'
      have habL : ∀ r ∈ L, a r.1.1 = b r.2.1 ∧ a r.1.1 = b r.2.2 ∧ a r.1.2 = b r.2.1 ∧ a r.1.2 = b r.2.2 :=
        fun r hr => hab r (List.mem_append_right _ hr)
      by_cases hk0 : k = 0
      · have h1 : C i j := by rcases hij with h | h; exact h; omega
        have h2 : C i' j' := by rcases hi'j' with h | h; exact h; omega
        exact hGL a b habL i j i' j' h1 h2
      · have hrep : ((u, v), (w, z)) ∈ L' :=
          List.mem_append_left _ (List.mem_replicate.mpr ⟨hk0, rfl⟩)
        have hmr := hab _ hrep
        have hauv : a v = a u := hmr.2.2.1.trans hmr.1.symm
        have hto : ∀ i0 j0, C' i0 j0 → a i0 = a u := fun i0 j0 h0 => by
          rcases h0 with hc | ⟨_, rfl | rfl, _⟩
          · exact hGL a b habL i0 j0 u w hc hCuw
          · rfl
          · exact hauv
        exact (hto i j hij).trans (hto i' j' hi'j').symm
  have hP : P d t x y := by
    refine budget_induction_high P
      (start_map P Q (fun _ _ _ _ => Iff.rfl) hadd hQstart)
      (attach_row P Q (fun _ _ _ _ => Iff.rfl) hadd)
      (attach_duals P Q (fun _ _ _ _ => Iff.rfl) hadd)
      (attach_square P Q (fun _ _ _ _ => Iff.rfl) hadd)
      (attach_dual_square P Q (fun _ _ _ _ => Iff.rfl) hadd)
      ((univ.erase x).card + (univ.erase y).card) (univ.erase x) (univ.erase y) d t x y
      rfl (notMem_erase x univ) (notMem_erase y univ)
      (fun i hix hi => absurd (mem_erase.mpr ⟨hix, mem_univ i⟩) hi)
      (fun j hjy hj => absurd (mem_erase.mpr ⟨hjy, mem_univ j⟩) hj)
      (fun i hi => hI7 i (ne_of_mem_erase hi))
      (fun j hj => hJ7 j (ne_of_mem_erase hj))
      (hd x) (ht y) (Or.inr (Or.inr ⟨hdx, hty⟩))
      (2 * e)
      (by rw [Finset.add_sum_erase univ d (mem_univ x), sd])
      (by rw [Finset.add_sum_erase univ t (mem_univ y), st])
      (even_two_mul e)
  obtain ⟨S, ⟨L, C, hSC, hdL, htL, hevL, hCL, hCmem, hVL, hFL, hGL⟩, hSxy⟩ := hP
  have hlen : L.length = e := by
    have h1 := list_sum_vdeg L
    have h2 : (∑ i : Fin n, (L.map fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)).sum) =
        ∑ i : Fin n, d i := Finset.sum_congr rfl fun i _ => hdL i
    omega
  exact des_of_list L C hlen hdL htL hevL hCL hVL hFL hGL (hCmem x y (hSC x y hSxy))

end HighDegree

/-! ## Section 4: Main reduction theorem -/

private theorem dual_des {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    (h : ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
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
      ∃ k b c, V k b = x ∧ F k c = y) :
    ∃ (V : Fin e → Bool → Fin m) (F : Fin e → Bool → Fin n),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = t i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = d j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin m → Fin n → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin m → Fin n → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin m → Bool) (b : Fin n → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      ∃ k b c, V k b = y ∧ F k c = x :=
  OMA.R_arxiv_2008_00573_c2_R1.dual_design
    (fun n m e d t x y =>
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
        ∃ k b c, V k b = x ∧ F k c = y)
    (fun _ _ _ _ _ _ _ => Iff.rfl) h

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_c2_R1.H2 := by
  intro hH1 hH2 hH3 n m e d t x y hd ht sd st hchi hdx hty hbranch
  have hn0 : 0 < n := Fin.pos x
  have hm0 : 0 < m := Fin.pos y
  have he0 : 0 < e := by omega
  by_cases hm1 : m = 1
  · subst hm1
    exact des_one_face d t x y hd sd st (by omega) he0
  by_cases hn1 : n = 1
  · subst hn1
    exact dual_des (des_one_face t d y x ht st sd (by omega) he0)
  by_cases hm2 : m = 2
  · subst hm2
    exact des_two_faces d t x y hd ht sd st hchi (by omega) (by omega)
  by_cases hn2 : n = 2
  · subst hn2
    exact dual_des (des_two_faces t d y x ht hd st sd (by omega) (by omega) (by omega))
  have hn3 : 3 ≤ n := by omega
  have hm3 : 3 ≤ m := by omega
  rcases hbranch with hcub | ⟨hty5, ⟨hd10, ht10⟩ | htcub⟩
  · exact hH1 n m e d t x y hd ht sd st hchi hm3 hcub (by omega)
  · by_cases hcub : ∀ i, d i ≤ 3
    · exact hH1 n m e d t x y hd ht sd st hchi hm3 hcub (by omega)
    by_cases htcub : ∀ j, t j ≤ 3
    · have hty3 : t y = 3 := by have := htcub y; omega
      exact dual_des (hH1 m n e t d y x ht hd st sd (by omega) hn3 htcub (by omega))
    have hex_d4 : ∃ i, 4 ≤ d i := by
      by_contra! h; exact hcub fun i => by have := h i; omega
    have hex_t4 : ∃ j, 4 ≤ t j := by
      by_contra! h; exact htcub fun j => by have := h j; omega
    by_cases hhigh : (∀ i, i ≠ x → 7 ≤ d i) ∧ (∀ j, j ≠ y → 7 ≤ t j)
    · exact des_high_deg d t x y hd ht sd st (by omega) (by omega) hhigh.1 hhigh.2
    · have hlow : (∃ i, i ≠ x ∧ d i ≤ 6) ∨ (∃ j, j ≠ y ∧ t j ≤ 6) := by
        by_contra h
        push Not at h
        exact hhigh ⟨fun i hi => by have := h.1 i hi; omega, fun j hj => by have := h.2 j hj; omega⟩
      by_cases heq : n + m + 1 = e
      · exact hH2 n m e d t x y hd ht sd st heq hn3 hm3 hdx hty hty5 hd10 ht10 hex_d4 hex_t4 hlow
      · exact hH3 n m e d t x y hd ht sd st (by omega) hn3 hm3 hdx hty hty5 hd10 ht10 hex_d4 hex_t4 hlow
  · have hty3 : t y = 3 := by have := htcub y; omega
    exact dual_des (hH1 m n e t d y x ht hd st sd (by omega) hn3 htcub (by omega))

end OMA.R_arxiv_2008_00573_c2_R1_H2_R1
