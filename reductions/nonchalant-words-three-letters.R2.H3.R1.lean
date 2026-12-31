import OMAReductions.R_nonchalant_words_three_letters_R2

-- Reduction nonchalant-words-three-letters.R2.H3.R1 of step nonchalant-words-three-letters.R2.H3
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401698
-- Source: https://lefttosolve.com/r/186671
-- Patterns and list lemmas adapted from @PythonProgrammer77, building on
-- @winsid96, @a458312 and @cenyejinxi. See Hng and Rathke, Conjecture 1.3.

namespace OMA.R_nonchalant_words_three_letters_R2_H3_R1
open OMA.S_nonchalant_words_three_letters

/-- Four cuts survive in the window ending in 21201. -/
def H1 : Prop :=
  ∀ n w, word n = some w → ∀ (b j : ℕ) (c : Fin 3), j ∈ [0,22,40,44] → b+j ≤ w.length →
    let v := w.take (b+j) ++ c :: w.drop (b+j)
    step w = some v →
    ¬ ∀ t < 45, v[b+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,2,1,2,0,1] : List (Fin 3))[t]?

/-- Five cuts survive in the window ending in 12021. -/
def H2 : Prop :=
  ∀ n w, word n = some w → ∀ (b j : ℕ) (c : Fin 3), j ∈ [0,22,31,43,44] → b+j ≤ w.length →
    let v := w.take (b+j) ++ c :: w.drop (b+j)
    step w = some v →
    ¬ ∀ t < 45, v[b+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,2,1] : List (Fin 3))[t]?

variable {w v g : List (Fin 3)} {c : Fin 3} {n i a p s t : ℕ}

-- The indexing argument and square test are from the parent reduction.
private lemma getp (hi : i ≤ w.length) (h : t < i ∧ s = t ∨ i < t ∧ t = s+1) :
    (w.take i ++ c :: w.drop i)[t]? = w[s]? := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega), List.length_take_of_le hi,
      Nat.sub_add_comm (by omega), List.getElem?_cons_succ, List.getElem?_drop,
      Nat.add_sub_cancel' (by omega)]

private lemma eq_blocks :
    (w.drop a).take p = (w.drop (a+p)).take p ↔ ∀ t < p, w[a+t]? = w[a+p+t]? := by
  rw [List.ext_getElem?_iff]
  refine forall_congr' fun t => ?_
  by_cases ht : t < p <;> simp [ht]

private lemma no_square (h : squareFree w) (a p : ℕ) (hp : 0 < p) (he : a+2*p ≤ w.length) :
    ¬ ∀ t < p, w[a+t]? = w[a+p+t]? := by
  simp only [squareFree, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq, List.mem_tails] at h
  intro e
  apply h _ (List.drop_suffix a w) (p-1) (by simp; omega)
  rw [show p-1+1=p by omega, List.drop_drop]
  exact eq_blocks.2 e

private lemma found {l : List ℕ} {f : ℕ → Option (List (Fin 3))}
    (h : l.findSome? f = some v) : ∃ x ∈ l, f x = some v := by
  obtain ⟨l₁,x,l₂,rfl,hx,_⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨x, by simp, hx⟩

private lemma inserted (h : step w = some v) :
    squareFree v ∧ ∃ (i : ℕ) (c : Fin 3), i ≤ w.length ∧ v = w.take i ++ c :: w.drop i := by
  unfold step at h
  obtain ⟨x,_,hx⟩ := found h
  have good := List.find?_some hx
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hx)
  exact ⟨good, w.length-x, d, Nat.sub_le _ _, rfl⟩

private lemma clean (h : word n = some w) : squareFree w := by
  cases n with
  | zero => simp [word] at h; subst w; decide
  | succ n =>
    rw [word] at h
    cases h₀ : word n with
    | none => simp [h₀] at h
    | some z => exact (inserted (w := z) (v := w) (by simpa [h₀] using h)).1

private lemma fit {b L : ℕ} (pos : 0 < L) (len : g.length = L)
    (hit : ∀ t < L, v[b+t]? = g[t]?) : b+L ≤ v.length := by
  by_contra! h
  have he := hit (L-1) (by omega)
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem (by omega)] at he
  contradiction

-- At the first occurrence of a factor, deleting the newest letter must
-- recover a square-free factor in the predecessor. The table records a
-- square by its start and period for every cut outside the surviving list.
private lemma avoid (L : ℕ) (pos : 0 < L) (g : List (Fin 3)) (len : g.length = L)
    (keep : List ℕ) (table : List (ℕ × ℕ))
    (cert : ∀ j : Fin L, j.val ∈ keep ∨
      let d := (table[j.val]?).getD (0,0)
      let prev := fun t : ℕ => g[if t < j.val then t else t+1]?
      0 < d.2 ∧ d.1+2*d.2 < L ∧
        ∀ t : Fin d.2, prev (d.1+t.val) = prev (d.1+d.2+t.val))
    (cuts : ∀ n w, word n = some w → ∀ (b j : ℕ) (c : Fin 3), j ∈ keep → b+j ≤ w.length →
      let z := w.take (b+j) ++ c :: w.drop (b+j)
      step w = some z → ¬ ∀ t < L, z[b+t]? = g[t]?) :
    ∀ n v, word n = some v → ∀ b : ℕ, ¬ ∀ t < L, v[b+t]? = g[t]? := by
  intro n
  induction n with
  | zero =>
    intro v hv b hit
    simp [word] at hv
    subst v
    have := fit pos len hit
    simp only [List.length_nil] at this
    omega
  | succ n ih =>
    intro v hv b hit
    rw [word] at hv
    cases hw : word n with
    | none => simp [hw] at hv
    | some w =>
      have hs : step w = some v := by simpa [hw] using hv
      have bound := fit pos len hit
      obtain ⟨_,i,c,hi,rfl⟩ := inserted hs
      by_cases left : i < b
      · apply ih w hw (b-1)
        intro t ht
        exact (getp (c := c) (t := b+t) (s := b-1+t) hi
          (Or.inr ⟨by omega, by omega⟩)).symm.trans (hit t ht)
      by_cases right : b+L ≤ i
      · apply ih w hw b
        intro t ht
        exact (getp (c := c) (t := b+t) hi (Or.inl ⟨by omega, rfl⟩)).symm.trans (hit t ht)
      let j : Fin L := ⟨i-b, by omega⟩
      have cut : b+j.val = i := by simp only [j]; omega
      rcases cert j with good | ⟨hp,he,sq⟩
      · refine cuts n w hw b j.val c good (by omega) ?_ ?_
        · simpa only [cut] using hs
        · simpa only [cut] using hit
      · let d := (table[j.val]?).getD (0,0)
        change 0 < d.2 at hp
        change d.1+2*d.2 < L at he
        have hl : b+L ≤ w.length+1 := by
          simp only [List.length_append, List.length_take_of_le hi, List.length_cons,
            List.length_drop] at bound
          omega
        have prev (t : ℕ) (ht : t+1 < L) :
            w[b+t]? = g[if t < j.val then t else t+1]? := by
          split
          · exact (getp (c := c) (t := b+t) hi (Or.inl ⟨by omega, rfl⟩)).symm.trans
              (hit t (by omega))
          · exact (getp (c := c) (t := b+(t+1)) (s := b+t) hi (Or.inr ⟨by omega, by omega⟩)).symm.trans
              (hit (t+1) ht)
        apply no_square (clean hw) (b+d.1) d.2 hp (by omega)
        intro t ht
        simp only [Nat.add_assoc]
        rw [prev _ (by omega), prev _ (by omega)]
        simpa only [Nat.add_assoc, d] using sq ⟨t,ht⟩

theorem main : H1 → H2 → OMA.R_nonchalant_words_three_letters_R2.H3 := by
  intro h₁ h₂ n w hw b
  constructor
  · exact avoid 45 (by decide) [0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,2,1,2,0,1] rfl [0,22,40,44]
      [(0,0),(0,1),(0,3),(2,1),(2,4),(2,2),(0,4),(6,1),(3,3),(8,1),(8,4),
       (8,2),(5,4),(12,1),(9,3),(14,1),(14,4),(14,2),(11,4),(18,1),(15,3),(20,1),
       (0,0),(20,2),(17,4),(24,1),(25,2),(24,2),(27,1),(27,4),(27,2),(28,6),(31,1),
       (28,3),(33,1),(34,2),(33,2),(36,1),(13,13),(36,2),(0,0),(40,1),(37,3),(40,2),
       (0,0)]
      (by decide +kernel) h₁ n w hw b
  · exact avoid 45 (by decide) [0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,2,1] rfl [0,22,31,43,44]
      [(0,0),(0,1),(0,3),(2,1),(2,4),(2,2),(0,4),(6,1),(3,3),(8,1),(8,4),
       (8,2),(5,4),(12,1),(9,3),(14,1),(14,4),(14,2),(11,4),(18,1),(15,3),(20,1),
       (0,0),(20,2),(17,4),(24,1),(25,2),(24,2),(27,1),(27,4),(27,2),(0,0),(31,1),
       (28,3),(33,1),(34,2),(33,2),(36,1),(34,3),(38,1),(39,2),(38,2),(41,1),(0,0),
       (0,0)]
      (by decide +kernel) h₂ n w hw b

end OMA.R_nonchalant_words_three_letters_R2_H3_R1
