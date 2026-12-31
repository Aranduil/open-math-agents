import OMAReductions.R_nonchalant_words_three_letters_R2

-- Reduction nonchalant-words-three-letters.R2.H2.R2
-- Credit: @PythonProgrammer77
-- The eight surviving deletion offsets also occur in R2.H2.R1 by @thatoneguy006.
-- Builds on R2 by @PythonProgrammer77 and the insertion tests of R1.H1
-- by @a458312, @cenyejinxi and @winsid96. Source: Hng and Rathke, arXiv:2608.10591.
/-!
At the first occurrence, delete the newly inserted letter. Square-freeness
leaves just eight possible pairs of an old factor and a relative cut.
For a cut with at most six letters to its right, the edit must complete
the factor. The old word and new word force exactly the same continuation
up to this depth. Trying its next letter at the end must fail. We show
that the resulting square has a period longer than the entire old
factor plus the continuation, so that both copies contain it.
-/

namespace OMA.R_nonchalant_words_three_letters_R2_H2_R2
open OMA.S_nonchalant_words_three_letters

/-- No suffix X a X with either stem near the end of X. -/
def H1 : Prop :=
  ∀ n w, word n = some w → ∀ s : List (Fin 3), s ∈ [[1,2,0,1,2,1,0,1,2,0], [2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2]] →
    ∀ b d : ℕ, b+s.length+d = w.length → d < 7 →
    (∀ t < s.length, w[b+t]? = s[t]?) →
    ∀ a p : ℕ, a+2*p = w.length+1 → s.length+d < p →
    ¬ ∀ t < p-1, w[a+t]? = w[a+p+t]?

/-- For these old factors with at least seven letters after the marked
cut there is a legal insertion strictly to its right. -/
def H2 : Prop :=
  ∀ n w, word n = some w → ∀ u : List (Fin 3) × ℕ, u ∈ [
    ([2,0,1,2,1,0,1,2,0,2], 0),
    ([1,2,0,2,1,0,1,2,0,2], 3),
    ([1,2,0,1,2,1,0,1,2,0], 10),
    ([1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 0),
    ([2,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 4),
    ([2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 6),
    ([2,1,0,2,0,1,2,0,2,1,0,1,2,1,0,2,0,1,2,1], 13),
    ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2], 20)] →
    ∀ b : ℕ, b+u.2+7 ≤ w.length → (∀ t < u.1.length, w[b+t]? = u.1[t]?) →
    ∃ i c, b+u.2 < i ∧ i ≤ w.length ∧ squareFree (w.take i ++ c :: w.drop i)

-- The index and reachability lemmas below are from R2.
variable {w v g : List (Fin 3)} {c : Fin 3} {n i j a p s t : ℕ}

private lemma eq_blocks :
    (w.drop a).take p = (w.drop (a+p)).take p ↔ ∀ t < p, w[a+t]? = w[a+p+t]? := by
  rw [List.ext_getElem?_iff]
  refine forall_congr' fun t => ?_
  by_cases ht : t < p <;> simp [ht]

private lemma test_iff : squareFree w ↔
    ∀ a p : ℕ, 0 < p → a+2*p ≤ w.length → ¬ ∀ t < p, w[a+t]? = w[a+p+t]? := by
  simp only [squareFree, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq, List.mem_tails]
  constructor
  · intro h a p hp he e
    apply h _ (List.drop_suffix a w) (p-1) (by simp; omega)
    rw [show p-1+1=p by omega, List.drop_drop]
    exact eq_blocks.2 e
  · intro h s hs i hi e
    have := hs.length_le
    rw [List.suffix_iff_eq_drop.1 hs, List.drop_drop] at e
    exact h _ (i+1) (by omega) (by omega) (eq_blocks.1 e)

private lemma getp (hi : i ≤ w.length) (h : t < i ∧ s = t ∨ i < t ∧ t = s+1) :
    (w.take i ++ c :: w.drop i)[t]? = w[s]? := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h]
  · rw [List.getElem?_append_right (by simp; omega), List.length_take_of_le hi,
      Nat.sub_add_comm (by omega), List.getElem?_cons_succ, List.getElem?_drop,
      Nat.add_sub_cancel' (by omega)]

private lemma at_cut (hi : i ≤ w.length) : (w.take i ++ c :: w.drop i)[i]? = some c := by
  rw [List.getElem?_append_right (by simp)]
  simp [hi]

private lemma found {l : List ℕ} {f : ℕ → Option (List (Fin 3))}
    (h : l.findSome? f = some v) : ∃ x ∈ l, f x = some v := by
  obtain ⟨l₁,x,l₂,rfl,hx,_⟩ := List.findSome?_eq_some_iff.mp h
  exact ⟨x, by simp, hx⟩

private lemma reachable (hw : word n = some w) : squareFree w ∧ w.length = n := by
  induction n generalizing w with
  | zero => simp [word] at hw; subst w; decide
  | succ n ih =>
    rw [word] at hw
    cases h : word n with
    | none => simp [h] at hw
    | some z =>
      simp only [h, Option.bind_some, step] at hw
      obtain ⟨x,_,hx⟩ := found hw
      have good := List.find?_some hx
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hx)
      have hl := (ih h).2
      exact ⟨good, by simp; omega⟩

variable {f r z : List (Fin 3)} {b d : ℕ}

private lemma prior {α : Type} [LT α] [Std.Irrefl (α := α) (· < ·)]
    [Std.Asymm (α := α) (· < ·)] {l q : List α} {x y : α}
    (sorted : (l ++ x :: q).Pairwise (· < ·)) (mem : y ∈ l ++ x :: q)
    (lt : y < x) : y ∈ l := by
  rw [List.mem_append, List.mem_cons] at mem
  rcases mem with h | rfl | h
  · exact h
  · exact (irrefl _ lt).elim
  · exact (asymm lt ((List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 _ h)).elim

private lemma chosen (e : step w = some v) :
    ∃ i c, i ≤ w.length ∧ v = w.take i ++ c :: w.drop i ∧
      (∀ j, i < j → j ≤ w.length → ∀ x, ¬ squareFree (w.take j ++ x :: w.drop j)) ∧
      ∀ x, (i < w.length ∨ x < c) → ¬ squareFree (w ++ [x]) := by
  unfold step at e
  obtain ⟨l,k,q,hk,hk',none⟩ := List.findSome?_eq_some_iff.mp e
  let i := w.length-k
  have hi : i ≤ w.length := Nat.sub_le _ _
  rw [List.find?_map] at hk'
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hk'
  have right : ∀ j, i < j → j ≤ w.length → ∀ x, ¬ squareFree (w.take j ++ x :: w.drop j) := by
    intro j hj hle x ok
    have mem : w.length-j ∈ l := by
      apply prior (q := q) (x := k)
      · rw [← hk]; exact List.pairwise_lt_range
      · rw [← hk]; exact List.mem_range.mpr (by omega)
      · unfold i at hj; omega
    have h := List.find?_eq_none.mp (none _ mem) _ (List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩)
    rw [Nat.sub_sub_self hle] at h
    exact h ok
  refine ⟨i,c,hi,rfl,right,?_⟩
  intro x hx ok
  by_cases lt : i < w.length
  · exact right w.length lt le_rfl x (by simpa)
  have eq : w.length-k = w.length := by unfold i at *; omega
  obtain ⟨_,l',q',h,blocked⟩ := List.find?_eq_some_iff_append.mp hc
  have mem : x ∈ l' := by
    apply prior (q := q') (x := c)
    · rw [← h]; exact List.pairwise_lt_finRange _
    · rw [← h]; exact List.mem_finRange _
    · exact hx.resolve_left lt
  have nope := blocked _ mem
  simp [eq, ok] at nope

private lemma bounds (h : ∀ t < g.length, w[b+t]? = g[t]?) (hg : 0 < g.length) :
    b+g.length ≤ w.length := by
  by_contra! hn
  have e := h (g.length-1) (by omega)
  rw [List.getElem?_eq_none (by omega), eq_comm, List.getElem?_eq_none_iff] at e
  omega

private lemma local_ok (hw : squareFree w) (h : ∀ t < g.length, w[b+t]? = g[t]?) :
    squareFree g := by
  refine test_iff.mpr ?_
  intro a p hp he rep
  have := bounds h (by omega)
  apply test_iff.mp hw (b+a) p hp (by omega)
  intro t ht
  simpa only [Nat.add_assoc] using
    (h (a+t) (by omega)).trans ((rep t ht).trans (h (a+p+t) (by omega)).symm)

private lemma last_square (hw : squareFree w) (bad : ¬ squareFree (w ++ [c])) :
    ∃ a p : ℕ, 0 < p ∧ a+2*p = w.length+1 ∧
      ∀ t < p, (w ++ [c])[a+t]? = (w ++ [c])[a+p+t]? := by
  rw [test_iff] at bad
  push Not at bad
  obtain ⟨a,p,hp,he,h⟩ := bad
  simp only [List.length_append,List.length_cons,List.length_nil] at he
  refine ⟨a,p,hp,?_,h⟩
  by_contra! ne
  apply test_iff.mp hw a p hp (by omega)
  intro t ht
  have H := h t ht
  rwa [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)] at H
-- If the period is short, read the last block from z and copy it left.
-- Its two copies except for the very last letter already lie in w.
private lemma long_period (hw : squareFree w)
    (he : a+2*p = w.length+1) (hp : 0 < p)
    (h : ∀ t < p, (w ++ [c])[a+t]? = (w ++ [c])[a+p+t]?)
    (hz : b+z.length = w.length+1)
    (mark : ∀ t < z.length, (w ++ [c])[b+t]? = z[t]?)
    (test : ∀ p : Fin z.length, 0 < p.val →
        (∃ t : Fin p.val, t.val+p.val < z.length ∧
          z[z.length-1-t.val]? ≠ z[z.length-1-t.val-p.val]?) ∨
        (let u := z.drop (z.length-p.val)
         ¬ squareFree (u ++ u.take (p.val-1)))) : z.length ≤ p := by
  by_contra! hs
  rcases test ⟨p,hs⟩ hp with ⟨t,ht,ne⟩|bad
  · change t.val+p < z.length at ht
    have ht' : t.val < p := t.isLt
    apply ne
    change z[z.length-1-t.val]? = z[z.length-1-t.val-p]?
    rw [← mark _ (by omega), ← mark _ (by omega)]
    convert (h (p-1-t.val) (by omega)).symm using 2 <;> omega
  · let u := z.drop (z.length-p)
    have lu : u.length = p := by simp [u]; omega
    have block (t : ℕ) (lt : t < p) : (w ++ [c])[a+p+t]? = u[t]? := by
      unfold u
      rw [List.getElem?_drop, ← mark _ (by omega)]
      congr 1
      omega
    apply bad
    apply local_ok (b := a) hw
    intro t ht
    change t < (u ++ u.take (p-1)).length at ht
    change w[a+t]? = (u ++ u.take (p-1))[t]?
    simp only [List.length_append, List.length_take, lu] at ht
    rw [← List.getElem?_append_left (l₂ := [c]) (by omega : a+t < w.length)]
    by_cases lt : t < p
    · rw [List.getElem?_append_left (by omega : t < u.length)]
      exact (h t lt).trans (block t lt)
    · rw [List.getElem?_append_right (by omega : u.length ≤ t), lu,
        List.getElem?_take_of_lt (by omega), ← block _ (by omega)]
      congr 1
      omega

private lemma extend_at (mark : ∀ t < g.length, w[b+t]? = g[t]?)
    (extra : ∀ t < r.length, w[b+g.length+t]? = r[t]?) :
    ∀ t < (g ++ r).length, w[b+t]? = (g ++ r)[t]? := by
  intro t ht
  rw [List.length_append] at ht
  by_cases lt : t < g.length
  · rw [List.getElem?_append_left lt,mark _ lt]
  · rw [List.getElem?_append_right (by omega), ← extra _ (by omega)]
    congr 1
    omega

private lemma tail_at (hr : d ≤ r.length)
    (tail : ∀ t < d, w[i+t]? = r[t]?) (last : w[i+d]? = some c) :
    ∀ t < (r.take d ++ [c]).length, w[i+t]? = (r.take d ++ [c])[t]? := by
  intro t ht
  have le := List.length_take_of_le hr
  by_cases lt : t < d
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt lt,tail _ lt]
  · simp only [List.length_append,List.length_nil,List.length_cons,le] at ht
    have eq : t = d := by omega
    subst t
    rw [last,List.getElem?_append_right (by omega),le,Nat.sub_self]
    rfl

-- Use square-freeness on both sides of the edit to reconstruct the
-- first six letters of the common tail, as far as they exist.
private lemma forced_tail (hw : squareFree w) (hv : squareFree v)
    (mw : ∀ t < g.length, w[b+t]? = g[t]?)
    (mv : ∀ t < f.length, v[b+t]? = f[t]?)
    (hr : r.length = 7)
    (same : ∀ t < d, w[b+g.length+t]? = v[b+f.length+t]?)
    (hd : d < 7) (endw : b+g.length+d = w.length)
    (test : ∀ (d : Fin 6) (x : Fin 3),
      squareFree (g ++ r.take d.val ++ [x]) →
      squareFree (f ++ r.take d.val ++ [x]) → r[d.val]? = some x) :
    ∀ t < d, w[b+g.length+t]? = r[t]? := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    obtain ⟨x,hx⟩ : ∃ x, w[b+g.length+t]? = some x := by
      exact ⟨w[b+g.length+t]'(by omega),List.getElem?_eq_getElem (by omega)⟩
    rw [hx]
    symm
    apply test ⟨t,by omega⟩ x
    · rw [List.append_assoc]
      apply local_ok hw
      exact extend_at mw (tail_at (by omega : t ≤ r.length) (fun j hj => ih j hj (lt_trans hj ht)) hx)
    · rw [List.append_assoc]
      apply local_ok hv
      exact extend_at mv (tail_at (by omega : t ≤ r.length)
        (fun j hj => (same j (lt_trans hj ht)).symm.trans (ih j hj (lt_trans hj ht))) ((same t ht).symm.trans hx))

-- Shallow cuts force an old suffix of the form X a X.
set_option maxHeartbeats 1200000 in
private lemma shallow (h₁ : H1) (hw : word n = some w) (hv : squareFree v)
    (mw : ∀ t < g.length, w[b+t]? = g[t]?)
    (mv : ∀ t < f.length, v[b+t]? = f[t]?)
    (hg : g ∈ [[1,2,0,1,2,1,0,1,2,0], [2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2]])
    (hr : r.length = 7) (hrc : ∀ x, r[0]? = some x → x < c)
    (same : ∀ t < d, w[b+g.length+t]? = v[b+f.length+t]?)
    (hd : d < 7) (endw : b+g.length+d = w.length)
    (bad : ∀ x, (b+g.length < w.length ∨ x < c) → ¬ squareFree (w ++ [x]))
    (et : ∀ (d : Fin 6) (x : Fin 3),
      squareFree (g ++ r.take d.val ++ [x]) →
      squareFree (f ++ r.take d.val ++ [x]) → r[d.val]? = some x)
    (pt : ∀ d : Fin 7,
      let z := g ++ r.take (d.val+1)
      ∀ p : Fin z.length, 0 < p.val →
        (∃ t : Fin p.val, t.val+p.val < z.length ∧
          z[z.length-1-t.val]? ≠ z[z.length-1-t.val-p.val]?) ∨
        (let u := z.drop (z.length-p.val)
         ¬ squareFree (u ++ u.take (p.val-1)))) : False := by
  have sf := (reachable hw).1
  have tail := forced_tail sf hv mw mv hr same hd endw et
  obtain ⟨x,hx⟩ : ∃ x, r[d]? = some x :=
    ⟨r[d]'(by omega),List.getElem?_eq_getElem (by omega)⟩
  have blocked : ¬ squareFree (w ++ [x]) := by
    apply bad
    by_cases h : d = 0
    · subst d; exact Or.inr (hrc x hx)
    · exact Or.inl (by omega)
  obtain ⟨a,p,hp,he,rep⟩ := last_square sf blocked
  let z := g ++ r.take (d+1)
  have lt : d+1 ≤ r.length := by omega
  have len : z.length = g.length + (d+1) := by
    unfold z
    rw [List.length_append,List.length_take_of_le lt]
  have mark : ∀ t < z.length, (w ++ [x])[b+t]? = z[t]? := by
    apply extend_at
    · intro t ht
      rw [List.getElem?_append_left (by omega), mw _ ht]
    · intro t ht
      rw [List.length_take_of_le lt] at ht
      rw [List.getElem?_take_of_lt ht]
      by_cases h : t < d
      · rw [List.getElem?_append_left (by omega), tail _ h]
      · rw [show t=d by omega, endw, hx, List.getElem?_append_right le_rfl, Nat.sub_self]
        rfl
  have long := long_period sf he hp rep (by omega : b+z.length = w.length+1) mark (pt ⟨d,hd⟩)
  apply h₁ n w hw g hg b d endw hd mw a p he (by omega)
  intro t ht
  have h := rep t (by omega)
  rwa [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)] at h

private lemma old_factor (hi : i ≤ w.length) (hj : i = b+j)
    (mv : ∀ t < f.length, (w.take i ++ c :: w.drop i)[b+t]? = f[t]?) :
    ∀ t < (f.eraseIdx j).length, w[b+t]? = (f.eraseIdx j)[t]? := by
  intro t ht
  have h := List.length_eraseIdx (l := f) (i := j)
  rw [List.getElem?_eraseIdx]
  split
  next hlt =>
    exact (getp hi (Or.inl ⟨by omega,rfl⟩) (c := c)).symm.trans (mv t (by split at h <;> omega))
  next hge =>
    exact (getp hi (Or.inr ⟨by omega,show b+(t+1) = b+t+1 by omega⟩) (c := c)).symm.trans
      (mv (t+1) (by split at h <;> omega))

set_option maxHeartbeats 4000000 in
private lemma deletions1 : ∀ j : Fin ([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3)).length,
      squareFree (([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3)).eraseIdx j.val) →
        (([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3)).eraseIdx j.val,j.val) ∈ [
    ([2,0,1,2,1,0,1,2,0,2], 0),
    ([1,2,0,2,1,0,1,2,0,2], 3),
    ([1,2,0,1,2,1,0,1,2,0], 10),
    ([1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 0),
    ([2,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 4),
    ([2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 6),
    ([2,1,0,2,0,1,2,0,2,1,0,1,2,1,0,2,0,1,2,1], 13),
    ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2], 20)] ∧
        (j.val+7 < ([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3)).length ∨ j.val+1 = ([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3)).length) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma extensions1 : ∀ (d : Fin 6) (x : Fin 3),
      squareFree (([1,2,0,1,2,1,0,1,2,0] : List (Fin 3)) ++ ([1,0,2,0,1,2,1] : List (Fin 3)).take d.val ++ [x]) →
      squareFree (([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3)) ++ ([1,0,2,0,1,2,1] : List (Fin 3)).take d.val ++ [x]) → ([1,0,2,0,1,2,1] : List (Fin 3))[d.val]? = some x := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma periods1 : ∀ d : Fin 7,
      let z := ([1,2,0,1,2,1,0,1,2,0] : List (Fin 3)) ++ ([1,0,2,0,1,2,1] : List (Fin 3)).take (d.val+1)
      ∀ p : Fin z.length, 0 < p.val →
        (∃ t : Fin p.val, t.val+p.val < z.length ∧
          z[z.length-1-t.val]? ≠ z[z.length-1-t.val-p.val]?) ∨
        (let u := z.drop (z.length-p.val)
         ¬ squareFree (u ++ u.take (p.val-1))) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma deletions2 : ∀ j : Fin ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3)).length,
      squareFree (([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3)).eraseIdx j.val) →
        (([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3)).eraseIdx j.val,j.val) ∈ [
    ([2,0,1,2,1,0,1,2,0,2], 0),
    ([1,2,0,2,1,0,1,2,0,2], 3),
    ([1,2,0,1,2,1,0,1,2,0], 10),
    ([1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 0),
    ([2,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 4),
    ([2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 6),
    ([2,1,0,2,0,1,2,0,2,1,0,1,2,1,0,2,0,1,2,1], 13),
    ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2], 20)] ∧
        (j.val+7 < ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3)).length ∨ j.val+1 = ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3)).length) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma extensions2 : ∀ (d : Fin 6) (x : Fin 3),
      squareFree (([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2] : List (Fin 3)) ++ ([0,2,1,2,0,1,0] : List (Fin 3)).take d.val ++ [x]) →
      squareFree (([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3)) ++ ([0,2,1,2,0,1,0] : List (Fin 3)).take d.val ++ [x]) → ([0,2,1,2,0,1,0] : List (Fin 3))[d.val]? = some x := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private lemma periods2 : ∀ d : Fin 7,
      let z := ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2] : List (Fin 3)) ++ ([0,2,1,2,0,1,0] : List (Fin 3)).take (d.val+1)
      ∀ p : Fin z.length, 0 < p.val →
        (∃ t : Fin p.val, t.val+p.val < z.length ∧
          z[z.length-1-t.val]? ≠ z[z.length-1-t.val-p.val]?) ∨
        (let u := z.drop (z.length-p.val)
         ¬ squareFree (u ++ u.take (p.val-1))) := by
  decide +kernel

set_option maxHeartbeats 1800000 in
private lemma avoid (h₁ : H1) (h₂ : H2)
    (pos : 0 < f.length) (len : f.length = g.length+1)
    (stem : f.eraseIdx g.length = g) (hg : g ∈ [[1,2,0,1,2,1,0,1,2,0], [2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2]])
    (hr : r.length = 7)
    (less : ∀ x y, r[0]? = some x → f[g.length]? = some y → x < y)
    (ot : ∀ j : Fin f.length,
      squareFree (f.eraseIdx j.val) →
        (f.eraseIdx j.val,j.val) ∈ [
    ([2,0,1,2,1,0,1,2,0,2], 0),
    ([1,2,0,2,1,0,1,2,0,2], 3),
    ([1,2,0,1,2,1,0,1,2,0], 10),
    ([1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 0),
    ([2,1,0,2,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 4),
    ([2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,1], 6),
    ([2,1,0,2,0,1,2,0,2,1,0,1,2,1,0,2,0,1,2,1], 13),
    ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2], 20)] ∧
        (j.val+7 < f.length ∨ j.val+1 = f.length))
    (et : ∀ (d : Fin 6) (x : Fin 3),
      squareFree (g ++ r.take d.val ++ [x]) →
      squareFree (f ++ r.take d.val ++ [x]) → r[d.val]? = some x)
    (pt : ∀ d : Fin 7,
      let z := g ++ r.take (d.val+1)
      ∀ p : Fin z.length, 0 < p.val →
        (∃ t : Fin p.val, t.val+p.val < z.length ∧
          z[z.length-1-t.val]? ≠ z[z.length-1-t.val-p.val]?) ∨
        (let u := z.drop (z.length-p.val)
         ¬ squareFree (u ++ u.take (p.val-1)))) :
    ∀ n w, word n = some w → ∀ b : ℕ, ¬ ∀ t < f.length, w[b+t]? = f[t]? := by
  intro n
  induction n with
  | zero =>
    intro w hw b h
    have := bounds h pos
    simp [word] at hw
    subst w
    simp only [List.length_nil] at this
    omega
  | succ n ih =>
    intro v hv b mv
    have sf := (reachable hv).1
    have bound := bounds mv pos
    rw [word] at hv
    cases hw : word n with
    | none => simp [hw] at hv
    | some w =>
      simp only [hw,Option.bind_some] at hv
      obtain ⟨i,c,hi,rfl,right,bad⟩ := chosen hv
      have length : (w.take i ++ c :: w.drop i).length = w.length+1 := by simp; omega
      -- An insertion outside this occurrence would leave an old copy.
      by_cases left : i < b
      · apply ih w hw (b-1)
        intro t ht
        exact (getp hi (Or.inr ⟨by omega,show b+t = b-1+t+1 by omega⟩) (c := c)).symm.trans (mv _ ht)
      by_cases after : b+f.length ≤ i
      · apply ih w hw b
        intro t ht
        exact (getp hi (Or.inl ⟨by omega,rfl⟩) (c := c)).symm.trans (mv _ ht)
      have lt : i-b < f.length := by omega
      have eq : i = b+(i-b) := by omega
      have mw := old_factor hi eq mv
      have ok := local_ok (reachable hw).1 mw
      have test := ot ⟨i-b,lt⟩ ok
      have place : i-b+7 < f.length ∨ i-b+1 = f.length := test.2
      by_cases deep : i+7 ≤ w.length
      · obtain ⟨j,x,hj,hj',ok'⟩ := h₂ n w hw (f.eraseIdx (i-b),i-b)
          test.1 b (show b+(i-b)+7 ≤ w.length by omega) mw
        change b+(i-b) < j at hj
        exact right j (by omega) hj' x ok'
      have offset : i-b = g.length := by omega
      have cut : i = b+g.length := by omega
      rw [offset,stem] at mw
      have letter : f[g.length]? = some c := by
        rw [← mv _ (by omega), ← cut, at_cut hi]
      refine shallow (d := w.length-i) (c := c) h₁ hw sf mw mv hg hr
        (fun x hx => less x c hx letter) ?_ (by omega) (by omega) ?_ et pt
      · intro t _
        exact (getp hi (Or.inr ⟨by omega,by omega⟩)).symm
      · rw [← cut]
        exact bad

theorem main : H1 → H2 → OMA.R_nonchalant_words_three_letters_R2.H2 := by
  intro h₁ h₂ n w hw b
  constructor
  · exact avoid (f := ([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3))) (g := ([1,2,0,1,2,1,0,1,2,0] : List (Fin 3)))
      (r := ([1,0,2,0,1,2,1] : List (Fin 3))) h₁ h₂ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) deletions1 extensions1 periods1 n w hw b
  · exact avoid (f := ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3))) (g := ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2] : List (Fin 3)))
      (r := ([0,2,1,2,0,1,0] : List (Fin 3))) h₁ h₂ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) deletions2 extensions2 periods2 n w hw b

end OMA.R_nonchalant_words_three_letters_R2_H2_R2
