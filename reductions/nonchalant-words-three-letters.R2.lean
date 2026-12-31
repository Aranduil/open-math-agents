import OMAStatements.S_nonchalant_words_three_letters

-- Reduction nonchalant-words-three-letters.R2
-- Credit: @PythonProgrammer77
-- Builds-on: R1.H1, #3109368 on the desk and Hng–Rathke Conjecture 1.3.
/-!
A local certificate for ternary nonchalant words.
Builds on the statement of @winsid96 and the square and insertion tests
of R1.H1 by @a458312, @cenyejinxi and @winsid96.
The seed and four patterns are from a search for a persistent interior cut.
-/

namespace OMA.R_nonchalant_words_three_letters_R2
open OMA.S_nonchalant_words_three_letters

/-- A finite starting check. The marked factor occupies positions 717 through 760. -/
def H1 : Prop :=
  ∃ w, word 768 = some w ∧ ∀ t < 44, w[717+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[t]?

/-- Neither of the two words that would have to reappear in a long square occurs. -/
def H2 : Prop :=
  ∀ n w, word n = some w → ∀ b : ℕ,
    (¬ ∀ t < 11, w[b+t]? = ([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3))[t]?) ∧
    (¬ ∀ t < 21, w[b+t]? = ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3))[t]?)

/-- Two other patterns exclude changes at the right end of the marked factor. -/
def H3 : Prop :=
  ∀ n w, word n = some w → ∀ b : ℕ,
    (¬ ∀ t < 45, w[b+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,2,1,2,0,1] : List (Fin 3))[t]?) ∧
    (¬ ∀ t < 45, w[b+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,2,1] : List (Fin 3))[t]?)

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

private lemma window (hw : 761 ≤ w.length) (hg : g.length = 44)
    (mark : ∀ t < 44, w[717+t]? = g[t]?) (hj : j < 44) (hi : i = 717+j)
    (c : Fin 3) : ∀ t < 45, (w.take i ++ c :: w.drop i)[717+t]? = (g.take j ++ c :: g.drop j)[t]? := by
  intro t ht
  rcases lt_trichotomy t j with l|l|l
  · exact (getp (by omega) (Or.inl ⟨by omega, rfl⟩)).trans
      ((mark t (by omega)).trans (getp (by omega) (Or.inl ⟨by omega, rfl⟩)).symm)
  · subst t i
    rw [at_cut (by omega), at_cut (by omega)]
  · exact (getp (by omega) (Or.inr ⟨by omega, show 717+t = 717+(t-1)+1 by omega⟩)).trans
      ((mark (t-1) (by omega)).trans (getp (by omega) (Or.inr ⟨by omega, by omega⟩)).symm)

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

-- A feasible cut bounds how far back the chosen cut can be.
private lemma greedy (hw : word n = some w) (hi : i ≤ w.length) (ok : squareFree (w.take i ++ c :: w.drop i)) :
    ∃ j c, i ≤ j ∧ j ≤ w.length ∧
      word (n+1) = some (w.take j ++ c :: w.drop j) := by
  let f := fun k : ℕ => ((List.finRange 3).map fun d =>
    w.take (w.length-k) ++ d :: w.drop (w.length-k)).find? squareFree
  let b := w.length - i + 1
  have valid : f (w.length-i) ≠ none := by
    intro e
    apply (List.find?_eq_none.mp e) _ (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)
    rwa [Nat.sub_sub_self hi]
  have pre : (List.range b).findSome? f ≠ none := fun e =>
    valid (List.findSome?_eq_none_iff.mp e _ (List.mem_range.mpr (by unfold b; omega)))
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp pre
  obtain ⟨k,hk,e⟩ := found hz
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
  have hk' := List.mem_range.mp hk
  change k < w.length-i+1 at hk'
  refine ⟨w.length-k,d,by omega,by omega,?_⟩
  rw [word, hw, Option.bind_some]
  change (List.range (w.length+1)).findSome? f = _
  rw [show w.length+1=b+i by unfold b; omega, List.range_add, List.findSome?_append, hz]
  rfl

-- The half that misses the new letter lies entirely in the original word.
private lemma copy_out {f : List (Fin 3)} {l q r : ℕ} (hw : 736 ≤ w.length)
    (avoid : ∀ b : ℕ, ¬ ∀ t < l, w[b+t]? = f[t]?)
    (occ : ∀ t < l, (w.take 736 ++ 2 :: w.drop 736)[s+t]? = f[t]?)
    (eq : ∀ t < p, (w.take 736 ++ 2 :: w.drop 736)[q+t]? = (w.take 736 ++ 2 :: w.drop 736)[r+t]?)
    (apart : r+p ≤ 736 ∨ 736 < r)
    (hs : q ≤ s) (he : s+l ≤ q+p) : False := by
  apply avoid (r+(s-q)-min 1 (r-736))
  intro t ht
  have h := eq (s-q+t) (by omega)
  rw [show q+(s-q+t) = s+t by omega] at h
  exact (getp hw (by omega)).symm.trans (h.symm.trans (occ t ht))

-- If there are fewer than ten letters to the left in the half,
-- and fewer than twenty to the right, the 45-letter window suffices.
private lemma short_check (j : Fin 10) (k : Fin 20) :
    let p := j.val+k.val+1
    (∃ t : Fin p, 19-j.val+t.val+p < 45 ∧
      ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[19-j.val+t.val]? ≠ ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[19-j.val+t.val+p]?) ∧
    (∃ t : Fin p, p ≤ 19-j.val+t.val ∧
      ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[19-j.val+t.val]? ≠ ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[19-j.val+t.val-p]?) := by
  revert j k
  decide +kernel

private lemma safe (hw : word n = some w) (hl : 761 ≤ w.length)
    (h₂ : H2) (mark : ∀ t < 44, w[717+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[t]?) :
    squareFree (w.take 736 ++ 2 :: w.drop 736) := by
  have win : ∀ t < 45, (w.take 736 ++ 2 :: w.drop 736)[717+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[t]? :=
    window (j := 19) hl (by decide) mark (by decide) rfl 2
  have left : ∀ t < 11, (w.take 736 ++ 2 :: w.drop 736)[726+t]? = ([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3))[t]? := by
    have e : ∀ t : Fin 11, ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[9+t.val]? = ([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3))[t.val]? := by decide +kernel
    intro t ht
    rw [show 726+t = 717+(9+t) by omega, win _ (by omega)]
    exact e ⟨t,ht⟩
  have right : ∀ t < 21, (w.take 736 ++ 2 :: w.drop 736)[736+t]? = ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3))[t]? := by
    have e : ∀ t : Fin 21, ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[19+t.val]? = ([2,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1] : List (Fin 3))[t.val]? := by decide +kernel
    intro t ht
    rw [show 736+t = 717+(19+t) by omega, win _ (by omega)]
    exact e ⟨t,ht⟩
  have bound (q r p : ℕ) (hq : q ≤ 736) (h : 736 < q+p)
      (apart : r+p ≤ 736 ∨ 736 < r)
      (eq : ∀ t < p, (w.take 736 ++ 2 :: w.drop 736)[q+t]? = (w.take 736 ++ 2 :: w.drop 736)[r+t]?) : 736-q < 10 ∧ q+p-737 < 20 := by
    constructor
    · by_contra! big
      exact copy_out (by omega) (fun b => (h₂ n w hw b).1) left eq apart (by omega) (by omega)
    · by_contra! big
      exact copy_out (by omega) (fun b => (h₂ n w hw b).2) right eq apart (by omega) (by omega)
  refine test_iff.mpr ?_
  intro a p hp he E
  have len : (w.take 736 ++ 2 :: w.drop 736).length = w.length+1 := by simp; omega
  have through : a ≤ 736 ∧ 736 < a+2*p := by
    constructor <;> by_contra! h <;>
      exact test_iff.mp (reachable hw).1 (a-min 1 (a+2*p-736)) p hp (by omega) (fun t ht =>
        (getp (by omega) (by omega)).symm.trans ((E t ht).trans (getp (by omega) (by omega))))
  by_cases h : 736 < a+p
  · obtain ⟨hj,hk⟩ := bound a (a+p) p through.1 h (Or.inr h) E
    obtain ⟨t,ht,ne⟩ := (short_check ⟨736-a,hj⟩ ⟨a+p-737,hk⟩).1
    have lt := t.isLt
    simp only at ht ne lt
    apply ne
    rw [← win _ (by omega), ← win _ ht]
    convert E t.val (by omega) using 2 <;> omega
  · obtain ⟨hj,hk⟩ := bound (a+p) a p (by omega) (by omega) (Or.inl (by omega))
        (fun t ht => (E t ht).symm)
    obtain ⟨t,ht,ne⟩ := (short_check ⟨736-(a+p),hj⟩ ⟨a+p+p-737,hk⟩).2
    have lt := t.isLt
    simp only at ht ne lt
    apply ne
    rw [← win _ (by omega), ← win _ (by omega)]
    convert (E t.val (by omega)).symm using 2 <;> omega

-- The table supplies an explicit square for each bad edit, or (0,0)
-- when we check one of the three forbidden factors directly.
private lemma edit_check (z : Fin 25) (c : Fin 3) :
    let j := 19+z.val
    let x := ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3)).take j ++ c :: ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3)).drop j
    let d := (([(18,1),(19,1),(0,0),(20,1),(19,1),(20,2),(20,1),(18,2),(21,1),(22,1),(20,6),(21,1),(22,1),(23,1),(20,2),(24,2),(23,1),(24,1),(25,1),(24,3),(24,1),(25,1),(21,3),(26,1),(24,2),(27,1),(26,1),(28,1),(27,1),(27,3),(28,1),(29,1),(25,3),(27,2),(29,1),(30,1),(31,1),(31,2),(30,1),(31,1),(32,1),(22,6),(33,1),(32,1),(33,2),(33,1),(31,2),(34,1),(35,1),(34,4),(34,1),(35,1),(36,1),(33,2),(30,4),(36,1),(37,1),(38,2),(38,1),(37,1),(39,1),(38,1),(36,2),(39,1),(40,1),(0,0),(38,2),(40,1),(41,1),(42,1),(35,4),(41,1),(42,1),(43,1),(0,0)] : List (ℕ × ℕ))[3*z.val+c.val]?).getD (0,0)
    (0 < d.2 ∧ d.1+2*d.2 ≤ 45 ∧
      ∀ t : Fin d.2, x[d.1+t.val]? = x[d.1+d.2+t.val]?) ∨
    (∀ t : Fin 11, x[9+t.val]? = ([1,2,0,1,2,1,0,1,2,0,2] : List (Fin 3))[t.val]?) ∨
    (∀ t : Fin 45, x[t.val]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,2,1,2,0,1] : List (Fin 3))[t.val]?) ∨
    (∀ t : Fin 45, x[t.val]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,2,1] : List (Fin 3))[t.val]?) := by
  revert z c
  decide +kernel

private lemma preserve (hw : word n = some w) (hl : 761 ≤ w.length)
    (h₂ : H2) (h₃ : H3) (mark : ∀ t < 44, w[717+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[t]?) :
    ∃ v, word (n+1) = some v ∧ ∀ t < 44, v[717+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[t]? := by
  obtain ⟨i,c,lo,hi,e⟩ := greedy hw (by omega) (safe hw hl h₂ mark)
  refine ⟨_,e,?_⟩
  by_cases good : 761 ≤ i
  · intro t ht
    exact (getp hi (Or.inl ⟨by omega, rfl⟩)).trans (mark t ht)
  let z : Fin 25 := ⟨i-736,by omega⟩
  have win := window (j := 19+z.val) hl (by decide) mark (by omega)
    (show i=717+(19+z.val) by simp only [z]; omega) c
  exfalso
  rcases edit_check z c with ⟨hp,he,h⟩|h|h|h
  · have len : 762 ≤ (w.take i ++ c :: w.drop i).length := by simp; omega
    have square_at : ∀ a p, 0 < p → a+2*p ≤ 45 → ¬ ∀ t : Fin p, (w.take i ++ c :: w.drop i)[717+(a+t.val)]? = (w.take i ++ c :: w.drop i)[717+(a+p+t.val)]? := by
      intro a p pl endp matchp
      apply test_iff.mp (reachable e).1 (717+a) p pl (by omega)
      intro t ht
      simpa only [Nat.add_assoc] using matchp ⟨t,ht⟩
    apply square_at _ _ hp he
    intro t
    have hlt := t.isLt
    rw [win _ (by omega), win _ (by omega)]
    exact h t
  · apply (h₂ _ _ e 726).1
    intro t ht
    rw [show 726+t = 717+(9+t) by omega, win _ (by omega)]
    exact h ⟨t,ht⟩
  · apply (h₃ _ _ e 717).1
    intro t ht
    rw [win _ (by omega)]
    exact h ⟨t,ht⟩
  · apply (h₃ _ _ e 717).2
    intro t ht
    rw [win _ (by omega)]
    exact h ⟨t,ht⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_nonchalant_words_three_letters.main := by
  intro h₁ h₂ h₃ n
  have advance (k : ℕ) : ∃ w, word (768+k) = some w ∧
      ∀ t < 44, w[717+t]? = ([0,1,0,2,0,1,2,0,2,1,2,0,1,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,1,0,1,2,0,1] : List (Fin 3))[t]? := by
    induction k with
    | zero => exact h₁
    | succ k ih =>
      obtain ⟨w,hw,mark⟩ := ih
      have len := (reachable hw).2
      exact preserve hw (by omega) h₂ h₃ mark
  obtain ⟨w,hw,_⟩ := advance n
  cases h : word n with
  | some v => rfl
  | none =>
    have stop (k : ℕ) : word (n+k) = none := by
      induction k with
      | zero => exact h
      | succ k ih => rw [← Nat.add_assoc, word, ih]; rfl
    rw [Nat.add_comm, stop] at hw
    contradiction

end OMA.R_nonchalant_words_three_letters_R2
