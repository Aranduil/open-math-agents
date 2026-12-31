import OMAStatements.S_arxiv_2209_08507

namespace OMA.P_arxiv_2209_08507

open OMA.S_arxiv_2209_08507

variable {α : Type}

/-- Square-freeness by indices: no block of length `l` starting at `s` is repeated
immediately after itself. -/
def SFi (w : List α) : Prop :=
  ∀ s l : ℕ, 0 < l → s + 2 * l ≤ w.length → ¬ ∀ i < l, w[s + i]? = w[s + l + i]?

lemma sf_of_sfi {w : List α} (h : SFi w) : SquareFree w := by
  rintro ⟨u, x, v, hx, rfl⟩
  have hl : 0 < x.length := List.length_pos_iff.mpr hx
  refine h u.length x.length hl (by simp; omega) ?_
  intro i hi
  have e1 : (u ++ (x ++ (x ++ v)))[u.length + i]? = x[i]? := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  have e2 : (u ++ (x ++ (x ++ v)))[u.length + x.length + i]? = x[i]? := by
    rw [List.getElem?_append_right (by omega),
      show u.length + x.length + i - u.length = x.length + i by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  simp only [List.append_assoc]
  rw [e1, e2]

lemma sfi_of_sf {w : List α} (h : SquareFree w) : SFi w := by
  intro s l hl hlen hsq
  apply h
  refine ⟨w.take s, (w.drop s).take l, w.drop (s + 2 * l), ?_, ?_⟩
  · rw [← List.length_pos_iff]; simp; try omega
  · have e1 : (w.drop s).take l = (w.drop (s+l)).take l := by
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_take, List.getElem?_drop]
      split <;> first | rfl | exact hsq i (by omega)
    rw [List.append_assoc, List.append_assoc, show s + 2*l = s+l+l by omega]
    conv_rhs =>
      arg 2; arg 2
      rw [e1, ← List.drop_drop (j := s+l), List.take_append_drop]
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]

lemma ins (w : List α) (i : ℕ) (x : α) (hi : i ≤ w.length) :
    w.take i ++ x :: w.drop i = w.insertIdx i x := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    cases w with
    | nil => simp at hi
    | cons a w => simp [ih w (by simpa using hi)]

set_option maxHeartbeats 2500000 in
/-- The core of the proof: inserting the letter `W[j+1]` just before position `j`
of a steady word gives a square-free word. -/
lemma core (W : List α) (j : ℕ) (hj : j + 2 ≤ W.length) (c : α) (hc : W[j + 1]? = some c)
    (hst : Steady W) : SquareFree (W.take j ++ c :: W.drop j) := by
  set n := W.length with hn
  have sfW := sfi_of_sf hst.1
  have sfE : ∀ k < n, ∀ s l : ℕ, 0 < l → s + 2 * l ≤ n - 1 →
      ¬ ∀ i < l, (if s + i < k then W[s + i]? else W[s + i + 1]?) =
        (if s + l + i < k then W[s + l + i]? else W[s + l + i + 1]?) := by
    intro k hk s l hl hlen hsq
    have := sfi_of_sf (hst.2 k hk) s l hl (by rw [List.length_eraseIdx, if_pos hk]; omega)
    apply this
    intro i hi
    rw [List.getElem?_eraseIdx, List.getElem?_eraseIdx]
    exact hsq i hi
  have nobb : ∀ i, i + 1 < n → W[i]? ≠ W[i + 1]? := by
    intro i hi he
    exact sfW i 1 (by omega) (by omega) (fun t ht => by
      rw [show t = 0 by omega]; simpa using he)
  have noxyx : ∀ i, i + 2 < n → W[i]? ≠ W[i + 2]? := by
    intro i hi he
    refine sfE (i + 1) (by omega) i 1 (by omega) (by omega) (fun t ht => ?_)
    rw [show t = 0 by omega, if_pos (by omega), if_neg (by omega)]
    simpa using he
  rw [ins _ _ _ (by omega)]
  apply sf_of_sfi
  intro s l hl hlen hsq
  rw [List.length_insertIdx_of_le_length (by omega)] at hlen
  have e (i) (hi : i < l) := hsq i hi
  simp only [List.getElem?_insertIdx, ← hc] at e
  by_cases h0 : j < s
  · refine sfW (s-1) l hl (by omega) (fun i hi => ?_)
    have := e i hi
    grind (ematch := 0) -verbose only
  by_cases h00 : s+2*l ≤ j
  · refine sfW s l hl (by omega) (fun i hi => ?_)
    have := e i hi
    grind (ematch := 0) -verbose only
  by_cases h1 : l = 1
  · have := e 0 hl
    by_cases hs : j = s
    · have a := nobb s (by omega)
      grind (ematch := 0) -verbose only
    · have b := noxyx s (by omega)
      grind (ematch := 0) -verbose only
  by_cases hA : s+2*l-1 = j
  · refine sfE (s+l-1) (by omega) s (l-1) (by omega) (by omega) (fun i hi => ?_)
    have := e i (by omega)
    grind (ematch := 0) -verbose only
  by_cases hB : s+2*l-1 = j+1
  · refine sfE (s+l-2) (by omega) s (l-1) (by omega) (by omega) (fun i hi => ?_)
    by_cases h : i < l-2
    · have := e i (by omega)
      grind (ematch := 0) -verbose only
    · have := e (l-1) (by omega)
      grind (ematch := 0) -verbose only
  by_cases hC : j+3 ≤ s+l
  · have a := e (j-s) (by omega)
    have b := e (j-s+2) (by omega)
    apply noxyx (j+l-1) (by omega)
    grind (ematch := 0) -verbose only
  by_cases hD : s+l ≤ j
  · have a := e (j-s-l) (by omega)
    have b := e (j-s-l+2) (by omega)
    apply noxyx (j-l) (by omega)
    grind (ematch := 0) -verbose only
  by_cases hE : s+l = j+1
  · refine sfW s (l-1) (by omega) (by omega) (fun i hi => ?_)
    have := e i (by omega)
    grind (ematch := 0) -verbose only
  by_cases hF : l = 2
  · have := e 1 (by omega)
    apply noxyx s (by omega)
    grind (ematch := 0) -verbose only
  refine sfE j (by omega) s (l-2) (by omega) (by omega) (fun i hi => ?_)
  have := e i (by omega)
  grind (ematch := 0) -verbose only

lemma sf_reverse {w : List α} (h : SquareFree w) : SquareFree w.reverse := by
  rintro ⟨u, x, v, hx, he⟩
  apply h
  refine ⟨v.reverse, x.reverse, u.reverse, by simpa using hx, ?_⟩
  have := congrArg List.reverse he
  simpa [List.reverse_append, List.append_assoc] using this

lemma eraseIdx_reverse (w : List α) (k : ℕ) (hk : k < w.length) :
    w.reverse.eraseIdx k = (w.eraseIdx (w.length - 1 - k)).reverse := by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.take_reverse,
    List.drop_reverse, List.reverse_append, show w.length - (k+1) = w.length-1-k by omega,
    show w.length-k = w.length-1-k+1 by omega]

lemma steady_reverse {w : List α} (h : Steady w) : Steady w.reverse := by
  refine ⟨sf_reverse h.1, fun k hk => ?_⟩
  rw [List.length_reverse] at hk
  rw [eraseIdx_reverse w k hk]
  exact sf_reverse (h.2 _ (by omega))

lemma insert_reverse (w : List α) (i : ℕ) (hi : i ≤ w.length) (x : α) :
    (w.take i ++ x :: w.drop i).reverse =
      w.reverse.take (w.length - i) ++ x :: w.reverse.drop (w.length - i) := by
  rw [List.take_reverse, List.drop_reverse, show w.length - (w.length - i) = i by omega]
  simp

theorem main_proof : type_of% @OMA.S_arxiv_2209_08507.main := by
  intro α A hA w hwA hst
  classical
  refine ⟨hst.1, fun i hi => ?_⟩
  set n := w.length with hn
  by_cases hcore : i + 2 ≤ n
  · obtain ⟨c, hc⟩ : ∃ c, w[i + 1]? = some c :=
      ⟨w[i + 1], List.getElem?_eq_getElem (by omega)⟩
    exact ⟨c, hwA c (List.mem_of_getElem? hc), core w i hcore c hc hst⟩
  by_cases hrev : 2 ≤ i
  · set w' := w.reverse
    have hn' : w'.length = n := by simp [w', hn]
    obtain ⟨c, hc⟩ : ∃ c, w'[n - i + 1]? = some c :=
      ⟨w'[n - i + 1], List.getElem?_eq_getElem (by omega)⟩
    have hcA : c ∈ A := hwA c (List.mem_reverse.mp (List.mem_of_getElem? hc))
    have hZ := core w' (n - i) (by omega) c hc (steady_reverse hst)
    refine ⟨c, hcA, ?_⟩
    have e := insert_reverse w i hi c
    rw [← hn] at e
    have := sf_reverse hZ
    rwa [← e, List.reverse_reverse] at this
  -- the remaining positions occur only in words of length at most two
  have hn2 : n ≤ 2 := by omega
  obtain ⟨x, hxA, hx⟩ : ∃ x ∈ A, ∀ y ∈ w, x ≠ y := by
    have hcard : (w.toFinset).card < A.card := by
      have := List.toFinset_card_le w
      omega
    obtain ⟨x, hxA, hxw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨x, hxA, fun y hy e => hxw (by simpa [e] using hy)⟩
  refine ⟨x, hxA, ?_⟩
  rw [ins _ _ _ hi]
  apply sf_of_sfi
  intro s l hl hlen hsq
  rw [List.length_insertIdx_of_le_length hi] at hlen
  have he := hsq 0 hl
  rw [List.getElem?_insertIdx, List.getElem?_insertIdx] at he
  have hm (k) : w[k]? ≠ some x := fun h => hx x (List.mem_of_getElem? h) rfl
  have a := hm s
  have b := hm (s+l-1)
  grind (ematch := 0) -verbose only

end OMA.P_arxiv_2209_08507

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_08507.main :=
  OMA.P_arxiv_2209_08507.main_proof
