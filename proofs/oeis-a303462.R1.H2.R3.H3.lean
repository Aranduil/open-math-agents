import OMAReductions.R_oeis_a303462_R1_H2_R3

-- Credit: @qwe75983 with OpenAI Codex
-- Source: https://oeis.org/A303462

/- A shorter candidate can inherit exactly the same infinite digit stream.
Move future cuts so every new block exceeds all previous terms. -/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1

private def tape (l : List ℕ) := (l.map fun n => (Nat.digits 10 n).reverse).flatten

private lemma tape_add (u v : List ℕ) : tape (u ++ v) = tape u ++ tape v := by
  simp [tape]

private lemma digit_add (f : ℕ → ℕ) (n : ℕ) :
    digitStr f (n+1) = digitStr f n ++ (Nat.digits 10 (f n)).reverse := by
  simp [digitStr, List.range_succ]

private lemma join_digits (x z : ℕ) :
    (Nat.digits 10 (10^(Nat.digits 10 z).length * x + z)).reverse =
      (Nat.digits 10 x).reverse ++ (Nat.digits 10 z).reverse := by
  rw [Nat.add_comm, ← Nat.digits_append_digits (by decide), List.reverse_append]

/- Keep an unconsumed positive suffix through some boundary of the old
sequence. We can make this suffix arbitrarily large by moving the boundary. -/
private def Room (f : ℕ → ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ y ∈ l, 0 < y) ∧
    ∃ N z, 0 < z ∧ tape l ++ (Nat.digits 10 z).reverse = digitStr f N

private lemma room_grow {f : ℕ → ℕ} (hf : Valid f) {l : List ℕ} (h : Room f l) :
    ∃ w : ℕ, Room f (l ++ [w]) := by
  have more (b : ℕ) : ∃ N z, b < z ∧ tape l ++ (Nat.digits 10 z).reverse = digitStr f N := by
    induction b with
    | zero => exact h.2.2
    | succ b ih =>
      obtain ⟨N, z, hz, he⟩ := ih
      refine ⟨N+1, 10^(Nat.digits 10 (f N)).length * z + f N, ?_, ?_⟩
      · have hle := Nat.le_mul_of_pos_left z (by positivity : 0 < 10^(Nat.digits 10 (f N)).length)
        have := hf.2.1 N
        omega
      · rw [join_digits, digit_add, ← he, List.append_assoc]
  obtain ⟨N, z, hz, he⟩ := more l.sum
  refine ⟨z, ?_, ?_, N+1, f N, hf.2.1 N, ?_⟩
  · have fresh : z ∉ l := fun hz' => (not_le.mpr hz) (List.single_le_sum (fun _ _ => Nat.zero_le _) z hz')
    simp [List.nodup_append, h.1]
    rintro a ha rfl
    exact fresh ha
  · simp only [List.mem_append, List.mem_singleton]
    rintro y (hy | rfl)
    · exact h.2.1 y hy
    · omega
  · rw [digit_add, ← he, tape_add]
    simp [tape]

private lemma inherit_sim {g : ℕ → ℕ} {n m : ℕ} (le : n ≤ m)
    {w : List ℕ} (h : SelfSimilar (digitStr g m ++ w)) : SelfSimilar (digitStr g n) := by
  obtain ⟨u, hu⟩ : ∃ u, digitStr g m = digitStr g n ++ u := by
    clear h
    induction m, le using Nat.le_induction with
    | base => exact ⟨[], (List.append_nil _).symm⟩
    | succ m _ ih =>
      obtain ⟨v, hv⟩ := ih
      rw [digit_add, hv, List.append_assoc]
      exact ⟨_, rfl⟩
  rw [hu, List.append_assoc] at h
  intro i hi
  have e := h i (by rw [List.length_append]; omega)
  rwa [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)] at e

private lemma room_extend {f : ℕ → ℕ} (hf : Valid f) {l : List ℕ} (h : Room f l) :
    Extendable l := by
  classical
  let A := {s : List ℕ // Room f s}
  let next (s : A) := Classical.choose (room_grow hf s.property)
  let step (s : A) : A := ⟨s.val ++ [next s], Classical.choose_spec (room_grow hf s.property)⟩
  let L (n : ℕ) := Nat.rec (motive := fun _ => A) ⟨l,h⟩ (fun _ s => step s) n
  let g (i : ℕ) := if i < l.length then l.getD i 0 else next (L (i-l.length))
  have start (i : ℕ) (hi : i < l.length) : g i = l.getD i 0 := if_pos hi
  have agrees (n : ℕ) : (List.range (l.length+n)).map g = (L n).val := by
    induction n with
    | zero =>
      change (List.range l.length).map g = l
      apply List.ext_getElem (by simp)
      intro i _ hi
      rw [List.getElem_map, List.getElem_range, start i hi, List.getD_eq_getElem _ _ hi]
    | succ n ih =>
      rw [← Nat.add_assoc, List.range_succ, List.map_append, ih]
      have e : g (l.length+n) = next (L n) := by simp [g]
      rw [List.map_singleton, e]
  have good (n : ℕ) : Room f ((List.range (l.length+n)).map g) := by
    rw [agrees]
    exact (L n).property
  refine ⟨g, ⟨?_, ?_, ?_⟩, start⟩
  · intro i j hij
    have nd := (good (i+j+1)).1
    apply (nd.getElem_inj_iff (i := i) (j := j) (hi := by simp; omega) (hj := by simp; omega)).mp
    simp only [List.getElem_map, List.getElem_range]
    exact hij
  · intro i
    exact (good (i+1)).2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  · intro n
    obtain ⟨N, z, _, e⟩ := (good n).2.2
    have hs := hf.2.2 N
    rw [← e] at hs
    apply inherit_sim (m := l.length+n) (w := (Nat.digits 10 z).reverse) (by omega)
    simpa only [digitStr, tape, List.map_map, Function.comp_def] using hs

theorem OMA.solution : OMA.R_oeis_a303462_R1_H2_R3.H3 := by
  intro x z k hx hz he
  let C := {m : ℕ | Extendable (terms k ++ [m])}
  have least : a (k+1) = sInf C := by
    change (terms k ++ [sInf C]).getD (k+1-1) 0 = _
    rw [Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (terms_length k).le, terms_length,
      Nat.sub_self]
    rfl
  have hg : x < a (k+1) := by
    rw [he]
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) (Nat.lt_add_of_pos_right hz)
  have nonempty : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at least
    omega
  obtain ⟨f, hf, h⟩ := (show Extendable (terms k ++ [sInf C]) from Nat.sInf_mem nonempty)
  have pre (i : ℕ) (hi : i < k) : f i = (terms k).getD i 0 := by
    rw [h i (by simp [terms_length]; omega), List.getD_append _ _ _ _ (by rwa [terms_length])]
  have prefix_eq : (List.range k).map f = terms k := by
    apply List.ext_getElem (by simp [terms_length])
    intro i _ hi
    rw [List.getElem_map, List.getElem_range, pre i (by rwa [terms_length] at hi),
      List.getD_eq_getElem _ _ hi]
  have last : f k = 10^(Nat.digits 10 z).length * x + z := by
    rw [h k (by simp [terms_length]), List.getD_append_right _ _ _ _ (terms_length k).le,
      terms_length, Nat.sub_self, ← he, least]
    rfl
  by_contra absent
  have fresh : x ∉ terms k := by
    rw [← prefix_eq]
    intro mem
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hi
    apply absent
    refine ⟨i, lt, ?_⟩
    rw [pre i lt] at eq
    rw [← terms_getD_eq_a (N := k) (by omega) (by omega), Nat.add_sub_cancel]
    exact eq
  apply (not_le.mpr hg)
  rw [least]
  apply Nat.sInf_le
  apply room_extend hf
  refine ⟨?_, ?_, k+1, z, hz, ?_⟩
  · have nd : (terms k).Nodup := by
      rw [← prefix_eq]
      exact List.nodup_range.map hf.1
    simp [List.nodup_append, nd]
    rintro a ha rfl
    exact fresh ha
  · simp only [List.mem_append, List.mem_singleton]
    rintro y (hy | rfl)
    · rw [← prefix_eq] at hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact hf.2.1 i
    · exact hx
  · rw [digit_add, last, join_digits, ← prefix_eq, tape_add]
    simp [tape, digitStr, Function.comp_def]
