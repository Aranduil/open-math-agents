import OMAReductions.R_universal_gluing_smooth_words_R1

-- Credit: @Qwert-ly

section

open OMA.S_universal_gluing_smooth_words OMA.R_universal_gluing_smooth_words_R1

namespace SmoothFactorClosure

-- Removing the first letter changes just one run. If the first
-- two letters agree, the bound forces that run to have length two.
lemma drop_one (x : Nat) (w : List Nat) (h : ∀ k ∈ lengths (x :: w), k ≤ 2) :
    (∀ k ∈ lengths w, k ≤ 2) ∧
    ∃ p, trim (lengths (x :: w)) = p ++ trim (lengths w) := by
  cases w with
  | nil => exact ⟨by simp [lengths], [], by simp [lengths, trim]⟩
  | cons y ys =>
    obtain ⟨k, ks, he⟩ := List.exists_cons_of_ne_nil (lengths_ne_nil (y :: ys) (by simp))
    have hk := lengths_pos (y :: ys) k (by simp [he])
    by_cases eq : x = y
    · simp only [lengths, eq, ↓reduceIte, he, List.headD_cons, List.tail_cons,
        List.forall_mem_cons] at h ⊢
      obtain rfl : k = 1 := by omega
      exact ⟨⟨by decide, h.2⟩, [2], by simp [trim]⟩
    · simp only [lengths, if_neg eq, he, List.forall_mem_cons] at h ⊢
      refine ⟨h.2, ?_⟩
      by_cases h1 : k = 1
      · exact ⟨[1], by simp [trim, h1]⟩
      · exact ⟨[], by simp [trim, h1]⟩

lemma suffix (a b : List Nat) (h : ∀ k ∈ lengths (a ++ b), k ≤ 2) :
    (∀ k ∈ lengths b, k ≤ 2) ∧
    ∃ p, trim (lengths (a ++ b)) = p ++ trim (lengths b) := by
  induction a with
  | nil => exact ⟨h, [], rfl⟩
  | cons x a ih =>
    obtain ⟨ha, p, hp⟩ := drop_one x (a ++ b) h
    obtain ⟨hb, q, hq⟩ := ih ha
    exact ⟨hb, p ++ q, by rw [List.cons_append, hp, hq, List.append_assoc]⟩

lemma lengths_append_exact : ∀ (a b : List Nat) (x y : Nat),
    a.getLast? = some x → b.head? = some y →
    (x = y → ∃ pa ka kb sb, lengths a = pa ++ [ka] ∧ lengths b = kb :: sb ∧
      lengths (a ++ b) = pa ++ (ka + kb) :: sb) ∧
    (x ≠ y → lengths (a ++ b) = lengths a ++ lengths b)
  | [], _, _, _, ha, _ => by simp at ha
  | [x0], b, x, y, ha, hb => by
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      subst ha
      cases b with
      | nil => simp at hb
      | cons y0 ys =>
          simp only [List.head?_cons, Option.some.injEq] at hb
          subst hb
          have hne : lengths (y0 :: ys) ≠ [] := lengths_ne_nil (y0 :: ys) (by simp)
          cases hlen : lengths (y0 :: ys) with
          | nil => exact absurd hlen hne
          | cons kb sb =>
              constructor
              · intro hxy
                subst hxy
                refine ⟨[], 1, kb, sb, by simp [lengths], rfl, ?_⟩
                simp [lengths, hlen, Nat.add_comm]
              · intro hxy
                simp [lengths, hxy, hlen]
  | u :: v :: rest, b, x, y, ha, hb => by
      have ha' : (v :: rest).getLast? = some x := by simpa using ha
      have ih := lengths_append_exact (v :: rest) b x y ha' hb
      have hne_vr : lengths (v :: rest) ≠ [] := lengths_ne_nil (v :: rest) (by simp)
      constructor
      · intro hxy
        rcases ih.1 hxy with ⟨pa, ka, kb, sb, h_vr, h_b, h_ab⟩
        simp only [List.cons_append] at h_ab
        simp only [List.cons_append, lengths]
        rw [h_vr, h_ab]
        cases pa with
        | nil =>
            simp only [List.nil_append]
            split
            · refine ⟨[], ka + 1, kb, sb, by simp, h_b, ?_⟩
              simp only [List.headD_cons, List.tail_cons, List.nil_append, List.cons.injEq, and_true]
              omega
            · refine ⟨[1], ka, kb, sb, by simp, h_b, by simp⟩
        | cons p ps =>
            simp only [List.cons_append]
            split
            · refine ⟨(p + 1) :: ps, ka, kb, sb, by simp, h_b, by simp⟩
            · refine ⟨1 :: p :: ps, ka, kb, sb, by simp, h_b, by simp⟩
      · intro hxy
        have h_ab := ih.2 hxy
        simp only [List.cons_append] at h_ab
        simp only [List.cons_append, lengths]
        rw [h_ab]
        cases hlen : lengths (v :: rest) with
        | nil => exact absurd hlen hne_vr
        | cons m ms =>
            by_cases huv : u = v <;> simp [huv]

lemma lengths_reverse : ∀ w : List Nat, lengths w.reverse = (lengths w).reverse
  | [] => by simp [lengths]
  | [x] => by simp [lengths]
  | x :: y :: rest => by
      have ih := lengths_reverse (y :: rest)
      have hlast : (y :: rest).reverse.getLast? = some y := by simp
      have hhead : [x].head? = some x := rfl
      have hex := lengths_append_exact (y :: rest).reverse [x] y x hlast hhead
      have hrev_eq : (x :: y :: rest).reverse = (y :: rest).reverse ++ [x] := by simp
      rw [hrev_eq]
      by_cases hxy : x = y
      · subst hxy
        rcases hex.1 rfl with ⟨pa, ka, kb, sb, h_rev, h_x, h_app⟩
        simp [lengths] at h_x
        rcases h_x with ⟨hkb, rfl⟩
        subst hkb
        rw [h_app]
        have h_yr : lengths (x :: rest) = ka :: pa.reverse := by
          have h1 := congrArg List.reverse ih
          rw [List.reverse_reverse, h_rev] at h1
          simpa using h1.symm
        simp [lengths, h_yr]
      · have h_app := hex.2 (Ne.symm hxy)
        rw [h_app, ih]
        simp [lengths, hxy]

lemma trim_append_of_ne_nil : ∀ (p q : List Nat), p ≠ [] → trim (p ++ q) = trim p ++ q
  | [], _, h => absurd rfl h
  | x :: xs, q, _ => by
      unfold trim
      simp only [List.cons_append, List.head?_cons, List.tail_cons]
      by_cases hx : x = 1 <;> simp [hx]

lemma rtrim_append_of_ne_nil (p q : List Nat) (hq : q ≠ []) :
    (trim (p ++ q).reverse).reverse = p ++ (trim q.reverse).reverse := by
  rw [List.reverse_append, trim_append_of_ne_nil q.reverse p.reverse (by simpa using hq)]
  simp

lemma trim_rtrim_comm (l : List Nat) :
    (trim (trim l).reverse).reverse = trim (trim l.reverse).reverse := by
  rcases l with _ | ⟨x, xs⟩
  · simp [trim]
  rcases List.eq_nil_or_concat xs with rfl | ⟨m, z, rfl⟩
  · by_cases hx : x = 1 <;> simp [trim, hx]
  · by_cases hx : x = 1 <;> by_cases hz : z = 1 <;> simp [trim, hx, hz]

lemma rev_le (b c : List Nat) (h : ∀ k ∈ lengths (b ++ c), k ≤ 2) :
    ∀ k ∈ lengths (c.reverse ++ b.reverse), k ≤ 2 := fun k hk =>
  h k (by rwa [← List.reverse_append, lengths_reverse, List.mem_reverse] at hk)

lemma lengths_factor_le (a b c : List Nat) (h : ∀ k ∈ lengths (a ++ b ++ c), k ≤ 2) :
    ∀ k ∈ lengths b, k ≤ 2 := fun k hk =>
  (suffix c.reverse b.reverse
    (rev_le b c (suffix a (b ++ c) (by simpa using h)).1)).1 k
    (by rwa [lengths_reverse, List.mem_reverse])

lemma deriv_factor (a b c : List Nat) (h : ∀ k ∈ lengths (a ++ b ++ c), k ≤ 2) :
    ∃ a' c' : List Nat, deriv (a ++ b ++ c) = a' ++ deriv b ++ c' := by
  have h_assoc : ∀ k ∈ lengths (a ++ (b ++ c)), k ≤ 2 := by
    simpa [List.append_assoc] using h
  obtain ⟨hb, p, hp⟩ := suffix a (b ++ c) h_assoc
  obtain ⟨-, q_rev, hq_rev⟩ := suffix c.reverse b.reverse (rev_le b c hb)
  have h_rtrim_bc : (trim (lengths (b ++ c)).reverse).reverse =
      (trim (lengths b).reverse).reverse ++ q_rev.reverse := by
    rw [← lengths_reverse, List.reverse_append, hq_rev, lengths_reverse, List.reverse_append]
  by_cases hdb : deriv b = []
  · exact ⟨[], deriv (a ++ b ++ c), by simp [hdb]⟩
  have hrb_ne : (trim (lengths b).reverse).reverse ≠ [] := by
    intro hnil
    apply hdb
    unfold deriv
    rw [trim_rtrim_comm, hnil]
    rfl
  have key : trim (trim (lengths (b ++ c)).reverse).reverse = deriv b ++ q_rev.reverse := by
    rw [h_rtrim_bc, trim_append_of_ne_nil _ _ hrb_ne, ← trim_rtrim_comm]
    rfl
  have htbc_ne : trim (lengths (b ++ c)) ≠ [] := by
    intro hnil
    apply hdb
    have : trim (trim (lengths (b ++ c)).reverse).reverse = [] := by
      rw [← trim_rtrim_comm, hnil]
      rfl
    rw [key] at this
    exact (List.append_eq_nil_iff.1 this).1
  refine ⟨p, q_rev.reverse, ?_⟩
  show (trim (trim (lengths (a ++ b ++ c))).reverse).reverse = _
  rw [List.append_assoc, hp, rtrim_append_of_ne_nil p _ htbc_ne, trim_rtrim_comm, key]
  simp

lemma smooth_factor_level : ∀ (n : Nat) (a b c : List Nat), Smooth (a ++ b ++ c) →
    (∀ x ∈ level b n, x = 1 ∨ x = 2) ∧ ∀ k ∈ lengths (level b n), k ≤ 2
  | 0, a, b, c, hs => by
      have h0 := hs 0
      simp only [level] at h0 ⊢
      refine ⟨fun x hx => h0.1 x ?_, lengths_factor_le a b c h0.2⟩
      simp [hx]
  | n + 1, a, b, c, hs => by
      obtain ⟨a', c', hfac⟩ := deriv_factor a b c (hs 0).2
      rw [← level_deriv]
      exact smooth_factor_level n a' (deriv b) c' (hfac ▸ smooth_deriv hs)

end SmoothFactorClosure

theorem OMA.solution : OMA.R_universal_gluing_smooth_words_R1.H2 := by
  intro a b c hs n
  exact SmoothFactorClosure.smooth_factor_level n a b c hs

end
