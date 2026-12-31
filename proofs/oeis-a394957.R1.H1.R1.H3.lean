import OMAReductions.R_oeis_a394957_R1_H1_R1
open Bool (and_eq_true)
open Finset (mem_filter mem_product mem_range)

-- Rows 351 to 400: each row of binomials is generated multiplicatively and all pair sums are
-- shown distinct: a collision c_i + c_j = c_k + c_l with i < k <= l < j forces c_j <= 2 c_l, so
-- only close pairs (l, j) need a difference test, done in the kernel; listed exceptional rows
-- are kept apart.

namespace OMA.A394957B5

open OMA.S_oeis_a394957

def rowGen (n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | m + 1, i, c => c :: rowGen n m (i + 1) (c * (n - i) / (i + 1))

theorem choose_step (n i : ℕ) : n.choose i * (n - i) / (i + 1) = n.choose (i + 1) := by
  rw [← Nat.choose_succ_right_eq]
  exact Nat.mul_div_cancel _ (Nat.succ_pos i)

theorem rowGen_mem (n : ℕ) : ∀ m i v, v ∈ rowGen n m i (n.choose i) →
    ∃ t, i ≤ t ∧ t < i + m ∧ v = n.choose t := by
  intro m
  induction m with
  | zero => intro i v h; simp [rowGen] at h
  | succ m ih =>
    intro i v h
    rw [rowGen, List.mem_cons, choose_step] at h
    rcases h with h | h
    · exact ⟨i, le_rfl, by omega, h⟩
    · obtain ⟨t, h1, h2, h3⟩ := ih (i + 1) v h
      exact ⟨t, by omega, by omega, h3⟩

theorem rowGen_length (n : ℕ) : ∀ m i c, (rowGen n m i c).length = m := by
  intro m
  induction m with
  | zero => intro i c; rfl
  | succ m ih => intro i c; simp [rowGen, ih]

def sums : List ℕ → List ℕ
  | [] => []
  | a :: rest => (a + a) :: (rest.map (a + ·) ++ sums rest)

theorem sums_mem : ∀ (l : List ℕ) (x : ℕ), x ∈ sums l → ∃ a ∈ l, ∃ b ∈ l, x = a + b := by
  intro l
  induction l with
  | nil => intro x h; simp [sums] at h
  | cons a rest ih =>
    intro x h
    simp only [sums, List.mem_cons, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨b, hb, h⟩ | h
    · exact ⟨a, List.mem_cons_self .., a, List.mem_cons_self .., h⟩
    · exact ⟨a, List.mem_cons_self .., b, List.mem_cons_of_mem _ hb, h.symm⟩
    · obtain ⟨c, hc, d, hd, e⟩ := ih x h
      exact ⟨c, List.mem_cons_of_mem _ hc, d, List.mem_cons_of_mem _ hd, e⟩

theorem sums_length : ∀ l : List ℕ, 2 * (sums l).length = l.length * (l.length + 1) := by
  intro l
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [sums, List.length_cons, List.length_append, List.length_map]
    nlinarith [ih]

def CP (L : List ℕ) : Prop := ∀ a ∈ L, ∀ x ∈ L, ∀ y ∈ L, ∀ b ∈ L,
  a < x → x ≤ y → y < b → b ≤ 2 * y → a + b ≠ x + y

theorem sums_nodup : ∀ L : List ℕ, L.Pairwise (· < ·) → CP L → (sums L).Nodup := by
  intro L
  induction L with
  | nil => intro _ _; simp [sums]
  | cons a rest ih =>
    intro hp hc
    rw [List.pairwise_cons] at hp
    have hc' : CP rest := fun a' ha' x hx y hy b hb =>
      hc a' (List.mem_cons_of_mem _ ha') x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy) b (List.mem_cons_of_mem _ hb)
    have ihn := ih hp.2 hc'
    have hrn : rest.Nodup := hp.2.imp (fun h => ne_of_lt h)
    simp only [sums]
    refine List.nodup_cons.2 ⟨?_, List.Nodup.append (hrn.map (add_right_injective a)) ihn ?_⟩
    · intro hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
        have := hp.1 b hb
        omega
      · obtain ⟨x, hx, y, hy, e⟩ := sums_mem rest _ hm
        have := hp.1 x hx
        have := hp.1 y hy
        omega
    · intro z hz1 hz2
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz1
      obtain ⟨x, hx, y, hy, e⟩ := sums_mem rest _ hz2
      have hax := hp.1 x hx
      have hay := hp.1 y hy
      rcases le_total x y with hxy | hxy
      · exact hc a (List.mem_cons_self ..) x (List.mem_cons_of_mem _ hx) y
          (List.mem_cons_of_mem _ hy) b (List.mem_cons_of_mem _ hb) hax hxy (by omega) (by omega) e
      · exact hc a (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) x
          (List.mem_cons_of_mem _ hx) b (List.mem_cons_of_mem _ hb) hay hxy (by omega) (by omega)
          (by omega)

def shiftOK (D y : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | _ + 1, _ :: _, [] => true
  | f + 1, x :: xs, t :: ts =>
      if y < x then true
      else if x = t + D then false
      else if x < t + D then shiftOK D y f xs (t :: ts)
      else shiftOK D y f (x :: xs) ts

theorem shiftOK_spec (D y : ℕ) : ∀ f (A B : List ℕ), A.Pairwise (· < ·) → B.Pairwise (· < ·) →
    shiftOK D y f A B = true → ∀ x ∈ A, ∀ t ∈ B, x ≤ y → x ≠ t + D := by
  intro f
  induction f with
  | zero => intro A B _ _ h; simp [shiftOK] at h
  | succ f ih =>
    intro A B hA hB h x' hx' t' ht' hxy e
    cases A with
    | nil => simp at hx'
    | cons x xs =>
      cases B with
      | nil => simp at ht'
      | cons t ts =>
        have hA' := List.pairwise_cons.1 hA
        have hB' := List.pairwise_cons.1 hB
        have hxle : x ≤ x' := by
          rcases List.mem_cons.1 hx' with e1 | hm
          · omega
          · exact le_of_lt (hA'.1 x' hm)
        have htle : t ≤ t' := by
          rcases List.mem_cons.1 ht' with e1 | hm
          · omega
          · exact le_of_lt (hB'.1 t' hm)
        rw [shiftOK] at h
        by_cases h1 : y < x
        · omega
        rw [if_neg h1] at h
        by_cases h2 : x = t + D
        · rw [if_pos h2] at h; exact absurd h (by decide)
        rw [if_neg h2] at h
        by_cases h3 : x < t + D
        · rw [if_pos h3] at h
          rcases List.mem_cons.1 hx' with e1 | hm
          · omega
          · exact ih xs (t :: ts) hA'.2 hB h x' hm t' ht' hxy e
        · rw [if_neg h3] at h
          rcases List.mem_cons.1 ht' with e1 | hm
          · omega
          · exact ih (x :: xs) ts hA hB'.2 h x' hx' t' hm hxy e

def inner (G : List ℕ) (y : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => if b ≤ 2 * y then shiftOK (b - y) y (2 * G.length + 2) G G && inner G y bs else true

def outer (G : List ℕ) : List ℕ → Bool
  | [] => true
  | y :: rest => inner G y rest && outer G rest

theorem inner_spec (G : List ℕ) (y : ℕ) : ∀ M : List ℕ, M.Pairwise (· < ·) → inner G y M = true →
    ∀ b ∈ M, b ≤ 2 * y → shiftOK (b - y) y (2 * G.length + 2) G G = true := by
  intro M
  induction M with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro hp h b hb hb2
    rw [List.pairwise_cons] at hp
    rw [inner] at h
    split_ifs at h with hc
    · rw [and_eq_true] at h
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1
      · exact ih hp.2 h.2 b hb hb2
    · rcases List.mem_cons.1 hb with rfl | hb
      · omega
      · have := hp.1 b hb; omega

theorem outer_spec (G : List ℕ) : ∀ M : List ℕ, M.Pairwise (· < ·) → outer G M = true →
    ∀ y ∈ M, ∀ b ∈ M, y < b → b ≤ 2 * y → shiftOK (b - y) y (2 * G.length + 2) G G = true := by
  intro M
  induction M with
  | nil => intro _ _ y hy; simp at hy
  | cons c cs ih =>
    intro hp h y hy b hb hyb hb2
    rw [outer, and_eq_true] at h
    have hp' := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 hy with ey | hy2
    · subst ey
      rcases List.mem_cons.1 hb with eb | hb3
      · omega
      · exact inner_spec G y cs hp'.2 h.1 b hb3 hb2
    · rcases List.mem_cons.1 hb with eb | hb3
      · have := hp'.1 y hy2; omega
      · exact ih hp'.2 h.2 y hy2 b hb3 hyb hb2

theorem chkC_spec (L : List ℕ) (hp : L.Pairwise (· < ·)) (h : outer L L = true) : CP L := by
  intro a ha x hx y hy b hb hax hxy hyb hb2 e
  have hs := outer_spec L L hp h y hy b hb hyb hb2
  exact shiftOK_spec (b - y) y _ L L hp hp hs x hx a ha hxy (by omega)

def incr : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && incr (b :: rest)

theorem incr_chain : ∀ l : List ℕ, incr l = true → List.IsChain (· < ·) l
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, h => by
      simp only [incr, and_eq_true, decide_eq_true_eq] at h
      exact List.isChain_cons_cons.2 ⟨h.1, incr_chain (b :: rest) h.2⟩

theorem incr_nodup (l : List ℕ) (h : incr l = true) : l.Nodup :=
  (List.isChain_iff_pairwise.1 (incr_chain l h)).imp (fun h => ne_of_lt h)

def chk (n : ℕ) : Bool := incr (rowGen n (n / 2 + 1) 0 1) && outer (rowGen n (n / 2 + 1) 0 1) (rowGen n (n / 2 + 1) 0 1)

theorem chk_spec (n : ℕ) (h : chk n = true) : (n / 2 + 2).choose 2 ≤ (sumset n).card := by
  have hcs : rowGen n (n / 2 + 1) 0 1 = rowGen n (n / 2 + 1) 0 (n.choose 0) := by
    rw [Nat.choose_zero_right]
  simp only [chk, and_eq_true] at h
  have hpw := List.isChain_iff_pairwise.1 (incr_chain _ h.1)
  have hnd : (sums (rowGen n (n / 2 + 1) 0 1)).Nodup :=
    sums_nodup _ hpw (chkC_spec _ hpw h.2)
  have hsub : (sums (rowGen n (n / 2 + 1) 0 1)).toFinset ⊆ sumset n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := sums_mem _ _ hx
    rw [hcs] at ha hb
    obtain ⟨i, -, hi, rfl⟩ := rowGen_mem n _ 0 a ha
    obtain ⟨j, -, hj, rfl⟩ := rowGen_mem n _ 0 b hb
    unfold sumset
    rw [Finset.mem_image]
    rcases le_total i j with hij | hij
    · exact ⟨(i, j), by simp only [mem_filter, mem_product, mem_range]; omega, rfl⟩
    · exact ⟨(j, i), by simp only [mem_filter, mem_product, mem_range]; omega,
        Nat.add_comm _ _⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at hcard
  have hlen := sums_length (rowGen n (n / 2 + 1) 0 1)
  rw [rowGen_length] at hlen
  rw [Nat.choose_two_right, show n / 2 + 2 - 1 = n / 2 + 1 by omega]
  have e : (n / 2 + 2) * (n / 2 + 1) = (sums (rowGen n (n / 2 + 1) 0 1)).length * 2 := by
    linarith
  rw [e, Nat.mul_div_cancel _ (by norm_num)]
  exact hcard

def exList : List ℕ := [357, 358, 359, 396, 397, 398]

set_option maxHeartbeats 0 in
section
set_option maxRecDepth 100000 in
section
theorem chunk0 : 351 ∈ exList ∨ chk 351 = true := by decide +kernel
theorem chunk1 : 352 ∈ exList ∨ chk 352 = true := by decide +kernel
theorem chunk2 : 353 ∈ exList ∨ chk 353 = true := by decide +kernel
theorem chunk3 : 354 ∈ exList ∨ chk 354 = true := by decide +kernel
theorem chunk4 : 355 ∈ exList ∨ chk 355 = true := by decide +kernel
theorem chunk5 : 356 ∈ exList ∨ chk 356 = true := by decide +kernel
theorem chunk6 : 357 ∈ exList ∨ chk 357 = true := by decide +kernel
theorem chunk7 : 358 ∈ exList ∨ chk 358 = true := by decide +kernel
theorem chunk8 : 359 ∈ exList ∨ chk 359 = true := by decide +kernel
theorem chunk9 : 360 ∈ exList ∨ chk 360 = true := by decide +kernel
theorem chunk10 : 361 ∈ exList ∨ chk 361 = true := by decide +kernel
theorem chunk11 : 362 ∈ exList ∨ chk 362 = true := by decide +kernel
theorem chunk12 : 363 ∈ exList ∨ chk 363 = true := by decide +kernel
theorem chunk13 : 364 ∈ exList ∨ chk 364 = true := by decide +kernel
theorem chunk14 : 365 ∈ exList ∨ chk 365 = true := by decide +kernel
theorem chunk15 : 366 ∈ exList ∨ chk 366 = true := by decide +kernel
theorem chunk16 : 367 ∈ exList ∨ chk 367 = true := by decide +kernel
theorem chunk17 : 368 ∈ exList ∨ chk 368 = true := by decide +kernel
theorem chunk18 : 369 ∈ exList ∨ chk 369 = true := by decide +kernel
theorem chunk19 : 370 ∈ exList ∨ chk 370 = true := by decide +kernel
theorem chunk20 : 371 ∈ exList ∨ chk 371 = true := by decide +kernel
theorem chunk21 : 372 ∈ exList ∨ chk 372 = true := by decide +kernel
theorem chunk22 : 373 ∈ exList ∨ chk 373 = true := by decide +kernel
theorem chunk23 : 374 ∈ exList ∨ chk 374 = true := by decide +kernel
theorem chunk24 : 375 ∈ exList ∨ chk 375 = true := by decide +kernel
theorem chunk25 : 376 ∈ exList ∨ chk 376 = true := by decide +kernel
theorem chunk26 : 377 ∈ exList ∨ chk 377 = true := by decide +kernel
theorem chunk27 : 378 ∈ exList ∨ chk 378 = true := by decide +kernel
theorem chunk28 : 379 ∈ exList ∨ chk 379 = true := by decide +kernel
theorem chunk29 : 380 ∈ exList ∨ chk 380 = true := by decide +kernel
theorem chunk30 : 381 ∈ exList ∨ chk 381 = true := by decide +kernel
theorem chunk31 : 382 ∈ exList ∨ chk 382 = true := by decide +kernel
theorem chunk32 : 383 ∈ exList ∨ chk 383 = true := by decide +kernel
theorem chunk33 : 384 ∈ exList ∨ chk 384 = true := by decide +kernel
theorem chunk34 : 385 ∈ exList ∨ chk 385 = true := by decide +kernel
theorem chunk35 : 386 ∈ exList ∨ chk 386 = true := by decide +kernel
theorem chunk36 : 387 ∈ exList ∨ chk 387 = true := by decide +kernel
theorem chunk37 : 388 ∈ exList ∨ chk 388 = true := by decide +kernel
theorem chunk38 : 389 ∈ exList ∨ chk 389 = true := by decide +kernel
theorem chunk39 : 390 ∈ exList ∨ chk 390 = true := by decide +kernel
theorem chunk40 : 391 ∈ exList ∨ chk 391 = true := by decide +kernel
theorem chunk41 : 392 ∈ exList ∨ chk 392 = true := by decide +kernel
theorem chunk42 : 393 ∈ exList ∨ chk 393 = true := by decide +kernel
theorem chunk43 : 394 ∈ exList ∨ chk 394 = true := by decide +kernel
theorem chunk44 : 395 ∈ exList ∨ chk 395 = true := by decide +kernel
theorem chunk45 : 396 ∈ exList ∨ chk 396 = true := by decide +kernel
theorem chunk46 : 397 ∈ exList ∨ chk 397 = true := by decide +kernel
theorem chunk47 : 398 ∈ exList ∨ chk 398 = true := by decide +kernel
theorem chunk48 : 399 ∈ exList ∨ chk 399 = true := by decide +kernel
theorem chunk49 : 400 ∈ exList ∨ chk 400 = true := by decide +kernel
end
end


theorem exc_spec (n : ℕ) (h : n ∈ exList) : n = 6 ∨ n = 7 ∨ n = 19 ∨ n = 52 ∨
    ∃ d : ℕ, 4 ≤ d ∧ (n + 4 = d^2 ∨ n + 3 = d^2 ∨ n + 2 = d^2) := by
  simp only [exList, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨19, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨19, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨19, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨20, by decide, by decide⟩)))

theorem cover (n : ℕ) (h1 : 350 < n) (h2 : n ≤ 400) : n ∈ exList ∨ chk n = true := by
  interval_cases n
  exacts [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15, chunk16, chunk17, chunk18, chunk19, chunk20, chunk21, chunk22, chunk23, chunk24, chunk25, chunk26, chunk27, chunk28, chunk29, chunk30, chunk31, chunk32, chunk33, chunk34, chunk35, chunk36, chunk37, chunk38, chunk39, chunk40, chunk41, chunk42, chunk43, chunk44, chunk45, chunk46, chunk47, chunk48, chunk49]

end OMA.A394957B5

theorem OMA.solution : OMA.R_oeis_a394957_R1_H1_R1.H3 := by
  intro n h1 h2 hlt
  rcases OMA.A394957B5.cover n h1 h2 with h | h
  · exact OMA.A394957B5.exc_spec n h
  · exact absurd (OMA.A394957B5.chk_spec n h) (Nat.not_le.2 hlt)
