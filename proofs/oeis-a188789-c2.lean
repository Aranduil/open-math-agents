import OMAStatements.S_oeis_a188789_c2

open OMA.S_oeis_a188789_c2
open scoped BigOperators

private def Q (f : ℕ → ℤ) : Prop :=
  ∃ a b c d e : ℤ, ∀ n : ℕ, 10 ≤ n →
    f n = a * (n : ℤ)^4 + b * (n : ℤ)^3 + c * (n : ℤ)^2 + d * n + e

private theorem qzero : Q (fun _ => 0) :=
  ⟨0, 0, 0, 0, 0, by simp⟩

private theorem qadd {f g : ℕ → ℤ} (hf : Q f) (hg : Q g) :
    Q (fun n => f n + g n) := by
  obtain ⟨a,b,c,d,e,h⟩ := hf
  obtain ⟨A,B,C,D,E,H⟩ := hg
  exact ⟨a+A,b+B,c+C,d+D,e+E, fun n hn => by dsimp only; rw [h n hn, H n hn]; ring⟩

private theorem qmul {f : ℕ → ℤ} (hf : Q f) (u : ℤ) :
    Q (fun n => u * f n) := by
  obtain ⟨a,b,c,d,e,h⟩ := hf
  exact ⟨u*a,u*b,u*c,u*d,u*e, fun n hn => by dsimp only; rw [h n hn]; ring⟩

private theorem qsum {α : Type} (s : Finset α) (f : α → ℕ → ℤ)
    (hf : ∀ i ∈ s, Q (f i)) : Q (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using qzero
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      qadd (hf i (Finset.mem_insert_self _ _))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private def bounded (b : ℤ) (p : Point) : Prop :=
  ∀ i, -b ≤ coord p i ∧ coord p i ≤ b

private theorem shiftBound {b u : ℤ} {p : Point} (hp : bounded b p)
    (hu : -1 ≤ u ∧ u ≤ 1) (j : ℕ) : bounded (b+1) (shift p u j) := by
  intro i
  have h := hp i
  rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;>
    simp only [coord, shift] at h ⊢ <;> omega

private theorem foldBound (op : ℤ → ℤ → ℤ)
    (hop : ∀ a x : ℤ, -5 ≤ a ∧ a ≤ 5 → -5 ≤ x ∧ x ≤ 5 →
      -5 ≤ op a x ∧ op a x ≤ 5)
    (v : List Point) (i : ℕ) (hv : ∀ p ∈ v, bounded 5 p)
    (a : ℤ) (ha : -5 ≤ a ∧ a ≤ 5) :
    -5 ≤ v.foldl (fun z p => op z (coord p i)) a ∧
      v.foldl (fun z p => op z (coord p i)) a ≤ 5 := by
  induction v generalizing a with
  | nil => exact ha
  | cons p v ih =>
    exact ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)) _
      (hop a (coord p i) ha (hv p (by simp) i))

private def span (v : List Point) (i : ℕ) : ℤ :=
  v.foldl (fun a p => max a (coord p i)) 0 -
    v.foldl (fun a p => min a (coord p i)) 0

private theorem qt (v : List Point) (hv : ∀ p ∈ v, bounded 5 p) :
    Q (fun n => (translations n v : ℤ)) := by
  have hs (i : ℕ) : span v i ≤ 10 := by
    have h₁ := foldBound max (by intro a x ha hx; omega) v i hv 0 (by omega)
    have h₂ := foldBound min (by intro a x ha hx; omega) v i hv 0 (by omega)
    unfold span
    omega
  let a := span v 0
  let b := span v 1
  let c := span v 2
  let d := span v 3
  refine ⟨1, -(a+b+c+d), a*b+a*c+a*d+b*c+b*d+c*d,
    -(a*b*c+a*b*d+a*c*d+b*c*d), a*b*c*d, ?_⟩
  intro n hn
  have h (i : ℕ) : (((n : ℤ) - span v i).toNat : ℤ) = (n : ℤ) - span v i :=
    Int.toNat_of_nonneg (by have := hs i; omega)
  change ((∏ i ∈ Finset.range 4, ((n : ℤ) - span v i).toNat : ℕ) : ℤ) = _
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_mul, Nat.cast_one, h]
  change 1 * ((n : ℤ)-a) * ((n : ℤ)-b) * ((n : ℤ)-c) * ((n : ℤ)-d) = _
  ring

private theorem qe (m h : ℕ) (b : ℤ) (p : Point) (v : List Point)
    (hb : b + m = 5) (hp : bounded b p) (hv : ∀ q ∈ v, bounded b q) :
    Q (fun n => (extend n m h p v : ℤ)) := by
  induction m generalizing h b p v with
  | zero =>
    have : b = 5 := by omega
    subst b
    exact qt v hv
  | succ m ih =>
    have next (u : ℤ) (hu : -1 ≤ u ∧ u ≤ 1) (i h' : ℕ) :
        Q (fun n => if shift p u i ∈ v then 0
          else (extend n m h' (shift p u i) (shift p u i :: v) : ℤ)) := by
      by_cases hm : shift p u i ∈ v
      · simpa only [if_pos hm] using qzero
      · simp only [if_neg hm]
        have hs := shiftBound hp hu i
        apply ih h' (b+1) _ _ (by omega) hs
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hs
        · intro j
          have := hv q hq j
          omega
    have old := qsum (Finset.range h) _ (fun i _ =>
      qadd (next 1 (by omega) i h) (next (-1) (by omega) i h))
    have new := qmul (next 1 (by omega) h (h+1)) ((2*(4-h) : ℕ) : ℤ)
    by_cases hh : h < 4
    · simpa only [extend, hh, if_true, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
        apply_ite, Nat.cast_zero] using qadd old new
    · simpa only [extend, hh, if_false, add_zero, Nat.cast_add, Nat.cast_sum,
        apply_ite, Nat.cast_zero] using old

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188789_c2.main := by
  have hQ : Q sequence := qe 5 0 0 (0,0,0,0) [(0,0,0,0)] (by norm_num)
    (by intro i; rcases i with _ | _ | _ | i <;> simp [coord])
    (by intro p hp; simp only [List.mem_singleton] at hp; subst p
        intro i; rcases i with _ | _ | _ | i <;> simp [coord])
  obtain ⟨a,b,c,d,e,H⟩ := hQ
  have large (n : ℕ) (hn : 15 ≤ n) :
      lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = 0 := by
    simp only [lag, if_pos (show 0 ≤ n by omega), Nat.sub_zero,
      if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega)]
    rw [H n (by omega), H (n-1) (by omega), H (n-2) (by omega),
        H (n-3) (by omega), H (n-4) (by omega), H (n-5) (by omega)]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
      Nat.cast_sub (show 5 ≤ n by omega)]
    ring
  have first (n : ℕ) :
      lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n := by
    by_cases hn : 15 ≤ n
    · rw [large n hn]
      unfold numerator
      split_ifs <;> omega
    · interval_cases n <;> decide
  refine ⟨first, fun k => ?_⟩
  have h := first (k+10)
  have hz : numerator (k+10) = 0 := by
    unfold numerator
    split_ifs <;> omega
  rw [hz] at h
  simp only [lag, if_pos (show 0 ≤ k+10 by omega), Nat.sub_zero,
    if_pos (show 1 ≤ k+10 by omega), if_pos (show 2 ≤ k+10 by omega),
    if_pos (show 3 ≤ k+10 by omega), if_pos (show 4 ≤ k+10 by omega),
    if_pos (show 5 ≤ k+10 by omega)] at h
  change sequence (k+10) - 5*sequence (k+9) + 10*sequence (k+8) -
    10*sequence (k+7) + 5*sequence (k+6) - sequence (k+5) = 0 at h
  linarith
