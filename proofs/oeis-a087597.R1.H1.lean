import OMAReductions.R_oeis_a087597_R1

-- Credit: @YizhiJiao for the original edge reader and block argument
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/172849
-- Credit: @sashaMSU for the affine iteration proof
namespace DigitBlocks
open OMA.S_oeis_a087597

private def R (g : Fin 10 → Fin 10 → ℕ) (d : Fin 10) : List (Fin 10) → ℕ
  | [] => 0
  | x :: xs => g x (xs.headD d) + 10 * R g d xs

variable (g : Fin 10 → Fin 10 → ℕ) (d : Fin 10)

private lemma joinR (u v : List (Fin 10)) :
    R g d (u ++ v) = R g (v.headD d) u + 10^u.length * R g d v := by
  induction u with
  | nil => simp [R]
  | cons x u ih =>
    rw [List.cons_append, R, R, ih, List.length_cons, pow_succ,
      show (u ++ v).headD d = u.headD (v.headD d) by cases u <;> rfl]
    ring

private lemma stretch (l u w : List (Fin 10)) (a : Fin 10) (k : ℕ) :
    let q : ℕ := 10^(u.length+1)
    let H := R g d (a :: w)
    R g d (l ++ ((List.replicate k (a :: u)).flatten ++ a :: w)) =
      R g a l + 10^l.length * (H + (∑ i ∈ Finset.range k, q^i) *
        (R g a (a :: u) + (q-1)*H)) := by
  have hd (j : ℕ) : ((List.replicate j (a :: u)).flatten ++ a :: w).headD d = a := by
    cases j <;> simp [List.replicate_succ]
  dsimp only
  rw [joinR, hd]
  congr 2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, joinR, hd,
      List.length_cons, ih, Finset.sum_range_succ']
    generalize h : (10:ℕ)^(u.length+1) = q
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    have hq : q ≠ 0 := h ▸ pow_ne_zero _ (by decide)
    cases q with
    | zero => contradiction
    | succ q => simp only [Nat.succ_sub_one, pow_zero]; ring

private lemma reader (f : ℕ → ℕ) (hf : f = id ∨ f = a040115) (ht : 0 < d.val) :
    ∃ G : Fin 10 → Fin 10 → ℕ, ∀ xs : List (Fin 10),
      f (Nat.ofDigits 10 ((xs ++ [d]).map Fin.val)) = R G d (xs ++ [d]) := by
  rcases hf with rfl | rfl
  · refine ⟨fun x _ => x.val, ?_⟩
    intro xs
    induction xs <;> simp_all [R, Nat.ofDigits_cons]
  · refine ⟨fun x y => Int.natAbs ((x.val : ℤ) - y.val), ?_⟩
    intro xs
    unfold a040115
    rw [Nat.digits_ofDigits 10 (by decide) _ (by
      intro z hz
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
      exact a.isLt) (by intro; simpa using ht.ne')]
    induction xs with
    | nil => simp [R]
    | cons x xs ih =>
      rw [List.cons_append, R, ← ih]
      cases xs <;> rfl

end DigitBlocks
open DigitBlocks

theorem OMA.solution : OMA.R_oeis_a087597_R1.H1 := by
  intro l u m v h a b ht hw
  dsimp only
  intro f hf
  let d := (b :: h).getLast (by simp)
  obtain ⟨G, read⟩ := reader d f hf ht
  let p := 10^l.length
  let r := 10^(m.length+1)
  let e := 10^(u.length+1)-1
  let H := R G d (b :: h)
  let C := R G b (a :: m) + r*H
  let D := r*(R G b (b :: v) + e*H)
  refine ⟨p*e*D, p*(D + R G a (a :: u) + e*C), R G a l + p*C, ?_⟩
  intro k
  specialize read (l ++ (List.replicate k (a :: u)).flatten ++ (a :: m) ++
      (List.replicate k (b :: v)).flatten ++ (b :: h).dropLast)
  rw [List.append_assoc, List.dropLast_append_getLast] at read
  rw [read, List.append_assoc, List.append_assoc, List.append_assoc]
  rw [List.cons_append, stretch, ← List.cons_append, stretch, List.length_cons, ← hw]
  dsimp [p,r,C,D,e,H]
  ring
