import OMAStatements.S_oeis_a001542
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.Proof_oeis_a001542

open OMA.S_oeis_a001542

private lemma minimumP (t : Triangle) : 12 ≤ perimeter t := by
  obtain ⟨a, b, c, ha, hab, hbc, h⟩ := t
  change 12 ≤ a + b + c
  have : 3 ≤ a := by nlinarith [show a+1 ≤ b by omega, show b+1 ≤ c by omega]
  omega

private lemma compareC (t u : Triangle) :
    ratio t < ratio u ↔ t.c * perimeter u < u.c * perimeter t := by
  have pos (v : Triangle) : (0 : ℚ) < perimeter v := by
    exact_mod_cast (show 0 < perimeter v by have := minimumP v; omega)
  rw [ratio, ratio, div_lt_div_iff₀ (pos t) (pos u)]
  norm_cast

private lemma bracket (f : ℕ → ℕ) {m : ℕ} (h : f 0 ≤ m) (large : m < f m) :
    ∃ n, f n ≤ m ∧ m < f (n + 1) := by
  have ex : ∃ k, m < f k := ⟨m, large⟩
  have hi := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero => rw [e] at hi; omega
  | succ n => exact ⟨n, le_of_not_gt (Nat.find_min ex (by omega)), e ▸ hi⟩

-- The normalized leg gap orders triangles just as the hypotenuse ratio does.
private lemma normEq (t : Triangle) :
    (perimeter t + t.c) ^ 2 = 2 * perimeter t ^ 2 + (t.b - t.a) ^ 2 := by
  have h := t.right
  unfold perimeter
  zify [t.ab.le] at h ⊢
  linarith

private lemma compareGap (t u : Triangle) :
    ratio t < ratio u ↔ (t.b - t.a) * perimeter u < (u.b - u.a) * perimeter t := by
  have h : ratio t < ratio u ↔
      (perimeter t + t.c) * perimeter u < (perimeter u + u.c) * perimeter t := by
    rw [compareC, add_mul, add_mul, mul_comm (perimeter u) (perimeter t),
      add_lt_add_iff_left]
  rw [h, ← Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0),
    ← Nat.pow_lt_pow_iff_left (a := (t.b - t.a) * perimeter u) (by decide : 2 ≠ 0)]
  simp only [mul_pow, normEq]
  constructor <;> intro hlt <;> linarith

private lemma recurrence (n : ℕ) :
    lowerSeq (n + 2) + lowerSeq n = 6 * lowerSeq (n + 1) := by
  dsimp [lowerSeq, pell]
  ring

-- Advance the triangle and the Pell pair together, keeping the leg gap one.
private lemma lowerWitness (n : ℕ) :
    ∃ t : Triangle, pell (n + 2) = (perimeter t + t.c, perimeter t) ∧ t.b - t.a = 1 := by
  induction n with
  | zero => exact ⟨⟨3, 4, 5, by decide, by decide, by decide, by decide⟩, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨⟨a, b, c, ha, hab, hbc, hr⟩, hp, hd⟩ := ih
    let p := a + b + c
    refine ⟨⟨a + p + c, b + p + c, 2*p + c, by omega, by omega, by omega, ?_⟩, ?_, ?_⟩
    · dsimp [p]
      linarith
    · rw [pell, hp]
      ext <;> dsimp [perimeter, p] <;> omega
    · dsimp at hd ⊢
      omega

-- For small gaps the inverse Pell step descends all the way to (d, 0).
private lemma descend (d : ℕ) (hd : d < 6) (x y : ℕ) (h : x^2 = 2*y^2 + d^2) :
    ∃ n, x = d * (pell n).1 ∧ y = d * lowerSeq n := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy : y = 0
    · subst y
      exact ⟨0, by simp [pell]; nlinarith, by simp [lowerSeq, pell]⟩
    have hdy : 2*d ≤ y := by
      by_contra! hlt
      have hx : x < 15 := by nlinarith [show d ≤ 5 by omega, show y ≤ 9 by omega]
      have small : ∀ a : Fin 6, ∀ b : Fin 10, ∀ c : Fin 15,
          0 < b.val → b.val < 2*a.val → c.val^2 ≠ 2*b.val^2 + a.val^2 := by decide
      exact small ⟨d, hd⟩ ⟨y, by omega⟩ ⟨x, hx⟩ (by dsimp; omega) hlt h
    have hx : 4*y ≤ 3*x := by nlinarith
    have hy' : 2*x ≤ 3*y := by nlinarith
    have hxy : y < x := by nlinarith [show 1 ≤ y by omega]
    have step : (3*x - 4*y)^2 = 2*(3*y - 2*x)^2 + d^2 := by
      zify [hx, hy'] at h ⊢
      linarith
    obtain ⟨n, hn, hm⟩ := ih _ (by omega : 3*y - 2*x < y) _ step
    unfold lowerSeq at hm
    refine ⟨n+1, ?_⟩
    simp only [lowerSeq, pell, mul_add, mul_left_comm d]
    omega

private lemma lower (m : ℕ) : record ratio m ↔ ∃ n, m = lowerSeq (n + 2) := by
  constructor
  · rintro ⟨t, rfl, best⟩
    have mono : StrictMono lowerSeq := by
      apply strictMono_nat_of_lt_succ
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        change lowerSeq (n+1) < lowerSeq (n+2)
        have := recurrence n
        omega
    obtain ⟨n, lo, hi⟩ := bracket (fun i => lowerSeq (i+2))
      (show lowerSeq 2 ≤ perimeter t from minimumP t)
      (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (mono.id_le _))
    change lowerSeq (n+2) ≤ perimeter t at lo
    rcases lo.eq_or_lt with e | lt
    · exact ⟨n, e.symm⟩
    have beat (i : ℕ) (hi : lowerSeq (i+2) < perimeter t) :
        (t.b - t.a) * lowerSeq (i+2) < perimeter t := by
      obtain ⟨u, hu, hd⟩ := lowerWitness i
      have hp : lowerSeq (i+2) = perimeter u := congrArg Prod.snd hu
      simpa only [hp, hd, one_mul] using (compareGap t u).mp (best u (hp ▸ hi))
    let d := t.b - t.a
    have hd : d < 6 := by
      by_contra! he
      have := (Nat.mul_le_mul_right _ he).trans_lt (beat n lt)
      have : lowerSeq (n+1+2) + lowerSeq (n+1) = 6 * lowerSeq (n+2) :=
        recurrence (n+1)
      omega
    obtain ⟨k, _, hk⟩ := descend d hd _ _ (normEq t)
    have := t.ab
    have := t.bc
    have := t.apos
    have hp : 2*d < perimeter t := by unfold perimeter; omega
    match k with
    | 0 => rw [show lowerSeq 0 = 0 from rfl] at hk; omega
    | 1 => rw [show lowerSeq 1 = 2 from rfl, mul_comm] at hk; omega
    | j+2 =>
      refine ⟨j, le_antisymm (le_of_not_gt fun h => (beat j h).ne hk.symm)
        (hk ▸ Nat.le_mul_of_pos_left _ (by omega))⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨t, ht, hd⟩ := lowerWitness n
    have hp : lowerSeq (n+2) = perimeter t := congrArg Prod.snd ht
    rw [hp]
    refine ⟨t, rfl, fun u hu => ?_⟩
    rw [compareGap, hd, one_mul]
    exact hu.trans_le (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt u.ab))

-- With inradius r, the perimeter is at most F r. Unless the longer leg
-- is one short of the hypotenuse, both factors c-b and c-a are at least two.
private def F (r : ℕ) := 4*r^2 + 6*r + 2

private lemma upperEq (r : ℕ) : upperSeq (r+1) = F r := by
  unfold upperSeq F
  rw [show 2*(r+1)-1 = 2*r+1 by omega]
  ring

private lemma sumBound {u v k : ℕ} (hu : k ≤ u) (hv : k ≤ v) :
    k*u + k*v ≤ u*v + k^2 := by nlinarith

private lemma radius (t : Triangle) :
    ∃ r : ℕ, 1 ≤ r ∧ perimeter t = 2*(t.c+r) ∧ perimeter t ≤ F r ∧
      (perimeter t = F r ∨ perimeter t ≤ 2*r^2 + 6*r + 4) := by
  obtain ⟨a, b, c, ha, hab, hbc, h⟩ := t
  have ht : c < a+b := by nlinarith [Nat.mul_pos ha (ha.trans hab)]
  have he : Even (a+b-c) := by
    rw [Nat.even_sub ht.le, Nat.even_add]
    simpa [Nat.even_add, Nat.even_pow] using (show Even (a^2+b^2) ↔ Even (c^2) by rw [h])
  obtain ⟨r, hr⟩ := he
  let u := c-b
  let v := c-a
  have hu : 1 ≤ u := by omega
  have hv : u < v := by omega
  rw [show a = 2*r+u by omega, show b = 2*r+v by omega,
    show c = 2*r+u+v by omega] at h
  have prod : u*v = 2*r^2 := by linarith
  have total : a+b+c = 6*r+2*u+2*v := by omega
  dsimp [perimeter, F]
  refine ⟨r, by omega, by omega, ?_, ?_⟩
  · linarith only [total, prod, sumBound hu (hu.trans hv.le)]
  · rcases hu.eq_or_lt with e | e
    · left
      rw [← e, one_mul] at prod
      omega
    · right
      have hu' : 2 ≤ u := e
      have hv' : 2 ≤ v := by omega
      linarith only [total, prod, sumBound hu' hv']

private lemma upperWitness (r : ℕ) (hr : 1 ≤ r) :
    ∃ t : Triangle, perimeter t = F r ∧ perimeter t = 2*(t.c+r) := by
  refine ⟨⟨2*r+1, 2*r+2*r^2, 2*r+2*r^2+1, by omega, by nlinarith, by omega,
    by ring⟩, ?_, ?_⟩ <;> dsimp [perimeter, F] <;> ring

private lemma compareR {t u : Triangle} {r s : ℕ}
    (ht : perimeter t = 2*(t.c+r)) (hu : perimeter u = 2*(u.c+s)) :
    -ratio t < -ratio u ↔ r * perimeter u < s * perimeter t := by
  rw [neg_lt_neg_iff, compareC, ht, hu]
  constructor <;> intro h <;> linarith

-- F r / r is increasing. A point strictly between F r and F (r+1)
-- beating the witness at r would have to have radius exactly r+1.
private lemma increasing {s r : ℕ} (hs : 1 ≤ s) (lt : s < r) :
    r * F s < s * F r := by
  have h : 2 < 4*r*s := by nlinarith
  unfold F
  zify at h lt ⊢
  linarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr h)]

private lemma upper (m : ℕ) :
    record (fun t => -ratio t) m ↔ ∃ n, m = upperSeq (n + 2) := by
  simp only [show ∀ n, upperSeq (n+2) = F (n+1) from fun n => upperEq (n+1)]
  constructor
  · rintro ⟨t, rfl, best⟩
    obtain ⟨s, hs, ht, bound, sharp⟩ := radius t
    obtain ⟨n, lo, hi⟩ := bracket (fun i => F (i+1))
      (show F 1 ≤ perimeter t from minimumP t) (by unfold F; nlinarith)
    let r := n+1
    change F r ≤ perimeter t at lo
    change perimeter t < F (r+1) at hi
    rcases lo.eq_or_lt with e | lt
    · exact ⟨n, e.symm⟩
    have hr : 1 ≤ r := by omega
    obtain ⟨u, hp, hu⟩ := upperWitness r hr
    have win := (compareR ht hu).mp (best u (hp.trans_lt lt))
    rw [hp] at win
    have hsr : r < s := by
      by_contra! h
      unfold F at bound lt
      nlinarith
    have hle : s ≤ r+1 := by
      by_contra! h
      have h₁ := Nat.mul_le_mul_right (F r) (show r+2 ≤ s by omega)
      have h₂ := Nat.mul_le_mul_left r hi.le
      unfold F at h₁ h₂ win
      linarith
    have e : s = r+1 := by omega
    subst s
    rcases sharp with eq | small
    · exact (hi.ne eq).elim
    · have h := Nat.mul_le_mul_left r small
      unfold F at win
      exfalso
      linarith [Nat.mul_le_mul_left (r^2) hr, show 2*r ≤ r^2+1 by nlinarith]
  · rintro ⟨n, rfl⟩
    let r := n+1
    obtain ⟨t, hp, ht⟩ := upperWitness r (by omega)
    refine ⟨t, hp, fun u lt => ?_⟩
    obtain ⟨s, hs, hu, bound, _⟩ := radius u
    rw [compareR ht hu, hp]
    rcases lt_or_ge s r with h | h
    · exact (Nat.mul_le_mul_left _ bound).trans_lt (increasing hs h)
    · exact (Nat.mul_lt_mul_of_pos_left lt (by omega : 0 < r)).trans_le
        (Nat.mul_le_mul_right _ h)

private lemma result : Statement := by
  refine ⟨?_, lower, upper, rfl, rfl, recurrence⟩
  intro k
  constructor
  · intro h
    have := h ⟨3, 4, 5, by decide, by decide, by decide, by decide⟩
    by_contra! hk
    rw [show k = 0 by omega] at this
    norm_num [ratio, perimeter] at this
  · intro hk t
    have h : (t.c : ℚ) < perimeter t := by
      have := t.apos
      unfold perimeter
      exact_mod_cast (show t.c < t.a+t.b+t.c by omega)
    exact ((div_lt_one (lt_of_le_of_lt (Nat.cast_nonneg _) h)).mpr h).trans_le
      (by exact_mod_cast hk)

end OMA.Proof_oeis_a001542

theorem OMA.solution : type_of% @OMA.S_oeis_a001542.main := OMA.Proof_oeis_a001542.result
