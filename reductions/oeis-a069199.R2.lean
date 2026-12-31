import OMAStatements.S_oeis_a069199

-- Credit: @Qwert-ly
-- Source: https://oeis.org/A069199 (Benoit Cloitre, seed 1,7).
-- The bounded-return observation also occurs in @huynd2210’s note 2774696.
-- The tests below concern local peaks, not asymptotic branch frequencies.

namespace OMA.R_oeis_a069199_R2

open OMA.S_oeis_a069199 Filter

/- Write x,y for consecutive terms, M for their undivided sum. A global
maximum M must be followed either by a third or by a half. In the first
case x and y agree modulo three. In the second case the next two steps
must both be thirds, giving a restriction modulo nine. Only escape above
M from these two classes of reachable pairs is left open. -/

def H1 : Prop :=
  ∀ n : ℕ,
    let x := a (n+1)
    let y := a (n+2)
    let M := x+y
    ¬ 2 ∣ M → ¬ 3 ∣ M → x % 3 = y % 3 →
    (2 ∣ y ∨ 9 ∣ 4*M + y) → ∃ k : ℕ, M < a k

def H2 : Prop :=
  ∀ n : ℕ,
    let x := a (n+1)
    let y := a (n+2)
    let M := x+y
    ¬ 2 ∣ M → ¬ 3 ∣ M → y % 6 = 3 → 9 ∣ 3*M + 2*y → ∃ k : ℕ, M < a k

lemma rec_step (n : ℕ) : a (n+3) = step (a (n+2) + a (n+1)) := by rw [a]

lemma bounds (s : ℕ) : s ≤ 3 * step s ∧ step s ≤ s := by
  unfold step
  split_ifs <;> omega

lemma large (n : ℕ) : 2 ≤ a (n+2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => decide
    | k+2 =>
      have u := ih k (by omega)
      have v := ih (k+1) (by omega)
      have w := (bounds (a (k+3) + a (k+2))).1
      rw [← rec_step (k+1)] at w
      change 2 ≤ a (k+3) at v
      change a (k+3) + a (k+2) ≤ 3 * a (k+4) at w
      change 2 ≤ a (k+4)
      omega

lemma primitive (n : ℕ) : Nat.Coprime (a (n+1)) (a (n+2)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [rec_step n]
    refine Nat.Coprime.of_dvd_right ?_ (Nat.coprime_self_add_right.mpr ih.symm)
    unfold step
    split
    · exact Nat.div_dvd_of_dvd (by assumption)
    · split
      · exact Nat.div_dvd_of_dvd (by assumption)
      · exact dvd_refl _

lemma distinct (n : ℕ) : a (n+1) ≠ a (n+2) := by
  intro he
  have h := (primitive n).gcd_eq_one
  rw [he, Nat.gcd_self] at h
  have := large n
  omega

/- Two terms above half the ceiling, in the same nonzero class modulo
three, cannot stay below the ceiling. A full sum would exceed it, so
every step would have to halve the sum, strictly shrinking the gap. -/
lemma high_pair (M : ℕ) (cap : ∀ k, a k ≤ M) (d n : ℕ)
    (hx : M < 2 * a (n+1)) (hy : M < 2 * a (n+2))
    (hr : a (n+1) % 3 = a (n+2) % 3) (hn : ¬ 3 ∣ a (n+1))
    (hd : a (n+1) ≤ a (n+2) + d ∧ a (n+2) ≤ a (n+1) + d) : False := by
  induction d generalizing n with
  | zero => exact distinct n (by omega)
  | succ d ih =>
    have h3 : ¬ 3 ∣ a (n+2) + a (n+1) := by omega
    have hz := cap (n+3)
    have he : 2 * a (n+3) = a (n+2) + a (n+1) := by
      have hs := rec_step n
      rw [step, if_neg h3] at hs
      split at hs <;> omega
    apply ih (n+1) hy
    · change M < 2 * a (n+3); omega
    · change a (n+2) % 3 = a (n+3) % 3; omega
    · change ¬ 3 ∣ a (n+2); omega
    · change a (n+2) ≤ a (n+3) + d ∧ a (n+3) ≤ a (n+2) + d
      omega

lemma after_peak (M y : ℕ) (hm : 0 < M) (hy : 0 < y)
    (ho : ¬ 2 ∣ M) (hs : 3 ∣ M+y)
    (cap : step (step (M+y) + M) ≤ M) : 2 ∣ y ∨ 9 ∣ 4*M + y := by
  have eq : step (M+y) = (M+y)/3 := by rw [step, if_pos hs]
  rw [eq, step] at cap
  split_ifs at cap <;> omega

lemma after_half (M y z w : ℕ) (hy : 0 < y) (ho : ¬ 2 ∣ M)
    (hz : 2*z = M+y) (hw : 3*w = M+z) (cap : step (w+z) ≤ M) :
    y % 6 = 3 ∧ 9 ∣ 3*M + 2*y := by
  unfold step at cap
  split_ifs at cap <;> omega

lemma same_class (x y : ℕ) (h : ¬ 3 ∣ x) (k : ¬ 3 ∣ y) (t : ¬ 3 ∣ y+x) :
    x % 3 = y % 3 := by
  have hx : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega

lemma no_peak (h₁ : H1) (h₂ : H2) (n : ℕ) (cap : ∀ k, a k ≤ a (n+3)) : False := by
  let x := a (n+1)
  let y := a (n+2)
  let M := a (n+3)
  let z := a (n+4)
  let w := a (n+5)
  have hx : x ≤ M := cap _
  have hy : y ≤ M := cap _
  have py : 2 ≤ y := large n
  have hne : x ≠ y := distinct n
  have peak : M = x+y ∧ ¬ 2 ∣ M ∧ ¬ 3 ∣ M := by
    have hs : M = step (y+x) := rec_step n
    unfold step at hs
    split_ifs at hs <;> omega
  obtain ⟨hs, ho, ht⟩ := peak
  have hz : z = step (M+y) := rec_step (n+1)
  have hw : w = step (z+M) := rec_step (n+2)
  have cz : z ≤ M := cap _
  have cw : w ≤ M := cap _
  have later : ∃ k, x+y < a k := by
    by_cases h : 3 ∣ M+y
    · have hc : step (step (M+y) + M) ≤ M := by rw [← hz, ← hw]; exact cw
      exact h₁ n (by change ¬ 2 ∣ x+y; omega) (by change ¬ 3 ∣ x+y; omega)
        (by change x % 3 = y % 3; omega) (by
          change 2 ∣ y ∨ 9 ∣ 4*(x+y)+y
          rw [← hs]
          exact after_peak M y (by omega) (by omega) ho h hc)
    · have half : 2*z = M+y := by
        rw [step, if_neg h] at hz
        split at hz <;> omega
      have div : 3 ∣ z+M := by
        by_contra hn
        exact high_pair M cap M (n+2) (by change M < 2*M; omega)
          (by change M < 2*z; omega) (same_class M z ht (by omega) hn) ht
          (by change M ≤ z+M ∧ z ≤ M+M; omega)
      have third : 3*w = M+z := by rw [step, if_pos div] at hw; omega
      have nextCap : step (w+z) ≤ M := by rw [← rec_step (n+3)]; exact cap _
      obtain ⟨r,s⟩ := after_half M y z w (by omega) ho half third nextCap
      rw [hs] at ho ht s
      exact h₂ n ho ht r s
  obtain ⟨k,hk⟩ := later
  rw [← hs] at hk
  exact (not_lt_of_ge (cap k)) hk

lemma propagate {i j : ℕ} (h : (a (i+1), a (i+2)) = (a (j+1), a (j+2))) (t : ℕ) :
    (a (i+t+1), a (i+t+2)) = (a (j+t+1), a (j+t+2)) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ih
    change (a (i+t+2), a (i+t+3)) = (a (j+t+2), a (j+t+3))
    rw [rec_step (i+t), rec_step (j+t), h₁, h₂]

lemma no_return (h₁ : H1) (h₂ : H2) {i j : ℕ} (hij : i < j)
    (h : (a (i+1), a (i+2)) = (a (j+1), a (j+2))) : False := by
  obtain ⟨k,_,hk⟩ := (Finset.range (j+3)).exists_max_image a ⟨0, by simp⟩
  have cap : ∀ n, a n ≤ a k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < j+3
      · exact hk n (Finset.mem_range.mpr hn)
      · have he := (Prod.mk.inj (propagate h (n-j-1))).1
        rw [show j+(n-j-1)+1 = n by omega] at he
        rw [← he]
        exact ih _ (by omega)
  have hlarge : 11 ≤ a k := by have := cap 4; rw [show a 4 = 11 by decide] at this; exact this
  have hk3 : 3 ≤ k := by
    by_contra! hsmall
    interval_cases k <;> norm_num [a] at hlarge
  apply no_peak h₁ h₂ (k-3)
  rw [Nat.sub_add_cancel hk3]
  exact cap

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069199.main := by
  intro h₁ h₂
  let f := fun i : ℕ => (a (i+1), a (i+2))
  have inj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact (no_return h₁ h₂ h hij).elim
    · exact h
    · exact (no_return h₁ h₂ h hij.symm).elim
  apply (tendsto_add_atTop_iff_nat 3).mp
  refine tendsto_atTop.2 fun B => ?_
  let S := Set.Iic (3*B) ×ˢ Set.Iic (3*B)
  have fin : S.Finite := (Set.finite_Iic _).prod (Set.finite_Iic _)
  obtain ⟨N,hN⟩ := (fin.preimage inj.injOn).bddAbove
  refine eventually_atTop.2 ⟨N+1, fun n hn => ?_⟩
  change B ≤ a (n+3)
  by_contra! h
  have hs := (bounds (a (n+2)+a (n+1))).1
  rw [← rec_step n] at hs
  have hmem : n ∈ f ⁻¹' S := show a (n+1) ≤ 3*B ∧ a (n+2) ≤ 3*B from ⟨by omega, by omega⟩
  have := hN hmem
  omega

end OMA.R_oeis_a069199_R2
