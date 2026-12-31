import OMAStatements.S_oeis_a375567
import Mathlib

/-!
Appending decimal zeros to a positive multiple of ten preserves the first missing
orbit index. The two termination problems below consequently need only starts
with zero or one trailing zero.
-/

namespace OMA.R_oeis_a375567_R1

open OMA.S_oeis_a375567

private theorem lead_scale {x : ℕ} (hx : 0 < x) (r : ℕ) :
    leadDigit (10 ^ r * x) = leadDigit x := by
  have ne := Nat.digits_ne_nil_iff_ne_zero (b := 10) |>.2 hx.ne'
  simp only [leadDigit, Nat.digits_base_pow_mul (by decide : 1 < 10) hx,
    List.getLastD_eq_getLast?, List.getLast?_append]
  cases h : (Nat.digits 10 x).getLast? with
  | none => simp_all
  | some a => rfl

private def Accept (x e : ℕ) : Prop := e = 10 * (x % 10) + leadDigit (x ^ e)

private theorem candidates {x y : ℕ} (hx : 0 < x) :
    Follows x y ↔ ∃ e, Accept x e ∧ y = x ^ e := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨_, ?_, h⟩
    unfold Accept
    conv_rhs => rw [← h]
  · rintro ⟨e, h, rfl⟩
    exact ⟨pow_pos hx _, congrArg (x ^ ·) h⟩

private theorem next_of_min {x e : ℕ} (hx : 0 < x) (he : Accept x e)
    (hm : ∀ j, Accept x j → e ≤ j) : nxt x = some (x ^ e) := by
  have hy := (candidates hx).2 ⟨_, he, rfl⟩
  rw [nxt, if_pos ⟨_,hy⟩]
  congr 1
  apply le_antisymm (Nat.sInf_le (s := {y | Follows x y}) hy)
  apply le_csInf (s := {y : ℕ | Follows x y}) ⟨_,hy⟩
  intro b hb
  obtain ⟨j,hj,rfl⟩ := (candidates hx).1 hb
  exact Nat.pow_le_pow_right hx (hm _ hj)

private theorem next_of_empty {x : ℕ} (hx : 0 < x) (h : ¬ ∃ e, Accept x e) :
    nxt x = none := by
  rw [nxt, if_neg]
  rintro ⟨y,hy⟩
  obtain ⟨e,he,_⟩ := (candidates hx).1 hy
  exact h ⟨e,he⟩

private theorem accept_scale {x : ℕ} (hx : 0 < x) (hz : x % 10 = 0) (r e : ℕ) :
    Accept (10 ^ r * x) e ↔ Accept x e := by
  simp only [Accept, Nat.mul_mod (10 ^ r) x, hz, Nat.mul_zero, Nat.zero_mod,
    Nat.zero_add, mul_pow, ← pow_mul, lead_scale (pow_pos hx e)]

private theorem orbit_shift (x k : ℕ) :
    orbit x (k+1) = (nxt x).bind (fun y => orbit y k) := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    rw [orbit, ih, Option.bind_assoc]
    rfl

private theorem scale_orbit (k : ℕ) {x : ℕ} (hx : 0 < x) (hz : x % 10 = 0) (r : ℕ) :
    (orbit (10 ^ r * x) k).isSome = (orbit x k).isSome := by
  classical
  induction k generalizing x r with
  | zero => rfl
  | succ k ih =>
    rw [orbit_shift, orbit_shift]
    have hx' : 0 < 10 ^ r * x := by positivity
    by_cases h : ∃ e, Accept x e
    · let e := Nat.find h
      have he : Accept x e := Nat.find_spec h
      have hm : ∀ j, Accept x j → e ≤ j := fun _ hj => Nat.find_min' h hj
      rw [next_of_min hx he hm, next_of_min hx' ((accept_scale hx hz r e).2 he)
        (fun j hj => hm j ((accept_scale hx hz r j).1 hj))]
      simp only [Option.bind_some, mul_pow, ← pow_mul]
      have ep : e ≠ 0 := by
        intro e0
        have := he
        simp [Accept, e0, hz, leadDigit] at this
      apply ih (pow_pos hx e) _ (r * e)
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero ep
      rw [hd]
      simp [pow_succ, Nat.mul_mod _ x, hz]
    · have h' : ¬ ∃ e, Accept (10 ^ r * x) e := by
        rintro ⟨e,he⟩
        exact h ⟨e,(accept_scale hx hz r e).1 he⟩
      rw [next_of_empty hx h, next_of_empty hx' h']


private theorem infinite_of_fixed {x : ℕ} (h : nxt x = some x) : IsInfinite x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simpa [orbit_shift, h] using ih

private theorem fixed_starts {n : ℕ} (hn : 0 < n)
    (h : n = 1 ∨ (leadDigit n = 1 ∧ n % 10 = 0)) : IsInfinite n := by
  apply infinite_of_fixed
  rcases h with rfl | ⟨hd,hz⟩
  · have hh : Accept 1 11 := by rfl
    simpa using next_of_min (by decide : 0 < 1) hh (by
      intro j hj
      simpa [Accept, leadDigit] using le_of_eq hj.symm)
  · have hh : Accept n 1 := by simp [Accept, hz, hd]
    simpa using next_of_min hn hh (by
      intro j hj
      cases j with
      | zero => simp [Accept, hz, leadDigit] at hj
      | succ j => omega)

/-- All nontrivial starts with a nonzero final digit terminate. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n % 10 ≠ 0 → ¬ IsInfinite n

/-- For starts with precisely one trailing zero it suffices to treat
leading digits other than one. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → m % 10 ≠ 0 → leadDigit m ≠ 1 → ¬ IsInfinite (10 * m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375567.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    refine ⟨fun hi => ?_, fixed_starts hn⟩
    by_cases ho : n = 1
    · exact Or.inl ho
    by_cases hz : n % 10 = 0
    · right
      refine ⟨?_,hz⟩
      obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero hz
      have mp : 0 < m := by omega
      have ml : m < n := by omega
      have hd : leadDigit n = leadDigit m := by
        rw [hm]
        simpa using lead_scale mp 1
      rw [hd]
      by_cases mz : m % 10 = 0
      · have mi : IsInfinite m := by
          intro k
          have hk := hi k
          rw [hm] at hk
          simpa only [pow_one] using (scale_orbit k mp mz 1 ▸ (show (orbit (10^1*m) k).isSome = true from hk))
        rcases (ih m ml mp).1 mi with e | ⟨d,_⟩
        · subst m
          rfl
        · exact d
      · by_contra d
        exact h2 m mp mz d (hm ▸ hi)
    · exact (h1 n (by omega) hz hi).elim

end OMA.R_oeis_a375567_R1
