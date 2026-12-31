import OMAReductions.R_oeis_a177356_R8_H1_R1

/-!
# Unit seeds: two arithmetic problems on finite words

Source: https://oeis.org/A177356. The real shift and finite windows are
from the ancestor reductions R7, R8, R8.H1.R1. For the connection with
weighted binary expansions see Henry He, Boundary returns and dyadic
expansions for the binary rumor sequence, aiXiv:2612.11438.

For a word d of length h put S = ∑ (m+i) dᵢ 2^(h-1-i). The formal
remainder is 2^h - S. An unrestricted representation of 2^h need
not make the actual orbit zero at h. It does force a positive-time
return to 1 if the actual orbit survives. Such returns land at multiples
of four. Each run of l ones in a return word ending at offset j obeys
3 * 2^l ≤ m+j, since the complementary state doubles on those steps.
If 01 follows, the bound improves to 4 * 2^l ≤ m+j. Both are needed:
at m = 12 the formal return word 00010000110001110111 passes the
first test but fails the second at j = 16, l = 3. The true orbit hits
zero at step 13. The arithmetic_iff lemma rules out spurious edges.
-/

namespace OMA.R_oeis_a177356_R8_H1_R1_H2_R1

/-- A finite subset sum, with no restrictions on carries or intermediate values. -/
def H1 : Prop :=
  ∀ m : ℕ, 12 ≤ m → Even m → ∃ (h : ℕ) (d : ℕ → ℕ), 0 < h ∧
    (∀ i < h, d i ≤ 1) ∧
    (∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) = 2 ^ h

/-- No nonempty set of multiples of four can be closed under choosing
a later return represented by a word satisfying both run bounds. -/
def H2 : Prop :=
  ∀ S : Set ℕ, S.Nonempty → (∀ m ∈ S, 12 ≤ m ∧ 4 ∣ m) →
    ∃ m ∈ S, ∀ h : ℕ, 0 < h → m+h ∈ S → ∀ d : ℕ → ℕ,
      (∀ i < h, d i ≤ 1) →
      (∀ s l : ℕ, s+l ≤ h → (∀ i < l, d (s+i) = 1) → 3 * 2 ^ l ≤ m+s+l) →
      (∀ s l : ℕ, s+l+2 ≤ h → (∀ i < l, d (s+i) = 1) →
        d (s+l) = 0 → d (s+l+1) = 1 → 4 * 2 ^ l ≤ m+s+l) →
      (∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) ≠ 2 ^ h - 1

open OMA.R_oeis_a177356_R8_H1_R1

lemma word_step (m : ℕ) (d : ℕ → ℕ) :
    let f := fun t : ℕ => (2 : ℤ) ^ t -
      ∑ i ∈ Finset.range t, ((m+i : ℕ) : ℤ) * d i * 2 ^ (t-1-i)
    f 0 = 1 ∧ ∀ t, f (t+1) = 2 * f t - (m+t : ℕ) * (d t : ℤ) := by
  intro f
  constructor
  · simp [f]
  intro t
  unfold f
  rw [Finset.sum_range_succ]
  have e : (∑ i ∈ Finset.range t, ((m+i : ℕ) : ℤ) * d i * 2 ^ (t+1-1-i)) =
      2 * ∑ i ∈ Finset.range t, ((m+i : ℕ) : ℤ) * d i * 2 ^ (t-1-i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show t+1-1-i = t-1-i+1 by omega, pow_succ]
    ring
  rw [e, pow_succ, show t+1-1-t = 0 by omega, pow_zero]
  ring

lemma word_value (m : ℕ) (x : ℕ → ℤ) (d : ℕ → ℕ)
    (h0 : x 0 = 1) (step : ∀ t, x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ)) (h : ℕ) :
    (∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) = 2 ^ h - x h := by
  let f := fun t : ℕ => (2 : ℤ) ^ t -
      ∑ i ∈ Finset.range t, ((m+i : ℕ) : ℤ) * d i * 2 ^ (t-1-i)
  have eq (t : ℕ) : f t = x t := by
    induction t with
    | zero => exact (word_step m d).1.trans h0.symm
    | succ t ih =>
      rw [show f (t+1) = 2 * f t - (m+t : ℕ) * (d t : ℤ) from (word_step m d).2 t, ih, step]
  have hh := eq h
  unfold f at hh
  omega

-- A formal zero word stays between zero and the current coefficient,
-- even though it need not follow the least-residue rule.
lemma backwards (m h : ℕ) (f : ℕ → ℤ) (d : ℕ → ℕ)
    (bits : ∀ i < h, d i ≤ 1)
    (step : ∀ t, f (t+1) = 2*f t - (m+t : ℕ) * (d t : ℤ))
    (endpt : 0 ≤ f h ∧ f h ≤ (m+h : ℕ)) :
    ∀ i ≤ h, 0 ≤ f i ∧ f i ≤ (m+i : ℕ) := by
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact endpt
  | of_succ j hj ih =>
    have e := step j
    rcases (show d j = 0 ∨ d j = 1 by have := bits j hj; omega) with hd | hd <;>
      rw [hd] at e <;> norm_num at e <;> omega

lemma return_forced (rep : H1) (m : ℕ) (hm : 12 ≤ m) (he : Even m)
    (x : ℕ → ℤ) (d : ℕ → ℕ) (h0 : x 0 = 1)
    (rangeX : ∀ i, 1 ≤ x i ∧ x i + 2 ≤ (m+i : ℕ))
    (bits : ∀ i, d i ≤ 1)
    (step : ∀ t, x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ)) :
    ∃ j : ℕ, 0 < j ∧ x j = 1 := by
  obtain ⟨h, e, _, he', sum⟩ := rep m hm he
  let f := fun t : ℕ => (2 : ℤ) ^ t -
    ∑ i ∈ Finset.range t, ((m+i : ℕ) : ℤ) * e i * 2 ^ (t-1-i)
  have eq : f h = 0 := sub_eq_zero.mpr sum.symm
  have hf : ∀ i ≤ h, 0 ≤ f i ∧ f i ≤ (m+i : ℕ) :=
    backwards m h f e he' (word_step m e).2 (by rw [eq]; omega)
  by_contra! no
  have agree (t : ℕ) (ht : t ≤ h) : f t = x t := by
    induction t with
    | zero => exact (word_step m e).1.trans h0.symm
    | succ t ih =>
      have a : f (t+1) = 2*f t - (m+t : ℕ) * (e t : ℤ) := (word_step m e).2 t
      rw [ih (by omega)] at a
      have b := step t
      have := no (t+1) (by omega)
      have fh := hf (t+1) ht
      have xh := rangeX (t+1)
      rcases (show e t = 0 ∨ e t = 1 by have := he' t (by omega); omega) with u | u <;>
        rcases (show d t = 0 ∨ d t = 1 by have := bits t; omega) with v | v <;>
        rw [u] at a <;> rw [v] at b <;> norm_num at a b <;> omega
  have := agree h le_rfl
  have := (rangeX h).1
  omega


lemma return_four (m : ℕ) (hm : 12 ≤ m) (x : ℕ → ℤ) (d : ℕ → ℕ)
    (h0 : x 0 = 1) (bits : ∀ i, d i ≤ 1)
    (step : ∀ t, x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ))
    (h : ℕ) (pos : 0 < h) (ret : x h = 1) : 4 ∣ m+h := by
  match h with
  | 0 => omega
  | 1 =>
    have e := step 0
    rcases (show d 0 = 0 ∨ d 0 = 1 by have := bits 0; omega) with hd | hd <;>
      rw [hd] at e <;> norm_num at e <;> omega
  | t+2 =>
    have e := step t
    have e' := step (t+1)
    rw [show t+1+1 = t+2 by rfl, ret] at e'
    rcases (show d t = 0 ∨ d t = 1 by have := bits t; omega) with hd | hd <;>
      rcases (show d (t+1) = 0 ∨ d (t+1) = 1 by have := bits (t+1); omega) with hd' | hd' <;>
      rw [hd] at e <;> rw [hd'] at e' <;> norm_num at e e' <;> omega

lemma run_lower (m : ℕ) (x : ℕ → ℤ) (d : ℕ → ℕ)
    (rangeX : ∀ i, 1 ≤ x i ∧ x i + 2 ≤ (m+i : ℕ))
    (step : ∀ t, x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ))
    (s l : ℕ) (ones : ∀ i < l, d (s+i) = 1) : (3 : ℤ) * 2 ^ l ≤ ((m+(s+l) : ℕ) : ℤ) + 1 - x (s+l) := by
  let y := fun t : ℕ => ((m+t : ℕ) : ℤ) + 1 - x t
  have dbl : y (s+l) = y s * 2 ^ l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have e := step (s+l)
      rw [ones l (by omega)] at e
      rw [pow_succ, ← mul_assoc, ← ih (fun i hi => ones i (by omega))]
      unfold y
      rw [show s+l.succ = s+l+1 by omega, e]
      push_cast
      ring
  have lo : 3 ≤ y s := by unfold y; have := rangeX s; omega
  exact (mul_le_mul_of_nonneg_right lo (show (0 : ℤ) ≤ 2 ^ l by positivity)).trans_eq dbl.symm

lemma run_bound (m : ℕ) (x : ℕ → ℤ) (d : ℕ → ℕ)
    (rangeX : ∀ i, 1 ≤ x i ∧ x i + 2 ≤ (m+i : ℕ))
    (step : ∀ t, x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ))
    (s l : ℕ) (ones : ∀ i < l, d (s+i) = 1) : 3 * 2 ^ l ≤ m+s+l := by
  have b := run_lower m x d rangeX step s l ones
  have := rangeX (s+l)
  have H : (3 : ℤ) * 2 ^ l ≤ ((m+s+l : ℕ) : ℤ) := by omega
  exact_mod_cast H

-- The second guard uses just the next two bits. It separates a true
-- return from an expansion which skipped a zero by taking the wrong digit.
lemma after_run (m : ℕ) (x : ℕ → ℤ) (d : ℕ → ℕ)
    (rangeX : ∀ i, 1 ≤ x i ∧ x i + 2 ≤ (m+i : ℕ))
    (step : ∀ t, x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ))
    (s l : ℕ) (ones : ∀ i < l, d (s+i) = 1)
    (hz : d (s+l) = 0) (ho : d (s+l+1) = 1) : 4 * 2 ^ l ≤ m+s+l := by
  have e := step (s+l)
  have e' := step (s+l+1)
  rw [hz] at e
  rw [ho] at e'
  norm_num at e e'
  have low := run_lower m x d rangeX step s l ones
  have high := (rangeX (s+l+1+1)).1
  have : (4 : ℤ) * 2 ^ l ≤ ((m+s+l : ℕ) : ℤ) := by omega
  exact_mod_cast this

/-- Conversely the two bit tests suffice. This works for finite words
ending at either zero or one. No minimum-residue rule is assumed. -/
lemma guards_sound (m h : ℕ) (f : ℕ → ℤ) (d : ℕ → ℕ)
    (hm : 12 ≤ m) (bits : ∀ i < h, d i ≤ 1)
    (step : ∀ t, f (t+1) = 2*f t - (m+t : ℕ) * (d t : ℤ))
    (endpt : 0 ≤ f h ∧ f h ≤ 1)
    (cap : ∀ s l : ℕ, s+l ≤ h → (∀ i < l, d (s+i) = 1) → 3 * 2 ^ l ≤ m+s+l)
    (look : ∀ s l : ℕ, s+l+2 ≤ h → (∀ i < l, d (s+i) = 1) →
      d (s+l) = 0 → d (s+l+1) = 1 → 4 * 2 ^ l ≤ m+s+l) :
    ∀ i < h, f (i+1) = (2 * f i) % ((m+i : ℕ) : ℤ) := by
  have ran := backwards m h f d bits step (by omega)
  let y := fun t : ℕ => ((m+t : ℕ) : ℤ) + 1 - f t
  have good (t : ℕ) (ht : t ≤ h) : ∀ s l : ℕ, s+l=t →
      (∀ i < l, d (s+i) = 1) → 2 * (2 : ℤ)^l < y t := by
    induction ht using Nat.decreasingInduction with
    | self =>
      intro s l he ones
      have c : (3 : ℤ) * 2 ^ l ≤ ((m+s+l : ℕ) : ℤ) := by
        exact_mod_cast cap s l he.le ones
      unfold y
      omega
    | of_succ t ht ih =>
      intro s l he ones
      have e := step t
      rcases (show d t = 0 ∨ d t = 1 by have := bits t ht; omega) with hd | hd
      · rw [hd] at e
        norm_num at e
        have c : (3 : ℤ) * 2 ^ l ≤ ((m+s+l : ℕ) : ℤ) := by
          exact_mod_cast cap s l (by omega) ones
        unfold y
        by_cases last : t+1 = h
        · rw [last] at e
          omega
        have e' := step (t+1)
        have rr := ran (t+1+1) (by omega)
        rcases (show d (t+1) = 0 ∨ d (t+1) = 1 by have := bits (t+1) (by omega); omega)
          with hn | hn
        · rw [hn] at e'
          norm_num at e'
          omega
        · have b : (4 : ℤ) * 2 ^ l ≤ ((m+s+l : ℕ) : ℤ) := by
            exact_mod_cast look s l (by omega) ones (by rwa [he]) (by rwa [he])
          have := ran (t+1) (by omega)
          omega
      · have extended : ∀ i < l+1, d (s+i) = 1 := by
          intro i hi
          by_cases h : i = l
          · rwa [h, he]
          exact ones i (by omega)
        have b := ih s (l+1) (by omega) extended
        rw [pow_succ] at b
        rw [hd] at e
        norm_num at e
        unfold y at *
        omega
  intro i hi
  have g := good (i+1) hi (i+1) 0 rfl (by simp)
  unfold y at g
  rw [pow_zero] at g
  have lo := (ran (i+1) hi).1
  have lt : f (i+1) < ((m+i : ℕ) : ℤ) := by omega
  have rew : 2*f i = f (i+1) + (m+i : ℕ) * (d i : ℤ) := by
    rw [step, sub_add_cancel]
  rw [rew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt lo lt]

/-- For a unit launch, the first one bit is exactly at the first
index i with 2^(i+1) ≥ m+i. Thus the initial block is forced. -/
lemma forced_first (m : ℕ) (hm : 12 ≤ m)
    (x : ℕ → ℤ) (d : ℕ → ℕ) (h0 : x 0 = 1)
    (rangeX : ∀ i, 1 ≤ x i ∧ x i + 2 ≤ (m+i : ℕ))
    (bits : ∀ i, d i ≤ 1)
    (step : ∀ t, x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ)) :
    ∃ k : ℕ, (∀ i < k, d i = 0 ∧ 2 ^ (i+1) < m+i) ∧
      d k = 1 ∧ m+k < 2 ^ (k+1) ∧ x (k+1) = 2 ^ (k+1) - (m+k : ℕ) := by
  have powers (t : ℕ) (hz : ∀ i < t, d i = 0) : x t = 2 ^ t := by
    induction t with
    | zero => simpa using h0
    | succ t ih =>
      rw [step, hz t (by omega), ih (fun i hi => hz i (by omega)), pow_succ']
      simp
  have existsOne : ∃ t, d t = 1 := by
    by_contra! no
    have e := powers m fun i _ => by have := bits i; have := no i; omega
    have big : 2*m < 2 ^ m := by
      clear * - hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ]; omega
    have b : (2 : ℤ)*m < 2 ^ m := by exact_mod_cast big
    have := rangeX m
    omega
  classical
  let k := Nat.find existsOne
  have first : d k = 1 := Nat.find_spec existsOne
  have zeros (i : ℕ) (hi : i < k) : d i = 0 := by
    have hne : d i ≠ 1 := Nat.find_min existsOne hi
    have := bits i
    omega
  have e := step k
  rw [first, powers k zeros, ← pow_succ', Nat.cast_one, mul_one] at e
  refine ⟨k, ?_, first, ?_, e⟩
  · intro i hi
    have a := powers (i+1) (fun j hj => zeros j (by omega))
    have := rangeX (i+1)
    refine ⟨zeros i hi, ?_⟩
    have : (2 : ℤ) ^ (i+1) < ((m+i : ℕ) : ℤ) := by omega
    exact_mod_cast this
  · have := rangeX (k+1)
    have : ((m+k : ℕ) : ℤ) < 2 ^ (k+1) := by omega
    exact_mod_cast this

lemma no_survivor (rep : H1) (escape : H2) (m : ℕ) (hm : 12 ≤ m) (he : Even m)
    (x : ℕ → ℤ) (d : ℕ → ℕ) (h0 : x 0 = 1)
    (rangeX : ∀ i, 1 ≤ x i ∧ x i + 2 ≤ (m+i : ℕ))
    (bits : ∀ i, d i ≤ 1)
    (step : ∀ t, x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ)) : False := by
  let S : Set ℕ := {b | ∃ t : ℕ, 0 < t ∧ x t = 1 ∧ b = m+t}
  have ne : S.Nonempty := by
    obtain ⟨t, ht, hx⟩ := return_forced rep m hm he x d h0 rangeX bits step
    exact ⟨m+t, t, ht, hx, rfl⟩
  have hs (b : ℕ) (hb : b ∈ S) : 12 ≤ b ∧ 4 ∣ b := by
    obtain ⟨t, ht, hx, rfl⟩ := hb
    exact ⟨by omega, return_four m hm x d h0 bits step t ht hx⟩
  obtain ⟨b, hb, bad⟩ := escape S ne hs
  have ⟨big, four⟩ := hs b hb
  obtain ⟨t, ht, hx, rfl⟩ := hb
  let y := fun i => x (t+i)
  let e := fun i => d (t+i)
  have yr (i : ℕ) : 1 ≤ y i ∧ y i + 2 ≤ (m+t+i : ℕ) := by
    rw [Nat.add_assoc]
    exact rangeX _
  have ys (i : ℕ) : y (i+1) = 2*y i - (m+t+i : ℕ) * (e i : ℤ) := by
    unfold y e
    rw [← Nat.add_assoc t i 1, step, Nat.add_assoc m t i]
  have hy : y 0 = 1 := hx
  have bit (i : ℕ) : e i ≤ 1 := bits _
  obtain ⟨h, hh, ret⟩ := return_forced rep (m+t) big (by rw [Nat.even_iff]; omega)
    y e hy yr bit ys
  have next : m+t+h ∈ S := ⟨t+h, by omega, ret, by omega⟩
  apply bad h hh next e (fun i _ => bit i) (fun s l _ => run_bound _ _ _ yr ys s l)
    (fun s l _ => after_run _ _ _ yr ys s l)
  rw [word_value _ y _ hy ys, ret]

open OMA.S_oeis_a177356

lemma orbit_step (m : ℕ) (hm : 12 ≤ m) (t : ℕ) :
    rumorSeq 2 (m-1) 1 (t+1) = (2 * rumorSeq 2 (m-1) 1 t) % (m+t) := by
  rw [rumorSeq, show t+1+(m-1) = m+t by omega]

lemma orbit_digits (m : ℕ) (hm : 12 ≤ m) :
    let x := fun i : ℕ => (rumorSeq 2 (m-1) 1 i : ℤ)
    (∀ t, x t + 2 ≤ (m+t : ℕ)) ∧
    ∃ d : ℕ → ℕ, (∀ i, d i ≤ 1) ∧
      ∀ t, x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ) := by
  intro x
  have bound (t : ℕ) : rumorSeq 2 (m-1) 1 t + 2 ≤ m+t := by
    cases t with
    | zero => simp [rumorSeq]; omega
    | succ t =>
      rw [orbit_step m hm]
      have := Nat.mod_lt (2 * rumorSeq 2 (m-1) 1 t) (show 0 < m+t by omega)
      omega
  refine ⟨fun i => by unfold x; exact_mod_cast bound i,
    fun i => (2 * rumorSeq 2 (m-1) 1 i) / (m+i), ?_, ?_⟩
  · intro i
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have := bound i
    omega
  · intro t
    unfold x
    rw [orbit_step m hm, eq_sub_iff_add_eq]
    exact_mod_cast Nat.mod_add_div (2 * rumorSeq 2 (m-1) 1 t) (m+t)

lemma orbit_restart (m : ℕ) (hm : 12 ≤ m) (t j : ℕ) :
    rumorSeq 2 (m-1) 1 (t+j) = rumorSeq 2 (m+t-1) (rumorSeq 2 (m-1) 1 t) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, rumorSeq, ih, rumorSeq]
    rw [show t+j+1+(m-1) = j+1+(m+t-1) by omega]

/-- Every finite zero expansion with isolated ones is exact. If its
last bit is one, this is the *first* zero. -/
lemma isolated_first_zero (m h : ℕ) (hm : 12 ≤ m) (d : ℕ → ℕ)
    (bits : ∀ i < h, d i ≤ 1)
    (isolated : ∀ i, i+1 < h → d i = 1 → d (i+1) ≠ 1)
    (lastBit : d (h-1) = 1)
    (val : (∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) = 2 ^ h) :
    rumorSeq 2 (m-1) 1 h = 0 ∧ ∀ j < h, rumorSeq 2 (m-1) 1 j ≠ 0 := by
  let f := fun j : ℕ => (2 : ℤ)^j -
    ∑ i ∈ Finset.range j, ((m+i : ℕ) : ℤ) * d i * 2 ^ (j-1-i)
  have last : f h = 0 := sub_eq_zero.mpr val.symm
  have short (s l : ℕ) (lt : s+l ≤ h) (ones : ∀ i < l, d (s+i) = 1) : l ≤ 1 := by
    by_contra! bad
    exact isolated s (by omega) (ones 0 (by omega)) (ones 1 (by omega))
  have g := guards_sound m h f d hm bits (word_step m d).2 (by rw [last]; omega)
    (fun s l lt ones => by
      have := short s l lt ones
      interval_cases l <;> norm_num <;> omega)
    (fun s l lt ones _ _ => by
      have := short s l (by omega) ones
      interval_cases l <;> norm_num <;> omega)
  have eq (j : ℕ) (hj : j ≤ h) : f j = (rumorSeq 2 (m-1) 1 j : ℤ) := by
    induction j with
    | zero => simp [f, rumorSeq]
    | succ j ih =>
      rw [g j hj, ih (by omega), orbit_step m hm]
      norm_cast
  refine ⟨by exact_mod_cast (eq h le_rfl).symm.trans last, ?_⟩
  intro j hj hz
  have z (i : ℕ) (hi : j ≤ i) : rumorSeq 2 (m-1) 1 i = 0 := by
    induction hi with
    | refl => exact hz
    | step _ ih => rw [orbit_step m hm, ih]; simp
  have e : f (h-1+1) = 2*f (h-1) - (m+(h-1) : ℕ) * (d (h-1) : ℤ) :=
    (word_step m d).2 _
  rw [show h-1+1=h by omega, last, eq _ (by omega), z _ (by omega), lastBit] at e
  norm_num at e
  omega

/-- The unit two-subtraction family in @tali7965's A177356 note of
2026-12-28. Here s = 2^j, k = s+j, and the offset is m-1. -/
lemma two_subtractions (j s k m : ℕ) (hs : s = 2 ^ j) (gap : 2 ≤ s)
    (hk : k = s+j) (hm : 12 ≤ m) (offset : m + k - 1 + s = 2 ^ k) :
    rumorSeq 2 (m-1) 1 (k+s) = 0 ∧ ∀ i < k+s, rumorSeq 2 (m-1) 1 i ≠ 0 := by
  let d := fun i : ℕ => (if i = k-1 then 1 else 0) + (if i = k+s-1 then 1 else 0)
  apply isolated_first_zero m (k+s) hm d
  · intro i _
    dsimp [d]
    split_ifs <;> omega
  · intro i _ hi
    dsimp [d] at *
    split_ifs at * <;> omega
  · dsimp [d]
    split_ifs <;> omega
  · let w := fun i : ℕ => ((m+i : ℕ) : ℤ) * 2 ^ (k+s-1-i)
    have e : (∑ i ∈ Finset.range (k+s), ((m+i : ℕ) : ℤ) * d i * 2 ^ (k+s-1-i)) =
        (∑ i ∈ Finset.range (k+s), if i = k-1 then w i else 0) +
        ∑ i ∈ Finset.range (k+s), if i = k+s-1 then w i else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [d, w]
      split_ifs <;> simp
      ring
    rw [e, Finset.sum_ite_eq', Finset.sum_ite_eq',
      if_pos (Finset.mem_range.mpr (by omega)), if_pos (Finset.mem_range.mpr (by omega))]
    unfold w
    rw [show k+s-1-(k-1) = s by omega, Nat.sub_self, pow_zero, mul_one,
      show m+(k+s-1) = 2 ^ k by omega, pow_add]
    have a : ((m+(k-1) : ℕ) : ℤ) + s = 2 ^ k := by
      exact_mod_cast (show m+(k-1)+s = 2 ^ k by omega)
    have b : (s : ℤ) * 2 ^ s = 2 ^ k := by
      exact_mod_cast (show s * 2 ^ s = 2 ^ k by rw [hk, pow_add, mul_comm, ← hs])
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linear_combination (2 : ℤ) ^ s * a - b

/-- The two purely arithmetic assertions are together equivalent to
termination at odd offsets m-1 ≥ 11 for unit seeds. -/
lemma arithmetic_iff :
    H1 ∧ H2 ↔ ∀ m : ℕ, 12 ≤ m → Even m → ∃ t, rumorSeq 2 (m-1) 1 t = 0 := by
  constructor
  · rintro ⟨rep, escape⟩ m hm he
    by_contra! no
    obtain ⟨up, d, bits, step⟩ := orbit_digits m hm
    apply no_survivor rep escape m hm he (fun i => (rumorSeq 2 (m-1) 1 i : ℤ)) d
      (by simp [rumorSeq]) _ bits step
    intro i
    exact ⟨by have := no i; omega, up i⟩
  intro term
  constructor
  · intro m hm he
    obtain ⟨t, zero⟩ := term m hm he
    obtain ⟨_, d, bits, step⟩ := orbit_digits m hm
    have ht : t ≠ 0 := by
      rintro rfl
      simp [rumorSeq] at zero
    refine ⟨t, d, by omega, fun i _ => bits i, ?_⟩
    have eq := word_value m (fun i => (rumorSeq 2 (m-1) 1 i : ℤ)) d (by simp [rumorSeq]) step t
    simpa [zero] using eq
  · intro S ne valid
    classical
    have ex : ∃ t : ℕ, ∃ m ∈ S, rumorSeq 2 (m-1) 1 t = 0 := by
      obtain ⟨m, h⟩ := ne
      obtain ⟨hm, four⟩ := valid m h
      obtain ⟨t, ht⟩ := term m hm (by rw [Nat.even_iff]; omega)
      exact ⟨t, m, h, ht⟩
    let t := Nat.find ex
    obtain ⟨m, hs, zero⟩ := Nat.find_spec ex
    have hm := (valid m hs).1
    refine ⟨m, hs, ?_⟩
    intro h pos next d bits cap look val
    let f := fun j : ℕ => (2 : ℤ)^j -
      ∑ i ∈ Finset.range j, ((m+i : ℕ) : ℤ) * d i * 2 ^ (j-1-i)
    have last : f h = 1 := by unfold f; rw [val]; ring
    have good := guards_sound m h f d hm bits (word_step m d).2 (by rw [last]; omega) cap look
    have agrees (j : ℕ) (hj : j ≤ h) : f j = (rumorSeq 2 (m-1) 1 j : ℤ) := by
      induction j with
      | zero => simp [f, rumorSeq]
      | succ j ih =>
        rw [good j hj, ih (by omega), orbit_step m hm]
        norm_cast
    have ret : rumorSeq 2 (m-1) 1 h = 1 := by
      exact_mod_cast (agrees h le_rfl).symm.trans last
    change rumorSeq 2 (m-1) 1 t = 0 at zero
    have lt : h < t := by
      by_contra! ht
      have e := orbit_restart m hm t (h-t)
      rw [Nat.add_sub_of_le ht, zero, ret] at e
      have z (j : ℕ) : rumorSeq 2 (m+t-1) 0 j = 0 := by
        induction j with
        | zero => rfl
        | succ j ih => simp [rumorSeq, ih]
      rw [z] at e
      omega
    have e := orbit_restart m hm h (t-h)
    rw [Nat.add_sub_of_le lt.le, zero, ret] at e
    exact Nat.find_min ex (show t-h < Nat.find ex by change t-h < t; omega) ⟨m+h, next, e.symm⟩

/-- A single terminating integer orbit already forces the upper window
for every irrational solution of its unit equation. -/
lemma window_of_zero (m : ℕ) (hm : 12 ≤ m)
    (term : ∃ t, rumorSeq 2 (m-1) 1 t = 0) (a : ℝ)
    (ha : 0 < a) (ha' : a < 1) (hi : Irrational a)
    (init : (m : ℝ) * a + (∑' j : ℕ, Int.fract (2 ^ (j+1) * a) / 2 ^ (j+1)) = 1) :
    ∃ t : ℕ,
      let D := (2 : ℝ) ^ (Nat.log 2 (m+t) + 3)
      (⌊D * (1 - Int.fract (2 ^ t * a))⌋ : ℝ) * (m+t : ℕ) < 2 * D := by
  by_contra no
  let u := fun t : ℕ => Int.fract (2 ^ t * a)
  let v := fun t : ℕ => ∑' j : ℕ, u (t+j+1) / 2 ^ (j+1)
  have hu (t : ℕ) : 0 < u t ∧ u t < 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg _) (shift_irr hi t).ne_zero.symm, Int.fract_lt_one _⟩
  have hv (t : ℕ) : 0 < v t ∧ v t < 1 ∧ 2*v t = u (t+1) + v (t+1) :=
    tail_step u hu t
  have hx0 : ((m+0 : ℕ) : ℝ) * u 0 + v 0 = 1 := by
    have e : u 0 = a := by simp [u, Int.fract_eq_self.mpr ⟨ha.le, ha'⟩]
    rw [e, Nat.add_zero]
    simpa only [v, u, zero_add] using init
  choose x hx using integral_propagation m a hi ⟨1, by rw [Int.cast_one]; exact hx0⟩
  have eq (t : ℕ) : ((m+t : ℕ) : ℝ) * u t + v t = (x t : ℝ) := hx t
  have h0 : x 0 = 1 := by exact_mod_cast ((eq 0).symm.trans hx0)
  have bounds (t : ℕ) : 1 ≤ x t ∧ x t + 2 ≤ (m+t : ℕ) := by
    let M := m+t
    let D := (2 : ℝ) ^ (Nat.log 2 M + 3)
    have hd : 0 < D := by positivity
    have hm' : (0 : ℝ) < M := by
      exact_mod_cast (show 0 < M by unfold M; omega)
    have miss : 2*D ≤ (⌊D * (1-u t)⌋ : ℝ) * M :=
      le_of_not_gt fun hit => no ⟨t, hit⟩
    have bound : 2 ≤ (M : ℝ) * (1-u t) := by
      apply le_of_mul_le_mul_left _ hd
      linarith [mul_le_mul_of_nonneg_right (Int.floor_le (D * (1-u t))) hm'.le]
    have hxt : (M : ℝ) * u t + v t = x t := eq t
    have pos : (0 : ℝ) < x t := by linarith [mul_pos hm' (hu t).1, (hv t).1]
    have up : (x t : ℝ) + 1 < (M : ℝ) := by linarith [(hv t).2.1]
    have : 0 < x t := by exact_mod_cast pos
    have : x t + 1 < ((m+t : ℕ) : ℤ) := by exact_mod_cast up
    omega
  choose d bits bit using fun t => digit_step a t
  have step (t : ℕ) : x (t+1) = 2*x t - (m+t : ℕ) * (d t : ℤ) := by
    have digit : u (t+1) = 2 * u t - d t := bit t
    have e : (x (t+1) : ℝ) = 2 * (x t : ℝ) - ((m+t : ℕ) : ℝ) * d t := by
      rw [← eq, ← eq, show v (t+1) = 2*v t - u (t+1) by linarith [(hv t).2.2], digit]
      push_cast
      ring
    exact_mod_cast e
  have agrees (t : ℕ) : x t = (rumorSeq 2 (m-1) 1 t : ℤ) := by
    induction t with
    | zero => simpa [rumorSeq] using h0
    | succ t ih =>
      have ran := bounds (t+1)
      have lo : 0 ≤ x (t+1) := by omega
      have lt : x (t+1) < ((m+t : ℕ) : ℤ) := by omega
      have e : 2*x t = x (t+1) + (m+t : ℕ) * (d t : ℤ) := by rw [step, sub_add_cancel]
      rw [orbit_step m hm, Int.natCast_emod, Nat.cast_mul, Nat.cast_ofNat, ← ih, e,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt lo lt]
  obtain ⟨t, ht⟩ := term
  have e := agrees t
  rw [ht] at e
  have := (bounds t).1
  omega

/-!
## From arbitrary subset sums to genuine first zeros

Related: Henry He, Fast first zeros on rational lines in the binary rumor
sequence, aiXiv:2612.11418. Here the starting value is always one and
the original finite expansion need not follow the least-residue rule.
-/

lemma binary_code_bound (d : ℕ → ℕ) (h : ℕ) (bits : ∀ i < h, d i ≤ 1) :
    (∑ i ∈ Finset.range h, d i * 2 ^ (h-1-i)) < 2 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have e : (∑ i ∈ Finset.range h, d i * 2 ^ (h+1-1-i)) =
        2 * ∑ i ∈ Finset.range h, d i * 2 ^ (h-1-i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show h+1-1-i = h-1-i+1 by omega, pow_succ]
      ring
    rw [Finset.sum_range_succ, e, show h+1-1-h = 0 by omega, pow_zero, mul_one, pow_succ]
    have := ih (fun i hi => bits i (by omega))
    have := bits h (by omega)
    omega

lemma change_coefficient (m b h : ℕ) (d : ℕ → ℕ) :
    (∑ i ∈ Finset.range h, ((m+b+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) =
    (∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) +
      (b : ℤ) * ((∑ i ∈ Finset.range h, d i * 2 ^ (h-1-i) : ℕ) : ℤ) := by
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

lemma before_shift (M p : ℕ) (hm : 12 ≤ M) (hp : 2 ^ p + 2 ≤ M + p) :
    ∀ i ≤ p, rumorSeq 2 (M-1) 1 i = 2 ^ i := by
  intro i hi
  have le (j : ℕ) (hj : j ≤ p) : 2 ^ j + 2 ≤ M + j := by
    induction hj using Nat.decreasingInduction with
    | self => exact hp
    | of_succ j _ ih =>
      have : 0 < (2 : ℕ) ^ j := by positivity
      rw [pow_succ] at ih
      omega
  induction i with
  | zero => simp [rumorSeq]
  | succ i ih =>
    rw [orbit_step M hm, ih (by omega), ← pow_succ']
    exact Nat.mod_eq_of_lt (by have := le (i+1) hi; omega)

/-- C is the integer with binary digits d. Prepending p zeros and
increasing the coefficient at the start of the suffix by Q 2^h repairs
even a non-greedy expansion. The final bit prevents early termination. -/
lemma lift_first_zero (m h : ℕ) (d : ℕ → ℕ) (hm : 12 ≤ m) (hh : 0 < h)
    (bits : ∀ i < h, d i ≤ 1) (lastBit : d (h-1) = 1)
    (val : (∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) = 2 ^ h)
    (p Q M : ℕ) (hQ : 4 ≤ Q) (hM : 12 ≤ M)
    (carry : 2 ^ p = 1 + Q * ∑ i ∈ Finset.range h, d i * 2 ^ (h-1-i))
    (align : M+p = m+Q*2^h) :
    rumorSeq 2 (M-1) 1 (p+h) = 0 ∧ ∀ t < p+h, rumorSeq 2 (M-1) 1 t ≠ 0 := by
  have hp : 2 ^ p + 2 ≤ M+p := by
    have := Nat.mul_le_mul_left Q (binary_code_bound d h bits).le
    omega
  have pre := before_shift M p hM hp
  let B := M+p
  have big : 4 * 2 ^ h ≤ B := by
    unfold B
    have := Nat.mul_le_mul_right (2^h) hQ
    omega
  have newval : (∑ i ∈ Finset.range h, ((B+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) =
      (2 : ℤ) ^ h * 2 ^ p := by
    unfold B
    rw [align, change_coefficient, val]
    have e := congrArg (Nat.cast : ℕ → ℤ) carry
    push_cast at e ⊢
    rw [e]
    ring
  let f := fun i : ℕ => (2 : ℤ)^i -
    ∑ j ∈ Finset.range i, ((B+j : ℕ) : ℤ) * d j * 2 ^ (i-1-j)
  let x := fun i : ℕ => f i + 2 ^ i * ((2 : ℤ) ^ p - 1)
  have x0 : x 0 = 2 ^ p := by simp [x, f]
  have endpt : x h = 0 := by unfold x f; rw [newval]; ring
  have step (t : ℕ) : x (t+1) = 2*x t - (B+t : ℕ) * (d t : ℤ) := by
    have e : f (t+1) = 2*f t - (B+t : ℕ) * (d t : ℤ) := (word_step B d).2 t
    unfold x
    rw [e, pow_succ]
    ring
  have wide (l : ℕ) (hl : l ≤ h) : 4 * 2 ^ l ≤ B :=
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hl)).trans big
  have ok := guards_sound B h x d (by unfold B; omega) bits step (by rw [endpt]; omega)
    (fun s l hs _ => by have := wide l (by omega); omega)
    (fun s l hs _ _ _ => by have := wide l (by omega); omega)
  have eq (i : ℕ) (hi : i ≤ h) : x i = (rumorSeq 2 (M-1) 1 (p+i) : ℤ) := by
    induction i with
    | zero => rw [x0, Nat.add_zero, pre p le_rfl]; norm_cast
    | succ i ih =>
      rw [ok i hi, ih (by omega), ← Nat.add_assoc, orbit_step M hM,
        show B+i = M+(p+i) by unfold B; omega]
      norm_cast
  refine ⟨by exact_mod_cast (eq h le_rfl).symm.trans endpt, ?_⟩
  intro t ht hz
  have z (j : ℕ) (hj : t ≤ j) : rumorSeq 2 (M-1) 1 j = 0 := by
    induction hj with
    | refl => exact hz
    | step _ ih => rw [orbit_step M hM, ih]; simp
  have e := step (h-1)
  rw [show h-1+1=h by omega, endpt, eq _ (by omega), z _ (by omega), lastBit] at e
  have : 12 ≤ B := by unfold B; omega
  norm_num at e
  omega


lemma large_period (C L h : ℕ) (odd : Odd C) :
    ∃ p Q : ℕ, L ≤ p ∧ 4 ≤ p ∧ 2^h ∣ p ∧ p ≤ Q ∧ 2^p = 1 + Q*C := by
  have hc : 0 < C := by obtain ⟨r, hr⟩ := odd; omega
  let a := L+C+4
  let p := C.totient * (2^h*a)
  have phi := Nat.totient_pos.mpr hc
  have hp : a ≤ p := (Nat.le_mul_of_pos_left a (show 0 < (2 : ℕ)^h by positivity)).trans
    (Nat.le_mul_of_pos_left _ phi)
  have pe : 2^h ∣ p := ⟨C.totient*a, by unfold p; ring⟩
  have hd : C ∣ 2^p-1 := by
    have he := (Nat.ModEq.pow_totient odd.coprime_two_left).pow (2^h*a)
    rw [one_pow, ← pow_mul] at he
    exact (Nat.modEq_iff_dvd' (show 1 ≤ 2^p by exact Nat.one_le_pow _ _ (by decide))).mp he.symm
  obtain ⟨Q, hq⟩ := hd
  have hpow (i : ℕ) (hi : 4 ≤ i) : i*i ≤ 2^i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; nlinarith
  have hp' : C + 4 + L ≤ p := by unfold a at hp; omega
  have square := hpow p (by omega)
  have hp0 : 0 < 2^p := by positivity
  have full : 2^p = 1 + C*Q := by omega
  refine ⟨p, Q, by omega, by omega, pe, ?_, by rw [mul_comm Q C]; exact full⟩
  by_contra! bad
  have hlt := Nat.mul_le_mul_right Q (show C+1 ≤ p by omega)
  have hlt2 := Nat.mul_le_mul_left p (show Q+1 ≤ p by omega)
  rw [Nat.add_mul, one_mul] at hlt
  rw [Nat.mul_add, mul_one] at hlt2
  omega

lemma trim_expansion (m h : ℕ) (d : ℕ → ℕ) (bits : ∀ i < h, d i ≤ 1)
    (val : (∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) = 2 ^ h) :
    ∃ k : ℕ, 0 < k ∧ k ≤ h ∧ d (k-1) = 1 ∧
      (∑ i ∈ Finset.range k, ((m+i : ℕ) : ℤ) * d i * 2 ^ (k-1-i)) = 2 ^ k := by
  let f := fun i : ℕ => (2 : ℤ)^i -
    ∑ j ∈ Finset.range i, ((m+j : ℕ) : ℤ) * d j * 2 ^ (i-1-j)
  have ex : ∃ k, f k = 0 := ⟨h, sub_eq_zero.mpr val.symm⟩
  let k := Nat.find ex
  have eq : f k = 0 := Nat.find_spec ex
  have le : k ≤ h := Nat.find_min' ex (sub_eq_zero.mpr val.symm)
  have pos : 0 < k := by
    by_contra! h0
    rw [show k = 0 by omega] at eq
    simp [f] at eq
  refine ⟨k, pos, le, ?_, (sub_eq_zero.mp eq).symm⟩
  have ne : f (k-1) ≠ 0 := Nat.find_min ex (show k-1 < k by omega)
  have e : f (k-1+1) = 2*f (k-1) - (m+(k-1) : ℕ) * (d (k-1) : ℤ) :=
    (word_step m d).2 _
  have := bits (k-1) (by omega)
  by_contra! bad
  rw [show k-1+1=k by omega, eq, show d (k-1) = 0 by omega] at e
  norm_num at e
  omega

lemma code_odd (h : ℕ) (d : ℕ → ℕ) (hh : 0 < h) (last : d (h-1) = 1) :
    Odd (∑ i ∈ Finset.range h, d i * 2 ^ (h-1-i)) := by
  cases h with
  | zero => omega
  | succ h =>
    change d h = 1 at last
    rw [Finset.sum_range_succ, last, show h+1-1-h = 0 by omega, pow_zero, mul_one]
    refine ⟨∑ i ∈ Finset.range h, d i * 2 ^ (h-1-i), ?_⟩
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show h+1-1-i = h-1-i+1 by omega, pow_succ]
    ring

/-- Descent from a genuine first zero on the shifted line. The small
part of the weighted sum has size at most (m+h) 2^h. Congruence
modulo Q 2^h then forces it to equal exactly 2^h. -/
lemma recover_word (m h M p Q : ℕ) (hm : 12 ≤ m) (hM : 12 ≤ M)
    (hp : 2 ^ p + 2 ≤ M+p) (large : m+h ≤ Q) (div : Q ∣ 2^p-1)
    (align : M+p = m+Q*2^h) (hit : rumorSeq 2 (M-1) 1 (p+h) = 0) :
    ∃ d : ℕ → ℕ, (∀ i < h, d i ≤ 1) ∧
      (∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) = 2 ^ h := by
  obtain ⟨_, digits, bits, step⟩ := orbit_digits M hM
  let d := fun i : ℕ => digits (p+i)
  have bit (i : ℕ) (_ : i < h) : d i ≤ 1 := bits _
  refine ⟨d, bit, ?_⟩
  let x := fun i : ℕ => (rumorSeq 2 (M-1) 1 (p+i) : ℤ) - 2 ^ i * ((2 : ℤ) ^ p - 1)
  have x0 : x 0 = 1 := by
    unfold x
    rw [Nat.add_zero, before_shift M p hM hp p le_rfl]
    push_cast
    ring
  have st (i : ℕ) : x (i+1) = 2*x i - (M+p+i : ℕ) * (d i : ℤ) := by
    have e : (rumorSeq 2 (M-1) 1 (p+i+1) : ℤ) =
        2 * (rumorSeq 2 (M-1) 1 (p+i) : ℤ) - (M+(p+i) : ℕ) * (d i : ℤ) :=
      step (p+i)
    unfold x
    rw [← Nat.add_assoc p i 1, e, ← Nat.add_assoc M p i, pow_succ]
    ring
  have eq := word_value (M+p) x d x0 st h
  rw [align, change_coefficient, show x h = -(2 ^ h * ((2 : ℤ) ^ p - 1)) by
    unfold x; rw [hit, Nat.cast_zero, zero_sub]] at eq
  let C := ∑ i ∈ Finset.range h, d i * 2 ^ (h-1-i)
  let S := ∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)
  have lo : 0 ≤ S := by unfold S; positivity
  have up : S ≤ (Q : ℤ) * 2^h := by
    calc
      S ≤ (Q : ℤ) * C := by
        unfold C S
        rw [Nat.cast_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hq : ((m+i : ℕ) : ℤ) ≤ Q := by have := Finset.mem_range.mp hi; omega
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
        exact mul_le_mul_of_nonneg_right hq (by positivity)
      _ ≤ (Q : ℤ) * 2 ^ h := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast (binary_code_bound d h bit).le
  obtain ⟨r, hr⟩ := div
  have powpos : 0 < 2 ^ p := by positivity
  have hr' : (2 : ℤ) ^ p - 1 = (Q : ℤ) * r := by
    have e : (2 : ℕ) ^ p = 1 + Q*r := by omega
    have ee := congrArg (Nat.cast : ℕ → ℤ) e
    push_cast at ee
    linarith
  change S + ((Q * 2^h : ℕ) : ℤ) * C = _ at eq
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hr'] at eq
  have e : S = 2^h + ((Q : ℤ) * 2^h) * ((r : ℤ) - C) := by linarith
  have powh : (0 : ℤ) < 2^h := by positivity
  have huge : (2 : ℤ)^h < (Q : ℤ) * 2^h := by
    exact lt_mul_of_one_lt_left powh (by omega)
  change S = _
  rcases lt_trichotomy (r : ℤ) C with lt | same | gt
  · have b := mul_le_mul_of_nonneg_left (show (r : ℤ)-C ≤ -1 by omega)
      (show (0 : ℤ) ≤ Q * 2^h by positivity)
    linarith
  · rw [same, sub_self, mul_zero, add_zero] at e
    exact e
  · have b := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ (r : ℤ)-C by omega)
      (show (0 : ℤ) ≤ Q * 2^h by positivity)
    linarith

/-- A fixed m admits a finite subset sum precisely when some fixed suffix
length h yields arbitrarily large true first zeros in the same residue
class modulo 2^h, with the stated alignment and divisibility constraints. -/
lemma lift_iff (m : ℕ) (hm : 12 ≤ m) :
    (∃ (h : ℕ) (d : ℕ → ℕ), 0 < h ∧ (∀ i < h, d i ≤ 1) ∧
      (∑ i ∈ Finset.range h, ((m+i : ℕ) : ℤ) * d i * 2 ^ (h-1-i)) = 2 ^ h) ↔
    ∃ h : ℕ, 0 < h ∧ ∀ L : ℕ, ∃ M p Q : ℕ, L ≤ M ∧ 12 ≤ M ∧ L ≤ p ∧
      M ≡ m [MOD 2^h] ∧ M+p = m+Q*2^h ∧ m+h ≤ Q ∧ Q ∣ 2^p-1 ∧
      2^p+2 ≤ M+p ∧ rumorSeq 2 (M-1) 1 (p+h) = 0 ∧
      ∀ t < p+h, rumorSeq 2 (M-1) 1 t ≠ 0 := by
  constructor
  · rintro ⟨n, d, _, bits, val⟩
    obtain ⟨h, hh, le, last, eq⟩ := trim_expansion m n d bits val
    have small : ∀ i < h, d i ≤ 1 := fun i hi => bits i (hi.trans_le le)
    refine ⟨h, hh, ?_⟩
    intro L
    let C := ∑ i ∈ Finset.range h, d i * 2 ^ (h-1-i)
    obtain ⟨p, Q, hp, _, mult, hq, carry⟩ :=
      large_period C (L+m+h) h (code_odd h d hh last)
    have hi : 2*Q ≤ Q*2^h := by
      have : 2 ≤ (2 : ℕ)^h := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ h by omega)
      rw [mul_comm 2 Q]
      exact Nat.mul_le_mul_left Q this
    let M := m+Q*2^h-p
    have align : M+p = m+Q*2^h := by unfold M; omega
    have big : 12 ≤ M := by omega
    have res : M ≡ m [MOD 2^h] := by
      have e : M+p ≡ m [MOD 2^h] := by
        rw [align, Nat.ModEq, Nat.add_mul_mod_self_right]
      rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd mult, Nat.add_zero,
        Nat.mod_mod] at e
      exact e
    have div : Q ∣ 2^p-1 := ⟨C, by omega⟩
    have pre : 2^p+2 ≤ M+p := by
      have lt : C < 2^h := binary_code_bound d h small
      have := Nat.mul_le_mul_left Q lt.le
      omega
    exact ⟨M, p, Q, by omega, big, by omega, res, align, by omega, div, pre,
      lift_first_zero m h d hm hh small last eq p Q M (by omega) big carry align⟩
  · rintro ⟨h, hh, all⟩
    obtain ⟨M, p, Q, _, big, _, _, align, large, div, pre, hit, _⟩ := all 0
    obtain ⟨d, bits, val⟩ := recover_word m h M p Q hm big pre large div align hit
    exact ⟨h, d, hh, bits, val⟩


set_option maxHeartbeats 800000 in
/-- The unit example at m = 24 has a formal zero at step 23 but its
actual state is 2 there. Every admissible lift ends at step p+23. -/
lemma example_24 :
    rumorSeq 2 23 1 23 = 2 ∧
    ∀ p Q M : ℕ, 4 ≤ Q → 12 ≤ M → 2^p = 1 + Q*294043 →
      M+p = 24+Q*2^23 →
      rumorSeq 2 (M-1) 1 (p+23) = 0 ∧ ∀ t < p+23, rumorSeq 2 (M-1) 1 t ≠ 0 := by
  constructor
  · decide +kernel
  intro p Q M hQ hM hp align
  let d : ℕ → ℕ := fun i => (294043 / 2 ^ (22-i)) % 2
  have bits (i : ℕ) (_ : i < 23) : d i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have code : (∑ i ∈ Finset.range 23, d i * 2 ^ (23-1-i)) = 294043 := by
    unfold d
    decide +kernel
  apply lift_first_zero 24 23 d (by decide) (by decide) bits _ _ p Q M hQ hM _ align
  · unfold d
    decide +kernel
  · unfold d
    decide +kernel
  · exact hp.trans (congrArg (fun c : ℕ => 1 + Q*c) code.symm)

/-- One concrete first-zero index with 4217 decimal digits. -/
lemma large_example :
    let Q : ℕ := (2^14002 - 1) / 294043
    let n := 23 + Q * 2^23 - 14002
    rumorSeq 2 n 1 14025 = 0 ∧ ∀ t < 14025, rumorSeq 2 n 1 t ≠ 0 := by
  intro Q n
  have a : 4 ≤ Q := by unfold Q; decide +kernel
  have e : 2^14002 = 1 + Q*294043 := by unfold Q; decide +kernel
  have g : 12 ≤ n+1 := by unfold n; omega
  have z : n+1+14002 = 24+Q*2^23 := by unfold n; omega
  have r := example_24.2 14002 Q (n+1) a g e z
  rw [Nat.add_sub_cancel, show 14002 + 23 = (14025 : ℕ) by decide] at r
  exact r

theorem main : H1 → H2 → OMA.R_oeis_a177356_R8_H1_R1.H2 := by
  intro rep escape m hm he
  exact window_of_zero m hm (arithmetic_iff.mp ⟨rep, escape⟩ m hm he)

end OMA.R_oeis_a177356_R8_H1_R1_H2_R1
