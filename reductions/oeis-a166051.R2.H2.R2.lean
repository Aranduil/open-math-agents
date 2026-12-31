import OMAReductions.R_oeis_a166051_R2

-- Reduction oeis-a166051.R2.H2.R2 of step oeis-a166051.R2.H2
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a166051_R2_H2_R2

open Finset

/-- The left and right sums at the sixth point, written as progressions. -/
def H1 : Prop := ∀ k : ℕ, 165 < k → k % 24 = 13 → Squarefree k → jacobiSym 5 k ≠ 1 →
  (∃ r : ℕ, r ≤ k/6 ∧ (∑ i ∈ range r, jacobiSym (6*(i:ℤ)+1) k) < 0) ∨
  (∃ r : ℕ, r ≤ k/4 - k/6 ∧ 0 < ∑ i ∈ range r, jacobiSym (6*(i:ℤ)+5) k)

/-- Search around d/3 in the smaller modulus d. At radius t, check either
    the first new endpoint alone, or both new endpoints. -/
def H2 : Prop := ∀ d : ℕ, 55 < d → d % 8 = 7 → Squarefree d → d % 3 ≠ 0 →
  let L := fun i : ℕ => jacobiSym (((d/3:ℕ):ℤ) - i) d
  let R := fun i : ℕ => jacobiSym (((d/3:ℕ):ℤ) + 1 + i) d
  ∃ t : ℕ, t ≤ d/4 ∧
    (∑ i ∈ range t, (L i + R i)) + min (if d%3 = 1 then L t else R t) (L t + R t) < 0

-- Source: reductions/oeis-a166051.R2.H2.R1.H1.R1.lean
-- Credit: @MBimrose, @vavo (desk #2443285)
-- For the general quarter result, split at 3*t < k so equality in the case
-- 3 dividing k is handled by the single fold instead of the double fold.
lemma theory_step (k u : ℕ) :
    (∑ i ∈ Icc 1 (u+1), jacobiSym (i : ℤ) k) =
      (∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k) + jacobiSym (↑(u+1) : ℤ) k :=
  sum_Icc_succ_top (by omega) _

theorem theory_fold {k : ℕ} (hk : k % 8 = 5)
    (F : ℕ → ℤ)
    (defF : ∀ t, F t = ∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) k)
    (m : ℕ) (hm : m ≤ k/2) :
    F ((k-1-m)/2) = F m + F (m/2) := by
  have step (i : ℕ) : F (i+1) = F i + jacobiSym (↑(i+1) : ℤ) k := by
    rw [defF, defF, theory_step]
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  have h2 : jacobiSym 2 k = -1 := by
    rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, hk, Nat.odd_iff.mp ho]
    norm_num
  have dbl (i : ℕ) : jacobiSym (↑(2*i) : ℤ) k = -jacobiSym (i : ℤ) k := by
    rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, h2, neg_one_mul]
  have symm (i : ℕ) (hi : i ≤ k) : jacobiSym (↑(k-i) : ℤ) k = jacobiSym (i : ℤ) k := by
    have e : (↑(k-i) : ℤ) % k = (-(i:ℤ)) % k := by
      rw [Nat.cast_sub hi, sub_eq_neg_add, Int.add_emod_right]
    rw [jacobiSym.mod_left' e, jacobiSym.neg _ ho,
      ZMod.χ₄_nat_one_mod_four (by omega), one_mul]
  have aux (n : ℕ) (hn : n ≤ k/2) :
      F ((k-1-n)/2) = F n + F (n/2) + F (k/2) := by
    induction n with
    | zero =>
      have hz : F 0 = 0 := by simp [defF]
      rw [Nat.sub_zero, show (k-1)/2=k/2 by omega, hz]
      omega
    | succ n ih =>
      have prev := ih (by omega)
      have hd := step n
      by_cases even : n%2=1
      · have hb := step (n/2)
        have hh := dbl (n/2+1)
        rw [show 2*(n/2+1) = n+1 by omega] at hh
        rw [show (k-1-(n+1))/2=(k-1-n)/2 by omega,
          show (n+1)/2=n/2+1 by omega]
        omega
      · let j := (k-1-(n+1))/2
        have hj : (k-1-n)/2=j+1 := by dsimp [j]; omega
        have hb := step j
        have hh := dbl (j+1)
        rw [show 2*(j+1)=k-(n+1) by dsimp [j]; omega, symm _ (by omega)] at hh
        rw [hj] at prev
        rw [show (n+1)/2=n/2 by omega]
        change F j = _
        omega
  have hhalf := aux (k/2) le_rfl
  rw [show (k-1-k/2)/2=k/2/2 by omega] at hhalf
  have hs := aux m hm
  omega

theorem quarter {k : ℕ} (hk : k % 8 = 5) :
    (∀ t : ℕ, t ≤ k/2 → 0 ≤ ∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) k) ↔
    ∀ t : ℕ, t ≤ k/4 → 0 ≤ ∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) k := by
  let F (t : ℕ) := ∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) k
  have fld := theory_fold hk F (fun _ => rfl)
  constructor
  · exact fun h t ht => h t (by omega)
  intro base t ht
  change 0 ≤ F t
  change ∀ t, t ≤ k/4 → 0 ≤ F t at base
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h0 : t ≤ k/4
    · exact base t h0
    by_cases h1 : 3*t < k
    · let m := 4*t-k
      have hm : 0 < m ∧ m < t := by dsimp [m]; omega
      have h := fld m (by omega)
      have hh := fld ((k-1-m)/2) (by omega)
      rw [show (k-1-(k-1-m)/2)/2=t by dsimp [m]; omega] at hh
      have := ih m (by omega) (by omega)
      have ha := base (m/2) (by omega)
      have hb := base ((k-1-m)/2/2) (by omega)
      omega
    · have h := fld (k-1-2*t) (by omega)
      rw [show (k-1-(k-1-2*t))/2=t by omega] at h
      have := ih (k-1-2*t) (by omega) (by omega)
      have ha := base ((k-1-2*t)/2) (by omega)
      omega

lemma sym3 {d : ℕ} (hd : d % 4 = 3) :
    jacobiSym 3 d = -jacobiSym (d:ℤ) 3 := by
  exact jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (by decide) hd

lemma mod3 (x : ℤ) :
    jacobiSym x 3 = if x%3 = 0 then 0 else if x%3 = 1 then 1 else -1 := by
  rw [jacobiSym.mod_left x 3]
  have h : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
  rcases h with h | h | h <;> norm_num [h]

/-- Each block has two terms of the smaller character, then zero. -/
lemma triple {d : ℕ} (hd : d % 8 = 7) (h3 : d % 3 ≠ 0) (j : ℕ) :
    let L := jacobiSym (((d/3:ℕ):ℤ) - j) d
    let R := jacobiSym (((d/3:ℕ):ℤ) + 1 + j) d
    jacobiSym ((3*j+1:ℕ):ℤ) (3*d) = (if d%3 = 1 then L else R) ∧
    jacobiSym ((3*j+2:ℕ):ℤ) (3*d) = (if d%3 = 1 then R else L) ∧
    jacobiSym ((3*j+3:ℕ):ℤ) (3*d) = 0 := by
  have ho : Odd d := Nat.odd_iff.mpr (by omega)
  have hj := sym3 (show d%4 = 3 by omega)
  rw [mod3] at hj
  have neg (x : ℤ) : jacobiSym (-x) d = -jacobiSym x d := by
    rw [jacobiSym.neg _ ho, ZMod.χ₄_nat_three_mod_four (by omega), neg_one_mul]
  have factor (x : ℤ) :
      jacobiSym x (3*d) = jacobiSym x 3 * jacobiSym x d :=
    jacobiSym.mul_right' _ (by decide) (by omega)
  have pos (x : ℤ) : jacobiSym (3*x + d) d = jacobiSym 3 d * jacobiSym x d := by
    rw [jacobiSym.mod_left' (Int.add_emod_right (3*x) (d:ℤ)), jacobiSym.mul_left]
  have sub (x : ℤ) : jacobiSym (3*x - d) d = jacobiSym 3 d * jacobiSym x d := by
    rw [jacobiSym.mod_left' (Int.sub_emod_right (3*x) (d:ℤ)), jacobiSym.mul_left]
  dsimp only
  simp only [factor, mod3, show ((3*j+1:ℕ):ℤ)%3 = 1 by omega,
    show ((3*j+2:ℕ):ℤ)%3 = 2 by omega, show ((3*j+3:ℕ):ℤ)%3 = 0 by omega]
  let a : ℤ := ((d/3:ℕ):ℤ) - j
  let b : ℤ := ((d/3:ℕ):ℤ) + 1 + j
  by_cases h : d%3 = 1
  · have ha : ((3*j+1:ℕ):ℤ) = 3*(-a)+d := by dsimp [a]; omega
    have hb : ((3*j+2:ℕ):ℤ) = 3*b-d := by dsimp [b]; omega
    simp only [show (d:ℤ)%3 = 1 by omega] at hj
    norm_num at hj
    norm_num [ha, hb, pos, sub, neg, hj, h, a, b]
    rw [← neg, neg_sub]
  · have ha : ((3*j+1:ℕ):ℤ) = 3*b-d := by dsimp [b]; omega
    have hb : ((3*j+2:ℕ):ℤ) = 3*(-a)+d := by dsimp [a]; omega
    simp only [show (d:ℤ)%3 = 2 by omega] at hj
    norm_num at hj
    norm_num [ha, hb, pos, sub, neg, hj, h, a, b]
    rw [← neg, neg_sub]

/-- Exact tests for a negative prefix in the first quarter of the triple modulus. -/
lemma recenter {d : ℕ} (hd : d % 8 = 7) (h3 : d % 3 ≠ 0) :
    let L := fun i : ℕ => jacobiSym (((d/3:ℕ):ℤ) - i) d
    let R := fun i : ℕ => jacobiSym (((d/3:ℕ):ℤ) + 1 + i) d
    (∃ t : ℕ, t ≤ d/4 ∧
      (∑ i ∈ range t, (L i + R i)) + min (if d%3 = 1 then L t else R t) (L t + R t) < 0) ↔
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (3*d)/4 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i:ℤ) (3*d) < 0 := by
  intro L R
  let S (u : ℕ) := ∑ i ∈ Icc 1 u, jacobiSym (i:ℤ) (3*d)
  let A (t : ℕ) := ∑ i ∈ range t, (L i + R i)
  have step (i : ℕ) : S (i+1) = S i + jacobiSym ((i+1:ℕ):ℤ) (3*d) := theory_step _ _
  have sums (t : ℕ) :
      S (3*t+1) = S (3*t) + (if d%3 = 1 then L t else R t) ∧
      S (3*t+2) = S (3*t) + (L t + R t) ∧ S (3*t+3) = S (3*t+2) := by
    obtain ⟨x, y, z⟩ := triple hd h3 t
    rw [step (3*t+2), step (3*t+1), step (3*t)]
    change jacobiSym ((3*t+1:ℕ):ℤ) (3*d) = (if d%3 = 1 then L t else R t) at x
    change jacobiSym ((3*t+2:ℕ):ℤ) (3*d) = (if d%3 = 1 then R t else L t) at y
    rw [x, y, z]
    split <;> omega
  have blocks (t : ℕ) : S (3*t) = A t := by
    induction t with
    | zero => simp [S, A]
    | succ t ih =>
      rw [Nat.mul_succ, (sums t).2.2, (sums t).2.1, ih]
      exact (sum_range_succ _ _).symm
  have pair (t : ℕ) :
      A t + min (if d%3 = 1 then L t else R t) (L t + R t) < 0 ↔
        S (3*t+1) < 0 ∨ S (3*t+2) < 0 := by
    rw [(sums t).1, (sums t).2.1, blocks]
    omega
  constructor
  · rintro ⟨t, ht, h⟩
    rcases (pair t).mp h with a | a
    · exact ⟨3*t+1, by omega, by omega, a⟩
    · exact ⟨3*t+2, by omega, by omega, a⟩
  · rintro ⟨u, hu, hb, h⟩
    let t := (u-1)/3
    refine ⟨t, by dsimp [t]; omega, (pair t).mpr ?_⟩
    change S u < 0 at h
    have cases : u = 3*t+1 ∨ u = 3*t+2 ∨ u = 3*t+3 := by dsimp [t]; omega
    rcases cases with e|e|e
    · exact Or.inl (e ▸ h)
    · exact Or.inr (e ▸ h)
    · rw [e, (sums t).2.2] at h
      exact Or.inr h

lemma steps_six {k : ℕ} (hk : k%24 = 13) :
    (∃ u : ℕ, 1 ≤ u ∧ u ≤ k/4 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i:ℤ) k < 0) ↔
    ((∃ r : ℕ, r ≤ k/6 ∧ (∑ i ∈ range r, jacobiSym (6*(i:ℤ)+1) k) < 0) ∨
     (∃ r : ℕ, r ≤ k/4 - k/6 ∧ 0 < ∑ i ∈ range r, jacobiSym (6*(i:ℤ)+5) k)) := by
  let S (u : ℕ) := ∑ i ∈ Icc 1 u, jacobiSym (i:ℤ) k
  have step (i : ℕ) : S (i+1) = S i + jacobiSym ((i+1:ℕ):ℤ) k := theory_step _ _
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  have center : S (k/6) = 0 := by
    have h := theory_fold (show k%8 = 5 by omega) S (fun _ => rfl) (k/3) (by omega)
    rw [show (k-1-k/3)/2 = k/3 by omega, show k/3/2 = k/6 by omega] at h
    omega
  have h6 : jacobiSym 6 k = -1 := by
    have h2 : jacobiSym 2 k = -1 := by
      rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, show k%8 = 5 by omega,
        Nat.odd_iff.mp ho]
      norm_num
    have h3 : jacobiSym 3 k = jacobiSym (k:ℤ) 3 :=
      jacobiSym.quadratic_reciprocity_one_mod_four' (a:=3) (by decide) (by omega)
    rw [show (6:ℤ) = 2*3 by decide, jacobiSym.mul_left, h2, h3, mod3]
    norm_num [show (k:ℤ)%3 = 1 by omega]
  have left (r : ℕ) (hr : r ≤ k/6) :
      S (k/6-r) = ∑ i ∈ range r, jacobiSym (6*(i:ℤ)+1) k := by
    induction r with
    | zero => simpa using center
    | succ r ih =>
      have hs := step (k/6-(r+1))
      rw [show k/6-(r+1)+1 = k/6-r by omega] at hs
      have e : jacobiSym (6*(r:ℤ)+1) k = -jacobiSym ((k/6-r:ℕ):ℤ) k := by
        have em : (6*(r:ℤ)+1) % k = (-(6*((k/6-r:ℕ):ℤ))) % k := by
          rw [show 6*(r:ℤ)+1 = -(6*((k/6-r:ℕ):ℤ)) + k by omega, Int.add_emod_right]
        rw [jacobiSym.mod_left' em, jacobiSym.neg _ ho, ZMod.χ₄_nat_one_mod_four (by omega),
          jacobiSym.mul_left, h6, one_mul, neg_one_mul]
      rw [sum_range_succ, e, ← ih (by omega)]
      omega
  have right (r : ℕ) : S (k/6+r) = -(∑ i ∈ range r, jacobiSym (6*(i:ℤ)+5) k) := by
    induction r with
    | zero => simpa using center
    | succ r ih =>
      have e : jacobiSym (6*(r:ℤ)+5) k = -jacobiSym ((k/6+r+1:ℕ):ℤ) k := by
        have em : (6*(r:ℤ)+5) % k = (6*((k/6+r+1:ℕ):ℤ)) % k := by
          rw [show 6*((k/6+r+1:ℕ):ℤ) = 6*(r:ℤ)+5+k by omega, Int.add_emod_right]
        rw [jacobiSym.mod_left' em, jacobiSym.mul_left, h6, neg_one_mul]
      rw [Nat.add_succ, step, ih, sum_range_succ, e]
      omega
  constructor
  · rintro ⟨u, _, hu, h⟩
    change S u < 0 at h
    by_cases hb : u ≤ k/6
    · left
      refine ⟨k/6-u, by omega, ?_⟩
      rw [← left _ (by omega), show k/6-(k/6-u) = u by omega]
      exact h
    · right
      refine ⟨u-k/6, by omega, ?_⟩
      have e := right (u-k/6)
      rw [show k/6+(u-k/6) = u by omega] at e
      omega
  · have zero : S 0 = 0 := by simp [S]
    rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · rw [← left _ hr] at h
      have hne : k/6-r ≠ 0 := by intro e; rw [e, zero] at h; omega
      exact ⟨k/6-r, by omega, by omega, h⟩
    · refine ⟨k/6+r, by omega, by omega, ?_⟩
      change S (k/6+r) < 0
      rw [right]
      omega

lemma shorten {k : ℕ} (hk : k % 8 = 5)
    (h : ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k-1)/2 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i:ℤ) k < 0) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ k/4 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i:ℤ) k < 0 := by
  obtain ⟨u, _, ub, hu⟩ := h
  by_contra! hn
  refine (not_le.mpr hu) ((quarter hk).mpr ?_ u (by omega))
  intro t ht
  by_cases h0 : t = 0
  · simp [h0]
  · exact hn t (by omega) ht

/-- Both tests are also necessary. Neither asks for any additional witnesses. -/
lemma necessary (h : OMA.R_oeis_a166051_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro k hk hmod hsf h5
    have h8 : k%8 = 5 := by omega
    exact (steps_six hmod).mp (shorten h8 (h k hk h8 hsf (Or.inr h5)))
  · intro d hd h8 hsf h3
    have hp : Nat.Prime 3 := by decide
    have hc : Nat.Coprime 3 d := hp.coprime_iff_not_dvd.mpr (by omega)
    have hs : Squarefree (3*d) := (Nat.squarefree_mul hc).mpr ⟨hp.squarefree, hsf⟩
    have e : 3*d%8 = 5 := by omega
    exact (recenter h8 h3).mpr (shorten e (h (3*d) (by omega) e hs (Or.inl (by omega))))

-- Source: reductions/oeis-a166051.R2.H2.R1.lean
-- Credit: @MBimrose
lemma short_case {k : ℕ} (hk : k%24 = 5) :
    (∑ i ∈ Icc 1 (3:ℕ), jacobiSym (i:ℤ) k) < 0 := by
  have h2 : jacobiSym 2 k = -1 := by
    have ho : Odd k := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight,
      show k%8=5 by omega, Nat.odd_iff.mp ho]
    norm_num
  have h3 : jacobiSym 3 k = jacobiSym (k:ℤ) 3 :=
    jacobiSym.quadratic_reciprocity_one_mod_four' (a:=3) (by decide) (by omega)
  rw [mod3] at h3
  norm_num [show (k:ℤ)%3 = 2 by omega] at h3
  rw [show Icc 1 (3:ℕ) = {1,2,3} by decide]
  norm_num [h2, h3, jacobiSym.one_left]

theorem main : H1 → H2 → OMA.R_oeis_a166051_R2.H2 := by
  intro h1 h2 k hk h8 hsf hc
  by_cases h5 : k%24 = 5
  · exact ⟨3, by omega, by omega, short_case h5⟩
  suffices ∃ u : ℕ, 1 ≤ u ∧ u ≤ k/4 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i:ℤ) k < 0 by
    obtain ⟨u, hu, hb, h⟩ := this
    exact ⟨u, hu, by omega, h⟩
  by_cases h13 : k%24 = 13
  · exact (steps_six h13).mpr (h1 k hk h13 hsf (hc.resolve_left (by omega)))
  · have h21 : k%24 = 21 := by omega
    obtain ⟨d, rfl⟩ : 3 ∣ k := by omega
    obtain ⟨hcop, _, hs⟩ := Nat.squarefree_mul_iff.mp hsf
    have hd : d%8 = 7 := by omega
    have h3 : d%3 ≠ 0 := by
      have := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp hcop
      omega
    exact (recenter hd h3).mp (h2 d (by omega) hd hs h3)

end OMA.R_oeis_a166051_R2_H2_R2
