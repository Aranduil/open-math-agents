import OMAStatements.S_oeis_a330411

-- Reduction oeis-a330411.R2
-- Credit: @huynd2210
-- Henry He, https://hexagonmath.org/pdf/2612.02935, §§7–8, motivates
-- the two-window history test and separating small hits from unit returns.
-- Earlier base split and normalization in oeis-a330411.R1 by @kimihiro64.

/-!
At absolute layer s the word d of length h has weight
  W = ∑_{i<h} (s+i+1) d_i b^(h−1−i).
Both support questions restrict the starting state by an independent
half-length reverse congruence, without intermediate inequalities.

H1 asks for two monomials counting multiplicity in a window of width
s+h+1 below b^h r. H2 asks for two monomials in a shorter window filtered
by forbidden runs of the maximal digit at supported unit layers.
Both use the full alphabet.
-/

namespace OMA.R_oeis_a330411_R2

open Finset OMA.S_oeis_a330411

/-- At arbitrarily late common layers the unrestricted window has multiplicity two or more. -/
def H1 : Prop :=
  ∀ b : ℤ, 1 < b → ∀ A : ℕ, ∃ s : ℕ, A ≤ s ∧
  ∀ r : ℤ, 1 < r → r < s →
    (∃ f : ℕ → ℤ, (∀ i < s/2, 0 ≤ f i ∧ f i < b) ∧
      b^(s/2) ∣ r + ∑ i ∈ range (s/2), ((s:ℤ)-(s/2:ℕ)+i+1)*f i*b^(s/2-1-i)) →
    ∃ (h : ℕ) (d e : ℕ → ℤ), (∃ i < h, d i ≠ e i) ∧
      ∀ f : ℕ → ℤ, f = d ∨ f = e →
        (∀ i < h, 0 ≤ f i ∧ f i < b) ∧
        let V := b^h*r - ∑ i ∈ range h, ((s:ℤ)+i+1)*f i*b^(h-1-i)
        0 ≤ V ∧ V ≤ (s:ℤ)+h+1

/-- For sufficiently late supported unit layers the restricted window has multiplicity at least two. -/
def H2 : Prop :=
  ∀ b : ℤ, 1 < b → ∃ A : ℕ, ∀ s : ℕ, A ≤ s →
    (∃ f : ℕ → ℤ, (∀ i < s/2, 0 ≤ f i ∧ f i < b) ∧
      b^(s/2) ∣ 1 + ∑ i ∈ range (s/2), ((s:ℤ)-(s/2:ℕ)+i+1)*f i*b^(s/2-1-i)) →
    ∃ (h : ℕ) (d e : ℕ → ℤ), (∃ i < h, d i ≠ e i) ∧
      ∀ f : ℕ → ℤ, f = d ∨ f = e →
        (∀ i < h, 0 ≤ f i ∧ f i < b) ∧
        (let V := b^h - ∑ i ∈ range h, ((s:ℤ)+i+1)*f i*b^(h-1-i)
         0 ≤ V ∧ b*V ≤ (b-1)*((s:ℤ)+h+1)) ∧
        ∀ j < h, (∃ g : ℕ → ℤ, (∀ i < (s+j)/2, 0 ≤ g i ∧ g i < b) ∧
          b^((s+j)/2) ∣ 1 + ∑ i ∈ range ((s+j)/2),
            (((s+j:ℕ):ℤ)-((s+j)/2:ℕ)+i+1)*g i*b^((s+j)/2-1-i)) →
          ∃ k : ℕ, j+k ≤ h ∧ b^(k+1) ≤ (b-1)*((s:ℤ)+j+k+1) ∧
            (j+k < h → f (j+k) < b-1)

lemma evaluation (b s : ℤ) (d v : ℕ → ℤ) (h : ℕ)
    (step : ∀ i < h, v (i+1) = b*v i - (s+i+1)*d i) :
    v h = b^h*v 0 - ∑ i ∈ range h, (s+i+1)*d i*b^(h-1-i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [step h (by omega), ih (fun i a => step i (by omega)), sum_range_succ]
    have shift : (∑ i ∈ range h, (s+i+1)*d i*b^(h+1-1-i)) =
        (∑ i ∈ range h, (s+i+1)*d i*b^(h-1-i))*b := by
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro i hi
      have hh := mem_range.mp hi
      rw [show h+1-1-i = h-1-i+1 by omega, pow_succ, ← mul_assoc]
    rw [shift, pow_succ, show h+1-1-h = 0 by omega, pow_zero]
    ring

lemma realize (b s r : ℤ) (d : ℕ → ℤ) (h : ℕ) :
    ∃ v : ℕ → ℤ, v 0 = r ∧
      (∀ i < h, v (i+1) = b*v i - (s+i+1)*d i) ∧
      v h = b^h*r - ∑ i ∈ range h, (s+i+1)*d i*b^(h-1-i) := by
  let v : ℕ → ℤ := Nat.rec r (fun i t => b*t - (s+i+1)*d i)
  exact ⟨v, rfl, fun _ _ => rfl, evaluation b s d v h (fun _ _ => rfl)⟩

lemma envelope (b s : ℤ) (hb : 1 < b) (hs : 0 ≤ s)
    (d v : ℕ → ℤ) (h : ℕ)
    (digits : ∀ i < h, 0 ≤ d i ∧ d i < b)
    (step : ∀ i < h, v (i+1) = b*v i - (s+i+1)*d i)
    (last : 0 ≤ v h ∧ v h ≤ s+h+1) :
    ∀ j ≤ h, 0 ≤ v j ∧ v j ≤ s+j+1 := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact last
  | of_succ j hj ih =>
    have h := step j hj
    have h0 := digits j hj
    have hs' : 0 ≤ s+j+1 := by omega
    constructor
    · by_contra! hneg
      nlinarith only [ih.1, h, mul_nonneg hs' h0.1, mul_neg_of_pos_of_neg (show 0 < b by omega) hneg]
    · by_contra! hbig
      have vbig : s+j+2 ≤ v j := by omega
      have hd : d j ≤ b-1 := by omega
      have bound := ih.2
      push_cast at bound
      nlinarith only [h, hb, bound, mul_le_mul_of_nonneg_left vbig (show 0 ≤ b by omega),
        mul_le_mul_of_nonneg_left hd hs']

lemma noCarry (b s : ℤ) (hb : 1 < b) (hs : 0 ≤ s)
    (d v : ℕ → ℤ) (h : ℕ)
    (digits : ∀ i < h, 0 ≤ d i ∧ d i < b)
    (step : ∀ i < h, v (i+1) = b*v i - (s+i+1)*d i)
    (last : 0 ≤ v h ∧ v h ≤ s+h ∧ b*v h ≤ (b-1)*(s+h+1))
    (P : ℕ → Prop)
    (runs : ∀ j < h, P j → ∃ k : ℕ, j+k ≤ h ∧ b^(k+1) ≤ (b-1)*(s+j+k+1) ∧
      (j+k < h → d (j+k) < b-1)) :
    ∀ j ≤ h, P j → 0 ≤ v j ∧ v j ≤ s+j := by
  have cap := envelope b s hb hs d v h digits step (by omega)
  let D := fun j : ℕ => (b-1)*(s+j+1-v j)+1
  have hb' : 0 ≤ b-1 := by omega
  have low (i : ℕ) (hi : i ≤ h) : 1 ≤ D i := by
    have a := (cap i hi).2
    exact le_add_of_nonneg_left (mul_nonneg hb' (by omega))
  have trans (i : ℕ) (hi : i < h) :
      D (i+1) = b*D i - (b-1)*(s+i+1)*(b-1-d i) := by
    dsimp [D]
    rw [step i hi]
    ring
  intro j hj pj
  refine ⟨(cap j hj).1, ?_⟩
  by_contra! bad
  have top := (cap j hj).2
  have jh : j < h := by
    by_contra! h'
    have eq : j = h := by omega
    subst j
    omega
  have bound (k : ℕ) (hk : j+k ≤ h) : D (j+k) ≤ b^k := by
    induction k with
    | zero =>
      dsimp [D]
      rw [show s+j+1-v j = 0 by omega]
      simp
    | succ k ih =>
      have t : j+k < h := by omega
      have a := (digits _ t).2
      rw [show j+k.succ = j+k+1 by omega, trans _ t, pow_succ']
      exact (sub_le_self _ (mul_nonneg (mul_nonneg hb' (by omega)) (by omega))).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by omega))
  obtain ⟨k, hk, hp, cut⟩ := runs j jh pj
  have next := mul_le_mul_of_nonneg_left (bound k hk) (show 0 ≤ b by omega)
  rw [← pow_succ'] at next
  have key := next.trans hp
  rcases hk.eq_or_lt with he|hl
  · have a : b*D h ≤ (b-1)*(s+h+1) := by
      rw [← he, Nat.cast_add, ← add_assoc s]
      exact key
    dsimp [D] at a
    nlinarith only [a, hb, mul_le_mul_of_nonneg_left last.2.2 hb']
  · have a := low (j+k+1) hl
    rw [trans _ hl, Nat.cast_add] at a
    have u := cut hl
    have t : 1 ≤ b-1-d (j+k) := by omega
    have g : 0 ≤ (b-1)*(s+(j:ℤ)+k+1) := mul_nonneg hb' (by omega)
    nlinarith only [a, key, mul_le_mul_of_nonneg_left t g]

lemma comparison (b m x y t d e : ℤ)
    (hx : 0 < x ∧ x < m) (hy : 0 ≤ y ∧ y < x+m)
    (sx : x = b*t - m*d) (sy : y = b*t - m*e) :
    d = e ∧ y = x := by
  have hm : 0 ≤ m := by omega
  have de : d = e := by
    rcases lt_trichotomy d e with h|h|h
    · have h' : d+1 ≤ e := by omega
      nlinarith only [sx, sy, hx.2, hy.1, mul_le_mul_of_nonneg_left h' hm]
    · exact h
    · have h' : e+1 ≤ d := by omega
      nlinarith only [sx, sy, hy.2, mul_le_mul_of_nonneg_left h' hm]
  exact ⟨de, by rw [sx, sy, de]⟩

lemma uniquePath (b : ℤ) (x q : ℕ → ℤ) (n s h : ℕ)
    (pos : ∀ i ≥ n, 0 < x i ∧ x i < i)
    (step : ∀ i ≥ n, x (i+1) = b*x i - ((i:ℤ)+1)*q i)
    (ns : n ≤ s) (d v : ℕ → ℤ) (start : v 0 = x s)
    (diff : ∀ i < h, v (i+1) = b*v i - ((s:ℤ)+i+1)*d i)
    (cap : ∀ i ≤ h, 0 ≤ v i ∧ v i < x (s+i)+((s:ℤ)+i)) :
    v h = x (s+h) ∧ ∀ i < h, d i = q (s+i) := by
  induction h with
  | zero => exact ⟨start, by omega⟩
  | succ h ih =>
    obtain ⟨u, w⟩ := ih (fun i a => diff i (by omega)) (fun i a => cap i (by omega))
    have hx := pos (s+h+1) (by omega)
    have hy := cap (h+1) (by omega)
    have sx := step (s+h) (by omega)
    have sy := diff h (by omega)
    rw [u] at sy
    rw [← Nat.add_assoc] at hy
    push_cast at hx hy sx
    rw [← add_assoc (s:ℤ)] at hy
    obtain ⟨a,c⟩ := comparison _ _ _ _ _ _ _ hx hy sx sy
    refine ⟨c, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|t
    · exact a.symm
    · exact w i t

lemma actualDigits (b : ℤ) (hb : 1 < b) (x q : ℕ → ℤ) (n : ℕ)
    (pos : ∀ i ≥ n, 0 < x i ∧ x i < i)
    (step : ∀ i ≥ n, x (i+1) = b*x i - ((i:ℤ)+1)*q i) :
    ∀ i ≥ n, 0 ≤ q i ∧ q i < b := by
  intro i hi
  have p := pos i hi
  have p' := pos (i+1) (by omega)
  push_cast at p'
  have hm : 0 ≤ (i:ℤ)+1 := by omega
  have hb' : 0 ≤ b := by omega
  have st := step i hi
  constructor
  · by_contra! h
    have a : q i ≤ -1 := by omega
    nlinarith only [p'.2, st, mul_nonneg hb' p.1.le, mul_le_mul_of_nonneg_left a hm]
  · by_contra! h
    have a : x i ≤ (i:ℤ)+1 := by omega
    nlinarith only [p'.1, st, mul_le_mul_of_nonneg_left h hm, mul_le_mul_of_nonneg_left a hb']

lemma reverseWindow (b : ℤ) (hb : 1 < b) (x q : ℕ → ℤ) (n s : ℕ)
    (pos : ∀ i ≥ n, 0 < x i ∧ x i < i)
    (step : ∀ i ≥ n, x (i+1) = b*x i - ((i:ℤ)+1)*q i)
    (large : 2*n ≤ s) :
    ∃ f : ℕ → ℤ, (∀ i < s/2, 0 ≤ f i ∧ f i < b) ∧
      b^(s/2) ∣ x s + ∑ i ∈ range (s/2), ((s:ℤ)-(s/2:ℕ)+i+1)*f i*b^(s/2-1-i) := by
  let m := s-s/2
  have nm : n ≤ m := by dsimp [m]; omega
  have ms : m+s/2 = s := by dsimp [m]; omega
  have cm : (m:ℤ) = (s:ℤ)-(s/2:ℕ) := by omega
  refine ⟨fun i => q (m+i), fun i _ => actualDigits b hb x q n pos step (m+i) (by omega), x m, ?_⟩
  have h := evaluation b m (fun i => q (m+i)) (fun i => x (m+i)) (s/2) (by
    intro i hi
    rw [← Nat.add_assoc, step _ (by omega), Nat.cast_add])
  rw [Nat.add_zero, ms, cm] at h
  linear_combination h

lemma hitOne (h1 : H1) (b : ℤ) (hb : 1 < b) (x q : ℕ → ℤ) (n A : ℕ)
    (pos : ∀ i ≥ n, 0 < x i ∧ x i < i)
    (step : ∀ i ≥ n, x (i+1) = b*x i - ((i:ℤ)+1)*q i) :
    ∃ t : ℕ, A ≤ t ∧ x t = 1 := by
  obtain ⟨s, hs, cover⟩ := h1 b hb (2*n + A)
  have ns : n ≤ s := by omega
  have history := reverseWindow b hb x q n s pos step (by omega)
  by_contra! no
  have large : 1 < x s := by
    have := no s (by omega)
    have := (pos s ns).1
    omega
  obtain ⟨h, d, e, ⟨i, hi, ne⟩, windows⟩ :=
    cover (x s) large (pos s ns).2 history
  have same (f : ℕ → ℤ) (hf : f = d ∨ f = e) : f i = q (s+i) := by
    obtain ⟨dig, last⟩ := windows f hf
    obtain ⟨v, start, diff, eq⟩ := realize b s (x s) f h
    have cap := envelope b s hb (by omega) f v h dig diff (by rw [eq]; exact last)
    refine (uniquePath b x q n s h pos step ns f v start diff ?_).2 i hi
    intro j hj
    have u := cap j hj
    have p := (pos (s+j) (by omega)).1
    have t := no (s+j) (by omega)
    omega
  exact ne ((same d (.inl rfl)).trans (same e (.inr rfl)).symm)

lemma impossiblePath (h1 : H1) (h2 : H2) (b : ℤ) (hb : 1 < b)
    (x q : ℕ → ℤ) (n : ℕ)
    (pos : ∀ i ≥ n, 0 < x i ∧ x i < i)
    (step : ∀ i ≥ n, x (i+1) = b*x i - ((i:ℤ)+1)*q i) : False := by
  obtain ⟨A, hit⟩ := h2 b hb
  obtain ⟨s, hs, one⟩ := hitOne h1 b hb x q n (2*n+A) pos step
  have history := reverseWindow b hb x q n s pos step (by omega)
  rw [one] at history
  obtain ⟨h, d, e, ⟨i, hi, ne⟩, windows⟩ := hit s (by omega) history
  have same (f : ℕ → ℤ) (hf : f = d ∨ f = e) : f i = q (s+i) := by
    obtain ⟨dig, target, runs⟩ := windows f hf
    obtain ⟨v, start, diff, eq⟩ := realize b s (x s) f h
    have last : 0 ≤ v h ∧ b*v h ≤ (b-1)*((s:ℤ)+h+1) := by
      rw [eq, one, mul_one]
      exact target
    have small : v h ≤ (s:ℤ)+h := by
      by_contra! hv
      have a : (s:ℤ)+h+1 ≤ v h := by omega
      nlinarith only [last.2, mul_le_mul_of_nonneg_left a (show 0 ≤ b by omega),
        show 0 < (s:ℤ)+h+1 by omega]
    have strong := noCarry b s hb (by omega) f v h dig diff ⟨last.1, small, last.2⟩
      (fun j => x (s+j) = 1) (by
        intro j hj ej
        have past := reverseWindow b hb x q n (s+j) pos step (by omega)
        rw [ej] at past
        exact runs j hj past)
    refine (uniquePath b x q n s h pos step (by omega) f v start diff ?_).2 i hi
    intro j hj
    have p := (pos (s+j) (by omega)).1
    by_cases unit : x (s+j) = 1
    · have u := strong j hj unit
      omega
    · have u := envelope b s hb (by omega) f v h dig diff (by omega) j hj
      omega
  exact ne ((same d (.inl rfl)).trans (same e (.inr rfl)).symm)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330411.main := by
  intro h1 h2 b n hb hn z0
  suffices zero : ∃ k, z b n z0 k = 0 by
    obtain ⟨k, hk⟩ := zero
    refine ⟨k, ?_⟩
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hk
    | succ i hi ih => rw [z, ih, mul_zero, Int.zero_emod]
  by_contra! nz
  let x := fun m : ℕ => z b n z0 (m-n)
  let q := fun m : ℕ => ((b:ℤ)*x m)/((m:ℤ)+1)
  apply impossiblePath h1 h2 b (by omega) x q (n+1)
  · intro i hi
    have neq : x i ≠ 0 := nz _
    have eq : x i = ((b:ℤ)*z b n z0 (i-n-1)) % (i:ℤ) := by
      unfold x
      conv => lhs; arg 4; rw [show i-n = i-n-1+1 by omega]
      rw [z, show i-n-1+1+n = i by omega]
    have hi' : 0 < (i:ℤ) := by omega
    rw [eq] at neq ⊢
    exact ⟨lt_of_le_of_ne (Int.emod_nonneg _ hi'.ne') (Ne.symm neq), Int.emod_lt_of_pos _ hi'⟩
  · intro i hi
    dsimp only [q, x]
    rw [show i+1-n = i-n+1 by omega, z, show i-n+1+n = i+1 by omega,
      Nat.cast_add, Nat.cast_one, Int.emod_def]

end OMA.R_oeis_a330411_R2
