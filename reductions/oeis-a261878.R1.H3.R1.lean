import OMAReductions.R_oeis_a261878_R1

-- Credit: @KoukiHama
/-!
# A finite test for each pair of harmonic intervals

For a putative equality, let L and R be the two lengths and D = R - L.
Clearing denominators modulo the stride a proves a ∣ D. Comparison at
the facing endpoints and strict Bernoulli give L m (w-v) < v D, so in
particular D is positive. Rescaling gives the grid t = b D / a < D.

At each grid point the ratio of the two sums strictly increases with the
exponent. Thus only the index counting the strict pre-crossing inequalities
can be a tie. H1 (ordinary consecutive denominators) and H2 (the nonzero
grid) ask for a strict crossing there. All four endpoints remain unbounded.
-/

namespace OMA.R_oeis_a261878_R1_H3_R1
open OMA.S_oeis_a261878 Finset

private lemma pos_term {a b i : ℕ} (h : b < a) (hi : 1 ≤ i) :
    b < a*i := h.trans_le (Nat.le_mul_of_pos_right a hi)

private lemma residue {a b i : ℕ} (h : b < a) (hi : 1 ≤ i) :
    a*i-b ≡ a-b [MOD a] := by
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
  rw [Nat.sub_add_cancel (pos_term h hi).le, Nat.sub_add_cancel h.le]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a i)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl a)).symm

-- Represent each rational partial sum as n/d, retaining a unit denominator
-- modulo a. No reduction to lowest terms or modular cast from ℚ is needed.
private lemma clear_block {a b : ℕ} (h : b < a) (cop : Nat.Coprime a b)
    (m : ℕ) (T : Finset ℕ) (pos : ∀ i ∈ T, 1 ≤ i) :
    ∃ d n : ℕ, 0 < d ∧ Nat.Coprime a d ∧
      (d : ℚ) * (∑ i ∈ T, (1 : ℚ) / ((a : ℚ) * i - b) ^ m) = n ∧
      n * (a-b)^m ≡ d * T.card [MOD a] := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, 0, by decide, by simp, by simp, by simp; exact Nat.ModEq.refl 0⟩
  | @insert i T hi ih =>
    obtain ⟨d, n, dp, cd, eq, modn⟩ := ih (fun j hj => pos j (mem_insert_of_mem hj))
    have ip := pos i (mem_insert_self i T)
    have pi' := pos_term h ip
    have cr := residue h ip
    have ci : Nat.Coprime a (a*i-b) := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, cr.gcd_eq]
      exact ((Nat.coprime_self_sub_right h.le).mpr cop).symm
    let e := (a*i-b)^m
    have ep : 0 < e := pow_pos (Nat.sub_pos_of_lt pi') _
    refine ⟨d * e, d + n * e, Nat.mul_pos dp ep, cd.mul_right (ci.pow_right _), ?_, ?_⟩
    · have cast : (e : ℚ) = ((a : ℚ) * i - b) ^ m := by
        simp only [e, Nat.cast_pow, Nat.cast_sub pi'.le, Nat.cast_mul]
      have ne : (e : ℚ) ≠ 0 := by exact_mod_cast ep.ne'
      rw [Finset.sum_insert hi, ← cast, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
        mul_add, mul_assoc, mul_one_div_cancel ne, mul_one]
      rw [mul_comm (d : ℚ) (e : ℚ), mul_assoc, eq, mul_comm (e : ℚ)]
    · rw [card_insert_of_notMem hi]
      calc
        (d + n * e) * (a-b)^m = d * (a-b)^m + (n * (a-b)^m) * e := by ring
        _ ≡ d * e + (d * T.card) * e [MOD a] :=
          ((cr.pow m).symm.mul_left d).add (modn.mul_right e)
        _ = d * e * (T.card + 1) := by ring

private lemma count_mod {a b m u v w z : ℕ} (h : b < a) (cop : Nat.Coprime a b)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (eq : S a b m u v = S a b m w z) :
    v+1-u ≡ z+1-w [MOD a] := by
  obtain ⟨d, n, _, cd, en, hn⟩ :=
    clear_block h cop m (Icc u v) (fun i hi => hu.trans (mem_Icc.mp hi).1)
  obtain ⟨e, k, _, ce, ek, hk⟩ :=
    clear_block h cop m (Icc w z) (fun i hi => hw.trans (mem_Icc.mp hi).1)
  rw [Nat.card_Icc] at hn hk
  have cross : n * e = k * d := by
    have q : (n : ℚ) * e = (k : ℚ) * d := by
      change (d : ℚ) * S a b m u v = n at en
      change (e : ℚ) * S a b m w z = k at ek
      rw [← en, ← ek, eq]
      ring
    exact_mod_cast q
  apply Nat.ModEq.cancel_left_of_coprime (cd.mul_right ce)
  calc
    d * e * (v+1-u) = d * (v+1-u) * e := by ring
    _ ≡ n * (a-b)^m * e [MOD a] := hn.symm.mul_right e
    _ = k * (a-b)^m * d := by linear_combination (a-b)^m * cross
    _ ≡ e * (z+1-w) * d [MOD a] := hk.mul_right d
    _ = d * e * (z+1-w) := by ring

private lemma posQ {a b i : ℕ} (h : b < a) (hi : 1 ≤ i) :
    0 < (a : ℚ) * i - b := sub_pos.mpr (by exact_mod_cast pos_term h hi)

private lemma strict_bernoulli {t : ℚ} (ht : 0 < t) {m : ℕ} (hm : 2 ≤ m) :
    1 + (m : ℚ)*t < (1+t)^m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2+n = n+1+1 by omega, pow_succ]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith : -2 ≤ t) (n+1)) (by linarith))
  push_cast
  nlinarith [show 0 < ((n : ℚ)+1)*t^2 by positivity]

-- Comparing the smallest left summand to the largest right summand gives
-- a strict linear cutoff for m. The offset is eliminated using b ≥ 0.
private lemma size_cut {a b m u v w z : ℕ} (h : b < a) (hm : 2 ≤ m)
    (hu : 1 ≤ u) (uv : u ≤ v) (vw : v < w) (_wz : w ≤ z)
    (eq : S a b m u v = S a b m w z) :
    v+1-u < z+1-w ∧ (v+1-u)*m*(w-v) < v*(z+1-w-(v+1-u)) := by
  let D := fun i : ℕ => (a : ℚ) * i - b
  let L := v+1-u
  let R := z+1-w
  have lp : 0 < L := by unfold L; omega
  have vp : 0 < v := by omega
  have V : 0 < D v := posQ h vp
  have W : 0 < D w := posQ h (by omega)
  have mono (i j : ℕ) (l : i ≤ j) : D i ≤ D j :=
    sub_le_sub (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by positivity)) le_rfl
  have lower : (L : ℚ) / (D v)^m ≤ S a b m u v := by
    have sum := card_nsmul_le_sum (Icc u v) (fun i => 1 / D i ^ m) (1 / D v ^ m)
      (fun i hi => one_div_le_one_div_of_le (pow_pos (posQ h (hu.trans (mem_Icc.mp hi).1)) m)
        (pow_le_pow_left₀ (posQ h (hu.trans (mem_Icc.mp hi).1)).le
          (mono i v (mem_Icc.mp hi).2) m))
    rw [Nat.card_Icc, nsmul_eq_mul, mul_one_div] at sum
    exact sum
  have upper : S a b m w z ≤ (R : ℚ) / (D w)^m := by
    have sum := sum_le_card_nsmul (Icc w z) (fun i => 1 / D i ^ m) (1 / D w ^ m)
      (fun i hi => one_div_le_one_div_of_le (pow_pos W m)
        (pow_le_pow_left₀ W.le (mono w i (mem_Icc.mp hi).1) m))
    rw [Nat.card_Icc, nsmul_eq_mul, mul_one_div] at sum
    exact sum
  have prod := (div_le_div_iff₀ (pow_pos V m) (pow_pos W m)).mp (lower.trans (eq.le.trans upper))
  have large : (L : ℚ) * (D w / D v)^m ≤ R := by
    rw [div_pow, ← mul_div_assoc]
    exact (div_le_iff₀ (pow_pos V m)).mpr prod
  have vpq : 0 < (v : ℚ) := by positivity
  let t := (w - (v : ℚ)) / v
  have delta : (v : ℚ) < w := by exact_mod_cast vw
  have tp : 0 < t := div_pos (by linarith) vpq
  have cmp : 1 + t ≤ D w / D v := by
    rw [show 1 + t = (w : ℚ)/v by unfold t; field_simp; ring]
    apply (div_le_div_iff₀ vpq V).mpr
    dsimp only [D]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℚ) b) (sub_nonneg.mpr delta.le)]
  have ls : 0 < (L : ℚ) := by positivity
  have mass : (L : ℚ)*(1+(m : ℚ)*t) < R := by
    apply lt_of_lt_of_le _ large
    exact mul_lt_mul_of_pos_left ((strict_bernoulli tp hm).trans_le
      (pow_le_pow_left₀ (by linarith) cmp m)) ls
  have lt : L < R := by
    have hlt : (L : ℚ) < R := by nlinarith [show 0 < (L : ℚ)*m*t by positivity]
    exact_mod_cast hlt
  refine ⟨lt, ?_⟩
  change L*m*(w-v) < v*(R-L)
  have key : (L : ℚ)*m*((w : ℚ)-v) < v*((R : ℚ)-L) := by
    dsimp only [t] at mass
    field_simp at mass
    linarith
  exact_mod_cast (show (L : ℚ) * m * ((w-v : ℕ) : ℚ) < (v : ℚ) * ((R-L : ℕ) : ℚ) by
    rw [Nat.cast_sub vw.le, Nat.cast_sub lt.le]; exact key)

-- The ratio of the left mass to the right mass is strictly increasing
-- in the exponent, including exponents zero and one in the search.
private lemma crosses_once {a b u v w z k m : ℕ} (h : b < a) (hu : 1 ≤ u)
    (uv : u ≤ v) (vw : v < w) (wz : w ≤ z) (lt : k < m)
    (hle : S a b k w z ≤ S a b k u v) : S a b m w z < S a b m u v := by
  let D := fun i : ℕ => (a : ℚ)*i-b
  have V : 0 < D v := posQ h (hu.trans uv)
  have W : 0 < D w := posQ h (by omega)
  have mono (i j : ℕ) (l : i ≤ j) : D i ≤ D j :=
    sub_le_sub (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by positivity)) le_rfl
  have gap : D v < D w := by
    have ap : 0 < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
    have d : (v : ℚ) < w := by exact_mod_cast vw
    dsimp only [D]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left d ap) _
  have right : 0 < S a b k w z := by
    apply Finset.sum_pos
    · intro i hi
      exact one_div_pos.mpr (pow_pos (posQ h (show 1 ≤ i from
        (show 1 ≤ w by omega).trans (mem_Icc.mp hi).1)) _)
    · exact ⟨w, mem_Icc.mpr ⟨le_rfl, wz⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le lt.le
  have pn : 0 < n := by omega
  subst m
  have frac (x y : ℚ) : 1 / (x*y) = 1/x/y := by simp [div_eq_mul_inv, mul_comm]
  calc
    S a b (k+n) w z ≤ S a b k w z / D w ^ n := by
      unfold S
      rw [Finset.sum_div]
      apply sum_le_sum
      intro i hi
      have ip := W.trans_le (mono w i (mem_Icc.mp hi).1)
      change 1 / D i ^ (k+n) ≤ 1 / D i ^ k / D w ^ n
      rw [pow_add, frac]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos W n)
        (pow_le_pow_left₀ W.le (mono w i (mem_Icc.mp hi).1) _)
    _ < S a b k w z / D v ^ n :=
      div_lt_div_of_pos_left right (pow_pos V n) (pow_lt_pow_left₀ gap V.le pn.ne')
    _ ≤ S a b k u v / D v ^ n := div_le_div_of_nonneg_right hle (pow_pos V n).le
    _ ≤ S a b (k+n) u v := by
      unfold S
      rw [Finset.sum_div]
      apply sum_le_sum
      intro i hi
      have ip : 0 < D i := posQ h (hu.trans (mem_Icc.mp hi).1)
      change 1 / D i ^ k / D v ^ n ≤ 1 / D i ^ (k+n)
      rw [pow_add, frac]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos ip n)
        (pow_le_pow_left₀ ip.le (mono i v (mem_Icc.mp hi).2) _)

private lemma crossing_index {a b u v w z m N : ℕ} (h : b < a) (hu : 1 ≤ u)
    (uv : u ≤ v) (vw : v < w) (wz : w ≤ z) (small : m < N)
    (eq : S a b m u v = S a b m w z) :
    ((range N).filter (fun j => S a b j u v < S a b j w z)).card = m := by
  suffices (range N).filter (fun j => S a b j u v < S a b j w z) = range m by
    rw [this, card_range]
  ext j
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, lt⟩
    rcases lt_trichotomy j m with jm | rfl | mj
    · exact jm
    · exact False.elim (lt.ne eq)
    · exact False.elim ((crosses_once h hu uv vw wz mj eq.ge).not_ge lt.le)
  · intro jm
    refine ⟨jm.trans small, ?_⟩
    by_contra! le
    exact (crosses_once h hu uv vw wz jm le).ne eq.symm

private lemma scale_eq {a b m u v w z : ℕ} (c : ℕ) (eq : S a b m u v = S a b m w z) :
    S (c*a) (c*b) m u v = S (c*a) (c*b) m w z := by
  have scale (l r) : S (c*a) (c*b) m l r = S a b m l r / (c : ℚ)^m := by
    unfold S
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, ← mul_sub, mul_pow]
    simp [div_eq_mul_inv, mul_comm]
  rw [scale, scale, eq]

private lemma cutoff_index {l g v d m : ℕ} (lp : 0 < l) (gp : 0 < g)
    (bound : l*m*g < v*d) : m < (v*d-1)/(l*g)+1 := by
  apply Nat.lt_succ_of_le
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos lp gp)]
  rw [← mul_assoc, mul_comm m l]
  omega

/-- Ordinary reciprocal powers. For fixed endpoints this uses one crossing index. -/
def H1 : Prop :=
  ∀ u v w z : ℕ, 1 ≤ u → u ≤ v → v < w → w ≤ z → v+1-u < z+1-w →
    let L := v+1-u
    let D := z+1-w-L
    let N := (v*D-1)/(L*(w-v))+1
    let k := ((range N).filter (fun j => S 1 0 j u v < S 1 0 j w z)).card
    2 ≤ k → k < N → S 1 0 k w z < S 1 0 k u v

/-- Shifted denominators. There is at most one crossing to check per nonzero grid point. -/
def H2 : Prop :=
  ∀ u v w z : ℕ, 1 ≤ u → u ≤ v → v < w → w ≤ z → v+1-u < z+1-w →
    let L := v+1-u
    let D := z+1-w-L
    let N := (v*D-1)/(L*(w-v))+1
    ∀ t : ℕ, 0 < t → t < D →
      let k := ((range N).filter (fun j => S D t j u v < S D t j w z)).card
      2 ≤ k → k < N → S D t k w z < S D t k u v

theorem main : H1 → H2 → OMA.R_oeis_a261878_R1.H3 := by
  intro ordinary shifted a b m h hm cop u v w z hu uv vw wz eq
  let L := v+1-u
  let D := z+1-w-L
  let N := (v*D-1)/(L*(w-v))+1
  obtain ⟨lt, size⟩ := size_cut h hm hu uv vw wz eq
  have mN : m < N := cutoff_index (l := L) (g := w-v) (v := v) (d := D)
    (by dsimp [L]; omega) (by omega) size
  have dp : 0 < D := Nat.sub_pos_of_lt lt
  by_cases hb : b = 0
  · subst b
    have ha : a = 1 := by simpa using cop
    subst a
    have idx := crossing_index h hu uv vw wz mN eq
    have test := ordinary u v w z hu uv vw wz lt
    change let k := ((range N).filter (fun j => S 1 0 j u v < S 1 0 j w z)).card
           2 ≤ k → k < N → S 1 0 k w z < S 1 0 k u v at test
    rw [idx] at test
    exact (test hm mN).ne eq.symm
  · have div : a ∣ D :=
      (Nat.modEq_iff_dvd' lt.le).mp (count_mod h cop hu (by omega) eq)
    let c := D/a
    have ca : c*a = D := Nat.div_mul_cancel div
    have cp : 0 < c := by
      apply Nat.pos_of_ne_zero
      intro cz
      rw [cz, zero_mul] at ca
      exact dp.ne ca
    have tp : 0 < c*b := Nat.mul_pos cp (Nat.pos_of_ne_zero hb)
    have low : c*b < D := (Nat.mul_lt_mul_of_pos_left h cp).trans_eq ca
    have scaled := scale_eq c eq
    rw [ca] at scaled
    have idx := crossing_index low hu uv vw wz mN scaled
    have test := shifted u v w z hu uv vw wz lt (c*b) tp low
    change let k := ((range N).filter (fun j => S D (c*b) j u v < S D (c*b) j w z)).card
           2 ≤ k → k < N → S D (c*b) k w z < S D (c*b) k u v at test
    rw [idx] at test
    exact (test hm mN).ne scaled.symm

end OMA.R_oeis_a261878_R1_H3_R1
