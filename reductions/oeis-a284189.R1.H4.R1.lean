import OMAReductions.R_oeis_a284189_R1

-- Reduction oeis-a284189.R1.H4.R1 of step oeis-a284189.R1.H4
-- Credit: @HoganV

/-!
# A284189: attacking a diagonal by two projections

Source: https://oeis.org/A284189, Conjecture 2, diagonal clause.
Shift the coordinates to x = row+k, y = column+n, so that the diagonal
through (n,k) has x = y. Each earlier p-cell can attack at max(x,y).
There is also an attack at (x+y)/2 when x > y and the sum is even.

The first input bounds the size of an entry with no earlier p-blocker,
as in the cofactor sieve for the row and column proofs (PR 302471).
The second concerns only collisions of the two projections, even when
the diagonal does contain a multiple of p. It allows two thirds of the
midpoint projections to count extra, up to a bounded error.

The packing argument uses harmonic weights. For any nonattacking set off
the diagonal, the weighted mass of the maxima plus two thirds of the
weighted mass of the midpoints is at most 97 percent of the harmonic
budget. The proof charges five injective coordinates: x, y, the positive
and negative differences, and the halved positive even differences.
Summation over initial segments turns this into a density obstruction.
-/

namespace OMA.R_oeis_a284189_R1_H4_R1

open Finset hiding val
open OMA.S_oeis_a284189

/-- A quantitative small-value bound only at unblocked cells. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ L : ℕ, ∀ m ≥ L, ∀ t : ℕ,
    (pos t).1 + (pos t).2 ≤ 2*m →
    (∀ i < t, onLine (pos i) (pos t) → ¬ p ∣ val i) →
    val t < (m/256)^2

/-- One repeated projection per three midpoints, up to bounded error.
The window M can be larger than the projection cutoff m. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ p : ℕ, p.Prime → ∃ C : ℕ,
    ∀ M : ℕ, let x := fun i => (pos i).1 + k
             let y := fun i => (pos i).2 + n
             let S := (range ((2*M)^2)).filter fun i => x i + y i ≤ 2*M ∧ p ∣ val i
             let T := S.filter fun i => y i < x i ∧ (x i + y i) % 2 = 0
             let a := fun i => max (x i) (y i)
             let b := fun i => (x i + y i) / 2
             ∀ m ≤ M, let A := S.filter fun i => a i ≤ m
                      let B := T.filter fun i => b i ≤ m
                      3*(A.image a ∪ B.image b).card ≤ 3*A.card + 2*B.card + C

/-! Pointwise costs. The constants are chosen to give elementary
sum-of-squares certificates after clearing the denominators. -/

lemma charge {x y : ℝ} (hy : 0 < y) (h : y < x) :
    100/x + 400/(3*(x+y)) ≤ 18/x + 52/y + 34/(x-y) := by
  have hx := hy.trans h
  have hd := sub_pos.mpr h
  field_simp
  linarith only [mul_nonneg (show 0 ≤ 156*(x-y)+180*y by positivity)
    (sq_nonneg (x-2*y)),mul_nonneg hy.le (sq_nonneg (8*(x-y)-5*y)),
    mul_nonneg hy.le (sq_nonneg y)]

lemma above {x y : ℝ} (hy : 0 < y) (h : y < x) :
    100/x ≤ 18/x + 52/y + 4/(x-y) := by
  have hx := hy.trans h
  have hd := sub_pos.mpr h
  field_simp
  linarith only [sq_nonneg (4*x-5*y),sq_nonneg y]

lemma below {x y : ℝ} (hx : 0 < x) (h : x < y) :
    100/y ≤ 18/x + 52/y + 8/(y-x) := by
  have hy := hx.trans h
  have hd := sub_pos.mpr h
  field_simp
  linarith only [sq_nonneg (48*x-29*y),sq_nonneg y]

lemma toll {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (ne : x ≠ y) :
    300*(↑(max x y) : ℝ)⁻¹ +
      200*(if y < x ∧ (x+y)%2 = 0 then (↑((x+y)/2) : ℝ)⁻¹ else 0) ≤
    54*(x : ℝ)⁻¹ + 156*(y : ℝ)⁻¹ + 12*(↑(x-y) : ℝ)⁻¹ +
      24*(↑(y-x) : ℝ)⁻¹ +
      45*(↑(if (x-y)%2 = 0 then (x-y)/2 else 0) : ℝ)⁻¹ := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rcases lt_or_gt_of_ne ne with h | h
  · have b := below hx' (show (x : ℝ) < y by exact_mod_cast h)
    simp only [max_eq_right h.le,if_neg (by omega : ¬(y < x ∧ (x+y)%2 = 0)),
      Nat.sub_eq_zero_of_le h.le, Nat.cast_sub h.le]
    norm_num
    simp only [div_eq_mul_inv] at b
    linarith
  · rw [max_eq_left h.le,Nat.sub_eq_zero_of_le h.le,Nat.cast_sub h.le]
    have gt : (y : ℝ) < x := by exact_mod_cast h
    by_cases he : (x+y)%2 = 0
    · have b := charge hy' gt
      rw [if_pos ⟨h,he⟩,if_pos (by omega : (x-y)%2 = 0),
        Nat.cast_div (by omega : 2 ∣ x+y) (by norm_num),
        Nat.cast_div (by omega : 2 ∣ x-y) (by norm_num), Nat.cast_sub h.le]
      push_cast
      simp only [div_eq_mul_inv, mul_inv_rev,inv_inv,inv_zero] at b ⊢
      linarith
    · have b := above hy' gt
      rw [if_neg (by omega : ¬(y < x ∧ (x+y)%2 = 0)),if_neg (by omega : ¬(x-y)%2 = 0)]
      norm_num
      simp only [div_eq_mul_inv] at b
      linarith

/-! Reciprocal capacities. Zero denotes an unused coordinate. -/

lemma capacity (S : Finset ℕ) (f : ℕ → ℕ) (N : ℕ)
    (bd : ∀ i ∈ S, f i ≤ N)
    (inj : ∀ i ∈ S, ∀ j ∈ S, 0 < f i → f i = f j → i = j) :
    (∑ i ∈ S, (f i : ℝ)⁻¹) ≤ (harmonic N : ℝ) := by
  let U := S.filter fun i => 0 < f i
  have inj' : Set.InjOn f ↑U := fun i hi j hj =>
    inj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 (mem_filter.mp hi).2
  have sub : U.image f ⊆ Icc 1 N := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr ⟨(mem_filter.mp hi).2,bd i (mem_filter.mp hi).1⟩
  have eq : (∑ i ∈ U, (f i : ℝ)⁻¹) = ∑ i ∈ S, (f i : ℝ)⁻¹ := by
    apply sum_subset (filter_subset _ _)
    intro i hi out
    have : f i = 0 := Nat.eq_zero_of_not_pos fun h => out (mem_filter.mpr ⟨hi,h⟩)
    simp [this]
  rw [← eq,← sum_image (f := fun a : ℕ => (a : ℝ)⁻¹) inj']
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity

theorem packing (S : Finset ℕ) (x y : ℕ → ℕ) (N : ℕ)
    (posx : ∀ i ∈ S, 0 < x i) (posy : ∀ i ∈ S, 0 < y i)
    (off : ∀ i ∈ S, x i ≠ y i) (bd : ∀ i ∈ S, x i + y i ≤ N)
    (ix : Set.InjOn x ↑S) (iy : Set.InjOn y ↑S)
    (idiff : ∀ i ∈ S, ∀ j ∈ S, x i + y j = x j + y i → i = j) :
    300*(∑ i ∈ S, (↑(max (x i) (y i)) : ℝ)⁻¹) +
      200*(∑ i ∈ S.filter (fun i => y i < x i ∧ (x i+y i)%2 = 0),
        (↑((x i+y i)/2) : ℝ)⁻¹) ≤ 291*(harmonic N : ℝ) := by
  have cx := capacity S x N (fun i hi => by have := bd i hi; omega)
    (fun _ hi _ hj _ => ix hi hj)
  have cy := capacity S y N (fun i hi => by have := bd i hi; omega)
    (fun _ hi _ hj _ => iy hi hj)
  have ca := capacity S (fun i => x i-y i) N (by
    intro i hi; have := bd i hi; omega) (by
    intro i hi j hj hp he; apply idiff i hi j hj; omega)
  have cb := capacity S (fun i => y i-x i) N (by
    intro i hi; have := bd i hi; omega) (by
    intro i hi j hj hp he; apply idiff i hi j hj; omega)
  have cc := capacity S (fun i => if (x i-y i)%2 = 0 then (x i-y i)/2 else 0) N (by
    intro i hi; have := bd i hi; split <;> omega) (by
    intro i hi j hj hp he
    apply idiff i hi j hj
    split_ifs at hp he <;> omega)
  have total := sum_le_sum (s := S) fun i hi => toll (posx i hi) (posy i hi) (off i hi)
  simp only [sum_add_distrib,← mul_sum] at total
  rw [sum_filter]
  linarith only [total,cx,cy,ca,cb,cc]

/-! Summing prefix counts against the first differences of 1/m. -/

lemma telescope {a M : ℕ} (ha : a ≤ M) :
    (∑ m ∈ Icc a M, ((m : ℝ)⁻¹ - (↑(m+1) : ℝ)⁻¹)) ≤ (a : ℝ)⁻¹ := by
  have e := sum_Icc_sub ha (fun m => (m : ℝ)⁻¹)
  rw [sum_sub_distrib] at e ⊢
  linarith only [e,show 0 ≤ (↑(M+1) : ℝ)⁻¹ by positivity]

lemma accumulate (S : Finset ℕ) (f : ℕ → ℕ) (M : ℕ) (hf : ∀ i ∈ S, 1 ≤ f i) :
    (∑ m ∈ Icc 1 M, ((S.filter (fun i => f i ≤ m)).card : ℝ) *
      ((m : ℝ)⁻¹ - (↑(m+1) : ℝ)⁻¹)) ≤ ∑ i ∈ S, (f i : ℝ)⁻¹ := by
  simp only [← sum_boole, sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter]
  have e : (Icc 1 M).filter (fun m => f i ≤ m) = Icc (f i) M := by
    ext m
    simp only [mem_filter,mem_Icc]
    have := hf i hi
    omega
  rw [e]
  by_cases h : f i ≤ M
  · exact telescope h
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h),sum_empty]
    positivity

lemma integrate (S T : Finset ℕ) (a b : ℕ → ℕ) (M C : ℕ) (hM : 1 ≤ M)
    (ha : ∀ i ∈ S, 1 ≤ a i) (hb : ∀ i ∈ T, 1 ≤ b i)
    (h : ∀ m ≤ M, 297*m ≤ 300*(S.filter (fun i => a i ≤ m)).card +
        200*(T.filter (fun i => b i ≤ m)).card + C) :
    297*((harmonic M : ℝ)-1) ≤ 300*(∑ i ∈ S, (a i : ℝ)⁻¹) +
        200*(∑ i ∈ T, (b i : ℝ)⁻¹) + C := by
  let w := fun m : ℕ => (m : ℝ)⁻¹ - (↑(m+1) : ℝ)⁻¹
  have mass : (∑ m ∈ Icc 1 M, w m) ≤ 1 := by simpa [w] using telescope hM
  have total : (∑ m ∈ Icc 1 M, (m : ℝ) * w m) =
      (harmonic M : ℝ) - ∑ m ∈ Icc 1 M, w m := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,← sum_sub_distrib]
    apply sum_congr rfl
    intro m hm
    have hm' : 0 < m := (mem_Icc.mp hm).1
    simp only [w,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have bound : ∀ m ∈ Icc 1 M, 297*((m : ℝ) * w m) ≤
      300*(((S.filter (fun i => a i ≤ m)).card : ℝ) * w m) +
      200*(((T.filter (fun i => b i ≤ m)).card : ℝ) * w m) + C * w m := by
    intro m hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    have pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from lo)
    have hw : 0 ≤ w m := sub_nonneg.mpr (inv_anti₀ pos (by norm_cast; omega))
    have z : 297*(m : ℝ) ≤ 300*((S.filter (fun i => a i ≤ m)).card : ℝ) +
        200*((T.filter (fun i => b i ≤ m)).card : ℝ) + C := by exact_mod_cast h m hi
    linarith only [mul_le_mul_of_nonneg_right z hw]
  have z := sum_le_sum bound
  simp only [sum_add_distrib,← mul_sum] at z
  rw [total] at z
  have ca := accumulate S a M ha
  have cb := accumulate T b M hb
  have cc := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) C)
  dsimp [w] at z mass cc
  linarith only [z,ca,cb,cc,mass]

lemma big_window (C : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ 291*(harmonic (2*M) : ℝ) + C < 297*((harmonic M : ℝ)-1) := by
  obtain ⟨M,hm⟩ := exists_nat_gt (Real.exp ((C : ℝ) + 1000))
  have pm := (Real.exp_pos _).trans hm
  have pm' : 0 < M := by exact_mod_cast pm
  have gt := Real.log_le_log (Real.exp_pos _) hm.le
  rw [Real.log_exp] at gt
  have lower := (Real.log_le_log pm (show (M : ℝ) ≤ ↑(M+1) by norm_cast; omega)).trans
    (log_add_one_le_harmonic M)
  have upper := harmonic_le_one_add_log (2*M)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) pm.ne'] at upper
  exact ⟨M,pm',by linarith only [lower,upper,gt,Real.log_two_lt_d9,Nat.cast_nonneg (α := ℝ) C]⟩

/-! Basic properties of the array, adapted from my row proof in PR 302471. -/

lemma history (t : ℕ) (e : ℕ × ℕ × ℕ) :
    e ∈ st t ↔ ∃ i < t, e = ((pos i).1, (pos i).2, val i) := by
  induction t with
  | zero => simp [st]
  | succ t ih =>
    rw [st, List.mem_cons, ih]
    simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
    exact or_comm

lemma greedy (t : ℕ) : val t = sInf {m |
    0 < m ∧ ∀ i < t, val i ≠ m ∧
      (onLine (pos i) (pos t) → Nat.Coprime m (val i))} := by
  change next (st t) (pos t) = _
  unfold next
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hm, fresh, free⟩
    refine ⟨hm, fun i hi => ?_⟩
    have e := (history t _).mpr ⟨i,hi,rfl⟩
    exact ⟨fresh _ e,free _ e⟩
  · rintro ⟨hm,h⟩
    refine ⟨hm,?_,?_⟩ <;> intro e he <;> obtain ⟨i,hi,rfl⟩ := (history t e).mp he
    · exact (h i hi).1
    · exact (h i hi).2

lemma prime_legal {p t : ℕ} (hp : p.Prime) (h : ∀ i < t, 0 < val i ∧ val i < p) :
    0 < p ∧ ∀ i < t, val i ≠ p ∧
      (onLine (pos i) (pos t) → Nat.Coprime p (val i)) := by
  refine ⟨hp.pos, fun i hi => ⟨(h i hi).2.ne,fun _ => hp.coprime_iff_not_dvd.mpr ?_⟩⟩
  exact fun hd => (h i hi).2.not_ge (Nat.le_of_dvd (h i hi).1 hd)

lemma spec (t : ℕ) :
    0 < val t ∧ ∀ i < t, val i ≠ val t ∧
      (onLine (pos i) (pos t) → Nat.Coprime (val t) (val i)) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [greedy]
    apply Nat.sInf_mem (s := {m |
      0 < m ∧ ∀ i < t, val i ≠ m ∧
        (onLine (pos i) (pos t) → Nat.Coprime m (val i))})
    obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes ((range t).sup val + 1)
    refine ⟨p,prime_legal hp fun i hi => ⟨(ih i hi).1,?_⟩⟩
    exact lt_of_le_of_lt (le_sup (f := val) (mem_range.mpr hi)) large

lemma different {i j : ℕ} (lt : i < j) : val i ≠ val j := ((spec j).2 i lt).1

lemma distinct : Function.Injective val := by
  intro i j eq
  exact le_antisymm (le_of_not_gt fun h => different h eq.symm)
    (le_of_not_gt fun h => different h eq)

lemma nonattacking {p i j : ℕ} (hp : p.Prime) (hi : p ∣ val i) (hj : p ∣ val j)
    (line : onLine (pos i) (pos j)) : i = j := by
  have aux {u v : ℕ} (hu : p ∣ val u) (hv : p ∣ val v) (lt : u < v)
      (same : onLine (pos u) (pos v)) : False :=
    hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hv (((spec v).2 u lt).2 same)) hu
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (aux hi hj lt line).elim
  · exact eq
  · refine False.elim (aux hj hi gt ?_)
    unfold onLine at line ⊢
    omega

/-- An unused prime caps all earlier choices, including the composite ones. -/
lemma absent {p t : ℕ} (hp : p.Prime) (new : ∀ i < t, val i ≠ p) :
    ∀ i < t, val i < p := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    refine lt_of_le_of_ne ?_ (new i hi)
    rw [greedy]
    exact Nat.sInf_le (prime_legal hp fun j hj => ⟨(spec j).1,ih j hj (hj.trans hi)⟩)

lemma prime_index (t : ℕ) (hp : (val t).Prime) : t ≤ val t := by
  have h := absent (t := t) hp (fun _ hi => different hi)
  have := card_le_card_of_injOn (s := range t) (t := range (val t)) val
    (fun i hi => mem_range.mpr (h i (mem_range.mp hi))) distinct.injOn
  simpa only [card_range] using this

lemma first : val 0 = 1 := by
  apply le_antisymm _ (spec 0).1
  rw [greedy]
  apply Nat.sInf_le
  exact ⟨by decide,fun i hi => by omega⟩

lemma coordinates (t : ℕ) :
    1 ≤ (pos t).1 ∧ 1 ≤ (pos t).2 ∧
    2*t + 3*((pos t).1 + (pos t).2) = ((pos t).1 + (pos t).2)^2 + 2*(pos t).2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [pos,nextPos] at ih ⊢
    split
    · simp only
      have he : (pos t).1 - 1 + ((pos t).2 + 1) = (pos t).1 + (pos t).2 := by omega
      rw [he]
      omega
    · simp only
      have e : (pos t).1 = 1 := by omega
      rw [e] at ih
      exact ⟨by omega,by omega,by linarith [ih.2.2]⟩

lemma mono_weight : Monotone (fun i => (pos i).1 + (pos i).2) := by
  apply monotone_nat_of_le_succ
  intro t
  simp only [pos,nextPos]
  split <;> simp only <;> omega

lemma along {t u v : ℕ} (h : pos t = (u,v)) (d : ℕ) (hd : d < u) :
    pos (t+d) = (u-d,v+d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [← Nat.add_assoc,pos,ih (by omega),nextPos,if_pos (by simp; omega)]
    simp only [Prod.mk.injEq]
    omega

lemma covers (u v : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) : ∃ i, (pos i).1 = u ∧ (pos i).2 = v := by
  have first (w : ℕ) : ∃ t, pos t = (w+1,1) := by
    induction w with
    | zero => exact ⟨0,rfl⟩
    | succ w ih =>
      obtain ⟨t,h⟩ := ih
      have e := along h w (by omega)
      refine ⟨t+w+1,?_⟩
      rw [pos,e,nextPos]
      simp [Nat.add_comm]
  obtain ⟨t,h⟩ := first (u+v-2)
  have e := along h (v-1) (by omega)
  refine ⟨t+(v-1),?_⟩
  simp only [e]
  omega

lemma before {t N : ℕ} (h : ((pos t).1 + (pos t).2) ≤ N) : t < N^2 := by
  obtain ⟨hx,hy,e⟩ := coordinates t
  nlinarith [Nat.pow_le_pow_left h 2]

lemma late {t m : ℕ} (h : 2*m+3 ≤ ((pos t).1 + (pos t).2)) : m^2 ≤ t := by
  have e := (coordinates t).2.2
  nlinarith [Nat.mul_le_mul_left ((pos t).1 + (pos t).2) h, Nat.mul_le_mul_left m h]

lemma earlier {i t : ℕ} (hi : i < t)
    (same : (pos i).1 + (pos i).2 = (pos t).1 + (pos t).2) :
    (pos i).2 < (pos t).2 := by
  have a := (coordinates i).2.2
  rw [same] at a
  have b := (coordinates t).2.2
  omega

lemma small_factor {r t : ℕ} (lo : 2*r+3 ≤ (pos t).1 + (pos t).2)
    (low : val t < r^2) : (val t).minFac.Prime ∧ (val t).minFac < r := by
  have ti := late lo
  have ne : val t ≠ 1 := by
    intro eq
    have e := distinct (eq.trans first.symm)
    omega
  have composite : ¬(val t).Prime := fun h => low.not_ge (ti.trans (prime_index t h))
  exact ⟨Nat.minFac_prime ne,(Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.minFac_sq_le_self (spec t).1 composite).trans_lt low)⟩

/-- A shifted cell with an earlier attacker is hit by one of the two
projections, unless there is a p-cell on the diagonal itself. -/
lemma projects {n k i t z : ℕ} (hi : i < t) (line : onLine (pos i) (pos t))
    (neq : (pos i).1 + k ≠ (pos i).2 + n)
    (tx : (pos t).1 + k = z) (ty : (pos t).2 + n = z) :
    let x := (pos i).1 + k
    let y := (pos i).2 + n
    x + y ≤ 2*z ∧ (max x y = z ∨ (y < x ∧ (x+y)%2 = 0 ∧ (x+y)/2 = z)) := by
  have w : (pos i).1 + (pos i).2 ≤ (pos t).1 + (pos t).2 := mono_weight hi.le
  have h := earlier hi
  unfold onLine at line
  dsimp only
  omega

/-- Apart from a bounded initial interval, any unblocked locations on
a single diagonal have distinct small prime factors. -/
lemma sparse (n k m : ℕ) (bad : Finset ℕ)
    (cheap : ∀ t : ℕ, (pos t).1 + (pos t).2 ≤ 2*m →
      (pos t).1 + k = (pos t).2 + n → (pos t).1 + k ≤ m →
      (pos t).1 + k ∉ bad → val t < (m/256)^2) :
    m ≤ bad.card + 2*(m/256) + n + k + 3 := by
  let r := m/256
  let window := Icc (n+k+r+3) m
  let D := window \ bad
  have witness (z : ℕ) (hz : z ∈ D) :
      ∃ t, (pos t).1 + k = z ∧ (pos t).2 + n = z ∧
        (val t).minFac.Prime ∧ (val t).minFac < r := by
    obtain ⟨hw,out⟩ := mem_sdiff.mp hz
    obtain ⟨lo,hi⟩ := mem_Icc.mp hw
    obtain ⟨t,tx,ty⟩ := covers (z-k) (z-n) (by omega) (by omega)
    have a : (pos t).1 + k = z := by omega
    have b : (pos t).2 + n = z := by omega
    have low := cheap t (by omega) (a.trans b.symm) (a.trans_le hi) (by rwa [a])
    exact ⟨t,a,b,small_factor (by omega) low⟩
  choose! idx xx yy prime lt using witness
  let f := fun z => (val (idx z)).minFac
  have inj : Set.InjOn f ↑D := by
    intro d hd e he eq
    have dd : f d ∣ val (idx d) := Nat.minFac_dvd _
    have de : f d ∣ val (idx e) := by rw [eq]; exact Nat.minFac_dvd _
    have xd := xx d hd
    have xe := xx e he
    have yd := yy d hd
    have ye := yy e he
    have same : onLine (pos (idx d)) (pos (idx e)) :=
      Or.inr (Or.inr (Or.inl (by omega)))
    have idxeq := nonattacking (prime d hd) dd de same
    rw [idxeq] at xd
    omega
  have cnt := card_le_card_of_injOn (t := range r) f
    (fun d hd => mem_range.mpr (lt d hd)) inj
  rw [card_range] at cnt
  have a : window.card = m+1-(n+k+r+3) := Nat.card_Icc _ _
  have b : window.card ≤ D.card + bad.card := card_le_card_sdiff_add_card
  change m ≤ bad.card + 2*r + n + k + 3
  omega

/-- If a diagonal is missed, the projected union covers nearly
everything. This bound needs no information about collisions. -/
lemma pressure {n k m M p : ℕ} (hm : m ≤ M)
    (miss : ∀ i, p ∣ val i → (pos i).1 + k ≠ (pos i).2 + n)
    (cheap : ∀ t : ℕ, (pos t).1 + (pos t).2 ≤ 2*m →
      (∀ i < t, onLine (pos i) (pos t) → ¬ p ∣ val i) → val t < (m/256)^2) :
    let x := fun i => (pos i).1 + k
    let y := fun i => (pos i).2 + n
    let S := (range ((2*M)^2)).filter fun i => x i + y i ≤ 2*M ∧ p ∣ val i
    let T := S.filter fun i => y i < x i ∧ (x i + y i) % 2 = 0
    let a := fun i => max (x i) (y i)
    let b := fun i => (x i + y i) / 2
    let A := S.filter fun i => a i ≤ m
    let B := T.filter fun i => b i ≤ m
    m ≤ (A.image a ∪ B.image b).card + 2*(m/256) + n + k + 3 := by
  intro x y S T a b A B
  apply sparse
  intro t ht e le out
  apply cheap t ht
  intro i hi line dv
  obtain ⟨sum,hit⟩ := projects hi line (miss i dv) rfl e.symm
  have mem : i ∈ S := by
    have bound : (pos i).1 + (pos i).2 ≤ 2*M := by omega
    exact mem_filter.mpr ⟨mem_range.mpr (before bound),sum.trans (Nat.mul_le_mul_left 2 (le.trans hm)),dv⟩
  apply out
  rw [mem_union]
  rcases hit with ea | ⟨lt,ev,eb⟩
  · exact Or.inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem,ea.trans_le le⟩,ea⟩)
  · have jt : i ∈ T := mem_filter.mpr ⟨mem,lt,ev⟩
    exact Or.inr (mem_image.mpr ⟨i,mem_filter.mpr ⟨jt,eb.trans_le le⟩,eb⟩)

/-- The geometric cost contradicts the required projection counts in
one sufficiently large finite triangle. -/
theorem diagonal (small : H1) (overlap : H2) {n k p : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hp : p.Prime) :
    ∃ i, (pos i).1 + k = n + (pos i).2 ∧ p ∣ val i := by
  by_contra! h
  have miss : ∀ i, p ∣ val i → (pos i).1 + k ≠ (pos i).2 + n :=
    fun i dv e => h i (by omega) dv
  obtain ⟨L,cheap⟩ := small p hp
  obtain ⟨C,collisions⟩ := overlap n k hn hk p hp
  let E := 300*(L+n+k+3) + 100*C
  obtain ⟨M,hM,gap⟩ := big_window E
  let x := fun i => (pos i).1 + k
  let y := fun i => (pos i).2 + n
  let S := (range ((2*M)^2)).filter fun i => x i + y i ≤ 2*M ∧ p ∣ val i
  let T := S.filter fun i => y i < x i ∧ (x i + y i) % 2 = 0
  let a := fun i => max (x i) (y i)
  let b := fun i => (x i + y i) / 2
  have px (i : ℕ) : 0 < x i := by dsimp [x]; omega
  have py (i : ℕ) : 0 < y i := by dsimp [y]; omega
  have dv {i} (hi : i ∈ S) : p ∣ val i := (mem_filter.mp hi).2.2
  have upper := packing S x y (2*M) (fun i _ => px i) (fun i _ => py i)
    (fun i hi => miss i (dv hi)) (fun _ hi => (mem_filter.mp hi).2.1) (by
      intro i hi j hj eq
      exact nonattacking hp (dv hi) (dv hj) (Or.inl (Nat.add_right_cancel eq))) (by
      intro i hi j hj eq
      exact nonattacking hp (dv hi) (dv hj) (Or.inr (Or.inl (Nat.add_right_cancel eq)))) (by
      intro i hi j hj eq
      apply nonattacking hp (dv hi) (dv hj)
      dsimp [x,y] at eq
      exact Or.inr (Or.inr (Or.inl (by omega))))
  have lower : ∀ m ≤ M, 297*m ≤ 300*(S.filter (fun i => a i ≤ m)).card +
      200*(T.filter (fun i => b i ≤ m)).card + E := by
    intro m hm
    let A := S.filter fun i => a i ≤ m
    let B := T.filter fun i => b i ≤ m
    by_cases hl : L ≤ m
    · have c : 3*(A.image a ∪ B.image b).card ≤ 3*A.card + 2*B.card + C := collisions M m hm
      have r : m ≤ (A.image a ∪ B.image b).card + 2*(m/256) + n + k + 3 :=
        pressure hm miss (cheap m hl)
      change 297*m ≤ 300*A.card + 200*B.card + E
      unfold E
      omega
    · unfold E
      omega
  have ha (i : ℕ) (_ : i ∈ S) : 1 ≤ a i := (px i).trans_le (le_max_left _ _)
  have hb (i : ℕ) (_ : i ∈ T) : 1 ≤ b i := by
    have := px i
    have := py i
    dsimp [b]
    omega
  have lo := integrate S T a b M E hM ha hb lower
  exact gap.not_ge (lo.trans (add_le_add_left upper _))

theorem main : H1 → H2 → OMA.R_oeis_a284189_R1.H4 := by
  intro cheap overlap n k hn hk p hp
  obtain ⟨i,e,dv⟩ := diagonal cheap overlap hn hk hp
  refine ⟨i,⟨e,dv⟩,?_⟩
  rintro j ⟨f,d⟩
  exact nonattacking hp d dv (Or.inr (Or.inr (Or.inl (by omega))))

end OMA.R_oeis_a284189_R1_H4_R1
