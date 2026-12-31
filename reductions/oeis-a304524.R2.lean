import OMAStatements.S_oeis_a304524

-- Reduction oeis-a304524.R2 of A304524: Strict bound on the residue at prime inputs.
-- Credit: @TheWaler
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a304524_R2

-- Both hypotheses are finite tests. The second is large.
-- Starting at 6 * 2^252, no tests are required. The sum of the odd
-- reciprocals before the first drop below that threshold is at most
-- 3394/10000000 by high_path. The proof applies to any positive
-- starting value that makes such a drop, without assuming convergence.
--
-- Inspired by Nikzad, Frinkle and Bagherzadeh, On Bounds for
-- Reciprocal Sums and Residues in Collatz Orbits, and Their
-- Consequences, Hexagon 2611.00033v1, Sections 2.1 and 2.2.
-- Some infrastructure is adapted from my work for A127789.
-- Here a two-tag encoding on each half of a shell, a sharp bound
-- on the binomial weights and a telescoping cubic give a shorter
-- finite interval. The residue product identity is due to Roosendaal.

open Finset Function OMA.S_oeis_a304524

/-- Low range. The first descent to 1 in the shortcut convention
    suffices for this finite product test. -/
def H1 : Prop :=
  let T : ℕ → ℕ := fun n => if n%2 = 0 then n/2 else (3*n+1)/2
  ∀ n : ℕ, 1 ≤ n → n < 2^32 → n = 3 ∨ n%3 ≠ 0 →
    ∃ k : ℕ, k ≤ 2048 ∧ T^[k] n = 1 ∧
      (∏ i ∈ range k, (1 + (if T^[i] n%2 = 1 then 1/((T^[i] n):ℚ) else 0)/3)) ≤
        1252992/1000000

/-- Finite stopping test only on inputs coprime to 3. -/
def H2 : Prop :=
  let T : ℕ → ℕ := fun n => if n%2 = 0 then n/2 else (3*n+1)/2
  ∀ n : ℕ, 2^32 ≤ n → n < 6*2^252 → n%3 ≠ 0 →
    ∃ k : ℕ, k ≤ 65536 ∧ T^[k] n < 2^32

-- The binomial mass reaches its maximum at 159 when n = 251.
lemma central :
    Nat.choose 251 159 * 1531^159 * 884^(251-159) * 10000 ≤ 523 * 2415^251 := by
  have h : Nat.choose 251 159 =
     22139043277869757854091675212061261168338592119095612672806869464157000 := by
    apply Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos 159) (Nat.factorial_pos (251-159)))
    rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by decide : 159 ≤ 251)]
    decide +kernel
  rw [h]
  decide +kernel

lemma mass_start (k : ℕ) :
    Nat.choose 251 k * 1531^k * 884^(251-k) * 10000 ≤ 523 * 2415^251 := by
  let w (i : ℕ) := Nat.choose 251 i * 1531^i * 884^(251-i) * 10000
  have hstep (i : ℕ) (hi : i < 251) :
      w (i+1) * ((i+1)*884) = w i * ((251-i)*1531) := by
    dsimp [w]
    rw [show 251-i = 251-(i+1)+1 by omega, pow_succ 1531, pow_succ 884, ← Nat.sub_sub,
        show 251-i-1+1 = 251-i by omega]
    linear_combination (1531^i * 1531 * 884^(251-i-1) * 884 * 10000) *
      (Nat.choose_succ_right_eq 251 i)
  change w k ≤ _
  have hm : w 159 ≤ 523 * 2415^251 := central
  rcases le_total k 159 with hk|hk
  · induction hk using Nat.decreasingInduction with
    | self => exact hm
    | of_succ i hi ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*884 by positivity)
      rw [hstep i (by omega)]
      exact Nat.mul_le_mul_left (w i) (show (i+1)*884 ≤ (251-i)*1531 by clear * - hi; omega)
  · induction k, hk using Nat.le_induction with
    | base => exact hm
    | succ i hi ih =>
      by_cases hil : i < 251
      · apply le_trans _ ih
        apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*884 by positivity)
        rw [hstep i hil]
        exact Nat.mul_le_mul_left (w i) (show (251-i)*1531 ≤ (i+1)*884 by clear * - hi; omega)
      · simp only [Nat.zero_mul, Nat.zero_le, w, Nat.choose_eq_zero_of_lt (show 251 < i+1 by omega)]

lemma mass_integer (n k : ℕ) (hn : 251 ≤ n) :
    n.choose k * 1531^k * 884^(n-k) * 10000 ≤ 523 * 2415^n := by
  induction n, hn using Nat.le_induction generalizing k with
  | base => exact mass_start k
  | succ n hn ih =>
    cases k with
    | zero =>
      have hi := ih 0
      simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero] at hi ⊢
      rw [pow_succ 2415, pow_succ 884]
      linarith only [hi, Nat.zero_le (2415^n)]
    | succ k =>
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, pow_succ 2415]
      by_cases hk : k < n
      · have hi := ih (k+1)
        rw [show n-k = n-(k+1)+1 by omega, pow_succ 884, pow_succ 1531]
        have hj := ih k
        rw [show n-k = n-(k+1)+1 by omega, pow_succ 884] at hj
        rw [pow_succ 1531] at hi
        linarith only [hi, hj]
      · rw [Nat.choose_eq_zero_of_lt (show n < k.succ by omega), add_zero, pow_succ 1531]
        linarith only [ih k, Nat.zero_le (2415^n)]

lemma mass_bound (n k : ℕ) (hn : 251 ≤ n) (hk : k ≤ n) :
    (n.choose k:ℚ) * (6124/10000)^k * (3536/10000)^(n-k) ≤
      523/10000 * (966/1000)^n := by
  have h : (n.choose k:ℚ)*1531^k*884^(n-k)*10000 ≤ 523*2415^n := by
    exact_mod_cast mass_integer n k hn
  rw [show (6124/10000:ℚ)=1531/2500 by norm_num,show (3536/10000:ℚ)=884/2500 by norm_num,
      show (966/1000:ℚ)=2415/2500 by norm_num,div_pow,div_pow,div_pow]
  have e : (2500:ℚ)^n = 2500^k * 2500^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [e]
  field_simp
  linarith only [h]

-- The optimal real contact point is near 1.72404829.
lemma cubic_cap (x : ℚ) (hx : 0 ≤ x) :
    x / (1 - 884/1531) - (3/14)*x^3 / (1 - (884/1531)^3) ≤ 68/25 := by
  have h := mul_nonneg (sq_nonneg (x-34481/20000)) (show 0 ≤ x+2*(34481/20000) by positivity)
  norm_num
  linarith only [h,hx]

lemma cubic_sum (r : ℚ) (hr : r = 884/1531) (n : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    (∑ k ∈ range n, max 0 (x*r^k - (3/14)*(x*r^k)^3)) ≤ 68/25 := by
  let g (x : ℚ) := x / (1 - 884/1531) - (3/14)*x^3 / (1 - (884/1531)^3)
  have h0 : 0 ≤ r := by rw [hr]; norm_num
  have h1 : r ≤ 1 := by rw [hr]; norm_num
  have head (x : ℚ) (hx : 0 ≤ x) (hx' : 3*x^2 ≤ 14) :
      g (x*r) + max 0 (x-3/14*x^3) = g x := by
    have h := mul_le_mul_of_nonneg_left hx' hx
    rw [max_eq_right (by linarith only [h] : 0 ≤ x-3/14*x^3),hr]
    dsimp [g]
    ring
  have shift (n : ℕ) (x : ℚ) :
      (∑ k ∈ range (n+1), max 0 (x*r^k-(3/14)*(x*r^k)^3)) =
      (∑ k ∈ range n, max 0 (x*r*r^k-(3/14)*(x*r*r^k)^3)) + max 0 (x-3/14*x^3) := by
    rw [sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ', mul_assoc]
  have pos (n : ℕ) (x : ℚ) (hx : 0 ≤ x) (hx' : 3*x^2 ≤ 14) :
      (∑ k ∈ range n, max 0 (x*r^k-(3/14)*(x*r^k)^3)) ≤ g x := by
    induction n generalizing x with
    | zero =>
      simp only [range_zero, sum_empty, g]
      norm_num
      linarith only [hx,mul_le_mul_of_nonneg_left hx' hx]
    | succ n ih =>
      have hrx := mul_nonneg hx h0
      have hrx' : 3*(x*r)^2 ≤ 14 :=
        le_trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hrx (mul_le_of_le_one_right hx h1) 2) (by norm_num)) hx'
      rw [shift]
      exact (add_le_add_left (ih _ hrx hrx') _).trans_eq (head x hx hx')
  induction n generalizing x with
  | zero => norm_num
  | succ n ih =>
    by_cases hx' : 3*x^2 ≤ 14
    · exact (pos _ x hx hx').trans (cubic_cap x hx)
    · rw [shift, max_eq_left (by
        linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hx') hx] : x-3/14*x^3 ≤ 0), add_zero]
      exact ih _ (mul_nonneg hx h0)

lemma pascal_range (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ range (n+1+1), ((n+1).choose k:ℚ)*f k) =
    (∑ k ∈ range (n+1), (n.choose k:ℚ)*f (k+1)) +
    (∑ k ∈ range (n+1), (n.choose k:ℚ)*f k) := by
  have h : (∑ k ∈ range (n+1), (n.choose k:ℚ)*f k) =
      (∑ k ∈ range (n+1), (n.choose (k+1):ℚ)*f (k+1)) + f 0 := by
    have h' := sum_range_succ' (fun k => (n.choose k:ℚ)*f k) (n+1)
    rw [sum_range_succ (fun k => (n.choose k:ℚ)*f k) (n+1)] at h'
    simpa using h'
  rw [sum_range_succ', h]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one, one_mul, add_assoc]

lemma words_binomial (w : Bool → ℚ) (f : ℚ → ℚ) (n : ℕ) :
    (∑ v : Fin n → Bool, f (∏ i, w (v i))) =
    ∑ k ∈ range (n+1), (n.choose k:ℚ) * f (w true^k * w false^(n-k)) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ih (fun x => f (w true * x)), ih (fun x => f (w false * x)), pascal_range]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro k hk
      simp only [Nat.succ_sub_succ_eq_sub, pow_succ' (w true), mul_assoc]
    · apply sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simpa using hk
      rw [show n+1-k = n-k+1 by omega, pow_succ' (w false), mul_left_comm (w false)]

lemma profiled_sum {w : Bool → ℚ} (hw : ∀ b : Bool, w b = if b then 6124/10000 else 3536/10000)
    (j : ℕ) (hj : 251 ≤ j) (f : ℚ → ℚ)
    (hf : ∀ t, f t = max 0 (t-3/14*t^3)) (d : ℚ) (hd : 0 < d) :
    (∑ v : Fin j → Bool,
      let W := w true * ∏ i, w (v i)
      W * f (1/(d*W))) ≤
      6124/10000 * (523/10000 * (966/1000)^j) * (68/25) := by
  let a : ℚ := 6124/10000
  let b : ℚ := 3536/10000
  let u := 1/(d*(a*b^j))
  let r : ℚ := 884/1531
  let C : ℚ := 523/10000 * (966/1000)^j
  let F : ℚ → ℚ := fun x => (a*x)*f (1/(d*(a*x)))
  have hw1 : w true = a := hw true
  have hw0 : w false = b := hw false
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  simp only [hw1]
  change (∑ v : Fin j → Bool, F (∏ i, w (v i))) ≤ a * C * _
  rw [words_binomial,hw1,hw0]
  calc
    _ ≤ ∑ k ∈ range (j+1), a*C*f (u*r^k) := by
      apply sum_le_sum
      intro k hk
      have h : k ≤ j := by simpa using hk
      have e : 1/(d*(a*(a^k*b^(j-k)))) = u*r^k := by
        have e : b^j = b^k*b^(j-k) := by rw [←pow_add, Nat.add_sub_of_le h]
        dsimp [u]
        rw [show r^k=b^k/a^k by rw [←div_pow, show r=b/a by norm_num [r,a,b]],e]
        field_simp
      dsimp [F]
      rw [e, show (j.choose k:ℚ) * (a*(a^k*b^(j-k))*f (u*r^k)) =
            a*((j.choose k:ℚ)*a^k*b^(j-k))*f (u*r^k) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mass_bound j k hj h) ha.le) (by rw [hf];exact le_max_left _ _)
    _ ≤ _ := by
      rw [←mul_sum]
      simp only [hf]
      exact mul_le_mul_of_nonneg_left (cubic_sum r rfl _ u (by dsimp [u]; positivity))
        (by dsimp [C]; positivity)

lemma tail_code {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (j x y : ℕ) (hp : ∀ i < j, (T^[i] x)%2 = (T^[i] y)%2) :
    x ≡ y [MOD 2^j] := by
  induction j generalizing x y with
  | zero => simp only [Nat.ModEq, pow_zero, Nat.mod_one]
  | succ j ih =>
    have h := (ih (T x) (T y) (by
      intro i hi
      simpa only [iterate_succ_apply] using hp i.succ (by omega))).mul_left' 2
    rw [← pow_succ'] at h
    have he : x%2 = y%2 := hp 0 (by omega)
    by_cases h0 : x%2 = 0
    · rw [show 2 * T x = x by rw [ht, if_pos h0]; omega,
          show 2 * T y = y by rw [ht, if_pos (he ▸ h0)]; omega] at h
      exact h
    · rw [show 2 * T x = 3*x+1 by rw [ht, if_neg h0]; omega,
          show 2 * T y = 3*y+1 by rw [ht, if_neg (by omega)]; omega] at h
      have hc : Nat.Coprime (2^j.succ) 3 := (show Nat.Coprime 2 3 by decide).pow_left _
      exact Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' 1 h)

lemma bit_nonneg {w : Bool → ℚ} (hw : ∀ b, 0 ≤ w b) {j : ℕ} (f : Fin j → Bool) :
    0 ≤ ∏ i, w (f i) := prod_nonneg fun _ _ => hw _

lemma bound_by_inj {α β : Type} [DecidableEq β]
    {s : Finset α} {t : Finset β} (f : α → β) (g : β → ℚ)
    (h : Set.InjOn f ↑s) (ht : ∀ i ∈ s, f i ∈ t) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ i ∈ s, g (f i) ≤ ∑ b ∈ t, g b := by
  rw [← sum_image h]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr ht) (fun b hb _ => hg b hb)

lemma short_iter_est {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {w : Bool → ℚ} (hw : ∀ b : Bool, w b = if b then 6124/10000 else 3536/10000)
    (j x : ℕ) :
    (T^[j] x : ℚ) ≤ ((x:ℚ) + 2^j - 1) * 4^j *
        (∏ i : Fin j, w (decide ((T^[i.val] x)%2 = 1)))^2 := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    let a := w (decide (x%2 = 1))
    have hstep : (T x : ℚ) ≤ 4*a^2*(x+1) ∧ 1/2 ≤ 4*a^2 := by
      have xp : 0 ≤ (x:ℚ) := by positivity
      dsimp [a]
      by_cases hx : x%2=0
      · have h : 2*(T x : ℚ) = x := by exact_mod_cast (show 2*T x = x by rw [ht, if_pos hx]; omega)
        norm_num [hx,hw]
        linarith
      · have h : 2*(T x : ℚ) = 3*x+1 := by
          exact_mod_cast (show 2*T x = 3*x+1 by rw [ht, if_neg hx]; omega)
        norm_num [show x%2=1 by omega,hw]
        linarith
    have hbig : 0 ≤ (2:ℚ)^j - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have ha : (T x:ℚ) + 2^j - 1 ≤ ((x:ℚ)+2^j.succ-1)*(4*a^2) := by
      rw [pow_succ]
      linarith [mul_nonneg (sub_nonneg.mpr hstep.2) hbig, hstep.1]
    rw [iterate_succ_apply, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, iterate_zero_apply, iterate_succ_apply]
    refine (ih (T x)).trans ?_
    have hc := mul_le_mul_of_nonneg_right ha (show 0 ≤ (4:ℚ)^j by positivity)
    refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
    dsimp [a]
    rw [pow_succ (4:ℚ)]
    exact le_of_eq (by ring!)

lemma one_charge {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {w : Bool → ℚ} (hw : ∀ b : Bool, w b = if b then 6124/10000 else 3536/10000)
    (j x B : ℕ) (hB : 6 ≤ B) (hx : B*2^j ≤ x) (hy : 0 < T^[j] x)
    (f : ℚ → ℚ) (hf : ∀ t, f t = max 0 (t-3/14*t^3)) :
    let W := ∏ i : Fin j, w (decide ((T^[i.val] x)%2 = 1))
    1/(x:ℚ) - 1/(T^[j] x:ℚ)/4 ≤ (1/B:ℚ)*(W*f (1/(2^j*W))) := by
  intro W
  let D := (2:ℚ)^j
  let y := (T^[j] x:ℚ)
  have hwp : ∀ b, 0 < w b := by intro b;rw [hw];split <;> norm_num
  have wp : 0 < W := prod_pos fun _ _ => hwp _
  have dp : 0 < D := by dsimp [D]; positivity
  have bp : 0 < (B:ℚ) := by exact_mod_cast (by omega : 0 < B)
  have yp : 0 < y := by dsimp [y]; exact_mod_cast hy
  have h2 : (B:ℚ)*D ≤ x := by dsimp [D]; exact_mod_cast hx
  have h6 : 6*D ≤ (x:ℚ) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB) dp.le) h2
  have xp : 0 < (x:ℚ) := lt_of_lt_of_le (by positivity) h2
  have he : 6*y ≤ 7*x*(D*W)^2 := by
    have e : (4:ℚ)^j = D^2 := by
      dsimp [D]
      rw [←pow_mul,mul_comm,pow_mul]
      norm_num
    have hh : y ≤ ((x:ℚ)+D-1)*4^j*W^2 := short_iter_est ht hw j x
    rw [e] at hh
    linarith only [hh, mul_le_mul_of_nonneg_right (show 6*((x:ℚ)+D-1) ≤ 7*x by linarith only [h6])
        (sq_nonneg (D*W))]
  let t := 1/(D*W)
  have hs : 3/14*t^2/(x:ℚ) ≤ 1/y/4 := by
    dsimp [t]
    field_simp
    linarith only [he]
  have hb : (D*W)/(x:ℚ) ≤ (1/B:ℚ)*W := by
    field_simp
    linarith only [h2]
  calc
    _ ≤ (D*W)/(x:ℚ) * (t-3/14*t^3) := by
      rw [mul_sub, show D*W/(x:ℚ)*t = 1/(x:ℚ) by dsimp [t];field_simp,
          show D*W/(x:ℚ)*(3/14*t^3) = 3/14*t^2/(x:ℚ) by dsimp [t];field_simp]
      exact sub_le_sub_left hs _
    _ ≤ (D*W)/(x:ℚ) * f t := mul_le_mul_of_nonneg_left
      (by rw [hf];exact le_max_right _ _) (by positivity)
    _ ≤ ((1/B:ℚ)*W) * f t := mul_le_mul_of_nonneg_right hb (by rw [hf];exact le_max_left _ _)
    _ = _ := mul_assoc _ _ _

-- With a parity word fixed, at most two starts in [B,B+3) in
-- units of D are coprime to 3. Reserve the first tag for [B,B+1).
lemma tags (j B : ℕ) :
    ∃ χ : ℕ → Bool,
      (∀ x, B*2^j ≤ x → x%3 ≠ 0 → (if χ x then B else B+1)*2^j ≤ x) ∧
      (∀ x y, B*2^j ≤ x → x < (B+3)*2^j → B*2^j ≤ y → y < (B+3)*2^j →
        x%3 ≠ 0 → y%3 ≠ 0 → χ x = χ y → x ≡ y [MOD 2^j] → x = y) := by
  let r := fun x => ((B*2^j + x%2^j)%3)
  let c := fun x => if r x = 0 then 1 else r x
  let χ := fun x => decide (x%3 = c x)
  refine ⟨χ,?_,?_⟩
  · intro x hx h3
    by_cases h : (B+1)*2^j ≤ x
    · split <;> assumption
    · have e : x%2^j = x-B*2^j := by
        have h' : x-B*2^j < 2^j := by rw [add_mul,one_mul] at h;omega
        calc
          _ = (x-B*2^j + B*2^j)%2^j := by rw [Nat.sub_add_cancel hx]
          _ = _ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h']
      have er : r x = x%3 := by dsimp [r];rw [e,Nat.add_sub_of_le hx]
      simpa [χ, c, er, h3] using hx
  · intro x y hx hu hy hv h3 h3' he hp
    have hc : c x = c y := by simp only [c,r,show x%2^j=y%2^j from hp]
    have hm : x%3 = y%3 := by
      have hc1 : c y = 1 ∨ c y = 2 := by
        dsimp [c,r]
        split <;> omega
      have hχ : (x%3 = c y ↔ y%3 = c y) := by simpa [χ,hc] using he
      omega
    have hcop : Nat.Coprime 3 (2^j) := (show Nat.Coprime 3 2 by decide).pow_right _
    have e := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨show x ≡ y [MOD 3] from hm,hp⟩
    have e' : (x-B*2^j)+B*2^j ≡ (y-B*2^j)+B*2^j [MOD 3*2^j] := by
      rwa [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]
    rw [add_mul] at hu hv
    have := (Nat.ModEq.add_right_cancel' _ e').eq_of_lt_of_lt (by omega) (by omega)
    omega

lemma half_shell {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (j : ℕ) (hj : 251 ≤ j) (B : ℕ) (hB : 6 ≤ B)
    {s : Finset ℕ} {x : ℕ → ℕ} (hinj : Set.InjOn x ↑s)
    (h2 : ∀ i ∈ s, x i%2 = 1) (h3 : ∀ i ∈ s, x i%3 ≠ 0)
    (hx : ∀ i ∈ s, B*2^(j+1) ≤ x i ∧ x i < (B+3)*2^(j+1))
    (hy : ∀ i ∈ s, 0 < T^[j+1] (x i)) :
    (∑ i ∈ s, (1/(x i:ℚ) - 1/(T^[j+1] (x i):ℚ)/4)) ≤
      (1/(B:ℚ)+1/(B+1:ℚ))*(6124/10000 * (523/10000 * (966/1000)^j) * (68/25)) := by
  obtain ⟨χ,hχ,hχ'⟩ := tags (j+1) B
  let Φ : ℕ → Bool × (Fin j → Bool) := fun i =>
    (χ (x i),fun k => decide (T^[k.val+1] (x i)%2 = 1))
  let w := fun c : Bool => if c then (6124:ℚ)/10000 else 3536/10000
  let f : ℚ → ℚ := fun t => max 0 (t-3/14*t^3)
  let W := fun v : Fin j → Bool => w true * ∏ k, w (v k)
  let G := fun v : Fin j → Bool => W v * f (1/(2^(j+1)*W v))
  let a := fun b : Bool => 1/((if b then B else B+1 : ℕ):ℚ)
  let H : Bool × (Fin j → Bool) → ℚ := fun p => a p.1 * G p.2
  have inj : Set.InjOn Φ ↑s := by
    intro i hi l hl h
    apply hinj hi hl
    apply hχ' (x i) (x l) (hx i hi).1 (hx i hi).2 (hx l hl).1 (hx l hl).2
        (h3 i hi) (h3 l hl) (congrArg Prod.fst h)
    apply tail_code ht
    intro m hm
    cases m with
    | zero => simpa using (h2 i hi).trans (h2 l hl).symm
    | succ k =>
      have he : (T^[k+1] (x i)%2 = 1 ↔ T^[k+1] (x l)%2 = 1) := by
        have h' := congrFun (congrArg Prod.snd h) (⟨k,by omega⟩ : Fin j)
        change decide (T^[k+1] (x i)%2 = 1) = decide (T^[k+1] (x l)%2 = 1) at h'
        constructor
        · intro he
          exact of_decide_eq_true (h'.symm.trans (decide_eq_true he))
        · intro he
          exact of_decide_eq_true (h'.trans (decide_eq_true he))
      change T^[k+1] (x i)%2 = T^[k+1] (x l)%2
      omega
  have ha : ∀ b, 0 ≤ a b := by intro b;dsimp [a];positivity
  have hw : ∀ b, 0 ≤ w b := by intro b;dsimp [w];split <;> norm_num
  calc
    _ ≤ ∑ i ∈ s, H (Φ i) := by
      apply sum_le_sum
      intro i hi
      have h := one_charge ht (w:=w) (fun _ => rfl) (j+1) (x i)
        (if χ (x i) then B else B+1) (by split <;> omega)
        (hχ _ (hx i hi).1 (h3 i hi)) (hy i hi) f (fun _ => rfl)
      dsimp only at h
      rw [Fin.prod_univ_succ] at h
      simp only [Fin.val_zero, iterate_zero_apply, h2 i hi, decide_true, Fin.val_succ] at h
      exact h
    _ ≤ ∑ p, H p := bound_by_inj Φ H inj (fun _ _ => mem_univ _) fun p _ =>
      mul_nonneg (ha _) (mul_nonneg (mul_nonneg (hw true) (bit_nonneg hw p.2)) (le_max_left _ _))
    _ = (1/(B:ℚ)+1/(B+1:ℚ)) * ∑ v, G v := by
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [H,a,if_true,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_one,←mul_sum,add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (profiled_sum (w:=w) (fun _ => rfl) j hj f (fun _ => rfl) (2^(j+1)) (by positivity))
      (by positivity)

lemma step_bounds {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (x : ℕ) :
    x ≤ 2*T x ∧ T x ≤ 2*x ∧
    (x%2 = 1 → x ≤ T x) ∧ (x%2 = 1 ∨ x%3 ≠ 0 → T x%3 ≠ 0) := by
  rw [ht]
  split <;> omega

lemma suffix_three {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) {i j : ℕ} (hi : x i%2 = 1) (hij : i < j) :
    x j%3 ≠ 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [hs]
    apply (step_bounds ht _).2.2.2
    rcases (show i ≤ j by omega).eq_or_lt with e | e
    · exact .inl (e ▸ hi)
    exact .inr (ih e)

lemma shell_interval {a b : ℕ} (h : 6*2^b ≤ a) :
    let j := Nat.log 2 (a/6)
    b ≤ j ∧ 6*2^j ≤ a ∧ a < 12*2^j := by
  have hd : 2^b ≤ a/6 := by omega
  have hp : 0 < a/6 := lt_of_lt_of_le (by positivity) hd
  have hu := Nat.lt_pow_succ_log_self (b:=2) (by decide) (a/6)
  rw [pow_succ] at hu
  have hl := Nat.pow_log_le_self 2 hp.ne'
  exact ⟨Nat.le_log_of_pow_le (by decide) hd,by omega,by omega⟩

lemma clock_growth {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (J : ℕ → ℕ) {L : ℕ} (hj : ∀ i < L, 6*2^(J i) ≤ x i ∧ x i < 12*2^(J i))
    {i j : ℕ} (hi : x i%2 = 1) (he : i < j) (hl : j < L) : i + J i < j + J j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have u := (hj (j+1) hl).2
    have d := (hj j (by omega)).1
    have s := step_bounds ht (x j)
    rw [← hs] at s
    rcases (show i ≤ j by omega).eq_or_lt with e | e
    · subst j
      have hi' := s.2.2.1 hi
      have : J i ≤ J (i+1) := by
        by_contra! h
        have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show J (i+1)+1 ≤ J i by omega)
        rw [pow_succ] at p
        omega
      omega
    · have pr := ih e (by omega)
      have : J j ≤ J (j+1)+1 := by
        by_contra! h
        have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show J (j+1)+2 ≤ J j by omega)
        rw [pow_add] at p
        norm_num at p
        omega
      omega

lemma clock_inj {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    {J : ℕ → ℕ} {L : ℕ} (hj : ∀ i < L, 6*2^(J i) ≤ x i ∧ x i < 12*2^(J i))
    {s : Finset ℕ} (hi : ∀ i ∈ s, i < L ∧ x i%2 = 1) :
    Set.InjOn (fun i => i+J i) ↑s := by
  intro i h j k e
  rcases lt_trichotomy i j with l | l | l
  · exact ((clock_growth ht hs J hj (hi i h).2 l (hi j k).1).ne e).elim
  · exact l
  exact ((clock_growth ht hs J hj (hi j k).2 l (hi i h).1).ne e.symm).elim

lemma path_iter {T x : ℕ → ℕ} (hs : ∀ i, x (i+1) = T (x i)) (i j : ℕ) :
    x (i+j) = T^[j] (x i) := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc,hs,ih,iterate_succ_apply']

lemma fresh_inj {T x : ℕ → ℕ} (hs : ∀ i, x (i+1) = T (x i))
    {b L : ℕ} (hx : ∀ i < L, b ≤ x i) (hl : x L < b) :
    Set.InjOn x (↑(range L)) := by
  have go : ∀ i j, i < j → j < L → x i = x j → False := by
    intro i j h k e
    have eq := path_iter hs i (L-j)
    rw [e,← path_iter hs j, Nat.add_sub_of_le k.le] at eq
    exact hl.not_ge (eq ▸ hx (i+(L-j)) (by omega))
  intro i hi j hj e
  rcases lt_trichotomy i j with l | l | l
  · exact (go i j l (mem_range.mp hj) e).elim
  · exact l
  exact (go j i l (mem_range.mp hi) e.symm).elim

lemma recip_step {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {x : ℕ} (hxp : 2^32 ≤ x) :
    2*(1/(x:ℚ)) ≤ 1/(T x:ℚ) + 13334/10000 * (if x%2 = 1 then 1/(x:ℚ) else 0) := by
  have hx : 0 < x := by omega
  have hu := step_bounds ht x
  have hy : 0 < T x := by omega
  have hu' : (T x:ℚ) ≤ 2*x := by exact_mod_cast hu.2.1
  by_cases h : x%2=1
  · rw [if_pos h]
    have hl : (2:ℚ)^32 ≤ x := by exact_mod_cast hxp
    have he : 2*(T x:ℚ) = 3*x+1 := by
      exact_mod_cast (show 2*T x = 3*x+1 by rw [ht,if_neg (by omega)];omega)
    field_simp
    linarith only [hl,he]
  rw [if_neg h]
  have he : (x:ℚ) = 2*T x := by
    exact_mod_cast (show x = 2*T x by rw [ht,if_pos (by omega)]; omega)
  field_simp
  linarith

lemma recip_all {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (L : ℕ) (hx : ∀ i < L, 2^32 ≤ x i) :
    (∑ i ∈ range L, 1/(x i:ℚ)) ≤ 1/(x L:ℚ) +
       13334/10000 * ∑ i ∈ (range L).filter (fun i => x i%2=1), 1/(x i:ℚ) := by
  rw [sum_filter]
  induction L with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,sum_range_succ,hs l]
    linarith [ih (fun i h => hx i (by omega)),recip_step ht (hx l (by omega))]

lemma edge_term {x d j : ℕ} (hx : 6*2^j ≤ x) (hd : d ≤ j) (hj : 252 ≤ j) :
    1/(x:ℚ) ≤ (3/4:ℚ)^d / 2^126 := by
  have xp : (2:ℚ)^j ≤ x := by exact_mod_cast (show 2^j ≤ x by omega)
  have hxp : 0 < (x:ℚ) := lt_of_lt_of_le (by positivity) xp
  have hpow : (2:ℚ)^126 ≤ (3/2:ℚ)^j :=
    le_trans (b:=(3/2:ℚ)^252) (by
      rw [show (252:ℕ) = 2*126 by decide,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) 126) (pow_le_pow_right₀ (by norm_num) hj)
  have h3 : (3/4:ℚ)^j ≤ (3/4:ℚ)^d :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  rw [div_le_div_iff₀ hxp (by positivity), one_mul]
  calc
    _ ≤ (3/2:ℚ)^j := hpow
    _ = (3/4:ℚ)^j * 2^j := by rw [← mul_pow];norm_num
    _ ≤ _ := mul_le_mul h3 xp (by positivity) (by positivity)

lemma edges_sum {x J : ℕ → ℕ} {L : ℕ} {s : Finset ℕ}
    (hi : ∀ i ∈ s, i < L ∧ L ≤ i + J i)
    (hx : ∀ i ∈ s, 6*2^(J i) ≤ x i)
    (hj : ∀ i ∈ s, 252 ≤ J i) :
    (∑ i ∈ s, 1/(x i:ℚ)) ≤ 4/(2:ℚ)^126 := by
  let r := (3:ℚ)/4
  refine le_trans (b:=∑ i ∈ s, r^(L-1-i) / 2^126) ?_ ?_
  · exact sum_le_sum fun i h => edge_term (hx i h) (by have := hi i h; omega) (hj i h)
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b:=∑ i ∈ range L, r^(L-1-i)) ?_ ?_
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun i h => mem_range.mpr (hi i h).1
    · intro i _ _; dsimp [r];positivity
  rw [sum_range_reflect (fun i => r^i)]
  have hg := geom_sum_mul r L
  have hp : 0 ≤ r^L := by dsimp [r];positivity
  dsimp [r] at *
  linarith

lemma threes_sum {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    {s : Finset ℕ} (h : ∀ i ∈ s, x i%2 = 1 ∧ x i%3 = 0 ∧ 6*2^252 ≤ x i) :
    (∑ i ∈ s, 1/(x i:ℚ)) ≤ 1/(2:ℚ)^126 := by
  have hu : Set.InjOn (fun _ : ℕ => 0) ↑s := by
    intro i hi j hj _
    rcases lt_trichotomy i j with l|l|l
    · exact (suffix_three ht hs (h i hi).1 l (h j hj).2.1).elim
    · exact l
    exact (suffix_three ht hs (h j hj).1 l (h i hi).2.1).elim
  have hg := bound_by_inj (t := {0}) (fun _ : ℕ => 0) (fun _ => 1/(2:ℚ)^126)
    hu (by simp) (fun i _ => by positivity)
  rw [sum_singleton] at hg
  refine le_trans (sum_le_sum ?_) hg
  intro i hi
  have he := edge_term (d:=0) (j:=252) (h i hi).2.2 (by decide) le_rfl
  rw [pow_zero] at he
  exact he

lemma single_shell {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (j : ℕ) (hj : 251 ≤ j)
    {s : Finset ℕ} {x : ℕ → ℕ} (hinj : Set.InjOn x ↑s)
    (h2 : ∀ i ∈ s, x i%2 = 1) (h3 : ∀ i ∈ s, x i%3 ≠ 0)
    (hx : ∀ i ∈ s, 6*2^(j+1) ≤ x i ∧ x i < 12*2^(j+1))
    (hy : ∀ i ∈ s, 0 < T^[j+1] (x i)) :
    (∑ i ∈ s, (1/(x i:ℚ) - 1/(T^[j+1] (x i):ℚ)/4)) ≤
      558096961/12304687500*(483/500)^j := by
  let p i := x i < 9*2^(j+1)
  let q i := ¬ p i
  have hp : ∀ i ∈ s.filter p, i ∈ s := fun _ hi => (mem_filter.mp hi).1
  have hq : ∀ i ∈ s.filter q, i ∈ s := fun _ hi => (mem_filter.mp hi).1
  have a := half_shell ht j hj 6 (by decide)
    (show Set.InjOn x ↑(s.filter p) from hinj.mono fun i hi => hp i hi)
    (fun i h => h2 i (hp i h)) (fun i h => h3 i (hp i h))
    (fun i h => ⟨(hx i (hp i h)).1,(mem_filter.mp h).2⟩) (fun i h => hy i (hp i h))
  have b := half_shell ht j hj 9 (by decide)
    (show Set.InjOn x ↑(s.filter q) from hinj.mono fun i hi => hq i hi)
    (fun i h => h2 i (hq i h)) (fun i h => h3 i (hq i h))
    (fun i h => ⟨le_of_not_gt (mem_filter.mp h).2,(hx i (hq i h)).2⟩) (fun i h => hy i (hq i h))
  rw [←sum_filter_add_sum_filter_not s p]
  refine le_trans (add_le_add a b) (le_of_eq ?_)
  rw [show (966/1000:ℚ)=483/500 by norm_num]
  push_cast
  ring

lemma all_shells {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {s : Finset ℕ} {x : ℕ → ℕ} (hinj : Set.InjOn x ↑s)
    (h2 : ∀ i ∈ s, x i%2 = 1) (h3 : ∀ i ∈ s, x i%3 ≠ 0)
    (J : ℕ → ℕ) (b : ℕ) (hb : 251 ≤ b) (hJ : ∀ i ∈ s, b+1 ≤ J i)
    (hx : ∀ i ∈ s, 6*2^(J i) ≤ x i ∧ x i < 12*2^(J i))
    (hy : ∀ i ∈ s, 0 < T^[J i] (x i)) :
    (∑ i ∈ s, (1/(x i:ℚ) - 1/(T^[J i] (x i):ℚ)/4)) ≤
      558096961/12304687500*(483/500)^b*(500/17) := by
  let r := (483:ℚ)/500
  let N := s.sup J + 1
  let f := fun i => J i - (b+1)
  have hf : ∀ i ∈ s, f i ∈ range N := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (le_sup hi)))
  rw [← sum_fiberwise_of_maps_to hf]
  refine le_trans (b := ∑ j ∈ range N, (558096961/12304687500:ℚ)*r^b*r^j) ?_ ?_
  · apply sum_le_sum
    intro j _
    let u := s.filter fun i => f i = j
    have hs : ∀ i ∈ u, i ∈ s := fun i hi => (mem_filter.mp hi).1
    have hj : ∀ i ∈ u, J i = b+j+1 := by
      intro i hi
      have := (mem_filter.mp hi).2
      have := hJ i (hs i hi)
      dsimp [f] at *
      omega
    have hiu : Set.InjOn x ↑u := fun i hi k hk h => hinj (hs i hi) (hs k hk) h
    have ht' := single_shell ht (b+j) (by omega) hiu (fun i hi => h2 i (hs i hi))
      (fun i hi => h3 i (hs i hi)) (fun i hi => by rw [← hj i hi]; exact hx i (hs i hi))
      (fun i hi => by rw [← hj i hi]; exact hy i (hs i hi))
    refine le_trans (le_of_eq ?_) (le_trans ht' (le_of_eq ?_))
    · apply sum_congr rfl
      intro i hi
      rw [hj i hi]
    · rw [pow_add,mul_assoc]
  · rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [r]; positivity)
    have he := geom_sum_mul r N
    have hp : 0 ≤ r^N := by dsimp [r]; positivity
    dsimp [r] at *
    linarith

lemma block_number :
    (558096961/12304687500:ℚ)*(483/500)^251*(500/17) ≤ 2262/10000000 := by
  norm_num

lemma inner_total {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (L : ℕ) (hp : ∀ i < L, 0 < x i) (hinj : Set.InjOn x ↑(range L))
    (J : ℕ → ℕ) (b : ℕ) (hb : 251 ≤ b) (hJ : ∀ i < L, b+1 ≤ J i)
    (hx : ∀ i < L, 6*2^(J i) ≤ x i ∧ x i < 12*2^(J i))
    (s : Finset ℕ) (hi : ∀ i ∈ s, i < L ∧ x i%2 = 1)
    (h3 : ∀ i ∈ s, x i%3 ≠ 0) (he : ∀ i ∈ s, i+J i < L) :
    (∑ i ∈ s, 1/(x i:ℚ)) ≤
       (∑ i ∈ range L, 1/(x i:ℚ))/4 + 558096961/12304687500*(483/500)^b*(500/17) := by
  let F := fun i => i + J i
  let g := fun i => 1/(x i:ℚ)
  have hw := all_shells ht
      (show Set.InjOn x ↑s from hinj.mono (fun i h => mem_range.mpr (hi i h).1))
      (fun i h => (hi i h).2) h3 J b hb (fun i h => hJ i (hi i h).1)
      (fun i h => hx i (hi i h).1) (fun i h => by rw [← path_iter hs i]; exact hp _ (he i h))
  have hg : (∑ i ∈ s, g (F i)) ≤ ∑ i ∈ range L, g i :=
    bound_by_inj F g (clock_inj ht hs hx hi) (fun i h => mem_range.mpr (he i h))
      (fun i _ => by dsimp [g]; positivity)
  rw [sum_sub_distrib,←sum_div] at hw
  have eg : (∑ i ∈ s, 1/(T^[J i] (x i):ℚ)) = ∑ i ∈ s, g (F i) := by
    apply sum_congr rfl
    intro i _
    dsimp [g,F]
    rw [path_iter hs i]
  rw [eg] at hw
  change (∑ i ∈ s, 1/(x i:ℚ)) ≤ (∑ i ∈ range L, g i)/4 + _
  linarith only [hw,hg]

lemma high_path {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) {L : ℕ}
    (hx : ∀ i < L, 6*2^252 ≤ x i) (he : x L < 6*2^252) :
    (∑ i ∈ (range L).filter (fun i => x i%2=1), 1/(x i:ℚ)) ≤ 3394/10000000 := by
  by_cases h0 : L = 0
  · subst L;norm_num
  have hp : ∀ i < L, 0 < x i := fun i h => lt_of_lt_of_le (by positivity) (hx i h)
  have hz : 1/(x L:ℚ) ≤ 1/(2:ℚ)^126 := by
    have h : x (L-1) ≤ 2*x L := by
      have h := (step_bounds ht (x (L-1))).1
      rw [← hs, Nat.sub_add_cancel (by omega : 1 ≤ L)] at h
      exact h
    have hc : 2^126 ≤ x L := by have := hx (L-1) (by omega); omega
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hc)
  let J := fun i => Nat.log 2 (x i/6)
  have hj : ∀ i < L, 252 ≤ J i := fun i h => (shell_interval (hx i h)).1
  have hu : ∀ i < L, 6*2^(J i) ≤ x i ∧ x i < 12*2^(J i) :=
    fun i h => (shell_interval (hx i h)).2
  let s := (range L).filter (fun i => x i%2=1)
  let p := fun i => x i%3 ≠ 0
  let q := fun i => i+J i < L
  let f := fun i => 1/(x i:ℚ)
  have si : ∀ i ∈ s, i < L ∧ x i%2 = 1 := by simp [s]
  have sm : ∀ i ∈ s.filter p, i < L ∧ x i%2 = 1 := fun i h => si i (mem_filter.mp h).1
  have hbad : (∑ i ∈ s.filter (fun i => ¬p i), f i) ≤ 1/(2:ℚ)^126 := by
    apply threes_sum ht hs
    intro i hi
    have h := si i (mem_filter.mp hi).1
    exact ⟨h.2,not_not.mp (mem_filter.mp hi).2,hx i h.1⟩
  have hb : (∑ i ∈ (s.filter p).filter (fun i => ¬q i), f i) ≤ 4/(2:ℚ)^126 := by
    refine edges_sum (x:=x) (J:=J) (L:=L) ?_ ?_ ?_
    · exact fun i h => ⟨(sm i (mem_filter.mp h).1).1,le_of_not_gt (mem_filter.mp h).2⟩
    · exact fun i h => (hu i (sm i (mem_filter.mp h).1).1).1
    exact fun i h => hj i (sm i (mem_filter.mp h).1).1
  have hg := inner_total ht hs L hp (fresh_inj hs hx he) J 251 le_rfl hj hu
    ((s.filter p).filter q) (fun i h => sm i (mem_filter.mp h).1)
    (fun i h => (mem_filter.mp (mem_filter.mp h).1).2) (fun i h => (mem_filter.mp h).2)
  have hs1 := sum_filter_add_sum_filter_not s p f
  have hs2 := sum_filter_add_sum_filter_not (s.filter p) q f
  have hr := recip_all ht hs L (fun i h => by have := hx i h; omega)
  change (∑ i ∈ (s.filter p).filter q, f i) ≤ _ at hg
  change _ ≤ _ + 13334/10000 * ∑ i ∈ s, f i at hr
  change (∑ i ∈ s, f i) ≤ _
  have hnum := hg.trans (add_le_add le_rfl block_number)
  norm_num at hz hbad hb
  rw [← one_div] at hz
  linarith only [hr,hz,hbad,hb,hnum,hs1,hs2]

-- Adapted to finite ranges from @tharunekam, FleetCertificate.prod_one_add_mul_one_sub_sum.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/23c65262061f201c6ab6737147bce9f34bc30468/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.lean#L3586-L3606 (via LTS Wiki)
lemma prod_one_add_mul_one_sub_sum (x : ℕ → ℚ)
    (nonnegative : ∀ q, 0 ≤ x q) (n : ℕ) :
    (∏ q ∈ range n, (1 + x q)) * (1 - ∑ q ∈ range n, x q) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u := ∑ q ∈ range n, x q
    let p := ∏ q ∈ range n, (1 + x q)
    have hu : 0 ≤ u := sum_nonneg fun q _ => nonnegative q
    have hp : 0 ≤ p := prod_nonneg fun q _ => add_nonneg zero_le_one (nonnegative q)
    have step : (1 + x n) * (1 - (u + x n)) ≤ 1 - u := by
      nlinarith only [sq_nonneg (x n), mul_nonneg (nonnegative n) hu]
    rw [prod_range_succ,sum_range_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left step hp).trans ih

lemma medium_path {x : ℕ → ℕ} {m : ℕ} (hm : m ≤ 65536)
    (hx : ∀ i < m, 2^32 ≤ x i) :
    (∑ i ∈ (range m).filter (fun i => x i%2 = 1), 1/(x i:ℚ)) ≤ 1/65536 := by
  rw [sum_filter]
  refine le_trans (b := ∑ _i ∈ range m, 1/(2:ℚ)^32) ?_ ?_
  · apply sum_le_sum
    intro i h
    split
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hx i (mem_range.mp h))
    positivity
  rw [sum_const,card_range,nsmul_eq_mul]
  have h : (m:ℚ) ≤ 65536 := by exact_mod_cast hm
  norm_num
  linarith

lemma combined_sum {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    {l m : ℕ} (hx : ∀ i < l, 6*2^252 ≤ x i) (he : x l < 6*2^252)
    (hm : m ≤ 65536) (hu : ∀ i < m, 2^32 ≤ x (l+i)) :
    (∑ i ∈ range (l+m), (if x i%2 = 1 then 1/(x i:ℚ) else 0)/3) ≤ 355/3000000 := by
  have h1 := high_path ht hs hx he
  have h2 := medium_path (x:=fun i => x (l+i)) hm hu
  rw [sum_filter] at h1 h2
  rw [← sum_div,sum_range_add]
  linarith

lemma prefix_prod {x : ℕ → ℕ} {k : ℕ}
    (hb : (∑ i ∈ range k, (if x i%2 = 1 then 1/(x i:ℚ) else 0)/3) ≤ 355/3000000) :
    (∏ i ∈ range k, (1 + (if x i%2 = 1 then 1/(x i:ℚ) else 0)/3)) * (1252992/1000000) <
      (2:ℚ)^61/(3^32*993) := by
  let f := fun i => (if x i%2 = 1 then 1/(x i:ℚ) else 0)/3
  let p := ∏ i ∈ range k, (1 + f i)
  have hf : ∀ i, 0 ≤ f i := by intro i;dsimp [f];split <;> positivity
  have hp : 0 ≤ p := prod_nonneg fun i _ => add_nonneg zero_le_one (hf i)
  have hs : 1-355/3000000 ≤ 1-∑ i ∈ range k, f i := sub_le_sub_left hb 1
  have ha : p*(1-355/3000000) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs hp).trans (prod_one_add_mul_one_sub_sum f hf k)
  change p*(1252992/1000000) < _
  linarith

lemma halves_step (x k : ℕ) : halvings x (k+1) =
    halvings (collatzStep x) k + (if x%2=0 then 1 else 0) := by
  unfold halvings
  rw [card_filter,card_filter,sum_range_succ']
  simp only [iterate_succ_apply,iterate_zero_apply]
  rfl

lemma shortcut_pair {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) (he : collatzStep^[k] n = 1)
    (hf : ∀ i < k, collatzStep^[i] n ≠ 1) :
    ∃ j < k, 1 ≤ T n ∧ collatzStep^[j] (T n) = 1 ∧ (∀ i < j, collatzStep^[i] (T n) ≠ 1) ∧
      ((2:ℚ)^halvings n k / (3^(k-halvings n k)*n)) =
      ((2:ℚ)^halvings (T n) j / (3^(j-halvings (T n) j)*(T n))) *
        (1 + (if n%2 = 1 then 1/(n:ℚ) else 0)/3) := by
  have hp := (step_bounds ht n).1
  cases k with
  | zero => omega
  | succ k =>
    by_cases h : n%2=0
    · have ht' : collatzStep n = T n := by simp only [collatzStep,ht,h,if_true]
      refine ⟨k,by omega,by omega,?_,?_,?_⟩
      · rwa [iterate_succ_apply,ht'] at he
      · intro i hi
        simpa only [iterate_succ_apply,ht'] using hf (i+1) (by omega)
      rw [halves_step,if_pos h,ht',Nat.add_sub_add_right,pow_succ]
      have d : (n:ℚ) = 2*T n := by
        exact_mod_cast (show n = 2*T n by rw [ht,if_pos h];omega)
      rw [if_neg (by omega : ¬ n%2=1),d]
      have : 0 < T n := by omega
      field_simp
      ring
    have ha : collatzStep n = 3*n+1 := by rw [collatzStep,if_neg h]
    have hb : collatzStep n%2 = 0 := by omega
    have hc : collatzStep (collatzStep n) = T n := by
      rw [collatzStep,if_pos hb,ht,if_neg h,ha]
    cases k with
    | zero =>
      rw [iterate_succ_apply,iterate_zero_apply] at he
      omega
    | succ j =>
      refine ⟨j,by omega,by omega,?_,?_,?_⟩
      · rwa [iterate_succ_apply,iterate_succ_apply,hc] at he
      · intro i hi
        simpa only [iterate_succ_apply,hc] using hf (i+2) (by omega)
      rw [halves_step,if_neg h,add_zero,halves_step,if_pos hb,hc]
      have hu : halvings (T n) j ≤ j := by
        exact (card_filter_le _ _).trans (by rw [card_range])
      rw [show j.succ.succ - (halvings (T n) j + 1) = j-halvings (T n) j+1 by omega,
          pow_succ,pow_succ (3:ℚ),if_pos (show n%2=1 by omega)]
      have d : 2*(T n:ℚ) = 3*n + 1 := by
        exact_mod_cast (show 2*T n = 3*n+1 by rw [ht,if_neg h];omega)
      have : 0 < T n := by omega
      have : 0 < n := by omega
      field_simp
      linear_combination (norm := ring) d

lemma ordinary_to_shortcut {T : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    {n k : ℕ} (hn : 1 ≤ n) (he : collatzStep^[k] n = 1)
    (hf : ∀ i < k, collatzStep^[i] n ≠ 1) :
    ∃ l, T^[l] n = 1 ∧ (∀ i < l, T^[i] n ≠ 1) ∧
      ((2:ℚ)^halvings n k / (3^(k-halvings n k)*n)) =
      ∏ i ∈ range l, (1 + (if (T^[i] n)%2=1 then 1/((T^[i] n):ℚ) else 0)/3) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases h : k = 0
    · subst k
      rw [iterate_zero_apply] at he
      subst n
      exact ⟨0,by simp,by simp,by simp [halvings]⟩
    obtain ⟨j,hj,htn,ej,fj,eq⟩ := shortcut_pair ht hn (by omega) he hf
    obtain ⟨l,el,fl,eq'⟩ := ih j hj htn ej fj
    refine ⟨l+1,by rwa [iterate_succ_apply],?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact hf 0 (by omega)
      | succ i => rw [iterate_succ_apply];exact fl i (by omega)
    rw [eq,eq',prod_range_succ']
    simp only [iterate_succ_apply,iterate_zero_apply]
    rfl

lemma entry_bound {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i))
    (h2 : ∀ n : ℕ, 2^32 ≤ n → n < 6*2^252 → n%3 ≠ 0 → ∃ k : ℕ, k ≤ 65536 ∧ T^[k] n < 2^32)
    (h3 : ∀ i, x i = 3 ∨ x i%3 ≠ 0) (he : ∃ i, x i = 1) :
    ∃ d, x d < 2^32 ∧
      (∑ i ∈ range d, (if x i%2=1 then 1/(x i:ℚ) else 0)/3) ≤ 355/3000000 := by
  have hh : ∃ i, x i < 6*2^252 := by
    obtain ⟨i,h⟩ := he
    have : 0 < (2:ℕ)^252 := by positivity
    exact ⟨i,by omega⟩
  let l := Nat.find hh
  have hl : x l < 6*2^252 := Nat.find_spec hh
  have hbig : ∀ i < l, 6*2^252 ≤ x i := fun i h => le_of_not_gt (Nat.find_min hh h)
  have ha : ∃ j, j ≤ 65536 ∧ x (l+j) < 2^32 := by
    by_cases h : x l < 2^32
    · exact ⟨0,by decide,h⟩
    obtain ⟨j,hj,hj'⟩ := h2 (x l) (by omega) hl (by have := h3 l;omega)
    exact ⟨j,hj,by rwa [path_iter hs]⟩
  let m := Nat.find ha
  have hm : m ≤ 65536 ∧ x (l+m) < 2^32 := Nat.find_spec ha
  have hu : ∀ i < m, 2^32 ≤ x (l+i) := by
    intro i hi
    exact le_of_not_gt (fun h => Nat.find_min ha hi ⟨le_trans hi.le hm.1,h⟩)
  exact ⟨l+m,hm.2,combined_sum ht hs hbig hl hm.1 hu⟩

lemma end_product {T x : ℕ → ℕ} (ht : ∀ n, T n = if n%2 = 0 then n/2 else (3*n+1)/2)
    (hs : ∀ i, x (i+1) = T (x i)) (hn : 1 ≤ x 0) (h0 : x 0 = 3 ∨ x 0%3 ≠ 0)
    (h1 : ∀ n : ℕ, 1 ≤ n → n < 2^32 → n = 3 ∨ n%3 ≠ 0 → ∃ k : ℕ, k ≤ 2048 ∧ T^[k] n = 1 ∧
      let r := ∏ i ∈ range k, (1 + (if T^[i] n%2 = 1 then 1/((T^[i] n):ℚ) else 0)/3)
      r ≤ 1252992/1000000)
    (h2 : ∀ n : ℕ, 2^32 ≤ n → n < 6*2^252 → n%3 ≠ 0 → ∃ k : ℕ, k ≤ 65536 ∧ T^[k] n < 2^32)
    {r : ℕ} (he : x r = 1) (hf : ∀ i < r, x i ≠ 1) :
    (∏ i ∈ range r, (1 + (if x i%2=1 then 1/(x i:ℚ) else 0)/3)) <
      (2:ℚ)^61/(3^32*993) := by
  have hp : ∀ i, 1 ≤ x i := by
    intro i
    induction i with
    | zero => exact hn
    | succ i ih =>
      have hd := (step_bounds ht (x i)).1
      rw [hs]
      omega
  have h3 : ∀ i, x i = 3 ∨ x i%3 ≠ 0 := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      rw [hs]
      exact .inr ((step_bounds ht _).2.2.2 (by omega))
  obtain ⟨d,hd,hb⟩ := entry_bound ht hs h2 h3 ⟨r,he⟩
  obtain ⟨k,_,hk,htop⟩ := h1 (x d) (hp d) hd (h3 d)
  have hdk : x (d+k) = 1 := by rwa [path_iter hs]
  have hr : r ≤ d+k := le_of_not_gt (fun h => hf (d+k) h hdk)
  let f : ℕ → ℚ := fun i => 1 + (if x i%2=1 then 1/(x i:ℚ) else 0)/3
  have fp : ∀ i, 1 ≤ f i := by
    intro i
    apply le_add_of_nonneg_right
    split <;> positivity
  have fn : ∀ i, 0 ≤ f i := fun i => zero_le_one.trans (fp i)
  have hle : (∏ i ∈ range r, f i) ≤ ∏ i ∈ range (d+k), f i :=
    prod_le_prod_of_subset_of_one_le (range_mono hr) (fun i _ => fn i) (fun i _ _ => fp i)
  apply hle.trans_lt
  rw [prod_range_add]
  have eq : (∏ i ∈ range k, f (d+i)) =
      ∏ i ∈ range k, (1 + (if T^[i] (x d)%2=1 then 1/((T^[i] (x d)):ℚ) else 0)/3) := by
    apply prod_congr rfl
    intro i _
    dsimp [f]
    rw [path_iter hs d]
  rw [eq]
  exact (mul_le_mul_of_nonneg_left htop (prod_nonneg fun i _ => fn i)).trans_lt (prefix_prod hb)

lemma parity_counts (n k : ℕ) : triplings n k = k - halvings n k := by
  have h := card_filter_add_card_filter_not (s:=range k) (fun i => collatzStep^[i] n % 2 = 0)
  have e : (fun i => ¬collatzStep^[i] n % 2 = 0) = (fun i => collatzStep^[i] n % 2 = 1) := by
    funext i; exact propext (by omega)
  simp only [e,card_range] at h
  unfold triplings halvings
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a304524.main := by
  intro h1 h2 n hn k he hf
  have hn1 : 1 ≤ n := hn.one_lt.le
  have h3 : n = 3 ∨ n%3 ≠ 0 := by
    by_cases h : n%3 = 0
    · have := hn.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    exact .inr h
  let T : ℕ → ℕ := fun a => if a%2 = 0 then a/2 else (3*a+1)/2
  have ht : ∀ a, T a = if a%2 = 0 then a/2 else (3*a+1)/2 := fun _ => rfl
  obtain ⟨r,hr,hr',h⟩ := ordinary_to_shortcut ht hn1 he hf
  have hh := end_product ht (x:=fun i => T^[i] n) (fun i => iterate_succ_apply' T i n)
    hn1 h3 h1 h2 hr hr'
  rw [←h] at hh
  have hh' := (Rat.cast_lt (K:=ℝ)).mpr hh
  push_cast at hh'
  unfold res
  rw [parity_counts, mul_comm (n:ℝ)]
  exact hh'

end OMA.R_oeis_a304524_R2
