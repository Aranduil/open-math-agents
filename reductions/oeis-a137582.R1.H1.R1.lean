import OMAReductions.R_oeis_a137582_R1

-- Reduction oeis-a137582.R1.H1.R1 of step oeis-a137582.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a137582_R1_H1_R1

open Finset

/- For j ≥ 16 write M = 2^j and d = 512j. The low 2d significant digits of
any factorial in [M,2M) lie on a grid of step 4^d. For a block with no zero, subtracting
a repunit and taking the nines complement reflects each digit c to 10-c.
Thus the original or the reflected block has digit sum at least 10d.

We bound the exponential moment on every translate of the grid by exposing
two digits at a time. The two hypotheses each concern just one multiplier
in an average that can be evaluated exactly. The factor M allowed over the
mean and the M terms in the sum are both absorbed by (249/250)^d.
The unconditional estimate scaled_exceptions controls all but a fraction
2/M of the full multiplier range. The remaining question concerns multiplier 1. -/

/-- A one-sided comparison at multiplier 1. A is a sum of positive weights
on one dyadic interval. Allow the value to exceed its mean by a factor M. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J,
    let M : ℕ := 2^j
    let d := 512*j
    let X := fun n : ℕ => n.factorial / 10^(n.factorial.factorization 5)
    let A := fun u : ℕ => ∑ n ∈ Ico M (2*M),
      (41/40:ℚ) ^ (Nat.digits 10 ((X n*u)%100^d)).sum
    (25:ℚ)^d * A 1 ≤ (M:ℚ) * ∑ u ∈ range (25^d), A u

/-- The translated weights at multiplier -1 modulo 25^d. The offset b
reflects a nonzero digit a to 10-a on a block without zeros. -/
def H2 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J,
    let M : ℕ := 2^j
    let d := 512*j
    let b := 10*((100^d-1)/9)
    let X := fun n : ℕ => n.factorial / 10^(n.factorial.factorization 5)
    let A := fun u : ℕ => ∑ n ∈ Ico M (2*M),
      (41/40:ℚ) ^ (Nat.digits 10 ((X n*u+b)%100^d)).sum
    (25:ℚ)^d * A (25^d-1) ≤ (M:ℚ) * ∑ u ∈ range (25^d), A u

/-- Split a (possibly zero-padded) lower decimal block into its last digit and the rest. -/
lemma digit_step (x : ℕ) :
    (Nat.digits 10 x).sum = x % 10 + (Nat.digits 10 (x / 10)).sum := by
  by_cases h : x = 0
  · simp [h]
  · rw [Nat.digits_eq_cons_digits_div (by decide) h, List.sum_cons]

lemma rep_exact (k : ℕ) : 9 * ((10^k - 1) / 9) + 1 = 10^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- A zero-free block admits digitwise subtraction of a repunit. -/
lemma no_borrow (x k : ℕ) (hk : k = 0 ∨ 10^k ≤ 10*x)
    (hz : 0 ∉ Nat.digits 10 x) :
    (10^k-1)/9 ≤ x % 10^k ∧
    (Nat.digits 10 (x % 10^k - (10^k-1)/9)).sum + k =
      (Nat.digits 10 (x % 10^k)).sum := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hpow : 0 < 10^k := by positivity
    rw [pow_succ] at hk ⊢
    have hk := hk.resolve_left (by omega)
    have xp : x ≠ 0 := by omega
    rw [Nat.digits_eq_cons_digits_div (by decide) xp, List.mem_cons, not_or] at hz
    have h : (10^k-1)/9 ≤ x / 10 % 10^k ∧
        (Nat.digits 10 (x / 10 % 10^k - (10^k-1)/9)).sum + k =
        (Nat.digits 10 (x / 10 % 10^k)).sum :=
      ih (x/10) (by
        cases k with
        | zero => exact Or.inl rfl
        | succ k => rw [pow_succ] at hk ⊢; omega) hz.2
    have d := Nat.mod_mul_left_div_self x 10 (10^k)
    have r : x % (10^k*10) % 10 = x % 10 :=
      Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)
    have hrep := rep_exact k
    have rep : (10^k*10-1)/9 = 10*((10^k-1)/9)+1 := by omega
    rw [rep]
    obtain ⟨h0,h1⟩ := hz
    constructor
    · omega
    · rw [digit_step, digit_step (x % (10^k*10)),
          show (x % (10^k*10) - (10*((10^k-1)/9)+1)) / 10 =
              x / 10 % 10^k - (10^k-1)/9 by omega, d]
      omega

-- Factorial valuation and stripping arguments adapted from @vick33.
-- Source: reductions/oeis-a137582.R1.lean (split_factorial and inner_of_ending).
/-- Significant part. The window of 2d digits is both present and on the 4^d grid. -/
lemma factorial_grid (n d : ℕ) (hn : 20 ≤ n) (hd : 8*d ≤ n) :
    let t := n.factorial.factorization 5
    let x := n.factorial / 10^t
    n.factorial = 10^t*x ∧ 4^d ∣ x ∧ ¬ 5 ∣ x ∧ 10^(2*d) ≤ x := by
  intro t x
  have p5 : Nat.Prime 5 := by decide
  have z := Nat.factorial_ne_zero n
  have ht : t ≤ n / 4 := Nat.factorization_factorial_le_div_pred p5 n
  have hm := Nat.factorial_dvd_factorial (show 2 * (n/2) ≤ n by omega)
  have hl := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) z).mpr hm 2
  rw [Nat.factorization_factorial_mul Nat.prime_two] at hl
  have d2 := (Nat.prime_two.pow_dvd_iff_le_factorization z).mpr
    (show t+2*d ≤ n.factorial.factorization 2 by omega)
  have d5 := (p5.pow_dvd_iff_le_factorization z).mpr (le_refl t)
  have hh := ((by decide : Nat.Coprime 2 5).pow (t+2*d) t).mul_dvd_of_dvd_of_dvd d2 d5
  have e : 2^(t+2*d)*5^t = 10^t * 4^d := by
    rw [pow_add,pow_mul,show (10:ℕ) = 2*5 by decide,mul_pow]
    ring
  rw [e] at hh
  obtain ⟨a,ha⟩ := hh
  have hx : x = 4^d * a := by
    dsimp [x]
    rw [ha,mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
  have he : n.factorial = 10^t*x := by rw [hx,← mul_assoc,← ha]
  refine ⟨he,⟨a,hx⟩,?_,?_⟩
  · rintro ⟨b,hb⟩
    have aux : 5^(t+1) ∣ n.factorial := by
      refine ⟨2^t*b,?_⟩
      rw [he,hb,show (10:ℕ) = 2*5 by decide,mul_pow,pow_succ]
      ring
    exact (Nat.not_succ_le_self t) ((p5.pow_dvd_iff_le_factorization z).mp aux)
  · have hlow : 10^(t+2*d) ≤ n.factorial := by
      calc
        _ ≤ (n/2+1)^(n-n/2) :=
          (Nat.pow_le_pow_left (by omega : 10 ≤ n/2+1) _).trans
            (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ (n/2).factorial * (n/2+1)^(n-n/2) :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
        _ ≤ (n/2+(n-n/2)).factorial := Nat.factorial_mul_pow_le_factorial
        _ = n.factorial := by rw [Nat.add_sub_of_le (by omega)]
    rw [pow_add,he] at hlow
    exact Nat.le_of_mul_le_mul_left hlow (by positivity)

lemma strip_zeros {n t x : ℕ} (he : n = 10^t*x) (h5 : ¬5 ∣ x)
    (hz : 0 ∉ (Nat.digits 10 n).dropWhile (· = 0)) :
    0 ∉ Nat.digits 10 x := by
  have strip (u : ℕ) (l : List ℕ) :
      (List.replicate u 0 ++ l).dropWhile (· = 0) = l.dropWhile (· = 0) := by
    induction u with
    | zero => simp
    | succ u ih => simp [List.replicate_succ,ih]
  have h0 : x ≠ 0 := fun h => h5 (h.symm ▸ dvd_zero _)
  have hn : ¬decide (x%10=0)=true := by
    simp only [decide_eq_true_eq]
    exact fun h => h5 (dvd_trans (by decide : 5 ∣ 10) (Nat.dvd_iff_mod_eq_zero.mpr h))
  rw [he,Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero h0),strip,
    Nat.digits_eq_cons_digits_div (by decide) h0,List.dropWhile_cons_of_neg (p := fun x : ℕ => decide (x = 0)) hn,
    ← Nat.digits_eq_cons_digits_div (by decide) h0] at hz
  exact hz

lemma complement_sum (k x : ℕ) (h : x < 10^k) :
    (Nat.digits 10 (10^k-1-x)).sum + (Nat.digits 10 x).sum = 9*k := by
  induction k generalizing x with
  | zero => norm_num at h; simp [show x=0 by omega]
  | succ k ih =>
    rw [pow_succ] at h ⊢
    have hp : 0 < 10^k := by positivity
    have hi := ih (x/10) (by omega)
    rw [digit_step,digit_step x,show (10^k*10-1-x)/10 = 10^k-1-x/10 by omega]
    omega

lemma imbalance (x k : ℕ) (hx : 10^k ≤ x) (hz : 0 ∉ Nat.digits 10 x) :
    let z := x % 10^k
    let r := (10^k-1)/9
    let y := 10^k-1-(z-r)
    r ≤ z ∧ ((Nat.digits 10 z).sum ≥ 5*k ∨ (Nat.digits 10 y).sum ≥ 5*k) := by
  intro z r y
  obtain ⟨hr,he⟩ := no_borrow x k (by omega) hz
  have hlt : z < 10^k := Nat.mod_lt x (by positivity)
  have h := complement_sum k (z-r) (by omega)
  change (Nat.digits 10 y).sum + (Nat.digits 10 (z-r)).sum = 9*k at h
  change (Nat.digits 10 (z-r)).sum + k = (Nat.digits 10 z).sum at he
  exact ⟨hr,by omega⟩

lemma pair_digits (x : ℕ) (hx : x < 100) :
    (Nat.digits 10 x).sum = x % 10 + x / 10 := by
  rw [digit_step x,digit_step (x/10),show x/10/10=0 by omega,
    Nat.mod_eq_of_lt (by omega : x / 10 < 10)]
  simp

lemma pair_split (x : ℕ) :
    (Nat.digits 10 x).sum =
      (Nat.digits 10 (x%100)).sum + (Nat.digits 10 (x/100)).sum := by
  rw [pair_digits (x%100) (by omega),digit_step x,digit_step (x/10),show x/10/10=x/100 by omega]
  omega

/-- The map i ↦ x*i+a visits every residue on the translated grid exactly once. -/
lemma affine_grid (d x a : ℕ) (hx : 4^d ∣ x) (h5 : ¬ 5 ∣ x) (f : ℕ → ℚ) :
    (∑ i ∈ range (25^d), f ((x*i+a)%100^d)) =
    ∑ i ∈ range (25^d), f (4^d*i+a%4^d) := by
  obtain ⟨v,rfl⟩ := hx
  have h5v : ¬ 5 ∣ v := fun h => h5 (dvd_mul_of_dvd_right h _)
  have hc : Nat.Coprime (25^d) v :=
    ((((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5v).pow_left 2).pow_left d)
  let g (i : ℕ) := (v*i+a/4^d)%25^d
  have gi : Set.InjOn g ↑(range (25^d)) := by
    intro i hi j hj hij
    have h : v*i+a/4^d ≡ v*j+a/4^d [MOD 25^d] := hij
    have h' := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h
    exact (Nat.ModEq.cancel_left_of_coprime hc h').eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have ge : (range (25^d)).image g = range (25^d) := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    · exact (card_image_iff.mpr gi).ge
  have hg (i : ℕ) : (4^d*v*i+a)%100^d = 4^d*g i+a%4^d := by
    rw [show (100:ℕ)^d = 4^d*25^d by rw [← mul_pow]; rfl,mul_assoc]
    have h := Nat.div_add_mod ((4^d*(v*i)+a)%(4^d*25^d)) (4^d)
    rw [Nat.mod_mul_right_div_self,Nat.mul_add_div (by positivity),
      Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mul_add_mod] at h
    exact h.symm
  calc
    _ = ∑ i ∈ (range (25^d)).image g, f (4^d*i+a%4^d) := by
      rw [sum_image gi]
      exact sum_congr rfl fun i _ => congrArg f (hg i)
    _ = _ := by rw [ge]

/-- The 25 continuations run through one residue class mod 4 in the next two places. -/
lemma pair_perm (d a : ℕ) (f : ℕ → ℚ) :
    (∑ i ∈ range 25, f ((4^(d+1)*i+a)%100)) =
    ∑ i ∈ range 25, f (4*i+a%4) := by
  have h : ¬ 5 ∣ 4^(d+1) :=
    fun hh => (by decide : ¬ 5 ∣ 4) ((by decide : Nat.Prime 5).dvd_of_dvd_pow hh)
  simpa only [pow_one] using affine_grid 1 (4^(d+1)) a
    (pow_dvd_pow 4 (by omega)) h f

lemma grid_enumerate (d : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range (25^(d+1)), f j) =
    ∑ i ∈ range 25, ∑ y ∈ range (25^d), f (25*y+i) := by
  rw [pow_succ]
  have h : (∑ p ∈ range 25 ×ˢ range (25^d), f (25*p.2+p.1)) =
      ∑ j ∈ range (25^d*25), f j := by
    refine sum_bij (fun p _ => 25*p.2+p.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp only [mem_product, mem_range]; intros; omega
    · rintro ⟨i,u⟩ hi ⟨j,v⟩ hj e
      simp only [mem_product,mem_range,Prod.mk.injEq] at *
      omega
    · intro j hj
      rw [mem_range] at hj
      refine ⟨(j%25,j/25),?_,by dsimp; omega⟩
      simp only [mem_product,mem_range]
      omega
  rw [sum_product] at h
  exact h.symm

set_option maxHeartbeats 3000000 in
lemma pair_moment (r : ℕ) (hr : r < 4) :
    (∑ i ∈ range 25, (41/40:ℚ)^((Nat.digits 10 (4*i+r)).sum)) ≤
      (249/10:ℚ) * (41/40:ℚ)^10 := by
  have h : (∑ i ∈ range 25, (41/40:ℚ)^((Nat.digits 10 (4*i+r)).sum)) =
      ∑ i ∈ range 25, (41/40:ℚ)^((4*i+r)%10+(4*i+r)/10) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [pair_digits _ (by omega)]
  rw [h]
  interval_cases r <;> norm_num [Finset.sum_range_succ]

/-- An exponential moment bound uniform in every offset on the decimal grid. -/
lemma grid_moment (d a : ℕ) (ha : a < 4^d) :
    (∑ i ∈ range (25^d), (41/40:ℚ) ^ (Nat.digits 10 (4^d*i+a)).sum) ≤
      (249/10:ℚ)^d * (41/40:ℚ)^(10*d) := by
  induction d generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [this]
  | succ d ih =>
    rw [grid_enumerate]
    let f (x : ℕ) := (41/40:ℚ) ^ (Nat.digits 10 x).sum
    let b (i : ℕ) := 4^(d+1)*i+a
    calc
      _ ≤ ∑ i ∈ range 25, f (b i % 100) *
          ((249/10:ℚ)^d * (41/40:ℚ)^(10*d)) := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        have hlt : b i < 4^d * 100 := by
          have h := Nat.mul_le_mul_left (4^(d+1)) (show i+1 ≤ 25 by omega)
          dsimp [b]
          rw [Nat.mul_succ] at h
          rw [pow_succ] at h ha ⊢
          omega
        have aux (y : ℕ) : f (4^(d+1)*(25*y+i)+a) =
            f (b i%100) * f (4^d*y+b i/100) := by
          have e : 4^(d+1)*(25*y+i)+a = 100*(4^d*y)+b i := by
            dsimp [b]
            rw [pow_succ]
            ring
          dsimp only [f]
          rw [pair_split (4^(d+1)*(25*y+i)+a),e,pow_add,
            show (100*(4^d*y)+b i)%100 = b i%100 by omega,
            show (100*(4^d*y)+b i)/100 = 4^d*y+b i/100 by omega]
        change ∑ y ∈ range (25^d), f (4^(d+1)*(25*y+i)+a) ≤ _
        simp_rw [aux]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih (b i/100) (by omega)) (by unfold f; positivity)
      _ ≤ ((249/10:ℚ)*(41/40:ℚ)^10) * ((249/10:ℚ)^d * (41/40:ℚ)^(10*d)) := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        change (∑ i ∈ range 25, f ((4^(d+1)*i+a)%100)) ≤ _
        rw [pair_perm]
        exact pair_moment _ (by omega)
      _ = _ := by rw [mul_add,mul_one,pow_add,pow_succ]; ring

/-- Large digit sums cover at most (249/250)^d of any given grid. -/
lemma heavy_sparse (d a : ℕ) (ha : a < 4^d) :
    (((range (25^d)).filter fun i => 10*d ≤ (Nat.digits 10 (4^d*i+a)).sum).card : ℚ)
      ≤ (249/10:ℚ)^d := by
  let s := (range (25^d)).filter fun i => 10*d ≤ (Nat.digits 10 (4^d*i+a)).sum
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < (41/40:ℚ)^(10*d) by positivity)
  calc
    _ = ∑ _i ∈ s, (41/40:ℚ)^(10*d) := by simp [s]
    _ ≤ ∑ i ∈ s, (41/40:ℚ)^(Nat.digits 10 (4^d*i+a)).sum := by
      refine sum_le_sum fun i hi => ?_
      exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp hi).2
    _ ≤ ∑ i ∈ range (25^d), (41/40:ℚ)^(Nat.digits 10 (4^d*i+a)).sum := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by positivity
    _ ≤ _ := grid_moment d a ha

lemma dyadic_saving (j : ℕ) (hj : 0 < j) :
    ((2^j : ℕ) : ℚ)^2 * (249/10:ℚ)^(512*j) < (25:ℚ)^(512*j) := by
  have hs : (2:ℚ)^2 * (249/10:ℚ)^512 < 25^512 := by
    have h32 : (113/100:ℚ) * (249/10:ℚ)^32 < 25^32 := by norm_num
    have h16 := pow_lt_pow_left₀ h32 (by positivity) (show 16 ≠ 0 by decide)
    rw [mul_pow,← pow_mul,← pow_mul] at h16
    exact lt_trans (mul_lt_mul_of_pos_right
      (show (2:ℚ)^2 < (113/100:ℚ)^16 by norm_num) (by positivity)) h16
  push_cast
  rw [pow_mul,pow_mul,← pow_mul,mul_comm j, pow_mul,← mul_pow]
  exact pow_lt_pow_left₀ hs (by norm_num) (by omega)

lemma mass_bound (j a : ℕ) (hj : 0 < j) (ha : a < 4^(512*j))
    (f : ℕ → ℕ) (m : ℕ) (hm : m ∈ Ico (2^j) (2*2^j))
    (hc : (25:ℚ)^(512*j) * (∑ n ∈ Ico (2^j) (2*2^j),
        (41/40:ℚ) ^ (Nat.digits 10 (f n)).sum) ≤
      ((2^j : ℕ) : ℚ)^2 * ∑ i ∈ range (25^(512*j)),
        (41/40:ℚ) ^ (Nat.digits 10 (4^(512*j)*i+a)).sum) :
    (Nat.digits 10 (f m)).sum < 10*(512*j) := by
  by_contra! hh
  have hle : (41/40:ℚ)^(10*(512*j)) ≤ ∑ n ∈ Ico (2^j) (2*2^j),
      (41/40:ℚ) ^ (Nat.digits 10 (f n)).sum :=
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) hh).trans
      (single_le_sum (f := fun n => (41/40:ℚ) ^ (Nat.digits 10 (f n)).sum)
        (fun _ _ => by positivity) hm)
  have h := (mul_le_mul_of_nonneg_left hle (by positivity : (0:ℚ) ≤ 25^(512*j))).trans
    (hc.trans (mul_le_mul_of_nonneg_left (grid_moment _ a ha) (by positivity)))
  rw [← mul_assoc (_ : ℚ) ((249/10:ℚ)^(512*j))] at h
  exact ((mul_lt_mul_of_pos_right (dyadic_saving j hj)
    (show (0:ℚ) < (41/40:ℚ)^(10*(512*j)) by positivity)).not_ge h)

lemma width_bound (j : ℕ) (hj : 16 ≤ j) : 8*(512*j) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

/-- At most a 1/M fraction of multipliers can fail either individual comparison. -/
lemma few_large (N M : ℕ) (A : ℕ → ℚ) (ha : ∀ u, 0 < A u) (hn : 0 < N) :
    M * ((range N).filter fun u => (M:ℚ) * (∑ v ∈ range N, A v) < (N:ℚ)*A u).card ≤ N := by
  let S := ∑ v ∈ range N, A v
  let B := (range N).filter fun u => (M:ℚ)*S < (N:ℚ)*A u
  have hs : 0 < S := sum_pos (fun i _ => ha i) (nonempty_range_iff.mpr hn.ne')
  have h : (M:ℚ) * B.card * S ≤ (N:ℚ)*S := by
    calc
      _ = ∑ _u ∈ B, (M:ℚ)*S := by simp; ring
      _ ≤ ∑ u ∈ B, (N:ℚ)*A u :=
        sum_le_sum (fun _ hu => (mem_filter.mp hu).2.le)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun i _ _ => (ha i).le)) (by positivity)
  change M*B.card ≤ N
  exact_mod_cast (le_of_mul_le_mul_right h hs)

lemma multiplier_mean (j a : ℕ) (hj : 16 ≤ j) (w : ℕ → ℚ) :
    let d := 512*j
    let M : ℕ := 2^j
    let X := fun n : ℕ => n.factorial / 10^(n.factorial.factorization 5)
    (∑ u ∈ range (25^d), ∑ n ∈ Ico M (2*M), w ((X n*u+a)%100^d)) =
      (M:ℚ) * ∑ i ∈ range (25^d), w (4^d*i+a%4^d) := by
  intro d M X
  rw [sum_comm]
  have h (n : ℕ) (hn : n ∈ Ico M (2*M)) :
      (∑ u ∈ range (25^d), w ((X n*u+a)%100^d)) =
        ∑ i ∈ range (25^d), w (4^d*i+a%4^d) := by
    have hd : 8*d ≤ n := (width_bound j hj).trans (mem_Ico.mp hn).1
    obtain ⟨_,h4,h5,_⟩ := factorial_grid n d (by dsimp [d] at hd; omega) hd
    exact affine_grid d _ a h4 h5 w
  rw [sum_congr rfl h,sum_const,Nat.card_Ico,show 2*M-M=M by omega,nsmul_eq_mul]

lemma tested_multiplier (j a u : ℕ) (hj : 16 ≤ j)
    (m : ℕ) (hm : m ∈ Ico (2^j) (2*2^j)) :
    let d := 512*j
    let M : ℕ := 2^j
    let X := fun n : ℕ => n.factorial / 10^(n.factorial.factorization 5)
    let A := fun v : ℕ => ∑ n ∈ Ico M (2*M),
      (41/40:ℚ) ^ (Nat.digits 10 ((X n*v+a)%100^d)).sum
    (25:ℚ)^d * A u ≤ (M:ℚ) * (∑ v ∈ range (25^d), A v) →
      (Nat.digits 10 ((X m*u+a)%100^d)).sum < 10*d := by
  intro d M X A h
  apply mass_bound j (a%4^d) (by omega) (Nat.mod_lt _ (by positivity))
    (fun n => (X n*u+a)%100^d) m hm
  have hsum := multiplier_mean j a hj (fun t => (41/40:ℚ) ^ (Nat.digits 10 t).sum)
  change (∑ v ∈ range (25^d), A v) =
      (M:ℚ) * ∑ i ∈ range (25^d), (41/40:ℚ) ^ (Nat.digits 10 (4^d*i+a%4^d)).sum at hsum
  rw [hsum,← mul_assoc (M:ℚ),← pow_two] at h
  exact h

lemma reflect_block (d x u v : ℕ) (huv : u+v=25^d) (hx : 4^d ∣ x) (hr : (100^d-1)/9 ≤ x*u % 100^d) :
    (x*v+10*((100^d-1)/9)) % 100^d =
      100^d-1-(x*u%100^d-(100^d-1)/9) := by
  let z := x*u%100^d
  let b := 10*((100^d-1)/9)
  have hrp := rep_exact (2*d)
  rw [pow_mul,show (10:ℕ)^2=100 by decide] at hrp
  have hlt : z < 100^d := Nat.mod_lt _ (by positivity)
  have he : x * 25^d ≡ 0 [MOD 100^d] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [show (100:ℕ)^d = 4^d*25^d by rw [← mul_pow]; rfl]
    exact Nat.mul_dvd_mul hx dvd_rfl
  have hz : x*u ≡ z [MOD 100^d] := (Nat.mod_modEq _ _).symm
  have hb : x*v+b ≡ b-z [MOD 100^d] := by
    apply Nat.ModEq.add_left_cancel hz
    rw [Nat.add_sub_of_le (show z ≤ b by dsimp [b]; omega),← add_assoc,
        show x*u+x*v = x*25^d by rw [← mul_add,huv]]
    simpa using he.add_right b
  change (x*v+b)%100^d = (b-z)%100^d at hb
  change (x*v+b)%100^d = 100^d-1-(z-(100^d-1)/9)
  change (100^d-1)/9 ≤ z at hr
  rw [hb,Nat.mod_eq_of_lt (by dsimp [b]; omega)]
  dsimp [b]
  omega

/-- If the two multiplier tests pass, an inner zero is forced simultaneously
for all the scaled factorials in the interval. -/
lemma common_multiplier (j u v : ℕ) (hj : 16 ≤ j)
    (hu : ¬ 5 ∣ u) (huv : u+v=25^(512*j)) :
    let d := 512*j
    let M : ℕ := 2^j
    let b := 10*((100^d-1)/9)
    let X := fun n : ℕ => n.factorial / 10^(n.factorial.factorization 5)
    let A := fun a w : ℕ => ∑ n ∈ Ico M (2*M),
      (41/40:ℚ) ^ (Nat.digits 10 ((X n*w+a)%100^d)).sum
    (25:ℚ)^d * A 0 u ≤ (M:ℚ) * (∑ w ∈ range (25^d), A 0 w) →
    (25:ℚ)^d * A b v ≤ (M:ℚ) * (∑ w ∈ range (25^d), A b w) →
    ∀ m ∈ Ico M (2*M), 0 ∈ (Nat.digits 10 (m.factorial*u)).dropWhile (· = 0) := by
  intro d M b X A ca cb m hm
  have hd : 8*d ≤ m := (width_bound j hj).trans (mem_Ico.mp hm).1
  obtain ⟨he,hdvd,h5,hx⟩ := factorial_grid m d (by dsimp [d] at hd; omega) hd
  have hA := tested_multiplier j 0 u hj m hm ca
  have hB := tested_multiplier j b v hj m hm cb
  rw [add_zero] at hA
  by_contra hn
  have hmul : m.factorial*u = 10^(m.factorial.factorization 5)*(X m*u) := by
    calc
      _ = (10^(m.factorial.factorization 5)*X m)*u := congrArg (· * u) he
      _ = _ := mul_assoc _ _ _
  have h5u : ¬5 ∣ X m*u := fun h => ((by decide : Nat.Prime 5).dvd_mul.mp h).elim h5 hu
  have up : 0 < u := Nat.pos_of_ne_zero fun h => hu (h.symm ▸ dvd_zero _)
  obtain ⟨hlo,hs⟩ := imbalance (X m*u) (2*d) (hx.trans (Nat.le_mul_of_pos_right _ up))
    (strip_zeros hmul h5u hn)
  rw [pow_mul,show (10:ℕ)^2=100 by decide] at hlo hs
  change (Nat.digits 10 ((X m*v+10*((100^d-1)/9))%100^d)).sum < 10*d at hB
  rw [reflect_block d (X m) u v huv hdvd hlo] at hB
  change (Nat.digits 10 (X m*u%100^d)).sum < 10*d at hA
  omega

/-- Unconditional interval estimate. Except for at most 2/M of the possible
multipliers u (counting against the entire residue system), every u coprime
to five gives an inner zero throughout the dyadic interval. -/
lemma scaled_exceptions (j : ℕ) (hj : 16 ≤ j) :
    let M : ℕ := 2^j
    let N : ℕ := 25^(512*j)
    M * ((range N).filter fun u => ¬ 5 ∣ u ∧
      ∃ m ∈ Ico M (2*M), 0 ∉ (Nat.digits 10 (m.factorial*u)).dropWhile (· = 0)).card ≤
        2*N := by
  intro M N
  let d := 512*j
  let b := 10*((100^d-1)/9)
  let X := fun n : ℕ => n.factorial / 10^(n.factorial.factorization 5)
  let A := fun a w : ℕ => ∑ n ∈ Ico M (2*M),
    (41/40:ℚ) ^ (Nat.digits 10 ((X n*w+a)%100^d)).sum
  let S := fun a => (range N).filter fun u =>
    (M:ℚ) * (∑ w ∈ range N, A a w) < (N:ℚ) * A a u
  have card (a : ℕ) : M * (S a).card ≤ N := by
    refine few_large N M (A a) (fun u => ?_) (by unfold N; positivity)
    have hm : 0 < M := by unfold M; positivity
    exact sum_pos (fun _ _ => by positivity) ⟨M,mem_Ico.mpr (by omega)⟩
  let E := (range N).filter fun u => ¬ 5 ∣ u ∧
    ∃ m ∈ Ico M (2*M), 0 ∉ (Nat.digits 10 (m.factorial*u)).dropWhile (· = 0)
  have sub : E ⊆ S 0 ∪ (S b).image (fun v => N-v) := by
    intro u hu
    obtain ⟨huN,h5,m,hm,hn⟩ := mem_filter.mp hu
    rw [mem_range] at huN
    have hp : 0 < u := Nat.pos_of_ne_zero fun h => h5 (h.symm ▸ dvd_zero _)
    have transfer (a w : ℕ) (hw : w < N) (hh : w ∉ S a) :
        (25:ℚ)^d * A a w ≤ (M:ℚ)*(∑ v ∈ range N, A a v) := by
      have e : (N:ℚ) = (25:ℚ)^d := by dsimp [N,d]; push_cast; rfl
      rw [← e]
      exact le_of_not_gt fun h => hh (mem_filter.mpr ⟨mem_range.mpr hw,h⟩)
    rw [mem_union]
    by_cases h0 : u ∈ S 0
    · exact Or.inl h0
    by_cases h1 : N-u ∈ S b
    · exact Or.inr (mem_image.mpr ⟨N-u,h1,by omega⟩)
    have eq : u + (N-u) = N := by omega
    exact (hn (common_multiplier j u (N-u) hj h5 eq (transfer 0 u huN h0)
      (transfer b (N-u) (by omega) h1) m hm)).elim
  calc
    M * E.card ≤ M * ((S 0).card + (S b).card) := by
      apply Nat.mul_le_mul_left
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _))
    _ ≤ 2*N := by rw [mul_add]; exact (Nat.add_le_add (card 0) (card b)).trans_eq (two_mul N).symm

lemma eventual_zero (h₁ : H1) (h₂ : H2) :
    ∃ N, ∀ m : ℕ, N ≤ m →
        0 ∈ (Nat.digits 10 m.factorial).dropWhile (· = 0) := by
  obtain ⟨J₁,h₁⟩ := h₁
  obtain ⟨J₂,h₂⟩ := h₂
  let J := max 16 (max J₁ J₂)
  refine ⟨2^J,?_⟩
  intro m hm
  have mp : 0 < m := lt_of_lt_of_le (by positivity) hm
  let j := Nat.log 2 m
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) hm
  have hj' : 16 ≤ j := by dsimp [J] at hj; omega
  have jm : 2^j ≤ m := Nat.pow_log_le_self 2 (by omega)
  have mj : m < 2*2^j := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) m
  have hi : m ∈ Ico (2^j) (2*2^j) := mem_Ico.mpr ⟨jm,mj⟩
  have hq : 0 < (25:ℕ)^(512*j) := by positivity
  have h := common_multiplier j 1 (25^(512*j)-1) hj' (by decide) (by omega)
  have ha := h₁ j (by dsimp [J] at hj; omega)
  have hb := h₂ j (by dsimp [J] at hj; omega)
  simpa only [mul_one] using h (by simpa only [add_zero] using ha) hb m hi

theorem main : H1 → H2 → OMA.R_oeis_a137582_R1.H1 := by
  intro h₁ h₂
  obtain ⟨N,hN⟩ := eventual_zero h₁ h₂
  unfold OMA.R_oeis_a137582_R1.H1
  apply Set.finite_iff_bddAbove.mpr
  refine ⟨N, fun n hn => ?_⟩
  by_contra! h
  exact hn.2 (hN (n+1) (by omega))

end OMA.R_oeis_a137582_R1_H1_R1
