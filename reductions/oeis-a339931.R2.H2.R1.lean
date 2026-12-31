import OMAReductions.R_oeis_a339931_R2

-- Reduction oeis-a339931.R2.H2.R1 of step oeis-a339931.R2.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A339931
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/398311
-- Credit: @xterLeVrai, @Interne52105110, @RoaringRagnar, @Antamansid
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e498e5ca764efb2e3f4c4499d6f12aaa1ee6bca3/reductions/oeis-a364197.R1.lean#L168-L245
-- Credit: @Qwert-ly
-- Source: https://github.com/PythonProgrammer77/open-math-agents/blob/6ac2ab1d841e75179597604fd2c55971d89af18f/reductions/oeis-a364197.R1.H2.R1.lean
-- Credit: @PythonProgrammer77

/-!
# A339931 and the lower tail in a terminal window

The sibling upper-tail test already implies the lower-tail test.
In fact, eventually the low set is empty. The key is a uniform upper
estimate with an additive error measured at the end of the prefix.
A second route recovers that estimate from two one-sided bounds on
the sum of the running maxima sampled at times 9k³.

The table identities and edge inequality come from the parent reduction.
We adapt the reverse bound for A364197 to a lag of four with truncated
subtraction, and reuse the forward difference argument from PR 406974.
-/

namespace OMA.R_oeis_a339931_R2_H2_R1
open OMA.S_oeis_a339931 Finset Filter

private lemma table_len (n : ℕ) : (table n).length = n+4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

private lemma entry (s t i : ℕ) (hst : s ≤ t) (hi : i < s+4) :
    (table t).getD i 0 = (table s).getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    change ((table t) ++ [_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

private lemma last_at (j : ℕ) : (table j).getLastD 0 = a (j+4) := by
  unfold a
  rw [entry j (j+4) (j+4-1) (by omega) (by omega)]
  have hlen := table_len j
  cases h : table j with
  | nil => simp [h] at hlen
  | cons x xs =>
    simp [h] at hlen
    rw [show j+4-1 = xs.length by omega]
    simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]


private lemma back (n : ℕ) (hn : 4 ≤ n) : a (n+1) = a (n - 3 - a n ^ 2 - 1 + 1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let i := 4+j-3-a (4+j)^2-1
  have hi : i < j+4 := by dsimp [i]; omega
  have hp : 4 + j - 3 - a (4 + j) ^ 2 - 1 + 1 = i+1 := rfl
  have ia : a (i+1) = (table j).getD i 0 := by
    unfold a
    simp only [Nat.add_sub_cancel]
    rcases le_total (i+1) j with h | h
    · exact (entry (i+1) j i h (by omega)).symm
    · exact entry j (i+1) i h hi
  rw [hp,ia]
  unfold a
  rw [entry (j+1) (4+j+1) (4+j+1-1) (by omega) (by omega)]
  change ((table j) ++ [_]).getD (4+j+1-1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [table_len]; omega),table_len]
  simp only [show 4+j+1-1-(j+4)=0 by omega, List.getD_cons_zero]
  rw [last_at, show j+4=4+j by omega]

private lemma edge {j : ℕ} (hj : 4 < j) :
    ∃ p < j, a j = a p + 1 ∧ j ≤ p + (a (j-1))^2 + 4 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  refine ⟨n - 3 - a n ^ 2 - 1 + 1, by omega, back n (by omega), ?_⟩
  simp only [Nat.succ_sub_one]
  omega

lemma cubing : StrictMono fun x : ℝ => x ^ 3 :=
  (show Odd 3 by decide).strictMono_pow

lemma root_cube (n : ℕ) :
    ((3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ 3 = 3 * n := by
  rw [one_div]
  exact Real.rpow_inv_natCast_pow (n := 3) (by positivity) (by decide)

/-- On sufficiently large scales, moving along a lookup edge costs at most 1 + δ
in the cube-root coordinate. -/
lemma root_step {u v L δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 ≤ L)
    (hfar : 8*(L+1) ≤ δ*u)
    (h : u^3 - v^3 ≤ 3*((u+L)^2+1)) : u ≤ v + (1+δ) := by
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ δ*u) hd
  have hul : L + 1 ≤ u := by nlinarith
  have hc : 3*((u+L)^2+1) ≤ u^3 - (u - (1+δ))^3 := by
    have hmul := mul_le_mul_of_nonneg_right hfar hu
    have hsq : δ^2*u ≤ u := by
      nlinarith [mul_le_mul_of_nonneg_right (show δ^2 ≤ 1 by nlinarith) hu]
    have hlin := mul_le_mul_of_nonneg_right hd' hu
    have hp := mul_le_mul_of_nonneg_left hul hl
    nlinarith [show 0 ≤ δ^3 by positivity]
  have hp : u - (1+δ) ≤ v := cubing.le_iff_le.mp (by linarith)
  linarith

section
variable {R : ℕ → ℝ} (hR : ∀ n : ℕ, R n ^ 3 = 3 * n)
include hR

lemma root_nonneg (n : ℕ) : 0 ≤ R n :=
  cubing.le_iff_le.mp (by rw [hR]; simp)

lemma root_mono : Monotone R := by
  intro m n h
  apply cubing.le_iff_le.mp
  rw [hR, hR]
  gcongr

lemma root_top : Tendsto R atTop atTop := by
  apply tendsto_atTop.2
  intro y
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (y^3))] with n hn
  apply cubing.le_iff_le.mp
  rw [hR]
  linarith [show 0 ≤ (n : ℝ) by positivity]

lemma reverse_bound {δ L : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1) (hl : 0 ≤ L)
    (N : ℕ) (hupper : ∀ i ≤ N, (a i : ℝ) + 2 ≤ R i + L) :
    R N ≤ (1+δ)*(a N:ℝ) + 8*(L+1)/δ := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hsmall : R N ≤ 8*(L+1)/δ
    · exact hsmall.trans (le_add_of_nonneg_left (by positivity))
    have hfar : 8*(L+1) ≤ δ*R N := by
      have hh := (div_lt_iff₀ hd).mp (lt_of_not_ge hsmall)
      linarith

    have hn : 4 < N := by
      by_contra! hle
      have hm : (N : ℝ) ≤ 4 := by exact_mod_cast hle
      have hu : R N ≤ 3 := cubing.le_iff_le.mp (by rw [hR]; linarith)
      nlinarith [root_nonneg hR N]
    obtain ⟨p,hp,hlookup,hgap⟩ := edge hn
    have hind := ih p hp (fun j hj => hupper j (by omega))
    have hu : (a (N-1) : ℝ) + 2 ≤ R N + L :=
      (hupper (N-1) (by omega)).trans (add_le_add_left (root_mono hR (Nat.sub_le N 1)) L)
    have hi : (N : ℝ) ≤ p + (a (N-1) : ℝ)^2 + 4 := by exact_mod_cast hgap
    have hcost : R N ^3 - R p ^3 ≤ 3*((R N + L)^2+1) := by
      rw [hR, hR]
      linarith [pow_le_pow_left₀ (by positivity) hu 2, show 0 ≤ (a (N-1):ℝ) by positivity]
    have hedge := root_step hd hd' hl hfar hcost
    rw [hlookup, Nat.cast_add_one]
    linarith

end

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (3-ε) * (n:ℝ)^2 ≤
        2 * ∑ k ∈ range n, (((range (9*k^3+1)).sup a : ℕ) : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      2 * (∑ k ∈ range n, (((range (9*k^3+1)).sup a : ℕ) : ℝ)) ≤
        (3+ε) * (n:ℝ)^2

lemma difference (b : ℕ → ℝ) (hb : Monotone b) (n k : ℕ) :
    (k:ℝ)*b n ≤ (∑ j ∈ range (n+k), b j) - ∑ j ∈ range n, b j := by
  rw [sum_range_add, add_sub_cancel_left]
  simpa using sum_le_sum (s := range k) (f := fun _ => b n)
    (g := fun i => b (n+i)) (fun i _ => hb (Nat.le_add_right n i))

lemma slope {x y z d : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hd : 0 < d)
    (lo : d*x ≤ y) (hi : y ≤ 2*d*x) (small : y ≤ x)
    (cost : 2*y*z ≤ (3+d^2)*(x+y)^2 - (3-d^2)*x^2) : z ≤ (3+6*d)*x := by
  have e₁ := mul_le_mul_of_nonneg_left (show (x+y)^2 ≤ 4*x^2 by nlinarith) (sq_nonneg d)
  have e₂ := mul_le_mul_of_nonneg_left lo (mul_nonneg hd.le hx)
  have e₃ := mul_le_mul_of_nonneg_right hi hy.le
  apply le_of_mul_le_mul_left _ (show 0 < 2*y by positivity)
  nlinarith only [e₁, e₂, e₃, cost, mul_nonneg (mul_nonneg hd.le hx) hy.le]

lemma sample_bound (b : ℕ → ℝ) (hb : Monotone b)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/2)
    (low : ∀ᶠ n : ℕ in atTop, (3-d^2)*(n:ℝ)^2 ≤ 2 * ∑ i ∈ range n, b i)
    (high : ∀ᶠ n : ℕ in atTop, 2 * (∑ i ∈ range n, b i) ≤ (3+d^2)*(n:ℝ)^2) :
    ∀ᶠ n : ℕ in atTop, b n ≤ (3+6*d)*(n:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 high
  filter_upwards [low, eventually_ge_atTop N, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/d))] with n hl hn hx
  let k := ⌊d*(n:ℝ)⌋₊ + 1
  have ha : 1 ≤ d*n := by linarith [(div_le_iff₀ hd).mp hx]
  have hk : d*n < (k:ℝ) := by simpa [k] using Nat.lt_floor_add_one (d*(n:ℝ))
  have hb' : (k:ℝ) ≤ 2*d*n := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ d*(n:ℝ) by linarith)]
  refine slope (by positivity) (by linarith) hd hk.le hb' ?_ ?_
  · nlinarith [show 0 ≤ (n:ℝ) by positivity]
  · have hu := hN (n+k) (by omega)
    rw [Nat.cast_add] at hu
    linarith [difference b hb n k]

lemma control (hl : H1) (hu : H2)
    {R : ℕ → ℝ} (hr : ∀ i : ℕ, R i ^ 3 = 3 * i) {η : ℝ} (he : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℝ, 0 ≤ L ∧ L+1 ≤ η * R n ∧
      ∀ i ≤ n, (a i : ℝ) ≤ R i + L := by
  let d := min (η/4) (1/2)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1/2 := min_le_right _ _
  have hd'' : 4*d ≤ η := by linarith [show d ≤ η/4 from min_le_left _ _]
  let b := fun k : ℕ => (((range (9*k^3+1)).sup a : ℕ) : ℝ)
  have hb : Monotone b := by
    intro x y h
    have hxy : 9*x^3+1 ≤ 9*y^3+1 := by gcongr
    unfold b
    exact_mod_cast (Finset.sup_mono (f := a) (range_mono hxy))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (sample_bound b hb hd hd'
    (hl _ (pow_pos hd 2)) (hu _ (pow_pos hd 2)))
  let C : ℝ := (3+6*d)*((N:ℝ)+1)
  filter_upwards [(root_top hr).eventually (eventually_ge_atTop ((C+1)/(2*d)))] with n hn
  have hC : C + 1 ≤ 2*d*R n := by
    linarith [(div_le_iff₀ (show 0 < 2*d by positivity)).mp hn]
  have rn := root_nonneg hr n
  refine ⟨2*d*R n + C, by unfold C; positivity, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hd'' rn]
  intro i hi
  let k := N + ⌊R i / 3⌋₊ + 1
  have ri := root_nonneg hr i
  have lk : R i ≤ 3*(k:ℝ) := by
    simp only [k,Nat.cast_add,Nat.cast_one]
    linarith [Nat.lt_floor_add_one (R i/3), show 0 ≤ (N:ℝ) by positivity]
  have uk : (k:ℝ) ≤ N + R i / 3 + 1 := by
    simp only [k,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ R i / 3 by positivity)]
  have hix : i ≤ 9*k^3 := by
    have h := cubing.monotone lk
    rw [hr] at h
    exact_mod_cast (show (i:ℝ) ≤ 9*(k:ℝ)^3 by linarith)
  have ham : (a i:ℝ) ≤ b k := by
    have hmem : i ∈ range (9*k^3+1) := mem_range.mpr (by omega)
    unfold b
    exact_mod_cast (Finset.le_sup (f := a) hmem)
  have hmul := mul_le_mul_of_nonneg_left uk (show 0 ≤ 3+6*d by positivity)
  unfold C
  linarith [hN k (by unfold k; omega), mul_le_mul_of_nonneg_left (root_mono hr hi) hd.le]

lemma window_scale {w e : ℝ} (hw : 0 < w) (he : 0 < e) (hwe : w = 1-e) :
    (w*(1+e/2))^3 ≤ w := by
  have sq : w*(1+e/2)^2 ≤ 1 := by rw [hwe]; nlinarith [show 0 ≤ e^3 by positivity]
  have lin : w*(1+e/2) ≤ 1 := by rw [hwe]; nlinarith
  have u : w^2*(1+e/2)^3 ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right sq (show 0 ≤ w*(1+e/2) by positivity)]
  linarith [mul_le_mul_of_nonneg_right u hw.le]

lemma low_window
    {R : ℕ → ℝ} (hr : ∀ i : ℕ, R i ^ 3 = 3 * i)
    (ctrl : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ L : ℝ,
      0 ≤ L ∧ L+1 ≤ η * R n ∧ ∀ i ≤ n, (a i : ℝ) ≤ R i + L)
    {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ n - ⌊e * (n : ℝ)⌋₊ ∧ n - ⌊e * (n : ℝ)⌋₊ < n ∧
      ((range (n+1)).filter fun i => n - ⌊e * (n : ℝ)⌋₊ < i ∧
        a i ≤ ⌊(1-e)*R n⌋₊) = ∅ := by
  let w := 1-e
  let δ := e/8
  have hw : 0 < w := by unfold w; linarith
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := by unfold δ; linarith
  filter_upwards [ctrl (δ^2*w/24) (by positivity),
    (root_top hr).eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (4/w)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/e))]
      with n hn rn hnw hne
  obtain ⟨L,hl,hs,hup⟩ := hn
  let k := ⌊e * (n : ℝ)⌋₊
  have hk : (k:ℝ) ≤ e*n := Nat.floor_le (by positivity)
  have hkn : k + 4 ≤ n := by
    have h := (div_le_iff₀ hw).mp hnw
    unfold w at h
    exact_mod_cast (show (k:ℝ) + 4 ≤ n by linarith)
  have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; linarith [(div_le_iff₀ he).mp hne])
  change 4 ≤ n-k ∧ n-k < n ∧ _
  refine ⟨by omega, by omega, filter_eq_empty_iff.mpr ?_⟩
  intro i hi hlow
  have hin : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have hiw : w * n ≤ (i:ℝ) := by
    have hj : n ≤ i + k := by
      have : n-k < i := hlow.1
      omega
    have hj' : (n:ℝ) ≤ (i:ℝ)+k := by exact_mod_cast hj
    unfold w
    linarith
  have hscale : w*(1+e/2)*R n ≤ R i := by
    apply cubing.le_iff_le.mp
    rw [mul_pow, hr, hr]
    linarith [mul_le_mul_of_nonneg_right (window_scale hw he rfl) (Nat.cast_nonneg (α := ℝ) n)]
  have hrev := reverse_bound hr hd hd' (show 0 ≤ L+2 by positivity) i
    (fun j hj => by linarith [hup j (hj.trans hin)])
  have herr : 8*(L+2+1)/δ ≤ δ*w*R n := by
    apply (div_le_iff₀ hd).2
    linarith
  have hcut : (a i:ℝ) ≤ w * R n :=
    (Nat.cast_le.mpr hlow.2).trans (Nat.floor_le (by positivity))
  linarith only [hrev, herr, hscale, mul_le_mul_of_nonneg_left hcut
    (show 0 ≤ 1+δ by positivity), show 0 < e*w*R n by positivity,
    show δ*w*R n = e*w*R n/8 by unfold δ; ring]

lemma terminal
    (ctrl : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ L : ℝ,
      0 ≤ L ∧ L+1 ≤ η * (3 * (n:ℝ)) ^ ((1:ℝ)/3) ∧
      ∀ i ≤ n, (a i : ℝ) ≤ (3 * (i:ℝ)) ^ ((1:ℝ)/3) + L) :
    OMA.R_oeis_a339931_R2.H2 := by
  intro e he he'
  filter_upwards [low_window root_cube ctrl he he'] with n hn
  obtain ⟨ht,ht',hempty⟩ := hn
  dsimp only
  simp only [hempty, card_empty, mul_zero, add_zero, ht, ht', and_self]

/-- The original upper-tail test alone implies the original lower-tail test. -/
theorem sibling (h : OMA.R_oeis_a339931_R2.H1) : OMA.R_oeis_a339931_R2.H2 := by
  apply terminal
  intro η hη
  let R := fun n : ℕ => (3*(n:ℝ)) ^ ((1:ℝ)/3)
  have hr : ∀ i : ℕ, R i ^ 3 = 3 * i := root_cube
  let d := min (η/4) (1/2)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη' : 4*d ≤ η := by linarith [show d ≤ η/4 from min_le_left _ _]
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (h d hd hd')
  let C : ℝ := ((range (J+1)).sup a : ℕ)
  have hc : 0 ≤ C := by unfold C; positivity
  filter_upwards [(root_top hr).eventually (eventually_ge_atTop ((C+1)/(2*d)))] with n hn
  have rn := root_nonneg hr n
  refine ⟨2*d*R n + C, by positivity, ?_, ?_⟩
  · change 2*d*R n + C + 1 ≤ η * R n
    linarith [mul_le_mul_of_nonneg_right hη' rn, (div_le_iff₀ (show 0 < 2*d by positivity)).mp hn]
  intro i hi
  change (a i:ℝ) ≤ R i + (2*d*R n + C)
  have ri := root_nonneg hr i
  by_cases hij : i ≤ J
  · have hC : (a i:ℝ) ≤ C := by
      unfold C
      exact_mod_cast (Finset.le_sup (f := a) (mem_range.mpr (show i < J+1 by omega)))
    linarith [show 0 ≤ d*R n by positivity]
  let U := ⌊(1+d)*R i⌋₊
  have hcount : (((range (i+1)).filter fun j => U < a j).card : ℝ) ≤ d * R i :=
    hJ i (by omega)
  have hx : (a i : ℝ) ≤ (U : ℝ) + (((range (i+1)).filter fun j => U < a j).card : ℝ) := by
    exact_mod_cast OMA.R_oeis_a339931_R2.high_cost U i
  have hu : (U:ℝ) ≤ (1+d)*R i := Nat.floor_le (by positivity)
  linarith [mul_le_mul_of_nonneg_left (root_mono hr hi) hd.le]

theorem main : H1 → H2 → OMA.R_oeis_a339931_R2.H2 := by
  intro hl hu
  exact terminal (fun _ h => control hl hu root_cube h)

end OMA.R_oeis_a339931_R2_H2_R1
