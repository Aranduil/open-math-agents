import OMAReductions.R_oeis_a319906_R1

-- Reduction oeis-a319906.R1.H2.R1 of step oeis-a319906.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a319906_R1_H2_R1

/-
For m = k^2+k+41, expand the Mangoldt weight by writing m = d e.
The log e factor cancels e = 1. Separate small d, small e and the
remaining pairs. The two small ranges are disjoint once u^2 < 10^n.

Only the small d terms need local densities. Whole periods give their
means and summation by parts controls the varying reciprocal log.
The other two sums eventually have support only on composite values.
-/

open Filter Finset ArithmeticFunction
open scoped Topology Classical
open OMA.S_oeis_a319906

/-- The zeroth moment of the local root densities at a geometric cutoff. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    let u := 100 * 2^(n/2)
    (n:ℝ) * (∑ d ∈ Icc 1 u, (moebius d:ℝ) * ((∑ x ∈ range d, if d ∣ x^2+x+41 then (1:ℝ) else 0) / d))) atTop (𝓝 0)

/-- The logarithmic moment approaches twice the ordered odd-prime product. -/
def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    let u := 100 * 2^(n/2)
    (∑ d ∈ Icc 1 u, -(moebius d:ℝ) * Real.log d * ((∑ x ∈ range d, if d ∣ x^2+x+41 then (1:ℝ) else 0) / d)) - 2 * partialC n) atTop (𝓝 0)

/-- Small cofactors. Average the quotient Möbius function over the root classes. -/
def H3 : Prop :=
  Tendsto (fun n : ℕ =>
    let u := 100 * 2^(n/2)
    let f (k : ℕ) : ℕ := k^2+k+41
    let S := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    (n:ℝ) * (∑ e ∈ Icc 2 u, ∑ k ∈ S,
      if e ∣ f k then (moebius (f k / e):ℝ) * Real.log e / Real.log (f k) else 0) / Real.sqrt 10 ^ n) atTop (𝓝 0)

/-- Factor pairs with both entries large. Only composite values occur. -/
def H4 : Prop :=
  Tendsto (fun n : ℕ =>
    let u := 100 * 2^(n/2)
    let f (k : ℕ) : ℕ := k^2+k+41
    let S := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    (n:ℝ) * (∑ k ∈ S, (∑ p ∈ (f k).divisorsAntidiagonal.filter (fun p => u < p.1 ∧ u < p.2),
      (moebius p.1:ℝ) * Real.log p.2) / Real.log (f k)) / Real.sqrt 10 ^ n) atTop (𝓝 0)

-- Convert a count of values to a count of indices.
lemma value_inj : Function.Injective (fun k : ℕ => k^2+k+41) := by
  have h : StrictMono (fun k : ℕ => k^2+k+41) := by
    intro x y hxy
    dsimp
    gcongr
  exact h.injective

lemma count_lt (n b : ℕ) (hb : 10^n ≤ b) :
    (a n : ℝ) = ∑ k ∈ (range b).filter (fun k => k^2+k+41 < 10^n),
      if Nat.Prime (k^2+k+41) then (1:ℝ) else 0 := by
  let s := ((range b).filter (fun k => k^2+k+41 < 10^n)).filter
    (fun k => Nat.Prime (k^2+k+41))
  let f (k : ℕ) := k^2+k+41
  have e : {q : ℕ | q.Prime ∧ q < 10^n ∧ ∃ k : ℕ, q = k^2+k+41} =
      ↑(s.image f) := by
    ext q
    simp only [Set.mem_ofPred_eq,mem_coe,mem_image,s,mem_filter,mem_range,f]
    constructor
    · rintro ⟨hq,hlt,k,rfl⟩
      exact ⟨k,⟨⟨by omega,hlt⟩,hq⟩,rfl⟩
    · rintro ⟨k,⟨⟨_,hlt⟩,hp⟩,rfl⟩
      exact ⟨hp,hlt,k,rfl⟩
  unfold a
  rw [e, Set.ncard_coe_finset, card_image_of_injective _ value_inj, ← sum_filter]
  simp [s]

lemma shell_card (n : ℕ) :
    (a (n+1) : ℝ) - a n =
    ∑ k ∈ (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1)),
      if Nat.Prime (k^2+k+41) then (1:ℝ) else 0 := by
  have h : 10^n ≤ (10:ℕ)^(n+1) := by rw [pow_succ]; omega
  rw [count_lt (n+1) _ le_rfl, count_lt n _ h]
  simp only [sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> first | ring1 | omega

-- Below the upper endpoint the only relevant composite prime powers have exponent at least three once n is at least four. Use a box of possible bases and exponents.
lemma power_box {n k : ℕ} (hn : 4 ≤ n)
    (lo : 10^n ≤ k^2+k+41) (hi : k^2+k+41 < 10^(n+1))
    (h : IsPrimePow (k^2+k+41)) (hc : ¬ Nat.Prime (k^2+k+41)) :
    k^2+k+41 ∈ ((range (3^(n+1))) ×ˢ (range (8*n))).image
      (fun ij : ℕ × ℕ => ij.1^ij.2) := by
  obtain ⟨p,j,hp,hj,eq⟩ := h
  have prime := Nat.prime_iff.mpr hp
  have big : 41 ≤ k := by
    have l : (10:ℕ)^4 ≤ 10^n := by gcongr; omega
    by_contra! hsmall
    nlinarith
  have j3 : 3 ≤ j := by
    by_contra! hj'
    interval_cases j
    · simp only [pow_one] at eq
      exact hc (eq ▸ prime)
    · rcases le_or_gt p k with hpk | hpk
      · nlinarith
      · nlinarith
  have pb : p < 3^(n+1) := by
    by_contra! h'
    have h1 : 10^(n+1) ≤ (3^(n+1):ℕ)^3 := by
      rw [← pow_mul,mul_comm,pow_mul]
      gcongr
      norm_num
    have h2 : (3^(n+1):ℕ)^3 ≤ p^j := by
      have : 0 < (3:ℕ)^n := by positivity
      have := prime.two_le
      gcongr; omega
    omega
  have jb : j < 8*n := by
    by_contra! h'
    have h1 : 10^(n+1) ≤ (2:ℕ)^(8*n) := by
      calc
        _ ≤ (2^4:ℕ)^(n+1) := by gcongr; norm_num
        _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (2:ℕ)^(8*n) ≤ p^j := by have := prime.two_le; gcongr; omega
    omega
  exact mem_image.mpr ⟨(p,j),mem_product.mpr ⟨mem_range.mpr pb,mem_range.mpr jb⟩,eq⟩

lemma weight_error (n : ℕ) (hn : 4 ≤ n) :
    let S := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    let W := ∑ k ∈ S, vonMangoldt (k^2+k+41) / Real.log (↑(k^2+k+41 : ℕ))
    0 ≤ W - ((a (n+1) : ℝ) - a n) ∧ W - ((a (n+1) : ℝ) - a n) ≤ 24*n*3^n := by
  intro S W
  let f (k : ℕ) := k^2+k+41
  let exc (k : ℕ) : Prop := IsPrimePow (f k) ∧ ¬ Nat.Prime (f k)
  have point (k : ℕ) :
      0 ≤ vonMangoldt (f k) / Real.log (f k) - (if Nat.Prime (f k) then (1:ℝ) else 0) ∧
      vonMangoldt (f k) / Real.log (f k) - (if Nat.Prime (f k) then (1:ℝ) else 0) ≤
        if exc k then (1:ℝ) else 0 := by
    have pos : 0 < Real.log (f k) := Real.log_pos (by exact_mod_cast (show 1 < f k by unfold f; omega))
    by_cases h : Nat.Prime (f k)
    · simp [h,vonMangoldt_apply_prime h,div_self pos.ne',exc]
    rw [if_neg h,sub_zero]
    refine ⟨div_nonneg vonMangoldt_nonneg pos.le,?_⟩
    by_cases e : IsPrimePow (f k)
    · rw [if_pos (show exc k from ⟨e,h⟩)]
      exact (div_le_one pos).mpr vonMangoldt_le_log
    · simp [exc,e,vonMangoldt_eq_zero_iff.mpr e]
  have bound : #(S.filter exc) ≤ 3^(n+1)*(8*n) := by
    let B := (range (3^(n+1))) ×ˢ (range (8*n))
    have maps : Set.MapsTo f ↑(S.filter exc) ↑(B.image (fun ij : ℕ × ℕ => ij.1^ij.2)) := by
      intro k hk
      obtain ⟨hs,hp,hc⟩ := mem_filter.mp hk
      exact power_box hn (mem_filter.mp hs).2.1 (mem_filter.mp hs).2.2 hp hc
    simpa [B] using (card_le_card_of_injOn f maps value_inj.injOn).trans card_image_le
  rw [shell_card]
  unfold W
  rw [← sum_sub_distrib]
  refine ⟨sum_nonneg (fun k _ => (point k).1),?_⟩
  refine (sum_le_sum (s := S) (fun k _ => (point k).2)).trans ?_
  rw [sum_boole]
  have cast : ((S.filter exc).card:ℝ) ≤ 3^(n+1)*(8*n) := by exact_mod_cast bound
  linarith [show (3:ℝ)^(n+1)*(8*n) = 24*n*3^n by ring]

-- Locate both endpoints without rounding a real square root.
lemma first_index (n : ℕ) :
    ∃ m : ℕ, (∀ k : ℕ, k^2+k+41 < 10^n ↔ k < m) ∧
      Real.sqrt 10 ^ n ≤ (m:ℝ) + 7 ∧ (m:ℝ) ≤ Real.sqrt 10 ^ n + 1 := by
  have ex : ∃ k : ℕ, 10^n ≤ k^2+k+41 := ⟨10^n, by omega⟩
  let m := Nat.find ex
  have hm : 10^n ≤ m^2+m+41 := Nat.find_spec ex
  have iff (k : ℕ) : k^2+k+41 < 10^n ↔ k < m := by
    constructor
    · intro h
      by_contra! e
      have : m^2 ≤ k^2 := Nat.pow_le_pow_left e 2
      omega
    · intro h
      exact lt_of_not_ge (Nat.find_min ex h)
  have q : (Real.sqrt 10 ^ n)^2 = 10^n := by
    rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]
  refine ⟨m,iff,?_,?_⟩
  · have e : (10:ℝ)^n ≤ (m:ℝ)^2 + m + 41 := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · have : 0 ≤ Real.sqrt 10 ^ n := by positivity
    by_cases h : m = 0
    · simp [h]; linarith
    have e : ((m-1:ℕ):ℝ)^2 < 10^n := by
      exact_mod_cast (show (m-1)^2 < 10^n by have := (iff (m-1)).mpr (by omega); omega)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at e
    nlinarith

lemma shell_range (n : ℕ) :
    let S := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    (∃ l r : ℕ, l ≤ r ∧ S = range r \ range l) ∧
      |(#S:ℝ) - (Real.sqrt 10 ^ (n+1) - Real.sqrt 10 ^ n)| ≤ 8 := by
  intro S
  obtain ⟨l,ls,l1,l2⟩ := first_index n
  obtain ⟨r,rs,r1,r2⟩ := first_index (n+1)
  have h : 10^n ≤ (10:ℕ)^(n+1) := by rw [pow_succ]; omega
  have lr : l ≤ r := by
    by_contra! e
    have := (ls r).mpr e
    exact (lt_irrefl r) ((rs r).mp (by omega))
  have eq : S = range r \ range l := by
    ext k
    unfold S
    rw [mem_filter,mem_range,Finset.mem_sdiff,mem_range,mem_range,← ls,← rs]
    omega
  refine ⟨⟨l,r,lr,eq⟩,?_⟩
  rw [eq,card_sdiff_of_subset (range_mono lr),card_range,card_range,Nat.cast_sub lr]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

-- The centered local indicator sums to zero on each full period.
lemma root_count (d : ℕ) (hd : 0 < d) (b : ℕ) :
    let I (k : ℕ) : ℝ := if d ∣ k^2+k+41 then 1 else 0
    let R := (∑ k ∈ range d, I k) / d
    |∑ k ∈ range b, (I k - R)| ≤ d := by
  intro I R
  have dd : (0:ℝ) < d := by positivity
  have bd (k : ℕ) : 0 ≤ I k ∧ I k ≤ 1 := by unfold I; split <;> norm_num
  have rp : 0 ≤ R := div_nonneg (sum_nonneg fun i _ => (bd i).1) dd.le
  have ru : R ≤ 1 := by
    apply (div_le_iff₀ dd).mpr
    simpa using sum_le_sum (s := range d) (fun i _ => (bd i).2)
  have step (k : ℕ) : I (d+k) = I k := by
    unfold I
    simp only [Nat.dvd_iff_mod_eq_zero]
    have eq : ((d+k)^2+(d+k)+41) % d = (k^2+k+41)%d := by
      rw [show (d+k)^2+(d+k)+41 = k^2+k+41+d*(d+2*k+1) by ring, Nat.add_mul_mod_self_left]
    simp [eq]
  have zero : ∑ k ∈ range d, (I k-R) = 0 := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_eq_zero]
    exact (mul_div_cancel₀ _ dd.ne').symm
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases h : b < d
    · calc
        _ ≤ ∑ k ∈ range b, |I k - R| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range b, (1:ℝ) := sum_le_sum fun k _ =>
          abs_le.mpr ⟨by linarith [(bd k).1],by linarith [(bd k).2]⟩
        _ ≤ _ := by simpa using (show (b:ℝ) ≤ d by exact_mod_cast h.le)
    · have he : b = d + (b-d) := by omega
      rw [he,sum_range_add,zero,zero_add]
      simp_rw [step]
      exact ih (b-d) (by omega)

lemma weighted_prefix (g w : ℕ → ℝ) (D : ℝ) (hw : Antitone w)
    (hp : ∀ k, 0 ≤ w k) (h : ∀ r, |∑ k ∈ range r, g k| ≤ D) (b : ℕ) :
    |∑ k ∈ range b, g k * w k| ≤ D * w 0 := by
  have aux (r : ℕ) :
      |(∑ k ∈ range r, g k * w k) - (∑ k ∈ range r, g k) * w r| ≤ D * (w 0 - w r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ,sum_range_succ]
      have e := mul_le_mul_of_nonneg_right (h (r+1)) (sub_nonneg.mpr (hw (Nat.le_succ r)))
      rw [sum_range_succ] at e
      rw [show (∑ k ∈ range r, g k*w k) + g r*w r - ((∑ k ∈ range r, g k) + g r)*w (r+1) =
          ((∑ k ∈ range r, g k*w k) - (∑ k ∈ range r, g k)*w r) +
          ((∑ k ∈ range r, g k)+g r)*(w r-w (r+1)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ r)))]
      linarith
  have z := abs_sub_le (∑ k ∈ range b, g k*w k) ((∑ k ∈ range b, g k)*w b) 0
  simp only [sub_zero,abs_mul,abs_of_nonneg (hp b)] at z
  linarith [aux b, mul_le_mul_of_nonneg_right (h b) (hp b)]

-- Clip the log ratio outside the interval so it stays between zero and one.
lemma one_modulus (l r d : ℕ) (lr : l ≤ r) (hd : 0 < d)
    (small : ∀ k ∈ range r \ range l, d ≤ k^2+k+41) :
    let S := range r \ range l
    let I (k : ℕ) : ℝ := if d ∣ k^2+k+41 then 1 else 0
    let R := (∑ k ∈ range d, I k) / d
    let b := -(moebius d:ℝ) * Real.log d
    |(∑ k ∈ S, (if d ∣ k^2+k+41 then b else 0) / Real.log (↑(k^2+k+41:ℕ))) -
      b * R * (∑ k ∈ S, 1 / Real.log (↑(k^2+k+41:ℕ)))| ≤ 2*d := by
  intro S I R b
  let f (k : ℕ) := k^2+k+41
  let w (k : ℕ) := Real.log d / Real.log (↑(max d (f k)):ℝ)
  let g (k : ℕ) := I k - R
  have pd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have pos (k : ℕ) : 0 < Real.log (↑(max d (f k)):ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < max d (f k) by unfold f; omega))
  have mono : Antitone w := by
    intro x y h
    apply div_le_div_of_nonneg_left pd (pos x)
    apply Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le hd (le_max_left _ _)))
    unfold f
    gcongr
  have unit : w 0 ≤ 1 := by
    apply (div_le_one (pos 0)).mpr
    exact Real.log_le_log (by positivity) (by exact_mod_cast (le_max_left d (f 0)))
  have pref (t : ℕ) : |∑ k ∈ range t, g k * w k| ≤ d :=
    (weighted_prefix g w d mono (fun k => div_nonneg pd (pos k).le)
      (root_count d hd) t).trans (mul_le_of_le_one_right (by positivity) unit)
  have run : |∑ k ∈ S, g k * w k| ≤ 2*d := by
    have eq : (∑ k ∈ S, g k * w k) + (∑ k ∈ range l, g k * w k) =
        ∑ k ∈ range r, g k * w k := sum_sdiff (range_mono lr)
    rw [eq_sub_of_add_eq eq]
    exact (abs_sub _ _).trans (by linarith [pref l,pref r])
  rw [mul_sum, ← sum_sub_distrib]
  have main : (∑ k ∈ S, ((if d ∣ k^2+k+41 then b else 0) / Real.log (↑(k^2+k+41:ℕ)) -
        b * R * (1 / Real.log (↑(k^2+k+41:ℕ))))) = -(moebius d:ℝ) * ∑ k ∈ S, g k * w k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    unfold g I w f b
    rw [max_eq_right (small k hk)]
    split <;> ring
  rw [main,abs_mul,abs_neg]
  have hμ : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans run

lemma plain_modulus (l r d : ℕ) (lr : l ≤ r) (hd : 0 < d) :
    let S := range r \ range l
    let I (k : ℕ) : ℝ := if d ∣ k^2+k+41 then 1 else 0
    let R := (∑ k ∈ range d, I k) / d
    |(∑ k ∈ S, if d ∣ k^2+k+41 then (moebius d:ℝ) else 0) -
      (moebius d:ℝ) * R * #S| ≤ 2*d := by
  intro S I R
  let g (k : ℕ) := I k - R
  have run : |∑ k ∈ S, g k| ≤ 2*d := by
    have eq : (∑ k ∈ S, g k) + (∑ k ∈ range l, g k) =
        ∑ k ∈ range r, g k := sum_sdiff (range_mono lr)
    rw [eq_sub_of_add_eq eq]
    refine (abs_sub _ _).trans ?_
    exact (add_le_add (root_count d hd r) (root_count d hd l)).trans (by linarith)
  have main : (∑ k ∈ S, if d ∣ k^2+k+41 then (moebius d:ℝ) else 0) -
      (moebius d:ℝ) * R * #S = (moebius d:ℝ) * ∑ k ∈ S, g k := by
    unfold g
    rw [sum_sub_distrib,mul_sub,sum_const,nsmul_eq_mul,mul_sum]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      unfold I
      split <;> simp
    · ring
  rw [main,abs_mul]
  have hμ : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))
  exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans run

lemma change_sum (u : ℕ) (b : ℕ → ℝ) (k : ℕ) :
    (∑ d ∈ (k^2+k+41).divisors.filter (fun d => d ≤ u), b d) =
      ∑ d ∈ Icc 1 u, if d ∣ k^2+k+41 then b d else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨h,le⟩
    exact ⟨⟨Nat.pos_of_mem_divisors h,le⟩,(Nat.mem_divisors.mp h).1⟩
  · rintro ⟨⟨_,le⟩,h⟩
    exact ⟨Nat.mem_divisors.mpr ⟨h,by omega⟩,le⟩

lemma sum_error (u : ℕ) (e : ℕ → ℝ)
    (h : ∀ d ∈ Icc 1 u, |e d| ≤ 2*d) : |∑ d ∈ Icc 1 u, e d| ≤ 2*(u:ℝ)^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have total : (∑ _d ∈ Icc 1 u, (2:ℝ)*u) = 2*(u:ℝ)^2 := by
    rw [sum_const,Nat.card_Icc,nsmul_eq_mul]
    simp
    ring
  rw [← total]
  refine sum_le_sum fun d hd => (h d hd).trans ?_
  have : (d:ℝ) ≤ u := by exact_mod_cast (mem_Icc.mp hd).2
  linarith

lemma average_short (n u : ℕ) (hu : u < 10^n) :
    let S := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    let b (d : ℕ) := -(moebius d:ℝ) * Real.log d
    let A := ∑ d ∈ Icc 1 u, -(moebius d:ℝ) * Real.log d * ((∑ x ∈ range d, if d ∣ x^2+x+41 then (1:ℝ) else 0) / d)
    let M := ∑ k ∈ S, 1 / Real.log (↑(k^2+k+41:ℕ))
    |(∑ k ∈ S, (∑ d ∈ (k^2+k+41).divisors.filter (fun d => d ≤ u), b d) /
        Real.log (↑(k^2+k+41:ℕ))) - A * M| ≤ 2*(u:ℝ)^2 := by
  intro S b A M
  simp_rw [change_sum u b, sum_div]
  unfold A
  rw [sum_comm,sum_mul,← sum_sub_distrib]
  refine sum_error u _ fun d hd => ?_
  obtain ⟨l,r,lr,eq⟩ := (shell_range n).1
  have small : ∀ k ∈ S, d ≤ k^2+k+41 := by
    intro k hk
    exact (mem_Icc.mp hd).2.trans (hu.le.trans (mem_filter.mp hk).2.1)
  change S = _ at eq
  unfold M
  rw [eq] at small ⊢
  exact one_modulus l r d lr (mem_Icc.mp hd).1 small

lemma average_plain (n u : ℕ) :
    let S := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    let b (d : ℕ) := (moebius d:ℝ)
    let A := ∑ d ∈ Icc 1 u, (moebius d:ℝ) * ((∑ x ∈ range d, if d ∣ x^2+x+41 then (1:ℝ) else 0) / d)
    |(∑ k ∈ S, (∑ d ∈ (k^2+k+41).divisors.filter (fun d => d ≤ u), b d)) - A * #S| ≤ 2*(u:ℝ)^2 := by
  intro S b A
  simp_rw [change_sum u b]
  unfold A
  rw [sum_comm,sum_mul,← sum_sub_distrib]
  refine sum_error u _ fun d hd => ?_
  obtain ⟨l,r,lr,eq⟩ := (shell_range n).1
  change S = _ at eq
  rw [eq]
  exact plain_modulus l r d lr (mem_Icc.mp hd).1

-- The exact hyperbola decomposition. The term for cofactor one vanishes.
lemma pair_split (u m : ℕ) (h : u^2 < m) (hm : 1 < m) :
    vonMangoldt m / Real.log m =
      (∑ d ∈ m.divisors.filter (fun d => d ≤ u), (moebius d:ℝ)) +
      (∑ d ∈ m.divisors.filter (fun d => d ≤ u), -(moebius d:ℝ) * Real.log d) / Real.log m +
      (∑ e ∈ m.divisors.filter (fun e => 2 ≤ e ∧ e ≤ u),
        (moebius (m/e):ℝ) * Real.log e) / Real.log m +
      (∑ p ∈ m.divisorsAntidiagonal.filter (fun p => u < p.1 ∧ u < p.2),
        (moebius p.1:ℝ) * Real.log p.2) / Real.log m := by
  let g (a b : ℕ) := (moebius a:ℝ) * Real.log b
  have split : vonMangoldt m =
      (∑ d ∈ m.divisors.filter (fun d => d ≤ u), g d (m/d)) +
      (∑ e ∈ m.divisors.filter (fun e => 2 ≤ e ∧ e ≤ u), g (m/e) e) +
      ∑ p ∈ m.divisorsAntidiagonal.filter (fun p => u < p.1 ∧ u < p.2), g p.1 p.2 := by
    rw [← moebius_mul_log_eq_vonMangoldt,ArithmeticFunction.mul_apply,
      sum_filter,sum_filter,sum_filter,
      ← Nat.sum_divisorsAntidiagonal (fun a b => if a ≤ u then g a b else 0),
      ← Nat.sum_divisorsAntidiagonal' (fun a b => if 2 ≤ b ∧ b ≤ u then g a b else 0),
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨a,b⟩ hab
    have he : a*b=m := (Nat.mem_divisorsAntidiagonal.mp hab).1
    have large : u < a ∨ u < b := by
      by_contra! e
      have := Nat.mul_le_mul e.1 e.2
      rw [sq] at h
      omega
    change g a b = (if a ≤ u then g a b else 0) +
      (if 2 ≤ b ∧ b ≤ u then g a b else 0) + (if u < a ∧ u < b then g a b else 0)
    by_cases b2 : 2 ≤ b
    · split_ifs <;> first | omega | ring1
    · have b1 : b = 1 := by
        have : b ≠ 0 := fun e => by rw [e,mul_zero] at he; omega
        omega
      simp [b1,g]
  have eq : (∑ d ∈ m.divisors.filter (fun d => d ≤ u), g d (m/d)) =
      (∑ d ∈ m.divisors.filter (fun d => d ≤ u), (moebius d:ℝ)) * Real.log m +
      (∑ d ∈ m.divisors.filter (fun d => d ≤ u), -(moebius d:ℝ) * Real.log d) := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun d hd => ?_
    have div := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have pos := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
    have pm : 0 < m := by omega
    unfold g
    rw [Nat.cast_div div (by positivity : (d:ℝ) ≠ 0), Real.log_div (by positivity) (by positivity)]
    ring
  rw [split,eq,add_div,add_div,add_div,mul_div_cancel_right₀ _ (Real.log_pos (by exact_mod_cast hm)).ne']

-- An unconditional estimate for each sufficiently large decade.
lemma decade (n u : ℕ) (hn : 4 ≤ n) (hu : u^2 < 10^n) :
    let S := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    let f (k : ℕ) := k^2+k+41
    let B := ∑ d ∈ Icc 1 u, (moebius d:ℝ) * ((∑ x ∈ range d, if d ∣ x^2+x+41 then (1:ℝ) else 0) / d)
    let A := ∑ d ∈ Icc 1 u, -(moebius d:ℝ) * Real.log d * ((∑ x ∈ range d, if d ∣ x^2+x+41 then (1:ℝ) else 0) / d)
    let M := ∑ k ∈ S, 1 / Real.log (↑(k^2+k+41:ℕ))
    let E := ∑ e ∈ Icc 2 u, ∑ k ∈ S,
      if e ∣ f k then (moebius (f k / e):ℝ) * Real.log e / Real.log (f k) else 0
    let F := ∑ k ∈ S, (∑ p ∈ (f k).divisorsAntidiagonal.filter (fun p => u < p.1 ∧ u < p.2),
      (moebius p.1:ℝ) * Real.log p.2) / Real.log (f k)
    |((a (n+1):ℝ) - a n) - (B * #S + A * M + E + F)| ≤ 24*n*3^n + 4*(u:ℝ)^2 := by
  intro S f B A M E F
  let P := ∑ k ∈ S, ∑ d ∈ (f k).divisors.filter (fun d => d ≤ u), (moebius d:ℝ)
  let Q := ∑ k ∈ S, (∑ d ∈ (f k).divisors.filter (fun d => d ≤ u),
    -(moebius d:ℝ)*Real.log d) / Real.log (f k)
  let W := ∑ k ∈ S, vonMangoldt (f k) / Real.log (f k)
  have split : W = P + Q + E + F := by
    unfold W P Q E F
    rw [sum_comm (s := Icc 2 u), ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have big : u^2 < f k := hu.trans_le (mem_filter.mp hk).2.1
    rw [pair_split u (f k) big (by unfold f; omega)]
    have set_eq : (f k).divisors.filter (fun e => 2 ≤ e ∧ e ≤ u) =
        (Icc 2 u).filter (fun e => e ∣ f k) := by
      ext e
      simp only [mem_filter,Nat.mem_divisors,mem_Icc]
      have pos : f k ≠ 0 := by unfold f; omega
      tauto
    rw [set_eq,← sum_filter (s := Icc 2 u),← sum_div]
  have hw : 0 ≤ W - ((a (n+1):ℝ)-a n) ∧ W - ((a (n+1):ℝ)-a n) ≤ 24*n*3^n :=
    weight_error n hn
  have hP : |P - B * #S| ≤ 2*(u:ℝ)^2 := average_plain n u
  have hQ : |Q - A * M| ≤ 2*(u:ℝ)^2 := average_short n u (by nlinarith)
  rw [abs_le] at hP hQ ⊢
  constructor <;> linarith

-- A sublinear bound suffices to absorb changes of logarithmic scale.
lemma product_bound (n : ℕ) (hn : 1 ≤ n) : (partialC n)^2 ≤ n := by
  have step (k : ℕ) (hk : 2 ≤ k) :
      partialC (k+1) = partialC k *
        (if Nat.Prime (k+1) then 1 - (jacobiSym (-163) (k+1):ℝ) / ((k:ℝ)+1-1) else 1) := by
    unfold partialC
    rw [prod_filter,prod_filter, prod_Icc_succ_top (by omega)]
    push_cast
    rfl
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases triv : n < 3
    · have he : Icc 3 n = ∅ := Icc_eq_empty_of_lt triv
      simpa [partialC,he] using (show (1:ℝ) ≤ n by exact_mod_cast hn)
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n-1,by omega⟩
    rw [step k (by omega)]
    split
    next hp =>
      have prev : partialC k ^ 2 ≤ (k:ℝ) - 1 := by
        by_cases h2 : k = 2
        · subst k
          have he : Icc 3 2 = (∅:Finset ℕ) := Icc_eq_empty_of_lt (by decide)
          norm_num [partialC,he]
        have np : ¬ Nat.Prime k := by
          intro pr
          have h₁ := pr.eq_two_or_odd
          have h₂ := hp.eq_two_or_odd
          omega
        have prev := ih (k-1) (by omega) (by omega)
        have e := step (k-1) (by omega)
        rw [Nat.sub_add_cancel (by omega),if_neg np,mul_one] at e
        rw [e,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega)]
        exact prev
      have large : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have pos : (0:ℝ) < k := by linarith
      have small : |1-(jacobiSym (-163) (k+1):ℝ)/((k:ℝ)+1-1)| ≤ 1+1/(k:ℝ) := by
        rw [add_sub_cancel_right]
        refine (abs_sub _ _).trans ?_
        rw [abs_one,abs_div,abs_of_pos pos]
        gcongr
        rcases jacobiSym.trichotomy (-163) (k+1) with e|e|e <;> rw [e] <;> norm_num
      rw [mul_pow, ← sq_abs (1 - _)]
      refine (mul_le_mul prev (pow_le_pow_left₀ (abs_nonneg _) small 2)
        (sq_nonneg _) (by linarith)).trans ?_
      push_cast
      field_simp
      nlinarith
    next =>
      rw [mul_one]
      exact (ih k (by omega) (by omega)).trans (by exact_mod_cast Nat.le_succ k)

lemma product_over_n : Tendsto (fun n : ℕ => |partialC n| / n) atTop (𝓝 0) := by
  have t := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have root := t.sqrt
  rw [Real.sqrt_zero] at root
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ root
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,sq_abs]
  have hpos : (0:ℝ) < n := by positivity
  field_simp
  exact product_bound n hn

-- The lower bound on scale growth follows the argument of @Zihanbubu in reductions/oeis-a319906.R1.lean.
lemma scale_lower (n : ℕ) (hn : 1 ≤ n) :
    let T (i : ℕ) := Real.sqrt 10 ^ i / ((i:ℝ)*Real.log 10)
    0 < T n ∧ T n / 2 ≤ T (n+1) - T n := by
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : (3:ℝ) < Real.sqrt 10 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10), Real.sqrt_nonneg 10]
  dsimp
  constructor
  · positivity
  · rw [pow_succ,Nat.cast_add,Nat.cast_one]
    field_simp
    nlinarith

lemma tiny :
    let T (i : ℕ) := Real.sqrt 10 ^ i / ((i:ℝ)*Real.log 10)
    Tendsto (fun n : ℕ => (24*n*3^n) / (T (n+1)-T n)) atTop (𝓝 0) := by
  intro T
  have hs : (3:ℝ) < Real.sqrt 10 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10), Real.sqrt_nonneg 10]
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have t := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity : (0:ℝ) ≤ 3 / Real.sqrt 10)
    ((div_lt_one (by positivity)).mpr hs)).const_mul (48 * Real.log 10)
  rw [mul_zero] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := scale_lower n hn
    have : 0 < T (n+1) - T n := lt_of_lt_of_le (half_pos h.1) h.2
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := scale_lower n hn
    calc
      _ ≤ (24*n*3^n) / (T n / 2) := div_le_div_of_nonneg_left (by positivity) (half_pos h.1) h.2
      _ = _ := by
        dsimp [T]
        rw [div_pow]
        field_simp
        ring

-- Compare the sum of reciprocal logarithms to the increment of T.
lemma mass_bounds (n : ℕ) (hn : 1 ≤ n) :
    let S := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    let M := ∑ k ∈ S, 1 / Real.log (↑(k^2+k+41:ℕ))
    (n:ℝ) * Real.log 10 * M ≤ #S ∧ (#S:ℝ) ≤ (n+1:ℝ) * Real.log 10 * M := by
  intro S M
  have per (k : ℕ) (hk : k ∈ S) :
      let y := Real.log (↑(k^2+k+41:ℕ))
      (n:ℝ) * Real.log 10 * (1 / y) ≤ 1 ∧ 1 ≤ (n+1:ℝ) * Real.log 10 * (1 / y) := by
    obtain ⟨lo,hi⟩ := (mem_filter.mp hk).2
    have bot := Real.log_le_log (by positivity : (0:ℝ) < 10^n)
      (show (10:ℝ)^n ≤ ↑(k^2+k+41:ℕ) by exact_mod_cast lo)
    have top := Real.log_le_log (by positivity : (0:ℝ) < ↑(k^2+k+41:ℕ))
      (show (↑(k^2+k+41:ℕ):ℝ) ≤ 10^(n+1) by exact_mod_cast hi.le)
    rw [Real.log_pow] at bot top
    rw [Nat.cast_succ n] at top
    intro y
    have pos : 0 < y := lt_of_lt_of_le (mul_pos (by positivity) (Real.log_pos (by norm_num))) bot
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]
    exact ⟨(div_le_one pos).mpr bot,(one_le_div pos).mpr top⟩
  unfold M
  rw [mul_sum,mul_sum]
  constructor
  · simpa using sum_le_sum (s := S) fun k hk => (per k hk).1
  · simpa using sum_le_sum (s := S) fun k hk => (per k hk).2

lemma mass_relative (n : ℕ) (hn : 1 ≤ n) :
    let T (i : ℕ) := Real.sqrt 10 ^ i / ((i:ℝ)*Real.log 10)
    let S := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    let M := ∑ k ∈ S, 1 / Real.log (↑(k^2+k+41:ℕ))
    |M / (T (n+1)-T n) - 1| ≤ 48/(n:ℝ) := by
  intro T S M
  let D := T (n+1) - T n
  let X := Real.sqrt 10 ^ n
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hp : (0:ℝ) < n := by positivity
  have hs : (3:ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 ≤ 4 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10), Real.sqrt_nonneg 10]
  have hx : (n:ℝ) ≤ X := by
    unfold X
    clear hn hp
    induction n with
    | zero => norm_num
    | succ m ih =>
      have top : (1:ℝ) ≤ Real.sqrt 10 ^ m := one_le_pow₀ (by linarith)
      rw [pow_succ,Nat.cast_succ]
      nlinarith
  have sd : 0 < D := lt_of_lt_of_le (half_pos (scale_lower n hn).1) (scale_lower n hn).2
  have low : X ≤ 2 * (n:ℝ) * Real.log 10 * D := by
    have e : X / ((n:ℝ)*Real.log 10) / 2 ≤ D := (scale_lower n hn).2
    field_simp at e
    linarith
  have exactD : ((n:ℝ)+1) * n * Real.log 10 * D =
      (n:ℝ)*X*Real.sqrt 10 - ((n:ℝ)+1)*X := by
    unfold D T X
    rw [Nat.cast_succ,pow_succ]
    field_simp
  have size : |(#S:ℝ) - (X*Real.sqrt 10-X)| ≤ 8 := by
    rw [show X * Real.sqrt 10 = Real.sqrt 10 ^ (n+1) by exact (pow_succ _ _).symm]
    exact (shell_range n).2
  have hu : (n:ℝ)*Real.log 10*M ≤ #S := (mass_bounds n hn).1
  have hd : (#S:ℝ) ≤ ((n:ℝ)+1)*Real.log 10*M := (mass_bounds n hn).2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have L : 0 < ((n:ℝ)+1) * Real.log 10 := by positivity
  have hp' : 0 < (n:ℝ)+1 := by positivity
  have h1 := mul_le_mul_of_nonneg_left ((abs_le.mp size).2) hp'.le
  have h2 := mul_le_mul_of_nonneg_left ((abs_le.mp size).1) hp.le
  change |M/D-1| ≤ _
  rw [show M/D-1 = (M-D)/D by field_simp,abs_div,abs_of_pos sd,div_le_div_iff₀ sd hp]
  have aux : |(((n:ℝ)+1)*Real.log 10)*((M-D)*n)| ≤ ((n:ℝ)+1)*Real.log 10*(48*D) := by
    rw [abs_le]
    constructor
    · linarith only [exactD,low,hx,h2,mul_le_mul_of_nonneg_left hd hp.le,
        mul_pos hl sd,le_trans hp.le hx]
    · linarith only [exactD,low,hx,h1,mul_le_mul_of_nonneg_left hu hp'.le,hn',
        mul_pos hl sd,mul_le_mul_of_nonneg_right hs.2 (le_trans hp.le hx)]
  rw [abs_mul,abs_of_pos L,abs_mul,abs_of_pos hp] at aux
  exact le_of_mul_le_mul_left aux L

lemma cutoff_sq (n : ℕ) : (100 * 2^(n/2))^2 ≤ 10000 * 2^n := by
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma cutoff_fits (n : ℕ) (hn : 6 ≤ n) : (100 * 2^(n/2))^2 < 10^n := by
  refine (cutoff_sq n).trans_lt ?_
  have h : 10000 < (5:ℕ)^n := lt_of_lt_of_le (by norm_num : 10000 < (5:ℕ)^6)
    (Nat.pow_le_pow_right (by decide) hn)
  rw [show (10:ℕ) = 5*2 by decide,mul_pow]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity)

lemma cutoff_error :
    let T (i : ℕ) := Real.sqrt 10 ^ i / ((i:ℝ)*Real.log 10)
    Tendsto (fun n : ℕ => (24*n*3^n + 4*(↑(100 * 2^(n/2):ℕ):ℝ)^2) /
      (T (n+1)-T n)) atTop (𝓝 0) := by
  intro T
  have h := tiny.const_mul 2000
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hd : 0 < T (n+1) - T n := lt_of_lt_of_le (half_pos (scale_lower n hn).1) (scale_lower n hn).2
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hd : 0 < T (n+1) - T n := lt_of_lt_of_le (half_pos (scale_lower n hn).1) (scale_lower n hn).2
    have hsq : (↑(100 * 2^(n/2):ℕ):ℝ)^2 ≤ 10000*(2:ℝ)^n := by exact_mod_cast cutoff_sq n
    have bump : (2:ℝ)^n ≤ 3^n := by gcongr; norm_num
    have rise : (3:ℝ)^n ≤ n*3^n := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [pow_pos (by norm_num : (0:ℝ) < 3) n]) hd.le

-- Pass from the simpler normalizations in the hypotheses to the decade estimate.
lemma dominated_zero {a b : ℕ → ℝ} (K : ℝ) (hb : Tendsto b atTop (𝓝 0))
    (bd : ∀ᶠ n in atTop, |a n| ≤ K * |b n|) : Tendsto a atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have t := ((tendsto_zero_iff_abs_tendsto_zero _).mp hb).const_mul K
  rw [mul_zero] at t
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) bd t

lemma transfer (G : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ => n * G n / Real.sqrt 10 ^ n) atTop (𝓝 0)) :
    let T (i : ℕ) := Real.sqrt 10 ^ i / ((i:ℝ)*Real.log 10)
    Tendsto (fun n : ℕ => G n / (T (n+1)-T n)) atTop (𝓝 0) := by
  intro T
  refine dominated_zero (2 * Real.log 10) h ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hl : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have sl := scale_lower n hn
  have sd : 0 < T (n+1)-T n := lt_of_lt_of_le (half_pos sl.1) sl.2
  rw [abs_div,abs_of_pos sd,abs_div,abs_of_pos (by positivity : 0 < Real.sqrt 10 ^ n),
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  apply (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos sl.1) sl.2).trans
  change |G n| / (T n / 2) ≤ _
  unfold T
  apply le_of_eq
  field_simp

lemma zeroth (B : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ => n * B n) atTop (𝓝 0)) :
    let S (n : ℕ) := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    let T (i : ℕ) := Real.sqrt 10 ^ i / ((i:ℝ)*Real.log 10)
    Tendsto (fun n : ℕ => B n * #(S n) / (T (n+1)-T n)) atTop (𝓝 0) := by
  intro S T
  apply transfer (fun n => B n * #(S n))
  refine dominated_zero 12 h ?_
  filter_upwards with n
  have hs : 1 ≤ Real.sqrt 10 ∧ Real.sqrt 10 ≤ 4 := by
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10), Real.sqrt_nonneg 10]
  have one := one_le_pow₀ hs.1 (n := n)
  have size : |(#(S n):ℝ) - (Real.sqrt 10 ^ (n+1) - Real.sqrt 10 ^ n)| ≤ 8 := (shell_range n).2
  rw [pow_succ] at size
  have bd : (#(S n):ℝ) ≤ 12 * Real.sqrt 10 ^ n := by
    linarith [(abs_le.mp size).2, mul_le_mul_of_nonneg_left hs.2
      (by positivity : 0 ≤ Real.sqrt 10 ^ n)]
  rw [← mul_assoc,abs_div,abs_of_pos (by positivity : 0 < Real.sqrt 10 ^ n),
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (#(S n))),div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left bd (abs_nonneg ((n:ℝ)*B n))]

lemma first_moment (A : ℕ → ℝ)
    (h : Tendsto (fun n : ℕ => A n - 2 * partialC n) atTop (𝓝 0)) :
    let S (n : ℕ) := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
    let M (n : ℕ) := ∑ k ∈ S n, 1 / Real.log (↑(k^2+k+41:ℕ))
    let T (i : ℕ) := Real.sqrt 10 ^ i / ((i:ℝ)*Real.log 10)
    Tendsto (fun n : ℕ => A n * M n / (T (n+1)-T n) - 2 * partialC n)
      atTop (𝓝 0) := by
  intro S M T
  let r (n : ℕ) := M n / (T (n+1)-T n)
  have bound (n : ℕ) (hn : 1 ≤ n) : |r n - 1| ≤ 48/(n:ℝ) := mass_relative n hn
  have rt : Tendsto r atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((eventually_ge_atTop 1).mono bound) (tendsto_natCast_atTop_atTop.const_div_atTop 48)
  have small : Tendsto (fun n => 2 * partialC n * (r n - 1)) atTop (𝓝 0) := by
    refine dominated_zero 96 product_over_n ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_of_nonneg (by positivity : 0 ≤ |partialC n| / n)]
    exact (mul_le_mul_of_nonneg_left (bound n hn) (by positivity : 0 ≤ 2 * |partialC n|)).trans
      (le_of_eq (by ring))
  have last := (h.mul rt).add small
  rw [zero_mul,zero_add] at last
  apply last.congr'
  filter_upwards with n
  unfold r
  ring

lemma combine (a b c d x y z w : ℕ → ℝ)
    (ha : Tendsto (fun n => a n / z n) atTop (𝓝 0))
    (hb : Tendsto (fun n => b n / z n - y n) atTop (𝓝 0))
    (hc : Tendsto (fun n => c n / z n) atTop (𝓝 0))
    (hd : Tendsto (fun n => d n / z n) atTop (𝓝 0))
    (hw : Tendsto (fun n => w n / z n) atTop (𝓝 0))
    (hz : ∀ᶠ n in atTop, 0 < z n)
    (bound : ∀ᶠ n in atTop, |x n - (a n + b n + c n + d n)| ≤ w n) :
    Tendsto (fun n => x n / z n - y n) atTop (𝓝 0) := by
  have rem : Tendsto (fun n => (x n - (a n + b n + c n + d n)) / z n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hw
    filter_upwards [hz,bound] with n hn he
    simp only [Function.comp_apply,abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right he hn.le
  have v := (((ha.add hb).add hc).add hd).add rem
  simp only [add_zero] at v
  apply v.congr'
  filter_upwards with n
  ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a319906_R1.H2 := by
  intro b0 a1 cofactor balanced
  let T (i : ℕ) := Real.sqrt 10 ^ i / ((i:ℝ)*Real.log 10)
  let S (n : ℕ) := (range (10^(n+1))).filter (fun k => 10^n ≤ k^2+k+41 ∧ k^2+k+41 < 10^(n+1))
  let f (k : ℕ) : ℕ := k^2+k+41
  let U (n : ℕ) := 100 * 2^(n/2)
  let B (n : ℕ) :=
    let u := U n
    ∑ d ∈ Icc 1 u, (moebius d:ℝ) * ((∑ x ∈ range d, if d ∣ x^2+x+41 then (1:ℝ) else 0) / d)
  let A (n : ℕ) :=
    let u := U n
    ∑ d ∈ Icc 1 u, -(moebius d:ℝ) * Real.log d * ((∑ x ∈ range d, if d ∣ x^2+x+41 then (1:ℝ) else 0) / d)
  let E (n : ℕ) :=
    let u := U n
    ∑ e ∈ Icc 2 u, ∑ k ∈ S n,
      if e ∣ f k then (moebius (f k / e):ℝ) * Real.log e / Real.log (f k) else 0
  let F (n : ℕ) :=
    let u := U n
    ∑ k ∈ S n, (∑ p ∈ (f k).divisorsAntidiagonal.filter (fun p => u < p.1 ∧ u < p.2),
      (moebius p.1:ℝ) * Real.log p.2) / Real.log (f k)
  apply combine _ _ _ _ (fun n => (a (n+1):ℝ)-a n) (fun n => 2*partialC n)
    (fun n => T (n+1)-T n) _ (zeroth B b0) (first_moment A a1)
    (transfer E cofactor) (transfer F balanced) cutoff_error
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact lt_of_lt_of_le (half_pos (scale_lower n hn).1) (scale_lower n hn).2
  · filter_upwards [eventually_ge_atTop 6] with n hn
    exact decade n (U n) (by omega) (cutoff_fits n hn)

end OMA.R_oeis_a319906_R1_H2_R1
