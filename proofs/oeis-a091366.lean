import OMAStatements.S_oeis_a091366
import Mathlib

open Filter Topology Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open OMA.S_oeis_a091366
noncomputable section
namespace A091366

open scoped Classical

/- 对每个阶 d，给所有本原 d 次单位根赋权 μ(d)/d。
   原数的筛取 d ≤ D 且与 10 互素的无平方因子数。
   数字立方和的筛只取与 6 互素的有限多个素数，先固定这组素数再取极限。 -/
def band (s : Finset ℕ) := s.biUnion fun d => primitiveRoots d ℂ
def mass (s : Finset ℕ) := ∑ d ∈ s, (d : ℝ)⁻¹
def coeff (z : ℂ) : ℂ := (μ (orderOf z) : ℂ) / orderOf z
def wave (s : Finset ℂ) (c : ℂ → ℂ) (n : ℕ) := ∑ z ∈ s, c z * z ^ n
def energy (s : Finset ℂ) (c : ℂ → ℂ) := ∑ z ∈ s, ‖c z‖ ^ 2

lemma mass_nn (s) : 0 ≤ mass s := by unfold mass; positivity
lemma energy_nn (s c) : 0 ≤ energy s c := by unfold energy; positivity

lemma band_sum {M : Type} [AddCommMonoid M] (s : Finset ℕ) (f : ℂ → M) :
    ∑ z ∈ band s, f z = ∑ d ∈ s, ∑ z ∈ primitiveRoots d ℂ, f z :=
  sum_biUnion fun _ _ _ _ h => IsPrimitiveRoot.disjoint h

set_option maxHeartbeats 800000 in
lemma ram {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hpd : ¬ p ∣ d) :
    ∑ z ∈ primitiveRoots d ℂ, z ^ p = (μ d : ℂ) := by
  let f := fun i => ∑ z ∈ primitiveRoots i ℂ, z ^ p
  let g := fun i : ℕ => if i = 1 then (1 : ℂ) else 0
  have h : ∀ n > 0, n ∈ {i : ℕ | ¬p ∣ i} → ∑ i ∈ n.divisors, f i = g n := by
    intro n hn hpn
    change ¬p ∣ n at hpn
    unfold f
    rw [← band_sum, band, ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    by_cases h1 : n = 1
    · subst n
      simp [g, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    rw [show g n = 0 from if_neg h1]
    obtain ⟨a,ha⟩ : ∃ a : ℂ, IsPrimitiveRoot a n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
    have hne := (ha.pow_of_coprime p (hp.coprime_iff_not_dvd.mpr hpn)).ne_one
      (show 1 < n by omega)
    let t := Polynomial.nthRootsFinset n (1 : ℂ)
    have hs : ∑ z ∈ t, (a * z) ^ p = ∑ z ∈ t, z ^ p := by
      apply sum_nbij' (fun z => a * z) (fun z => a⁻¹ * z)
      · intro z hz
        simp only [t, Polynomial.mem_nthRootsFinset hn] at *
        rw [mul_pow, ha.pow_eq_one, hz, one_mul]
      · intro z hz
        simp only [t, Polynomial.mem_nthRootsFinset hn] at *
        rw [mul_pow, inv_pow, ha.pow_eq_one, hz, inv_one, one_mul]
      · intro z _; exact inv_mul_cancel_left₀ (ha.ne_zero hn.ne') z
      · intro z _; exact mul_inv_cancel_left₀ (ha.ne_zero hn.ne') z
      · intros; rfl
    simp_rw [mul_pow, ← mul_sum] at hs
    by_contra hne'
    exact hne ((mul_eq_right₀ hne').mp hs)
  have hi := (sum_eq_iff_sum_mul_moebius_eq_on (f := f) (g := g) {i : ℕ | ¬p ∣ i}
    (fun _ _ hab hb ha => hb (dvd_trans ha hab))).mp h d hd hpd
  rw [← show (∑ x ∈ d.divisorsAntidiagonal, (μ x.1 : ℂ) * g x.2) = ∑ z ∈ primitiveRoots d ℂ, z ^ p from hi]
  rw [sum_eq_single_of_mem (d,1) (Nat.mem_divisorsAntidiagonal.mpr (by simp [hd.ne']))]
  · simp [g]
  · rintro ⟨a,b⟩ hab hne
    obtain ⟨he,_⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    have hb : b ≠ 1 := by
      rintro rfl
      simp at he
      exact hne (by simp [he])
    simp [g,hb]

lemma band_wave (s : Finset ℕ) (p : ℕ) :
    wave (band s) coeff p =
      ∑ d ∈ s, (μ d : ℂ) / d * ∑ z ∈ primitiveRoots d ℂ, z ^ p := by
  rw [wave, band_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun z hz => by
    rw [coeff, ← (isPrimitiveRoot_of_mem_primitiveRoots hz).eq_orderOf]

lemma term_prime {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hs : Squarefree d) (h : ¬ p ∣ d) :
    (μ d : ℂ) / d * (∑ z ∈ primitiveRoots d ℂ, z ^ p) = (d : ℂ)⁻¹ := by
  rw [ram hp hd h, div_mul_eq_mul_div, ← sq, ← Int.cast_pow,
    moebius_sq_eq_one_of_squarefree hs, Int.cast_one, one_div]

lemma band_energy (s : Finset ℕ) (hs : ∀ d ∈ s, Squarefree d) :
    energy (band s) coeff ≤ mass s := by
  rw [energy, band_sum, mass]
  refine sum_le_sum fun d hd => ?_
  have hpos := (hs d hd).ne_zero
  calc
    _ = ∑ _z ∈ primitiveRoots d ℂ, ((d : ℝ)⁻¹) ^ 2 := by
      refine sum_congr rfl fun z hz => ?_
      rw [coeff, ← (isPrimitiveRoot_of_mem_primitiveRoots hz).eq_orderOf, norm_div,
        Complex.norm_natCast, Complex.norm_intCast, ← Int.cast_abs,
        abs_moebius_eq_one_of_squarefree (hs d hd), Int.cast_one, one_div]
    _ ≤ (d : ℝ)⁻¹ := by
      rw [sum_const, nsmul_eq_mul, Complex.card_primitiveRoots]
      calc
        _ ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ 2 := by gcongr; exact Nat.totient_le d
        _ = _ := by field_simp

def levels (D : ℕ) := (Icc 1 D).filter fun d => Squarefree d ∧ d.Coprime 10

lemma wave_large {p D : ℕ} (hp : p.Prime) (hD : D < p) :
    wave (band (levels D)) coeff p = (mass (levels D) : ℂ) := by
  rw [band_wave, mass, Complex.ofReal_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd,hs,-⟩ := mem_filter.mp hd
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
  rw [term_prime hp hd1 hs (Nat.not_dvd_of_pos_of_lt hd1 (hd2.trans_lt hD))]
  simp

lemma wave_small {s : Finset ℕ} (hs : ∀ d ∈ s, d.Prime) {p : ℕ} (hp : p.Prime) :
    mass s - 1 ≤ ‖wave (band s) coeff p‖ := by
  have hh : wave (band s) coeff p = (mass s : ℂ) - (if p ∈ s then 1 else 0) := by
    rw [band_wave, mass, Complex.ofReal_sum, ← sum_ite_eq' s p (fun _ => (1 : ℂ)), ← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    by_cases e : d = p
    · subst d
      have he : ∑ z ∈ primitiveRoots p ℂ, z ^ p = ((p - 1 : ℕ) : ℂ) := by
        rw [sum_congr rfl (g := fun _ => (1 : ℂ))
          (fun z hz => (isPrimitiveRoot_of_mem_primitiveRoots hz).pow_eq_one)]
        simp [Complex.card_primitiveRoots, Nat.totient_prime hp]
      rw [he, moebius_apply_prime hp, Nat.cast_sub hp.one_le, if_pos rfl]
      have := hp.ne_zero
      push_cast
      field_simp
      ring
    · rw [term_prime hp (hs d hd).pos (hs d hd).squarefree
        (fun h => e ((Nat.prime_dvd_prime_iff_eq hp (hs d hd)).mp h).symm)]
      simp [e]
  rw [hh]
  split
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact le_abs_self _
  · rw [sub_zero, Complex.norm_real, Real.norm_eq_abs]; linarith [le_abs_self (mass s)]

-- 将正整数分解成平方数、10 的因子和与 10 互素的无平方因子数，比较调和和。
set_option maxHeartbeats 800000 in
lemma mass_big : ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, Real.log D ≤ C * mass (levels D) := by
  let F := fun b : ℕ => ((b : ℝ)^2)⁻¹
  let T := ∑' b, F b
  have ht : Summable F := Real.summable_nat_pow_inv.mpr (by decide)
  have ht0 : 0 ≤ T := tsum_nonneg fun _ => by unfold F; positivity
  let r := Icc 1 10
  have hr := mass_nn r
  refine ⟨T * mass r + 1, by positivity, fun D => ?_⟩
  let s := Icc 1 D ×ˢ (r ×ˢ levels D)
  let g := fun t : ℕ × ℕ × ℕ => t.1^2 * (t.2.1 * t.2.2)
  have sub : Icc 1 D ⊆ s.image g := by
    intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have hab : a ≤ D := (Nat.le_of_dvd hn1 ⟨b^2, by rw [mul_comm, he]⟩).trans hn2
    have hbD : b ≤ D := (Nat.le_of_dvd hn1 (dvd_trans (dvd_pow_self b (by decide : 2 ≠ 0))
      (show b^2 ∣ n from ⟨a,he.symm⟩))).trans hn2
    let j := a.gcd 10
    have hj : j ∣ a := Nat.gcd_dvd_left _ _
    have je : j * (a / j) = a := Nat.mul_div_cancel' hj
    have hjp : 0 < j := Nat.gcd_pos_of_pos_left _ ha
    have hjd : 0 < a / j := Nat.div_pos (Nat.le_of_dvd ha hj) hjp
    refine mem_image.mpr ⟨(b,j,a/j), mem_product.mpr ⟨mem_Icc.mpr ⟨hb,hbD⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨hjp, Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hjd,(Nat.div_le_self _ _).trans hab⟩,
        hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hj), Nat.coprime_div_gcd_of_squarefree hs (by decide)⟩⟩⟩, ?_⟩
    exact (congrArg (b ^ 2 * ·) je).trans he
  have hF : ∑ b ∈ Icc 1 D, F b ≤ T := ht.sum_le_tsum _ (fun _ _ => by unfold F; positivity)
  calc
    _ ≤ (harmonic D : ℝ) := by simpa using log_le_harmonic_floor D (Nat.cast_nonneg D)
    _ = mass (Icc 1 D) := by simp [mass, harmonic_eq_sum_Icc]
    _ ≤ mass (s.image g) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ ∑ t ∈ s, (g t : ℝ)⁻¹ := sum_image_le_of_nonneg (f := fun n : ℕ => (n : ℝ)⁻¹)
        (fun _ _ => by positivity)
    _ = ((∑ b ∈ Icc 1 D, F b) * mass r) * mass (levels D) := by
      rw [mul_assoc]
      simp only [s,g, sum_product, Nat.cast_mul, Nat.cast_pow, mul_inv, mass, F,
        sum_mul_sum]
      simp only [mul_sum]
    _ ≤ _ := by
      have := mass_nn (levels D)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hF hr).trans
        (le_add_of_nonneg_right zero_le_one)) this

set_option maxHeartbeats 800000 in
lemma prime_set (B : ℝ) :
    ∃ s : Finset ℕ, B < mass s ∧ ∀ d ∈ s, d.Prime ∧ d.Coprime 6 := by
  by_contra! hn
  apply not_summable_one_div_on_primes
  let f := Set.indicator {p | Nat.Prime p} fun n => (1 : ℝ) / n
  have hf : 0 ≤ f := fun n => Set.indicator_nonneg (fun _ _ => by positivity) _
  refine summable_of_sum_le hf (c := (∑ n ∈ range 7, f n) + B) fun s => ?_
  let t := s.filter fun p => Nat.Prime p ∧ p.Coprime 6
  have ht : mass t ≤ B := by
    by_contra! h
    obtain ⟨d,hd,hp⟩ := hn t h
    exact hp (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2
  have he : ∑ p ∈ t, f p = mass t := by
    apply sum_congr rfl
    intro p hp
    simp [f, (mem_filter.mp hp).2.1]
  calc
    _ = ∑ p ∈ s with p.Prime, f p := by
      rw [sum_filter]
      exact sum_congr rfl fun p _ => by by_cases h : p.Prime <;> simp [h, f]
    _ ≤ ∑ p ∈ range 7 ∪ t, f p := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf i)
      intro p hp
      obtain ⟨hps,hp⟩ := mem_filter.mp hp
      by_cases h : p < 7
      · exact mem_union_left _ (mem_range.mpr h)
      exact mem_union_right _ (mem_filter.mpr ⟨hps, hp, hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))⟩)
    _ ≤ _ := by
      have hint : 0 ≤ ∑ i ∈ range 7 ∩ t, f i := sum_nonneg fun i _ => hf i
      linarith [sum_union_inter (s₁ := range 7) (s₂ := t) (f := f)]

lemma blocks (a b : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ range (a*b), f n = ∑ j ∈ range b, ∑ i ∈ range a, f (i + a*j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp_rw [Nat.add_comm (a*b)]

lemma s_digit {i : ℕ} (hi : i < 10) (j : ℕ) : s3 (i + 10*j) = i^3 + s3 j := by
  by_cases h : i ≠ 0 ∨ j ≠ 0
  · simp [s3, Nat.digits_add 10 (by decide) i j hi h]
  · push Not at h
    simp [h.1,h.2]

lemma s_join (k : ℕ) {i : ℕ} (hi : i < 10^k) (j : ℕ) :
    s3 (i + 10^k*j) = s3 i + s3 j := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this, s3]
  | succ k ih =>
    have hm := Nat.mod_lt i (by decide : 0 < 10)
    have hd : i / 10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      (by rwa [← pow_succ])
    rw [show i + 10^(k+1)*j = i%10 + 10*(i/10 + 10^k*j) by
          rw [pow_succ', mul_add, ← add_assoc, Nat.mod_add_div, mul_assoc],
        s_digit hm, ih hd, ← add_assoc, ← s_digit hm, Nat.mod_add_div]

def digit (k : ℕ) (u z : ℂ) := ∑ n ∈ range (10^k), u ^ s3 n * z ^ n

lemma digit_add (k l : ℕ) (u z : ℂ) :
    digit (k+l) u z = digit k u z * digit l u (z ^ (10^k)) := by
  unfold digit
  rw [pow_add, blocks, mul_comm, sum_mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i hi => ?_
  rw [s_join k (mem_range.mp hi), pow_add, pow_add, pow_mul]
  ring

-- 若三角不等式取等，数字 0、1、2 的相位相同，故 u^6 = 1。
set_option maxHeartbeats 800000 in
lemma digit_lt {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (hu6 : u^6 ≠ 1) :
    ‖digit 1 u z‖ < 10 := by
  let f := fun n : ℕ => u ^ s3 n * z ^ n
  have hf (n) : ‖f n‖ = 1 := by simp [f, norm_pow,hu,hz]
  have h0 : f 0 = 1 := by simp [f,s3]
  have h1 : f 1 = u*z := by have h : s3 1 = 1 := by decide
                            simp [f,h]
  have h2 : f 2 = u^8*z^2 := by have h : s3 2 = 8 := by decide
                                simp [f,h]
  have h3 : ‖(f 0 + f 1) + f 2‖ < 3 := by
    have a := norm_add_le (f 0) (f 1)
    have b := norm_add_le (f 0 + f 1) (f 2)
    by_contra! h
    have e := norm_add_eq_iff_real.mp (show ‖f 0 + f 1‖ = ‖f 0‖ + ‖f 1‖ by
      linarith [hf 0,hf 1,hf 2])
    rw [hf,hf,one_smul,one_smul] at e
    have v := norm_add_eq_iff_real.mp (show ‖f 0 + f 1 + f 2‖ = ‖f 0 + f 1‖ + ‖f 2‖ by
      linarith [hf 0,hf 1,hf 2])
    have h01 : ‖f 0 + f 1‖ = 2 := by rw [← e,h0]; norm_num
    rw [hf,h01,one_smul, ← e,h0, two_smul, h2] at v
    rw [h0,h1] at e
    apply hu6
    linear_combination (-(1:ℂ)/2)*v + u^6 * (1 + u*z) * e
  change ‖∑ n ∈ range (3+7), f n‖ < 10
  rw [sum_range_add]
  refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_lt_of_le
    (add_lt_add_of_lt_of_le (b := 3) ?_ (norm_sum_le _ _)) ?_)
  · simpa [sum_range_succ] using h3
  · norm_num [hf]

set_option maxHeartbeats 800000 in
lemma digit_decay {u : ℂ} (hu : ‖u‖ = 1) (hu6 : u^6 ≠ 1) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ‖digit k u z‖ ≤ δ * ↑(10^k : ℕ) := by
  have hone : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  obtain ⟨a,ha,hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨_,hone⟩
    (f := fun z => ‖digit 1 u z‖) (by unfold digit; fun_prop)
  have h : ‖digit 1 u a‖ < 10 := digit_lt hu (by simpa using ha) hu6
  have hn (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) : ‖digit k u z‖ ≤ ‖digit 1 u a‖ ^ k := by
    induction k generalizing z with
    | zero => simp [digit, s3]
    | succ k ih =>
      rw [digit_add, norm_mul, pow_succ]
      exact mul_le_mul (ih z hz) (hm (show z ^ (10^k) ∈ Metric.sphere (0 : ℂ) 1 by
        simp [norm_pow,hz])) (norm_nonneg _) (by positivity)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ ‖digit 1 u a‖ / 10)
    (by linarith)).eventually (gt_mem_nhds hδ)] with k hk z hz
  rw [div_pow, div_lt_iff₀ (by positivity)] at hk
  push_cast
  exact (hn k z hz).trans hk.le

lemma expand (s : Finset ℂ) (c : ℂ → ℂ) (N : ℕ) (f : ℕ → ℕ) (a : ℕ → ℂ) :
    ∑ n ∈ range N, a n * ((‖wave s c (f n)‖ ^ 2 : ℝ) : ℂ) =
      ∑ z ∈ s, ∑ w ∈ s, c z * conj (c w) *
        ∑ n ∈ range N, a n * (z * conj w) ^ (f n) := by
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', wave, map_sum, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun n _ => ?_
  simp only [map_mul, map_pow, mul_pow]
  ring

lemma schur_half (s : Finset ℂ) (c : ℂ → ℂ) (K : ℂ → ℂ → ℂ) {B : ℝ}
    (h : ∀ z ∈ s, ∑ w ∈ s, ‖K z w‖ ≤ B) :
    ∑ z ∈ s, ∑ w ∈ s, ‖c z‖ ^ 2 * ‖K z w‖ ≤ B * energy s c := by
  rw [energy, mul_comm, sum_mul]
  refine sum_le_sum fun z hz => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h z hz) (by positivity)

lemma schur (s : Finset ℂ) (c : ℂ → ℂ) (K : ℂ → ℂ → ℂ) {B : ℝ}
    (h : ∀ z ∈ s, ∑ w ∈ s, ‖K z w‖ ≤ B)
    (h' : ∀ w ∈ s, ∑ z ∈ s, ‖K z w‖ ≤ B) :
    ‖∑ z ∈ s, ∑ w ∈ s, c z * conj (c w) * K z w‖ ≤ B * energy s c := by
  have h1 := schur_half s c K h
  have h2 := schur_half s c (fun w z => K z w) h'
  rw [sum_comm] at h2
  refine (norm_sum_le _ _).trans ?_
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine le_trans ?_ (show _ ≤ 2 * (B * energy s c) from
    (add_le_add h1 h2).trans (two_mul _).symm.le)
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]
  nlinarith [mul_nonneg (sq_nonneg (‖c z‖ - ‖c w‖)) (norm_nonneg (K z w))]

lemma wave_bound {s : Finset ℂ} (c : ℂ → ℂ) {k : ℕ} (u : ℂ) {B : ℝ}
    (h : ∀ v : ℂ, v = u ∨ v = conj u → ∀ w ∈ s,
      ∑ z ∈ s, ‖digit k v (z * conj w)‖ ≤ B) :
    ‖∑ n ∈ range (10^k), u ^ s3 n * ((‖wave s c n‖ ^ 2 : ℝ) : ℂ)‖ ≤ B * energy s c := by
  rw [expand s c (10^k) (fun n => n) (fun n => u ^ s3 n)]
  refine schur s c (fun z w => digit k u (z * conj w)) ?_ (h u (.inl rfl))
  intro z hz
  refine le_trans (sum_le_sum fun w _ => le_of_eq ?_) (h _ (.inr rfl) z hz)
  rw [← Complex.norm_conj (digit _ _ _)]
  simp [digit, mul_comm (conj z) w]

lemma band_info {s : Finset ℕ} {z : ℂ} (hz : z ∈ band s) :
    ∃ d ∈ s, 0 < d ∧ z^d = 1 ∧ ‖z‖ = 1 := by
  obtain ⟨d,hd,h⟩ := mem_biUnion.mp hz
  have hd0 : d ≠ 0 := by rintro rfl; simp at h
  have hroot := isPrimitiveRoot_of_mem_primitiveRoots h
  exact ⟨d,hd,Nat.pos_of_ne_zero hd0,hroot.pow_eq_one,hroot.norm'_eq_one hd0⟩

lemma period_bound {z : ℂ} {d : ℕ} (hd : 0 < d) (hz : z^d = 1) (hne : z ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, z ^ n‖ ≤ (d : ℝ) := by
  have hn := Complex.norm_eq_one_of_pow_eq_one hz hd.ne'
  let r := N % d
  have e : z^N = z^r := by
    conv_lhs => rw [← Nat.mod_add_div N d, pow_add, pow_mul, hz, one_pow, mul_one]
  rw [geom_sum_eq hne, e, ← geom_sum_eq hne]
  refine (norm_sum_le _ _).trans ?_
  simpa [norm_pow,hn] using (Nat.mod_lt N hd).le

lemma unit_mul {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj',hz]; norm_num

lemma band_card (D : ℕ) : (band (levels D)).card ≤ D^2 := by
  have hc : (levels D).card ≤ D := by
    apply le_trans (card_filter_le _ _)
    simp
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ levels D, D := by
      refine sum_le_sum fun i hi => ?_
      rw [Complex.card_primitiveRoots]
      exact (Nat.totient_le i).trans (mem_Icc.mp (mem_filter.mp hi).1).2
    _ ≤ _ := by rw [sum_const, smul_eq_mul,sq]; gcongr

-- 非对角项的周期至多 D²，每行至多 D² 项。完整周期的和为零。
set_option maxHeartbeats 800000 in
lemma basic_row {D k : ℕ} (hk : D^4 ≤ 10^k) {w : ℂ} (hw : w ∈ band (levels D)) :
    ∑ z ∈ band (levels D), ‖digit k 1 (z * conj w)‖ ≤ 2 * ↑(10^k : ℕ) := by
  obtain ⟨a,ha,ha0,hwa,hwn⟩ := band_info hw
  have haD := (mem_Icc.mp (mem_filter.mp ha).1).2
  calc
    _ ≤ ∑ z ∈ band (levels D), ((if w = z then (↑(10^k : ℕ) : ℝ) else 0) + ↑(D^2 : ℕ)) := by
      refine sum_le_sum fun z hz => ?_
      split
      next h =>
        subst z
        rw [unit_mul hwn]
        simp [digit]
      next h =>
        obtain ⟨b,hb,hb0,hzb,_⟩ := band_info hz
        have hbD := (mem_Icc.mp (mem_filter.mp hb).1).2
        have e : (z * conj w) ^ (a*b) = 1 := by
          rw [mul_pow, ← map_pow, pow_mul w, hwa, mul_comm a b, pow_mul, hzb]
          simp
        have ne : z * conj w ≠ 1 := by
          intro he
          exact h (mul_right_cancel₀ (show conj w ≠ 0 by
            intro hh; have := unit_mul hwn; simp [hh] at this) ((unit_mul hwn).trans he.symm))
        simp only [digit,one_pow,one_mul,zero_add]
        refine (period_bound (Nat.mul_pos ha0 hb0) e ne _).trans ?_
        exact_mod_cast (show a*b ≤ D^2 by rw [sq]; gcongr)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ hw, sum_const,nsmul_eq_mul,two_mul]
      refine add_le_add le_rfl ?_
      exact_mod_cast (show (band (levels D)).card * D^2 ≤ 10^k by
        grw [band_card]; exact le_trans (by ring_nf; exact le_rfl : D^2*D^2 ≤ D^4) hk)

lemma base_bound {D k : ℕ} (hk : D^4 ≤ 10^k) (c : ℂ → ℂ) :
    ∑ n ∈ range (10^k), ‖wave (band (levels D)) c n‖ ^ 2 ≤
      2 * ↑(10^k : ℕ) * energy (band (levels D)) c := by
  have hh := wave_bound (s := band (levels D)) (k := k) c 1
    (B := 2 * ↑(10^k : ℕ)) (by
      intro v hv w hw
      have eq : v = 1 := by simpa using hv
      rw [eq]
      exact basic_row hk hw)
  simp only [one_pow, one_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

-- 对偶化平方和上界，使其可用于任意模长为 1 的序列。
set_option maxHeartbeats 800000 in
lemma dual {D k : ℕ} (hk : D^4 ≤ 10^k) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) :
    ∑ z ∈ band (levels D), ‖∑ n ∈ range (10^k), f n * z^n‖ ^ 2 ≤
      2 * (↑(10^k : ℕ) : ℝ)^2 := by
  let s := band (levels D)
  let c := fun z : ℂ => conj (∑ n ∈ range (10^k), f n * z^n)
  have he : energy s c = ∑ z ∈ s, ‖∑ n ∈ range (10^k), f n * z^n‖ ^ 2 := by
    simp only [energy,c,Complex.norm_conj]
  change ∑ z ∈ s, _ ≤ _
  rw [← he]
  have hw : ∑ n ∈ range (10^k), f n * wave s c n = (energy s c : ℂ) := by
    rw [he, Complex.ofReal_sum]
    simp only [wave,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj',sum_mul]
    refine sum_congr rfl fun n _ => ?_
    unfold c
    ring
  have h : energy s c ≤ ∑ n ∈ range (10^k), 1 * ‖wave s c n‖ := by
    have ht := norm_sum_le (range (10^k)) (fun n => f n * wave s c n)
    rw [hw, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (energy_nn _ _)] at ht
    simpa [norm_mul,hf] using ht
  have h2 := (pow_le_pow_left₀ (energy_nn _ _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq _ (fun _ => (1:ℝ)) (fun n => ‖wave s c n‖))
  simp only [one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (base_bound hk c) (by positivity))
  by_cases e : energy s c = 0
  · rw [e]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (energy_nn s c) (Ne.symm e))
  convert h3 using 1 <;> unfold s <;> ring

lemma shift (D k : ℕ) (f : ℂ → ℝ) :
    ∑ z ∈ band (levels D), f (z ^ (10^k)) = ∑ z ∈ band (levels D), f z := by
  rw [band_sum, band_sum]
  refine sum_congr rfl fun d hd => ?_
  have h0 : NeZero d := ⟨(mem_filter.mp hd).2.1.ne_zero⟩
  have hc := ((mem_filter.mp hd).2.2.pow_right k).symm
  rw [← sum_attach, ← sum_attach (primitiveRoots d ℂ) f]
  exact Fintype.sum_equiv (IsPrimitiveRoot.primitiveRootsPowEquivOfCoprime (R := ℂ) hc) _ _
    (by intro z; rfl)

lemma dual_digit {D k : ℕ} (hk : D^4 ≤ 10^k) {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∑ z ∈ band (levels D), ‖digit k u (z * w)‖ ^ 2 ≤ 2 * (↑(10^k : ℕ) : ℝ)^2 := by
  have h := dual hk (fun n => u ^ s3 n * w ^ n) (by intro n; simp [norm_pow,hu,hw])
  simpa only [digit, mul_pow, mul_assoc, mul_comm w, mul_comm (w ^ _)] using h

/- 将 3k 位分成三段。前两段用对偶估计和 Cauchy–Schwarz 不等式，
   末段用单个数字产生的一致衰减。中间一段的频率置换由 shift 给出。 -/
set_option maxHeartbeats 800000 in
lemma triple_row {D k : ℕ} (hk : D^4 ≤ 10^k) {u : ℂ} (hu : ‖u‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (hu' : ∀ z : ℂ, ‖z‖ = 1 → ‖digit k u z‖ ≤ δ * ↑(10^k : ℕ))
    {w : ℂ} (hw : w ∈ band (levels D)) :
    ∑ z ∈ band (levels D), ‖digit (k+k+k) u (z * conj w)‖ ≤ 2 * δ * ↑(10^(k+k+k) : ℕ) := by
  let s := band (levels D)
  let Y := (10^k : ℕ)
  let F := fun z : ℂ => ‖digit k u (z * conj w)‖
  let G := fun z : ℂ => ‖digit k u (z^Y * (conj w)^Y)‖
  obtain ⟨_,_,_,_,hw1⟩ := band_info hw
  have hw' : ‖conj w‖ = 1 := by simp [hw1]
  have hF : ∑ z ∈ s, F z ^ 2 ≤ 2 * (Y:ℝ)^2 := dual_digit hk hu hw'
  have hG : ∑ z ∈ s, G z ^ 2 ≤ 2 * (Y:ℝ)^2 := by
    rw [show (∑ z ∈ s, G z ^ 2) =
      ∑ z ∈ s, ‖digit k u (z * (conj w)^Y)‖ ^ 2 from shift D k
        (fun z => ‖digit k u (z * (conj w)^Y)‖ ^ 2)]
    exact dual_digit hk hu (by rw [norm_pow,hw',one_pow])
  have hfg : ∑ z ∈ s, F z * G z ≤ 2 * (Y:ℝ)^2 := by
    have he : ∑ z ∈ s, 2*(F z * G z) ≤ ∑ z ∈ s, (F z^2 + G z^2) :=
      sum_le_sum fun z _ => by nlinarith [sq_nonneg (F z - G z)]
    rw [← mul_sum,sum_add_distrib] at he
    linarith
  calc
    _ ≤ ∑ z ∈ s, F z * G z * (δ * (Y:ℝ)) := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨_,_,_,_,hz1⟩ := band_info hz
      rw [digit_add, digit_add, norm_mul, norm_mul, mul_pow z]
      exact mul_le_mul_of_nonneg_left (hu' _ (by simp [norm_pow,hz1,hw1])) (by positivity)
    _ ≤ 2 * (Y:ℝ)^2 * (δ * (Y:ℝ)) := by
      rw [← sum_mul]; gcongr
    _ = _ := by rw [pow_add, pow_add]; simp only [Nat.cast_mul,Y]; ring

def twist (k D : ℕ) (u : ℂ) :=
  ∑ n ∈ range (10^k), u ^ s3 n * ((‖wave (band (levels D)) coeff n‖ ^ 2 : ℝ) : ℂ)

lemma level_energy (D : ℕ) : energy (band (levels D)) coeff ≤ mass (levels D) :=
  band_energy _ fun _ hd => (mem_filter.mp hd).2.1

lemma trivial_twist {D k : ℕ} (hk : D^4 ≤ 10^k) :
    ‖twist k D 1‖ ≤ 2 * ↑(10^k : ℕ) * mass (levels D) := by
  have h := wave_bound (s := band (levels D)) (k := k) coeff 1
    (B := 2 * ↑(10^k : ℕ)) (by
      intro v hv w hw
      have eq : v = 1 := by simpa using hv
      rw [eq]
      exact basic_row hk hw)
  exact h.trans (mul_le_mul_of_nonneg_left (level_energy D) (by positivity))

lemma nontrivial_twist {u : ℂ} (hu : ‖u‖ = 1) (hu6 : u^6 ≠ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, D^4 ≤ 10^k →
      ‖twist (k+k+k) D u‖ ≤ 2 * δ * ↑(10^(k+k+k) : ℕ) * mass (levels D) := by
  have hcu : ‖conj u‖ = 1 := by simp [hu]
  have hc6 : (conj u)^6 ≠ 1 := by
    rw [← map_pow]
    intro h
    exact hu6 ((starRingEnd ℂ).injective (h.trans (map_one _).symm))
  filter_upwards [digit_decay hu hu6 δ hδ, digit_decay hcu hc6 δ hδ] with k hk hk' D hD
  refine (wave_bound (s := band (levels D)) (k := k+k+k) coeff u
    (B := 2 * δ * ↑(10^(k+k+k) : ℕ)) ?_).trans
    (mul_le_mul_of_nonneg_left (level_energy D) (by positivity))
  rintro v (rfl|rfl) w hw
  · exact triple_row hD hu hδ hk hw
  · exact triple_row hD hcu hδ hk' hw

lemma band_pair {s : Finset ℕ} (hs : ∀ d ∈ s, d.Coprime 6)
    {z w : ℂ} (hz : z ∈ band s) (hw : w ∈ band s) (hne : z ≠ w) :
    ‖z * conj w‖ = 1 ∧ (z * conj w)^6 ≠ 1 := by
  obtain ⟨a,ha,ha0,hza,hz1⟩ := band_info hz
  obtain ⟨b,hb,hb0,hwb,hw1⟩ := band_info hw
  refine ⟨by simp [hz1,hw1], fun h => ?_⟩
  have e : (z * conj w) ^ (a*b) = 1 := by
    rw [mul_pow, ← map_pow, pow_mul z, hza, mul_comm a b, pow_mul, hwb]
    simp
  obtain ⟨i,hi,hr⟩ := IsPrimitiveRoot.exists_pos h (by decide : (6:ℕ) ≠ 0)
  have hd := Nat.dvd_gcd ((hr.pow_eq_one_iff_dvd _).mp e) ((hr.pow_eq_one_iff_dvd _).mp h)
  rw [((hs a ha).mul_left (hs b hb)).gcd_eq_one, Nat.dvd_one] at hd
  subst i
  rw [IsPrimitiveRoot.one_right_iff] at hr
  exact hne (mul_right_cancel₀ (show conj w ≠ 0 by
    intro hh; have := unit_mul hw1; simp [hh] at this) (hr.trans (unit_mul hw1).symm))

lemma row_aux (t : Finset ℂ) {A : ℝ} (ha : 0 ≤ A) (K : ℂ → ℂ) {w : ℂ} (hw : w ∈ t)
    (h : ‖K w‖ ≤ 2 * A) (h' : ∀ z ∈ t, z ≠ w → ‖K z‖ ≤ 2 / (t.card + 1 : ℝ) * A) :
    ∑ z ∈ t, ‖K z‖ ≤ 4 * A := by
  have hb : 0 ≤ 2 / (t.card + 1 : ℝ) * A := by positivity
  calc
    _ ≤ ∑ z ∈ t, ((if w = z then 2 * A else 0) + 2 / (t.card + 1 : ℝ) * A) := by
      refine sum_le_sum fun z hz => ?_
      split
      next he => subst z; exact h.trans (le_add_of_nonneg_right hb)
      next he => rw [zero_add]; exact h' z hz (Ne.symm he)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ hw,sum_const,nsmul_eq_mul]
      field_simp
      linarith

def total (k D : ℕ) (s : Finset ℕ) := ∑ n ∈ range (10^k),
  ‖wave (band (levels D)) coeff n‖ ^ 2 * ‖wave (band s) coeff (s3 n)‖ ^ 2

-- 展开数字立方和的筛权。各非对角项都可任意小，且频率集合固定。
set_option maxHeartbeats 800000 in
lemma joint {s : Finset ℕ} (hs : ∀ d ∈ s, d.Prime ∧ d.Coprime 6) :
    ∀ᶠ k : ℕ in atTop, ∀ D : ℕ, D^4 ≤ 10^k →
      total (k+k+k) D s ≤ 4 * (↑(10^(k+k+k) : ℕ) * mass (levels D)) * mass s := by
  let t := band s
  let δ := 1 / (t.card + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : ∀ᶠ k : ℕ in atTop, ∀ z ∈ t, ∀ w ∈ t, z ≠ w → ∀ D : ℕ, D^4 ≤ 10^k →
      ‖twist (k+k+k) D (z * conj w)‖ ≤ 2 * δ * ↑(10^(k+k+k) : ℕ) * mass (levels D) := by
    refine (eventually_all_finset t).mpr fun z hz => (eventually_all_finset t).mpr fun w hw => ?_
    by_cases h : z = w
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    obtain ⟨hn,h6⟩ := band_pair (fun d hd => (hs d hd).2) hz hw h
    filter_upwards [nontrivial_twist hn h6 hδ] with k hk _
    exact hk
  filter_upwards [he] with k hk D hD
  let l := k+k+k
  let A := (↑(10^l : ℕ) : ℝ) * mass (levels D)
  have ha : 0 ≤ A := mul_nonneg (by positivity) (mass_nn _)
  let K := fun z w : ℂ => twist l D (z * conj w)
  have diag : ∀ w ∈ t, ‖K w w‖ ≤ 2 * A := by
    intro w hw
    obtain ⟨_,_,_,_,hw1⟩ := band_info hw
    unfold K A
    rw [unit_mul hw1, ← mul_assoc]
    exact trivial_twist (hD.trans (Nat.pow_le_pow_right (by decide) (by unfold l; omega)))
  have off : ∀ z ∈ t, ∀ w ∈ t, z ≠ w → ‖K z w‖ ≤ 2 / (t.card + 1 : ℝ) * A := by
    intro z hz w hw h
    refine (hk z hz w hw h D hD).trans_eq ?_
    unfold δ A l
    ring
  have hb := schur t coeff K (B := 4*A)
    (fun z hz => row_aux t ha (K z) hz (diag z hz) fun w hw h => off z hz w hw h.symm)
    (fun w hw => row_aux t ha (fun z => K z w) hw (diag w hw) fun z hz h => off z hz w hw h)
  have hsum : (total l D s : ℂ) = ∑ z ∈ t, ∑ w ∈ t, coeff z * conj (coeff w) * K z w := by
    unfold total
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
    rw [expand t coeff (10^l) s3 (fun n => ((‖wave (band (levels D)) coeff n‖ ^ 2 : ℝ) : ℂ))]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    congr 1
    exact sum_congr rfl fun n _ => mul_comm _ _
  rw [← hsum,Complex.norm_real,Real.norm_eq_abs] at hb
  exact ((le_abs_self _).trans hb).trans (mul_le_mul_of_nonneg_left
    (band_energy s fun d hd => (hs d hd).1.squarefree) (by positivity))

def good (x : ℕ) := (range (x+1)).filter fun p => p.Prime ∧ (s3 p).Prime

lemma mass_le (D : ℕ) : mass (levels D) ≤ (D : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ levels D, (1:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have h1 : 1 ≤ (i:ℝ) := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hi).1).1
      exact inv_le_one_of_one_le₀ h1
    _ ≤ _ := by
      have h : (levels D).card ≤ D := by
        apply le_trans (card_filter_le _ _)
        simp
      simpa using h

set_option maxHeartbeats 800000 in
lemma count_bound {s : Finset ℕ} (hs : ∀ d ∈ s, d.Prime ∧ d.Coprime 6)
    (hs2 : 2 ≤ mass s) {D k x : ℕ} (hsD : mass s ≤ D)
    (hx : x < 10^k) (hN : D^3 ≤ 10^k)
    (ht : total k D s ≤ 4 * (↑(10^k : ℕ) * mass (levels D)) * mass s) :
    ((good x).card : ℝ) * mass (levels D) * mass s ≤ 18 * ↑(10^k : ℕ) := by
  let b := (good x).filter (D < ·)
  let M := mass (levels D)
  let L := mass s
  let N := (↑(10^k : ℕ) : ℝ)
  have hM : 0 ≤ M := mass_nn _
  have hL : 0 ≤ L := mass_nn _
  have hn : 0 ≤ N := by unfold N; positivity
  have hc : ((good x).card : ℝ) ≤ (D:ℝ)+1+b.card := by
    have hsub : good x ⊆ range (D+1) ∪ b := by
      intro p hp
      by_cases he : D < p
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)
      exact mem_union_left _ (mem_range.mpr (by omega))
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at h
    exact_mod_cast h
  have hb : (b.card : ℝ) * (M^2 * (L/2)^2) ≤ total k D s := by
    rw [← nsmul_eq_mul, ← sum_const]
    let F := fun n => ‖wave (band (levels D)) coeff n‖ ^ 2 *
        ‖wave (band s) coeff (s3 n)‖ ^ 2
    refine le_trans (b := ∑ n ∈ b, F n) (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      ?_ (fun _ _ _ => by unfold F; positivity))
    · intro p hp
      obtain ⟨hp,hpD⟩ := mem_filter.mp hp
      obtain ⟨_,pp,p3⟩ := mem_filter.mp hp
      unfold F
      rw [wave_large pp hpD,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
      have he : L/2 ≤ ‖wave (band s) coeff (s3 p)‖ :=
        le_trans (by unfold L; linarith : L/2 ≤ mass s - 1) (wave_small (fun d hd => (hs d hd).1) p3)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (by positivity)
    · intro p hp
      have h := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
      exact mem_range.mpr (by omega)
  have hb' : (b.card : ℝ) * M * L ≤ 16 * N := by
    by_cases h : M * L = 0
    · rw [mul_assoc,h,mul_zero]; positivity
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (mul_nonneg hM hL) (Ne.symm h))
    change _ ≤ 4 * (N * M) * L at ht
    linear_combination 4 * (hb.trans ht)
  have he : ((D:ℝ)+1) * M * L ≤ 2 * N := by
    have hD : (D:ℝ) + 1 ≤ 2 * D := by linarith
    have hm : M ≤ D := mass_le D
    have hL' : L ≤ D := hsD
    have hN' : (D:ℝ)^3 ≤ N := by unfold N; exact_mod_cast hN
    calc
      _ ≤ (2:ℝ) * D * D * D := by gcongr
      _ = 2 * (D:ℝ)^3 := by ring
      _ ≤ _ := by gcongr
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM) hL).trans ?_
  change ((D:ℝ) + 1 + b.card) * M * L ≤ 18 * N
  linarith

lemma prime_lower {x : ℕ} (hx : 100 ≤ x) :
    (x : ℝ) ≤ 4 * (x.primeCounting : ℝ) * Real.log x := by
  have hx' : (100:ℝ) ≤ x := by exact_mod_cast hx
  have hlog := Real.log_pos (show (1:ℝ) < x by linarith)
  have hp := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge x)
  have he := Real.log_le_sub_one_of_pos (show 0 < ((x:ℝ)+1) / 10 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at he
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  nlinarith [Real.log_two_gt_d9]

set_option maxHeartbeats 800000 in
lemma ratio_bound {s : Finset ℕ} {D x : ℕ} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hs : 18 * 10^12 * 48 * C < ε * mass s)
    (hx : 100 ≤ x) (hxD : x < D^12) (hDx : D^12 ≤ 10^12*x)
    (hm : Real.log D ≤ C * mass (levels D))
    (hg : ((good x).card : ℝ) * mass (levels D) * mass s ≤ 18 * ↑(D^12 : ℕ)) :
    ((good x).card : ℝ) / x.primeCounting < ε := by
  let M := mass (levels D)
  let L := mass s
  let G := ((good x).card : ℝ)
  let P := (x.primeCounting : ℝ)
  have hM := mass_nn (levels D)
  have hp0 : 0 ≤ P := by unfold P; positivity
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have ht : Real.log x ≤ 12 * (C * M) := by
    have h := Real.log_le_log hx0 (show (x:ℝ) ≤ (D:ℝ)^12 by exact_mod_cast hxD.le)
    rw [Real.log_pow] at h
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  have hpx : (x:ℝ) ≤ 48 * C * P * M := calc
    _ ≤ 4 * P * Real.log x := prime_lower hx
    _ ≤ 4 * P * (12 * (C * M)) := by gcongr
    _ = _ := by ring
  have hp : 0 < P := by
    by_contra! h
    have : P = 0 := le_antisymm h hp0
    rw [this,mul_zero,zero_mul] at hpx
    exact (not_lt_of_ge hpx) hx0
  have hm' : 0 < M := by
    by_contra! h
    have : M = 0 := le_antisymm h hM
    rw [this,mul_zero] at hpx
    exact (not_lt_of_ge hpx) hx0
  have hl : 0 < L := by
    apply pos_of_mul_pos_right (lt_trans (by positivity) hs) hε.le
  apply (div_lt_iff₀ hp).mpr
  apply lt_of_mul_lt_mul_right _ (mul_pos hm' hl).le
  have hdx : (↑(D^12 : ℕ) : ℝ) ≤ 10^12 * (x:ℝ) := by exact_mod_cast hDx
  calc
    G * (M * L) = G * M * L := by ring
    _ ≤ 18 * ↑(D^12 : ℕ) := hg
    _ ≤ 18 * (10^12 * (48 * C * P * M)) := by
      exact mul_le_mul_of_nonneg_left (hdx.trans (mul_le_mul_of_nonneg_left hpx (by norm_num)))
        (by norm_num)
    _ = (18 * 10^12 * 48 * C) * (P * M) := by ring
    _ < (ε * L) * (P * M) := mul_lt_mul_of_pos_right hs (mul_pos hp hm')
    _ = ε * P * (M * L) := by ring

-- 取 D 为 10 的幂，令 x < D^12 ≤ 10^12 x。用 Chebyshev 下界消去原数筛的对数因子。
set_option maxHeartbeats 800000 in
lemma density : Tendsto (fun x : ℕ => ((good x).card : ℝ) / x.primeCounting) atTop (𝓝 0) := by
  obtain ⟨C,hC,hM⟩ := mass_big
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨s,hsL,hs⟩ := prime_set (max 2 (18 * 10^12 * 48 * C / ε))
  have hL := (le_max_left _ _).trans hsL.le
  have hsε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hsL)
  rw [mul_comm (mass s)] at hsε
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (joint hs)
  obtain ⟨m,hm⟩ := exists_nat_gt (mass s)
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop ((10^12 : ℕ)^(k₀ + m))] with x hx hx'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  let j := Nat.log (10^12) x
  let D := 10^(j+1)
  let k := (j+1)*4
  have hj : k₀ + m ≤ j := Nat.le_log_of_pow_le (by decide) hx'
  have hD : 1 ≤ D := by change 0 < 10^(j+1); positivity
  have he : D^12 = (10^12)^(j+1) := pow_right_comm _ _ _
  have hN : D^12 = 10^(k+k+k) := by
    unfold D k
    rw [← pow_mul]
    congr 1
    omega
  have hxD : x < D^12 := by rw [he]; exact Nat.lt_pow_succ_log_self (by decide) x
  have hDx : D^12 ≤ 10^12*x := by
    rw [he,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have hL' : mass s ≤ D := by
    have hmD : m ≤ D := (show m ≤ j+1 by omega).trans (Nat.lt_pow_self (by decide : 1 < 10)).le
    exact hm.le.trans (Nat.cast_le.mpr hmD)
  have hk : k₀ ≤ k := by unfold k; omega
  have hkD : D^4 ≤ 10^k := (pow_mul 10 (j+1) 4).symm.le
  apply ratio_bound hC hε hsε hx hxD hDx (hM D)
  rw [hN]
  exact count_bound hs hL hL' (hN ▸ hxD) ((Nat.pow_le_pow_right hD
    (by decide : 3 ≤ 12)).trans hN.le) (hk₀ k hk D hkD)

end A091366

theorem OMA.solution : type_of% @OMA.S_oeis_a091366.main := by
  simpa only [A091366.good, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE,
    Nat.primesBelow] using A091366.density
