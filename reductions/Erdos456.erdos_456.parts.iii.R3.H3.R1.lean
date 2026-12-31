import OMAReductions.R_Erdos456_erdos_456_parts_iii_R3

open Finset Filter

namespace OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1

def H1 : Prop :=
  ∀ k N : ℕ, (∑ n ∈ Icc 1 N, (k:ℝ)^n.primeFactors.card / n) ≤ (1 + Real.log N)^k

def H2 : Prop :=
  ∀ (X D : ℕ) (v : ℕ → ℕ → ℝ),
    (∑ n ∈ Ioc X (2*X), ∑ d ∈ Icc 1 D, ∑ b ∈ range d,
      if n ≡ b [MOD d] then v d b else 0) ≤
    (X:ℝ) * (∑ d ∈ Icc 1 D, ∑ b ∈ range d, v d b / d) +
      ∑ d ∈ Icc 1 D, ∑ b ∈ range d, |v d b|

-- 二次型公式参照 AxiomMath/PrimeGapsLib, PrimeGapsTheory/Sieve/Certificate/Explicit.lean。
-- 两个 G 序列满足幂级数 F 的 k 次幂微分所得递推，F 的第 i 项为 (2i)!/i!。
-- 105 维 Maynard 泛函在 (1-P₁)^a P₂^c 基底上的整系数检验。
-- 两个矩同时乘 162!，从而能直接比较整数。
def H3 : Prop :=
  let f := Nat.factorial
  let s := fun n (u : ℕ → ℕ) => ((List.range (n+1)).map u).sum
  let b := fun n r => f n / (f r * f (n-r))
  let ok := fun (k : ℕ) (g : ℕ → ℕ) => g 0 = 1 ∧ ∀ j ∈ List.range 12,
    let n := j+1
    n*g n = s n fun i => ((k+1)*i-n)*b n i*f (2*i)*g (n-i)
  ∃ v w : List ℕ,
  let g := fun i : ℕ => v[i]?.getD 0
  let h := fun i : ℕ => w[i]?.getD 0
  ok 104 g ∧ ok 105 h ∧ (let t : List (ℕ × ℕ × ℤ) → Bool → ℤ := fun p j =>
    (p.map fun ⟨a,c,x⟩ => (p.map fun ⟨u,d,y⟩ =>
      let n := 105+a+u+2*c+2*d
      let z := if j then f a*f u*(s c fun r => s d fun l =>
        let A := 2*(c-r)
        let B := 2*(d-l)
        b c r*b d l*f A*f B*b (a+u+A+B+2) (a+A+1)*g (r+l))
        else f (a+u)*h (c+d)
      x*y*(↑(z*(f 162/f (n+j.toNat))) : ℤ)).sum).sum
  ∃ p : List (ℕ × ℕ × ℤ), (∀ z ∈ p, z.1+2*z.2.1 ≤ 28 ∧ z.2.1 ≤ 6) ∧
    0 < t p false ∧ 4002*t p false < 105000*t p true)

def H4 : Prop :=
  (let f := Nat.factorial
  let s := fun n (u : ℕ → ℕ) => ((List.range (n+1)).map u).sum
  let b := fun n r => f n / (f r * f (n-r))
  let ok := fun (k : ℕ) (g : ℕ → ℕ) => g 0 = 1 ∧ ∀ j ∈ List.range 12,
    let n := j+1
    n*g n = s n fun i => ((k+1)*i-n)*b n i*f (2*i)*g (n-i)
  ∃ v w : List ℕ,
  let g := fun i : ℕ => v[i]?.getD 0
  let h := fun i : ℕ => w[i]?.getD 0
  ok 104 g ∧ ok 105 h ∧ (let t : List (ℕ × ℕ × ℤ) → Bool → ℤ := fun p j =>
    (p.map fun ⟨a,c,x⟩ => (p.map fun ⟨u,d,y⟩ =>
      let n := 105+a+u+2*c+2*d
      let z := if j then f a*f u*(s c fun r => s d fun l =>
        let A := 2*(c-r)
        let B := 2*(d-l)
        b c r*b d l*f A*f B*b (a+u+A+B+2) (a+A+1)*g (r+l))
        else f (a+u)*h (c+d)
      x*y*(↑(z*(f 162/f (n+j.toNat))) : ℤ)).sum).sum
  ∃ p : List (ℕ × ℕ × ℤ), (∀ z ∈ p, z.1+2*z.2.1 ≤ 28 ∧ z.2.1 ≤ 6) ∧
    0 < t p false ∧ 4002*t p false < 105000*t p true)) →
  ∃ k K : ℕ, ∀ B : ℕ, ∃ᶠ X : ℕ in atTop, ∃ (R : ℕ) (c v : ℕ → ℕ → ℝ),
    let D := Icc 1 ⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊
    let w := fun (f : ℕ → ℕ → ℝ) (n : ℕ) =>
      ∑ d ∈ D, ∑ b ∈ range d, if n ≡ b [MOD d] then f d b else 0
    let A : ℕ → ℕ := fun i => 36^i
    let L := fun i : ℕ => ∑ d ∈ D, ∑ b ∈ range d, c d b *
      (if (A i*b+1).Coprime (A i*d) then (A i:ℝ) / (A i*d).totient else 0)
    Real.log X ^ B ≤ (R:ℝ) ∧
    (∀ n ∈ Ioc X (2*X), 0 < w c n → ∀ r : ℕ, r.Prime → r ∣ n → R ≤ r) ∧
    (∀ n ∈ Ioc X (2*X), max (w c n) 0 ≤ w v n) ∧
    (∀ n ∈ Ioc X (2*X), max (w c n) 0 ^ 2 ≤ Real.log X ^ K *
      ∑ i ∈ range 106, (k:ℝ) ^ (if i = 0 then n else A i*n+1).primeFactors.card) ∧
    (∀ i ∈ Icc 1 105, ∀ d ∈ D,
      (∑ b ∈ range d, |c d b|)^2 * (2 + (A i:ℝ)*d / (A i*d).totient) +
        (∑ b ∈ range d, |v d b|) ≤ Real.log X ^ K * (k:ℝ)^d.primeFactors.card) ∧
    (∀ i ∈ Icc 1 105, 0 ≤ L i) ∧
    (∑ d ∈ D, ∑ b ∈ range d, v d b / d) + 3 ≤
      ((99999:ℝ)/100000 / Real.log X) * ∑ i ∈ Icc 1 105, L i

lemma level_saving (j : ℕ) :
    ∀ᶠ X : ℕ in atTop, (↑⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊ : ℝ) * Real.log X ^ j ≤ X := by
  have hs := (isLittleO_log_rpow_rpow_atTop (j : ℝ)
    (show 0 < (5001:ℝ)/10000 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs, eventually_gt_atTop (1:ℕ)]
    with X h hx
  have hX : 1 < (X:ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hX
  simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_pos (pow_pos hl j),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) _), one_mul] at h
  refine le_trans (mul_le_mul (Nat.floor_le (by positivity)) h (by positivity)
    (by positivity)) ?_
  rw [← Real.rpow_add (by positivity), show (4999:ℝ)/10000 + 5001/10000 = 1 by norm_num,
    Real.rpow_one]

lemma partial_mass {k N : ℕ} (h : H1) {s : Finset ℕ} {f : ℕ → ℕ}
    (hi : Set.InjOn f (s : Set ℕ)) (hr : ∀ n ∈ s, f n ∈ Icc 1 N) :
    ∑ n ∈ s, (k:ℝ)^(f n).primeFactors.card / f n ≤ (1+Real.log N)^k := by
  refine le_trans ?_ (h k N)
  rw [← sum_image hi (f := fun n : ℕ => (k:ℝ)^n.primeFactors.card / n)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hr) (fun _ _ _ => by positivity)

lemma linear_mass {k X : ℕ} (h : H1) (i : ℕ) (hi : i ∈ range 106) :
    let C : ℕ := 36^105*2+1
    (∑ n ∈ Ioc X (2*X),
      (k:ℝ)^(if i = 0 then n else (36:ℕ)^i*n+1).primeFactors.card) ≤
        ((C*X:ℕ):ℝ) * (1+Real.log (C*X:ℕ))^k := by
  intro C
  let f := fun n : ℕ => if i = 0 then n else 36^i*n+1
  have hin : Set.InjOn f (Ioc X (2*X) : Set ℕ) := by
    intro n _ m _ he
    by_cases i0 : i = 0
    · simpa [f,i0] using he
    · simp only [f, if_neg i0, Nat.add_right_cancel_iff] at he
      exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  have hr : ∀ n ∈ Ioc X (2*X), f n ∈ Icc 1 (C*X) := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
    have hib : i ≤ 105 := Nat.le_of_lt_succ (mem_range.mp hi)
    have hu' := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 36) hib) hu
    rw [← mul_assoc] at hu'
    apply mem_Icc.mpr
    dsimp only [C,f]
    rw [add_mul, one_mul]
    split <;> constructor <;> omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (partial_mass (k := k) h hin hr) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hr n hn)
  change (k:ℝ)^(f n).primeFactors.card ≤ _
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast (show 0 < f n from h1)), mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h2) (by positivity)

lemma row_mono (X d a : ℕ) (hd : 0 < d) (hdx : d ≤ X) (u v P : ℝ)
    (hv : 0 ≤ v) (h : u^2 * (2 + (a:ℝ)*d / (a*d).totient) + v ≤ P) :
    u^2 * (1 + (X:ℝ)/d + (a:ℝ)*X / (a*d).totient) ≤ X * (P/d) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hlo : 1 ≤ (X:ℝ)/d := (one_le_div hd').mpr (by exact_mod_cast hdx)
  calc
    _ ≤ u^2 * ((X:ℝ)/d + X/d + (a:ℝ)*X / (a*d).totient) := by gcongr
    _ = (X:ℝ) * ((u^2 * (2 + (a:ℝ)*d / (a*d).totient))/d) := by
      have he : (a:ℝ)*X / (a*d).totient = (X:ℝ)/d * (a*d / (a*d).totient : ℝ) := by
        rw [← mul_div_assoc, ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hd'.ne', mul_comm]
      rw [he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((le_add_of_nonneg_right hv).trans h) hd'.le) (by positivity)

lemma linear_gain (D : Finset ℕ) (a : ℕ) (c : ℕ → ℕ → ℝ) (Z Y : ℝ)
    (hl : 0 ≤ ∑ d ∈ D, ∑ b ∈ range d, c d b *
      (if (a*b+1).Coprime (a*d) then (a:ℝ) / (a*d).totient else 0))
    (ha : 0 < a) (hY : Z*a ≤ Y) :
    Z * (∑ d ∈ D, ∑ b ∈ range d, c d b *
      (if (a*b+1).Coprime (a*d) then (a:ℝ) / (a*d).totient else 0)) ≤
    ∑ d ∈ D, ∑ b ∈ range d, c d b *
      (if (a*b+1).Coprime (a*d) then Y / (a*d).totient else 0) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity : 0 < (a:ℝ))).mpr hY) hl) ?_
  simp_rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro b _
  split
  · rw [mul_left_comm, ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]
  · simp

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos456_erdos_456_parts_iii_R3.H3 := by
  intro hm hap hn hstep
  have hw := hstep hn
  obtain ⟨k,K,hk⟩ := hw
  let C : ℕ := 36^105*2+1
  let J := K + 2*k
  let G : ℝ := (36:ℝ)^105 * 2 * 105^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨J+1, ?_⟩
  refine ((hk (J+1)).and_eventually ((eventually_gt_atTop (1:ℕ)).and
    ((level_saving J).and (hlog.eventually (eventually_gt_atTop
      (max (G * 106 * C) (max 210 (1 + Real.log C)))))))).mono ?_
  rintro X ⟨⟨R,c,v,hl,rough,hmaj,hpoint,hrow,hpos,hmodel⟩,hx,hs,hlarge⟩
  have hX : 1 < (X:ℝ) := by exact_mod_cast hx
  have hp := Real.log_pos hX
  have hX' : 0 < (X:ℝ) := by linarith
  obtain ⟨hGL,hsize,hlc⟩ := (show G * 106 * C < Real.log X ∧ 210 < Real.log X ∧
      1 + Real.log C < Real.log X by simpa only [max_lt_iff] using hlarge)
  let D := ⌊(X:ℝ)^((4999:ℝ)/10000)⌋₊
  let U := Icc 1 D
  let w := fun (f : ℕ → ℕ → ℝ) (n : ℕ) =>
    ∑ d ∈ U, ∑ b ∈ range d, if n ≡ b [MOD d] then f d b else 0
  let P := fun d : ℕ => Real.log X ^ K * (k:ℝ)^d.primeFactors.card
  have hd : D ≤ X :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hX.le (by norm_num))
  have hsub : ∀ d ∈ U, d ∈ Icc 1 (C*X) := fun d hd' =>
    mem_Icc.mpr ⟨(mem_Icc.mp hd').1,(mem_Icc.mp hd').2.trans
       (hd.trans (Nat.le_mul_of_pos_left X hC))⟩
  have hdlog := Real.log_nonneg (show 1 ≤ (↑(C*X:ℕ) : ℝ) from by
    exact_mod_cast (show 1 ≤ C*X from Nat.mul_pos hC (by omega)))
  have hpower : Real.log X ^ K * (1+Real.log (C*X:ℕ))^k ≤ Real.log X ^ J := by
    have hle : 1 + Real.log (C*X:ℕ) ≤ Real.log X ^ 2 := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      nlinarith only [hlc,hsize]
    dsimp [J]
    rw [pow_add, pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle k) (by positivity)
  have hmP : (∑ d ∈ U, P d / d) ≤ Real.log X ^ J := by
    simp only [P,mul_div_assoc,← mul_sum]
    exact le_trans (mul_le_mul_of_nonneg_left
      (partial_mass (k := k) hm (f := id) (Set.injOn_id _) hsub) (by positivity)) hpower
  have hsumP : (∑ d ∈ U, P d) ≤ (X:ℝ) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hmP (Nat.cast_nonneg D)).trans hs)
    rw [mul_sum]
    apply sum_le_sum
    intro d h
    have hdpos : 0 < d := (mem_Icc.mp h).1
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp h).2) (by unfold P; positivity)
  refine ⟨R,c,rough,?_,?_,?_⟩
  · have hs2 : (∑ n ∈ Ioc X (2*X), max (w c n) 0 ^ 2) ≤
         106 * ((C*X:ℕ):ℝ) * Real.log X ^ J := by
      refine le_trans (sum_le_sum hpoint) ?_
      rw [← mul_sum, sum_comm]
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum
        (fun i hi => linear_mass (X:=X) (k:=k) hm i hi)) (by positivity)) ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      rw [Nat.cast_ofNat]
      convert mul_le_mul_of_nonneg_left hpower (by positivity : (0:ℝ) ≤ 106 * ↑(C*X:ℕ)) using 1
      ring
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs2 hG.le) ?_
    calc
      _ = (G*106*C) * (Real.log X ^ J * X) := by push_cast; ring
      _ < Real.log X * (Real.log X ^ J * X) := mul_lt_mul_of_pos_right hGL (by positivity)
      _ = Real.log X ^ (J+1) * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  · intro i hi
    refine le_trans (sum_le_sum fun d h => row_mono X d (36^i) (mem_Icc.mp h).1
      ((mem_Icc.mp h).2.trans hd) _ _ _ (by positivity) (hrow i hi d h)) ?_
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left hmP (Nat.cast_nonneg X)) ?_
    rw [le_div_iff₀ (by norm_num), pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left hsize.le
      (by positivity : 0 ≤ Real.log X ^ J * (X:ℝ))]
  · intro Y hY
    have herr : (∑ d ∈ U, ∑ b ∈ range d, |v d b|) ≤ (X:ℝ) := by
      refine le_trans (sum_le_sum ?_) hsumP
      intro d h
      exact le_trans (le_add_of_nonneg_left (by positivity)) (hrow 1 (by decide) d h)
    have hleft := (sum_le_sum hmaj).trans (hap X D v)
    refine le_trans (add_le_add_left hleft (2*(X:ℝ))) ?_
    refine le_trans ?_ (sum_le_sum fun i hi => linear_gain U (36^i) c
      (X * ((99999:ℝ)/100000 / Real.log X)) (Y i) (hpos i hi)
      (by positivity) (by convert (hY i hi).1 using 1; push_cast; ring))
    rw [← mul_sum, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmodel (Nat.cast_nonneg X))
    rw [mul_add]
    linarith only [herr]
end OMA.R_Erdos456_erdos_456_parts_iii_R3_H3_R1
