import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

open Real Finset
open scoped Classical

/-!
## An outer shell and two localized Fourier averages

For a given k put t = 2^k and Q = floor(t^2/1024).
Write S for the number of visits with 0 < q ≤ Q, C for the number with
Q/8 < q ≤ Q. All other visits persist at the preceding scale. Moreover
twice their largest denominator is an additional visit there. Consequently
S(k+1) ≤ (S(k) - 1)₊ + C(k+1). A window starting at 49n/100 pays off
any visits carried into the window before counting scales after n/2.

The two Pell pairs (r,p) and (R,P) come from the units 99 + 70√2 and
97 + 56√3. A shell visit has the unique row representation
q = r m + (2p s mod r), with |s| ≤ L. The second coordinate places
Pq within 10D of a multiple of R. All variables in these tests are integers.

For j = 10D or 11D count pairs 0 ≤ i,l < j with Pq+i-l = 0 mod R.
The difference between the two squares counts at least D pairs per visit.
Character orthogonality factors each count into the row sum, the residue
sum and a squared geometric sum. The zero mode of the difference divided
by D costs at most 367/100000 per scale. For either square, orthogonality
also controls the second moment by counting equal residues. Cauchy and
the geometric sum formula then bound the discarded frequencies by 10⁻⁶
per scale after normalization.

Only two signed estimates for the remaining nonzero frequencies are open.
The first has a single nonnegative Fourier weight. The second compares
kernels normalized to agree at frequency zero. This cancellation removes
all frequencies of circular index less than 2^(k/4) from that comparison
at an additional cost of at most 10⁻⁶ per scale. The remaining weights
have separate budgets of 7n/100000 and 5n/100000.
-/

private lemma sum_step (C : ℕ → ℕ) {a m : ℕ} (h : a ≤ m) :
    ∑ k ∈ Ioc a (m+1), C k = (∑ k ∈ Ioc a m, C k) + C (m+1) := by
  rw [show Ioc a (m+1) = insert (m+1) (Ioc a m) by
    ext i; simp only [mem_insert,mem_Ioc]; omega, sum_insert (by simp), add_comm]

private lemma pay (S C : ℕ → ℕ) (h : ∀ i, S (i+1) ≤ S i - 1 + C (i+1))
    (a m : ℕ) (hm : a ≤ m) :
    S m ≤ S a - (m-a) + ∑ k ∈ Ioc a m, C k := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_step C hm]
    have := h m
    omega

private lemma charge (S C : ℕ → ℕ) (h : ∀ i, S (i+1) ≤ S i - 1 + C (i+1))
    (b m : ℕ) (hm : b ≤ m) :
    #((Ioc b m).filter fun j => 0 < S j) + (S m - 1) ≤
      S b - 1 + ∑ k ∈ Ioc b m, C k := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_step C hm, show Ioc b (m+1) = insert (m+1) (Ioc b m) by
      ext i; simp only [mem_insert,mem_Ioc]; omega, filter_insert]
    have := h m
    split
    · rw [card_insert_of_notMem (by simp)]
      omega
    · omega

private lemma collect (S C : ℕ → ℕ) (h : ∀ i, S (i+1) ≤ S i - 1 + C (i+1))
    (e : ∃ B, ∀ n : ℕ, B ≤ n → 500 * ∑ k ∈ Ioc (49*n/100) n, C k ≤ n) :
    ∃ B, ∀ n : ℕ, B ≤ n → 2000 * #((Ioc (n/2) n).filter fun j => 0 < S j) ≤ 4*n := by
  obtain ⟨B, e⟩ := e
  let K := ∑ k ∈ range (B+1), S k
  have aux (m : ℕ) : 500 * S m ≤ 500*K + 2*m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hsmall : m ≤ B
      · have ht : S m ≤ K := single_le_sum (f := S) (by intros; omega)
          (mem_range.mpr (by omega : m < B+1))
        omega
      have hi := ih (49*m/100) (by omega)
      have hs := pay S C h (49*m/100) m (by omega)
      have he := e m (by omega)
      omega
  refine ⟨B+200*(K+1), ?_⟩
  intro n hn
  have hs := pay S C h (49*n/100) (n/2) (by omega)
  have hi := aux (49*n/100)
  have hc := charge S C h (n/2) n (by omega)
  have he := e n (by omega)
  have hu : Ioc (49*n/100) n = Ioc (49*n/100) (n/2) ∪ Ioc (n/2) n := by
    ext i; simp only [mem_union,mem_Ioc]; omega
  rw [hu, sum_union (disjoint_left.mpr (by
    intro i hi hj
    exact (mem_Ioc.mp hj).1.not_ge (mem_Ioc.mp hi).2))] at he
  omega

private lemma discard (A B : Finset ℕ) (u : ℕ)
    (pos : ∀ i ∈ B, 0 < i)
    (h : ∀ i ∈ B, i ≤ u → i ∈ A ∧ 2*i ∈ A) :
    #B ≤ #A - 1 + #(B.filter fun i => u < i) := by
  let T := B.filter fun i => ¬ u < i
  have he : #(B.filter fun i => u < i) + #T = #B := card_filter_add_card_filter_not _
  by_cases ht : T.Nonempty
  · let i := T.max' ht
    obtain ⟨hi,hu⟩ := mem_filter.mp (max'_mem T ht)
    have hp := pos i hi
    have hsub : insert (2*i) T ⊆ A := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact (h i hi (le_of_not_gt hu)).2
      · exact (h j (mem_filter.mp hj).1 (le_of_not_gt (mem_filter.mp hj).2)).1
    have hnot : 2*i ∉ T := by
      intro hh
      have : 2*i ≤ i := le_max' T _ hh
      omega
    have ha := card_le_card hsub
    rw [card_insert_of_notMem hnot] at ha
    omega
  · have hz : #T = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ht)
    omega

private lemma shell_count (D : ℕ → ℝ) (hd : ∀ i, D (2*i) ≤ 2 * D i) :
    let Q := fun k : ℕ => (2^(k+k) / 1024 : ℕ)
    let C := fun k : ℕ => #((Ioc (Q k/8) (Q k)).filter fun q => 2^k * D q < 1)
    let early := fun k : ℕ => ∃ q : ℕ, 0 < q ∧ 1024*q ≤ 2^(k+k) ∧ 2^k * D q < 1
    (∃ B, ∀ n : ℕ, B ≤ n → 500 * ∑ k ∈ Ioc (49*n/100) n, C k ≤ n) →
      ∃ B, ∀ n : ℕ, B ≤ n → 2000 * #((Ioc (n/2) n).filter early) ≤ 4*n := by
  intro Q C early h
  let A := fun k : ℕ => (Ioc 0 (Q k)).filter fun q => 2^k * D q < 1
  have he : early = fun k => 0 < #(A k) := by
    funext k
    apply propext
    rw [card_pos]
    simp only [early, A, Q, Finset.Nonempty, mem_filter, mem_Ioc,
      Nat.le_div_iff_mul_le (by decide : 0 < 1024), mul_comm _ 1024, and_assoc]
  suffices hh : ∀ i, #(A (i+1)) ≤ #(A i) - 1 + C (i+1) by
    obtain ⟨B,hB⟩ := collect (fun k => #(A k)) C hh h
    refine ⟨B,fun n hn => ?_⟩
    have heq : (Ioc (n/2) n).filter early = (Ioc (n/2) n).filter (fun k => 0 < #(A k)) := by
      ext; simp only [mem_filter, he]
    rw [heq]
    exact hB n hn
  intro i
  have he' : C (i+1) = #((A (i+1)).filter fun j => Q (i+1)/8 < j) := by
    apply congrArg Finset.card
    ext j
    simp only [mem_filter, mem_Ioc, A]
    constructor
    · rintro ⟨⟨hh,hh'⟩,hz⟩
      exact ⟨⟨⟨by omega,hh'⟩,hz⟩,hh⟩
    · rintro ⟨⟨⟨_,hh'⟩,hz⟩,hh⟩
      exact ⟨⟨hh,hh'⟩,hz⟩
  rw [he']
  apply discard _ _ _ (fun _ hj => (mem_Ioc.mp (mem_filter.mp hj).1).1)
  intro j hj hu
  obtain ⟨hj,ht⟩ := mem_filter.mp hj
  have hp := (mem_Ioc.mp hj).1
  have hq : 2*j ≤ Q i := by
    dsimp only [Q] at hu ⊢
    rw [show i+1+(i+1) = i+i+2 by omega, pow_add] at hu
    omega
  rw [pow_succ, mul_assoc] at ht
  constructor
  · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,by omega⟩,by linarith⟩
  · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hq⟩,
      (mul_le_mul_of_nonneg_left (hd j) (by positivity : (0:ℝ) ≤ 2^i)).trans_lt ht⟩

-- Integral Pell recurrences and their growth in blocks of four scales.
private lemma clocks (m : ℕ) :
    let a := Nat.rec (motive := fun _ => ℕ × ℕ) (3,2)
      (fun _ v => (99*v.1+140*v.2,70*v.1+99*v.2)) m
    let b := Nat.rec (motive := fun _ => ℕ × ℕ) (2,1)
      (fun _ v => (97*v.1+168*v.2,56*v.1+97*v.2)) m
    a.1^2 = 2*a.2^2 + 1 ∧ b.1^2 = 3*b.2^2 + 1 ∧
    a.1 ≤ 2*a.2 ∧ b.1 ≤ 2*b.2 ∧ 4*a.2 ≤ 3*a.1 ∧ 3*b.2 ≤ 2*b.1 ∧
    128^m ≤ a.1 ∧ a.1 ≤ 3*224^m ∧ 128^m ≤ b.1 ∧ b.1 ≤ 3*224^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    let a := Nat.rec (motive := fun _ => ℕ × ℕ) (3,2)
      (fun _ v => (99*v.1+140*v.2,70*v.1+99*v.2)) m
    let b := Nat.rec (motive := fun _ => ℕ × ℕ) (2,1)
      (fun _ v => (97*v.1+168*v.2,56*v.1+97*v.2)) m
    obtain ⟨ha,hb,ha₁,hb₁,ha₂,hb₂,h₁,h₂,h₃,h₄⟩ := ih
    change a.1^2 = 2*a.2^2+1 at ha
    change b.1^2 = 3*b.2^2+1 at hb
    dsimp only [Nat.rec]
    rw [pow_succ 128, pow_succ 224]
    constructor
    · change (99*a.1+140*a.2)^2 = 2*(70*a.1+99*a.2)^2 + 1
      nlinarith only [ha]
    constructor
    · change (97*b.1+168*b.2)^2 = 3*(56*b.1+97*b.2)^2 + 1
      nlinarith only [hb]
    omega

private lemma large_clock {k r : ℕ} (hk : 512 ≤ k) (hl : 128^(k/4) ≤ r)
    (hu : r ≤ 3*224^(k/4)) :
    let t := 2^k
    2000*t ≤ r ∧ t^3 ≤ r^2 ∧ 1048576*r ≤ t*t := by
  intro t
  let m := k/4
  have hm : 128 ≤ m := by dsimp only [m]; omega
  have h1 : 1048576*(3*224^m) ≤ 256^m := by
    clear_value m
    induction m,hm using Nat.le_induction with
    | base => decide +kernel
    | succ i _ ih => rw [pow_succ, pow_succ]; omega
  have ht : t*t = 2^(k+k) := (pow_add 2 k k).symm
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 2^11*2^k := Nat.mul_le_mul_right _ (by decide)
      _ = 2^(11+k) := (pow_add _ _ _).symm
      _ ≤ 2^(7*(k/4)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 128^(k/4) := pow_mul _ _ _
      _ ≤ r := hl
  · have he : (128^(k/4))^2 = 2^(7*(k/4)*2) := by rw [pow_mul,pow_mul]; rfl
    apply le_trans _ (Nat.pow_le_pow_left hl 2)
    rw [he]
    dsimp only [t]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [ht]
    apply (Nat.mul_le_mul_left _ hu).trans
    apply h1.trans
    change (2^8)^m ≤ _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by dsimp only [m]; omega)

private lemma err_bound {r p d : ℝ} (hr : 0 < r) (hp : 0 ≤ p)
    (hd : 1 ≤ d) (he : r^2 = d*p^2+1) :
    r * |p - r * (1/√d)| ≤ 1 := by
  have hs : 1 ≤ √d := by simpa using Real.sqrt_le_sqrt hd
  have hs' : 0 < √d := by linarith
  have hf : (r + √d*p) * (p - r * (1/√d)) = -(1/√d) := by
    field_simp
    nlinarith [congrArg (fun z : ℝ => z * p^2) (Real.sq_sqrt (by linarith : 0 ≤ d))]
  calc
    _ ≤ (r + √d*p) * |p - r * (1/√d)| :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
    _ = 1/√d := by
      rw [← abs_of_pos (show 0 < r + √d*p by positivity), ← abs_mul, hf, abs_neg, abs_of_pos (by positivity)]
    _ ≤ 1 := (div_le_one hs').mpr hs

private lemma near_residue (d r p t q : ℕ) (x : ℤ) (hd : 1 ≤ d) (hr : 0 < r)
    (ht : 0 < t) (he : r^2 = d*p^2+1) (hg : t^3 ≤ r^2)
    (hq : 1024*q ≤ t*t) (hx : (t:ℝ) * |q * (1/√(d:ℝ)) - x| < 1) :
    500*t*((q:ℤ)*p - r*x).natAbs ≤ 501*r := by
  have hr' : (0:ℝ) < r := by positivity
  have he' : (r:ℝ)^2 = (d:ℝ)*p^2+1 := by exact_mod_cast he
  have hh := err_bound hr' (Nat.cast_nonneg p) (by exact_mod_cast hd) he'
  have hg' : 1024*(q:ℝ)*t ≤ (r:ℝ)^2 := by
    have hl : 1024*q*t ≤ r^2 := by
      apply (Nat.mul_le_mul_right t hq).trans
      rwa [← sq, ← pow_succ]
    exact_mod_cast hl
  let a := 1/√(d:ℝ)
  have e₁ : (r:ℝ)*(t*|q*a-x|) ≤ r := mul_le_of_le_one_right hr'.le hx.le
  have e₂ : 500*((q:ℝ)*t) * |(p:ℝ)-r*a| ≤ r := by
    apply le_of_mul_le_mul_left _ hr'
    calc
      _ = 500*((q:ℝ)*t) * (r*|(p:ℝ)-r*a|) := by ring
      _ ≤ 500*((q:ℝ)*t) * 1 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ (q:ℝ)*t by positivity]
  have hj : |(q:ℝ)*p-r*x| ≤ (r:ℝ)*|q*a-x| + (q:ℝ)*|(p:ℝ)-r*a| := by
    have H := abs_add_le ((r:ℝ)*(q*a-x)) ((q:ℝ)*(p-r*a))
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)] at H
    rwa [show (r:ℝ)*(q*a-x) + (q:ℝ)*(p-r*a) = q*p-r*x by ring] at H
  have hl : 500*(t:ℝ)*|(q:ℝ)*p-r*x| ≤ 501*r := by
    linarith only [e₁,e₂,mul_le_mul_of_nonneg_left hj (show (0:ℝ) ≤ 500*t by positivity)]
  rw [← Int.ofNat_le]
  push_cast
  exact_mod_cast hl

private lemma rows {q r p t : ℕ} (x : ℤ) (hr : 0 < r) (ht : 0 < t)
    (hp : r^2 = 2*p^2+1) (hg : t^3 ≤ r^2) (hq : 1024*q ≤ t*t)
    (hx : (t:ℝ) * |q * (1/√2) - x| < 1) :
    let L := 501*r/(500*t)
    ∃ s ∈ Icc (-(L:ℤ)) L, (r:ℤ)*(q/r:ℕ) + (2*(p:ℤ)*s % r) = q := by
  intro L
  let s := (r:ℤ)*x - q*p
  have he := near_residue 2 r p t q x (by decide) hr ht hp hg hq (by simpa using hx)
  have hl : ((q:ℤ)*p-r*x).natAbs ≤ L :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 500*t)).mpr (by rwa [mul_comm])
  refine ⟨s,mem_Icc.mpr ?_,?_⟩
  · dsimp only [s]; omega
  have hz : (r:ℤ)^2 = 2*(p:ℤ)^2+1 := by exact_mod_cast hp
  have hh : 2*(p:ℤ)*s ≡ (q:ℤ) [ZMOD (r:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨q*(r:ℤ)-2*p*x,?_⟩
    dsimp only [s]
    linear_combination -(q:ℤ)*hz
  rw [show 2*(p:ℤ)*s % r = (q:ℤ) % r from hh, Int.natCast_ediv, add_comm]
  exact Int.emod_add_mul_ediv _ _

private lemma widths {t r R : ℕ} (ht : 0 < t) (hr : 2000*t ≤ r)
    (hR : 2000*t ≤ R) (hu : 1048576*r ≤ t*t) :
    let Q := t*t/1024
    let L := 501*r/(500*t)
    let D := 501*R/(5000*t)+1
    let U := Icc (Q/8/r) (Q/r)
    let V := Icc (-(L:ℤ)) L
    100000 * 21 * #U * #V * D ≤ 367 * R := by
  intro Q L D U V
  have hr' : 0 < r := by omega
  have hi : Q/8/r ≤ Q/r := Nat.div_le_div_right (Nat.div_le_self Q 8)
  have h₁ : 102400 * #U * r ≤ 88 * (t*t) := by
    have ha := Nat.div_mul_le_self Q r
    have hb := Nat.lt_div_mul_add (a:=Q/8) hr'
    have he : #U * r + Q/8/r * r = Q/r*r + r := by
      rw [← Nat.add_mul, show #U + Q/8/r = Q/r + 1 by
        dsimp only [U]; rw [Nat.card_Icc]; omega, Nat.add_mul, one_mul]
    have hh : Q = t*t/1024 := rfl
    rw [mul_assoc]
    omega
  have h₂ : 100 * #V * t ≤ 201 * r := by
    have ha : #V = 2*L+1 := by dsimp only [V]; rw [Int.card_Icc]; omega
    have hb : L * (500*t) ≤ 501*r := Nat.div_mul_le_self _ _
    rw [ha]
    linarith only [hb,hr]
  have h₃ : 1000 * D * t ≤ 101 * R := by
    have hb : (501*R/(5000*t))*(5000*t) ≤ 501*R := Nat.div_mul_le_self _ _
    dsimp only [D]
    linarith only [hb,hR]
  have h₄ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
  apply le_of_mul_le_mul_right _ (show 0 < r*t*t by positivity)
  linarith only [h₄, show 0 ≤ r*t*t*R by omega]

-- Discrete Fourier expansion of the two triangular weights.
private lemma orth (R : ℕ) (hR : 0 < R) (z : ℤ) :
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    ∑ h ∈ range R, E h z = if (R:ℤ) ∣ z then (R:ℂ) else 0 := by
  intro E
  let w := 2 * (π:ℂ) * Complex.I
  let y := Complex.exp ((z:ℂ)*(w/R))
  have hr : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hw : w ≠ 0 := by dsimp only [w]; exact mul_ne_zero (by norm_num [Real.pi_ne_zero]) Complex.I_ne_zero
  have he (k : ℕ) : E k z = y^k := by
    dsimp only [E, y, w]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hh : y^R = 1 := by
    dsimp only [y]
    rw [← Complex.exp_nat_mul, show (R:ℂ)*(z*(w/R)) = z*w by field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hy : y = 1 ↔ (R:ℤ) ∣ z := by
    unfold y
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n,hn⟩
      change (z:ℂ)*(w/R) = n*w at hn
      have he' : (z:ℂ) = R*(n:ℂ) := by
        apply mul_right_cancel₀ hw
        rw [← mul_div_assoc,div_eq_iff hr] at hn
        rw [hn]; ring
      exact ⟨n,by exact_mod_cast he'⟩
    · rintro ⟨n,rfl⟩
      use n
      push_cast
      dsimp only [w]
      field_simp
  simp_rw [he]
  split
  · next h => simp [hy.mpr h]
  · next h =>
      apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr (mt hy.mp h))
      rw [geom_sum_mul, hh, sub_self]

private lemma tent_step (D R : ℕ) (x : ℤ) :
    let F := fun j => ((range j ×ˢ range j).filter
      (fun z => (R:ℤ) ∣ x + z.1 - z.2));
    #(F (10*D)) + (if ∃ y : ℤ, (x - R*y).natAbs ≤ 10*D then D else 0) ≤ #(F (11*D)) := by
  intro F
  have sub : F (10*D) ⊆ F (11*D) := by
    intro z hz
    simp only [F, mem_filter, mem_product, mem_range] at hz ⊢
    exact ⟨⟨by omega,by omega⟩,hz.2⟩
  split
  · next h =>
    obtain ⟨y,hy⟩ := h
    let v := x - R*y
    let f := fun l : ℕ => ((10*(D:ℤ)+l-max v 0).toNat,(10*(D:ℤ)+l-max (-v) 0).toNat)
    have hv : v.natAbs ≤ 10*D := hy
    have hi : D ≤ #(F (11*D) \ F (10*D)) := by
      apply (card_range D).symm.le.trans
      apply card_le_card_of_injOn f
      · intro l hl
        rw [mem_coe,mem_range] at hl
        simp only [mem_coe, mem_sdiff, F, mem_filter, mem_product, mem_range, f]
        refine ⟨⟨⟨by omega,by omega⟩,⟨y,?_⟩⟩,by omega⟩
        have : v = x - R*y := rfl
        omega
      · intro i hi j hj hij
        have he := congrArg Prod.fst hij
        dsimp only [f] at he
        omega
    rw [card_sdiff_of_subset sub] at hi
    have := card_le_card sub
    omega
  · simpa using card_le_card sub

private lemma transform (R : ℕ) (hR : 0 < R) (U : Finset ℕ) (V : Finset ℤ)
    (a : ℕ → ℤ) (b : ℤ → ℤ) (j : ℕ) :
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let F := fun (j h : ℕ) =>
      ((∑ m ∈ U, E h (a m)) * (∑ s ∈ V, E h (b s))) *
      ((∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ))))
    let T := fun w : ℕ × ℤ => #((range j ×ˢ range j).filter
      fun z => (R:ℤ) ∣ a w.1 + b w.2 + z.1 - z.2)
    (R:ℝ) * (↑(∑ w ∈ U ×ˢ V, T w) : ℝ) =
      (∑ h ∈ (range R).erase 0, (F j h).re) + (#U:ℝ) * #V * (j:ℝ)^2 := by
  intro E F T
  let W := U ×ˢ V
  let Z := range j ×ˢ range j
  let x := fun (w : ℕ × ℤ) (z : ℕ × ℕ) => a w.1 + b w.2 + z.1 - z.2
  have ef (h : ℕ) : F j h = ∑ w ∈ W, ∑ z ∈ Z, E h (x w z) := by
    dsimp only [F,W,Z]
    rw [sum_product, sum_mul_sum U V, sum_mul_sum (range j) (range j)]
    simp only [sum_mul]
    simp only [mul_sum, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun s _ =>
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    dsimp only [x,E]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have ew (w : ℕ × ℤ) : ∑ h ∈ range R, ∑ z ∈ Z, E h (x w z) = (R:ℂ) * T w := by
    rw [sum_comm]
    simp_rw [show ∀ z : ℕ × ℕ, ∑ h ∈ range R, E h (x w z) =
      if (R:ℤ) ∣ x w z then (R:ℂ) else 0 from fun z => orth R hR (x w z)]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have es : ∑ h ∈ range R, F j h = (R:ℂ) * (↑(∑ w ∈ W, T w) : ℂ) := by
    simp_rw [ef]
    rw [sum_comm]
    simp_rw [ew]
    rw [← mul_sum, Nat.cast_sum]
  have ez : F j 0 = (#U:ℂ) * #V * (j:ℂ)^2 := by simp [F,E,sq]
  rw [← sum_erase_add _ _ (mem_range.mpr hR),ez] at es
  have ee := congrArg Complex.re es.symm
  simpa [W,Complex.re_sum, sq, Complex.mul_re, Complex.mul_im] using ee

private lemma spectral (R D : ℕ) (hR : 0 < R) (hD : 0 < D)
    (U : Finset ℕ) (V : Finset ℤ) (a : ℕ → ℤ) (b : ℤ → ℤ)
    (hm : 100000 * 21 * #U * #V * D ≤ 367 * R) :
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let F := fun (j h : ℕ) =>
      ((∑ m ∈ U, E h (a m)) * (∑ s ∈ V, E h (b s))) *
      ((∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ))))
    let Z := fun c : ℕ => (∑ h ∈ (range R).erase 0, (F (c*D) h).re) / ((R:ℝ)*D)
    let H := fun w : ℕ × ℤ => ∃ y : ℤ, (a w.1 + b w.2 - R*y).natAbs ≤ 10*D
    (#((U ×ˢ V).filter H) : ℝ) ≤ 367/100000 + Z 11 - Z 10 := by
  intro E F Z H
  let W := U ×ˢ V
  let T := fun j (w : ℕ × ℤ) => #((range j ×ˢ range j).filter
    fun z => (R:ℤ) ∣ a w.1 + b w.2 + z.1 - z.2)
  have hh : (∑ w ∈ W, T (10*D) w) + #(W.filter H) * D ≤ ∑ w ∈ W, T (11*D) w := by
    have he : #(W.filter H) * D = ∑ w ∈ W, if H w then D else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul]
    rw [he, ← sum_add_distrib]
    exact sum_le_sum fun w _ => tent_step D R (a w.1 + b w.2)
  have ht (j : ℕ) : (R:ℝ) * (↑(∑ w ∈ W, T j w) : ℝ) =
      (∑ h ∈ (range R).erase 0, (F j h).re) + (#U:ℝ)*#V*(j:ℝ)^2 :=
    transform R hR U V a b j
  have h₁ : ((↑(∑ w ∈ W, T (10*D) w) : ℝ) + (#(W.filter H):ℝ) * D) ≤
      (↑(∑ w ∈ W, T (11*D) w) : ℝ) := by exact_mod_cast hh
  have h₂ : 100000 * 21 * (#U:ℝ) * #V * D ≤ 367 * R := by exact_mod_cast hm
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) R)
  have h₄ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) D)
  have hr : (0:ℝ) < R* (D:ℝ) := by positivity
  have he (c : ℕ) : Z c * ((R:ℝ)*D) =
      (R:ℝ) * (↑(∑ w ∈ W, T (c*D) w) : ℝ) - (#U:ℝ)*#V*((c:ℝ)*D)^2 := by
    dsimp only [Z]
    rw [div_mul_cancel₀ _ hr.ne',ht]
    push_cast
    ring
  have he₁ := he 11
  have he₂ := he 10
  norm_num only [Nat.cast_ofNat] at he₁ he₂
  apply le_of_mul_le_mul_right _ hr
  change (#(W.filter H):ℝ) * _ ≤ _
  linarith only [he₁,he₂,h₃,h₄]

-- Bound the number of coincident residues to estimate the second moment.
private lemma cancel_pell {r u v x : ℤ} (h : r^2 = u*v+1)
    (hd : r ∣ u*x) : r ∣ x := by
  obtain ⟨w,hw⟩ := hd
  refine ⟨r*x-v*w,?_⟩
  linear_combination -x*h - v*hw

private lemma grid_inj {t r p : ℕ} (ht : 4 ≤ t) (hr : 0 < r)
    (hp : r^2 = 2*p^2+1) (hu : 1048576*r ≤ t*t) :
    let Q := t*t/1024
    let L := 501*r/(500*t)
    let U := Icc (Q/8/r) (Q/r)
    let V := Icc (-(L:ℤ)) L
    let f := fun w : ℕ × ℤ => (r:ℤ)*w.1 + 2*(p:ℤ)*w.2 % r
    Set.InjOn f ↑(U ×ˢ V) ∧ (∀ w ∈ U ×ˢ V, 0 ≤ f w ∧ f w ≤ (t:ℤ)*t) := by
  intro Q L U V f
  have hr' : 0 < (r:ℤ) := by positivity
  have hl : 2*L < r := by
    have hj : L*(500*t) ≤ 501*r := Nat.div_mul_le_self _ _
    nlinarith [Nat.mul_le_mul_left L ht]
  have hrem (s : ℤ) : 0 ≤ 2*(p:ℤ)*s % r ∧ 2*(p:ℤ)*s % r < r :=
    ⟨Int.emod_nonneg _ hr'.ne',Int.emod_lt_of_pos _ hr'⟩
  constructor
  · rintro ⟨i,s⟩ hi ⟨j,z⟩ hj he
    dsimp only [f] at he
    have he' : 2*(p:ℤ)*s % r = 2*(p:ℤ)*z % r := by
      have hs := hrem s
      have hz := hrem z
      rcases lt_trichotomy i j with hij|hij|hij
      · have : (r:ℤ)*(i+1:ℤ) ≤ r*(j:ℤ) := by exact_mod_cast Nat.mul_le_mul_left r hij
        nlinarith
      · rw [hij] at he; exact add_left_cancel he
      · have : (r:ℤ)*(j+1:ℤ) ≤ r*(i:ℤ) := by exact_mod_cast Nat.mul_le_mul_left r hij
        nlinarith
    rw [he'] at he
    have hij : i = j := by exact_mod_cast mul_left_cancel₀ hr'.ne' (add_right_cancel he)
    have hh : (r:ℤ) ∣ 2*p*(z-s) := by
      rw [mul_sub]
      exact Int.modEq_iff_dvd.mp he'
    have hv : (r:ℤ)^2 = (2*p:ℤ)*p+1 := by
      rw [mul_assoc,← sq]
      exact_mod_cast hp
    obtain ⟨l,el⟩ := cancel_pell hv hh
    have hs : -(L:ℤ) ≤ s ∧ s ≤ L := mem_Icc.mp (mem_product.mp hi).2
    have hz : -(L:ℤ) ≤ z ∧ z ≤ L := mem_Icc.mp (mem_product.mp hj).2
    have hz' : s = z := by
      rcases lt_trichotomy l 0 with h|h|h
      · have := mul_le_mul_of_nonneg_left (show l ≤ -1 by omega) hr'.le
        linarith
      · rw [h,mul_zero] at el; omega
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ l by omega) hr'.le
        linarith
    exact Prod.ext hij hz'
  · rintro ⟨i,s⟩ hw
    have hi : i ≤ Q/r := (mem_Icc.mp (mem_product.mp hw).1).2
    have hq : (r:ℤ)*(i:ℤ) ≤ Q := by
      rw [mul_comm]; exact_mod_cast (Nat.le_div_iff_mul_le hr).mp hi
    have hh : Q = t*t/1024 := rfl
    have hz := hrem s
    have hc : 0 ≤ (r:ℤ)*(i:ℤ) := by positivity
    dsimp only [f]
    omega

private lemma fiber_card {W : Finset (ℕ × ℤ)} {f : ℕ × ℤ → ℤ} {R P t : ℕ}
    (hR : 0 < R) (hP : R^2 = 3*P^2+1)
    (hinj : Set.InjOn f ↑W) (hb : ∀ w ∈ W, 0 ≤ f w ∧ f w ≤ (t:ℤ)*t) (x : ℤ) :
    #(W.filter fun w => (R:ℤ) ∣ x - P*f w) ≤ t*t/R + 1 := by
  have hR' : 0 < (R:ℤ) := by positivity
  have hp : (R:ℤ)^2 = (P:ℤ)*(3*P)+1 := by
    rw [show (P:ℤ)*(3*P) = 3*P^2 by ring]
    exact_mod_cast hP
  refine le_trans ?_ (card_range (t*t/R+1)).le
  apply card_le_card_of_injOn (fun w => (f w / R).toNat)
  · intro w hw
    have hw' := hb w (mem_filter.mp hw).1
    have hl : f w / R ≤ ((↑(t*t/R:ℕ)):ℤ) := by
      rw [Int.natCast_ediv, Int.natCast_mul]
      exact Int.ediv_le_ediv hR' hw'.2
    exact mem_range.mpr (Nat.lt_succ_of_le (Int.toNat_le.mpr hl))
  · intro i hi j hj he
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    apply hinj hi hj
    have hd : (R:ℤ) ∣ P * (f j - f i) := by
      rw [mul_sub]
      have he' := dvd_sub hi' hj'
      rwa [show x - P*f i - (x-P*f j) = P*f j-P*f i by ring] at he'
    have hm : f i % R = f j % R := Int.modEq_iff_dvd.mpr (cancel_pell hp hd)
    have hd' : f i / R = f j / R := by
      have ha := Int.ediv_nonneg (hb i hi).1 hR'.le
      have hb' := Int.ediv_nonneg (hb j hj).1 hR'.le
      dsimp only at he
      omega
    have hl := Int.emod_add_mul_ediv (f i) R
    rwa [hm,hd', Int.emod_add_mul_ediv,eq_comm] at hl

private lemma energy {W : Finset (ℕ × ℤ)} {f : ℕ × ℤ → ℤ} {R P t : ℕ}
    (hR : 0 < R) (hP : R^2 = 3*P^2+1) (hu : R ≤ t*t) (hw : #W ≤ t)
    (hinj : Set.InjOn f ↑W) (hb : ∀ w ∈ W, 0 ≤ f w ∧ f w ≤ (t:ℤ)*t) :
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let G := fun h => ∑ w ∈ W, E h (P*f w)
    (∑ h ∈ range R, ‖G h‖)^2 ≤ (R:ℝ) * (2 * t^3) := by
  intro E G
  have he (h : ℕ) : ‖G h‖^2 =
      ∑ w ∈ W, ∑ v ∈ W, (E h (P*f w - P*f v)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq (G h)),
      ← Complex.mul_conj]
    dsimp only [G]
    rw [map_sum,sum_mul_sum,Complex.re_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [Complex.re_sum]
    refine sum_congr rfl fun v _ => ?_
    dsimp only [E]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp only [map_mul,map_div₀,map_natCast,map_intCast,Complex.conj_I,
      Complex.conj_ofReal,map_ofNat,Int.cast_sub]
    ring
  have hc (x : ℤ) : (∑ h ∈ range R, ∑ v ∈ W, (E h (x - P*f v)).re) ≤
      (2:ℝ)*t*t := by
    rw [sum_comm]
    have ho (v) : (∑ h ∈ range R, (E h (x-P*f v)).re) =
        if (R:ℤ) ∣ x-P*f v then (R:ℝ) else 0 := by
      rw [← Complex.re_sum]
      have hh : ∑ h ∈ range R, E h (x-P*f v) =
          if (R:ℤ) ∣ x-P*f v then (R:ℂ) else 0 := orth R hR _
      rw [hh]
      split <;> simp
    simp_rw [ho]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h := Nat.mul_le_mul_right R (fiber_card hR hP hinj hb x)
    have hh : #(W.filter fun w => (R:ℤ) ∣ x - P*f w) * R ≤ 2*t*t := by
      rw [Nat.add_mul,one_mul] at h
      rw [mul_assoc]
      have := Nat.div_mul_le_self (t*t) R
      omega
    exact_mod_cast hh
  have hm : ∑ h ∈ range R, ‖G h‖^2 ≤ (2:ℝ)*t^3 := by
    simp_rw [he]
    rw [sum_comm]
    refine (sum_le_sum (fun w _ => hc (P*f w))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (t:ℝ)*(2*t*t) := by gcongr
      _ = _ := by ring
  have h := sum_mul_sq_le_sq_mul_sq (range R) (fun _ => (1:ℝ)) (fun h => ‖G h‖)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left hm (by positivity))

private lemma far_kernel (R : ℕ) (B : ℝ) (hb : 0 < B) (h j : ℕ) :
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    1 ≤ B*‖E h 1 - 1‖ →
      ‖(∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ)))‖ ≤ (2*B)^2 := by
  intro E hh
  let z := E h 1
  have hz : ‖z‖ = 1 := by
    dsimp only [z,E]
    rw [Complex.norm_exp]
    simp [Complex.div_re,Complex.mul_re,Complex.mul_im]
  have hpos : 0 < ‖z-1‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hh) hb.le
  have he (l : ℕ) : E h l = z^l := by
    dsimp only [E,z]
    rw [← Complex.exp_nat_mul]
    simp
  have hc (l : ℕ) : E h (-(l:ℤ)) = (starRingEnd ℂ) (E h l) := by
    dsimp only [E]
    rw [← Complex.exp_conj]
    simp [map_div₀,map_ofNat,neg_div]
  have hu : ‖∑ l ∈ range j, E h l‖ ≤ 2*B := by
    simp_rw [he]
    apply le_of_mul_le_mul_right _ hpos
    rw [← norm_mul, geom_sum_mul, mul_assoc]
    exact (norm_sub_le _ _).trans (by rw [norm_pow,hz,one_pow,norm_one]; change _ ≤ 2*(B*‖E h 1 - 1‖); linarith)
  simp_rw [hc]
  rw [← map_sum,norm_mul, RCLike.norm_conj, ← sq]
  gcongr

private lemma tail_bound (R D t B : ℕ)
    (hR : 0 < R) (hD : 0 < D) (ht : 0 < t) (hb : 0 < B)
    (hd : R ≤ 10*D*t) (hs : 2^60*B^4*t^5 ≤ R^3)
    (g : ℕ → ℂ) (he : (∑ h ∈ range R, ‖g h‖)^2 ≤ (R:ℝ)*(2*t^3))
    (j : ℕ) :
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let X := fun h => (g h *
      ((∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ))))).re
    let A := (range R).erase 0
    let L := A.filter fun h => (B:ℝ)*‖E h 1 - 1‖ < 1
    |(∑ h ∈ A, X h) / ((R:ℝ)*D) - (∑ h ∈ L, X h) / ((R:ℝ)*D)| ≤ 1/1000000 := by
  intro E X A L
  let H := A.filter fun h => ¬ ((B:ℝ)*‖E h 1 - 1‖ < 1)
  have eq : ∑ h ∈ L, X h + ∑ h ∈ H, X h = ∑ h ∈ A, X h := sum_filter_add_sum_filter_not _ _ _
  rw [← eq,add_div,add_sub_cancel_left,abs_div,abs_of_pos (show (0:ℝ) < R* (D:ℝ) by positivity),
    div_le_iff₀ (by positivity)]
  have h₁ : |∑ h ∈ H, X h| ≤ (∑ h ∈ range R, ‖g h‖) * (2*(B:ℝ))^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show H ⊆ range R from fun i hi => mem_of_mem_erase (mem_filter.mp hi).1)
      (fun i _ _ => by positivity))
    refine sum_le_sum fun h hi => (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (far_kernel R B (by positivity) h j
      (le_of_not_gt (mem_filter.mp hi).2)) (norm_nonneg _)
  refine h₁.trans ?_
  have h₂ : (2:ℝ)^60*B^4*t^5 ≤ (R:ℝ)^3 := by exact_mod_cast hs
  have h₃ : (R:ℝ) ≤ 10*D*t := by exact_mod_cast hd
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (t:ℝ)^2 by positivity)
  calc
    _ ≤ ((R:ℝ)*(2*t^3))*((2*(B:ℝ))^2)^2 * (t:ℝ)^2 := by rw [mul_pow]; gcongr
    _ ≤ ((R:ℝ)^3/2^60)*R*32 := by linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) R)]
    _ ≤ (1/1000000*(R*(D:ℝ)))^2 * (t:ℝ)^2 := by
      have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₃ 2)
        (sq_nonneg (R:ℝ))
      linarith only [h₄,show (0:ℝ) ≤ (R:ℝ)^4 by positivity]

private lemma sizes {k r R : ℕ} (hk : 1024 ≤ k)
    (hr : 2000 * 2^k ≤ r) (hR : 2000 * 2^k ≤ R)
    (hl : 128^(k/4) ≤ R) (hu : 1048576*r ≤ 2^k*2^k) :
    let t : ℕ := 2^k
    let Q := t*t/1024
    let L := 501*r/(500*t)
    let D := 501*R/(5000*t)+1
    let U := Icc (Q/8/r) (Q/r)
    let V := Icc (-(L:ℤ)) L
    let B : ℕ := 2^(k/32)
    R ≤ 10*D*t ∧ 2^60*B^4*t^5 ≤ R^3 ∧ #(U ×ˢ V) ≤ t := by
  intro t Q L D U V B
  have ht : 0 < t := by dsimp only [t]; positivity
  have h : R ≤ 10*D*t := by
    have hh : 501*R < D*(5000*t) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 5000*t)).mp (Nat.lt_succ_self _)
    linarith
  refine ⟨h,?_,?_⟩
  · dsimp only [B,t]
    apply le_trans _ (Nat.pow_le_pow_left hl 3)
    change _ ≤ ((2^7)^(k/4))^3
    simp only [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hp : 100000 * 21 * #U * #V * D ≤ 367 * R := widths ht hr hR hu
    rw [card_product]
    apply le_of_mul_le_mul_right _ (show 0 < D from Nat.succ_pos _)
    linarith [show 0 ≤ #U * #V * D by omega]

private lemma cover (t r p R P : ℕ) (ht : 0 < t) (hr : 0 < r) (hR : 0 < R)
    (hp : r^2 = 2*p^2+1) (hP : R^2 = 3*P^2+1)
    (hg : t^3 ≤ r^2) (hg' : t^3 ≤ R^2) :
    let Q := t*t/1024
    let L := 501*r/(500*t)
    let D := 501*R/(5000*t)+1
    let U := Icc (Q/8/r) (Q/r)
    let V := Icc (-(L:ℤ)) L
    let a := fun m : ℕ => (P:ℤ)*(r*m)
    let b := fun s : ℤ => (P:ℤ)*(2*(p:ℤ)*s % r)
    let H := fun w : ℕ × ℤ => ∃ y : ℤ, (a w.1 + b w.2 - R*y).natAbs ≤ 10*D
    let u := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
    let S := (Ioc (Q/8) Q).filter fun q =>
      (t:ℝ) * max |u (1/√2) q| |u (1/√3) q| < 1
    (#S ≤ #((U ×ˢ V).filter H)) := by
  intro Q L D U V a b H u S
  apply card_le_card_of_surjOn
    (fun w : ℕ × ℤ => ((r:ℤ)*w.1 + 2*(p:ℤ)*w.2 % r).toNat)
  intro q hq
  obtain ⟨hq,hh⟩ := mem_filter.mp hq
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hq
  have hb : 1024*q ≤ t*t := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mp hu
  rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ t),max_lt_iff] at hh
  obtain ⟨s,hs,hv⟩ := rows ⌊q*(1/√2:ℝ)+1/2⌋ hr ht hp hg hb hh.1
  let y := ⌊q*(1/√3:ℝ)+1/2⌋
  have he := near_residue 3 R P t q y (by decide) hR ht hP hg' hb
    (by simpa only [Nat.cast_ofNat] using hh.2)
  refine ⟨(q/r,s),mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
    ⟨Nat.div_le_div_right hl.le,Nat.div_le_div_right hu⟩,hs⟩,?_⟩,?_⟩
  · refine ⟨y,?_⟩
    dsimp only [a,b]
    rw [← mul_add,hv,mul_comm (P:ℤ)]
    have hh' : 501*R < D*(5000*t) :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 5000*t)).mp (Nat.lt_succ_self _)
    apply le_of_mul_le_mul_left _ (show 0 < 500*t by positivity)
    linarith
  · dsimp only
    rw [hv]; simp

-- The two normalized weights agree at zero, so their difference is small nearby.
private lemma center_phase {R D B t h : ℕ} (hR : 0 < R) (hD : 0 < D)
    (hd : D*t ≤ R) (hb : 100*B ≤ t) (hn : h < R) (hs : h < B ∨ R < h+B)
    (z : ℤ) (hz : z.natAbs ≤ 11*D) :
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    ‖E h z - 1‖ ≤ 200*D*B/(R:ℝ) := by
  intro E
  let w := 2*(π:ℂ)*Complex.I
  have hr : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  obtain ⟨l,hl,he⟩ : ∃ l : ℤ, l.natAbs ≤ B ∧
      E h z = Complex.exp (z * (l * (w/R))) := by
    rcases hs with hs|hs
    · exact ⟨h,by omega,by simp only [E,w,Int.cast_natCast]⟩
    · refine ⟨(h:ℤ)-R,by omega,?_⟩
      have he : (z:ℂ) * (h * (w/R)) = z * ((↑((h:ℤ)-R):ℂ) * (w/R)) + z*w := by
        push_cast
        field_simp
        ring
      change Complex.exp ((z:ℂ)*(h*(w/R))) = _
      rw [he,Complex.exp_add,show Complex.exp ((z:ℂ)*w) = 1 from
        Complex.exp_int_mul_two_pi_mul_I z,mul_one]
  rw [he]
  have hw : ‖w‖ ≤ (8:ℝ) := by
    dsimp only [w]
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith [Real.pi_lt_four]
  have hz' : ‖(z:ℂ)‖ ≤ 11*(D:ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |z| ≤ 11*(D:ℤ) by rw [abs_le]; omega)
  have hl' : ‖(l:ℂ)‖ ≤ (B:ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (show |l| ≤ (B:ℤ) by rw [abs_le]; omega)
  have hu : ‖(z:ℂ)*(l*(w/R))‖ ≤ 100*(D:ℝ)*B/R := by
    rw [norm_mul,norm_mul,norm_div,Complex.norm_natCast]
    calc
      _ ≤ 11*(D:ℝ)*(B*(8/(R:ℝ))) := by gcongr
      _ ≤ _ := by
        field_simp
        nlinarith [show (0:ℝ) ≤ (D:ℝ)*B by positivity]
  have hc : 100*(D:ℝ)*B/R ≤ 1 := by
    rw [div_le_one (by positivity)]
    have ht : 100*D*B ≤ R := by nlinarith [Nat.mul_le_mul_left D hb]
    exact_mod_cast ht
  refine (Complex.norm_exp_sub_one_le (hu.trans hc)).trans ?_
  exact (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

private lemma center_weight {R D B t h : ℕ} (hR : 0 < R) (hD : 0 < D)
    (hd : D*t ≤ R) (hb : 100*B ≤ t) (hn : h < R) (hs : h < B ∨ R < h+B)
    (g : ℂ) (hg : ‖g‖ ≤ (t:ℝ)) (j : ℕ) (hj : j ≤ 11*D) :
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let F := (∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ)))
    |(g * F).re - g.re*(j:ℝ)^2| ≤ (t:ℝ)*((j:ℝ)^2 * (200*D*B/R)) := by
  intro E F
  have hu : ‖F - (j:ℂ)^2‖ ≤ (j:ℝ)^2 * (200*D*B/R) := by
    have he : F - (j:ℂ)^2 =
        ∑ i ∈ range j, ∑ l ∈ range j, (E h ((i:ℤ)-l) - 1) := by
      dsimp only [F]
      rw [sum_mul_sum]
      simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sq]
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      dsimp only [E]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    calc
      _ ≤ ∑ i ∈ range j, ∑ l ∈ range j, (200*(D:ℝ)*B/R) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi =>
          (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_))
        exact center_phase hR hD hd hb hn hs _ (by rw [mem_range] at hi hl; omega)
      _ = _ := by simp [sq,mul_assoc]
  have he : (g * F).re - g.re*(j:ℝ)^2 = (g*(F-(j:ℂ)^2)).re := by
    simp [mul_sub,sq,Complex.mul_re,Complex.mul_im]
  rw [he]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  exact mul_le_mul hg hu (norm_nonneg _) (by positivity)

private lemma cancel_center {R D B t : ℕ} (hR : 0 < R) (hD : 0 < D) (ht : 0 < t)
    (hd : D*t ≤ R) (hb : 100*B ≤ t) (hb' : 100000000000*B^2 ≤ t)
    (g : ℕ → ℂ) (hg : ∀ h, ‖g h‖ ≤ (t:ℝ)) (L : Finset ℕ) (hL : L ⊆ range R) :
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let F := fun (j h : ℕ) => g h * ((∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ))))
    let M := L.filter fun h => B ≤ h ∧ h+B ≤ R
    let Z := fun (W : Finset ℕ) (c : ℕ) => (∑ h ∈ W, (F (c*D) h).re) / ((R:ℝ)*D)
    100/121 * Z L 11 - Z L 10 ≤ 100/121 * Z M 11 - Z M 10 + 1/1000000 := by
  intro E F M Z
  let A := L.filter fun h => ¬ (B ≤ h ∧ h+B ≤ R)
  have ha : A ⊆ range B ∪ Ico (R-B) R := by
    intro h hh
    obtain ⟨hi,hj⟩ := mem_filter.mp hh
    have := mem_range.mp (hL hi)
    simp only [mem_union,mem_range,mem_Ico]
    omega
  have hc : #A ≤ 2*B := by
    have := (card_le_card ha).trans (card_union_le _ _)
    rw [card_range,Nat.card_Ico] at this
    omega
  let X := fun h => 100/121 * (F (11*D) h).re - (F (10*D) h).re
  have hu (h) (hh : h ∈ A) : X h ≤ (t:ℝ)*(200*D^2*(200*D*B/R)) := by
    obtain ⟨hi,hj⟩ := mem_filter.mp hh
    have hn := mem_range.mp (hL hi)
    have hs : h < B ∨ R < h+B := by omega
    have he (c : ℕ) (hc : c ≤ 11) :
        |(F (c*D) h).re - (g h).re*((c:ℝ)*D)^2| ≤
          (t:ℝ)*(((c:ℝ)*D)^2 * (200*D*B/R)) := by
      simpa only [Nat.cast_mul] using center_weight hR hD hd hb hn hs (g h) (hg h) (c*D)
        (Nat.mul_le_mul_right D hc)
    have e := (abs_le.mp (he 11 (by decide))).2
    have f := (abs_le.mp (he 10 (by decide))).1
    norm_num only [Nat.cast_ofNat] at e f
    dsimp only [X]
    simp only [div_eq_mul_inv] at *
    linarith only [e,f]
  have hv : (∑ h ∈ A, X h) / ((R:ℝ)*D) ≤ 1/1000000 := by
    rw [div_le_iff₀ (by positivity)]
    refine (sum_le_sum hu).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have ha' : (#A:ℝ) ≤ 2*B := by exact_mod_cast hc
    apply (mul_le_mul_of_nonneg_right ha' (by positivity : (0:ℝ) ≤ t*(200*(D:ℝ)^2*(200*D*B/R)))).trans
    have hd' : (D:ℝ)*t ≤ R := by exact_mod_cast hd
    have hb'' : 100000000000*(B:ℝ)^2 ≤ t := by exact_mod_cast hb'
    field_simp
    have h₁ := mul_le_mul_of_nonneg_left hb'' (show (0:ℝ) ≤ t*(D:ℝ)^2 by positivity)
    have h₂ := pow_le_pow_left₀ (by positivity) hd' 2
    linarith only [h₁,h₂,show (0:ℝ) ≤ t*(D:ℝ)^2*(B:ℝ)^2 by positivity]
  have hz (c : ℕ) : Z M c + Z A c = Z L c := by
    dsimp only [Z]
    rw [← add_div]
    congr 1
    exact sum_filter_add_sum_filter_not _ _ _
  have hh : 100/121*Z A 11 - Z A 10 ≤ 1/1000000 := by
    dsimp only [Z]
    dsimp only [X] at hv
    rwa [sum_sub_distrib,← mul_sum,sub_div,mul_div_assoc] at hv
  linarith only [hz 11,hz 10,hh]

set_option maxHeartbeats 1200000 in
private lemma localized (k r p R P : ℕ) (hk : 1024 ≤ k)
    (hp : r^2 = 2*p^2+1) (hP : R^2 = 3*P^2+1)
    (hl : 128^(k/4) ≤ r) (hu : r ≤ 3*224^(k/4))
    (hl' : 128^(k/4) ≤ R) (hu' : R ≤ 3*224^(k/4)) :
    let t : ℕ := 2^k
    let Q := t*t/1024
    let L := 501*r/(500*t)
    let D := 501*R/(5000*t)+1
    let U := Icc (Q/8/r) (Q/r)
    let V := Icc (-(L:ℤ)) L
    let a := fun m : ℕ => (P:ℤ)*(r*m)
    let b := fun s : ℤ => (P:ℤ)*(2*(p:ℤ)*s % r)
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let F := fun (j h : ℕ) =>
      ((∑ m ∈ U, E h (a m)) * (∑ s ∈ V, E h (b s))) *
      ((∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ))))
    let B : ℕ := 2^(k/32)
    let low := ((range R).erase 0).filter fun h => (B:ℝ)*‖E h 1 - 1‖ < 1
    let Z := fun c : ℕ => (∑ h ∈ low, (F (c*D) h).re) / ((R:ℝ)*D)
    let mid := low.filter fun h => 2^(k/4) ≤ h ∧ h+2^(k/4) ≤ R
    let Y := fun c : ℕ => (∑ h ∈ mid, (F (c*D) h).re) / ((R:ℝ)*D)
    let u := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
    let S := (Ioc (Q/8) Q).filter fun q =>
      (t:ℝ) * max |u (1/√2) q| |u (1/√3) q| < 1
    (#S : ℝ) ≤ 3673/1000000 + 21/121 * Z 11 + (100/121 * Y 11 - Y 10) := by
  intro t Q L D U V a b E F B low Z mid Y u S
  have ht : 0 < t := by dsimp only [t]; positivity
  obtain ⟨hr,hg,hg1⟩ := large_clock (by omega : 512 ≤ k) hl hu
  obtain ⟨hR,hg',hg2⟩ := large_clock (by omega : 512 ≤ k) hl' hu'
  have hr' : 0 < r := (show 0 < 2000*t by positivity).trans_le hr
  have hR' : 0 < R := (show 0 < 2000*t by positivity).trans_le hR
  have hD : 0 < D := Nat.succ_pos _
  have hw : 100000 * 21 * #U * #V * D ≤ 367 * R := widths ht hr hR hg1
  let T := fun c : ℕ => (∑ h ∈ (range R).erase 0, (F (c*D) h).re) / ((R:ℝ)*D)
  let H := fun w : ℕ × ℤ => ∃ y : ℤ, (a w.1 + b w.2 - R*y).natAbs ≤ 10*D
  have h₁ : (#S:ℝ) ≤ (#((U ×ˢ V).filter H) : ℝ) :=
    Nat.cast_le.mpr (cover t r p R P ht hr' hR' hp hP hg hg')
  have h₂ : (#((U ×ˢ V).filter H):ℝ) ≤ 367/100000 + T 11 - T 10 :=
    spectral R D hR' hD U V a b hw
  let f := fun w : ℕ × ℤ => (r:ℤ)*w.1 + 2*(p:ℤ)*w.2 % r
  let g := fun h => (∑ m ∈ U, E h (a m)) * (∑ s ∈ V, E h (b s))
  have ge (h) : g h = ∑ w ∈ U ×ˢ V, E h (P*f w) := by
    dsimp only [g]
    rw [sum_mul_sum,sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
    dsimp only [E,a,b,f]
    rw [← Complex.exp_add, mul_add (P:ℤ), Int.cast_add]
    congr 1
    ring
  have ht4 : 4 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k by omega)
  obtain ⟨hi,hb⟩ := grid_inj ht4 hr' hp hg1
  obtain ⟨hd,hb',hc⟩ := sizes hk hr hR hl' hg1
  have he : (∑ h ∈ range R, ‖g h‖)^2 ≤ (R:ℝ)*(2*t^3) := by
    simp_rw [ge]
    exact energy hR' hP (show R ≤ t*t by change 1048576*R ≤ t*t at hg2; omega) hc hi hb
  have hh (c : ℕ) : |T c - Z c| ≤ 1/1000000 :=
    tail_bound R D t B hR' hD ht (by dsimp only [B]; positivity) hd hb' g he (c*D)
  have hn : ∀ h, ‖g h‖ ≤ (t:ℝ) := by
    intro h
    rw [ge]
    apply (norm_sum_le _ _).trans
    have hone (x : ℤ) : ‖E h x‖ = 1 := by
      dsimp only [E]
      rw [Complex.norm_exp]
      simp [Complex.div_re,Complex.mul_re,Complex.mul_im]
    simp_rw [hone]
    simpa using (show (#(U ×ˢ V):ℝ) ≤ t by exact_mod_cast hc)
  have hdt : D*t ≤ R := by
    change 2000*t ≤ R at hR
    have ht' : (501*R/(5000*t))*(5000*t) ≤ 501*R := Nat.div_mul_le_self _ _
    dsimp only [D]
    linarith only [ht',hR]
  have hk₁ : 100*2^(k/4) ≤ t := by
    apply le_trans (Nat.mul_le_mul_right _ (show 100 ≤ 2^7 by decide))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hk₂ : 100000000000*(2^(k/4))^2 ≤ t := by
    apply le_trans (Nat.mul_le_mul_right _ (show 100000000000 ≤ 2^37 by decide))
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs : 100/121 * Z 11 - Z 10 ≤ 100/121 * Y 11 - Y 10 + 1/1000000 :=
    cancel_center hR' hD ht hdt hk₁ hk₂ g hn low
      (fun _ hh => mem_of_mem_erase (mem_filter.mp hh).1)
  linarith only [h₁,h₂,(abs_le.mp (hh 11)).2,(abs_le.mp (hh 10)).1,hs]

private lemma budget (C : ℕ → ℕ) (Z Y : ℕ → ℕ → ℝ)
    (hs : ∀ k, 1024 ≤ k → (C k : ℝ) ≤ 3673/1000000 + 21/121 * Z k 11 + (100/121 * Y k 11 - Y k 10))
    (h₁ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      100000 * (∑ k ∈ Ioc (49*n/100) n, 21/121 * Z k 11) ≤ 7 * (n:ℝ))
    (h₂ : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      100000 * (∑ k ∈ Ioc (49*n/100) n, (100/121 * Y k 11 - Y k 10)) ≤ 5 * (n:ℝ)) :
    ∃ B, ∀ n : ℕ, B ≤ n → 500 * ∑ k ∈ Ioc (49*n/100) n, C k ≤ n := by
  obtain ⟨N,h₁⟩ := h₁
  obtain ⟨M,h₂⟩ := h₂
  refine ⟨N+M+3000,?_⟩
  intro n hn
  specialize h₁ n (by omega)
  specialize h₂ n (by omega)
  let W := Ioc (49*n/100) n
  have hc : 3673*(#W:ℝ) ≤ 1880*(n:ℝ) := by
    have hh : 3673*#W ≤ 1880*n := by dsimp only [W]; rw [Nat.card_Ioc]; omega
    exact_mod_cast hh
  have hh : ∑ k ∈ W, (C k:ℝ) ≤
      ∑ k ∈ W, (3673/1000000 + 21/121 * Z k 11 + (100/121 * Y k 11 - Y k 10)) := by
    exact sum_le_sum fun k hk => hs k (by have := (mem_Ioc.mp hk).1; omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  have he : 500 * ∑ k ∈ W, (C k:ℝ) ≤ (n:ℝ) := by
    dsimp only [W] at *
    linarith only [hc,h₁,h₂,hh]
  exact_mod_cast he

private lemma round_scale (s : ℝ) (q : ℕ) :
    |(↑(2*q:ℕ):ℝ)*s - ⌊(↑(2*q:ℕ):ℝ)*s+1/2⌋| ≤
      2*|(q:ℝ)*s - ⌊(q:ℝ)*s+1/2⌋| := by
  let z := ⌊(q:ℝ)*s+1/2⌋
  let x := (↑(2*q:ℕ):ℝ)*s
  have hm (v : ℤ) : |x - ⌊x+1/2⌋| ≤ |x - v| := by
    have hl := Int.floor_le (x+1/2)
    have hu := Int.lt_floor_add_one (x+1/2)
    rcases lt_trichotomy v ⌊x+1/2⌋ with h|h|h
    · have : (v:ℝ)+1 ≤ ⌊x+1/2⌋ := by exact_mod_cast h
      rw [abs_le]
      constructor <;> linarith [le_abs_self (x - v)]
    · exact h ▸ le_rfl
    · have : (↑⌊x+1/2⌋:ℝ)+1 ≤ v := by exact_mod_cast h
      rw [abs_le]
      constructor <;> linarith [neg_le_abs (x - v)]
  refine (hm (2*z)).trans ?_
  have he : x - (↑(2*z:ℤ):ℝ) = 2*((q:ℝ)*s-z) := by dsimp only [x]; push_cast; ring
  rw [he, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

-- One smoothed moment with the constant and distant frequencies removed.
def H1 : Prop :=
  let Z := fun k : ℕ =>
    let A := Nat.rec (motive := fun _ => ℕ × ℕ) (3,2)
      (fun _ v => (99*v.1+140*v.2,70*v.1+99*v.2)) (k/4)
    let C := Nat.rec (motive := fun _ => ℕ × ℕ) (2,1)
      (fun _ v => (97*v.1+168*v.2,56*v.1+97*v.2)) (k/4)
    let r := A.1
    let p := A.2
    let R := C.1
    let P := C.2
    let t : ℕ := 2^k
    let Q := t*t/1024
    let L := 501*r/(500*t)
    let D := 501*R/(5000*t)+1
    let U := Icc (Q/8/r) (Q/r)
    let V := Icc (-(L:ℤ)) L
    let a := fun m : ℕ => (P:ℤ)*(r*m)
    let b := fun s : ℤ => (P:ℤ)*(2*(p:ℤ)*s % r)
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let F := fun (j h : ℕ) =>
      ((∑ m ∈ U, E h (a m)) * (∑ s ∈ V, E h (b s))) *
      ((∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ))))
    let B : ℕ := 2^(k/32)
    let low := ((range R).erase 0).filter fun h => (B:ℝ)*‖E h 1 - 1‖ < 1
    let Z := fun c : ℕ => (∑ h ∈ low, (F (c*D) h).re) / ((R:ℝ)*D)
    Z
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    100000 * (∑ k ∈ Ioc (49*n/100) n, 21/121 * Z k 11) ≤ 7 * (n:ℝ)

-- Difference of normalized kernels on the intermediate range.
def H2 : Prop :=
  let Z := fun k : ℕ =>
    let A := Nat.rec (motive := fun _ => ℕ × ℕ) (3,2)
      (fun _ v => (99*v.1+140*v.2,70*v.1+99*v.2)) (k/4)
    let C := Nat.rec (motive := fun _ => ℕ × ℕ) (2,1)
      (fun _ v => (97*v.1+168*v.2,56*v.1+97*v.2)) (k/4)
    let r := A.1
    let p := A.2
    let R := C.1
    let P := C.2
    let t : ℕ := 2^k
    let Q := t*t/1024
    let L := 501*r/(500*t)
    let D := 501*R/(5000*t)+1
    let U := Icc (Q/8/r) (Q/r)
    let V := Icc (-(L:ℤ)) L
    let a := fun m : ℕ => (P:ℤ)*(r*m)
    let b := fun s : ℤ => (P:ℤ)*(2*(p:ℤ)*s % r)
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let F := fun (j h : ℕ) =>
      ((∑ m ∈ U, E h (a m)) * (∑ s ∈ V, E h (b s))) *
      ((∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ))))
    let B : ℕ := 2^(k/32)
    let low := ((range R).erase 0).filter fun h => (B:ℝ)*‖E h 1 - 1‖ < 1
    let mid := low.filter fun h => 2^(k/4) ≤ h ∧ h+2^(k/4) ≤ R
    let Y := fun c : ℕ => (∑ h ∈ mid, (F (c*D) h).re) / ((R:ℝ)*D)
    Y
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    100000 * (∑ k ∈ Ioc (49*n/100) n, (100/121 * Z k 11 - Z k 10)) ≤ 5 * (n:ℝ)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h₁ h₂
  let u := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let d := fun q => max |u (1/√2) q| |u (1/√3) q|
  have hd (i : ℕ) : d (2*i) ≤ 2*d i := by
    unfold d
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact max_le_max (round_scale _ _) (round_scale _ _)
  let Z := fun k : ℕ =>
    let A := Nat.rec (motive := fun _ => ℕ × ℕ) (3,2)
      (fun _ v => (99*v.1+140*v.2,70*v.1+99*v.2)) (k/4)
    let C := Nat.rec (motive := fun _ => ℕ × ℕ) (2,1)
      (fun _ v => (97*v.1+168*v.2,56*v.1+97*v.2)) (k/4)
    let r := A.1
    let p := A.2
    let R := C.1
    let P := C.2
    let t : ℕ := 2^k
    let Q := t*t/1024
    let L := 501*r/(500*t)
    let D := 501*R/(5000*t)+1
    let U := Icc (Q/8/r) (Q/r)
    let V := Icc (-(L:ℤ)) L
    let a := fun m : ℕ => (P:ℤ)*(r*m)
    let b := fun s : ℤ => (P:ℤ)*(2*(p:ℤ)*s % r)
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let F := fun (j h : ℕ) =>
      ((∑ m ∈ U, E h (a m)) * (∑ s ∈ V, E h (b s))) *
      ((∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ))))
    let B : ℕ := 2^(k/32)
    let low := ((range R).erase 0).filter fun h => (B:ℝ)*‖E h 1 - 1‖ < 1
    let Z := fun c : ℕ => (∑ h ∈ low, (F (c*D) h).re) / ((R:ℝ)*D)
    Z
  let Y := fun k : ℕ =>
    let A := Nat.rec (motive := fun _ => ℕ × ℕ) (3,2)
      (fun _ v => (99*v.1+140*v.2,70*v.1+99*v.2)) (k/4)
    let C := Nat.rec (motive := fun _ => ℕ × ℕ) (2,1)
      (fun _ v => (97*v.1+168*v.2,56*v.1+97*v.2)) (k/4)
    let r := A.1
    let p := A.2
    let R := C.1
    let P := C.2
    let t : ℕ := 2^k
    let Q := t*t/1024
    let L := 501*r/(500*t)
    let D := 501*R/(5000*t)+1
    let U := Icc (Q/8/r) (Q/r)
    let V := Icc (-(L:ℤ)) L
    let a := fun m : ℕ => (P:ℤ)*(r*m)
    let b := fun s : ℤ => (P:ℤ)*(2*(p:ℤ)*s % r)
    let E := fun (h : ℕ) (x : ℤ) =>
      Complex.exp ((x:ℂ) * (h * (2 * (π:ℂ) * Complex.I / R)))
    let F := fun (j h : ℕ) =>
      ((∑ m ∈ U, E h (a m)) * (∑ s ∈ V, E h (b s))) *
      ((∑ l ∈ range j, E h l) * (∑ l ∈ range j, E h (-(l:ℤ))))
    let B : ℕ := 2^(k/32)
    let low := ((range R).erase 0).filter fun h => (B:ℝ)*‖E h 1 - 1‖ < 1
    let mid := low.filter fun h => 2^(k/4) ≤ h ∧ h+2^(k/4) ≤ R
    let Y := fun c : ℕ => (∑ h ∈ mid, (F (c*D) h).re) / ((R:ℝ)*D)
    Y
  let Q := fun k : ℕ => (2^(k+k)/1024 : ℕ)
  let C := fun k : ℕ => #((Ioc (Q k/8) (Q k)).filter fun q => 2^k * d q < 1)
  refine shell_count d hd (budget C Z Y ?_ h₁ h₂)
  intro k hk
  let A := Nat.rec (motive := fun _ => ℕ × ℕ) (3,2)
      (fun _ v => (99*v.1+140*v.2,70*v.1+99*v.2)) (k/4)
  let B := Nat.rec (motive := fun _ => ℕ × ℕ) (2,1)
      (fun _ v => (97*v.1+168*v.2,56*v.1+97*v.2)) (k/4)
  obtain ⟨ha,hb,_,_,_,_,hl,hu,hl',hu'⟩ := clocks (k/4)
  have he := localized k A.1 A.2 B.1 B.2 hk ha hb hl hu hl' hu'
  dsimp only [C,Q]
  rw [pow_add]
  simpa only [Z,Y,A,B,d,u,Nat.cast_pow,Nat.cast_ofNat] using he

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
