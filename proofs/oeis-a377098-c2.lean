import OMAStatements.S_oeis_a377098_c2

open OMA.S_oeis_a377098_c2

namespace OMA.P_oeis_a377098_c2
open scoped Topology

lemma W_pos {W : ℝ} (hW : W * Real.exp W = 1) : 0 < W := by
  by_contra h
  push Not at h
  have h1 : W * Real.exp W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos W).le
  linarith

lemma W_bounds {W : ℝ} (hW : W * Real.exp W = 1) :
    (56714 / 100000 : ℝ) < W ∧ W < 56715 / 100000 := by
  have hWpos := W_pos hW
  have h_lo : (56714 / 100000 : ℝ) * Real.exp (56714 / 100000) < 1 := by
    have hb := Real.exp_bound' (x := (56714 / 100000 : ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
    norm_num at hb
    linarith
  have h_hi : (1 : ℝ) < (56715 / 100000 : ℝ) * Real.exp (56715 / 100000) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (56715 / 100000 : ℝ)) (by norm_num) 8
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hs
    norm_num at hs
    linarith
  constructor
  · by_contra hle
    push Not at hle
    have : W * Real.exp W ≤ (56714 / 100000 : ℝ) * Real.exp (56714 / 100000) :=
      mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos W).le (by norm_num)
    linarith
  · by_contra hge
    push Not at hge
    have : (56715 / 100000 : ℝ) * Real.exp (56715 / 100000) ≤ W * Real.exp W :=
      mul_le_mul hge (Real.exp_le_exp.mpr hge) (Real.exp_pos _).le hWpos.le
    linarith

noncomputable def alpha (W : ℝ) : ℝ := 2 * W - 3 + 4 / (1 + W)

lemma alpha_bounds {W : ℝ} (hW : W * Real.exp W = 1) :
    (6866 / 10000 : ℝ) < alpha W ∧ alpha W < 6868 / 10000 := by
  obtain ⟨hlo, hhi⟩ := W_bounds hW
  unfold alpha
  have h1 : (4 : ℝ) / (1 + 56715 / 100000) < 4 / (1 + W) :=
    div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  have h2 : 4 / (1 + W) < (4 : ℝ) / (1 + 56714 / 100000) :=
    div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  constructor <;> linarith

lemma one_sub_rpow_ge_linear {x γ : ℝ} (hx1 : x ≤ 1) (hγ1 : 1 ≤ γ) :
    1 - γ * x ≤ (1 - x) ^ γ := by
  have h := one_add_mul_self_le_rpow_one_add (s := -x) (by linarith) hγ1
  have e : 1 + -x = 1 - x := by ring
  rw [e] at h
  linarith

lemma one_sub_rpow_le_linear {x γ : ℝ} (hx1 : x ≤ 1) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    (1 - x) ^ γ ≤ 1 - γ * x := by
  have h := rpow_one_add_le_one_add_mul_self (s := -x) (by linarith) h0 h1
  have e : 1 + -x = 1 - x := by ring
  rw [e] at h
  linarith

lemma exp_neg_le_quadratic {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hy
  rw [Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos y) (by nlinarith [sq_nonneg (y - 1)])]
  refine le_trans ?_ h1
  rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (y - 1)])]
  nlinarith [sq_nonneg (y ^ 2)]

lemma one_sub_rpow_le_quadratic {x γ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hγ0 : 0 ≤ γ) :
    (1 - x) ^ γ ≤ 1 - γ * x + (γ * x) ^ 2 / 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have h2 : (1 - x) ^ γ ≤ (Real.exp (-x)) ^ γ :=
    Real.rpow_le_rpow (by linarith) h1 hγ0
  have h3 : (Real.exp (-x)) ^ γ = Real.exp (-(γ * x)) := by
    rw [← Real.exp_mul]
    congr 1; ring
  rw [h3] at h2
  exact h2.trans (exp_neg_le_quadratic (mul_nonneg hγ0 hx0))

lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  rcases lt_or_ge b a with hab | hab
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg zero_le_one (by linarith)
  · have : ∑ m ∈ Finset.Icc a b, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
      induction b, hab using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton, div_sub_div _ _ (by linarith) (by linarith),
          div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by linarith))]
        nlinarith
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hk' : (2 : ℝ) ≤ k := ha'.trans (by exact_mod_cast hk)
        have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ (by linarith) (by linarith),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have hb : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith

lemma fac_exp (n : ℕ) :
    (n : ℝ) ^ n / Real.exp (n : ℝ) ≤ (n.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hpos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hpos] at h
  linarith

noncomputable def g (W : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (n : ℝ) ^ (alpha W) / W ^ n

noncomputable def b (W : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (a n : ℝ) / g W n

lemma g_pos {W : ℝ} (hWpos : 0 < W) {n : ℕ} (hn : 1 ≤ n) : 0 < g W n := by
  unfold g
  have h1 : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 : (0 : ℝ) < (n : ℝ) ^ alpha W := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have h3 : (0 : ℝ) < W ^ n := pow_pos hWpos n
  positivity

lemma b_nonneg {W : ℝ} (hWpos : 0 < W) (n : ℕ) : 0 ≤ b W n := by
  unfold b
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (g_pos hWpos (Nat.pos_of_ne_zero h)).le

lemma a_eq_b_mul_g {W : ℝ} (hWpos : 0 < W) {n : ℕ} (hn : 1 ≤ n) :
    (a n : ℝ) = b W n * g W n := by
  unfold b
  rw [if_neg (Nat.ne_of_gt hn), div_mul_cancel₀ _ (g_pos hWpos hn).ne']
lemma g_ratio_le_of_le {W : ℝ} (hW : W * Real.exp W = 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    g W m / g W n ≤ (m.factorial : ℝ) / (n.factorial : ℝ) * W ^ (n - m) := by
  have hWpos := W_pos hW
  obtain ⟨hαlo, _⟩ := alpha_bounds hW
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hrpow : (m : ℝ) ^ alpha W ≤ (n : ℝ) ^ alpha W :=
    Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hmn) (by linarith)
  have hW_eq : W ^ n / W ^ m = W ^ (n - m) := by
    rw [div_eq_mul_inv, ← pow_sub₀ W hWpos.ne' hmn]
  have h1 : g W m / g W n = ((m.factorial : ℝ) / (n.factorial : ℝ)) *
      ((m : ℝ) ^ alpha W / (n : ℝ) ^ alpha W) * W ^ (n - m) := by
    unfold g
    rw [← hW_eq]
    have hWm : W ^ m ≠ 0 := (pow_pos hWpos m).ne'
    have hWn : W ^ n ≠ 0 := (pow_pos hWpos n).ne'
    have hnf : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
    have hna : (n : ℝ) ^ alpha W ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    field_simp
  rw [h1]
  have hdiv1 : (m : ℝ) ^ alpha W / (n : ℝ) ^ alpha W ≤ 1 :=
    (div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr hrpow
  calc ((m.factorial : ℝ) / (n.factorial : ℝ)) * ((m : ℝ) ^ alpha W / (n : ℝ) ^ alpha W) * W ^ (n - m)
      ≤ ((m.factorial : ℝ) / (n.factorial : ℝ)) * 1 * W ^ (n - m) := by
        gcongr
    _ = (m.factorial : ℝ) / (n.factorial : ℝ) * W ^ (n - m) := by ring

lemma g_lower_bound {W : ℝ} (hW : W * Real.exp W = 1) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) / (Real.exp 1 * W)) ^ n ≤ g W n := by
  have hWpos := W_pos hW
  obtain ⟨hαlo, _⟩ := alpha_bounds hW
  unfold g
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hna : 1 ≤ (n : ℝ) ^ alpha W := Real.one_le_rpow hn1 (by linarith)
  have hfac := fac_exp n
  rw [← Real.exp_one_pow] at hfac
  calc ((n : ℝ) / (Real.exp 1 * W)) ^ n
      = ((n : ℝ) ^ n / (Real.exp 1) ^ n) / W ^ n := by rw [div_pow, mul_pow]; ring
    _ ≤ (n.factorial : ℝ) * 1 / W ^ n := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right hfac (pow_pos hWpos n).le
    _ ≤ (n.factorial : ℝ) * (n : ℝ) ^ alpha W / W ^ n := by
        gcongr

lemma foldl_add_range (f : ℕ → ℕ) (n init : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ]
    omega

lemma getD_eq_getElem?_zero (l : List ℕ) (i : ℕ) : l.getD i 0 = (l[i]?).getD 0 := by
  simp [List.getD]

lemma poly_coeff_eq (l : List ℕ) (i : ℕ) : (poly l).coeff i = l.getD i 0 := by
  unfold poly
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < l.length
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [Finset.sum_eq_zero]
    · simp [List.getD, Nat.not_lt.mp hi]
    · intro j hj
      have hji : i ≠ j := by
        rw [Finset.mem_range] at hj
        omega
      simp [hji]

lemma tab_length (n : ℕ) : (tab n).length = n + 1 := by
  induction n with
  | zero => simp [tab]
  | succ n ih => simp [tab, ih]

lemma tab_getD_le (n i : ℕ) (hi : i ≤ n) : (tab n).getD i 0 = a i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hi' : i ≤ n := Nat.lt_succ_iff.mp hlt
      simp only [tab, getD_eq_getElem?_zero]
      have hlen : i < (tab n).length := by rw [tab_length]; omega
      rw [List.getElem?_append_left hlen, ← getD_eq_getElem?_zero]
      exact ih hi'

lemma a_succ (n : ℕ) : a (n + 1) = next (tab n) := by
  have hlen : (tab n).length = n + 1 := tab_length n
  show (tab n ++ [next (tab n)]).getD (n + 1) 0 = next (tab n)
  rw [getD_eq_getElem?_zero, ← hlen, List.getElem?_append_right (le_refl _), Nat.sub_self]
  simp

def eGo : List ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | x :: as, p :: ps, i, r, s1, s2 =>
      eGo as ps (i + 1) (r - 1) (s1 + i * (x * p)) (s2 + r * (x * p))
  | _, _, _, _, s1, s2 => (s1, s2)

def eStep (as ps : List ℕ) (M j : ℕ) : ℕ :=
  match eGo as ps 1 (j - 1) 0 0 with
  | (s1, s2) => (M * s1 - s2) / j

def ePow (as : List ℕ) (M : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | j + 1 => let ps := ePow as M j; eStep as ps M (j + 1) :: ps

def eCoeff (as : List ℕ) (M k : ℕ) : ℕ := (ePow as M k).headD 0

def eNext (as : List ℕ) (n : ℕ) : ℕ :=
  (List.range n).foldl (fun acc k => acc + eCoeff as (k * (n - k)) k) 0

def aL : List ℕ := [1, 1, 2, 8, 55, 525, 6202, 85842, 1350421, 23687392, 457238998, 9620344475, 219011293036,
  5363006495793, 140567134618434, 3927060955253388, 116510112059820553, 3658928109471912657,
  121273249515650581850, 4231012832296844451474, 155003839703746214942229,
  5949765253601511005012122, 238800946316951756479201089, 10003243049307298353004753008,
  436582603615830437569193361198, 19820795565118640459155772635573,
  934680618138208525026421782984420, 45718980989559710427306254506712332,
  2316676686770015932467292143617189736, 121465015200340237296765326423028031205,
  6582162998283487031169390016216371993404, 368267025967334820640193501772078151622857,
  21252333749538499649548884959511682017010028, 1263857464664732471771795947485147209826391835,
  77385298297482275855450674870052810517770507932,
  4874500816881798527891080757374974810649433112356,
  315627684686686620963314800272023427298819937845107,
  20992936101128626688804861839721705960072810692796121,
  1433246564836701661973500648168692639389616782586092554,
  100376045511524680267413655245662910199813631397700763264,
  7206538759741063273375569845734291779976649419416504276993,
  530090549088111544737626481955214033313227430229026885656591,
  39925610792998057664859988938098050089032066875187523568721987,
  3077472335964900132154212458794390584142857892769258423015421388,
  242633852927867168501026549522505499435949976997748156238407929261,
  19557205776708533748109027001410503102838966266066350753156654882165,
  1610843070730313480123575962072713690948891926148890801614611291360026,
  135516524014426796171936021010668122749545537179963239958586265892978863,
  11639481482955157601177375760182249462196943823787135572717067974002762535,
  1020222362095577023946025648203278787036161258076564942943272474014383705453,
  91222206518971965541451362565053169756364828832157382271946817775420807813497,
  8317299895654684896311090077894364143167658978272702910044732310684759094715038,
  772997620241697761757334863408864342891650290854814961077211502049315324207069740,
  73203523230995455738985688413817192891803333887334649998994847122310153394821139555,
  7061445322952908554082661076159196414075109647870268197520793307510337660339818898688,
  693614545241682505380143065698795263052657401199104829387442438044289244761876397688456,
  69353132018394910779346777336426158021464969571277208022708679927514204552865476247635553,
  7056712962101123240632248768142900347513365683292134027649873207172188321684306819978852498,
  730461150857921374901463547342017000070866224281988898442091618732660695583368361396762054569,
  76899636602928667540264973429740230547382554764840338561122971296275626978098368355196986679719,
  8231184013386844694638804659906140973628274012718146659813582535086614937468619771495818136146616]

lemma chk_1 : ∀ n ∈ Finset.Icc 1 40, eNext aL.tail n = aL.getD n 0 := by decide +kernel
lemma chk_41 : ∀ n ∈ Finset.Icc 41 48, eNext aL.tail n = aL.getD n 0 := by decide +kernel
lemma chk_49 : ∀ n ∈ Finset.Icc 49 53, eNext aL.tail n = aL.getD n 0 := by decide +kernel
lemma chk_54 : ∀ n ∈ Finset.Icc 54 57, eNext aL.tail n = aL.getD n 0 := by decide +kernel
lemma chk_58 : ∀ n ∈ Finset.Icc 58 60, eNext aL.tail n = aL.getD n 0 := by decide +kernel

lemma chk (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 60) : eNext aL.tail n = aL.getD n 0 := by
  rcases le_or_gt n 40 with h | h
  · exact chk_1 n (Finset.mem_Icc.mpr ⟨h1, h⟩)
  rcases le_or_gt n 48 with h' | h'
  · exact chk_41 n (Finset.mem_Icc.mpr ⟨h, h'⟩)
  rcases le_or_gt n 53 with h | h
  · exact chk_49 n (Finset.mem_Icc.mpr ⟨h', h⟩)
  rcases le_or_gt n 57 with h' | h'
  · exact chk_54 n (Finset.mem_Icc.mpr ⟨h, h'⟩)
  · exact chk_58 n (Finset.mem_Icc.mpr ⟨h', h2⟩)

lemma eGo_spec : ∀ (as ps : List ℕ) (i r s1 s2 : ℕ), eGo as ps i r s1 s2 =
    (s1 + ∑ t ∈ Finset.range ps.length, (i + t) * (as.getD t 0 * ps.getD t 0),
     s2 + ∑ t ∈ Finset.range ps.length, (r - t) * (as.getD t 0 * ps.getD t 0)) := by
  intro as
  induction as with
  | nil => intro ps i r s1 s2; simp [eGo]
  | cons x as ih =>
    intro ps i r s1 s2
    cases ps with
    | nil => simp [eGo]
    | cons p ps =>
      rw [eGo, ih, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero, Nat.sub_zero]
      have e1 : ∀ t, i + 1 + t = i + (t + 1) := fun t => by omega
      have e2 : ∀ t, r - 1 - t = r - (t + 1) := fun t => by omega
      simp only [e1, e2]
      congr 1 <;> ring

lemma pow_rec (P : Polynomial ℕ) (h0 : P.coeff 0 = 1) (M j : ℕ) :
    (j + 1) * (P ^ M).coeff (j + 1) +
      ∑ t ∈ Finset.range (j + 1), (j - t) * (P.coeff (t + 1) * (P ^ M).coeff (j - t)) =
    M * ∑ t ∈ Finset.range (j + 1), (1 + t) * (P.coeff (t + 1) * (P ^ M).coeff (j - t)) := by
  have hd : P * Polynomial.derivative (P ^ M) =
      (M : Polynomial ℕ) * (Polynomial.derivative P * P ^ M) := by
    rcases M with _ | M
    · simp
    · rw [Polynomial.derivative_pow, Nat.add_sub_cancel, pow_succ]
      simp only [Polynomial.C_eq_natCast]
      ring
  have hc := congrArg (fun q => Polynomial.coeff q j) hd
  simp only [Polynomial.coeff_natCast_mul] at hc
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => P.coeff a * (Polynomial.derivative (P ^ M)).coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (Polynomial.derivative P).coeff a * (P ^ M).coeff b)] at hc
  simp only [Polynomial.coeff_derivative, Nat.succ_eq_add_one] at hc
  rw [Finset.sum_range_succ' _ j, h0] at hc
  rw [Finset.sum_range_succ (fun t => (j - t) * (P.coeff (t + 1) * (P ^ M).coeff (j - t))) j]
  simp only [Nat.sub_self, zero_mul, add_zero, Nat.sub_zero, one_mul] at hc ⊢
  have e1 : ∑ t ∈ Finset.range j, (j - t) * (P.coeff (t + 1) * (P ^ M).coeff (j - t)) =
      ∑ k ∈ Finset.range j, P.coeff (k + 1) * ((P ^ M).coeff (j - (k + 1) + 1) * (((j - (k + 1) : ℕ) : ℕ) + 1)) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [show j - (t + 1) + 1 = j - t by omega]
    ring
  have e2 : ∑ t ∈ Finset.range (j + 1), (1 + t) * (P.coeff (t + 1) * (P ^ M).coeff (j - t)) =
      ∑ k ∈ Finset.range (j + 1), P.coeff (k + 1) * (k + 1) * (P ^ M).coeff (j - k) := by
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [e1, e2]
  push_cast at hc
  rw [← hc]
  ring

lemma ePow_spec (P : Polynomial ℕ) (h0 : P.coeff 0 = 1) (as : List ℕ) (M : ℕ) :
    ∀ k : ℕ, (∀ t < k, as.getD t 0 = P.coeff (t + 1)) →
      (ePow as M k).length = k + 1 ∧ ∀ t ≤ k, (ePow as M k).getD t 0 = (P ^ M).coeff (k - t) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    have : (P ^ M).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, h0, one_pow]
    simp [ePow, this]
  | succ j ih =>
    intro h
    obtain ⟨hl, hc⟩ := ih (fun t ht => h t (by omega))
    have hstep : eStep as (ePow as M j) M (j + 1) = (P ^ M).coeff (j + 1) := by
      unfold eStep
      rw [eGo_spec, hl]
      simp only [Nat.add_sub_cancel, zero_add]
      have hr := pow_rec P h0 M j
      have e : ∀ (f : ℕ → ℕ), ∑ t ∈ Finset.range (j + 1), f t * (as.getD t 0 * (ePow as M j).getD t 0) =
          ∑ t ∈ Finset.range (j + 1), f t * (P.coeff (t + 1) * (P ^ M).coeff (j - t)) := by
        intro f
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_range] at ht
        rw [h t ht, hc t (by omega)]
      rw [e (fun t => 1 + t), e (fun t => j - t), ← hr, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel_left _ (by omega)
    refine ⟨by simp [ePow, hl], fun t ht => ?_⟩
    rcases t with _ | t
    · simpa [ePow] using hstep
    · have := hc t (by omega)
      rw [show j + 1 - (t + 1) = j - t by omega, ← this]
      simp [ePow]

lemma eCoeff_spec (P : Polynomial ℕ) (h0 : P.coeff 0 = 1) (as : List ℕ) (M k : ℕ)
    (h : ∀ t < k, as.getD t 0 = P.coeff (t + 1)) : eCoeff as M k = (P ^ M).coeff k := by
  obtain ⟨hl, hc⟩ := ePow_spec P h0 as M k h
  have := hc 0 (by omega)
  rw [Nat.sub_zero] at this
  rw [← this]
  unfold eCoeff
  rcases hq : ePow as M k with _ | ⟨x, l⟩
  · rfl
  · rfl

lemma a_eq_aL (n : ℕ) (hn : n ≤ 60) : a n = aL.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | m
    · rfl
    · rw [a_succ, ← chk (m + 1) (by omega) hn]
      unfold next eNext
      rw [foldl_add_range, zero_add, tab_length]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      symm
      apply eCoeff_spec
      · rw [poly_coeff_eq, tab_getD_le m 0 (by omega)]; rfl
      · intro t ht
        rw [poly_coeff_eq, tab_getD_le m (t + 1) (by omega), ih (t + 1) (by omega) (by omega)]
        rfl

lemma a_0 : a 0 = 1 := a_eq_aL 0 (by omega)
lemma a_1 : a 1 = 1 := a_eq_aL 1 (by omega)
lemma a_2 : a 2 = 2 := a_eq_aL 2 (by omega)
lemma a_3 : a 3 = 8 := a_eq_aL 3 (by omega)
lemma a_4 : a 4 = 55 := a_eq_aL 4 (by omega)

lemma up_chk : ∀ i ∈ Finset.Icc 4 60,
    10 ^ 35 * (aL.getD i 0) ^ 35 * 56715 ^ (35 * i) ≤
      (i.factorial) ^ 35 * i ^ 24 * 100000 ^ (35 * i) := by decide +kernel

lemma lo_chk : ∀ i ∈ Finset.Icc 4 60,
    80 ^ 10 * (i.factorial) ^ 10 * i ^ 7 * 100000 ^ (10 * i) ≤
      1000 ^ 10 * (aL.getD i 0) ^ 10 * 56714 ^ (10 * i) := by decide +kernel

lemma b_base {W : ℝ} (hW : W * Real.exp W = 1) {i : ℕ} (hi4 : 4 ≤ i) (hi60 : i ≤ 60) :
    (80 / 1000 : ℝ) ≤ b W i ∧ b W i ≤ 1 / 10 := by
  obtain ⟨hWlo, hWhi⟩ := W_bounds hW
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  have hWpos := W_pos hW
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have hi0 : (0 : ℝ) < i := by linarith
  have hmem : i ∈ Finset.Icc 4 60 := Finset.mem_Icc.mpr ⟨hi4, hi60⟩
  have hf : (0 : ℝ) < i.factorial := by positivity
  have ha0 : (0 : ℝ) ≤ a i := by positivity
  unfold b
  rw [if_neg (by omega)]
  have hg := g_pos hWpos (by omega : 1 ≤ i)
  constructor
  · rw [le_div_iff₀ hg]
    have hnat := lo_chk i hmem
    rw [← a_eq_aL i hi60] at hnat
    have hR : (80 : ℝ) ^ 10 * (i.factorial) ^ 10 * i ^ 7 * 100000 ^ (10 * i) ≤
      1000 ^ 10 * (a i) ^ 10 * 56714 ^ (10 * i) := by exact_mod_cast hnat
    have hG : g W i ≤ (i.factorial : ℝ) * (i : ℝ) ^ (7 / 10 : ℝ) / (56714 / 100000 : ℝ) ^ i := by
      unfold g
      have h1 : (i : ℝ) ^ alpha W ≤ (i : ℝ) ^ (7 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
      have h2 : (56714 / 100000 : ℝ) ^ i ≤ W ^ i := pow_le_pow_left₀ (by norm_num) hWlo.le _
      gcongr
    refine (mul_le_mul_of_nonneg_left hG (by norm_num)).trans ?_
    apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) ha0
    have hp : ((i : ℝ) ^ (7 / 10 : ℝ)) ^ 10 = (i : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hi0.le]
      norm_num
    rw [mul_div_assoc', div_pow, mul_pow, mul_pow, hp, ← pow_mul, div_pow (56714 : ℝ), mul_comm i 10,
      div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [show (80 / 1000 : ℝ) = 80 * (1000)⁻¹ by norm_num, mul_pow]
    have hk : (0 : ℝ) < 1000 ^ 10 := by positivity
    have e1 : (80 : ℝ) ^ 10 * (1000)⁻¹ ^ 10 * ((i.factorial : ℝ) ^ 10 * (i : ℝ) ^ 7) * 100000 ^ (10 * i) =
      ((80 : ℝ) ^ 10 * (i.factorial) ^ 10 * i ^ 7 * 100000 ^ (10 * i)) * (1000)⁻¹ ^ 10 := by ring
    have e2 : (a i : ℝ) ^ 10 * 56714 ^ (10 * i) =
      (1000 ^ 10 * (a i) ^ 10 * 56714 ^ (10 * i)) * (1000)⁻¹ ^ 10 := by
      rw [inv_pow]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hR (by positivity)
  · rw [div_le_iff₀ hg]
    have hnat := up_chk i hmem
    rw [← a_eq_aL i hi60] at hnat
    have hR : (10 : ℝ) ^ 35 * (a i) ^ 35 * 56715 ^ (35 * i) ≤
      (i.factorial) ^ 35 * i ^ 24 * 100000 ^ (35 * i) := by exact_mod_cast hnat
    have hG : (i.factorial : ℝ) * (i : ℝ) ^ (24 / 35 : ℝ) / (56715 / 100000 : ℝ) ^ i ≤ g W i := by
      unfold g
      have h1 : (i : ℝ) ^ (24 / 35 : ℝ) ≤ (i : ℝ) ^ alpha W :=
        Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
      have h2 : W ^ i ≤ (56715 / 100000 : ℝ) ^ i := pow_le_pow_left₀ hWpos.le hWhi.le _
      have h3 : 0 < W ^ i := by positivity
      gcongr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hG (by norm_num))
    apply le_of_pow_le_pow_left₀ (n := 35) (by norm_num) (by positivity)
    have hp : ((i : ℝ) ^ (24 / 35 : ℝ)) ^ 35 = (i : ℝ) ^ 24 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hi0.le]
      norm_num
    rw [mul_div_assoc', div_pow, mul_pow, mul_pow, hp, ← pow_mul, div_pow (56715 : ℝ), mul_comm i 35,
      div_div_eq_mul_div, le_div_iff₀ (by positivity)]
    have e1 : (1 / 10 : ℝ) ^ 35 * ((i.factorial : ℝ) ^ 35 * (i : ℝ) ^ 24) * 100000 ^ (35 * i) =
      ((i.factorial : ℝ) ^ 35 * i ^ 24 * 100000 ^ (35 * i)) * (10)⁻¹ ^ 35 := by
      rw [one_div]; ring
    have e2 : (a i : ℝ) ^ 35 * 56715 ^ (35 * i) =
      (10 ^ 35 * (a i) ^ 35 * 56715 ^ (35 * i)) * (10)⁻¹ ^ 35 := by
      rw [inv_pow]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hR (by positivity)

noncomputable def P3 : Polynomial ℕ :=
  1 + Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 8 * Polynomial.X ^ 3

noncomputable def T3 : Polynomial ℕ :=
  1 + Polynomial.C 2 * Polynomial.X + Polynomial.C 8 * Polynomial.X ^ 2

noncomputable def R_poly (n : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.Ico 4 n, Polynomial.C (a i) * Polynomial.X ^ i

lemma P3_eq_one_add_X_mul_T3 : P3 = 1 + Polynomial.X * T3 := by
  unfold P3 T3
  ring

lemma P3_coeff_0 : P3.coeff 0 = 1 := by
  unfold P3; simp [Polynomial.coeff_one, Polynomial.coeff_X]
lemma P3_coeff_1 : P3.coeff 1 = 1 := by
  unfold P3; simp [Polynomial.coeff_one, Polynomial.coeff_X]
lemma P3_coeff_2 : P3.coeff 2 = 2 := by
  unfold P3; simp [Polynomial.coeff_one, Polynomial.coeff_X]
lemma P3_coeff_3 : P3.coeff 3 = 8 := by
  unfold P3; simp [Polynomial.coeff_one, Polynomial.coeff_X]
lemma P3_coeff_ge_4 {i : ℕ} (hi : 4 ≤ i) : P3.coeff i = 0 := by
  unfold P3
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_C_mul_X_pow]
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  have h2 : i ≠ 2 := by omega
  have h3 : i ≠ 3 := by omega
  simp [h0, h1, h2, h3, Polynomial.coeff_one, Polynomial.coeff_X, Ne.symm h0, Ne.symm h1]

lemma R_poly_coeff (n i : ℕ) :
    (R_poly n).coeff i = if 4 ≤ i ∧ i < n then a i else 0 := by
  unfold R_poly
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hnot; exact absurd (Finset.mem_Ico.mpr h) hnot
  · rw [Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hji : i ≠ j := fun heq => h (heq ▸ hj)
    simp [hji]

lemma poly_tab_eq_P3_add_R {n : ℕ} (hn : 4 ≤ n) :
    poly (tab (n - 1)) = P3 + R_poly n := by
  ext i
  rw [poly_coeff_eq, Polynomial.coeff_add, R_poly_coeff]
  by_cases hi : i < n
  · have hle : i ≤ n - 1 := by omega
    rw [tab_getD_le (n - 1) i hle]
    rcases lt_or_ge i 4 with hi4 | hi4
    · have : ¬ (4 ≤ i ∧ i < n) := by omega
      rw [if_neg this, add_zero]
      interval_cases i
      · simp [a_0, P3_coeff_0]
      · simp [a_1, P3_coeff_1]
      · simp [a_2, P3_coeff_2]
      · simp [a_3, P3_coeff_3]
    · rw [P3_coeff_ge_4 hi4, zero_add, if_pos ⟨hi4, hi⟩]
  · have hge : n ≤ i := Nat.not_lt.mp hi
    have hlen : (tab (n - 1)).length ≤ i := by rw [tab_length]; omega
    rw [getD_eq_getElem?_zero, List.getElem?_eq_none hlen, Option.getD_none]
    rw [P3_coeff_ge_4 (by omega), zero_add, if_neg (by omega)]

lemma X_pow_four_dvd_R_poly (n : ℕ) : Polynomial.X ^ 4 ∣ R_poly n := by
  unfold R_poly
  apply Finset.dvd_sum
  intro i hi
  rw [Finset.mem_Ico] at hi
  exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X hi.1) _

lemma R_poly_pow_coeff_eq_zero {n s m : ℕ} (hm : m < 4 * s) :
    ((R_poly n) ^ s).coeff m = 0 := by
  have hdvd : Polynomial.X ^ (4 * s) ∣ (R_poly n) ^ s := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (X_pow_four_dvd_R_poly n) s
  rcases hdvd with ⟨Q, hQ⟩
  rw [hQ, mul_comm, Polynomial.coeff_mul_X_pow']
  simp [Nat.not_le.mpr hm]

lemma a_n_eq_sum_P3_add_R {n : ℕ} (hn : 4 ≤ n) :
    (a n : ℝ) = ∑ k ∈ Finset.range n, (((P3 + R_poly n) ^ (k * (n - k))).coeff k : ℝ) := by
  have hn1 : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn1, a_succ]
  unfold next
  rw [tab_length, ← hn1, poly_tab_eq_P3_add_R hn]
  push_cast
  rfl

lemma g_nonneg {W : ℝ} (hWpos : 0 < W) (n : ℕ) : 0 ≤ g W n := by
  unfold g; positivity

noncomputable def Op (W : ℝ) (P : Polynomial ℕ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m - 3), (P.coeff i : ℝ) * g W (m - i)

lemma Op_nonneg {W : ℝ} (hWpos : 0 < W) (P : Polynomial ℕ) (m : ℕ) : 0 ≤ Op W P m :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (g_nonneg hWpos _)

lemma Op_small {W : ℝ} (P : Polynomial ℕ) {m : ℕ} (hm : m ≤ 3) : Op W P m = 0 := by
  unfold Op; rw [show m - 3 = 0 by omega]; simp

lemma sum_tri (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range N, ∑ a ∈ Finset.range (i + 1), f a (i - a) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range (N - a), f a b := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' (fun x => ⟨x.2, x.1 - x.2⟩) (fun x => ⟨x.1 + x.2, x.1⟩)
  · rintro ⟨i, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
  · rintro ⟨i, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
  · rintro ⟨i, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · rintro ⟨i, a⟩ h
    simp
  · rintro ⟨i, a⟩ h
    rfl

lemma Op_mul_eq {W : ℝ} (P Q : Polynomial ℕ) (m : ℕ) :
    Op W (P * Q) m = ∑ i ∈ Finset.range (m - 3), (P.coeff i : ℝ) * Op W Q (m - i) := by
  unfold Op
  have h1 : ∀ i ∈ Finset.range (m - 3), ((P * Q).coeff i : ℝ) * g W (m - i) =
      ∑ u ∈ Finset.range (i + 1), (fun u v => (P.coeff u : ℝ) * ((Q.coeff v : ℝ) * g W (m - u - v))) u (i - u) := by
    intro i _
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => P.coeff u * Q.coeff v)]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mem_range] at hu
    rw [show m - u - (i - u) = m - i by omega]
    ring
  rw [Finset.sum_congr rfl h1,
    sum_tri (m - 3) (fun u v => (P.coeff u : ℝ) * ((Q.coeff v : ℝ) * g W (m - u - v)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum, show m - 3 - u = m - u - 3 by omega]

lemma Op_mono {W : ℝ} (hWpos : 0 < W) {P Q : Polynomial ℕ} (h : ∀ i, P.coeff i ≤ Q.coeff i) (m : ℕ) :
    Op W P m ≤ Op W Q m :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (g_nonneg hWpos _)

lemma Op_natMul {W : ℝ} (c : ℕ) (P : Polynomial ℕ) (m : ℕ) :
    Op W ((c : Polynomial ℕ) * P) m = c * Op W P m := by
  unfold Op
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coeff_natCast_mul]; push_cast; ring

lemma Op_sum {W : ℝ} (s : Finset ℕ) (f : ℕ → Polynomial ℕ) (m : ℕ) :
    Op W (∑ t ∈ s, f t) m = ∑ t ∈ s, Op W (f t) m := by
  unfold Op
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.finset_sum_coeff]; push_cast; rw [Finset.sum_mul]

lemma Op_X_pow {W : ℝ} (s : ℕ) (P : Polynomial ℕ) (m : ℕ) :
    Op W (Polynomial.X ^ s * P) m = Op W P (m - s) := by
  rw [Op_mul_eq]
  by_cases h : s < m - 3
  · rw [Finset.sum_eq_single s]
    · simp [Polynomial.coeff_X_pow]
    · intro i _ hi; simp [Polynomial.coeff_X_pow, hi]
    · intro hn; exact absurd (Finset.mem_range.mpr h) hn
  · rw [Op_small P (by omega : m - s ≤ 3)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp [Polynomial.coeff_X_pow, show i ≠ s by omega]

lemma Op_one_le {W : ℝ} (hWpos : 0 < W) (m : ℕ) : Op W 1 m ≤ 1 * g W m := by
  rcases le_or_gt m 3 with h | h
  · rw [Op_small _ h, one_mul]; exact g_nonneg hWpos m
  · unfold Op
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [Polynomial.coeff_one, hi]
    · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn

lemma Op_mul_le {W : ℝ} {P Q : Polynomial ℕ} {c d : ℝ}
    (hd : 0 ≤ d) (hP : ∀ m, Op W P m ≤ c * g W m) (hQ : ∀ m, Op W Q m ≤ d * g W m) (m : ℕ) :
    Op W (P * Q) m ≤ c * d * g W m := by
  rw [Op_mul_eq]
  calc ∑ i ∈ Finset.range (m - 3), (P.coeff i : ℝ) * Op W Q (m - i)
      ≤ ∑ i ∈ Finset.range (m - 3), d * ((P.coeff i : ℝ) * g W (m - i)) := by
        apply Finset.sum_le_sum
        intro i _
        have := mul_le_mul_of_nonneg_left (hQ (m - i)) (Nat.cast_nonneg (α := ℝ) (P.coeff i))
        linarith
    _ = d * Op W P m := by rw [← Finset.mul_sum]; rfl
    _ ≤ d * (c * g W m) := mul_le_mul_of_nonneg_left (hP m) hd
    _ = c * d * g W m := by ring

lemma Op_pow_le {W : ℝ} (hWpos : 0 < W) {P : Polynomial ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hP : ∀ m, Op W P m ≤ c * g W m) (e : ℕ) : ∀ m, Op W (P ^ e) m ≤ c ^ e * g W m := by
  induction e with
  | zero => intro m; simpa using Op_one_le hWpos m
  | succ e ih =>
    intro m
    rw [pow_succ, pow_succ]
    exact Op_mul_le hc ih hP m

noncomputable def Psi (W : ℝ) (e : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (m - 3), (e.choose t : ℝ) * c ^ t * g W (m - t)

lemma Op_KF {W : ℝ} (hWpos : 0 < W) {K T : Polynomial ℕ} {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hK : ∀ m, Op W K m ≤ κ * g W m) (hT : ∀ m, Op W T m ≤ c * g W m) (e m : ℕ) :
    Op W (K * (1 + Polynomial.X * T) ^ e) m ≤ κ * Psi W e c m := by
  have hexp : K * (1 + Polynomial.X * T) ^ e =
      ∑ t ∈ Finset.range (e + 1), ((e.choose t : ℕ) : Polynomial ℕ) * (Polynomial.X ^ t * (K * T ^ t)) := by
    rw [add_comm, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [one_pow, mul_pow]; ring
  rw [hexp, Op_sum]
  simp_rw [Op_natMul, Op_X_pow]
  have hG : ∀ t, 0 ≤ (e.choose t : ℝ) * c ^ t * g W (m - t) := fun t =>
    mul_nonneg (by positivity) (g_nonneg hWpos _)
  have hF : ∀ t, (e.choose t : ℝ) * Op W (K * T ^ t) (m - t) ≤
      if t < m - 3 then κ * ((e.choose t : ℝ) * c ^ t * g W (m - t)) else 0 := by
    intro t
    split_ifs with h
    · have h1 := Op_mul_le (pow_nonneg hc t) hK (Op_pow_le hWpos hc hT t) (m - t)
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (e.choose t))
      linarith
    · rw [Op_small _ (by omega : m - t ≤ 3), mul_zero]
  refine (Finset.sum_le_sum fun t _ => hF t).trans ?_
  rw [← Finset.sum_filter]
  unfold Psi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro t ht
    rw [Finset.mem_filter] at ht
    exact Finset.mem_range.mpr ht.2
  · intro t _ _
    exact mul_nonneg hκ (hG t)

noncomputable def SS (z : ℝ) : ℝ :=
  1 + z + 51 / 100 * z ^ 2 + 177 / 1000 * z ^ 3 + 135 / 1000 * z ^ 4

lemma v_sum {y z : ℝ} {m : ℕ} (hm : 55 ≤ m) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hz3 : z ≤ 3)
    (hy : y ≤ z * m) :
    ∑ t ∈ Finset.range (m - 3), y ^ t / (t.factorial : ℝ) * ((m - t).factorial : ℝ) ≤
      SS z * (m.factorial : ℝ) := by
  have hmR : (55 : ℝ) ≤ m := by exact_mod_cast hm
  have hmf : (0 : ℝ) < m.factorial := by positivity
  set v : ℕ → ℝ := fun t => y ^ t / (t.factorial : ℝ) * ((m - t).factorial : ℝ) with hv
  have hv0 : ∀ t, 0 ≤ v t := fun t => by simp only [hv]; positivity
  have hrec : ∀ t, t < m → v (t + 1) * ((t + 1 : ℝ) * (m - t)) = v t * y := by
    intro t ht
    simp only [hv]
    have h1 : m - t = (m - (t + 1)) + 1 := by omega
    have h2 : ((m - (t + 1) : ℕ) : ℝ) + 1 = (m : ℝ) - t := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, Nat.factorial_succ (m - (t + 1)), Nat.factorial_succ t]
    push_cast
    rw [h2, pow_succ]
    have : (t.factorial : ℝ) ≠ 0 := by positivity
    have : (t + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hstep : ∀ t (q B : ℝ), t < m → 0 ≤ q → v t ≤ B → z * m ≤ q * ((t + 1 : ℝ) * (m - t)) →
      v (t + 1) ≤ q * B := by
    intro t q B ht hq hB hzq
    have hpos : 0 < (t + 1 : ℝ) * ((m : ℝ) - t) := by
      have : (t : ℝ) < m := by exact_mod_cast ht
      exact mul_pos (by positivity) (by linarith)
    have h1 := hrec t ht
    have h2 : v t * y ≤ B * (q * ((t + 1 : ℝ) * (m - t))) :=
      mul_le_mul hB (hy.trans hzq) hy0 ((hv0 t).trans hB)
    rw [← h1] at h2
    have h3 : v (t + 1) * ((t + 1 : ℝ) * (m - t)) ≤ (q * B) * ((t + 1 : ℝ) * (m - t)) := by linarith
    exact le_of_mul_le_mul_right h3 hpos
  have h0 : v 0 = m.factorial := by simp [hv]
  have h1 : v 1 ≤ z * m.factorial := hstep 0 z _ (by omega) hz0 h0.le (by push_cast; nlinarith)
  have h2 : v 2 ≤ (51 / 100 * z) * (z * m.factorial) :=
    hstep 1 _ _ (by omega) (by positivity) h1 (by push_cast; nlinarith)
  have h3 : v 3 ≤ (347 / 1000 * z) * ((51 / 100 * z) * (z * m.factorial)) :=
    hstep 2 _ _ (by omega) (by positivity) h2 (by push_cast; nlinarith)
  have h4 : v 4 ≤ (265 / 1000 * z) * ((347 / 1000 * z) * ((51 / 100 * z) * (z * m.factorial))) :=
    hstep 3 _ _ (by omega) (by positivity) h3 (by push_cast; nlinarith)
  set B4 := (265 / 1000 * z) * ((347 / 1000 * z) * ((51 / 100 * z) * (z * (m.factorial : ℝ)))) with hB4
  have hB40 : 0 ≤ B4 := by positivity
  have h5 : ∀ s, s + 4 < m - 3 → v (s + 4) ≤ (13 / 20) ^ s * B4 := by
    intro s
    induction s with
    | zero => intro _; simpa using h4
    | succ s ih =>
      intro hs
      have hs' : (s : ℝ) + 9 ≤ m := by exact_mod_cast (by omega : s + 9 ≤ m)
      have h := hstep (s + 4) (13 / 20) _ (by omega) (by norm_num) (ih (by omega)) (by
        push_cast
        have hs0 : (0 : ℝ) ≤ s := by positivity
        have h6 : 5 * ((m : ℝ) - 4) ≤ ((s : ℝ) + 4 + 1) * (m - (s + 4)) := by nlinarith
        nlinarith)
      rw [pow_succ']
      have e : s + 4 + 1 = s + 1 + 4 := by omega
      rw [e] at h
      linarith
  have hsum : ∀ K, K + 4 ≤ m - 3 → ∑ t ∈ Finset.range (K + 4), v t ≤
      v 0 + v 1 + v 2 + v 3 + (∑ s ∈ Finset.range K, (13 / 20 : ℝ) ^ s) * B4 := by
    intro K
    induction K with
    | zero => intro _; simp [Finset.sum_range_succ]
    | succ K ih =>
      intro hK
      rw [show K + 1 + 4 = (K + 4) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ _ K, add_mul]
      have := ih (by omega)
      have := h5 K (by omega)
      linarith
  have hgeom : ∑ s ∈ Finset.range (m - 7), (13 / 20 : ℝ) ^ s ≤ 20 / 7 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (13 / 20) ^ (m - 7) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have hfin := hsum (m - 7) (by omega)
  rw [show m - 7 + 4 = m - 3 by omega] at hfin
  have h6 := mul_le_mul_of_nonneg_right hgeom hB40
  have hz4 : 0 ≤ z ^ 4 * (m.factorial : ℝ) := by positivity
  have hz33 : 0 ≤ z ^ 3 * (m.factorial : ℝ) := by positivity
  have e4 : B4 = (265 / 1000 * (347 / 1000) * (51 / 100)) * (z ^ 4 * m.factorial) := by rw [hB4]; ring
  have e3 : (347 / 1000 * z) * ((51 / 100 * z) * (z * (m.factorial : ℝ))) =
    (347 / 1000 * (51 / 100)) * (z ^ 3 * m.factorial) := by ring
  have e2 : (51 / 100 * z) * (z * (m.factorial : ℝ)) = 51 / 100 * (z ^ 2 * m.factorial) := by ring
  rw [e3] at h3
  rw [e2] at h2
  rw [e4] at h6 hfin
  have eS : SS z * (m.factorial : ℝ) = m.factorial + z * m.factorial + 51 / 100 * (z ^ 2 * m.factorial) +
      177 / 1000 * (z ^ 3 * m.factorial) + 135 / 1000 * (z ^ 4 * m.factorial) := by unfold SS; ring
  rw [eS]
  rw [h0] at hfin
  linarith

lemma g_le_ratio {W : ℝ} (hW : W * Real.exp W = 1) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    g W m ≤ (m.factorial : ℝ) / (n.factorial : ℝ) * W ^ (n - m) * g W n := by
  have h := g_ratio_le_of_le hW hm hmn
  rwa [div_le_iff₀ (g_pos (W_pos hW) (by omega))] at h

lemma Psi_term_le {W : ℝ} (hW : W * Real.exp W = 1) {m n e t : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (ht : t < m - 3) (hmn : m ≤ n) :
    (e.choose t : ℝ) * c ^ t * g W (m - t) ≤
      ((e * c * W) ^ t / (t.factorial : ℝ) * ((m - t).factorial : ℝ)) *
        (W ^ (n - m) / (n.factorial : ℝ) * g W n) := by
  have hWpos := W_pos hW
  have h1 := g_le_ratio hW (by omega : 1 ≤ m - t) (by omega : m - t ≤ n)
  have h2 : (e.choose t : ℝ) ≤ (e : ℝ) ^ t / (t.factorial : ℝ) := Nat.choose_le_pow_div t e
  have hgn := g_nonneg hWpos n
  have hgm := g_nonneg hWpos (m - t)
  calc (e.choose t : ℝ) * c ^ t * g W (m - t)
      ≤ ((e : ℝ) ^ t / (t.factorial : ℝ)) * c ^ t *
        (((m - t).factorial : ℝ) / (n.factorial : ℝ) * W ^ (n - (m - t)) * g W n) := by gcongr
    _ = _ := by
      rw [show n - (m - t) = (n - m) + t by omega, pow_add, mul_pow, mul_pow]
      field_simp

lemma Psi_le {W : ℝ} (hW : W * Real.exp W = 1) {m n e : ℕ} {c z : ℝ} (hc : 0 ≤ c)
    (hm : 55 ≤ m) (hmn : m ≤ n) (hz0 : 0 ≤ z) (hz3 : z ≤ 3) (he : e * c * W ≤ z * m) :
    Psi W e c m ≤ SS z * ((m.factorial : ℝ) / (n.factorial : ℝ) * W ^ (n - m)) * g W n := by
  have hWpos := W_pos hW
  have hgn := g_nonneg hWpos n
  unfold Psi
  refine (Finset.sum_le_sum fun t ht => Psi_term_le hW hc (Finset.mem_range.mp ht) hmn).trans ?_
  rw [← Finset.sum_mul]
  have h := v_sum hm (by positivity : 0 ≤ (e : ℝ) * c * W) hz0 hz3 he
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  ring

lemma desc_exp : ∀ k t : ℕ, t ≤ k →
    (k : ℝ) ^ t * ((k - t).factorial : ℝ) ≤ Real.exp 1 ^ t * (k.factorial : ℝ) := by
  intro k
  induction k with
  | zero => intro t ht; obtain rfl : t = 0 := by omega
            simp
  | succ k ih =>
    intro t ht
    rcases t with _ | s
    · simp
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        obtain rfl : s = 0 := by omega
        have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        simpa using this
      · have hkR : (0 : ℝ) < k := by exact_mod_cast hk
        have h1 := ih s (by omega)
        have h2 : ((k + 1 : ℕ) : ℝ) ^ s ≤ Real.exp 1 * (k : ℝ) ^ s := by
          have h3 : ((k + 1 : ℕ) : ℝ) ≤ Real.exp (1 / k) * k := by
            have := Real.add_one_le_exp (1 / (k : ℝ))
            have h4 := mul_le_mul_of_nonneg_right this hkR.le
            have h5 : (1 / (k : ℝ) + 1) * k = k + 1 := by field_simp; ring
            push_cast; linarith
          calc ((k + 1 : ℕ) : ℝ) ^ s ≤ (Real.exp (1 / k) * k) ^ s := by gcongr
            _ = Real.exp (s * (1 / k)) * (k : ℝ) ^ s := by rw [mul_pow, ← Real.exp_nat_mul]
            _ ≤ Real.exp 1 * (k : ℝ) ^ s := by
              gcongr
              rw [mul_one_div, div_le_one hkR]
              exact_mod_cast (by omega : s ≤ k)
        rw [show k + 1 - (s + 1) = k - s by omega, Nat.factorial_succ]
        push_cast at h2 ⊢
        have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
        have hf : (0 : ℝ) ≤ ((k - s).factorial : ℝ) := by positivity
        calc ((k : ℝ) + 1) ^ (s + 1) * ((k - s).factorial : ℝ)
            = ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ s * ((k - s).factorial : ℝ)) := by ring
          _ ≤ ((k : ℝ) + 1) * ((Real.exp 1 * (k : ℝ) ^ s) * ((k - s).factorial : ℝ)) := by gcongr
          _ = ((k : ℝ) + 1) * Real.exp 1 * ((k : ℝ) ^ s * ((k - s).factorial : ℝ)) := by ring
          _ ≤ ((k : ℝ) + 1) * Real.exp 1 * (Real.exp 1 ^ s * (k.factorial : ℝ)) := by gcongr
          _ = _ := by ring

lemma Psi_crude {W : ℝ} (hW : W * Real.exp W = 1) {m n e d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hmn : m ≤ n) (he : e ≤ d * m) :
    Psi W e c m ≤ Real.exp (c * W * Real.exp 1) ^ d *
      ((m.factorial : ℝ) / (n.factorial : ℝ) * W ^ (n - m)) * g W n := by
  have hWpos := W_pos hW
  have hgn := g_nonneg hWpos n
  unfold Psi
  refine (Finset.sum_le_sum fun t ht => Psi_term_le hW hc (Finset.mem_range.mp ht) hmn).trans ?_
  rw [← Finset.sum_mul]
  have heR : (e : ℝ) ≤ d * m := by exact_mod_cast he
  have h : ∑ t ∈ Finset.range (m - 3), (e * c * W) ^ t / (t.factorial : ℝ) * ((m - t).factorial : ℝ) ≤
      Real.exp (c * W * Real.exp 1) ^ d * m.factorial := by
    have hterm : ∀ t ∈ Finset.range (m - 3), (e * c * W) ^ t / (t.factorial : ℝ) * ((m - t).factorial : ℝ) ≤
        ((d * (c * W * Real.exp 1)) ^ t / (t.factorial : ℝ)) * m.factorial := by
      intro t ht
      rw [Finset.mem_range] at ht
      have h1 := desc_exp m t (by omega)
      have hq : (0 : ℝ) ≤ (d * (c * W)) ^ t / (t.factorial : ℝ) := by positivity
      calc (e * c * W) ^ t / (t.factorial : ℝ) * ((m - t).factorial : ℝ)
          ≤ ((d * m) * c * W) ^ t / (t.factorial : ℝ) * ((m - t).factorial : ℝ) := by gcongr
        _ = ((d * (c * W)) ^ t / (t.factorial : ℝ)) * ((m : ℝ) ^ t * ((m - t).factorial : ℝ)) := by
            rw [show (d : ℝ) * m * c * W = (d * (c * W)) * m by ring, mul_pow (d * (c * W))]; ring
        _ ≤ ((d * (c * W)) ^ t / (t.factorial : ℝ)) * (Real.exp 1 ^ t * (m.factorial : ℝ)) := by gcongr
        _ = _ := by
            rw [show (d : ℝ) * (c * W * Real.exp 1) = (d * (c * W)) * Real.exp 1 by ring, mul_pow (d * (c * W))]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Real.exp_nat_mul]
    gcongr
    exact Real.sum_le_exp_of_nonneg (by positivity) _
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  ring

def PLe (P Q : Polynomial ℕ) : Prop := ∀ i, P.coeff i ≤ Q.coeff i

lemma PLe.refl (P : Polynomial ℕ) : PLe P P := fun _ => le_rfl
lemma PLe.trans {P Q R : Polynomial ℕ} (h : PLe P Q) (h' : PLe Q R) : PLe P R :=
  fun i => (h i).trans (h' i)
lemma PLe.add {P Q P' Q' : Polynomial ℕ} (h : PLe P Q) (h' : PLe P' Q') : PLe (P + P') (Q + Q') := by
  intro i; rw [Polynomial.coeff_add, Polynomial.coeff_add]; exact Nat.add_le_add (h i) (h' i)
lemma PLe.mul {P Q P' Q' : Polynomial ℕ} (h : PLe P Q) (h' : PLe P' Q') : PLe (P * P') (Q * Q') := by
  intro i; rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul (h x.1) (h' x.2)
lemma PLe.pow {P Q : Polynomial ℕ} (h : PLe P Q) (e : ℕ) : PLe (P ^ e) (Q ^ e) := by
  induction e with
  | zero => simpa using PLe.refl _
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul h
lemma PLe.self_add (P Q : Polynomial ℕ) : PLe P (P + Q) := by
  intro i; rw [Polynomial.coeff_add]; omega
lemma PLe.of_add {P Q R : Polynomial ℕ} (h : P + R = Q) : PLe P Q := h ▸ PLe.self_add P R

lemma pow1 (A B : Polynomial ℕ) (e : ℕ) :
    PLe ((A + B) ^ (e + 1)) (A ^ (e + 1) + ((e + 1 : ℕ) : Polynomial ℕ) * (B * (A + B) ^ e)) := by
  induction e with
  | zero => apply PLe.of_add (R := 0); push_cast; ring
  | succ e ih =>
    have h1 : PLe ((A + B) ^ (e + 2))
        ((A ^ (e + 1) + ((e + 1 : ℕ) : Polynomial ℕ) * (B * (A + B) ^ e)) * A + (A + B) ^ (e + 1) * B) := by
      rw [show (A + B) ^ (e + 2) = (A + B) ^ (e + 1) * A + (A + B) ^ (e + 1) * B by ring]
      exact (ih.mul (PLe.refl A)).add (PLe.refl _)
    refine h1.trans ?_
    apply PLe.of_add (R := ((e + 1 : ℕ) : Polynomial ℕ) * (B * (A + B) ^ e * B))
    push_cast; ring

lemma pow2 (A B : Polynomial ℕ) (e : ℕ) :
    PLe ((A + B) ^ (e + 2)) (A ^ (e + 2) + ((e + 2 : ℕ) : Polynomial ℕ) * (B * A ^ (e + 1)) +
      (((e + 2) ^ 2 : ℕ) : Polynomial ℕ) * (B ^ 2 * (A + B) ^ e)) := by
  induction e with
  | zero => apply PLe.of_add (R := 3 * B ^ 2); push_cast; ring
  | succ e ih =>
    have h1 : PLe ((A + B) ^ (e + 3)) ((A ^ (e + 2) + ((e + 2 : ℕ) : Polynomial ℕ) * (B * A ^ (e + 1)) +
      (((e + 2) ^ 2 : ℕ) : Polynomial ℕ) * (B ^ 2 * (A + B) ^ e)) * (A + B)) := by
      rw [pow_succ _ (e + 2)]
      exact ih.mul (PLe.refl _)
    refine h1.trans ?_
    have h2 : PLe (A ^ (e + 1)) ((A + B) ^ (e + 1)) := (PLe.self_add A B).pow _
    have h3 : PLe (((e + 2 : ℕ) : Polynomial ℕ) * B ^ 2 * A ^ (e + 1))
        (((e + 2 : ℕ) : Polynomial ℕ) * B ^ 2 * (A + B) ^ (e + 1)) := (PLe.refl _).mul h2
    have h4 := (PLe.refl (A ^ (e + 3) + ((e + 3 : ℕ) : Polynomial ℕ) * (B * A ^ (e + 2)) +
      (((e + 2) ^ 2 : ℕ) : Polynomial ℕ) * (B ^ 2 * (A + B) ^ (e + 1)))).add h3
    have h5 : (A ^ (e + 2) + ((e + 2 : ℕ) : Polynomial ℕ) * (B * A ^ (e + 1)) +
      (((e + 2) ^ 2 : ℕ) : Polynomial ℕ) * (B ^ 2 * (A + B) ^ e)) * (A + B) =
      A ^ (e + 3) + ((e + 3 : ℕ) : Polynomial ℕ) * (B * A ^ (e + 2)) +
      (((e + 2) ^ 2 : ℕ) : Polynomial ℕ) * (B ^ 2 * (A + B) ^ (e + 1)) +
      ((e + 2 : ℕ) : Polynomial ℕ) * B ^ 2 * A ^ (e + 1) := by push_cast; ring
    rw [h5]
    refine h4.trans ?_
    apply PLe.of_add (R := ((e + 3 : ℕ) : Polynomial ℕ) * (B ^ 2 * (A + B) ^ (e + 1)))
    push_cast; ring

lemma pow_low (A B : Polynomial ℕ) (e : ℕ) :
    PLe (A ^ (e + 1) + ((e + 1 : ℕ) : Polynomial ℕ) * (B * A ^ e)) ((A + B) ^ (e + 1)) := by
  induction e with
  | zero => apply PLe.of_add (R := 0); push_cast; ring
  | succ e ih =>
    refine PLe.trans ?_ (show PLe ((A ^ (e + 1) + ((e + 1 : ℕ) : Polynomial ℕ) * (B * A ^ e)) * (A + B)) _ from ?_)
    · apply PLe.of_add (R := ((e + 1 : ℕ) : Polynomial ℕ) * (B ^ 2 * A ^ e))
      push_cast; ring
    · rw [pow_succ (A + B) (e + 1)]
      exact ih.mul (PLe.refl _)

noncomputable def p_wt (W : ℝ) (j : ℕ) : ℝ :=
  W ^ (j + 1) / (j.factorial : ℝ)

noncomputable def q_wt (W : ℝ) (j : ℕ) : ℝ :=
  -(j + 1 : ℝ) * (1 + alpha W) * p_wt W j +
    (if 2 ≤ j then 2 * W ^ (j + 1) / ((j - 2).factorial : ℝ) else 0) +
    (if 1 ≤ j then (2 : ℝ) ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) else 0)

lemma p_wt_nonneg {W : ℝ} (hWpos : 0 < W) (j : ℕ) : 0 ≤ p_wt W j := by
  unfold p_wt; positivity

lemma p_wt_hasSum {W : ℝ} (hW : W * Real.exp W = 1) : HasSum (p_wt W) 1 := by
  have hexp : HasSum (fun j : ℕ => W ^ j / (j.factorial : ℝ)) (Real.exp W) := by
    have hs := Real.summable_pow_div_factorial W
    have heq : Real.exp W = ∑' j : ℕ, W ^ j / (j.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [heq]
    exact hs.hasSum
  have hmul : HasSum (fun j : ℕ => W * (W ^ j / (j.factorial : ℝ))) (W * Real.exp W) :=
    hexp.mul_left W
  rw [hW] at hmul
  refine hmul.congr_fun fun j => ?_
  unfold p_wt
  rw [pow_succ']
  ring

lemma q_wt_abs_le {W : ℝ} (hW : W * Real.exp W = 1) (k : ℕ) :
    |q_wt W k| ≤ 4 * (3 : ℝ) ^ k / (k.factorial : ℝ) := by
  obtain ⟨hWlo, hWhi⟩ := W_bounds hW
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  have hWpos := W_pos hW
  have h2n : ∀ k : ℕ, (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := fun k => by
    exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hWk : ∀ (r : ℝ) (k : ℕ), W ≤ r → W ^ (k + 1) ≤ r ^ k := fun r k hr => by
    rw [pow_succ]
    have h1 := pow_le_pow_left₀ hWpos.le hr k
    have h2 : 0 ≤ W ^ k := by positivity
    nlinarith
  have hkf : (0 : ℝ) < k.factorial := by positivity
  have h1 : |(k + 1 : ℝ) * (1 + alpha W) * p_wt W k| ≤ 2 * (3 : ℝ) ^ k / (k.factorial : ℝ) := by
    unfold p_wt
    have hα : 0 ≤ 1 + alpha W := by linarith
    rw [abs_of_nonneg (by positivity), mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hkf.le
    calc (k + 1 : ℝ) * (1 + alpha W) * W ^ (k + 1)
        ≤ 2 ^ k * 2 * (2 / 3) ^ k := by
          have := h2n k
          have := hWk (2 / 3) k (by linarith)
          gcongr
          linarith
      _ = 2 * (4 / 3 : ℝ) ^ k := by
          rw [mul_right_comm, ← mul_pow]; norm_num; ring
      _ ≤ 2 * 3 ^ k := by gcongr; norm_num
  have h2 : |(if 2 ≤ k then 2 * W ^ (k + 1) / ((k - 2).factorial : ℝ) else 0)| ≤
      (3 : ℝ) ^ k / (k.factorial : ℝ) := by
    split_ifs with hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [abs_of_nonneg (by positivity), Nat.add_sub_cancel,
        div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have a1 := h2n m
      have a2 : (m + 1 + 1 : ℝ) ≤ 2 * 2 ^ m := by
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
        linarith
      have a3 : W ^ (m + 2 + 1) ≤ (3 / 4) ^ m := by
        have h1 := hWk (3 / 4) m (by linarith)
        have : W ^ (m + 2 + 1) = W ^ (m + 1) * W ^ 2 := by ring
        rw [this]
        have h2 : W ^ 2 ≤ 1 := by nlinarith
        have h3 : 0 ≤ W ^ (m + 1) := by positivity
        nlinarith
      have a4 : ((m + 1 + 1 : ℝ) * (m + 1)) * W ^ (m + 2 + 1) ≤ (2 * 2 ^ m * 2 ^ m) * (3 / 4) ^ m := by
        gcongr
      have a5 : (2 * 2 ^ m * 2 ^ m) * (3 / 4 : ℝ) ^ m = 2 * 3 ^ m := by
        rw [mul_assoc, mul_assoc, ← mul_pow, ← mul_pow]; norm_num
      rw [a5] at a4
      have a6 : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
      have a7 : (0 : ℝ) ≤ 3 ^ m := by positivity
      calc 2 * W ^ (m + 2 + 1) * ((m + 1 + 1) * ((m + 1) * (m.factorial : ℝ)))
          = 2 * ((m + 1 + 1 : ℝ) * (m + 1) * W ^ (m + 2 + 1)) * m.factorial := by ring
        _ ≤ 3 ^ (m + 2) * m.factorial := by
          gcongr
          rw [show (3 : ℝ) ^ (m + 2) = 9 * 3 ^ m by ring]; linarith
    · simp only [abs_zero]; positivity
  have h3 : |(if 1 ≤ k then (2 : ℝ) ^ k * W ^ (k + 1) / ((k - 1).factorial : ℝ) else 0)| ≤
      (3 : ℝ) ^ k / (k.factorial : ℝ) := by
    split_ifs with hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      rw [abs_of_nonneg (by positivity), Nat.add_sub_cancel,
        div_le_div_iff₀ (by positivity) (by positivity), Nat.factorial_succ]
      push_cast
      have a1 := h2n m
      have a3 : W ^ (m + 1 + 1) ≤ (3 / 4) ^ m := by
        have h1 := hWk (3 / 4) m (by linarith)
        rw [pow_succ]
        have h3 : 0 ≤ W ^ (m + 1) := by positivity
        nlinarith
      have a4 : (2 : ℝ) ^ m * ((m + 1 : ℝ) * W ^ (m + 1 + 1)) ≤ 2 ^ m * (2 ^ m * (3 / 4) ^ m) := by
        gcongr
      have a5 : (2 : ℝ) ^ m * (2 ^ m * (3 / 4 : ℝ) ^ m) = 3 ^ m := by
        rw [← mul_pow, ← mul_pow]; norm_num
      rw [a5] at a4
      have a7 : (0 : ℝ) ≤ 3 ^ m := by positivity
      calc (2 : ℝ) ^ (m + 1) * W ^ (m + 1 + 1) * ((m + 1) * (m.factorial : ℝ))
          = 2 * (2 ^ m * ((m + 1 : ℝ) * W ^ (m + 1 + 1))) * m.factorial := by ring
        _ ≤ 3 ^ (m + 1) * m.factorial := by
          gcongr
          rw [show (3 : ℝ) ^ (m + 1) = 3 * 3 ^ m by ring]; linarith
    · simp only [abs_zero]; positivity
  unfold q_wt
  have e1 : -(k + 1 : ℝ) * (1 + alpha W) * p_wt W k = -((k + 1 : ℝ) * (1 + alpha W) * p_wt W k) := by
    ring
  rw [e1]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_neg]
  have : 4 * (3 : ℝ) ^ k / (k.factorial : ℝ) = 2 * (3 : ℝ) ^ k / (k.factorial : ℝ) +
    (3 : ℝ) ^ k / (k.factorial : ℝ) + (3 : ℝ) ^ k / (k.factorial : ℝ) := by ring
  linarith

lemma q_wt_summable {W : ℝ} (hW : W * Real.exp W = 1) : Summable (q_wt W) := by
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial 3).mul_left 4) fun k => ?_
  simpa [Real.norm_eq_abs, mul_div_assoc'] using q_wt_abs_le hW k

lemma q_wt_hasSum {W : ℝ} (hW : W * Real.exp W = 1) : HasSum (q_wt W) 0 := by
  have hWpos := W_pos hW
  have hexp1 : HasSum (fun j : ℕ => W ^ j / (j.factorial : ℝ)) (Real.exp W) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial W).hasSum
  have hexp2 : HasSum (fun j : ℕ => (2 * W) ^ j / (j.factorial : ℝ)) (Real.exp (2 * W)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (2 * W)).hasSum
  have h_jp : HasSum (fun j : ℕ => (j : ℝ) * p_wt W j) W := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have hmul : HasSum (fun j : ℕ => W ^ 2 * (W ^ j / (j.factorial : ℝ))) (W ^ 2 * Real.exp W) :=
      hexp1.mul_left (W ^ 2)
    have hval : W ^ 2 * Real.exp W = W := by
      calc W ^ 2 * Real.exp W = W * (W * Real.exp W) := by ring
        _ = W * 1 := by rw [hW]
        _ = W := mul_one W
    rw [hval] at hmul
    refine hmul.congr_fun fun j => ?_
    unfold p_wt
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h_j1p : HasSum (fun j : ℕ => -(j + 1 : ℝ) * (1 + alpha W) * p_wt W j)
      (-(1 + alpha W) * (W + 1)) := by
    have hsum := (h_jp.add (p_wt_hasSum hW)).mul_left (-(1 + alpha W))
    refine hsum.congr_fun fun j => ?_
    ring
  have h_t2 : HasSum (fun j : ℕ => if 2 ≤ j then 2 * W ^ (j + 1) / ((j - 2).factorial : ℝ) else 0)
      (2 * W ^ 2) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      show ¬ (2 ≤ 0) by decide, show ¬ (2 ≤ 1) by decide, ↓reduceIte, add_zero, sub_zero]
    have hmul : HasSum (fun j : ℕ => (2 * W ^ 3) * (W ^ j / (j.factorial : ℝ)))
        ((2 * W ^ 3) * Real.exp W) := hexp1.mul_left (2 * W ^ 3)
    have hval : 2 * W ^ 3 * Real.exp W = 2 * W ^ 2 := by
      calc 2 * W ^ 3 * Real.exp W = 2 * W ^ 2 * (W * Real.exp W) := by ring
        _ = 2 * W ^ 2 * 1 := by rw [hW]
        _ = 2 * W ^ 2 := mul_one _
    rw [hval] at hmul
    refine hmul.congr_fun fun j => ?_
    rw [if_pos (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [pow_add, pow_succ]
    ring
  have h_t3 : HasSum (fun j : ℕ => if 1 ≤ j then (2 : ℝ) ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) else 0)
      2 := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, show ¬ (1 ≤ 0) by decide, ↓reduceIte, sub_zero]
    have hmul : HasSum (fun j : ℕ => (2 * W ^ 2) * ((2 * W) ^ j / (j.factorial : ℝ)))
        ((2 * W ^ 2) * Real.exp (2 * W)) := hexp2.mul_left (2 * W ^ 2)
    have hval : 2 * W ^ 2 * Real.exp (2 * W) = 2 := by
      rw [show 2 * W = W + W by ring, Real.exp_add]
      calc 2 * W ^ 2 * (Real.exp W * Real.exp W)
          = 2 * (W * Real.exp W) * (W * Real.exp W) := by ring
        _ = 2 * 1 * 1 := by rw [hW]
        _ = 2 := by ring
    rw [hval] at hmul
    refine hmul.congr_fun fun j => ?_
    rw [if_pos (by omega)]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ', pow_add, mul_pow]
    ring
  have htot := (h_j1p.add h_t2).add h_t3
  have hzero : -(1 + alpha W) * (W + 1) + 2 * W ^ 2 + 2 = 0 := by
    unfold alpha
    have h1W : 1 + W ≠ 0 := by linarith
    field_simp
    ring
  rw [hzero] at htot
  exact htot

lemma q_wt_nonneg_of_ge_two {W : ℝ} (hW : W * Real.exp W = 1) {j : ℕ} (hj : 2 ≤ j) :
    0 ≤ q_wt W j := by
  have hWpos := W_pos hW
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  unfold q_wt p_wt
  rw [if_pos hj, if_pos (by omega : 1 ≤ j)]
  have hfac : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : j ≠ 0)).symm
  have hle1 : (j + 1 : ℝ) * (1 + alpha W) * (W ^ (j + 1) / (j.factorial : ℝ)) ≤
      (2 : ℝ) ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) := by
    have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    rw [hfac, mul_div_assoc', div_le_div_iff₀ (mul_pos hj0
      (Nat.cast_pos.mpr (Nat.factorial_pos _))) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    have hj_pow : 2 * (j + 1) ≤ j * 2 ^ j := by
      have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      exact Nat.mul_le_mul hj h1
    have hj_powR : 2 * ((j : ℝ) + 1) ≤ (j : ℝ) * (2 : ℝ) ^ j := by exact_mod_cast hj_pow
    have h1α : 1 + alpha W ≤ 2 := by linarith
    calc (j + 1 : ℝ) * (1 + alpha W) * W ^ (j + 1) * ((j - 1).factorial : ℝ)
        ≤ (j + 1 : ℝ) * 2 * W ^ (j + 1) * ((j - 1).factorial : ℝ) := by gcongr
      _ = (2 * ((j : ℝ) + 1)) * (W ^ (j + 1) * ((j - 1).factorial : ℝ)) := by ring
      _ ≤ ((j : ℝ) * (2 : ℝ) ^ j) * (W ^ (j + 1) * ((j - 1).factorial : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ j * W ^ (j + 1) * ((j : ℝ) * ((j - 1).factorial : ℝ)) := by ring
  have hnonneg2 : 0 ≤ 2 * W ^ (j + 1) / ((j - 2).factorial : ℝ) := by positivity
  linarith

lemma p_add_q_div_nonneg {W : ℝ} (hW : W * Real.exp W = 1) {n : ℕ} (hn : 21 ≤ n) (j : ℕ) :
    0 ≤ p_wt W j + q_wt W j / (n : ℝ) := by
  have hWpos := W_pos hW
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  have hnR : (21 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  rcases lt_or_ge j 2 with hj2 | hj2
  · have hp := p_wt_nonneg hWpos j
    have hqge : -4 * p_wt W j ≤ q_wt W j := by
      unfold q_wt
      rw [if_neg (by omega)]
      have h3 : (0 : ℝ) ≤ (if 1 ≤ j then (2 : ℝ) ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) else 0) := by
        split_ifs <;> positivity
      have hjR : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
      have hj0 : (0 : ℝ) ≤ j := by positivity
      have : (j + 1 : ℝ) * (1 + alpha W) ≤ 4 := by nlinarith
      nlinarith
    have : p_wt W j + q_wt W j / (n : ℝ) = (p_wt W j * n + q_wt W j) / n := by field_simp
    rw [this]
    apply div_nonneg _ hnpos.le
    nlinarith
  · exact add_nonneg (p_wt_nonneg hWpos j) (div_nonneg (q_wt_nonneg_of_ge_two hW hj2) hnpos.le)

noncomputable def r_tail (W : ℝ) (j : ℕ) : ℝ := ∑' k : ℕ, p_wt W (j + k)
noncomputable def c_tail (W : ℝ) (j : ℕ) : ℝ := ∑' k : ℕ, q_wt W (j + k)

lemma r_tail_zero {W : ℝ} (hW : W * Real.exp W = 1) : r_tail W 0 = 1 := by
  unfold r_tail
  simp only [zero_add]
  exact (p_wt_hasSum hW).tsum_eq

lemma r_tail_sub_succ {W : ℝ} (hW : W * Real.exp W = 1) (j : ℕ) :
    r_tail W j - r_tail W (j + 1) = p_wt W j := by
  unfold r_tail
  have hs : Summable (fun k : ℕ => p_wt W (j + k)) :=
    (p_wt_hasSum hW).summable.comp_injective (fun a b h => by omega)
  rw [hs.tsum_eq_zero_add, add_zero]
  have heq : (∑' k : ℕ, p_wt W (j + (k + 1))) = ∑' k : ℕ, p_wt W (j + 1 + k) := by
    congr 1; ext k; ring_nf
  rw [heq]; ring

lemma r_tail_nonneg {W : ℝ} (hW : W * Real.exp W = 1) (j : ℕ) : 0 ≤ r_tail W j :=
  tsum_nonneg fun k => p_wt_nonneg (W_pos hW) (j + k)

lemma c_tail_zero {W : ℝ} (hW : W * Real.exp W = 1) : c_tail W 0 = 0 := by
  unfold c_tail
  simp only [zero_add]
  exact (q_wt_hasSum hW).tsum_eq

lemma c_tail_sub_succ {W : ℝ} (hW : W * Real.exp W = 1) (j : ℕ) :
    c_tail W j - c_tail W (j + 1) = q_wt W j := by
  unfold c_tail
  have hs : Summable (fun k : ℕ => q_wt W (j + k)) :=
    (q_wt_summable hW).comp_injective (fun a b h => by omega)
  rw [hs.tsum_eq_zero_add, add_zero]
  have heq : (∑' k : ℕ, q_wt W (j + (k + 1))) = ∑' k : ℕ, q_wt W (j + 1 + k) := by
    congr 1; ext k; ring_nf
  rw [heq]; ring

lemma c_tail_abs_le {W : ℝ} (hW : W * Real.exp W = 1) (j : ℕ) :
    |c_tail W j| ≤ 4 * Real.exp 3 * (3 : ℝ) ^ j / (j.factorial : ℝ) := by
  have hs1 : Summable (fun k : ℕ => q_wt W (j + k)) :=
    (q_wt_summable hW).comp_injective (fun a b h => by omega)
  have hs2 : Summable (fun k : ℕ => (4 * (3 : ℝ) ^ j / (j.factorial : ℝ)) * ((3 : ℝ) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial 3).mul_left _
  have hbound : ∀ k : ℕ, ‖q_wt W (j + k)‖ ≤
      (4 * (3 : ℝ) ^ j / (j.factorial : ℝ)) * ((3 : ℝ) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [Real.norm_eq_abs]
    have hq := q_wt_abs_le hW (j + k)
    have hfac : j.factorial * k.factorial ≤ (j + k).factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j k)
    have hfacR : (j.factorial : ℝ) * (k.factorial : ℝ) ≤ ((j + k).factorial : ℝ) := by
      exact_mod_cast hfac
    calc |q_wt W (j + k)| ≤ 4 * (3 : ℝ) ^ (j + k) / ((j + k).factorial : ℝ) := hq
      _ ≤ 4 * (3 : ℝ) ^ (j + k) / ((j.factorial : ℝ) * (k.factorial : ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity)
            (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
            hfacR
      _ = (4 * (3 : ℝ) ^ j / (j.factorial : ℝ)) * ((3 : ℝ) ^ k / (k.factorial : ℝ)) := by
          rw [pow_add]; ring
  have hnorm : ‖∑' k, q_wt W (j + k)‖ ≤
      ∑' k, (4 * (3 : ℝ) ^ j / (j.factorial : ℝ)) * ((3 : ℝ) ^ k / (k.factorial : ℝ)) :=
    (norm_tsum_le_tsum_norm (hs1.norm)).trans (hs1.norm.tsum_le_tsum (fun k => hbound k) hs2)
  rw [Real.norm_eq_abs] at hnorm
  have htsum : ∑' k : ℕ, (4 * (3 : ℝ) ^ j / (j.factorial : ℝ)) * ((3 : ℝ) ^ k / (k.factorial : ℝ)) =
      4 * Real.exp 3 * (3 : ℝ) ^ j / (j.factorial : ℝ) := by
    rw [tsum_mul_left]
    have heq : Real.exp 3 = ∑' k : ℕ, (3 : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [← heq]; ring
  rw [htsum] at hnorm
  exact hnorm

lemma r_tail_le {W : ℝ} (hW : W * Real.exp W = 1) (j : ℕ) :
    r_tail W j ≤ Real.exp W * W ^ (j + 1) / (j.factorial : ℝ) := by
  have hWpos := W_pos hW
  unfold r_tail p_wt
  have hs1 : Summable (fun k : ℕ => W ^ (j + k + 1) / ((j + k).factorial : ℝ)) :=
    (p_wt_hasSum hW).summable.comp_injective (fun a b h => by omega)
  have hs2 : Summable (fun k : ℕ => (W ^ (j + 1) / (j.factorial : ℝ)) * (W ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial W).mul_left _
  have hle : ∑' k : ℕ, W ^ (j + k + 1) / ((j + k).factorial : ℝ) ≤
      ∑' k : ℕ, (W ^ (j + 1) / (j.factorial : ℝ)) * (W ^ k / (k.factorial : ℝ)) := by
    refine hs1.tsum_le_tsum ?_ hs2
    intro k
    have hfac : j.factorial * k.factorial ≤ (j + k).factorial :=
      Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j k)
    have hfacR : (j.factorial : ℝ) * (k.factorial : ℝ) ≤ ((j + k).factorial : ℝ) := by
      exact_mod_cast hfac
    calc W ^ (j + k + 1) / ((j + k).factorial : ℝ)
        ≤ W ^ (j + k + 1) / ((j.factorial : ℝ) * (k.factorial : ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity)
            (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
            hfacR
      _ = (W ^ (j + 1) / (j.factorial : ℝ)) * (W ^ k / (k.factorial : ℝ)) := by
          rw [show j + k + 1 = (j + 1) + k by omega, pow_add]; ring
  have htsum : ∑' k : ℕ, (W ^ (j + 1) / (j.factorial : ℝ)) * (W ^ k / (k.factorial : ℝ)) =
      Real.exp W * W ^ (j + 1) / (j.factorial : ℝ) := by
    rw [tsum_mul_left]
    have heq : Real.exp W = ∑' k : ℕ, W ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [← heq]; ring
  linarith

lemma r_tail_hasSum {W : ℝ} (hW : W * Real.exp W = 1) :
    HasSum (fun j : ℕ => r_tail W (j + 1)) W := by
  have hWpos := W_pos hW
  have hexp1 : HasSum (fun j : ℕ => W ^ j / (j.factorial : ℝ)) (Real.exp W) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial W).hasSum
  have h_jp : HasSum (fun j : ℕ => (j : ℝ) * p_wt W j) W := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have hmul : HasSum (fun j : ℕ => W ^ 2 * (W ^ j / (j.factorial : ℝ))) (W ^ 2 * Real.exp W) :=
      hexp1.mul_left (W ^ 2)
    have hval : W ^ 2 * Real.exp W = W := by
      calc W ^ 2 * Real.exp W = W * (W * Real.exp W) := by ring
        _ = W * 1 := by rw [hW]
        _ = W := mul_one W
    rw [hval] at hmul
    refine hmul.congr_fun fun j => ?_
    unfold p_wt
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have h_jp1 : HasSum (fun j : ℕ => (j + 1 : ℝ) * p_wt W (j + 1)) W := by
    rw [← hasSum_nat_add_iff' 1] at h_jp
    simpa [Nat.cast_add, Nat.cast_one] using h_jp
  have hs_r : Summable (fun j : ℕ => r_tail W (j + 1)) := by
    refine Summable.of_nonneg_of_le (fun j => r_tail_nonneg hW (j + 1))
      (fun j => r_tail_le hW (j + 1)) ?_
    have := ((Real.summable_pow_div_factorial W).mul_left (Real.exp W * W)).comp_injective
      Nat.succ_injective
    refine this.congr fun j => ?_
    simp only [Function.comp_apply, pow_succ']
    ring
  rw [hs_r.hasSum_iff_tendsto_nat]
  have hsum_parts : ∀ N : ℕ, ∑ j ∈ Finset.range N, r_tail W (j + 1) =
      (N : ℝ) * r_tail W (N + 1) + ∑ j ∈ Finset.range N, (j + 1 : ℝ) * p_wt W (j + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hdiff := r_tail_sub_succ hW (N + 1)
      push_cast
      have e : p_wt W (N + 1) = r_tail W (N + 1) - r_tail W (N + 1 + 1) := hdiff.symm
      rw [e]; ring
  simp_rw [hsum_parts]
  have hN_zero : Filter.Tendsto (fun N : ℕ => (N : ℝ) * r_tail W (N + 1)) Filter.atTop (𝓝 0) := by
    have hbound : ∀ N : ℕ, |(N : ℝ) * r_tail W (N + 1)| ≤
        Real.exp W * W * (W ^ N / (N.factorial : ℝ)) := by
      intro N
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (r_tail_nonneg hW (N + 1)))]
      rcases N with _ | N
      · simp; positivity
      · have hle := r_tail_le hW (N + 2)
        have hfac : ((N + 2).factorial : ℝ) = ((N + 2 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hle1 : ((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ N + 2)
        calc ((N + 1 : ℕ) : ℝ) * r_tail W (N + 2)
            ≤ ((N + 2 : ℕ) : ℝ) * (Real.exp W * W ^ (N + 3) / ((N + 2).factorial : ℝ)) := by
              gcongr
              exact r_tail_nonneg hW (N + 2)
          _ = Real.exp W * W * (W ^ (N + 1) / ((N + 1).factorial : ℝ)) * W := by
              rw [hfac, show N + 3 = (N + 1) + 2 by omega, pow_add]
              have hne : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp
          _ ≤ Real.exp W * W * (W ^ (N + 1) / ((N + 1).factorial : ℝ)) * 1 := by
              gcongr
              obtain ⟨_, hWhi⟩ := W_bounds hW; linarith
          _ = Real.exp W * W * (W ^ (N + 1) / ((N + 1).factorial : ℝ)) := mul_one _
    have htend0 : Filter.Tendsto (fun N : ℕ => Real.exp W * W * (W ^ N / (N.factorial : ℝ)))
        Filter.atTop (𝓝 0) := by
      simpa using (Real.summable_pow_div_factorial W).tendsto_atTop_zero.const_mul (Real.exp W * W)
    exact squeeze_zero_norm hbound htend0
  have hjp1_tend := h_jp1.tendsto_sum_nat
  simpa using hN_zero.add hjp1_tend

lemma cauchySeq_of_diff_le_const_div_sq {f : ℕ → ℝ} {C : ℝ} {M0 : ℕ}
    (hM0 : 2 ≤ M0) (hC : 0 ≤ C)
    (hdiff : ∀ n, M0 ≤ n → |f (n + 1) - f n| ≤ C / (n : ℝ) ^ 2) :
    CauchySeq f := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ε + (M0 : ℝ) + 2)
  refine ⟨max M0 K, fun m hm n hn => ?_⟩
  wlog hmn : m ≤ n
  · rw [dist_comm]; exact this hM0 hC hdiff ε hε K hK n hn m hm (le_of_not_ge hmn)
  rw [Real.dist_eq, abs_sub_comm]
  have hmM0 : M0 ≤ m := le_trans (le_max_left _ _) hm
  have hmK : K ≤ m := le_trans (le_max_right _ _) hm
  have htel : f n - f m = ∑ i ∈ Finset.Ico m n, (f (i + 1) - f i) := by
    clear hmM0 hmK hm hn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ← ih]
      ring
  rw [htel]
  have habs : |∑ i ∈ Finset.Ico m n, (f (i + 1) - f i)| ≤
      ∑ i ∈ Finset.Ico m n, C / (i : ℝ) ^ 2 := by
    calc |∑ i ∈ Finset.Ico m n, (f (i + 1) - f i)|
        ≤ ∑ i ∈ Finset.Ico m n, |f (i + 1) - f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico m n, C / (i : ℝ) ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [Finset.mem_Ico] at hi
          exact hdiff i (le_trans hmM0 hi.1)
  have hsum_le : ∑ i ∈ Finset.Ico m n, C / (i : ℝ) ^ 2 ≤ C / ((m : ℝ) - 1) := by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty]
      have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
      exact div_nonneg hC (by linarith)
    · have hsub : ∑ i ∈ Finset.Ico m n, C / (i : ℝ) ^ 2 =
          C * ∑ i ∈ Finset.Icc m (n - 1), (1 : ℝ) / (i : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        have hI : Finset.Ico m n = Finset.Icc m (n - 1) := by
          ext x; simp [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hI]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [hsub]
      have hinv := sum_inv_sq_Icc_le m (n - 1) (by omega)
      calc C * ∑ i ∈ Finset.Icc m (n - 1), (1 : ℝ) / (i : ℝ) ^ 2
          ≤ C * (1 / ((m : ℝ) - 1)) := by gcongr
        _ = C / ((m : ℝ) - 1) := by ring
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlt_eps : C / ((m : ℝ) - 1) < ε := by
    rw [div_lt_iff₀ hm1_pos]
    have hmK' : (K : ℝ) ≤ m := by exact_mod_cast hmK
    have hK' : C / ε + 2 < K := by
      have : (0 : ℝ) ≤ M0 := Nat.cast_nonneg M0
      linarith
    have h1 : C / ε < (m : ℝ) - 1 := by linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  exact habs.trans_lt (hsum_le.trans_lt hlt_eps)

lemma sum_three_shift (n : ℕ) :
    ∑ j ∈ Finset.range n, (3 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) ≤ Real.exp 3 := by
  have hs := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) (n + 1)
  rw [Finset.sum_range_succ'] at hs
  have : (0 : ℝ) ≤ (3 : ℝ) ^ 0 / (0 : ℕ).factorial := by positivity
  linarith

lemma convergence_from_recurrence {W L0 U0 C_rec : ℝ} {N0 : ℕ} {b : ℕ → ℝ}
    (hW : W * Real.exp W = 1) (hL0 : 0 < L0) (hC : 0 ≤ C_rec) (hN0 : 2 ≤ N0)
    (hb0 : b 0 = 0)
    (hb_ge : ∀ n, 1 ≤ n → L0 ≤ b n)
    (hb_le : ∀ n, b n ≤ U0)
    (hrec : ∀ n, N0 ≤ n →
      |b n - ∑ j ∈ Finset.range (n - 1), (p_wt W j + q_wt W j / (n : ℝ)) * b (n - 1 - j)| ≤
        C_rec / (n : ℝ) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ Filter.Tendsto b Filter.atTop (𝓝 c) := by
  have hWpos := W_pos hW
  have hW_lt1 : W < 1 := by obtain ⟨_, h⟩ := W_bounds hW; linarith
  have hU0 : 0 ≤ U0 := le_trans (le_trans hL0.le (hb_ge 1 le_rfl)) (hb_le 1)
  let S_seq : ℕ → ℝ := fun n =>
    b n + ∑ j ∈ Finset.range (n - 1),
      (r_tail W (j + 1) + c_tail W (j + 1) / (n : ℝ)) * b (n - 1 - j)
  let T_seq : ℕ → ℝ := fun n =>
    b n + ∑ j ∈ Finset.range (n - 1), r_tail W (j + 1) * b (n - 1 - j)
  have hS_diff : ∀ n, N0 ≤ n →
      |S_seq (n + 1) - S_seq n| ≤
        (C_rec + U0 * (4 * Real.exp 3 * Real.exp 3)) / (n : ℝ) ^ 2 := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans hN0 hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (by omega : 0 < n + 1)
    have hr_id : (b (n + 1) + ∑ j ∈ Finset.range n, r_tail W (j + 1) * b (n - j)) -
        (b n + ∑ j ∈ Finset.range (n - 1), r_tail W (j + 1) * b (n - 1 - j)) =
        b (n + 1) - ∑ j ∈ Finset.range n, p_wt W j * b (n - j) := by
      have h2nd : b n + ∑ j ∈ Finset.range (n - 1), r_tail W (j + 1) * b (n - 1 - j) =
          ∑ j ∈ Finset.range n, r_tail W j * b (n - j) := by
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [Finset.sum_range_succ' _ n']
        simp only [Nat.sub_zero, r_tail_zero hW, one_mul, Nat.add_sub_cancel]
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [show n' + 1 - (j + 1) = n' - j by omega]
      rw [h2nd, add_sub_assoc, ← Finset.sum_sub_distrib]
      have hsub : ∀ j ∈ Finset.range n,
          r_tail W (j + 1) * b (n - j) - r_tail W j * b (n - j) =
            -(p_wt W j * b (n - j)) := by
        intro j _
        have hr := r_tail_sub_succ hW j
        rw [← hr]; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    have hc_id : (∑ j ∈ Finset.range n, (c_tail W (j + 1) / ((n + 1 : ℕ) : ℝ)) * b (n - j)) -
        (∑ j ∈ Finset.range (n - 1), (c_tail W (j + 1) / (n : ℝ)) * b (n - 1 - j)) =
        -(∑ j ∈ Finset.range n, (q_wt W j / ((n + 1 : ℕ) : ℝ)) * b (n - j)) -
          (1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ))) *
            ∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * b (n - 1 - j) := by
      have h2nd : ∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * b (n - 1 - j) =
          ∑ j ∈ Finset.range n, c_tail W j * b (n - j) := by
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [Finset.sum_range_succ' _ n']
        simp only [Nat.sub_zero, c_tail_zero hW, zero_mul, add_zero, Nat.add_sub_cancel]
        apply Finset.sum_congr rfl
        intro j _
        rw [show n' + 1 - (j + 1) = n' - j by omega]
      have h2nd_div : ∑ j ∈ Finset.range (n - 1), (c_tail W (j + 1) / (n : ℝ)) * b (n - 1 - j) =
          ∑ j ∈ Finset.range n, (c_tail W j / (n : ℝ)) * b (n - j) := by
        have : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (n - 1), (c_tail W (j + 1) / (n : ℝ)) * f j =
            (1 / (n : ℝ)) * ∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * f j := by
          intro f; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        rw [this (fun j => b (n - 1 - j)), h2nd, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [h2nd_div, h2nd, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range n,
          (c_tail W (j + 1) / ((n + 1 : ℕ) : ℝ)) * b (n - j) -
            (c_tail W j / (n : ℝ)) * b (n - j) =
          -(q_wt W j / ((n + 1 : ℕ) : ℝ)) * b (n - j) -
            (1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ))) * (c_tail W j * b (n - j)) := by
        intro j _
        have hq := c_tail_sub_succ hW j
        have h1 : (1 : ℝ) / (n : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) + 1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ)) := by
          push_cast; field_simp
        calc (c_tail W (j + 1) / ((n + 1 : ℕ) : ℝ)) * b (n - j) -
              (c_tail W j / (n : ℝ)) * b (n - j)
            = ((c_tail W (j + 1) - c_tail W j) / ((n + 1 : ℕ) : ℝ)) * b (n - j) -
                (1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ))) * (c_tail W j * b (n - j)) := by
              rw [div_eq_mul_one_div (c_tail W j) (n : ℝ), h1]
              ring
          _ = -(q_wt W j / ((n + 1 : ℕ) : ℝ)) * b (n - j) -
                (1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ))) * (c_tail W j * b (n - j)) := by
              rw [← hq]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [neg_mul, Finset.sum_neg_distrib]
    have hS_eq : S_seq (n + 1) - S_seq n =
        (b (n + 1) - ∑ j ∈ Finset.range n, (p_wt W j + q_wt W j / ((n + 1 : ℕ) : ℝ)) * b (n - j)) -
          (1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ))) *
            ∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * b (n - 1 - j) := by
      have hS1 : S_seq (n + 1) = (b (n + 1) + ∑ j ∈ Finset.range n, r_tail W (j + 1) * b (n - j)) +
          ∑ j ∈ Finset.range n, (c_tail W (j + 1) / ((n + 1 : ℕ) : ℝ)) * b (n - j) := by
        simp only [S_seq, Nat.add_sub_cancel]
        rw [add_assoc, ← Finset.sum_add_distrib]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
      have hS0 : S_seq n = (b n + ∑ j ∈ Finset.range (n - 1), r_tail W (j + 1) * b (n - 1 - j)) +
          ∑ j ∈ Finset.range (n - 1), (c_tail W (j + 1) / (n : ℝ)) * b (n - 1 - j) := by
        simp only [S_seq]
        rw [add_assoc, ← Finset.sum_add_distrib]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
      rw [hS1, hS0]
      have hsum_pq : ∑ j ∈ Finset.range n, (p_wt W j + q_wt W j / ((n + 1 : ℕ) : ℝ)) * b (n - j) =
          ∑ j ∈ Finset.range n, p_wt W j * b (n - j) +
            ∑ j ∈ Finset.range n, (q_wt W j / ((n + 1 : ℕ) : ℝ)) * b (n - j) := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hsum_pq]
      linarith [hr_id, hc_id]
    have hrec1 := hrec (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec1
    have hrec1' : |b (n + 1) - ∑ j ∈ Finset.range n, (p_wt W j + q_wt W j / ((n + 1 : ℕ) : ℝ)) * b (n - j)| ≤
        C_rec / (n : ℝ) ^ 2 := by
      refine hrec1.trans (div_le_div_of_nonneg_left hC (pow_pos hn_pos 2) ?_)
      push_cast; nlinarith
    have hc_sum_le : |∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * b (n - 1 - j)| ≤
        U0 * (4 * Real.exp 3 * Real.exp 3) := by
      have h0 : ∀ m, 0 ≤ b m := fun m => by
        rcases m with _ | m
        · rw [hb0]
        · exact le_trans hL0.le (hb_ge (m + 1) (by omega))
      calc |∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * b (n - 1 - j)|
          ≤ ∑ j ∈ Finset.range (n - 1), |c_tail W (j + 1) * b (n - 1 - j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (n - 1), (4 * Real.exp 3 * (3 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) * U0 := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul, abs_of_nonneg (h0 _)]
            exact mul_le_mul (c_tail_abs_le hW (j + 1)) (hb_le _) (h0 _) (by positivity)
        _ = U0 * (4 * Real.exp 3 * ∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ U0 * (4 * Real.exp 3 * Real.exp 3) := by
            have hle_exp : ∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
                Real.exp 3 := by
              exact sum_three_shift (n - 1)
            gcongr
    have h_inv_sq : 1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hn_pos 2)
      push_cast; nlinarith
    rw [hS_eq]
    calc |(b (n + 1) - ∑ j ∈ Finset.range n, (p_wt W j + q_wt W j / ((n + 1 : ℕ) : ℝ)) * b (n - j)) -
          (1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ))) *
            ∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * b (n - 1 - j)|
        ≤ |b (n + 1) - ∑ j ∈ Finset.range n, (p_wt W j + q_wt W j / ((n + 1 : ℕ) : ℝ)) * b (n - j)| +
          |(1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ))) *
            ∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * b (n - 1 - j)| := by
          rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
      _ ≤ C_rec / (n : ℝ) ^ 2 + (1 / (n : ℝ) ^ 2) * (U0 * (4 * Real.exp 3 * Real.exp 3)) := by
          have hp0 : (0 : ℝ) ≤ 1 / (((n + 1 : ℕ) : ℝ) * (n : ℝ)) := by positivity
          rw [abs_mul, abs_of_nonneg hp0]
          exact add_le_add hrec1' (mul_le_mul h_inv_sq hc_sum_le (abs_nonneg _) (by positivity))
      _ = (C_rec + U0 * (4 * Real.exp 3 * Real.exp 3)) / (n : ℝ) ^ 2 := by ring
  have hS_cauchy : CauchySeq S_seq :=
    cauchySeq_of_diff_le_const_div_sq hN0 (by positivity) hS_diff
  obtain ⟨L, hSL⟩ := cauchySeq_tendsto_of_complete hS_cauchy
  have hT_tend : Filter.Tendsto T_seq Filter.atTop (𝓝 L) := by
    have hdiff0 : Filter.Tendsto (fun n : ℕ => S_seq n - T_seq n) Filter.atTop (𝓝 0) := by
      have hbd : ∀ n : ℕ, |S_seq n - T_seq n| ≤ (U0 * (4 * Real.exp 3 * Real.exp 3)) / (n : ℝ) := by
        intro n
        by_cases hn0 : n = 0
        · subst hn0; simp [S_seq, T_seq]
        · have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          have heq : S_seq n - T_seq n = (1 / (n : ℝ)) *
              ∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * b (n - 1 - j) := by
            simp only [S_seq, T_seq]
            rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _; ring
          rw [heq, abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
          apply div_le_div_of_nonneg_right _ hnpos.le
          have h0 : ∀ m, 0 ≤ b m := fun m => by
            rcases m with _ | m
            · rw [hb0]
            · exact le_trans hL0.le (hb_ge (m + 1) (by omega))
          calc |∑ j ∈ Finset.range (n - 1), c_tail W (j + 1) * b (n - 1 - j)|
              ≤ ∑ j ∈ Finset.range (n - 1), |c_tail W (j + 1) * b (n - 1 - j)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range (n - 1),
                  (4 * Real.exp 3 * (3 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) * U0 := by
                apply Finset.sum_le_sum
                intro j _
                rw [abs_mul, abs_of_nonneg (h0 _)]
                exact mul_le_mul (c_tail_abs_le hW (j + 1)) (hb_le _) (h0 _) (by positivity)
            _ ≤ U0 * (4 * Real.exp 3 * Real.exp 3) := by
                rw [← Finset.sum_mul]
                have hle_exp : ∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
                    Real.exp 3 := by
                  exact sum_three_shift (n - 1)
                have : ∑ j ∈ Finset.range (n - 1),
                    4 * Real.exp 3 * (3 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) =
                    4 * Real.exp 3 * ∑ j ∈ Finset.range (n - 1), (3 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
                rw [this, mul_comm U0]
                gcongr
      have ht0 : Filter.Tendsto (fun n : ℕ => (U0 * (4 * Real.exp 3 * Real.exp 3)) / (n : ℝ))
          Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact squeeze_zero_norm hbd ht0
    have heq : T_seq = fun n => S_seq n - (S_seq n - T_seq n) := by ext n; ring
    rw [heq]
    simpa using hSL.sub hdiff0
  let M_seq : ℕ → ℝ := fun K => ⨆ n : {n : ℕ // K ≤ n}, b n.1
  let m_seq : ℕ → ℝ := fun K => ⨅ n : {n : ℕ // K ≤ n}, b n.1
  have hb_bdd_above : ∀ K, BddAbove (Set.range (fun n : {n : ℕ // K ≤ n} => b n.1)) :=
    fun K => ⟨U0, by rintro _ ⟨n, rfl⟩; exact hb_le n.1⟩
  have hb_bdd_below : ∀ K, BddBelow (Set.range (fun n : {n : ℕ // K ≤ n} => b n.1)) :=
    fun K => ⟨0, by
      rintro _ ⟨⟨n, hn⟩, rfl⟩
      dsimp only
      rcases n with _ | k
      · rw [hb0]
      · exact le_trans hL0.le (hb_ge (k + 1) (by omega))⟩
  have hm_le_b : ∀ K n, K ≤ n → m_seq K ≤ b n := fun K n hn =>
    ciInf_le (hb_bdd_below K) ⟨n, hn⟩
  have hb_le_M : ∀ K n, K ≤ n → b n ≤ M_seq K := fun K n hn =>
    le_ciSup (hb_bdd_above K) ⟨n, hn⟩
  have hM_anti : Antitone M_seq := by
    intro a b hab
    apply ciSup_le
    intro ⟨n, hn⟩
    exact hb_le_M a n (le_trans hab hn)
  have hm_mono : Monotone m_seq := by
    intro a b hab
    apply le_ciInf
    intro ⟨n, hn⟩
    exact hm_le_b a n (le_trans hab hn)
  have hm_le_M : ∀ K, m_seq K ≤ M_seq K := fun K =>
    le_trans (hm_le_b K K le_rfl) (hb_le_M K K le_rfl)
  let M_inf : ℝ := ⨅ i, M_seq i
  have hM_tend : Filter.Tendsto M_seq Filter.atTop (𝓝 M_inf) :=
    tendsto_atTop_ciInf hM_anti ⟨0, by
      rintro _ ⟨K, rfl⟩
      have h0 : 0 ≤ b K := by
        rcases K with _ | k
        · rw [hb0]
        · exact le_trans hL0.le (hb_ge (k + 1) (by omega))
      exact le_trans h0 (hb_le_M K K le_rfl)⟩
  let m_inf : ℝ := ⨆ i, m_seq i
  have hm_tend : Filter.Tendsto m_seq Filter.atTop (𝓝 m_inf) :=
    tendsto_atTop_ciSup hm_mono ⟨U0, by
      rintro _ ⟨K, rfl⟩
      exact le_trans (hm_le_M K) (ciSup_le fun ⟨n, _⟩ => hb_le n)⟩
  have hm_le_M_inf : m_inf ≤ M_inf :=
    le_of_tendsto_of_tendsto' hm_tend hM_tend hm_le_M
  have hM_eq_m : M_inf = m_inf := by
    apply le_antisymm _ hm_le_M_inf
    by_contra hlt
    push Not at hlt
    set δ := (1 - W) * (M_inf - m_inf) / 5 with hδ_def
    have hδ : 0 < δ := by
      have : 0 < 1 - W := by linarith
      positivity
    -- Choose J so that sum_{j >= J+1} r_tail W j * U0 < δ
    have hr_has := r_tail_hasSum hW
    have hr_tend : Filter.Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, r_tail W (j + 1))
        Filter.atTop (𝓝 W) := hr_has.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hr_tend
    obtain ⟨J, hJ⟩ := hr_tend (δ / max U0 1) (div_pos hδ (lt_max_of_lt_right zero_lt_one))
    -- Choose N1 so that for n >= N1, |T_seq n - L| < δ and n >= 1
    rw [Metric.tendsto_atTop] at hT_tend
    obtain ⟨N1_raw, hN1⟩ := hT_tend δ hδ
    let N1 := max N1_raw 1
    have hsum_J : |∑ j ∈ Finset.range J, r_tail W (j + 1) - W| < δ / max U0 1 := hJ J le_rfl
    have hsum_J_le : ∑ j ∈ Finset.range J, r_tail W (j + 1) ≤ W := by
      have hts := hr_has.summable.sum_le_tsum (Finset.range J) (fun j _ => r_tail_nonneg hW (j + 1))
      rwa [hr_has.tsum_eq] at hts
    have htail_le : ∀ n, J + 1 ≤ n →
        ∑ j ∈ Finset.Ico J (n - 1), r_tail W (j + 1) * U0 ≤ δ := by
      intro n hn
      rw [← Finset.sum_mul]
      have hsub : ∑ j ∈ Finset.Ico J (n - 1), r_tail W (j + 1) ≤
          W - ∑ j ∈ Finset.range J, r_tail W (j + 1) := by
        have hdisj : Disjoint (Finset.range J) (Finset.Ico J (n - 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
        have hunion : Finset.range J ∪ Finset.Ico J (n - 1) ⊆ Finset.range (max J (n - 1)) := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · rw [Finset.mem_range] at hx ⊢; omega
          · rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
        have hle := hr_has.summable.sum_le_tsum (Finset.range (max J (n - 1)))
          (fun j _ => r_tail_nonneg hW (j + 1))
        rw [hr_has.tsum_eq] at hle
        have hle2 : ∑ j ∈ Finset.range J ∪ Finset.Ico J (n - 1), r_tail W (j + 1) ≤ W :=
          (Finset.sum_le_sum_of_subset_of_nonneg hunion
            (fun j _ _ => r_tail_nonneg hW (j + 1))).trans hle
        rw [Finset.sum_union hdisj] at hle2
        linarith
      have hW_diff : W - ∑ j ∈ Finset.range J, r_tail W (j + 1) < δ / max U0 1 := by
        have := (abs_sub_lt_iff.mp hsum_J).2
        linarith
      have hUmax : U0 ≤ max U0 1 := le_max_left U0 1
      calc (∑ j ∈ Finset.Ico J (n - 1), r_tail W (j + 1)) * U0
          ≤ (δ / max U0 1) * max U0 1 := by
            exact mul_le_mul (hsub.trans hW_diff.le) hUmax hU0 (div_nonneg hδ.le (by positivity))
        _ = δ := div_mul_cancel₀ _ (by positivity)
    -- Now for any K >= N1, for all n >= K + J, bound b n above and below in terms of m_seq K and M_seq K!
    have hstep : ∀ K, N1 ≤ K →
        M_seq (K + J) - m_seq (K + J) ≤ W * (M_seq K - m_seq K) + 4 * δ := by
      intro K hK
      have hb_up : ∀ n, K + J ≤ n → b n ≤ L - W * m_seq K + 2 * δ := by
        intro n hn
        have hnN1 : N1_raw ≤ n := by omega
        have hTn : |T_seq n - L| < δ := hN1 n hnN1
        have hTn_up : T_seq n ≤ L + δ := by linarith [(abs_sub_lt_iff.mp hTn).1]
        have hsplit : ∑ j ∈ Finset.range (n - 1), r_tail W (j + 1) * b (n - 1 - j) =
            (∑ j ∈ Finset.range J, r_tail W (j + 1) * b (n - 1 - j)) +
              (∑ j ∈ Finset.Ico J (n - 1), r_tail W (j + 1) * b (n - 1 - j)) := by
          have hdisj : Disjoint (Finset.range J) (Finset.Ico J (n - 1)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
          have hun : Finset.range J ∪ Finset.Ico J (n - 1) = Finset.range (n - 1) := by
            ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          rw [← hun, Finset.sum_union hdisj]
        have h1 : (∑ j ∈ Finset.range J, r_tail W (j + 1)) * m_seq K ≤
            ∑ j ∈ Finset.range J, r_tail W (j + 1) * b (n - 1 - j) := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          exact mul_le_mul_of_nonneg_left (hm_le_b K (n - 1 - j) (by omega)) (r_tail_nonneg hW (j + 1))
        have h2 : 0 ≤ ∑ j ∈ Finset.Ico J (n - 1), r_tail W (j + 1) * b (n - 1 - j) := by
          apply Finset.sum_nonneg
          intro j _
          refine mul_nonneg (r_tail_nonneg hW (j + 1)) ?_
          rcases eq_or_ne (n - 1 - j) 0 with h0 | h0
          · rw [h0, hb0]
          · exact le_trans hL0.le (hb_ge _ (Nat.pos_of_ne_zero h0))
        have hmK_nonneg : 0 ≤ m_seq K := by
          apply le_ciInf
          intro ⟨m, _⟩
          rcases m with _ | m
          · simp only; rw [hb0]
          · exact le_trans hL0.le (hb_ge (m + 1) (by omega))
        have h3 : W * m_seq K - δ ≤ (∑ j ∈ Finset.range J, r_tail W (j + 1)) * m_seq K := by
          have hW_diff : W - ∑ j ∈ Finset.range J, r_tail W (j + 1) < δ / max U0 1 := by
            have := (abs_sub_lt_iff.mp hsum_J).2
            linarith
          have hmK_le_U0 : m_seq K ≤ max U0 1 :=
            le_trans (le_trans (hm_le_b K K le_rfl) (hb_le K)) (le_max_left U0 1)
          have hmul : (W - ∑ j ∈ Finset.range J, r_tail W (j + 1)) * m_seq K ≤ (δ / max U0 1) * max U0 1 :=
            mul_le_mul hW_diff.le hmK_le_U0 hmK_nonneg (div_nonneg hδ.le (by positivity))
          rw [div_mul_cancel₀ _ (by positivity)] at hmul
          linarith
        have hbn : b n = T_seq n - ∑ j ∈ Finset.range (n - 1), r_tail W (j + 1) * b (n - 1 - j) := by
          simp only [T_seq]; ring
        linarith
      have hb_lo : ∀ n, K + J ≤ n → L - W * M_seq K - 2 * δ ≤ b n := by
        intro n hn
        have hnN1 : N1_raw ≤ n := by omega
        have hTn : |T_seq n - L| < δ := hN1 n hnN1
        have hTn_lo : L - δ ≤ T_seq n := by linarith [(abs_sub_lt_iff.mp hTn).2]
        have hsplit : ∑ j ∈ Finset.range (n - 1), r_tail W (j + 1) * b (n - 1 - j) =
            (∑ j ∈ Finset.range J, r_tail W (j + 1) * b (n - 1 - j)) +
              (∑ j ∈ Finset.Ico J (n - 1), r_tail W (j + 1) * b (n - 1 - j)) := by
          have hdisj : Disjoint (Finset.range J) (Finset.Ico J (n - 1)) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
          have hun : Finset.range J ∪ Finset.Ico J (n - 1) = Finset.range (n - 1) := by
            ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          rw [← hun, Finset.sum_union hdisj]
        have h1 : ∑ j ∈ Finset.range J, r_tail W (j + 1) * b (n - 1 - j) ≤
            (∑ j ∈ Finset.range J, r_tail W (j + 1)) * M_seq K := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          exact mul_le_mul_of_nonneg_left (hb_le_M K (n - 1 - j) (by omega)) (r_tail_nonneg hW (j + 1))
        have hMK_nonneg : 0 ≤ M_seq K := by
          have : 0 ≤ b K := by
            rcases K with _ | k
            · rw [hb0]
            · exact le_trans hL0.le (hb_ge (k + 1) (by omega))
          exact le_trans this (hb_le_M K K le_rfl)
        have h1b : (∑ j ∈ Finset.range J, r_tail W (j + 1)) * M_seq K ≤ W * M_seq K :=
          mul_le_mul_of_nonneg_right hsum_J_le hMK_nonneg
        have h2 : ∑ j ∈ Finset.Ico J (n - 1), r_tail W (j + 1) * b (n - 1 - j) ≤ δ := by
          calc ∑ j ∈ Finset.Ico J (n - 1), r_tail W (j + 1) * b (n - 1 - j)
              ≤ ∑ j ∈ Finset.Ico J (n - 1), r_tail W (j + 1) * U0 := by
                apply Finset.sum_le_sum
                intro j _
                exact mul_le_mul_of_nonneg_left (hb_le _) (r_tail_nonneg hW (j + 1))
            _ ≤ δ := htail_le n (by omega)
        have hbn : b n = T_seq n - ∑ j ∈ Finset.range (n - 1), r_tail W (j + 1) * b (n - 1 - j) := by
          simp only [T_seq]; ring
        linarith
      have hM_up : M_seq (K + J) ≤ L - W * m_seq K + 2 * δ :=
        ciSup_le fun ⟨n, hn⟩ => hb_up n hn
      have hm_lo : L - W * M_seq K - 2 * δ ≤ m_seq (K + J) :=
        le_ciInf fun ⟨n, hn⟩ => hb_lo n hn
      linarith
    have hlim_step : Filter.Tendsto (fun K : ℕ => M_seq (K + J) - m_seq (K + J))
        Filter.atTop (𝓝 (M_inf - m_inf)) := by
      have h1 := (hM_tend.comp (Filter.tendsto_add_atTop_nat J))
      have h2 := (hm_tend.comp (Filter.tendsto_add_atTop_nat J))
      exact h1.sub h2
    have hlim_rhs : Filter.Tendsto (fun K : ℕ => W * (M_seq K - m_seq K) + 4 * δ)
        Filter.atTop (𝓝 (W * (M_inf - m_inf) + 4 * δ)) :=
      ((hM_tend.sub hm_tend).const_mul W).add tendsto_const_nhds
    have hev : ∀ᶠ K in Filter.atTop, M_seq (K + J) - m_seq (K + J) ≤ W * (M_seq K - m_seq K) + 4 * δ :=
      Filter.eventually_atTop.mpr ⟨N1, hstep⟩
    have hfinal2 : M_inf - m_inf ≤ W * (M_inf - m_inf) + 4 * δ :=
      le_of_tendsto_of_tendsto hlim_step hlim_rhs hev
    rw [hδ_def] at hfinal2
    linarith
  have hM_tend' : Filter.Tendsto M_seq Filter.atTop (𝓝 m_inf) := hM_eq_m ▸ hM_tend
  have hb_tend : Filter.Tendsto b Filter.atTop (𝓝 m_inf) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hm_t := Metric.tendsto_atTop.mp hm_tend ε hε
    have hM_t := Metric.tendsto_atTop.mp hM_tend' ε hε
    obtain ⟨K1, hK1⟩ := hm_t
    obtain ⟨K2, hK2⟩ := hM_t
    let K := max K1 K2
    refine ⟨K, fun n hn => ?_⟩
    have hm_dist : |m_seq K - m_inf| < ε := by simpa [Real.dist_eq] using hK1 K (le_max_left _ _)
    have hM_dist : |M_seq K - m_inf| < ε := by simpa [Real.dist_eq] using hK2 K (le_max_right _ _)
    have h1 := hm_le_b K n hn
    have h2 := hb_le_M K n hn
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [(abs_sub_lt_iff.mp hm_dist).1, (abs_sub_lt_iff.mp hm_dist).2,
      (abs_sub_lt_iff.mp hM_dist).1, (abs_sub_lt_iff.mp hM_dist).2]
  have hm_pos : L0 ≤ m_inf := by
    have h1 : ∀ K, 1 ≤ K → L0 ≤ m_seq K := by
      intro K hK
      apply le_ciInf
      intro ⟨n, hn⟩
      exact hb_ge n (le_trans hK hn)
    exact ge_of_tendsto hm_tend (Filter.eventually_atTop.mpr ⟨1, h1⟩)
  exact ⟨m_inf, lt_of_lt_of_le hL0 hm_pos, hb_tend⟩

lemma sum_p_wt_le_one {W : ℝ} (hW : W * Real.exp W = 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, p_wt W j ≤ 1 := by
  have h := (p_wt_hasSum hW).summable.sum_le_tsum (Finset.range N)
    (fun j _ => p_wt_nonneg (W_pos hW) j)
  rwa [(p_wt_hasSum hW).tsum_eq] at h

lemma sum_j1_sq_p_wt_le {W : ℝ} (hW : W * Real.exp W = 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j + 1 : ℝ) ^ 2) * p_wt W j ≤ 1 + 3 * W + W ^ 2 := by
  have hWpos := W_pos hW
  have hsplit : ∀ j : ℕ, ((j + 1 : ℝ) ^ 2) * p_wt W j =
      p_wt W j + 3 * ((j : ℝ) * p_wt W j) + ((j : ℝ) * ((j : ℝ) - 1) * p_wt W j) := by
    intro j; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 := sum_p_wt_le_one hW N
  have h1 : ∑ j ∈ Finset.range N, 3 * ((j : ℝ) * p_wt W j) ≤ 3 * W := by
    rw [← Finset.mul_sum]
    have hle : ∑ j ∈ Finset.range N, (j : ℝ) * p_wt W j ≤ W := by
      rcases N with _ | N
      · simp; exact hWpos.le
      · rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have heq : ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * p_wt W (j + 1) =
            W ^ 2 * ∑ j ∈ Finset.range N, W ^ j / (j.factorial : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          unfold p_wt
          rw [Nat.factorial_succ, Nat.cast_mul]
          push_cast
          have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
          field_simp; ring
        rw [heq]
        calc W ^ 2 * ∑ j ∈ Finset.range N, W ^ j / (j.factorial : ℝ)
            ≤ W ^ 2 * Real.exp W := by
              gcongr; exact Real.sum_le_exp_of_nonneg hWpos.le N
          _ = W := by calc W ^ 2 * Real.exp W = W * (W * Real.exp W) := by ring
            _ = W := by rw [hW, mul_one]
    nlinarith
  have h2 : ∑ j ∈ Finset.range N, ((j : ℝ) * ((j : ℝ) - 1) * p_wt W j) ≤ W ^ 2 := by
    rcases N with _ | _ | N
    · simp; positivity
    · simp; positivity
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero]
      have heq : ∑ j ∈ Finset.range N, ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * p_wt W (j + 2) =
          W ^ 3 * ∑ j ∈ Finset.range N, W ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold p_wt
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
        push_cast
        have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
        have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
        field_simp; ring
      have heq' : ∑ j ∈ Finset.range N, (((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) * p_wt W (j + 1 + 1)) =
          W ^ 3 * ∑ j ∈ Finset.range N, W ^ j / (j.factorial : ℝ) := by
        simpa [add_assoc] using heq
      rw [heq']
      calc W ^ 3 * ∑ j ∈ Finset.range N, W ^ j / (j.factorial : ℝ)
          ≤ W ^ 3 * Real.exp W := by gcongr; exact Real.sum_le_exp_of_nonneg hWpos.le N
        _ = W ^ 2 := by calc W ^ 3 * Real.exp W = W ^ 2 * (W * Real.exp W) := by ring
          _ = W ^ 2 := by rw [hW, mul_one]
  linarith

lemma sum_j1_q2_le {W : ℝ} (hW : W * Real.exp W = 1) (N : ℕ) :
    ∑ j ∈ Finset.Ico 2 N, ((j + 1 : ℝ)) * (2 * W ^ (j + 1) / ((j - 2).factorial : ℝ)) ≤
      2 * W ^ 2 * (3 + W) := by
  have hWpos := W_pos hW
  by_cases hN : N ≤ 2
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  · rw [Finset.sum_Ico_eq_sum_range]
    have hterm : ∀ m ∈ Finset.range (N - 2),
        ((2 + m + 1 : ℕ) : ℝ) * (2 * W ^ (2 + m + 1) / ((2 + m - 2).factorial : ℝ)) =
        6 * W ^ 3 * (W ^ m / (m.factorial : ℝ)) +
          (if 1 ≤ m then 2 * W ^ 4 * (W ^ (m - 1) / ((m - 1).factorial : ℝ)) else 0) := by
      intro m _
      have h2m : 2 + m - 2 = m := by omega
      rw [h2m]
      split_ifs with hm
      · have hmf : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
          have : m = (m - 1) + 1 := by omega
          have hnat : m.factorial = m * (m - 1).factorial := by
            conv_lhs => rw [this, Nat.factorial_succ]
            rw [← this]
          exact_mod_cast hnat
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hmw : W ^ (2 + m + 1) = W ^ 4 * W ^ (m - 1) := by
          rw [← pow_add]; congr 1; omega
        have hwm : W * W ^ (m - 1) = W ^ m := by
          rw [← pow_succ', show m - 1 + 1 = m by omega]
        rw [hmf, hmw]
        field_simp
        rw [← hwm]
        push_cast; ring
      · have hm0 : m = 0 := by omega
        subst hm0; simp; ring
    have hsh : ∑ k ∈ Finset.range (N - 2),
        (((2 + k : ℕ) : ℝ) + 1) * (2 * W ^ (2 + k + 1) / ((2 + k - 2).factorial : ℝ)) =
        ∑ m ∈ Finset.range (N - 2),
          ((2 + m + 1 : ℕ) : ℝ) * (2 * W ^ (2 + m + 1) / ((2 + m - 2).factorial : ℝ)) := by
      apply Finset.sum_congr rfl; intro m _; push_cast; ring
    rw [hsh, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : ∑ m ∈ Finset.range (N - 2), 6 * W ^ 3 * (W ^ m / (m.factorial : ℝ)) ≤ 6 * W ^ 2 := by
      rw [← Finset.mul_sum]
      calc 6 * W ^ 3 * ∑ m ∈ Finset.range (N - 2), W ^ m / (m.factorial : ℝ)
          ≤ 6 * W ^ 3 * Real.exp W := by gcongr; exact Real.sum_le_exp_of_nonneg hWpos.le _
        _ = 6 * W ^ 2 := by calc 6 * W ^ 3 * Real.exp W = 6 * W ^ 2 * (W * Real.exp W) := by ring
          _ = 6 * W ^ 2 := by rw [hW, mul_one]
    have h2 : ∑ m ∈ Finset.range (N - 2),
        (if 1 ≤ m then 2 * W ^ 4 * (W ^ (m - 1) / ((m - 1).factorial : ℝ)) else 0) ≤ 2 * W ^ 3 := by
      rcases hN2 : N - 2 with _ | K
      · simp; positivity
      · rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte, add_zero]
        have heq : ∑ x ∈ Finset.range K,
            (if 1 ≤ x + 1 then 2 * W ^ 4 * (W ^ (x + 1 - 1) / ((x + 1 - 1).factorial : ℝ)) else 0) =
            2 * W ^ 4 * ∑ x ∈ Finset.range K, W ^ x / (x.factorial : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _; simp
        rw [heq]
        calc 2 * W ^ 4 * ∑ x ∈ Finset.range K, W ^ x / (x.factorial : ℝ)
            ≤ 2 * W ^ 4 * Real.exp W := by gcongr; exact Real.sum_le_exp_of_nonneg hWpos.le _
          _ = 2 * W ^ 3 := by calc 2 * W ^ 4 * Real.exp W = 2 * W ^ 3 * (W * Real.exp W) := by ring
            _ = 2 * W ^ 3 := by rw [hW, mul_one]
    linarith

lemma sum_q2_le {W : ℝ} (hW : W * Real.exp W = 1) (N : ℕ) :
    ∑ j ∈ Finset.Ico 2 N, 2 * W ^ (j + 1) / ((j - 2).factorial : ℝ) ≤ 2 * W ^ 2 := by
  have hWpos := W_pos hW
  by_cases hN : N ≤ 2
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  · rw [Finset.sum_Ico_eq_sum_range]
    have heq : ∑ k ∈ Finset.range (N - 2), 2 * W ^ (2 + k + 1) / ((2 + k - 2).factorial : ℝ) =
        2 * W ^ 3 * ∑ k ∈ Finset.range (N - 2), W ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [show 2 + k - 2 = k by omega, show 2 + k + 1 = 3 + k by omega, pow_add]; ring
    rw [heq]
    calc 2 * W ^ 3 * ∑ k ∈ Finset.range (N - 2), W ^ k / (k.factorial : ℝ)
        ≤ 2 * W ^ 3 * Real.exp W := by gcongr; exact Real.sum_le_exp_of_nonneg hWpos.le _
      _ = 2 * W ^ 2 := by calc 2 * W ^ 3 * Real.exp W = 2 * W ^ 2 * (W * Real.exp W) := by ring
        _ = 2 * W ^ 2 := by rw [hW, mul_one]

lemma sum_q3_le {W : ℝ} (hW : W * Real.exp W = 1) (N : ℕ) :
    ∑ j ∈ Finset.Ico 1 N, (2 : ℝ) ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) ≤ 2 := by
  have hWpos := W_pos hW
  by_cases hN : N ≤ 1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
  · rw [Finset.sum_Ico_eq_sum_range]
    have heq : ∑ k ∈ Finset.range (N - 1), (2 : ℝ) ^ (1 + k) * W ^ (1 + k + 1) / ((1 + k - 1).factorial : ℝ) =
        2 * W ^ 2 * ∑ k ∈ Finset.range (N - 1), (2 * W) ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [show 1 + k - 1 = k by omega, show 1 + k + 1 = 2 + k by omega, pow_add, pow_add, pow_one, mul_pow]
      ring
    rw [heq]
    have hexp2 : 2 * W ^ 2 * Real.exp (2 * W) = 2 := by
      rw [show 2 * W = W + W by ring, Real.exp_add]
      calc 2 * W ^ 2 * (Real.exp W * Real.exp W)
          = 2 * (W * Real.exp W) * (W * Real.exp W) := by ring
        _ = 2 := by rw [hW]; ring
    calc 2 * W ^ 2 * ∑ k ∈ Finset.range (N - 1), (2 * W) ^ k / (k.factorial : ℝ)
        ≤ 2 * W ^ 2 * Real.exp (2 * W) := by gcongr; exact Real.sum_le_exp_of_nonneg (by positivity) _
      _ = 2 := hexp2

lemma sum_j1_q3_le {W : ℝ} (hW : W * Real.exp W = 1) (N : ℕ) :
    ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℝ)) * ((2 : ℝ) ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ)) ≤
      2 * (2 + 2 * W) := by
  have hWpos := W_pos hW
  by_cases hN : N ≤ 1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
  · rw [Finset.sum_Ico_eq_sum_range]
    have hterm : ∀ m ∈ Finset.range (N - 1),
        (((1 + m : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ (1 + m) * W ^ (1 + m + 1) / ((1 + m - 1).factorial : ℝ)) =
        4 * W ^ 2 * ((2 * W) ^ m / (m.factorial : ℝ)) +
          (if 1 ≤ m then 4 * W ^ 3 * ((2 * W) ^ (m - 1) / ((m - 1).factorial : ℝ)) else 0) := by
      intro m _
      rw [show 1 + m - 1 = m by omega]
      split_ifs with hm
      · have hmf : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
          have : m = (m - 1) + 1 := by omega
          have hnat : m.factorial = m * (m - 1).factorial := by
            conv_lhs => rw [this, Nat.factorial_succ]
            rw [← this]
          exact_mod_cast hnat
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have h1 : (2 : ℝ) ^ (1 + m) * W ^ (1 + m + 1) = 2 * W ^ 2 * (2 * W) ^ m := by
          rw [pow_add, pow_one, show 1 + m + 1 = 2 + m by omega, pow_add, mul_pow]; ring
        have h2wm : (2 * W) * (2 * W) ^ (m - 1) = (2 * W) ^ m := by
          rw [← pow_succ', show m - 1 + 1 = m by omega]
        rw [hmf, h1]
        field_simp
        rw [← h2wm]
        push_cast; ring
      · have hm0 : m = 0 := by omega
        subst hm0; simp; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hexp2 : 2 * W ^ 2 * Real.exp (2 * W) = 2 := by
      rw [show 2 * W = W + W by ring, Real.exp_add]
      calc 2 * W ^ 2 * (Real.exp W * Real.exp W)
          = 2 * (W * Real.exp W) * (W * Real.exp W) := by ring
        _ = 2 := by rw [hW]; ring
    have h1 : ∑ m ∈ Finset.range (N - 1), 4 * W ^ 2 * ((2 * W) ^ m / (m.factorial : ℝ)) ≤ 4 := by
      rw [← Finset.mul_sum]
      calc 4 * W ^ 2 * ∑ m ∈ Finset.range (N - 1), (2 * W) ^ m / (m.factorial : ℝ)
          ≤ 4 * W ^ 2 * Real.exp (2 * W) := by gcongr; exact Real.sum_le_exp_of_nonneg (by positivity) _
        _ = 2 * (2 * W ^ 2 * Real.exp (2 * W)) := by ring
        _ = 4 := by rw [hexp2]; norm_num
    have h2 : ∑ m ∈ Finset.range (N - 1),
        (if 1 ≤ m then 4 * W ^ 3 * ((2 * W) ^ (m - 1) / ((m - 1).factorial : ℝ)) else 0) ≤ 4 * W := by
      rcases hN1 : N - 1 with _ | K
      · simp; positivity
      · rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte, add_zero]
        have heq : ∑ x ∈ Finset.range K,
            (if 1 ≤ x + 1 then 4 * W ^ 3 * ((2 * W) ^ (x + 1 - 1) / ((x + 1 - 1).factorial : ℝ)) else 0) =
            4 * W ^ 3 * ∑ x ∈ Finset.range K, (2 * W) ^ x / (x.factorial : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _; simp
        rw [heq]
        calc 4 * W ^ 3 * ∑ x ∈ Finset.range K, (2 * W) ^ x / (x.factorial : ℝ)
            ≤ 4 * W ^ 3 * Real.exp (2 * W) := by gcongr; exact Real.sum_le_exp_of_nonneg (by positivity) _
          _ = 2 * W * (2 * W ^ 2 * Real.exp (2 * W)) := by ring
          _ = 4 * W := by rw [hexp2]; ring
    linarith

noncomputable def D4 (n : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.Ico 4 n, Polynomial.C (a i) * Polynomial.X ^ (i - 4)

lemma D4_coeff (n i : ℕ) : (D4 n).coeff i = if i + 4 < n then a (i + 4) else 0 := by
  unfold D4
  rw [Polynomial.finset_sum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (i + 4)]
    · simp
    · intro j hj hne
      rw [Finset.mem_Ico] at hj
      rw [if_neg (by omega)]
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨by omega, h⟩) hnot
  · apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [if_neg (by omega)]

lemma R_eq (n : ℕ) : R_poly n = Polynomial.X ^ 4 * D4 n := by
  ext i
  rw [R_poly_coeff, Polynomial.coeff_X_pow_mul', D4_coeff]
  by_cases h : 4 ≤ i
  · rw [if_pos h, show i - 4 + 4 = i by omega]
    by_cases h2 : i < n
    · rw [if_pos ⟨h, h2⟩, if_pos h2]
    · rw [if_neg (fun hh => h2 hh.2), if_neg h2]
  · rw [if_neg h, if_neg (fun hh => h hh.1)]

noncomputable def TT (n : ℕ) : Polynomial ℕ := T3 + Polynomial.X ^ 3 * D4 n

noncomputable def V3 : Polynomial ℕ := Polynomial.C 2 + Polynomial.C 8 * Polynomial.X

lemma F_eq (n : ℕ) : P3 + R_poly n = 1 + Polynomial.X * TT n := by
  rw [P3_eq_one_add_X_mul_T3, R_eq, TT]; ring

lemma P3_eq : P3 = (1 + Polynomial.X) + Polynomial.X ^ 2 * V3 := by
  unfold P3 V3; ring

lemma TT_coeff (n i : ℕ) : (TT n).coeff i =
    (if i = 0 then 1 else 0) + (if i = 1 then 2 else 0) + (if i = 2 then 8 else 0) +
      (if 3 ≤ i ∧ i + 1 < n then a (i + 1) else 0) := by
  unfold TT T3
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', D4_coeff]
  congr 1
  · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    rcases i with _ | _ | _ | i <;> simp
  · by_cases h : 3 ≤ i
    · rw [if_pos h, show i - 3 + 4 = i + 1 by omega]
      by_cases h2 : i + 1 < n
      · rw [if_pos h2, if_pos ⟨h, h2⟩]
      · rw [if_neg h2, if_neg (fun hh => h2 hh.2)]
    · rw [if_neg h, if_neg (fun hh => h hh.1)]

lemma a_le_of_b {W : ℝ} (hWpos : 0 < W) {i : ℕ} (hi : 1 ≤ i) {u : ℝ} (h : b W i ≤ u) :
    (a i : ℝ) ≤ u * g W i := by
  rw [a_eq_b_mul_g hWpos hi]
  exact mul_le_mul_of_nonneg_right h (g_nonneg hWpos i)

lemma coeff_R_mul {W : ℝ} (hWpos : 0 < W) {n : ℕ} (hb : ∀ i, 4 ≤ i → i < n → b W i ≤ 2 / 5)
    (H : Polynomial ℕ) (k : ℕ) : (((R_poly n * H).coeff k : ℕ) : ℝ) ≤ 2 / 5 * Op W H k := by
  rw [mul_comm (R_poly n), Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => H.coeff u * (R_poly n).coeff v)]
  push_cast
  have h1 : ∀ l ∈ Finset.range (k + 1), (H.coeff l : ℝ) * ((R_poly n).coeff (k - l) : ℝ) ≤
      if l < k - 3 then 2 / 5 * ((H.coeff l : ℝ) * g W (k - l)) else 0 := by
    intro l _
    have hg := g_nonneg hWpos (k - l)
    have hH : (0 : ℝ) ≤ H.coeff l := by positivity
    rw [R_poly_coeff]
    split_ifs with h2 h3 h3
    · have := mul_le_mul_of_nonneg_left (a_le_of_b hWpos (by omega) (hb _ h2.1 h2.2)) hH
      linarith
    · omega
    · push_cast; rw [mul_zero]; positivity
    · simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter]
  unfold Op
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    rw [Finset.mem_filter] at hl
    exact Finset.mem_range.mpr hl.2
  · intro l _ _
    have hg := g_nonneg hWpos (k - l)
    positivity

lemma gstep {W : ℝ} (hW : W * Real.exp W = 1) {p q : ℕ} (hp : 1 ≤ p) (hpq : p + 1 ≤ q) :
    g W (p + 1) * g W q ≤ g W p * g W (q + 1) := by
  have hWpos := W_pos hW
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hqR : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have hX : (0 : ℝ) < (p + 1) * q := by nlinarith
  have hY : (0 : ℝ) < p * (q + 1) := by nlinarith
  have hXY : (p : ℝ) * (q + 1) ≤ (p + 1) * q := by nlinarith
  have hr : ((p + 1 : ℝ) * q) ^ alpha W ≤ (p * (q + 1) : ℝ) ^ alpha W * (((p + 1) * q) / (p * (q + 1))) := by
    have h1 : (((p + 1 : ℝ) * q) / (p * (q + 1))) ^ alpha W ≤ ((p + 1 : ℝ) * q) / (p * (q + 1)) := by
      have := Real.rpow_le_rpow_of_exponent_le ((one_le_div hY).mpr hXY) (by linarith : alpha W ≤ 1)
      rwa [Real.rpow_one] at this
    rw [Real.div_rpow hX.le hY.le, div_le_iff₀ (Real.rpow_pos_of_pos hY _)] at h1
    linarith
  have hr2 : (p + 1 : ℝ) * ((p + 1 : ℝ) * q) ^ alpha W ≤ (q + 1) * (p * (q + 1) : ℝ) ^ alpha W := by
    have hYa := Real.rpow_pos_of_pos hY (alpha W)
    have h2 : (p + 1 : ℝ) * (((p + 1) * q) / (p * (q + 1))) ≤ q + 1 := by
      rw [mul_div_assoc', div_le_iff₀ hY]
      have h3 : 0 ≤ ((q : ℝ) - p) * (p * q - 1) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    calc (p + 1 : ℝ) * ((p + 1 : ℝ) * q) ^ alpha W
        ≤ (p + 1 : ℝ) * ((p * (q + 1) : ℝ) ^ alpha W * (((p + 1) * q) / (p * (q + 1)))) := by gcongr
      _ = (p * (q + 1) : ℝ) ^ alpha W * ((p + 1 : ℝ) * (((p + 1) * q) / (p * (q + 1)))) := by ring
      _ ≤ (p * (q + 1) : ℝ) ^ alpha W * (q + 1) := by gcongr
      _ = _ := by ring
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hr2
  unfold g
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hc : (0 : ℝ) ≤ (p.factorial : ℝ) * q.factorial / (W ^ p * W ^ q * W) := by positivity
  have := mul_le_mul_of_nonneg_left hr2 hc
  calc _ = (p.factorial : ℝ) * q.factorial / (W ^ p * W ^ q * W) *
        ((p + 1 : ℝ) * ((p + 1 : ℝ) ^ alpha W * (q : ℝ) ^ alpha W)) := by
        rw [pow_succ]; field_simp
    _ ≤ _ := this
    _ = _ := by rw [pow_succ]; field_simp

lemma gg1 {W : ℝ} (hW : W * Real.exp W = 1) {s : ℕ} (hs : 1 ≤ s) :
    ∀ x q : ℕ, s + x ≤ q → g W (s + x) * g W q ≤ g W s * g W (q + x) := by
  intro x
  induction x with
  | zero => intro q _; exact le_rfl
  | succ x ih =>
    intro q hq
    have h1 := gstep hW (by omega : 1 ≤ s + x) (by omega : s + x + 1 ≤ q)
    have h2 := ih (q + 1) (by omega)
    rw [show q + 1 + x = q + (x + 1) by omega] at h2
    exact h1.trans h2

lemma gg {W : ℝ} (hW : W * Real.exp W = 1) {s p q r : ℕ} (hs : 1 ≤ s) (hp : s ≤ p) (hq : s ≤ q)
    (hr : r + s = p + q) : g W p * g W q ≤ g W s * g W r := by
  rcases le_total p q with h | h
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
    have := gg1 hW hs x q h
    rwa [show q + x = r by omega] at this
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hq
    have := gg1 hW hs x p h
    rw [show p + x = r by omega] at this
    rwa [mul_comm]

lemma SG {W : ℝ} (hW : W * Real.exp W = 1) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 3), g W (i + 4) * g W (k + 6 - i) ≤
      2 * (g W 4 * g W (k + 6)) + (k + 1) * (g W 5 * g W (k + 5)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have h1 : ∑ i ∈ Finset.range (k + 1), g W (i + 1 + 4) * g W (k + 6 - (i + 1)) ≤
      ∑ i ∈ Finset.range (k + 1), g W 5 * g W (k + 5) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_range] at hi
    exact gg hW (by omega) (by omega) (by omega) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h1
  rw [show k + 2 + 4 = k + 6 by omega, show k + 6 - (k + 2) = 4 by omega]
  simp only [zero_add, Nat.sub_zero]
  linarith

lemma g1 {W : ℝ} (hW : W * Real.exp W = 1) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1) * g W m ≤ 56715 / 100000 * g W (m + 1) := by
  have h := g_le_ratio hW hm (by omega : m ≤ m + 1)
  have hWhi := (W_bounds hW).2
  have hgn := g_nonneg (W_pos hW) (m + 1)
  rw [Nat.factorial_succ, Nat.add_sub_cancel_left, pow_one] at h
  push_cast at h
  have hf : (0 : ℝ) < m.factorial := by positivity
  have e : (m.factorial : ℝ) / ((m + 1) * m.factorial) * W * g W (m + 1) = W * g W (m + 1) / (m + 1) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)] at h
  nlinarith

lemma g4_le {W : ℝ} (hW : W * Real.exp W = 1) : g W 4 ≤ 620 := by
  obtain ⟨hWlo, hWhi⟩ := W_bounds hW
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  have hWpos := W_pos hW
  have h1 : (4 : ℝ) ^ alpha W ≤ 264 / 100 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : alpha W ≤ 7 / 10)).trans ?_
    apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (56714 / 100000 : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by norm_num) hWlo.le 4
  unfold g
  rw [div_le_iff₀ (by positivity)]
  norm_num [Nat.factorial] at h1 h2 ⊢
  linarith

lemma g5_le {W : ℝ} (hW : W * Real.exp W = 1) : g W 5 ≤ 6400 := by
  obtain ⟨hWlo, hWhi⟩ := W_bounds hW
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  have hWpos := W_pos hW
  have h1 : (5 : ℝ) ^ alpha W ≤ 309 / 100 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : alpha W ≤ 7 / 10)).trans ?_
    apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (56714 / 100000 : ℝ) ^ 5 ≤ W ^ 5 := pow_le_pow_left₀ (by norm_num) hWlo.le 5
  unfold g
  rw [div_le_iff₀ (by positivity)]
  norm_num [Nat.factorial] at h1 h2 ⊢
  linarith

lemma Op_D4 {W : ℝ} (hW : W * Real.exp W = 1) {n : ℕ} (hb : ∀ i, 4 ≤ i → i < n → b W i ≤ 2 / 5)
    (m : ℕ) : Op W (D4 n) m ≤ 2000 * g W m := by
  have hWpos := W_pos hW
  have hgm := g_nonneg hWpos m
  have hc : ∀ i, ((D4 n).coeff i : ℝ) ≤ 2 / 5 * g W (i + 4) := by
    intro i
    rw [D4_coeff]
    split_ifs with h
    · exact a_le_of_b hWpos (by omega) (hb _ (by omega) h)
    · have := g_nonneg hWpos (i + 4); push_cast; positivity
  rcases le_or_gt m 3 with h3 | h3
  · rw [Op_small _ h3]; positivity
  have hle : Op W (D4 n) m ≤ ∑ i ∈ Finset.range (m - 3), 2 / 5 * (g W (i + 4) * g W (m - i)) := by
    apply Finset.sum_le_sum
    intro i _
    have := mul_le_mul_of_nonneg_right (hc i) (g_nonneg hWpos (m - i))
    linarith
  refine hle.trans ?_
  have g4 := g4_le hW
  have g5 := g5_le hW
  rcases Nat.lt_or_ge m 6 with h6 | h6
  · interval_cases m
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, show 4 - 3 = 1 by rfl]
      simp only [zero_add, Nat.sub_zero]
      nlinarith
    · simp only [show 5 - 3 = 2 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      simp only [zero_add, Nat.sub_zero, show 1 + 4 = 5 by rfl, show 5 - 1 = 4 by rfl]
      nlinarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h6
    rw [← Finset.mul_sum, show k + 6 - 3 = k + 3 by omega]
    have h := SG hW k
    have h1 := g1 hW (by omega : 1 ≤ k + 5)
    rw [show k + 5 + 1 = k + 6 by omega] at h1
    push_cast at h1
    have hg5 := g_nonneg hWpos (k + 5)
    have hk : (0 : ℝ) ≤ k := by positivity
    have h2 : g W 4 * g W (k + 6) ≤ 620 * g W (k + 6) := mul_le_mul_of_nonneg_right g4 hgm
    have h4 : ((k : ℝ) + 1) * g W (k + 5) ≤ 56715 / 100000 * g W (k + 6) := by nlinarith
    have h5 : ((k : ℝ) + 1) * (g W 5 * g W (k + 5)) ≤ 6400 * (56715 / 100000 * g W (k + 6)) := by
      have : ((k : ℝ) + 1) * (g W 5 * g W (k + 5)) = g W 5 * (((k : ℝ) + 1) * g W (k + 5)) := by ring
      rw [this]
      exact mul_le_mul g5 h4 (by positivity) (by norm_num)
    linarith

lemma Op_V3 {W : ℝ} (hW : W * Real.exp W = 1) (m : ℕ) : Op W V3 m ≤ 3 * g W m := by
  have hWpos := W_pos hW
  have hgm := g_nonneg hWpos m
  have h : Op W V3 m ≤ 2 * (1 * g W m) + 8 * (1 * g W (m - 1)) := by
    have e : V3 = ((2 : ℕ) : Polynomial ℕ) * 1 + ((8 : ℕ) : Polynomial ℕ) * (Polynomial.X ^ 1 * 1) := by
      unfold V3; simp [Polynomial.C_ofNat]
    have e2 : Op W V3 m = 2 * Op W 1 m + 8 * Op W 1 (m - 1) := by
      rw [e, ← Op_X_pow 1 1 m]
      have : ∀ P Q : Polynomial ℕ, Op W (P + Q) m = Op W P m + Op W Q m := by
        intro P Q
        unfold Op
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Polynomial.coeff_add]; push_cast; ring
      rw [this, Op_natMul, Op_natMul]; push_cast; ring
    rw [e2]
    have h1 := Op_one_le hWpos m
    have h2 := Op_one_le hWpos (m - 1)
    linarith
  rcases le_or_gt m 3 with h3 | h3
  · rw [Op_small _ h3]; positivity
  rcases Nat.eq_or_lt_of_le h3 with h4 | h4
  · subst h4
    have : Op W V3 4 = 2 * g W 4 := by
      unfold Op V3
      simp [Finset.sum_range_succ, Polynomial.coeff_C]
    rw [this]; linarith
  · have h1 := g1 hW (by omega : 1 ≤ m - 1)
    rw [show m - 1 + 1 = m by omega] at h1
    have hg := g_nonneg hWpos (m - 1)
    have h5 : (4 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m - 1)
    nlinarith

lemma TT_num0 {k x7 x6 x5 : ℝ} (hk : 0 ≤ k) (q5 : 0 ≤ x5)
    (s6 : (k + 6 + 1) * x6 ≤ 56715 / 100000 * x7) (s5 : (k + 5 + 1) * x5 ≤ 56715 / 100000 * x6) :
    (k + 1) * x5 ≤ 46 / 1000 * (56715 / 100000 * (56715 / 100000 * x7)) := by
  have u1 : k + 1 ≤ 46 / 1000 * ((k + 5 + 1) * (k + 6 + 1)) := by nlinarith [sq_nonneg (k - 4)]
  have u2 : (k + 6 + 1) * ((k + 5 + 1) * x5) ≤ (k + 6 + 1) * (56715 / 100000 * x6) :=
    mul_le_mul_of_nonneg_left s5 (by positivity)
  have u3 := mul_le_mul_of_nonneg_right u1 q5
  linarith

lemma TT_num1 {k x x8 x7 x6 x5 : ℝ} (hk : 0 ≤ k) (q9 : 0 ≤ x) (q8 : 0 ≤ x8) (q7 : 0 ≤ x7) (q6 : 0 ≤ x6)
    (q5 : 0 ≤ x5) (s8 : (k + 8 + 1) * x8 ≤ 56715 / 100000 * x) (s7 : (k + 7 + 1) * x7 ≤ 56715 / 100000 * x8)
    (s6 : (k + 6 + 1) * x6 ≤ 56715 / 100000 * x7) (s5 : (k + 5 + 1) * x5 ≤ 56715 / 100000 * x6) :
    x + 2 * x8 + 8 * x7 + 1 / 10 * (2 * (620 * x6) + (k + 1) * (6400 * x5)) ≤ 32 / 25 * x := by
  have t5 := TT_num0 hk q5 s6 s5
  have w8 := mul_nonneg hk q8
  have w7 := mul_nonneg hk q7
  have w6 := mul_nonneg hk q6
  have t8 : x8 ≤ 6302 / 100000 * x := by linarith
  have t7 : x7 ≤ 709 / 10000 * x8 := by linarith
  have t6 : x6 ≤ 811 / 10000 * x7 := by linarith
  linarith

lemma TT_num2 {k x x8 x7 x6 x5 : ℝ} (hk : 52 ≤ k) (q9 : 0 ≤ x) (q8 : 0 ≤ x8) (q7 : 0 ≤ x7) (q6 : 0 ≤ x6)
    (q5 : 0 ≤ x5) (s8 : (k + 8 + 1) * x8 ≤ 56715 / 100000 * x) (s7 : (k + 7 + 1) * x7 ≤ 56715 / 100000 * x8)
    (s6 : (k + 6 + 1) * x6 ≤ 56715 / 100000 * x7) (s5 : (k + 5 + 1) * x5 ≤ 56715 / 100000 * x6) :
    x + 2 * x8 + 8 * x7 + 2 / 5 * (2 * (620 * x6) + (k + 1) * (6400 * x5)) ≤ 32 / 25 * x := by
  have t5 := TT_num0 (by linarith) q5 s6 s5
  have w8 := mul_nonneg (sub_nonneg.2 hk) q8
  have w7 := mul_nonneg (sub_nonneg.2 hk) q7
  have w6 := mul_nonneg (sub_nonneg.2 hk) q6
  have t8 : x8 ≤ 1 / 100 * x := by linarith
  have t7 : x7 ≤ 1 / 100 * x8 := by linarith
  have t6 : x6 ≤ 1 / 100 * x7 := by linarith
  linarith

lemma Op_TT {W : ℝ} (hW : W * Real.exp W = 1) {n : ℕ} (hb : ∀ i, 4 ≤ i → i < n → b W i ≤ 2 / 5)
    (hb60 : ∀ i, 4 ≤ i → i ≤ 60 → b W i ≤ 1 / 10) (a5 : a 5 = 525)
    (m : ℕ) : Op W (TT n) m ≤ 32 / 25 * g W m := by
  have hWpos := W_pos hW
  have hgm := g_nonneg hWpos m
  rcases le_or_gt m 3 with h3 | h3
  · rw [Op_small _ h3]; positivity
  have c0 : (TT n).coeff 0 = 1 := by rw [TT_coeff]; simp
  have c1 : (TT n).coeff 1 = 2 := by rw [TT_coeff]; simp
  have c2 : (TT n).coeff 2 = 8 := by rw [TT_coeff]; simp
  have c3 : ((TT n).coeff 3 : ℝ) ≤ 55 := by
    rw [TT_coeff]; norm_num [a_4]; split_ifs <;> norm_num
  have c4 : ((TT n).coeff 4 : ℝ) ≤ 525 := by
    rw [TT_coeff]; norm_num [a5]; split_ifs <;> norm_num
  have r4 := g1 hW (by norm_num : 1 ≤ 4)
  have r5 := g1 hW (by norm_num : 1 ≤ 5)
  have r6 := g1 hW (by norm_num : 1 ≤ 6)
  have r7 := g1 hW (by norm_num : 1 ≤ 7)
  norm_num at r4 r5 r6 r7
  have p4 := g_nonneg hWpos 4
  have p5 := g_nonneg hWpos 5
  have p6 := g_nonneg hWpos 6
  have p7 := g_nonneg hWpos 7
  rcases Nat.lt_or_ge m 9 with h9 | h9
  · unfold Op
    interval_cases m
    · simp only [show 4 - 3 = 1 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c0]
      norm_num; linarith
    · simp only [show 5 - 3 = 2 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c0, c1]
      norm_num; linarith
    · simp only [show 6 - 3 = 3 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c0, c1, c2]
      norm_num; linarith
    · simp only [show 7 - 3 = 4 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c0, c1, c2]
      have := mul_le_mul_of_nonneg_right c3 p4
      norm_num; linarith
    · simp only [show 8 - 3 = 5 by rfl, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, c0, c1, c2]
      have := mul_le_mul_of_nonneg_right c3 p5
      have := mul_le_mul_of_nonneg_right c4 p4
      norm_num; linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h9
    have key : ∀ u : ℝ, 0 ≤ u → (∀ i, i < k + 3 → i + 4 < n → b W (i + 4) ≤ u) →
        Op W (TT n) (k + 9) ≤ g W (k + 9) + 2 * g W (k + 8) + 8 * g W (k + 7) +
          u * (2 * (620 * g W (k + 6)) + (k + 1) * (6400 * g W (k + 5))) := by
      intro u hu hbu
      unfold Op
      rw [show k + 9 - 3 = (k + 3) + 3 by omega, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_range_succ']
      simp only [zero_add, c0, c1, c2, Nat.sub_zero]
      rw [show k + 9 - (1 + 1) = k + 7 by omega, show k + 9 - 1 = k + 8 by omega]
      have h1 : ∑ i ∈ Finset.range (k + 3), ((TT n).coeff (i + 1 + 1 + 1) : ℝ) * g W (k + 9 - (i + 1 + 1 + 1)) ≤
          u * ∑ i ∈ Finset.range (k + 3), g W (i + 4) * g W (k + 6 - i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        rw [show k + 9 - (i + 1 + 1 + 1) = k + 6 - i by omega, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (g_nonneg hWpos _)
        have hg4 := g_nonneg hWpos (i + 4)
        rw [TT_coeff, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp only [zero_add]
        split_ifs with h
        · exact a_le_of_b hWpos (by omega) (hbu i hi (by omega))
        · push_cast; positivity
      have h2 := mul_le_mul_of_nonneg_left (SG hW k) hu
      have h3 : 2 * (g W 4 * g W (k + 6)) + (k + 1) * (g W 5 * g W (k + 5)) ≤
          2 * (620 * g W (k + 6)) + (k + 1) * (6400 * g W (k + 5)) := by
        have g4 := g4_le hW
        have g5 := g5_le hW
        have := g_nonneg hWpos (k + 5)
        have := g_nonneg hWpos (k + 6)
        gcongr
      have h4 := mul_le_mul_of_nonneg_left h3 hu
      simp only [Nat.cast_one, Nat.cast_ofNat]
      linarith
    have s8 := g1 hW (by omega : 1 ≤ k + 8)
    have s7 := g1 hW (by omega : 1 ≤ k + 7)
    have s6 := g1 hW (by omega : 1 ≤ k + 6)
    have s5 := g1 hW (by omega : 1 ≤ k + 5)
    rw [show k + 8 + 1 = k + 9 by omega] at s8
    rw [show k + 7 + 1 = k + 8 by omega] at s7
    rw [show k + 6 + 1 = k + 7 by omega] at s6
    rw [show k + 5 + 1 = k + 6 by omega] at s5
    push_cast at s8 s7 s6 s5
    have q8 := g_nonneg hWpos (k + 8)
    have q7 := g_nonneg hWpos (k + 7)
    have q6 := g_nonneg hWpos (k + 6)
    have q5 := g_nonneg hWpos (k + 5)
    have hk : (0 : ℝ) ≤ k := by positivity
    rcases Nat.lt_or_ge (k + 9) 61 with hk61 | hk61
    · have h := key (1 / 10) (by norm_num) (fun i hi _ => hb60 _ (by omega) (by omega))
      exact h.trans (TT_num1 hk hgm q8 q7 q6 q5 s8 s7 s6 s5)
    · have h := key (2 / 5) (by norm_num) (fun i _ hi => hb _ (by omega) hi)
      have hk52 : (52 : ℝ) ≤ k := by exact_mod_cast (by omega : 52 ≤ k)
      exact h.trans (TT_num2 hk52 hgm q8 q7 q6 q5 s8 s7 s6 s5)

lemma coeff_le_eval (P : Polynomial ℕ) (r : ℝ) (hr : 0 ≤ r) (k : ℕ) :
    (P.coeff k : ℝ) * r ^ k ≤ P.eval₂ (Nat.castRingHom ℝ) r := by
  rw [Polynomial.eval₂_eq_sum_range]
  by_cases h : k ∈ Finset.range (P.natDegree + 1)
  · exact Finset.single_le_sum (f := fun i => (Nat.castRingHom ℝ) (P.coeff i) * r ^ i)
      (fun i _ => by simp only [eq_natCast]; positivity) h
  · rw [Finset.mem_range, not_lt] at h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun i _ => by simp only [eq_natCast]; positivity

lemma eval_P3 (r : ℝ) : P3.eval₂ (Nat.castRingHom ℝ) r = 1 + r + 2 * r ^ 2 + 8 * r ^ 3 := by
  unfold P3
  simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow]

lemma cube_geo : ∀ t : ℕ, ((t : ℝ) + 61) ^ 3 * (5 / 8 : ℝ) ^ (t + 61) ≤ 1 / 10 := by
  intro t
  induction t with
  | zero => norm_num
  | succ t ih =>
    have ht : (0 : ℝ) ≤ t := by positivity
    have h1 : ((t : ℝ) + 1 + 61) ^ 3 * (5 / 8) ≤ ((t : ℝ) + 61) ^ 3 := by
      nlinarith [mul_nonneg ht ht, mul_nonneg ht (mul_nonneg ht ht)]
    push_cast
    rw [show t + 1 + 61 = (t + 61) + 1 by omega, pow_succ (5 / 8 : ℝ)]
    have h2 : (0 : ℝ) ≤ (5 / 8 : ℝ) ^ (t + 61) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    linarith

lemma S0_bound {W : ℝ} (hW : W * Real.exp W = 1) (M : ℕ) (hM : 55 ≤ M) :
    ∑ k ∈ Finset.range (M + 6), ((P3 ^ (k * (M + 6 - k))).coeff k : ℝ) ≤
      1 / 10 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by
  have hWpos := W_pos hW
  obtain ⟨hWlo, hWhi⟩ := W_bounds hW
  have hMR : (55 : ℝ) ≤ M := by exact_mod_cast hM
  set n : ℝ := (M : ℝ) + 6 with hn
  have hn61 : 61 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  set r : ℝ := 5 / 2 / n with hr
  have hr0 : 0 < r := by positivity
  have hrn : r * n = 5 / 2 := by rw [hr]; field_simp
  have hr1 : r ≤ 1 / 24 := by rw [hr, div_le_iff₀ hn0]; linarith
  have hP1 : 1 ≤ P3.eval₂ (Nat.castRingHom ℝ) r := by
    rw [eval_P3]; nlinarith [pow_pos hr0 2, pow_pos hr0 3]
  have hP : (P3.eval₂ (Nat.castRingHom ℝ) r) ^ (M + 6) ≤ 1 / r := by
    have h1 : P3.eval₂ (Nat.castRingHom ℝ) r ≤ Real.exp (6 / 5 * r) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [eval_P3]
      nlinarith [mul_nonneg hr0.le (sub_nonneg.2 hr1), mul_nonneg (mul_nonneg hr0.le hr0.le) (sub_nonneg.2 hr1)]
    refine (pow_le_pow_left₀ (by linarith) h1 _).trans ?_
    rw [← Real.exp_nat_mul]
    have h2 : ((M + 6 : ℕ) : ℝ) * (6 / 5 * r) = 3 := by push_cast; rw [← hn]; linarith
    rw [h2, show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have h3 := Real.exp_one_lt_d9
    have h4 : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le h3.le 3
    refine h4.trans ?_
    rw [le_div_iff₀ hr0]
    norm_num
    linarith
  have hterm : ∀ k ∈ Finset.range (M + 6), ((P3 ^ (k * (M + 6 - k))).coeff k : ℝ) ≤ (1 / r) ^ (M + 6) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h1 := coeff_le_eval (P3 ^ (k * (M + 6 - k))) r hr0.le k
    rw [Polynomial.eval₂_pow, pow_mul (P3.eval₂ (Nat.castRingHom ℝ) r)] at h1
    have h2 : (P3.eval₂ (Nat.castRingHom ℝ) r) ^ k ≤ 1 / r :=
      (pow_le_pow_right₀ hP1 hk.le).trans hP
    have h3 := h1.trans (pow_le_pow_left₀ (by positivity) h2 _)
    rw [← le_div_iff₀ (by positivity)] at h3
    refine h3.trans (le_of_eq ?_)
    rw [div_eq_mul_inv, ← one_div (r ^ k), ← one_div_pow, ← pow_add]
    congr 1; omega
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rw [← hn]
  have hg := g_lower_bound hW (show 1 ≤ M + 6 by omega)
  push_cast at hg
  rw [← hn] at hg
  have h1r : 1 / r = 5 / 8 * (n / (25 / 16)) := by rw [hr]; field_simp; norm_num
  have heW : Real.exp 1 * W ≤ 25 / 16 := by
    have h3 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h2 : (n / (25 / 16)) ^ (M + 6) ≤ g W (M + 6) := by
    refine le_trans ?_ hg
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left hn0.le (by have := Real.exp_pos 1; positivity) heW
  rw [h1r, mul_pow]
  have h5 := cube_geo (M - 55)
  rw [Nat.cast_sub hM, show M - 55 + 61 = M + 6 by omega] at h5
  push_cast at h5
  rw [show (M : ℝ) - 55 + 61 = n by rw [hn]; ring] at h5
  have h6 : n * (5 / 8 : ℝ) ^ (M + 6) ≤ 1 / 10 / n ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hx : (0 : ℝ) ≤ (n / (25 / 16)) ^ (M + 6) := by positivity
  calc n * ((5 / 8) ^ (M + 6) * (n / (25 / 16)) ^ (M + 6)) = (n * (5 / 8) ^ (M + 6)) * (n / (25 / 16)) ^ (M + 6) := by ring
    _ ≤ (1 / 10 / n ^ 2) * g W (M + 6) := mul_le_mul h6 h2 hx (by positivity)

lemma expE {W : ℝ} (hW : W * Real.exp W = 1) : W * Real.exp (32 / 25 * W * Real.exp 1) ≤ 41 / 10 := by
  obtain ⟨hWlo, hWhi⟩ := W_bounds hW
  have hWpos := W_pos hW
  have h3 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have h1 : 32 / 25 * W * Real.exp 1 ≤ 1974 / 1000 := by nlinarith
  have h2 : Real.exp (1974 / 1000) ≤ 721 / 100 := by
    have e : Real.exp (1974 / 1000) * Real.exp (26 / 1000) = Real.exp 1 ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; norm_num
    have h4 := Real.add_one_le_exp (26 / 1000 : ℝ)
    have h5 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := pow_le_pow_left₀ h0.le h3.le 2
    have h6 := Real.exp_pos (1974 / 1000 : ℝ)
    norm_num at h5
    nlinarith
  have h7 := (Real.exp_le_exp.2 h1).trans h2
  have h8 := Real.exp_pos (32 / 25 * W * Real.exp 1)
  nlinarith

noncomputable def vv (n k : ℕ) : ℝ := ((n - k : ℕ) : ℝ) * (41 / 10) ^ (n - k) * ((k + 1).factorial : ℝ) / (n.factorial : ℝ)

lemma vv_mono_step {n k : ℕ} (hk : 4 ≤ k) (hn : k + 6 ≤ n) : vv n k ≤ vv n (k + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold vv
  rw [show k + 6 + d - k = (d + 5) + 1 by omega, show k + 6 + d - (k + 1) = d + 5 by omega,
    Nat.factorial_succ (k + 1), pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0 : ℝ) ≤ d := by positivity
  have h : ((d : ℝ) + 5 + 1) * (41 / 10) ≤ (d + 5) * (k + 1 + 1) := by nlinarith
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (41 / 10) ^ (d + 5) * ((k + 1).factorial : ℝ))
  linarith

lemma vv_mono {n k K : ℕ} (hk : 4 ≤ k) (hkK : k ≤ K) (hn : K + 5 ≤ n) : vv n k ≤ vv n K := by
  induction K, hkK using Nat.le_induction with
  | base => exact le_rfl
  | succ K hK ih => exact (ih (by omega)).trans (vv_mono_step (by omega) (by omega))

lemma vv5 (M : ℕ) : vv (M + 6) (M + 1) = 5 * (41 / 10) ^ 5 / (((M : ℝ) + 6) * (M + 5) * (M + 4) * (M + 3)) := by
  unfold vv
  rw [show M + 6 - (M + 1) = 5 by omega]
  have h := Nat.factorial_pos (M + 2)
  rw [show (M + 6).factorial = (M + 6) * ((M + 5) * ((M + 4) * ((M + 3) * (M + 2).factorial))) by
    simp only [Nat.factorial_succ]]
  push_cast
  field_simp

lemma vv6 (M : ℕ) : vv (M + 6) M = 6 * (41 / 10) ^ 6 / (((M : ℝ) + 6) * (M + 5) * (M + 4) * (M + 3) * (M + 2)) := by
  unfold vv
  rw [show M + 6 - M = 6 by omega]
  have h := Nat.factorial_pos (M + 1)
  rw [show (M + 6).factorial = (M + 6) * ((M + 5) * ((M + 4) * ((M + 3) * ((M + 2) * (M + 1).factorial)))) by
    simp only [Nat.factorial_succ]]
  push_cast
  field_simp

section dec
variable {W : ℝ} (hW : W * Real.exp W = 1) {n : ℕ} (hb : ∀ i, 4 ≤ i → i < n → b W i ≤ 2 / 5)
    (hb60 : ∀ i, 4 ≤ i → i ≤ 60 → b W i ≤ 1 / 10)
include hW hb hb60

lemma RB {K : Polynomial ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (hK : ∀ m, Op W K m ≤ κ * g W m) (s e k : ℕ) :
    ((R_poly n * (Polynomial.X ^ s * (K * (P3 + R_poly n) ^ e))).coeff k : ℝ) ≤
      2 / 5 * (κ * Psi W e (32 / 25) (k - s)) := by
  refine (coeff_R_mul (W_pos hW) hb _ k).trans ?_
  rw [Op_X_pow, F_eq]
  have := Op_KF (W_pos hW) hκ (by norm_num : (0 : ℝ) ≤ 32 / 25) hK (Op_TT hW hb hb60 (a_eq_aL 5 (by omega))) e (k - s)
  linarith

end dec

lemma PLe_1X (n : ℕ) : PLe (1 + Polynomial.X) (P3 + R_poly n) := by
  apply PLe.trans (Q := P3)
  · exact PLe.of_add P3_eq.symm
  · exact PLe.self_add _ _

lemma V3_eq : V3 = 2 + 8 * Polynomial.X := by
  unfold V3; simp [Polynomial.C_ofNat]

lemma up1 (n M : ℕ) : PLe ((P3 + R_poly n) ^ (M + 5))
    (P3 ^ (M + 5) + ((M + 5 : ℕ) : Polynomial ℕ) * (R_poly n * (1 + Polynomial.X) ^ (M + 4)) +
      ((2 * (M + 5) * (M + 4) : ℕ) : Polynomial ℕ) * (R_poly n * (Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (M + 3))) +
      ((8 * (M + 5) * (M + 4) : ℕ) : Polynomial ℕ) * (R_poly n * (Polynomial.X ^ 3 * (1 * (P3 + R_poly n) ^ (M + 3)))) +
      (((M + 5) * (M + 4) ^ 2 : ℕ) : Polynomial ℕ) * (R_poly n * (Polynomial.X ^ 4 * ((V3 * V3) * (P3 + R_poly n) ^ (M + 2)))) +
      (((M + 5) ^ 2 : ℕ) : Polynomial ℕ) * (R_poly n * (Polynomial.X ^ 4 * (D4 n * (P3 + R_poly n) ^ (M + 3))))) := by
  have h1 := pow2 P3 (R_poly n) (M + 3)
  have h2 := pow2 (1 + Polynomial.X) (Polynomial.X ^ 2 * V3) (M + 2)
  rw [← P3_eq] at h2
  have h3 : PLe (P3 ^ (M + 2)) ((P3 + R_poly n) ^ (M + 2)) := (PLe.self_add _ _).pow _
  have h4 : PLe ((1 + Polynomial.X) ^ (M + 3)) ((P3 + R_poly n) ^ (M + 3)) := (PLe_1X n).pow _
  have h5 : PLe (P3 ^ (M + 2 + 2)) ((1 + Polynomial.X) ^ (M + 4) +
      ((M + 4 : ℕ) : Polynomial ℕ) * (2 * (Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (M + 3)) +
        8 * Polynomial.X ^ 3 * (P3 + R_poly n) ^ (M + 3)) +
      (((M + 4) ^ 2 : ℕ) : Polynomial ℕ) * ((Polynomial.X ^ 2 * V3) ^ 2 * (P3 + R_poly n) ^ (M + 2))) := by
    refine h2.trans (PLe.add (PLe.add (PLe.refl _) ((PLe.refl _).mul ?_)) ((PLe.refl _).mul ((PLe.refl _).mul h3)))
    have e : Polynomial.X ^ 2 * V3 * (1 + Polynomial.X) ^ (M + 2 + 1) =
        2 * (Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (M + 3)) + 8 * Polynomial.X ^ 3 * (1 + Polynomial.X) ^ (M + 3) := by
      rw [V3_eq]; ring
    rw [e]
    exact (PLe.refl _).add ((PLe.refl _).mul h4)
  refine h1.trans ?_
  have h6 := ((PLe.refl (P3 ^ (M + 3 + 2))).add ((PLe.refl ((M + 3 + 2 : ℕ) : Polynomial ℕ)).mul ((PLe.refl (R_poly n)).mul h5))).add
    (PLe.refl ((((M + 3 + 2) ^ 2 : ℕ) : Polynomial ℕ) * (R_poly n ^ 2 * (P3 + R_poly n) ^ (M + 3))))
  refine h6.trans ?_
  apply PLe.of_add (R := 0)
  have e : R_poly n ^ 2 = R_poly n * (Polynomial.X ^ 4 * D4 n) := by rw [← R_eq]; ring
  rw [e]
  generalize P3 + R_poly n = F
  generalize D4 n = D
  push_cast
  ring

lemma up2 (n M : ℕ) : PLe ((P3 + R_poly n) ^ (2 * M + 8))
    (P3 ^ (2 * M + 8) + ((2 * M + 8 : ℕ) : Polynomial ℕ) * (R_poly n * (1 + Polynomial.X) ^ (2 * M + 7)) +
      (((2 * M + 8) * (2 * M + 7) : ℕ) : Polynomial ℕ) * (R_poly n * (Polynomial.X ^ 2 * (V3 * (P3 + R_poly n) ^ (2 * M + 6)))) +
      (((2 * M + 8) ^ 2 : ℕ) : Polynomial ℕ) * (R_poly n * (Polynomial.X ^ 4 * (D4 n * (P3 + R_poly n) ^ (2 * M + 6))))) := by
  have h1 := pow2 P3 (R_poly n) (2 * M + 6)
  have h2 := pow1 (1 + Polynomial.X) (Polynomial.X ^ 2 * V3) (2 * M + 6)
  rw [← P3_eq] at h2
  have h3 : PLe (P3 ^ (2 * M + 6)) ((P3 + R_poly n) ^ (2 * M + 6)) := (PLe.self_add _ _).pow _
  have h5 := h2.trans (PLe.add (PLe.refl _) ((PLe.refl _).mul ((PLe.refl _).mul h3)))
  refine h1.trans ?_
  have h6 := ((PLe.refl (P3 ^ (2 * M + 6 + 2))).add ((PLe.refl ((2 * M + 6 + 2 : ℕ) : Polynomial ℕ)).mul ((PLe.refl (R_poly n)).mul h5))).add
    (PLe.refl ((((2 * M + 6 + 2) ^ 2 : ℕ) : Polynomial ℕ) * (R_poly n ^ 2 * (P3 + R_poly n) ^ (2 * M + 6))))
  refine h6.trans ?_
  apply PLe.of_add (R := 0)
  have e : R_poly n ^ 2 = R_poly n * (Polynomial.X ^ 4 * D4 n) := by rw [← R_eq]; ring
  rw [e]
  generalize P3 + R_poly n = F
  generalize D4 n = D
  push_cast
  ring

noncomputable def Main (M : ℕ) : ℝ :=
  ((M : ℝ) + 5) * ((R_poly (M + 6) * (1 + Polynomial.X) ^ (M + 4)).coeff (M + 5) : ℝ) +
    2 * ((M : ℝ) + 5) * (M + 4) * ((R_poly (M + 6) * (Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (M + 3))).coeff (M + 5) : ℝ) +
    (2 * (M : ℝ) + 8) * ((R_poly (M + 6) * (1 + Polynomial.X) ^ (2 * M + 7)).coeff (M + 4) : ℝ)

lemma a_lower (M : ℕ) : Main M ≤ (a (M + 6) : ℝ) := by
  rw [a_n_eq_sum_P3_add_R (by omega : 4 ≤ M + 6), Finset.sum_range_succ, Finset.sum_range_succ,
    show M + 6 - (M + 5) = 1 by omega, show M + 6 - (M + 4) = 2 by omega, mul_one,
    show (M + 4) * 2 = 2 * M + 8 by ring]
  have h1 : PLe (((M + 5 : ℕ) : Polynomial ℕ) * (R_poly (M + 6) * (1 + Polynomial.X) ^ (M + 4)) +
      ((2 * (M + 5) * (M + 4) : ℕ) : Polynomial ℕ) * (R_poly (M + 6) * (Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (M + 3))))
      ((P3 + R_poly (M + 6)) ^ (M + 5)) := by
    have k1 := pow_low P3 (R_poly (M + 6)) (M + 4)
    have k2 := pow_low (1 + Polynomial.X) (Polynomial.X ^ 2 * V3) (M + 3)
    rw [← P3_eq] at k2
    refine PLe.trans ?_ (((PLe.refl _).add ((PLe.refl _).mul ((PLe.refl _).mul k2))).trans k1)
    apply PLe.of_add (R := P3 ^ (M + 5) + ((8 * (M + 5) * (M + 4) : ℕ) : Polynomial ℕ) *
      (R_poly (M + 6) * (Polynomial.X ^ 3 * (1 + Polynomial.X) ^ (M + 3))))
    rw [V3_eq]
    push_cast
    ring
  have h2 : PLe (((2 * M + 8 : ℕ) : Polynomial ℕ) * (R_poly (M + 6) * (1 + Polynomial.X) ^ (2 * M + 7)))
      ((P3 + R_poly (M + 6)) ^ (2 * M + 8)) := by
    have k1 := pow_low P3 (R_poly (M + 6)) (2 * M + 7)
    refine PLe.trans ?_ (((PLe.refl _).add ((PLe.refl _).mul ((PLe.refl _).mul ((PLe.of_add P3_eq.symm).pow _)))).trans k1)
    apply PLe.of_add (R := P3 ^ (2 * M + 8))
    push_cast
    ring
  have c1 := h1 (M + 5)
  have c2 := h2 (M + 4)
  simp only [Polynomial.coeff_add, Polynomial.coeff_natCast_mul] at c1 c2
  have c1' : ((M : ℝ) + 5) * ((R_poly (M + 6) * (1 + Polynomial.X) ^ (M + 4)).coeff (M + 5) : ℝ) +
    2 * ((M : ℝ) + 5) * (M + 4) * ((R_poly (M + 6) * (Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (M + 3))).coeff (M + 5) : ℝ) ≤
      (((P3 + R_poly (M + 6)) ^ (M + 5)).coeff (M + 5) : ℝ) := by exact_mod_cast c1
  have c2' : (2 * (M : ℝ) + 8) * ((R_poly (M + 6) * (1 + Polynomial.X) ^ (2 * M + 7)).coeff (M + 4) : ℝ) ≤
      (((P3 + R_poly (M + 6)) ^ (2 * M + 8)).coeff (M + 4) : ℝ) := by exact_mod_cast c2
  have h0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range (M + 4), (((P3 + R_poly (M + 6)) ^ (k * (M + 6 - k))).coeff k : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold Main
  linarith

lemma Psi_num {W : ℝ} (hW : W * Real.exp W = 1) {m p e : ℕ} {z K D : ℝ} (hm : 55 ≤ m)
    (hz0 : 0 ≤ z) (hz3 : z ≤ 3) (he : (e : ℝ) * (32 / 25) * (56715 / 100000) ≤ z * m)
    (hK : SS z * (56715 / 100000) ^ p ≤ K) (hD : 0 < D) (hfac : ((m + p).factorial : ℝ) = D * (m.factorial : ℝ)) :
    Psi W e (32 / 25) m ≤ K / D * g W (m + p) := by
  have hWpos := W_pos hW
  have hWhi := (W_bounds hW).2
  have h1 := Psi_le hW (n := m + p) (e := e) (c := 32 / 25) (by norm_num) hm (by omega) hz0 hz3
    (le_trans (mul_le_mul_of_nonneg_left hWhi.le (by positivity)) he)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (g_nonneg hWpos _))
  rw [hfac, Nat.add_sub_cancel_left]
  have hf : (0 : ℝ) < m.factorial := by positivity
  have e1 : (m.factorial : ℝ) / (D * m.factorial) = 1 / D := by field_simp
  rw [e1]
  have hS : 0 ≤ SS z := by unfold SS; positivity
  have h2 : W ^ p ≤ (56715 / 100000) ^ p := pow_le_pow_left₀ hWpos.le hWhi.le p
  have h3 := (mul_le_mul_of_nonneg_left h2 hS).trans hK
  calc SS z * (1 / D * W ^ p) = SS z * W ^ p / D := by ring
    _ ≤ K / D := div_le_div_of_nonneg_right h3 hD.le

lemma comb {C ψ κ K D c G N2 : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (hG : 0 ≤ G) (hψ : ψ ≤ K / D * G)
    (hD : 0 < D) (hN : 0 < N2) (h : C * (2 / 5 * κ * K) * N2 ≤ c * D) :
    C * (2 / 5 * (κ * ψ)) ≤ c / N2 * G := by
  have h1 : C * (2 / 5 * (κ * ψ)) ≤ C * (2 / 5 * (κ * (K / D * G))) := by gcongr
  refine h1.trans ?_
  have h2 : C * (2 / 5 * κ * K) / D ≤ c / N2 := by
    rw [div_le_div_iff₀ hD hN]; exact h
  calc C * (2 / 5 * (κ * (K / D * G))) = C * (2 / 5 * κ * K) / D * G := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hG

lemma f3 (M : ℕ) : ((M + 3 + 3).factorial : ℝ) = (((M : ℝ) + 6) * (M + 5) * (M + 4)) * ((M + 3).factorial : ℝ) := by
  simp only [show M + 3 + 3 = M + 3 + 1 + 1 + 1 by rfl, Nat.factorial_succ (M + 3 + 1 + 1), Nat.factorial_succ (M + 3 + 1), Nat.factorial_succ (M + 3)]
  push_cast; ring

lemma f4 (M : ℕ) : ((M + 2 + 4).factorial : ℝ) = (((M : ℝ) + 6) * (M + 5) * (M + 4) * (M + 3)) * ((M + 2).factorial : ℝ) := by
  rw [show M + 2 + 4 = M + 3 + 3 by omega, f3, show M + 3 = M + 2 + 1 by rfl, Nat.factorial_succ (M + 2)]
  push_cast; ring

lemma f5 (M : ℕ) : ((M + 1 + 5).factorial : ℝ) = (((M : ℝ) + 6) * (M + 5) * (M + 4) * (M + 3) * (M + 2)) * ((M + 1).factorial : ℝ) := by
  rw [show M + 1 + 5 = M + 2 + 4 by omega, f4, show M + 2 = M + 1 + 1 by rfl, Nat.factorial_succ (M + 1)]
  push_cast; ring

lemma f6 (M : ℕ) : ((M + 6).factorial : ℝ) = (((M : ℝ) + 6) * (M + 5) * (M + 4) * (M + 3) * (M + 2) * (M + 1)) * (M.factorial : ℝ) := by
  rw [show M + 6 = M + 1 + 5 by omega, f5, Nat.factorial_succ M]
  push_cast; ring

lemma Op_V3sq {W : ℝ} (hW : W * Real.exp W = 1) (m : ℕ) : Op W (V3 * V3) m ≤ 9 * g W m := by
  have := Op_mul_le (by norm_num : (0 : ℝ) ≤ 3) (Op_V3 hW) (Op_V3 hW) m
  linarith

section dec2
variable {W : ℝ} (hW : W * Real.exp W = 1) {M : ℕ} (hM : 55 ≤ M)
    (hb : ∀ i, 4 ≤ i → i < M + 6 → b W i ≤ 2 / 5)
    (hb60 : ∀ i, 4 ≤ i → i ≤ 60 → b W i ≤ 1 / 10)
include hW hM hb hb60

lemma T1 : (((P3 + R_poly (M + 6)) ^ (M + 5)).coeff (M + 5) : ℝ) ≤ ((P3 ^ (M + 5)).coeff (M + 5) : ℝ) +
    (((M : ℝ) + 5) * ((R_poly (M + 6) * (1 + Polynomial.X) ^ (M + 4)).coeff (M + 5) : ℝ) +
    2 * ((M : ℝ) + 5) * (M + 4) * ((R_poly (M + 6) * (Polynomial.X ^ 2 * (1 + Polynomial.X) ^ (M + 3))).coeff (M + 5) : ℝ)) +
    335 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by
  have c := up1 (M + 6) M (M + 5)
  simp only [Polynomial.coeff_add, Polynomial.coeff_natCast_mul] at c
  have c' := (Nat.cast_le (α := ℝ)).2 c
  push_cast at c'
  have hWpos := W_pos hW
  have hG := g_nonneg hWpos (M + 6)
  have hMR : (55 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨t, ht, hMt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (M : ℝ) = 55 + t := ⟨M - 55, by linarith, by ring⟩
  have e1 := RB hW hb hb60 (by norm_num : (0 : ℝ) ≤ 1) (Op_one_le hWpos) 3 (M + 3) (M + 5)
  have e2 := RB hW hb hb60 (by norm_num : (0 : ℝ) ≤ 9) (Op_V3sq hW) 4 (M + 2) (M + 5)
  have e3 := RB hW hb hb60 (by norm_num : (0 : ℝ) ≤ 2000) (Op_D4 hW hb) 4 (M + 3) (M + 5)
  rw [show M + 5 - 3 = M + 2 by omega] at e1
  rw [show M + 5 - 4 = M + 1 by omega] at e2 e3
  have p1 := Psi_num hW (m := M + 2) (p := 4) (e := M + 3) (z := 76 / 100) (K := 2254 / 10000) (by omega) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by unfold SS; norm_num) (by positivity) (f4 M)
  have p2 := Psi_num hW (m := M + 1) (p := 5) (e := M + 2) (z := 76 / 100) (K := 1279 / 10000) (by omega) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by unfold SS; norm_num) (by positivity) (f5 M)
  have p3 := Psi_num hW (m := M + 1) (p := 5) (e := M + 3) (z := 76 / 100) (K := 1279 / 10000) (by omega) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by unfold SS; norm_num) (by positivity) (f5 M)
  have q1 := comb (C := 8 * ((M : ℝ) + 5) * (M + 4)) (κ := 1) (c := 80 / 100) (N2 := ((M : ℝ) + 6) ^ 2) (by positivity) (by norm_num) hG p1
    (by positivity) (by positivity) (by rw [hMt, ← sub_nonneg]; ring_nf; positivity)
  have q2 := comb (C := ((M : ℝ) + 5) * (M + 4) ^ 2) (κ := 9) (c := 55 / 100) (N2 := ((M : ℝ) + 6) ^ 2) (by positivity) (by norm_num) hG p2
    (by positivity) (by positivity) (by rw [hMt, ← sub_nonneg]; ring_nf; positivity)
  have q3 := comb (C := ((M : ℝ) + 5) ^ 2) (κ := 2000) (c := 200 / 100) (N2 := ((M : ℝ) + 6) ^ 2) (by positivity) (by norm_num) hG p3
    (by positivity) (by positivity) (by rw [hMt, ← sub_nonneg]; ring_nf; positivity)
  have r1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 8 * ((M : ℝ) + 5) * (M + 4))
  have r2 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ ((M : ℝ) + 5) * (M + 4) ^ 2)
  have r3 := mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ ((M : ℝ) + 5) ^ 2)
  have s : 335 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) = 80 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) +
    55 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) + 200 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by ring
  rw [s]
  have q1' := r1.trans q1
  have q2' := r2.trans q2
  have q3' := r3.trans q3
  linarith

lemma T2 : (((P3 + R_poly (M + 6)) ^ (2 * M + 8)).coeff (M + 4) : ℝ) ≤ ((P3 ^ (2 * M + 8)).coeff (M + 4) : ℝ) +
    (2 * (M : ℝ) + 8) * ((R_poly (M + 6) * (1 + Polynomial.X) ^ (2 * M + 7)).coeff (M + 4) : ℝ) +
    290 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by
  have c := up2 (M + 6) M (M + 4)
  simp only [Polynomial.coeff_add, Polynomial.coeff_natCast_mul] at c
  have c' := (Nat.cast_le (α := ℝ)).2 c
  push_cast at c'
  have hWpos := W_pos hW
  have hG := g_nonneg hWpos (M + 6)
  have hMR : (55 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨t, ht, hMt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (M : ℝ) = 55 + t := ⟨M - 55, by linarith, by ring⟩
  have e1 := RB hW hb hb60 (by norm_num : (0 : ℝ) ≤ 3) (Op_V3 hW) 2 (2 * M + 6) (M + 4)
  have e2 := RB hW hb hb60 (by norm_num : (0 : ℝ) ≤ 2000) (Op_D4 hW hb) 4 (2 * M + 6) (M + 4)
  rw [show M + 4 - 2 = M + 2 by omega] at e1
  rw [show M + 4 - 4 = M by omega] at e2
  have p1 := Psi_num hW (m := M + 2) (p := 4) (e := 2 * M + 6) (z := 154 / 100) (K := 5335 / 10000) (by omega) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by unfold SS; norm_num) (by positivity) (f4 M)
  have p2 := Psi_num hW (m := M) (p := 6) (e := 2 * M + 6) (z := 154 / 100) (K := 1717 / 10000) (by omega) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by unfold SS; norm_num) (by positivity) (f6 M)
  have q1 := comb (C := (2 * (M : ℝ) + 8) * (2 * M + 7)) (κ := 3) (c := 270 / 100) (N2 := ((M : ℝ) + 6) ^ 2) (by positivity) (by norm_num) hG p1
    (by positivity) (by positivity) (by rw [hMt, ← sub_nonneg]; ring_nf; positivity)
  have q2 := comb (C := (2 * (M : ℝ) + 8) ^ 2) (κ := 2000) (c := 20 / 100) (N2 := ((M : ℝ) + 6) ^ 2) (by positivity) (by norm_num) hG p2
    (by positivity) (by positivity) (by rw [hMt, ← sub_nonneg]; ring_nf; positivity)
  have r1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (2 * (M : ℝ) + 8) * (2 * M + 7))
  have r2 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ (2 * (M : ℝ) + 8) ^ 2)
  have s : 290 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) = 270 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) +
    20 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by ring
  rw [s]
  have q1' := r1.trans q1
  have q2' := r2.trans q2
  linarith

lemma Tk (k d : ℕ) (hd : 1 ≤ d) : (((P3 + R_poly (M + 6)) ^ (k * d)).coeff k : ℝ) ≤ ((P3 ^ (k * d)).coeff k : ℝ) +
    ((k * d : ℕ) : ℝ) * (2 / 5 * (1 * Psi W (k * d - 1) (32 / 25) k)) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp
  obtain ⟨e, he⟩ : ∃ e, k * d = e + 1 := ⟨k * d - 1, by have := Nat.mul_pos h0 hd; omega⟩
  rw [he, Nat.add_sub_cancel]
  have c := pow1 P3 (R_poly (M + 6)) e k
  simp only [Polynomial.coeff_add, Polynomial.coeff_natCast_mul] at c
  have c' := (Nat.cast_le (α := ℝ)).2 c
  push_cast at c'
  have e1 := RB hW hb hb60 (by norm_num : (0 : ℝ) ≤ 1) (Op_one_le (W_pos hW)) 0 e k
  rw [pow_zero, one_mul, one_mul, Nat.sub_zero] at e1
  have r1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (e : ℝ) + 1)
  push_cast
  linarith

omit hM hb hb60 in
lemma Tk_crude (k : ℕ) (hk : k < M + 2) :
    ((k * (M + 6 - k) : ℕ) : ℝ) * (2 / 5 * (1 * Psi W (k * (M + 6 - k) - 1) (32 / 25) k)) ≤
      if 4 ≤ k then 2 / 5 * vv (M + 6) k * g W (M + 6) else 0 := by
  have hWpos := W_pos hW
  have hG := g_nonneg hWpos (M + 6)
  split_ifs with h4
  · have h1 := Psi_crude hW (m := k) (n := M + 6) (e := k * (M + 6 - k) - 1) (d := M + 6 - k) (c := 32 / 25) (by norm_num)
      (by omega) (by rw [mul_comm]; omega)
    set d := M + 6 - k
    have h2 : Real.exp (32 / 25 * W * Real.exp 1) ^ d * ((k.factorial : ℝ) / ((M + 6).factorial : ℝ) * W ^ d) ≤
        (41 / 10) ^ d * ((k.factorial : ℝ) / ((M + 6).factorial : ℝ)) := by
      have h3 := pow_le_pow_left₀ (by positivity) (expE hW) d
      rw [mul_pow] at h3
      have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (k.factorial : ℝ) / ((M + 6).factorial : ℝ))
      linarith
    have h5 := h1.trans (mul_le_mul_of_nonneg_right h2 hG)
    have h6 : (k : ℝ) * (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast
      have : (0 : ℝ) ≤ k.factorial := by positivity
      linarith
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ ((k * d : ℕ) : ℝ) * (2 / 5))
    have h8 := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ 2 / 5 * (d : ℝ) * (41 / 10) ^ d / ((M + 6).factorial : ℝ) * g W (M + 6))
    unfold vv
    push_cast at h7 ⊢
    calc (k : ℝ) * d * (2 / 5 * (1 * Psi W (k * d - 1) (32 / 25) k)) = (k : ℝ) * d * (2 / 5) * Psi W (k * d - 1) (32 / 25) k := by ring
      _ ≤ _ := h7
      _ = (k : ℝ) * (k.factorial : ℝ) * (2 / 5 * (d : ℝ) * (41 / 10) ^ d / ((M + 6).factorial : ℝ) * g W (M + 6)) := by ring
      _ ≤ _ := h8
      _ = _ := by ring
  · unfold Psi
    rw [show k - 3 = 0 by omega]
    simp

omit hb hb60 in
lemma crude_sum : ∑ k ∈ Finset.range (M + 2), ((k * (M + 6 - k) : ℕ) : ℝ) * (2 / 5 * (1 * Psi W (k * (M + 6 - k) - 1) (32 / 25) k)) ≤
    450 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by
  have hWpos := W_pos hW
  have hG := g_nonneg hWpos (M + 6)
  have hMR : (55 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨t, ht, hMt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (M : ℝ) = 55 + t := ⟨M - 55, by linarith, by ring⟩
  have v0 : 0 ≤ vv (M + 6) M := by unfold vv; positivity
  have h1 : ∀ k ∈ Finset.range (M + 1), ((k * (M + 6 - k) : ℕ) : ℝ) * (2 / 5 * (1 * Psi W (k * (M + 6 - k) - 1) (32 / 25) k)) ≤
      2 / 5 * vv (M + 6) M * g W (M + 6) := by
    intro k hk
    rw [Finset.mem_range] at hk
    refine (Tk_crude hW k (by omega)).trans ?_
    split_ifs with h4
    · have := vv_mono (n := M + 6) h4 (by omega : k ≤ M) (by omega)
      gcongr
    · positivity
  have h2 := Tk_crude hW (M := M) (M + 1) (by omega)
  rw [if_pos (by omega)] at h2
  rw [Finset.sum_range_succ]
  have h3 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  rw [vv5] at h2
  rw [vv6, show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; rfl] at h3
  have h4 : 2 / 5 * (5 * (41 / 10) ^ 5 / (((M : ℝ) + 6) * (M + 5) * (M + 4) * (M + 3))) ≤ 75 / 100 / ((M : ℝ) + 6) ^ 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), hMt, ← sub_nonneg]
    ring_nf; positivity
  have h5 : ((M : ℝ) + 1) * (2 / 5 * (6 * (41 / 10) ^ 6 / (((M : ℝ) + 6) * (M + 5) * (M + 4) * (M + 3) * (M + 2)))) ≤ 375 / 100 / ((M : ℝ) + 6) ^ 2 := by
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), hMt, ← sub_nonneg]
    ring_nf; positivity
  have h6 := mul_le_mul_of_nonneg_right h4 hG
  have h7 := mul_le_mul_of_nonneg_right h5 hG
  have s : 450 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) = 375 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) +
    75 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by ring
  rw [s]
  refine add_le_add (h3.trans (le_trans (le_of_eq (by ring)) h7)) (h2.trans h6)

lemma a_upper : (a (M + 6) : ℝ) ≤ Main M + 14 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by
  have hWpos := W_pos hW
  have hG := g_nonneg hWpos (M + 6)
  have hMR : (55 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨t, ht, hMt⟩ : ∃ t : ℝ, 0 ≤ t ∧ (M : ℝ) = 55 + t := ⟨M - 55, by linarith, by ring⟩
  have h0 := S0_bound hW M hM
  have h1 := T1 hW hM hb hb60
  have h2 := T2 hW hM hb hb60
  have h5 := crude_sum hW hM
  have k3 := Tk hW hM hb hb60 (M + 3) 3 (by omega)
  have k4 := Tk hW hM hb hb60 (M + 2) 4 (by omega)
  have p3 := Psi_num hW (m := M + 3) (p := 3) (e := (M + 3) * 3 - 1) (z := 218 / 100) (K := 19135 / 10000) (by omega) (by norm_num) (by norm_num)
    (by rw [Nat.cast_sub (by omega)]; push_cast; linarith) (by unfold SS; norm_num) (by positivity) (f3 M)
  have p4 := Psi_num hW (m := M + 2) (p := 4) (e := (M + 2) * 4 - 1) (z := 291 / 100) (K := 2305 / 1000) (by omega) (by norm_num) (by norm_num)
    (by rw [Nat.cast_sub (by omega)]; push_cast; linarith) (by unfold SS; norm_num) (by positivity) (f4 M)
  have q3 := comb (C := (((M + 3) * 3 : ℕ) : ℝ)) (κ := 1) (c := 240 / 100) (N2 := ((M : ℝ) + 6) ^ 2) (by positivity) (by norm_num) hG p3
    (by positivity) (by positivity) (by push_cast; rw [hMt, ← sub_nonneg]; ring_nf; positivity)
  have q4 := comb (C := (((M + 2) * 4 : ℕ) : ℝ)) (κ := 1) (c := 10 / 100) (N2 := ((M : ℝ) + 6) ^ 2) (by positivity) (by norm_num) hG p4
    (by positivity) (by positivity) (by push_cast; rw [hMt, ← sub_nonneg]; ring_nf; positivity)
  have hs : ∑ k ∈ Finset.range (M + 2), (((P3 + R_poly (M + 6)) ^ (k * (M + 6 - k))).coeff k : ℝ) ≤
      ∑ k ∈ Finset.range (M + 2), ((P3 ^ (k * (M + 6 - k))).coeff k : ℝ) +
      ∑ k ∈ Finset.range (M + 2), ((k * (M + 6 - k) : ℕ) : ℝ) * (2 / 5 * (1 * Psi W (k * (M + 6 - k) - 1) (32 / 25) k)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    exact Tk hW hM hb hb60 k _ (by omega)
  rw [a_n_eq_sum_P3_add_R (by omega : 4 ≤ M + 6)]
  simp only [Finset.sum_range_succ _ (M + 5), Finset.sum_range_succ _ (M + 4), Finset.sum_range_succ _ (M + 3),
    Finset.sum_range_succ _ (M + 2)] at h0 ⊢
  rw [show M + 6 - (M + 5) = 1 by omega, show M + 6 - (M + 4) = 2 by omega, show M + 6 - (M + 3) = 3 by omega,
    show M + 6 - (M + 2) = 4 by omega, mul_one, show (M + 4) * 2 = 2 * M + 8 by ring] at h0 ⊢
  have s : 14 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) = 1 / 10 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) +
    335 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) + 290 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) +
    240 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) + 10 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) +
    450 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) + 65 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by ring
  have hz : 0 ≤ 65 / 100 / ((M : ℝ) + 6) ^ 2 * g W (M + 6) := by positivity
  rw [s]
  unfold Main
  linarith

end dec2

lemma one_sub_le_rpow {W x : ℝ} (hW : W * Real.exp W = 1) (hx : 0 < x) (hx1 : x ≤ 1) :
    x ≤ x ^ alpha W := by
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith : alpha W ≤ 1)
  rwa [Real.rpow_one] at this

lemma g_div {W : ℝ} (hWpos : 0 < W) {N j : ℕ} (hj : j < N) :
    g W (N + 3 - j) / g W (N + 4) = ((N + 3 - j).factorial : ℝ) / ((N + 4).factorial : ℝ) * W ^ (j + 1) *
      (1 - (j + 1 : ℝ) / (N + 4)) ^ alpha W := by
  have h1 : (1 - (j + 1 : ℝ) / (N + 4)) = ((N + 3 - j : ℕ) : ℝ) / ((N + 4 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp; ring
  rw [h1, Real.div_rpow (by positivity) (by positivity)]
  unfold g
  have h2 : W ^ (N + 4) = W ^ (N + 3 - j) * W ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  have h3 : (0 : ℝ) < ((N + 4 : ℕ) : ℝ) ^ alpha W := Real.rpow_pos_of_pos (by positivity) _
  rw [h2]
  field_simp

noncomputable def rr (N i : ℕ) : ℝ :=
  (2 * N + 4) * ((2 * N + 3).choose i : ℝ) * (i.factorial : ℝ) * ((N + 2 - i).factorial : ℝ) / ((N + 3).factorial : ℝ)

lemma rr_zero (N : ℕ) : rr N 0 = (2 * N + 4) / (N + 3) := by
  unfold rr
  rw [Nat.factorial_succ (N + 2)]
  push_cast
  simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.sub_zero]
  have : ((N + 2).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma rr_succ (N i : ℕ) (hi : i < N + 2) : rr N (i + 1) * (N + 2 - i) = rr N i * (2 * N + 3 - i) := by
  unfold rr
  have h1 : ((2 * N + 3).choose (i + 1) : ℝ) * (i + 1) = ((2 * N + 3).choose i : ℝ) * (2 * N + 3 - i) := by
    have := Nat.choose_succ_right_eq (2 * N + 3) i
    have h2 : (((2 * N + 3).choose (i + 1) * (i + 1) : ℕ) : ℝ) = (((2 * N + 3).choose i * (2 * N + 3 - i) : ℕ) : ℝ) := by
      rw [this]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h2
    push_cast at h2
    exact h2
  have h3 : ((N + 2 - i).factorial : ℝ) = (N + 2 - i) * ((N + 2 - (i + 1)).factorial : ℝ) := by
    rw [show N + 2 - i = (N + 2 - (i + 1)) + 1 by omega, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h3, Nat.factorial_succ i]
  push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  rw [show N + 2 - (i + 1) = N + 1 - i by omega] at *
  linear_combination (2 * (N : ℝ) + 4) * (i.factorial : ℝ) * (N + 2 - i) * ((N + 1 - i).factorial : ℝ) * h1

lemma rr_nonneg (N i : ℕ) : 0 ≤ rr N i := by unfold rr; positivity

lemma rr_lower (N i : ℕ) (hi : i < N + 2) (hN : 1 ≤ N) :
    (2 : ℝ) ^ (i + 1) * (1 - 2 / (N + 4)) ≤ rr N i := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (2 : ℝ) * (1 - 1 / (N + 3)) ≤ rr N 0 := by
    rw [rr_zero]; apply le_of_eq; field_simp; ring
  have h1 : (4 : ℝ) * (1 - 2 / (N + 4)) ≤ rr N 1 := by
    have h := rr_succ N 0 (by omega)
    rw [rr_zero] at h
    simp only [Nat.cast_zero, sub_zero, zero_add] at h
    have e : rr N 1 = (2 * N + 3) * (2 * N + 4) / ((N + 3) * (N + 2)) := by
      rw [eq_div_iff (by positivity)]
      have h5 : ((N : ℝ) + 3) ≠ 0 := by positivity
      field_simp at h
      linarith
    rw [e, le_div_iff₀ (by positivity)]
    have : (1 - 2 / ((N : ℝ) + 4)) = (N + 2) / (N + 4) := by field_simp; ring
    rw [this, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : ∀ k, k + 1 < N + 2 → (2 : ℝ) ^ (k + 2) * (1 - 2 / (N + 4)) ≤ rr N (k + 1) := by
    intro k
    induction k with
    | zero => intro _; norm_num; norm_num at h1; exact h1
    | succ k ih =>
      intro hk
      have h := rr_succ N (k + 1) (by omega)
      have ihk := ih (by omega)
      have hkR : (k : ℝ) + 1 + 1 ≤ N + 1 := by exact_mod_cast (by omega : k + 1 + 1 ≤ N + 1)
      push_cast at h
      have hpos : (0 : ℝ) < N + 2 - (k + 1) := by linarith
      have hrn := rr_nonneg N (k + 1)
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have h3 : rr N (k + 1) * (2 * (N + 2 - (k + 1))) ≤ rr N (k + 1 + 1) * (N + 2 - (k + 1)) := by
        rw [h]; exact mul_le_mul_of_nonneg_left (by linarith) hrn
      have h4 : rr N (k + 1) * 2 ≤ rr N (k + 1 + 1) := by
        apply le_of_mul_le_mul_right _ hpos; linarith
      rw [show (2 : ℝ) ^ (k + 1 + 2) = 2 ^ (k + 2) * 2 by ring]
      linarith
  rcases i with _ | k
  · refine le_trans ?_ h0
    have : 1 / ((N : ℝ) + 3) ≤ 2 / (N + 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    rw [zero_add, pow_one]; linarith
  · exact h2 k hi

lemma rr_upper_small (N i : ℕ) (hi : i ≤ 2) (hN : 4 ≤ N) : rr N i ≤ (2 : ℝ) ^ (i + 1) := by
  have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : rr N 0 ≤ 2 := by rw [rr_zero, div_le_iff₀ (by positivity)]; linarith
  have h := rr_succ N 0 (by omega)
  have h' := rr_succ N 1 (by omega)
  have n0 := rr_nonneg N 0
  have n1 := rr_nonneg N 1
  push_cast at h h'
  simp only [sub_zero, zero_add] at h
  have h1 : rr N 1 ≤ 4 := by
    apply le_of_mul_le_mul_right _ (by linarith : (0 : ℝ) < N + 2); nlinarith
  have h2 : rr N 2 ≤ 8 := by
    apply le_of_mul_le_mul_right _ (by linarith : (0 : ℝ) < N + 2 - 1); nlinarith
  interval_cases i
  · norm_num; exact h0
  · norm_num; exact h1
  · norm_num; exact h2

lemma rr_upper (N i : ℕ) (hi : 2 * (i + 4) ≤ N + 4) :
    rr N (i + 3) ≤ (2 : ℝ) ^ (i + 4) * (1 + 2 ^ (i + 4) / (4 * (N + 4))) := by
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (by omega : 4 ≤ N)
  induction i with
  | zero =>
    have h2 := rr_upper_small N 2 le_rfl (by omega)
    have h := rr_succ N 2 (by omega)
    push_cast at h
    norm_num at h2 h ⊢
    apply le_of_mul_le_mul_right _ (by linarith : (0 : ℝ) < N)
    rw [h]
    have e : (16 : ℝ) * (1 + 16 / (4 * (N + 4))) * N = (16 * N * (N + 8)) / (N + 4) := by field_simp; ring
    rw [e, le_div_iff₀ (by linarith)]
    have := rr_nonneg N 2
    nlinarith [mul_le_mul_of_nonneg_right h2 (by nlinarith : (0 : ℝ) ≤ (2 * N + 3 - 2) * (N + 4))]
  | succ i ih =>
    have ihk := ih (by omega)
    have h := rr_succ N (i + 3) (by omega)
    push_cast at h
    have hiN : 2 * ((i : ℝ) + 5) ≤ N + 4 := by exact_mod_cast (by omega : 2 * (i + 5) ≤ N + 4)
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have hpw : (8 : ℝ) * (i + 2) ≤ 2 ^ (i + 4) := by
      have : i + 2 ≤ 2 ^ (i + 1) := by
        have := Nat.lt_two_pow_self (n := i + 1); omega
      have h3 : ((i + 2 : ℕ) : ℝ) ≤ ((2 ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h3
      rw [show (2 : ℝ) ^ (i + 4) = 8 * 2 ^ (i + 1) by ring]
      linarith
    set u : ℝ := 2 ^ (i + 4) with hu
    have hu0 : 0 < u := by positivity
    have hpos : (0 : ℝ) < N + 2 - (i + 3) := by linarith
    apply le_of_mul_le_mul_right _ hpos
    rw [show i + 1 + 3 = i + 3 + 1 by omega, h, show (2 : ℝ) ^ (i + 1 + 4) = 2 * u by rw [hu]; ring]
    have hn4 : (0 : ℝ) < N + 4 := by linarith
    have hfac : (0 : ℝ) ≤ 2 * N + 3 - (i + 3) := by linarith
    refine (mul_le_mul_of_nonneg_right ihk hfac).trans ?_
    have e1 : u * (1 + u / (4 * (N + 4))) * (2 * N + 3 - (i + 3)) =
        u * ((4 * (N + 4) + u) * (2 * N + 3 - (i + 3))) / (4 * (N + 4)) := by field_simp
    have e2 : 2 * u * (1 + 2 * u / (4 * (N + 4))) * (N + 2 - (i + 3)) =
        u * (2 * (4 * (N + 4) + 2 * u) * (N + 2 - (i + 3))) / (4 * (N + 4)) := by field_simp
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hu0.le
    nlinarith [mul_le_mul_of_nonneg_right hpw hn4.le, mul_nonneg hu0.le (by linarith : (0 : ℝ) ≤ N + 4 - 2 * (i + 5)), mul_nonneg hu0.le hi0]

lemma rr_crude (N i : ℕ) (hi : i < N + 2) : rr N i ≤ (2 : ℝ) ^ (i + 1) * Real.exp 1 ^ (i + 2) := by
  have h1 := desc_exp (N + 4) (i + 2) (by omega)
  rw [show N + 4 - (i + 2) = N + 2 - i by omega, Nat.factorial_succ (N + 3)] at h1
  push_cast at h1
  have h2 : ((2 * N + 3).choose i : ℝ) * (i.factorial : ℝ) ≤ (2 * N + 8) ^ i := by
    have := Nat.choose_le_pow_div (α := ℝ) i (2 * N + 3)
    rw [le_div_iff₀ (by positivity)] at this
    refine this.trans ?_
    push_cast
    gcongr
    linarith
  unfold rr
  rw [div_le_iff₀ (by positivity)]
  have hn : (0 : ℝ) < N + 4 := by positivity
  have hf : (0 : ℝ) ≤ ((N + 2 - i).factorial : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hn
  calc ((N : ℝ) + 4) * ((2 * N + 4) * ((2 * N + 3).choose i : ℝ) * (i.factorial : ℝ) * ((N + 2 - i).factorial : ℝ))
      = ((N : ℝ) + 4) * (2 * N + 4) * (((2 * N + 3).choose i : ℝ) * (i.factorial : ℝ)) * ((N + 2 - i).factorial : ℝ) := by ring
    _ ≤ ((N : ℝ) + 4) * (2 * N + 8) * (2 * N + 8) ^ i * ((N + 2 - i).factorial : ℝ) := by
        gcongr; linarith
    _ = 2 ^ (i + 1) * (((N : ℝ) + 4) ^ (i + 2) * ((N + 2 - i).factorial : ℝ)) := by
        rw [show (2 * (N : ℝ) + 8) = 2 * (N + 4) by ring, mul_pow]; ring
    _ ≤ 2 ^ (i + 1) * (Real.exp 1 ^ (i + 2) * ((N + 4) * ((N + 3).factorial : ℝ))) := by
        rw [show (N : ℝ) + 3 + 1 = N + 4 by ring] at h1
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

lemma sum_cut (K r : ℕ) (f : ℕ → ℝ) (h : ∀ j, K ≤ j → j < K + r → f j = 0) :
    ∑ j ∈ Finset.range (K + r), f j = ∑ j ∈ Finset.range K, f j := by
  symm
  apply Finset.sum_subset
  · intro j hj; rw [Finset.mem_range] at *; omega
  · intro j hj hj2
    rw [Finset.mem_range] at *
    exact h j (by omega) (by omega)

noncomputable def MM (N j : ℕ) : ℝ :=
  ((N : ℝ) + 3) * ((N + 2).choose j : ℝ) +
    (if 2 ≤ j then 2 * ((N : ℝ) + 3) * (N + 2) * ((N + 1).choose (j - 2) : ℝ) else 0) +
    (if 1 ≤ j then (2 * (N : ℝ) + 4) * ((2 * N + 3).choose (j - 1) : ℝ) else 0)

noncomputable def AA (W : ℝ) (N j : ℕ) : ℝ := MM N j * (g W (N + 3 - j) / g W (N + 4))

lemma AA_nonneg {W : ℝ} (hWpos : 0 < W) (N j : ℕ) : 0 ≤ AA W N j := by
  unfold AA MM
  have h1 := g_nonneg hWpos (N + 3 - j)
  have h2 := g_nonneg hWpos (N + 4)
  apply mul_nonneg _ (div_nonneg h1 h2)
  have e1 : (0 : ℝ) ≤ (if 2 ≤ j then 2 * ((N : ℝ) + 3) * (N + 2) * ((N + 1).choose (j - 2) : ℝ) else 0) := by
    split_ifs <;> positivity
  have e2 : (0 : ℝ) ≤ (if 1 ≤ j then (2 * (N : ℝ) + 4) * ((2 * N + 3).choose (j - 1) : ℝ) else 0) := by
    split_ifs <;> positivity
  positivity

lemma ff1 {N j : ℕ} (hj : j < N) : ((N : ℝ) + 3) * ((N + 2).choose j : ℝ) *
    (((N + 3 - j).factorial : ℝ) / ((N + 4).factorial : ℝ)) = (1 - (j + 1 : ℝ) / (N + 4)) / (j.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
  have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ j + m + 1 + 2 by omega)
  rw [show j + m + 1 + 2 - j = m + 3 by omega] at h
  have h' : ((j + m + 1 + 2).choose j : ℝ) * (j.factorial : ℝ) * ((m + 3).factorial : ℝ) = ((j + m + 1 + 2).factorial : ℝ) := by
    exact_mod_cast h
  rw [show j + m + 1 + 3 - j = (m + 3) + 1 by omega, Nat.factorial_succ (m + 3),
    show j + m + 1 + 4 = (j + m + 1 + 2) + 1 + 1 by omega, Nat.factorial_succ (j + m + 1 + 2 + 1), Nat.factorial_succ (j + m + 1 + 2)]
  push_cast
  rw [← h']
  have hf1 : (j.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((m + 3).factorial : ℝ) ≠ 0 := by positivity
  have hf3 : ((j + m + 1 + 2).choose j : ℝ) ≠ 0 := by
    have := Nat.choose_pos (show j ≤ j + m + 1 + 2 by omega); positivity
  field_simp
  ring

lemma ff2 {N j : ℕ} (hj : j < N) (h2 : 2 ≤ j) : 2 * ((N : ℝ) + 3) * (N + 2) * ((N + 1).choose (j - 2) : ℝ) *
    (((N + 3 - j).factorial : ℝ) / ((N + 4).factorial : ℝ)) = 2 / ((j - 2).factorial : ℝ) / (N + 4) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h2
  rw [Nat.add_sub_cancel]
  have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ N + 1 by omega)
  have h' : ((N + 1).choose i : ℝ) * (i.factorial : ℝ) * ((N + 1 - i).factorial : ℝ) = ((N + 1).factorial : ℝ) := by
    exact_mod_cast h
  rw [show N + 3 - (i + 2) = N + 1 - i by omega,
    show N + 4 = (N + 1) + 1 + 1 + 1 by omega, Nat.factorial_succ (N + 1 + 1 + 1), Nat.factorial_succ (N + 1 + 1), Nat.factorial_succ (N + 1)]
  push_cast
  rw [← h']
  have hf1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((N + 1 - i).factorial : ℝ) ≠ 0 := by positivity
  have hf3 : ((N + 1).choose i : ℝ) ≠ 0 := by
    have := Nat.choose_pos (show i ≤ N + 1 by omega); positivity
  field_simp
  ring

lemma ff3 {N j : ℕ} (h1 : 1 ≤ j) : (2 * (N : ℝ) + 4) * ((2 * N + 3).choose (j - 1) : ℝ) *
    (((N + 3 - j).factorial : ℝ) / ((N + 4).factorial : ℝ)) = rr N (j - 1) / ((j - 1).factorial : ℝ) / (N + 4) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [Nat.add_sub_cancel, show N + 3 - (i + 1) = N + 2 - i by omega, Nat.factorial_succ (N + 3)]
  unfold rr
  push_cast
  have hf1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((N + 3).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma AA_eq {W : ℝ} (hWpos : 0 < W) {N j : ℕ} (hj : j < N) :
    AA W N j = p_wt W j * ((1 - (j + 1 : ℝ) / (N + 4)) * (1 - (j + 1 : ℝ) / (N + 4)) ^ alpha W) +
      (if 2 ≤ j then 2 * W ^ (j + 1) / ((j - 2).factorial : ℝ) / (N + 4) * (1 - (j + 1 : ℝ) / (N + 4)) ^ alpha W else 0) +
      (if 1 ≤ j then W ^ (j + 1) / ((j - 1).factorial : ℝ) * rr N (j - 1) / (N + 4) * (1 - (j + 1 : ℝ) / (N + 4)) ^ alpha W else 0) := by
  unfold AA MM
  rw [g_div hWpos hj]
  generalize hz : (1 - (j + 1 : ℝ) / (N + 4)) ^ alpha W = z
  have h1 := ff1 hj
  have e1 : ((N : ℝ) + 3) * ((N + 2).choose j : ℝ) * (((N + 3 - j).factorial : ℝ) / ((N + 4).factorial : ℝ) * W ^ (j + 1) * z) =
      p_wt W j * ((1 - (j + 1 : ℝ) / (N + 4)) * z) := by
    unfold p_wt
    calc _ = (((N : ℝ) + 3) * ((N + 2).choose j : ℝ) * (((N + 3 - j).factorial : ℝ) / ((N + 4).factorial : ℝ))) * (W ^ (j + 1) * z) := by ring
      _ = _ := by rw [h1]; ring
  rw [add_mul, add_mul, e1, ite_mul, ite_mul, zero_mul]
  congr 1
  · congr 1
    split_ifs with h2
    · calc _ = (2 * ((N : ℝ) + 3) * (N + 2) * ((N + 1).choose (j - 2) : ℝ) * (((N + 3 - j).factorial : ℝ) / ((N + 4).factorial : ℝ))) * (W ^ (j + 1) * z) := by ring
        _ = _ := by rw [ff2 hj h2]; ring
    · rfl
  · split_ifs with h2
    · calc _ = ((2 * (N : ℝ) + 4) * ((2 * N + 3).choose (j - 1) : ℝ) * (((N + 3 - j).factorial : ℝ) / ((N + 4).factorial : ℝ))) * (W ^ (j + 1) * z) := by ring
        _ = _ := by rw [ff3 h2]; ring
    · rfl

lemma bigfac0 : 100 * (155 / 100 : ℝ) ^ 32 * 4 ^ 31 * (2 * 31) ≤ ((30).factorial : ℝ) := by
  norm_num

lemma bigfac : ∀ t : ℕ, 100 * (155 / 100 : ℝ) ^ (t + 32) * 4 ^ (t + 31) * (2 * ((t : ℝ) + 31)) ≤ ((t + 30).factorial : ℝ) := by
  intro t
  induction t with
  | zero => simpa using bigfac0
  | succ t ih =>
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    rw [show t + 1 + 30 = (t + 30) + 1 by omega, Nat.factorial_succ]
    generalize (t + 30).factorial = F at ih ⊢
    rw [show t + 1 + 32 = (t + 32) + 1 by omega,
      show t + 1 + 31 = (t + 31) + 1 by omega,
      pow_succ (155 / 100 : ℝ) (t + 32), pow_succ (4 : ℝ) (t + 31)]
    push_cast
    have h1 : (155 / 100 : ℝ) * 4 * (2 * (t + 1 + 31)) ≤ (t + 30 + 1) * (2 * (t + 31)) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 100 * (155 / 100 : ℝ) ^ (t + 32) * 4 ^ (t + 31))
    have h3 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (t : ℝ) + 30 + 1)
    linarith

lemma rr_big {W : ℝ} (hW : W * Real.exp W = 1) {N j : ℕ} (hj : j < N) (h31 : 31 ≤ j) (h2 : N + 4 < 2 * j) :
    W ^ (j + 1) / ((j - 1).factorial : ℝ) * rr N (j - 1) ≤ 1 / 100 * (1 / 2) ^ j / (N + 4) := by
  have hWpos := W_pos hW
  have hWhi := (W_bounds hW).2
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hr := rr_crude N (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at hr
  have hf : (0 : ℝ) < ((j - 1).factorial : ℝ) := by positivity
  have h1 : (W * Real.exp 1) ^ (j + 1) ≤ (155 / 100) ^ (j + 1) := pow_le_pow_left₀ (by positivity) (by nlinarith) _
  rw [mul_pow] at h1
  have hb := bigfac (j - 31)
  rw [show j - 31 + 32 = j + 1 by omega, show j - 31 + 31 = j by omega, show j - 31 + 30 = j - 1 by omega,
    Nat.cast_sub h31] at hb
  push_cast at hb
  rw [sub_add_cancel] at hb
  have hn : ((N : ℝ) + 4) ≤ 2 * j := by exact_mod_cast h2.le
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hf (by positivity)]
  have h3 : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
  have h4 : (2 : ℝ) ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
  have h2p : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  calc W ^ (j + 1) * rr N (j - 1) * ((N : ℝ) + 4)
      ≤ W ^ (j + 1) * (2 ^ j * Real.exp 1 ^ (j + 1)) * (2 * j) := by gcongr
    _ = (W ^ (j + 1) * Real.exp 1 ^ (j + 1)) * (2 ^ j * (2 * j)) := by ring
    _ ≤ (155 / 100) ^ (j + 1) * (2 ^ j * (2 * j)) := by gcongr
    _ = 1 / 100 * (1 / 2) ^ j * (100 * (155 / 100) ^ (j + 1) * (2 ^ j * 2 ^ j) * (2 * j)) := by
        linear_combination (-(155 / 100 : ℝ) ^ (j + 1) * (2 ^ j * (2 * j))) * h3
    _ ≤ 1 / 100 * (1 / 2) ^ j * ((j - 1).factorial : ℝ) := by
        rw [h4]; exact mul_le_mul_of_nonneg_left hb (by positivity)

noncomputable def upj (W : ℝ) (j : ℕ) : ℝ :=
  1423 / 1000 * ((j + 1 : ℝ) ^ 2 * p_wt W j) +
    (if 1 ≤ j then 4 ^ j * W ^ (j + 1) / (4 * ((j - 1).factorial : ℝ)) else 0) + 1 / 100 * (1 / 2) ^ j

noncomputable def loj (W : ℝ) (j : ℕ) : ℝ :=
  (if 2 ≤ j then (j + 1 : ℝ) * (2 * W ^ (j + 1) / ((j - 2).factorial : ℝ)) else 0) +
    (if 1 ≤ j then (j + 1 : ℝ) * (2 ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ)) +
      2 * (2 ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ)) else 0)

lemma rr_all {W : ℝ} (hW : W * Real.exp W = 1) {N j : ℕ} (hN : 57 ≤ N) (hj : j < N) (h1 : 1 ≤ j) :
    W ^ (j + 1) / ((j - 1).factorial : ℝ) * rr N (j - 1) ≤ 2 ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) +
      (4 ^ j * W ^ (j + 1) / (4 * ((j - 1).factorial : ℝ)) + 1 / 100 * (1 / 2) ^ j) / (N + 4) := by
  have hWpos := W_pos hW
  have hc : (0 : ℝ) ≤ W ^ (j + 1) / ((j - 1).factorial : ℝ) := by positivity
  have hs1 : (0 : ℝ) ≤ 4 ^ j * W ^ (j + 1) / (4 * ((j - 1).factorial : ℝ)) / (N + 4) := by positivity
  have hs2 : (0 : ℝ) ≤ 1 / 100 * (1 / 2) ^ j / ((N : ℝ) + 4) := by positivity
  rw [add_div]
  rcases Nat.lt_or_ge j 4 with h4 | h4
  · have h := rr_upper_small N (j - 1) (by omega) (by omega)
    rw [show j - 1 + 1 = j by omega] at h
    have := mul_le_mul_of_nonneg_left h hc
    have e : W ^ (j + 1) / ((j - 1).factorial : ℝ) * 2 ^ j = 2 ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) := by ring
    linarith
  rcases Nat.lt_or_ge (N + 4) (2 * j) with h5 | h5
  · have := rr_big hW hj (by omega) h5
    have : (0 : ℝ) ≤ 2 ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) := by positivity
    linarith
  · have h := rr_upper N (j - 4) (by omega)
    rw [show j - 4 + 3 = j - 1 by omega, show j - 4 + 4 = j by omega] at h
    have h6 := mul_le_mul_of_nonneg_left h hc
    have h4p : (2 : ℝ) ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
    have e : W ^ (j + 1) / ((j - 1).factorial : ℝ) * (2 ^ j * (1 + 2 ^ j / (4 * ((N : ℝ) + 4)))) =
        2 ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) + 4 ^ j * W ^ (j + 1) / (4 * ((j - 1).factorial : ℝ)) / (N + 4) := by
      rw [← h4p]; field_simp
    linarith

lemma AA_le {W : ℝ} (hW : W * Real.exp W = 1) {N j : ℕ} (hN : 57 ≤ N) (hj : j < N) :
    AA W N j ≤ (p_wt W j + q_wt W j / (N + 4)) + upj W j / (N + 4) ^ 2 := by
  have hWpos := W_pos hW
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  rw [AA_eq hWpos hj]
  have hjR : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hn : (0 : ℝ) < (N : ℝ) + 4 := by positivity
  set y : ℝ := (j + 1 : ℝ) / (N + 4) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one hn]; linarith
  have hx0 : 0 < 1 - y := by linarith
  have hp := p_wt_nonneg hWpos j
  have hz1 : (1 - y) ^ alpha W ≤ 1 := Real.rpow_le_one hx0.le (by linarith) (by linarith)
  have hz0 : 0 ≤ (1 - y) ^ alpha W := Real.rpow_nonneg hx0.le _
  have t1 : p_wt W j * ((1 - y) * (1 - y) ^ alpha W) ≤
      p_wt W j + (-(j + 1 : ℝ) * (1 + alpha W) * p_wt W j) / (N + 4) + 1423 / 1000 * ((j + 1 : ℝ) ^ 2 * p_wt W j) / (N + 4) ^ 2 := by
    have e : (1 - y) * (1 - y) ^ alpha W = (1 - y) ^ (1 + alpha W) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    have h := one_sub_rpow_le_quadratic hy0 hy1.le (by linarith : 0 ≤ 1 + alpha W)
    have hγ : ((1 + alpha W) * y) ^ 2 / 2 ≤ 1423 / 1000 * y ^ 2 := by
      have : (1 + alpha W) ^ 2 ≤ 2846 / 1000 := by nlinarith
      have := mul_le_mul_of_nonneg_right this (sq_nonneg y)
      rw [mul_pow]; linarith
    have h2 := mul_le_mul_of_nonneg_left (h.trans (add_le_add (le_refl _) hγ)) hp
    refine h2.trans (le_of_eq ?_)
    rw [hy]; field_simp; ring
  have t2 : (if 2 ≤ j then 2 * W ^ (j + 1) / ((j - 2).factorial : ℝ) / (N + 4) * (1 - y) ^ alpha W else 0) ≤
      (if 2 ≤ j then 2 * W ^ (j + 1) / ((j - 2).factorial : ℝ) else 0) / ((N : ℝ) + 4) := by
    split_ifs
    · exact mul_le_of_le_one_right (by positivity) hz1
    · simp
  have hr0 := rr_nonneg N (j - 1)
  have t3 : (if 1 ≤ j then W ^ (j + 1) / ((j - 1).factorial : ℝ) * rr N (j - 1) / (N + 4) * (1 - y) ^ alpha W else 0) ≤
      (if 1 ≤ j then (2 : ℝ) ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) else 0) / ((N : ℝ) + 4) +
      ((if 1 ≤ j then 4 ^ j * W ^ (j + 1) / (4 * ((j - 1).factorial : ℝ)) else 0) + 1 / 100 * (1 / 2) ^ j) / ((N : ℝ) + 4) ^ 2 := by
    split_ifs with h1
    · refine (mul_le_of_le_one_right (by positivity) hz1).trans ?_
      have h := div_le_div_of_nonneg_right (rr_all hW hN hj h1) hn.le
      refine h.trans (le_of_eq ?_)
      rw [add_div, div_div _ ((N : ℝ) + 4) ((N : ℝ) + 4), ← sq]
    · simp only [zero_div, zero_add]; positivity
  unfold q_wt upj
  calc _ ≤ _ := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

lemma AA_ge {W : ℝ} (hW : W * Real.exp W = 1) {N j : ℕ} (hN : 57 ≤ N) (hj : j < N) :
    (p_wt W j + q_wt W j / (N + 4)) - loj W j / (N + 4) ^ 2 ≤ AA W N j := by
  have hWpos := W_pos hW
  obtain ⟨hαlo, hαhi⟩ := alpha_bounds hW
  rw [AA_eq hWpos hj]
  have hjR : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hn : (0 : ℝ) < (N : ℝ) + 4 := by positivity
  set y : ℝ := (j + 1 : ℝ) / (N + 4) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one hn]; linarith
  have hx0 : 0 < 1 - y := by linarith
  have hp := p_wt_nonneg hWpos j
  have hz : 1 - y ≤ (1 - y) ^ alpha W := one_sub_le_rpow hW hx0 (by linarith)
  have t1 : p_wt W j + (-(j + 1 : ℝ) * (1 + alpha W) * p_wt W j) / (N + 4) ≤ p_wt W j * ((1 - y) * (1 - y) ^ alpha W) := by
    have e : (1 - y) * (1 - y) ^ alpha W = (1 - y) ^ (1 + alpha W) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    have h := one_sub_rpow_ge_linear (x := y) (γ := 1 + alpha W) hy1.le (by linarith)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hp)
    rw [hy]; field_simp; ring
  have t2 : (if 2 ≤ j then 2 * W ^ (j + 1) / ((j - 2).factorial : ℝ) else 0) / ((N : ℝ) + 4) -
      (if 2 ≤ j then (j + 1 : ℝ) * (2 * W ^ (j + 1) / ((j - 2).factorial : ℝ)) else 0) / ((N : ℝ) + 4) ^ 2 ≤
      (if 2 ≤ j then 2 * W ^ (j + 1) / ((j - 2).factorial : ℝ) / (N + 4) * (1 - y) ^ alpha W else 0) := by
    split_ifs
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hz (by positivity))
      rw [hy]; field_simp
    · simp
  have t3 : (if 1 ≤ j then (2 : ℝ) ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ) else 0) / ((N : ℝ) + 4) -
      (if 1 ≤ j then (j + 1 : ℝ) * (2 ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ)) +
      2 * (2 ^ j * W ^ (j + 1) / ((j - 1).factorial : ℝ)) else 0) / ((N : ℝ) + 4) ^ 2 ≤
      (if 1 ≤ j then W ^ (j + 1) / ((j - 1).factorial : ℝ) * rr N (j - 1) / (N + 4) * (1 - y) ^ alpha W else 0) := by
    split_ifs with h1
    · have h := rr_lower N (j - 1) (by omega) (by omega)
      rw [show j - 1 + 1 = j by omega] at h
      have hc : (0 : ℝ) ≤ W ^ (j + 1) / ((j - 1).factorial : ℝ) / (N + 4) := by positivity
      have h2 : (0 : ℝ) ≤ 1 - 2 / ((N : ℝ) + 4) := by
        rw [sub_nonneg, div_le_one hn]
        have : (57 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have h3 := mul_le_mul h hz hx0.le (rr_nonneg N (j - 1))
      have h4 := mul_le_mul_of_nonneg_left h3 hc
      have h5 : (2 : ℝ) ^ j * (1 - 2 / ((N : ℝ) + 4) - y) ≤ 2 ^ j * (1 - 2 / ((N : ℝ) + 4)) * (1 - y) := by
        have : (0 : ℝ) ≤ 2 ^ j * (2 / ((N : ℝ) + 4) * y) := by positivity
        linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hc
      refine le_trans (le_of_eq ?_) (h6.trans (h4.trans (le_of_eq ?_)))
      · rw [hy]; field_simp; ring
      · ring
    · simp
  unfold q_wt loj
  calc _ = _ := by ring
    _ ≤ _ := add_le_add (add_le_add t1 t2) t3

lemma ite_ico (k N : ℕ) (f : ℕ → ℝ) : ∑ j ∈ Finset.range N, (if k ≤ j then f j else 0) = ∑ j ∈ Finset.Ico k N, f j := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto

lemma upj_nonneg {W : ℝ} (hWpos : 0 < W) (j : ℕ) : 0 ≤ upj W j := by
  unfold upj
  have := p_wt_nonneg hWpos j
  have : (0 : ℝ) ≤ (if 1 ≤ j then 4 ^ j * W ^ (j + 1) / (4 * ((j - 1).factorial : ℝ)) else 0) := by
    split_ifs <;> positivity
  positivity

lemma loj_nonneg {W : ℝ} (hWpos : 0 < W) (j : ℕ) : 0 ≤ loj W j := by
  unfold loj
  apply add_nonneg <;> split_ifs <;> positivity

lemma upj_sum {W : ℝ} (hW : W * Real.exp W = 1) (N : ℕ) : ∑ j ∈ Finset.range N, upj W j ≤ 8 := by
  have hWpos := W_pos hW
  obtain ⟨hWlo, hWhi⟩ := W_bounds hW
  unfold upj
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ite_ico]
  have h1 := sum_j1_sq_p_wt_le hW N
  have h3 := sum_geometric_two_le N
  have h2 : ∑ j ∈ Finset.Ico 1 N, 4 ^ j * W ^ (j + 1) / (4 * ((j - 1).factorial : ℝ)) ≤ W ^ 2 * Real.exp (4 * W) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Real.sum_le_exp_of_nonneg (x := 4 * W) (by positivity) (N - 1)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ W ^ 2))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show 1 + i - 1 = i by omega, mul_pow]
    field_simp
    ring
  have h4 : Real.exp (4 * W) ≤ 102 / 10 := by
    have e1 : Real.exp (227 / 100) * Real.exp (-(27 / 100)) = Real.exp 1 ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; norm_num
    have h5 := Real.add_one_le_exp (-(27 / 100) : ℝ)
    have h6 : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
    have h7 := Real.exp_pos (227 / 100 : ℝ)
    have h8 : Real.exp (4 * W) ≤ Real.exp (227 / 100) := Real.exp_le_exp.2 (by linarith)
    have h9 : (2.7182818286 : ℝ) ^ 2 ≤ 739 / 100 := by norm_num
    have h10 := mul_le_mul_of_nonneg_left h5 h7.le
    linarith
  have h5 : W ^ 2 ≤ 3217 / 10000 := by nlinarith
  have h6 : W ^ 2 * Real.exp (4 * W) ≤ 3217 / 10000 * (102 / 10) := mul_le_mul h5 h4 (Real.exp_pos _).le (by norm_num)
  linarith

lemma loj_sum {W : ℝ} (hW : W * Real.exp W = 1) (N : ℕ) : ∑ j ∈ Finset.range N, loj W j ≤ 13 := by
  have hWpos := W_pos hW
  obtain ⟨hWlo, hWhi⟩ := W_bounds hW
  unfold loj
  rw [Finset.sum_add_distrib, ite_ico, ite_ico, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_j1_q2_le hW N
  have h2 := sum_q3_le hW N
  have h3 := sum_j1_q3_le hW N
  have h5 : W ^ 2 ≤ 3217 / 10000 := by nlinarith
  have h6 : 2 * W ^ 2 * (3 + W) ≤ 24 / 10 := by nlinarith
  linarith

lemma main_eq (N : ℕ) : Main N = ∑ j ∈ Finset.range (N + 2), MM (N + 2) j * (a (N + 5 - j) : ℝ) := by
  have gen : ∀ (H : Polynomial ℕ) (k K : ℕ), k + 1 = K + 4 → k ≤ N + 5 → ((R_poly (N + 6) * H).coeff k : ℝ) =
      ∑ j ∈ Finset.range K, (H.coeff j : ℝ) * (a (k - j) : ℝ) := by
    intro H k K hk hk2
    rw [mul_comm (R_poly (N + 6)), Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => H.coeff u * (R_poly (N + 6)).coeff v)]
    push_cast
    rw [show k.succ = K + 4 from hk, sum_cut K 4 _ ?_]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [R_poly_coeff, if_pos ⟨by omega, by omega⟩]
    · intro j hj1 hj2
      rw [R_poly_coeff, if_neg (by omega)]
      simp
  unfold Main
  rw [gen _ (N + 5) (N + 2) (by omega) (by omega), gen _ (N + 5) (N + 2) (by omega) (by omega),
    gen _ (N + 4) (N + 1) (by omega) (by omega)]
  have s3 : ∑ j ∈ Finset.range (N + 2), (if 1 ≤ j then (2 * ((N + 2 : ℕ) : ℝ) + 4) * ((2 * (N + 2) + 3).choose (j - 1) : ℝ) else 0) * (a (N + 5 - j) : ℝ) =
      (2 * (N : ℝ) + 8) * ∑ j ∈ Finset.range (N + 1), (((1 + Polynomial.X : Polynomial ℕ) ^ (2 * N + 7)).coeff j : ℝ) * (a (N + 4 - j) : ℝ) := by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [show ¬ (1 ≤ 0) by omega, if_false, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [if_pos (by omega), Nat.add_sub_cancel, Polynomial.coeff_one_add_X_pow, show N + 5 - (j + 1) = N + 4 - j by omega,
      show 2 * (N + 2) + 3 = 2 * N + 7 by omega]
    push_cast; ring
  rw [← s3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold MM
  rw [Polynomial.coeff_one_add_X_pow, Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow,
    show N + 2 + 2 = N + 4 by omega, show N + 2 + 1 = N + 3 by omega]
  push_cast
  split_ifs <;> push_cast <;> ring

lemma tail_fac0 : 111 * (3 : ℝ) ^ 57 * 61 ^ 2 ≤ ((57).factorial : ℝ) := by
  norm_num

lemma tail_fac : ∀ t : ℕ, 111 * (3 : ℝ) ^ (t + 57) * ((t : ℝ) + 61) ^ 2 ≤ ((t + 57).factorial : ℝ) := by
  intro t
  induction t with
  | zero => simpa using tail_fac0
  | succ t ih =>
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    rw [show t + 1 + 57 = (t + 57) + 1 by omega, Nat.factorial_succ]
    generalize (t + 57).factorial = F at ih ⊢
    rw [pow_succ]
    push_cast
    have h1 : 3 * ((t : ℝ) + 1 + 61) ^ 2 ≤ (t + 57 + 1) * (t + 61) ^ 2 := by
      nlinarith [mul_nonneg ht ht, mul_nonneg ht (mul_nonneg ht ht)]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 111 * (3 : ℝ) ^ (t + 57))
    have h3 := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (t : ℝ) + 57 + 1)
    linarith

noncomputable def PP (W : ℝ) (N j : ℕ) : ℝ := p_wt W j + q_wt W j / (N + 4)

lemma PP_nonneg {W : ℝ} (hW : W * Real.exp W = 1) {N : ℕ} (hN : 57 ≤ N) (j : ℕ) : 0 ≤ PP W N j := by
  have := p_add_q_div_nonneg hW (n := N + 4) (by omega) j
  push_cast at this
  exact this

lemma PP_sum_le {W : ℝ} (hW : W * Real.exp W = 1) {N : ℕ} (hN : 57 ≤ N) (K : ℕ) :
    ∑ j ∈ Finset.range K, PP W N j ≤ 1 := by
  have h := (p_wt_hasSum hW).add ((q_wt_hasSum hW).div_const ((N : ℝ) + 4))
  rw [zero_div, add_zero] at h
  exact sum_le_hasSum _ (fun j _ => PP_nonneg hW hN j) h

lemma PP_sum_ge {W : ℝ} (hW : W * Real.exp W = 1) {N : ℕ} (hN : 57 ≤ N) :
    1 - 1 / ((N : ℝ) + 4) ^ 2 ≤ ∑ j ∈ Finset.range N, PP W N j := by
  have hWpos := W_pos hW
  obtain ⟨hWlo, hWhi⟩ := W_bounds hW
  have e1 : ∑ j ∈ Finset.range N, p_wt W j = 1 - r_tail W N := by
    rw [← r_tail_zero hW, ← Finset.sum_range_sub' (r_tail W) N]
    exact Finset.sum_congr rfl fun j _ => (r_tail_sub_succ hW j).symm
  have e2 : ∑ j ∈ Finset.range N, q_wt W j = 0 - c_tail W N := by
    rw [← c_tail_zero hW, ← Finset.sum_range_sub' (c_tail W) N]
    exact Finset.sum_congr rfl fun j _ => (c_tail_sub_succ hW j).symm
  unfold PP
  rw [Finset.sum_add_distrib, ← Finset.sum_div, e1, e2]
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by positivity
  have h1 := r_tail_le hW N
  have h2 := (le_abs_self _).trans (c_tail_abs_le hW N)
  have hn : (1 : ℝ) ≤ (N : ℝ) + 4 := by
    have : (0 : ℝ) ≤ N := by positivity
    linarith
  have he : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have he3 : Real.exp 3 ≤ 27 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 3
      _ = 27 := by norm_num
  have heW : Real.exp W ≤ 3 := (Real.exp_le_exp.2 (by linarith : W ≤ 1)).trans (by linarith)
  have h3 : r_tail W N ≤ 3 * 3 ^ N / (N.factorial : ℝ) := by
    refine h1.trans (div_le_div_of_nonneg_right ?_ hf.le)
    apply mul_le_mul heW _ (by positivity) (by norm_num)
    calc W ^ (N + 1) ≤ 1 := pow_le_one₀ hWpos.le (by linarith)
      _ ≤ 3 ^ N := one_le_pow₀ (by norm_num)
  have h4 : c_tail W N ≤ 108 * 3 ^ N / (N.factorial : ℝ) := by
    refine h2.trans (div_le_div_of_nonneg_right ?_ hf.le)
    have : (0 : ℝ) ≤ 3 ^ N := by positivity
    nlinarith
  have h5 : c_tail W N / ((N : ℝ) + 4) ≤ 108 * 3 ^ N / (N.factorial : ℝ) := by
    refine (div_le_div_of_nonneg_right h4 (by linarith)).trans (div_le_self (by positivity) hn)
  have h6 := tail_fac (N - 57)
  rw [Nat.cast_sub hN, show N - 57 + 57 = N by omega] at h6
  push_cast at h6
  rw [show (N : ℝ) - 57 + 61 = N + 4 by ring] at h6
  have h7 : 111 * 3 ^ N / (N.factorial : ℝ) ≤ 1 / ((N : ℝ) + 4) ^ 2 := by
    rw [div_le_div_iff₀ hf (by positivity)]; linarith
  have e3 : 111 * 3 ^ N / (N.factorial : ℝ) = 3 * 3 ^ N / (N.factorial : ℝ) + 108 * 3 ^ N / (N.factorial : ℝ) := by ring
  have e4 : (0 - c_tail W N) / ((N : ℝ) + 4) = -(c_tail W N / ((N : ℝ) + 4)) := by ring
  rw [e4]
  linarith

section rec
variable {W : ℝ} (hW : W * Real.exp W = 1) {N : ℕ} (hN : 57 ≤ N)
include hW hN

omit hN in
lemma main_AA (hN2 : 2 ≤ N) : Main (N - 2) / g W (N + 4) = ∑ j ∈ Finset.range N, AA W N j * b W (N + 3 - j) := by
  have hWpos := W_pos hW
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN2
  rw [Nat.add_sub_cancel, main_eq, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show M + 5 - j = M + 2 + 3 - j by omega, a_eq_b_mul_g hWpos (by omega : 1 ≤ M + 2 + 3 - j)]
  unfold AA
  ring

lemma rec_lo : ∑ j ∈ Finset.range N, AA W N j * b W (N + 3 - j) ≤ b W (N + 4) := by
  have hgp := g_pos (W_pos hW) (by omega : 1 ≤ N + 4)
  rw [← main_AA hW (by omega)]
  have h := a_lower (N - 2)
  rw [show N - 2 + 6 = N + 4 by omega, a_eq_b_mul_g (W_pos hW) (by omega : 1 ≤ N + 4)] at h
  rwa [div_le_iff₀ hgp]

lemma rec_up (hb : ∀ i, 4 ≤ i → i < N + 4 → b W i ≤ 2 / 5) :
    b W (N + 4) ≤ ∑ j ∈ Finset.range N, AA W N j * b W (N + 3 - j) + 14 / ((N : ℝ) + 4) ^ 2 := by
  have hgp := g_pos (W_pos hW) (by omega : 1 ≤ N + 4)
  rw [← main_AA hW (by omega)]
  have h := a_upper hW (M := N - 2) (by omega) (fun i h1 h2 => hb i h1 (by omega)) (fun i h1 h2 => (b_base hW h1 h2).2)
  rw [show N - 2 + 6 = N + 4 by omega, a_eq_b_mul_g (W_pos hW) (by omega : 1 ≤ N + 4), Nat.cast_sub (by omega)] at h
  push_cast at h
  rw [show (N : ℝ) - 2 + 6 = N + 4 by ring] at h
  rw [← sub_le_iff_le_add, le_div_iff₀ hgp]
  linarith

end rec

lemma sum_div_le {f : ℕ → ℝ} {N : ℕ} {C D : ℝ} (hD : 0 < D) (h : ∑ j ∈ Finset.range N, f j ≤ C) :
    ∑ j ∈ Finset.range N, f j / D ≤ C / D := by
  rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right h hD.le

lemma AAb_up {W : ℝ} (hW : W * Real.exp W = 1) {N : ℕ} (hN : 57 ≤ N) {U : ℝ} (hU : 0 ≤ U)
    (hb : ∀ j, j < N → b W (N + 3 - j) ≤ U) :
    ∑ j ∈ Finset.range N, AA W N j * b W (N + 3 - j) ≤ ∑ j ∈ Finset.range N, PP W N j * b W (N + 3 - j) + 8 * U / ((N : ℝ) + 4) ^ 2 := by
  have hWpos := W_pos hW
  have hn : (0 : ℝ) < ((N : ℝ) + 4) ^ 2 := by positivity
  have h1 : ∀ j ∈ Finset.range N, AA W N j * b W (N + 3 - j) ≤ PP W N j * b W (N + 3 - j) + upj W j / ((N : ℝ) + 4) ^ 2 * U := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h2 := mul_le_mul_of_nonneg_right (AA_le hW hN hj) (b_nonneg hWpos (N + 3 - j))
    have h3 := mul_le_mul_of_nonneg_left (hb j hj) (div_nonneg (upj_nonneg hWpos j) hn.le)
    unfold PP
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have h4 := mul_le_mul_of_nonneg_right (sum_div_le hn (upj_sum hW N)) hU
  have e : 8 * U / ((N : ℝ) + 4) ^ 2 = 8 / ((N : ℝ) + 4) ^ 2 * U := by ring
  rw [e]
  linarith

lemma AAb_lo {W : ℝ} (hW : W * Real.exp W = 1) {N : ℕ} (hN : 57 ≤ N) {U : ℝ} (hU : 0 ≤ U)
    (hb : ∀ j, j < N → b W (N + 3 - j) ≤ U) :
    ∑ j ∈ Finset.range N, PP W N j * b W (N + 3 - j) ≤ ∑ j ∈ Finset.range N, AA W N j * b W (N + 3 - j) + 13 * U / ((N : ℝ) + 4) ^ 2 := by
  have hWpos := W_pos hW
  have hn : (0 : ℝ) < ((N : ℝ) + 4) ^ 2 := by positivity
  have h1 : ∀ j ∈ Finset.range N, PP W N j * b W (N + 3 - j) ≤ AA W N j * b W (N + 3 - j) + loj W j / ((N : ℝ) + 4) ^ 2 * U := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h2 := mul_le_mul_of_nonneg_right (AA_ge hW hN hj) (b_nonneg hWpos (N + 3 - j))
    have h3 := mul_le_mul_of_nonneg_left (hb j hj) (div_nonneg (loj_nonneg hWpos j) hn.le)
    unfold PP
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have h4 := mul_le_mul_of_nonneg_right (sum_div_le hn (loj_sum hW N)) hU
  have e : 13 * U / ((N : ℝ) + 4) ^ 2 = 13 / ((N : ℝ) + 4) ^ 2 * U := by ring
  rw [e]
  linarith

lemma b_ind {W : ℝ} (hW : W * Real.exp W = 1) : ∀ n : ℕ, 60 ≤ n →
    ∀ i, 4 ≤ i → i ≤ n → 1 / 25 + 24 / 10 / (n : ℝ) ≤ b W i ∧ b W i ≤ 2 / 5 - 18 / (n : ℝ) := by
  have hWpos := W_pos hW
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro i h4 h60
    obtain ⟨h1, h2⟩ := b_base hW h4 h60
    norm_num at h1 h2 ⊢
    constructor <;> linarith
  | succ n hn ih =>
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
    have hN : 57 ≤ N := by omega
    have hNR : (57 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at ih ⊢
    rw [show (N : ℝ) + 3 + 1 = N + 4 by ring]
    have hn3 : (0 : ℝ) < (N : ℝ) + 3 := by linarith
    have hn4 : (0 : ℝ) < (N : ℝ) + 4 := by linarith
    have m1 : 24 / 10 / ((N : ℝ) + 4) ≤ 24 / 10 / ((N : ℝ) + 3) := div_le_div_of_nonneg_left (by norm_num) hn3 (by linarith)
    have m2 : 18 / ((N : ℝ) + 4) ≤ 18 / ((N : ℝ) + 3) := div_le_div_of_nonneg_left (by norm_num) hn3 (by linarith)
    have hU0 : 0 ≤ 2 / 5 - 18 / ((N : ℝ) + 3) := by
      have : 18 / ((N : ℝ) + 3) ≤ 2 / 5 := by rw [div_le_iff₀ hn3]; linarith
      linarith
    have hU1 : 0 ≤ 18 / ((N : ℝ) + 3) := by positivity
    intro i h4 hi
    rcases Nat.lt_or_ge i (N + 4) with hlt | hge
    · obtain ⟨h1, h2⟩ := ih i h4 (by omega)
      constructor <;> linarith
    have hi' : i = N + 4 := by omega
    subst hi'
    have hbj : ∀ j, j < N → 1 / 25 + 24 / 10 / ((N : ℝ) + 3) ≤ b W (N + 3 - j) ∧ b W (N + 3 - j) ≤ 2 / 5 - 18 / ((N : ℝ) + 3) :=
      fun j hj => ih _ (by omega) (by omega)
    constructor
    · refine le_trans ?_ (rec_lo hW hN)
      set L := 1 / 25 + 24 / 10 / ((N : ℝ) + 3) with hL
      have hL0 : 0 ≤ L := by positivity
      have hL1 : L ≤ 8 / 100 := by
        have : 24 / 10 / ((N : ℝ) + 3) ≤ 4 / 100 := by rw [div_le_iff₀ hn3]; linarith
        rw [hL]; linarith
      have h1 : ∑ j ∈ Finset.range N, (PP W N j - loj W j / ((N : ℝ) + 4) ^ 2) * L ≤ ∑ j ∈ Finset.range N, AA W N j * b W (N + 3 - j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have h2 := mul_le_mul_of_nonneg_right (AA_ge hW hN hj) hL0
        have h3 := mul_le_mul_of_nonneg_left (hbj j hj).1 (AA_nonneg hWpos N j)
        exact h2.trans h3
      refine le_trans ?_ h1
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      have h4 := PP_sum_ge hW hN
      have h5 := sum_div_le (by positivity : (0 : ℝ) < ((N : ℝ) + 4) ^ 2) (loj_sum hW N)
      have h6 : 1 - 14 / ((N : ℝ) + 4) ^ 2 ≤ ∑ j ∈ Finset.range N, PP W N j - ∑ j ∈ Finset.range N, loj W j / ((N : ℝ) + 4) ^ 2 := by
        have e : 14 / ((N : ℝ) + 4) ^ 2 = 1 / ((N : ℝ) + 4) ^ 2 + 13 / ((N : ℝ) + 4) ^ 2 := by ring
        rw [e]; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h6 hL0)
      have h7 := mul_le_mul_of_nonneg_left hL1 (by positivity : (0 : ℝ) ≤ 14 / ((N : ℝ) + 4) ^ 2)
      have h8 : 24 / 10 / ((N : ℝ) + 4) + 14 / ((N : ℝ) + 4) ^ 2 * (8 / 100) ≤ 24 / 10 / ((N : ℝ) + 3) := by
        rw [div_add' _ _ _ hn4.ne', div_le_div_iff₀ hn4 hn3]
        field_simp
        nlinarith
      rw [sub_mul, one_mul]
      linarith
    · have h1 := rec_up hW hN (fun i h1 h2 => ((ih i h1 (by omega)).2).trans (by linarith))
      have h2 := AAb_up hW hN (U := 2 / 5) (by norm_num) (fun j hj => ((hbj j hj).2).trans (by linarith))
      have h3 : ∑ j ∈ Finset.range N, PP W N j * b W (N + 3 - j) ≤ 1 * (2 / 5 - 18 / ((N : ℝ) + 3)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (PP_sum_le hW hN N) hU0)
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        exact mul_le_mul_of_nonneg_left (hbj j hj).2 (PP_nonneg hW hN j)
      have h8 : 18 / ((N : ℝ) + 4) + (8 * (2 / 5) / ((N : ℝ) + 4) ^ 2 + 14 / ((N : ℝ) + 4) ^ 2) ≤ 18 / ((N : ℝ) + 3) := by
        rw [← add_div, div_add_div _ _ hn4.ne' (by positivity), div_le_div_iff₀ (by positivity) hn3]
        nlinarith [sq_nonneg ((N : ℝ) + 4), mul_pos hn4 hn4]
      linarith

lemma b_tendsto {W : ℝ} (hW : W * Real.exp W = 1) : ∃ c : ℝ, 0 < c ∧ Filter.Tendsto (b W) Filter.atTop (𝓝 c) := by
  have hWpos := W_pos hW
  have big : ∀ i, 4 ≤ i → 1 / 25 ≤ b W i ∧ b W i ≤ 2 / 5 := by
    intro i hi
    obtain ⟨h1, h2⟩ := b_ind hW (max i 60) (le_max_right _ _) i hi (le_max_left _ _)
    have h3 : (0 : ℝ) ≤ 24 / 10 / ((max i 60 : ℕ) : ℝ) := by positivity
    have h4 : (0 : ℝ) ≤ 18 / ((max i 60 : ℕ) : ℝ) := by positivity
    constructor <;> linarith
  have pos : ∀ i, 1 ≤ i → 0 < a i → 0 < b W i := by
    intro i hi ha
    unfold b
    rw [if_neg (by omega)]
    have := g_pos hWpos hi
    have : (0 : ℝ) < a i := by exact_mod_cast ha
    positivity
  have p1 := pos 1 (by omega) (by rw [a_1]; norm_num)
  have p2 := pos 2 (by omega) (by rw [a_2]; norm_num)
  have p3 := pos 3 (by omega) (by rw [a_3]; norm_num)
  have b0 : b W 0 = 0 := by unfold b; simp
  obtain ⟨L0, hL0, hL⟩ : ∃ L0 : ℝ, 0 < L0 ∧ ∀ n, 1 ≤ n → L0 ≤ b W n := by
    refine ⟨min (1 / 25) (min (b W 1) (min (b W 2) (b W 3))), by positivity, ?_⟩
    intro n hn
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans (big n h).1
  obtain ⟨U0, hU0, hU⟩ : ∃ U0 : ℝ, 0 ≤ U0 ∧ ∀ n, b W n ≤ U0 := by
    refine ⟨2 / 5 + b W 1 + b W 2 + b W 3, by positivity, ?_⟩
    intro n
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · rw [b0]; positivity
      · linarith
      · linarith
      · linarith
    · have := (big n h).2; linarith
  refine convergence_from_recurrence (C_rec := 14 + 14 * U0) (N0 := 61) hW hL0 (by positivity) (by norm_num) b0 hL hU ?_
  intro n hn
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 4 := ⟨n - 4, by omega⟩
  have hN : 57 ≤ N := by omega
  rw [show N + 4 - 1 = N + 3 by omega]
  have e0 : ∑ j ∈ Finset.range (N + 3), (p_wt W j + q_wt W j / ((N + 4 : ℕ) : ℝ)) * b W (N + 3 - j) =
      ∑ j ∈ Finset.range (N + 3), PP W N j * b W (N + 3 - j) := by
    unfold PP; push_cast; rfl
  rw [e0, Finset.sum_range_add (fun j => PP W N j * b W (N + 3 - j)) N 3]
  push_cast
  have hn4 : (0 : ℝ) < ((N : ℝ) + 4) ^ 2 := by positivity
  have t0 : 0 ≤ ∑ x ∈ Finset.range 3, PP W N (N + x) * b W (N + 3 - (N + x)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (PP_nonneg hW hN _) (b_nonneg hWpos _)
  have t1 : ∑ x ∈ Finset.range 3, PP W N (N + x) * b W (N + 3 - (N + x)) ≤ U0 / ((N : ℝ) + 4) ^ 2 := by
    have h1 : ∑ x ∈ Finset.range 3, PP W N (N + x) * b W (N + 3 - (N + x)) ≤ ∑ x ∈ Finset.range 3, PP W N (N + x) * U0 :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hU _) (PP_nonneg hW hN _)
    rw [← Finset.sum_mul] at h1
    have h2 := PP_sum_le hW hN (N + 3)
    rw [Finset.sum_range_add] at h2
    have h3 := PP_sum_ge hW hN
    have h4 := mul_le_mul_of_nonneg_right (by linarith : ∑ x ∈ Finset.range 3, PP W N (N + x) ≤ 1 / ((N : ℝ) + 4) ^ 2) hU0
    have e : U0 / ((N : ℝ) + 4) ^ 2 = 1 / ((N : ℝ) + 4) ^ 2 * U0 := by ring
    rw [e]; linarith
  have u1 := rec_up hW hN (fun i h1 _ => (big i h1).2)
  have u2 := AAb_up hW hN hU0 (fun j _ => hU _)
  have l1 := rec_lo hW hN
  have l2 := AAb_lo hW hN hU0 (fun j _ => hU _)
  have e : (14 + 14 * U0) / ((N : ℝ) + 4) ^ 2 = 14 / ((N : ℝ) + 4) ^ 2 + 8 * U0 / ((N : ℝ) + 4) ^ 2 + 6 * (U0 / ((N : ℝ) + 4) ^ 2) := by ring
  have e' : (14 + 14 * U0) / ((N : ℝ) + 4) ^ 2 = 14 / ((N : ℝ) + 4) ^ 2 + 13 * U0 / ((N : ℝ) + 4) ^ 2 + U0 / ((N : ℝ) + 4) ^ 2 := by ring
  have s1 : 0 ≤ U0 / ((N : ℝ) + 4) ^ 2 := by positivity
  have s2 : 0 ≤ 14 / ((N : ℝ) + 4) ^ 2 := by positivity
  rw [abs_le]
  constructor
  · rw [e']; linarith
  · rw [e]; linarith

theorem final : ∀ W : ℝ, W * Real.exp W = 1 →
      ∃ c : ℝ, 0 < c ∧
        Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
          (fun n : ℕ => c * (n.factorial : ℝ) *
            (n : ℝ) ^ (2 * W - 3 + 4 / (1 + W)) / W ^ n) := by
  intro W hW
  have hWpos := W_pos hW
  obtain ⟨c, hc, ht⟩ := b_tendsto hW
  refine ⟨c, hc, ?_⟩
  have e : (fun n : ℕ => c * (n.factorial : ℝ) * (n : ℝ) ^ (2 * W - 3 + 4 / (1 + W)) / W ^ n) = fun n => c * g W n := by
    funext n; unfold g alpha; ring
  rw [e]
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h1 : Filter.Tendsto (fun n => b W n / c) Filter.atTop (𝓝 1) := by
      have := ht.div_const c
      rwa [div_self hc.ne'] at this
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hg := g_pos hWpos hn
    rw [Pi.div_apply, a_eq_b_mul_g hWpos hn]
    field_simp
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hg := g_pos hWpos hn
    positivity


end OMA.P_oeis_a377098_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a377098_c2.main := by
  exact OMA.P_oeis_a377098_c2.final
