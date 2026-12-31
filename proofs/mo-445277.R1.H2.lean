import OMAReductions.R_mo_445277_R1

-- Step mo-445277.R1.H2: hypothesis H2 of reduction mo-445277.R1
-- Credit: @doncan-orozco
-- H2 := ∀ d ∈ examples, ∀ j : ℕ, j=1 ∨ j=4 →   |pieceSq d j - (integerSq d j:ℝ)/(scale:ℝ)^2| < 1/10
-- Proof: the integer sums are evaluated by the kernel after rewriting the weight array as a
-- recursive sequence; the theta sums are split into the 25x25 box and a Gaussian tail, with
-- explicit bounds on exp (Taylor), pi and the square roots.

noncomputable section
namespace OMA.S_mo_445277
def wseq (q : ℤ) : ℕ → ℤ
  | 0 => scale
  | n+1 => wseq q n * q / scale

def rounded2 (d : CaseData) (j : ℕ) : ℤ × ℤ :=
  let q := d.qNumerator^j / scale^(j-1)
  let axis := List.range 25
  axis.foldl (fun s i => axis.foldl (fun s k =>
    let a : ℤ := 1+3*((i:ℤ)-12)
    let b : ℤ := 3*((k:ℤ)-12)
    let n := normIndex a b
    if 1≤n ∧ n≤(cutoff:ℤ) then
      let c := charCoefficient d a b
      let v := if n.toNat ≤ cutoff then wseq q n.toNat else 0
      (s.1+c.1*v/n,s.2+c.2*v/n)
    else s) s) (0,0)

theorem char_ne_zero (d : CaseData) (a b : ℤ) (h : charCoefficient d a b ≠ (0,0)) :
    a % 3 = 1 ∧ b % 3 = 0 := by
  unfold charCoefficient at h
  by_contra hc
  apply h
  rw [if_pos (by omega)]

theorem char_bound (d : CaseData) (a b : ℤ) :
    3*(charCoefficient d a b).1^2 ≤ 4*normIndex a b ∧ 3*(charCoefficient d a b).2^2 ≤ 4*normIndex a b := by
  unfold charCoefficient normIndex
  simp only []
  split_ifs <;> simp only [] <;> constructor <;> nlinarith [sq_nonneg (a+b), sq_nonneg (2*a-b), sq_nonneg (2*b-a), sq_nonneg (a-b)]

theorem normIndex_nonneg (a b : ℤ) : 2*normIndex a b ≥ a^2+b^2 := by
  unfold normIndex; nlinarith [sq_nonneg (a-b)]

theorem wseq_bounds (q : ℤ) (hq0 : 0 ≤ q) (hq : q ≤ scale) (n : ℕ) : 0 ≤ wseq q n ∧ wseq q n ≤ scale := by
  induction n with
  | zero => simp [wseq, scale]
  | succ n ih =>
    simp only [wseq]
    have hs : (0:ℤ) < scale := by simp [scale]
    constructor
    · exact Int.ediv_nonneg (mul_nonneg ih.1 hq0) hs.le
    · rw [Int.ediv_le_iff_le_mul hs]
      nlinarith [ih.1, ih.2]

theorem ediv_err (m n : ℤ) (hn : 0 < n) : |((m / n : ℤ) : ℝ) - (m:ℝ)/(n:ℝ)| ≤ 1 := by
  have h1 := Int.emod_add_mul_ediv m n
  have h2 := Int.emod_nonneg m hn.ne'
  have h3 := Int.emod_lt_of_pos m hn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have : (m:ℝ) = (m % n : ℤ) + n * (m / n : ℤ) := by exact_mod_cast h1.symm
  have h2' : (0:ℝ) ≤ ((m % n : ℤ):ℝ) := by exact_mod_cast h2
  have h3' : ((m % n : ℤ):ℝ) < n := by exact_mod_cast h3
  have e : (m:ℝ)/n = ((m % n : ℤ):ℝ)/n + (m / n : ℤ) := by rw [this]; field_simp
  have f0 : 0 ≤ ((m % n : ℤ):ℝ)/n := div_nonneg h2' hnr.le
  have f1 : ((m % n : ℤ):ℝ)/n ≤ 1 := by rw [div_le_one hnr]; exact h3'.le
  rw [e, abs_le]; constructor <;> linarith

theorem wseq_err (q : ℤ) (hq0 : 0 ≤ q) (hq : q ≤ scale) (x δ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hδ : |(q:ℝ)/(scale:ℝ) - x| ≤ δ) (n : ℕ) :
    |(wseq q n : ℝ)/(scale:ℝ) - x^n| ≤ n*(δ + 1/(scale:ℝ)) := by
  have hS : (0:ℝ) < (scale:ℝ) := by simp [scale]
  induction n with
  | zero => simp [wseq, hS.ne']
  | succ n ih =>
    have hb := wseq_bounds q hq0 hq n
    have hw0 : (0:ℝ) ≤ (wseq q n : ℝ) := by exact_mod_cast hb.1
    have hw1 : (wseq q n : ℝ) ≤ (scale:ℝ) := by exact_mod_cast hb.2
    have he := ediv_err (wseq q n * q) scale (by simp [scale])
    simp only [wseq]
    set w : ℝ := (wseq q n : ℝ)
    set S : ℝ := (scale : ℝ)
    set r : ℝ := ((wseq q n * q / scale : ℤ) : ℝ)
    have he' : |r - w * q / S| ≤ 1 := by simpa [r, w, S] using he
    have key : r / S - x^(n+1) = (r - w*q/S)/S + (w/S)*((q:ℝ)/S - x) + x*(w/S - x^n) := by
      field_simp; ring
    rw [key]
    have hwS : w/S ≤ 1 := by rw [div_le_one hS]; exact hw1
    have hwS0 : 0 ≤ w/S := div_nonneg hw0 hS.le
    calc |(r - w*q/S)/S + (w/S)*((q:ℝ)/S - x) + x*(w/S - x^n)|
        ≤ |(r - w*q/S)/S| + |(w/S)*((q:ℝ)/S - x)| + |x*(w/S - x^n)| := abs_add_three _ _ _
      _ ≤ 1/S + δ + n*(δ + 1/S) := by
          gcongr
          · rw [abs_div, abs_of_pos hS]; gcongr
          · rw [abs_mul, abs_of_nonneg hwS0]; nlinarith [abs_nonneg ((q:ℝ)/S - x)]
          · rw [abs_mul, abs_of_nonneg hx0]; nlinarith [abs_nonneg (w/S - x^n)]
      _ = ((n+1:ℕ):ℝ)*(δ + 1/S) := by push_cast; ring

/-- The real summand of `componentSum` at a box cell `(i,k)`, kept only when `1 ≤ n ≤ 900`. -/
def cellReal (d : CaseData) (j : ℕ) (sel : ℤ × ℤ → ℤ) (i k : ℕ) : ℝ :=
  let a : ℤ := 1+3*((i:ℤ)-12)
  let b : ℤ := 3*((k:ℤ)-12)
  let n := normIndex a b
  if 1 ≤ n ∧ n ≤ (cutoff:ℤ) then
    (sel (charCoefficient d a b):ℝ) / (n:ℝ) * Real.exp (-Real.pi * (j:ℝ) * (n:ℝ) / (9*Real.sqrt d.p))
  else 0

theorem glob_pt (d : CaseData) (sel : ℤ × ℤ → ℤ) (hsel : ∀ c : ℤ × ℤ, sel c = c.1 ∨ sel c = c.2)
    (α : ℝ) (hα : (145:ℝ)/10000 ≤ α) (a b : ℤ) :
    |(sel (charCoefficient d a b):ℝ) / (normIndex a b:ℝ) * Real.exp (-(α * (normIndex a b:ℝ)))|
      ≤ 2 * (Real.exp (-(29/36000) * (a:ℝ)^2) * Real.exp (-(29/36000) * (b:ℝ)^2)) := by
  have hpos : 0 ≤ 2 * (Real.exp (-(29/36000) * (a:ℝ)^2) * Real.exp (-(29/36000) * (b:ℝ)^2)) := by
    positivity
  have hsb : 3*(sel (charCoefficient d a b))^2 ≤ 4*normIndex a b := by
    rcases hsel (charCoefficient d a b) with h | h <;> rw [h]
    · exact (char_bound d a b).1
    · exact (char_bound d a b).2
  have hN2 := normIndex_nonneg a b
  set N := normIndex a b with hNdef
  set s := sel (charCoefficient d a b) with hsdef
  by_cases hN0 : N = 0
  · rw [hN0]; simpa using hpos
  have hN0' : 0 ≤ N := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hN1 : 1 ≤ N := by omega
  have hNr : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN1
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hsN : |s| ≤ 2*N := by
    have h1 : s^2 ≤ (2*N)^2 := by nlinarith
    have h2 := sq_le_sq.mp h1
    rwa [abs_of_pos (by omega : (0:ℤ) < 2*N)] at h2
  have hsNr : |(s:ℝ)| ≤ 2*(N:ℝ) := by exact_mod_cast hsN
  rw [abs_mul, abs_div, abs_of_pos hNpos, abs_of_pos (Real.exp_pos _)]
  have h2 : ((a^2+b^2 : ℤ):ℝ) ≤ ((2*N:ℤ):ℝ) := by exact_mod_cast hN2
  push_cast at h2
  have hexp : Real.exp (-(α * (N:ℝ))) ≤ Real.exp (-(29/36000) * (a:ℝ)^2) * Real.exp (-(29/36000) * (b:ℝ)^2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hα hNpos.le]
  have hdiv : |(s:ℝ)|/N ≤ 2 := by rw [div_le_iff₀ hNpos]; linarith
  exact mul_le_mul hdiv hexp (Real.exp_pos _).le (by norm_num)

theorem tail_pt (d : CaseData) (sel : ℤ × ℤ → ℤ) (hsel : ∀ c : ℤ × ℤ, sel c = c.1 ∨ sel c = c.2)
    (α : ℝ) (hα : (145:ℝ)/10000 ≤ α) (a b : ℤ)
    (hout : ¬ ∃ i k : ℕ, i < 25 ∧ k < 25 ∧ 1+3*((i:ℤ)-12) = a ∧ 3*((k:ℤ)-12) = b ∧
      1 ≤ normIndex a b ∧ normIndex a b ≤ (cutoff:ℤ)) :
    |(sel (charCoefficient d a b):ℝ) / (normIndex a b:ℝ) * Real.exp (-(α * (normIndex a b:ℝ)))|
      ≤ 1/25 * Real.exp (-(800*(145/10000))) *
        (Real.exp (-(29/36000) * (a:ℝ)^2) * Real.exp (-(29/36000) * (b:ℝ)^2)) := by
  have hpos : 0 ≤ 1/25 * Real.exp (-(800*(145/10000))) *
      (Real.exp (-(29/36000) * (a:ℝ)^2) * Real.exp (-(29/36000) * (b:ℝ)^2)) := by positivity
  have hsb : 3*(sel (charCoefficient d a b))^2 ≤ 4*normIndex a b := by
    rcases hsel (charCoefficient d a b) with h | h <;> rw [h]
    · exact (char_bound d a b).1
    · exact (char_bound d a b).2
  have hN2 := normIndex_nonneg a b
  by_cases hs : sel (charCoefficient d a b) = 0
  · rw [hs]; simpa using hpos
  have hc : charCoefficient d a b ≠ (0,0) := by
    intro h; apply hs; rw [h]; rcases hsel (0,0) with h' | h' <;> simpa using h'
  obtain ⟨ha3, hb3⟩ := char_ne_zero d a b hc
  have hNa : 3*a^2 ≤ 4*normIndex a b := by unfold normIndex; nlinarith [sq_nonneg (a-2*b)]
  have hNb : 3*b^2 ≤ 4*normIndex a b := by unfold normIndex; nlinarith [sq_nonneg (b-2*a)]
  set N := normIndex a b with hNdef
  set s := sel (charCoefficient d a b) with hsdef
  by_cases hN0 : N = 0
  · rw [hN0]; simpa using hpos
  have hN0' : 0 ≤ N := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hN1 : 1 ≤ N := by omega
  by_cases hN9 : N ≤ 900
  · exfalso; apply hout
    have ha1 : a ≤ 34 := by nlinarith
    have ha2 : -34 ≤ a := by nlinarith
    have hb1 : b ≤ 34 := by nlinarith
    have hb2 : -34 ≤ b := by nlinarith
    refine ⟨((a-1)/3+12).toNat, (b/3+12).toNat, by omega, by omega, by omega, by omega, hN1, ?_⟩
    unfold cutoff; omega
  rw [not_le] at hN9
  have hNr : (901:ℝ) ≤ (N:ℝ) := by
    have : (901:ℤ) ≤ N := by omega
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hsN : 25*|s| ≤ N := by
    have h1 : (25*s)^2 ≤ N^2 := by nlinarith
    have h2 := sq_le_sq.mp h1
    rwa [abs_mul, abs_of_pos (by norm_num : (0:ℤ) < 25), abs_of_pos (by omega : (0:ℤ) < N)] at h2
  have hsNr : 25*|(s:ℝ)| ≤ (N:ℝ) := by exact_mod_cast hsN
  rw [abs_mul, abs_div, abs_of_pos hNpos, abs_of_pos (Real.exp_pos _)]
  have h2 : ((a^2+b^2 : ℤ):ℝ) ≤ ((2*N:ℤ):ℝ) := by exact_mod_cast hN2
  push_cast at h2
  have hexp : Real.exp (-(α * (N:ℝ))) ≤ Real.exp (-(800*(145/10000))) *
      (Real.exp (-(29/36000) * (a:ℝ)^2) * Real.exp (-(29/36000) * (b:ℝ)^2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hα hNpos.le]
  have hdiv : |(s:ℝ)|/N ≤ 1/25 := by rw [div_le_iff₀ hNpos]; linarith
  calc |(s:ℝ)|/N * Real.exp (-(α * (N:ℝ)))
      ≤ 1/25 * (Real.exp (-(800*(145/10000))) *
      (Real.exp (-(29/36000) * (a:ℝ)^2) * Real.exp (-(29/36000) * (b:ℝ)^2))) :=
        mul_le_mul hdiv hexp (Real.exp_pos _).le (by norm_num)
    _ = _ := by ring

theorem g_nat (n : ℕ) : Real.exp (-(29/36000) * (((n:ℤ):ℝ))^2)
    ≤ Real.exp (18125/36000) * Real.exp (-(1450/36000)) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [sq_nonneg ((n:ℝ)-25)]

theorem g_neg (n : ℕ) : Real.exp (-(29/36000) * (((-((n:ℤ)+1)):ℤ):ℝ)^2)
    ≤ Real.exp (18125/36000) * Real.exp (-(1450/36000)) ^ n := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith [sq_nonneg ((n:ℝ)-25), (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem g_sum :
    Summable (fun a : ℤ => Real.exp (-(29/36000) * (a:ℝ)^2)) ∧
    ∑' a : ℤ, Real.exp (-(29/36000) * (a:ℝ)^2) ≤ 105 := by
  have hρ0 : 0 ≤ Real.exp (-(1450/36000)) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-(1450/36000)) ≤ 2483/2583 := by
    have h1 := Real.add_one_le_exp (1450/36000)
    have h2 : Real.exp (-(1450/36000)) * Real.exp (1450/36000) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hE0 : 0 ≤ Real.exp (18125/36000) := (Real.exp_pos _).le
  have hE1 : Real.exp (18125/36000) ≤ 2015/1000 := by
    have h1 := Real.add_one_le_exp (-(18125/36000))
    have h2 : Real.exp (18125/36000) * Real.exp (-(18125/36000)) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hgeo := summable_geometric_of_lt_one hρ0 (by linarith)
  have hs1 : Summable (fun n : ℕ => Real.exp (-(29/36000) * (((n:ℤ):ℝ))^2)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) g_nat (hgeo.mul_left _)
  have hs2 : Summable (fun n : ℕ => Real.exp (-(29/36000) * (((-((n:ℤ)+1)):ℤ):ℝ)^2)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) g_neg (hgeo.mul_left _)
  refine ⟨Summable.of_nat_of_neg_add_one (f := fun a : ℤ => Real.exp (-(29/36000) * (a:ℝ)^2)) hs1 hs2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := fun a : ℤ => Real.exp (-(29/36000) * (a:ℝ)^2)) hs1 hs2]
  have b1 := Summable.tsum_le_tsum g_nat hs1 (hgeo.mul_left _)
  have b2 := Summable.tsum_le_tsum g_neg hs2 (hgeo.mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 (by linarith)] at b1 b2
  have hinv : (1-Real.exp (-(1450/36000)))⁻¹ ≤ 2583/100 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have : Real.exp (18125/36000) * (1-Real.exp (-(1450/36000)))⁻¹ ≤ 2015/1000 * (2583/100) :=
    mul_le_mul hE1 hinv (inv_pos.mpr (by linarith)).le (by norm_num)
  linarith

theorem exp_small : Real.exp (-(800*(145/10000))) ≤ 1/59000 := by
  have h1 : Real.exp (-(800*(145/10000))) ≤ Real.exp (-11) := Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp (-11) * Real.exp 1 ^ 11 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have h3 : (2.718:ℝ)^11 ≤ Real.exp 1 ^ 11 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 11
  have h4 : (59000:ℝ) ≤ 2.718^11 := by norm_num
  have h5 : 0 < Real.exp (-11) := Real.exp_pos _
  nlinarith [mul_le_mul_of_nonneg_left (h4.trans h3) h5.le]

theorem split_tail (d : CaseData) (j : ℕ) (hp : 0 < d.p) (sel : ℤ × ℤ → ℤ)
    (hsel : ∀ c : ℤ × ℤ, sel c = c.1 ∨ sel c = c.2)
    (hα : (145:ℝ)/10000 ≤ Real.pi * (j:ℝ) / (9*Real.sqrt d.p)) :
    |componentSum d j sel - ∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellReal d j sel i k|
      ≤ 1/100 := by
  obtain ⟨hgs, hgb⟩ := g_sum
  obtain ⟨α, hαe⟩ : ∃ α : ℝ, α = Real.pi * (j:ℝ) / (9*Real.sqrt d.p) := ⟨_, rfl⟩
  rw [← hαe] at hα
  have hexp : ∀ n : ℝ, Real.exp (-Real.pi * (j:ℝ) * n / (9*Real.sqrt d.p)) = Real.exp (-(α * n)) := by
    intro n; rw [hαe]; congr 1; ring
  obtain ⟨f, hf⟩ : ∃ f : ℤ × ℤ → ℝ, f = fun v => (sel (charCoefficient d v.1 v.2):ℝ) /
      (normIndex v.1 v.2:ℝ) * Real.exp (-(α * (normIndex v.1 v.2:ℝ))) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℝ, g = fun a : ℤ => Real.exp (-(29/36000) * (a:ℝ)^2) := ⟨_, rfl⟩
  have hgs' : Summable g := by rw [hg]; exact hgs
  have hgb' : ∑' a, g a ≤ 105 := by rw [hg]; exact hgb
  have hcs : componentSum d j sel = ∑' v, f v := by
    unfold componentSum
    refine tsum_congr (fun v => ?_)
    rw [hf]; simp only [hexp]
  have gpos : ∀ a, 0 ≤ g a := by intro a; rw [hg]; exact (Real.exp_pos _).le
  have hprod : Summable (fun v : ℤ × ℤ => g v.1 * g v.2) :=
    Summable.mul_of_nonneg hgs' hgs' (fun a => gpos a) (fun a => gpos a)
  have hglob : ∀ v, |f v| ≤ 2 * (g v.1 * g v.2) := by
    intro v; rw [hf, hg]; exact glob_pt d sel hsel α hα v.1 v.2
  obtain ⟨S, hS⟩ : ∃ S : Finset (ℕ × ℕ), S = (Finset.range 25 ×ˢ Finset.range 25).filter
      (fun ik => 1 ≤ normIndex (1+3*((ik.1:ℤ)-12)) (3*((ik.2:ℤ)-12)) ∧
        normIndex (1+3*((ik.1:ℤ)-12)) (3*((ik.2:ℤ)-12)) ≤ (cutoff:ℤ)) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ × ℕ → ℤ × ℤ, φ = fun ik => (1+3*((ik.1:ℤ)-12), 3*((ik.2:ℤ)-12)) :=
    ⟨_, rfl⟩
  have hfin : ∑ v ∈ S.image φ, f v
      = ∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellReal d j sel i k := by
    rw [Finset.sum_image (by
      intro x _ y _ hxy
      rw [hφ] at hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      ext <;> omega)]
    rw [hS, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    unfold cellReal; rw [hf, hφ]; simp only [hexp]
  have hnotT : ∀ v : ℤ × ℤ, v ∉ S.image φ → ¬ ∃ i k : ℕ, i < 25 ∧ k < 25 ∧
      1+3*((i:ℤ)-12) = v.1 ∧ 3*((k:ℤ)-12) = v.2 ∧ 1 ≤ normIndex v.1 v.2 ∧
        normIndex v.1 v.2 ≤ (cutoff:ℤ) := by
    rintro v hv ⟨i, k, hi, hk, ha, hb, h1, h2⟩
    apply hv
    rw [Finset.mem_image]
    refine ⟨(i,k), ?_, ?_⟩
    · rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨hi, hk⟩, ?_⟩
      simp only [ha, hb]; exact ⟨h1, h2⟩
    · rw [hφ]; exact Prod.ext ha hb
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1/25 * Real.exp (-(800*(145/10000))) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨f1, hf1⟩ : ∃ f1 : ℤ × ℤ → ℝ, f1 = fun v => if v ∈ S.image φ then f v else 0 := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2 : ℤ × ℤ → ℝ, f2 = fun v => if v ∈ S.image φ then 0 else f v := ⟨_, rfl⟩
  have htl : ∀ v, |f2 v| ≤ C * (g v.1 * g v.2) := by
    intro v; rw [hf2]; dsimp only; split_ifs with hv
    · rw [abs_zero]; exact mul_nonneg hC0 (mul_nonneg (gpos _) (gpos _))
    · rw [hf, hg, hC]; exact tail_pt d sel hsel α hα v.1 v.2 (hnotT v hv)
  have hb1 : ∀ v, |f1 v| ≤ 2 * (g v.1 * g v.2) := by
    intro v; rw [hf1]; dsimp only; split_ifs with hv
    · exact hglob v
    · rw [abs_zero]; exact mul_nonneg (by norm_num) (mul_nonneg (gpos _) (gpos _))
  have hb2 : ∀ v, |f2 v| ≤ 2 * (g v.1 * g v.2) := by
    intro v; rw [hf2]; dsimp only; split_ifs with hv
    · rw [abs_zero]; exact mul_nonneg (by norm_num) (mul_nonneg (gpos _) (gpos _))
    · exact hglob v
  have hH : Summable (fun v : ℤ × ℤ => 2 * (g v.1 * g v.2)) := hprod.mul_left 2
  have hs1 : Summable f1 :=
    Summable.of_norm_bounded hH (fun v => by rw [Real.norm_eq_abs]; exact hb1 v)
  have hs2 : Summable f2 :=
    Summable.of_norm_bounded hH (fun v => by rw [Real.norm_eq_abs]; exact hb2 v)
  have hsplit : ∑' v, f v = ∑ v ∈ S.image φ, f v + ∑' v, f2 v := by
    have e1 : ∑' v, f1 v = ∑ v ∈ S.image φ, f v := by
      rw [tsum_eq_sum (s := S.image φ) (fun b hb => by rw [hf1]; dsimp only; rw [if_neg hb])]
      exact Finset.sum_congr rfl (fun v hv => by rw [hf1]; dsimp only; rw [if_pos hv])
    rw [← e1, ← hs1.tsum_add hs2]
    refine tsum_congr (fun v => ?_)
    rw [hf1, hf2]; dsimp only; split_ifs <;> simp
  have hCh : Summable (fun v : ℤ × ℤ => C * (g v.1 * g v.2)) := hprod.mul_left C
  have hup := Summable.tsum_le_tsum (fun v => (abs_le.mp (htl v)).2) hs2 hCh
  have hlo := Summable.tsum_le_tsum (fun v => (abs_le.mp (htl v)).1) hCh.neg hs2
  rw [tsum_neg] at hlo
  have hval : ∑' v : ℤ × ℤ, C * (g v.1 * g v.2) = C * ((∑' a, g a) * (∑' a, g a)) := by
    rw [tsum_mul_left, hgs'.tsum_mul_tsum hgs' hprod]
  have hGnn : 0 ≤ ∑' a, g a := tsum_nonneg gpos
  have hCb : C ≤ 1/25 * (1/59000) := by rw [hC]; linarith [exp_small]
  have hfinal : C * ((∑' a, g a) * (∑' a, g a)) ≤ 1/100 := by
    have hG2 : (∑' a, g a) * (∑' a, g a) ≤ 105*105 := mul_le_mul hgb' hgb' hGnn (by norm_num)
    calc C * ((∑' a, g a) * (∑' a, g a)) ≤ (1/25*(1/59000)) * (105*105) :=
          mul_le_mul hCb hG2 (mul_nonneg hGnn hGnn) (by norm_num)
      _ ≤ 1/100 := by norm_num
  rw [hcs, hsplit, ← hfin, add_sub_cancel_left, abs_le]
  constructor <;> linarith
theorem back_of_list (v : Array ℤ) (m : ℕ) (f : ℕ → ℤ) (hv : v.toList = (List.range (m+1)).map f) :
    v.back! = f m := by
  have hs : v.size = m+1 := by rw [← Array.length_toList, hv]; simp
  rw [Array.back!, hs, Nat.add_sub_cancel, getElem!_pos v m (by omega), ← Array.getElem_toList]
  simp [hv]

theorem powers_list (q : ℤ) (m : ℕ) :
    ((List.range m).foldl (fun (v : Array ℤ) _ => v.push (v.back! * q / scale)) #[scale]).toList
      = (List.range (m+1)).map (wseq q) := by
  induction m with
  | zero => simp [wseq]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.toList_push, ih,
      List.range_succ (n := m+1), List.map_append]
    simp only [List.map_cons, List.map_nil, wseq]
    rw [back_of_list _ m (wseq q) ih]

theorem powers_get (d : CaseData) (j : ℕ) (n : ℕ) :
    (powers d j)[n]?.getD 0 = if n ≤ cutoff then wseq (d.qNumerator^j / scale^(j-1)) n else 0 := by
  unfold powers
  rw [← Array.getElem?_toList, powers_list]
  split_ifs with h
  · rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem rounded_eq (d : CaseData) (j : ℕ) : rounded d j = rounded2 d j := by
  simp only [rounded, rounded2, powers_get]

def cellInt (d : CaseData) (j : ℕ) (sel : ℤ × ℤ → ℤ) (i k : ℤ) : ℤ :=
  let q := d.qNumerator^j / scale^(j-1)
  let a : ℤ := 1+3*(i-12)
  let b : ℤ := 3*(k-12)
  let n := normIndex a b
  if 1 ≤ n ∧ n ≤ (cutoff:ℤ) then
    sel (charCoefficient d a b) * (if n.toNat ≤ cutoff then wseq q n.toNat else 0) / n
  else 0

theorem foldl_sum {α : Type} (F : ℤ × ℤ → α → ℤ × ℤ) (g : α → ℤ × ℤ) (hF : ∀ s k, F s k = s + g k)
    (l : List α) (s : ℤ × ℤ) : l.foldl F s = s + (l.map g).sum := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, hF, List.map_cons, List.sum_cons, add_assoc]

theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

theorem fm_single (l : List ℕ) : List.flatMap (fun a : ℕ => [(a : ℤ)]) l = List.map (fun a : ℕ => (a : ℤ)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, ih]; rfl

theorem sum_pair {β : Type} (l : List β) (u v : β → ℤ) :
    (l.map (fun x => (u x, v x))).sum = ((l.map u).sum, (l.map v).sum) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]; rfl

theorem rounded2_sum (d : CaseData) (j : ℕ) :
    rounded2 d j = (∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellInt d j Prod.fst (i:ℤ) (k:ℤ),
      ∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellInt d j Prod.snd (i:ℤ) (k:ℤ)) := by
  simp only [rounded2]
  rw [foldl_sum _ (fun i : ℤ => (∑ k ∈ Finset.range 25, cellInt d j Prod.fst i (k:ℤ),
      ∑ k ∈ Finset.range 25, cellInt d j Prod.snd i (k:ℤ)))]
  · simp [← list_sum_range]
    rw [fm_single, List.map_map, show ((0:ℤ),(0:ℤ)) = 0 from rfl, zero_add]
    exact sum_pair _ _ _
  · intro s i
    rw [foldl_sum _ (fun k : ℤ => (cellInt d j Prod.fst i k, cellInt d j Prod.snd i k))]
    · simp [← list_sum_range]
      rw [fm_single, List.map_map]
      exact sum_pair _ _ _
    · intro s k
      simp only [cellInt]
      split_ifs <;> simp [Prod.ext_iff]
theorem exp_cast (p j : ℕ) (n : ℤ) (hn : 0 ≤ n) :
    Real.exp (-Real.pi * (j:ℝ) * (n:ℝ) / (9*Real.sqrt p))
      = Real.exp (-Real.pi * (j:ℝ) / (9*Real.sqrt p)) ^ n.toNat := by
  rw [← Real.exp_nat_mul]
  congr 1
  have : ((n.toNat : ℕ) : ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [this]; ring

theorem cell_err (d : CaseData) (j : ℕ) (sel : ℤ × ℤ → ℤ) (hsel : ∀ c : ℤ × ℤ, sel c = c.1 ∨ sel c = c.2)
    (δ : ℝ) (hq0 : 0 ≤ d.qNumerator^j / scale^(j-1)) (hqS : d.qNumerator^j / scale^(j-1) ≤ scale)
    (hx : |((d.qNumerator^j / scale^(j-1) : ℤ):ℝ)/(scale:ℝ)
      - Real.exp (-Real.pi * (j:ℝ) / (9*Real.sqrt d.p))| ≤ δ) (i k : ℕ) :
    |cellReal d j sel i k - (cellInt d j sel (i:ℤ) (k:ℤ) : ℝ)/(scale:ℝ)| ≤ 35*(δ + 1/(scale:ℝ)) + 1/(scale:ℝ) := by
  have hS : (0:ℝ) < (scale:ℝ) := by simp [scale]
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) hx
  simp only [cellReal, cellInt]
  split_ifs with h1 h2
  · set a : ℤ := 1+3*((i:ℤ)-12)
    set b : ℤ := 3*((k:ℤ)-12)
    set n := normIndex a b
    set q := d.qNumerator^j / scale^(j-1)
    set x := Real.exp (-Real.pi * (j:ℝ) / (9*Real.sqrt d.p))
    set c := sel (charCoefficient d a b)
    have hcb : 3*c^2 ≤ 4*n := by
      rcases hsel (charCoefficient d a b) with h | h
      · rw [show c = (charCoefficient d a b).1 from h]; exact (char_bound d a b).1
      · rw [show c = (charCoefficient d a b).2 from h]; exact (char_bound d a b).2
    have h900 : n ≤ 900 := by have h := h1.2; unfold cutoff at h; exact_mod_cast h
    have hcabs : |(c:ℝ)| ≤ 35 := by
      have : |c| ≤ 35 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      exact_mod_cast this
    have hn0 : (0:ℤ) ≤ n := by omega
    have hnr : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast h1.1
    have hnpos : (0:ℝ) < (n:ℝ) := by linarith
    rw [exp_cast d.p j n hn0]
    set m := n.toNat
    have hm : ((m:ℕ):ℝ) = (n:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    have hx0 : 0 ≤ x := (Real.exp_pos _).le
    have hx1 : x ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ Real.pi * (j:ℝ) / (9*Real.sqrt d.p) := by positivity
      have e : -Real.pi * (j:ℝ) / (9*Real.sqrt d.p) = -(Real.pi * (j:ℝ) / (9*Real.sqrt d.p)) := by ring
      rw [e]; linarith
    have hw := wseq_err q hq0 hqS x δ hx0 hx1 hx m
    rw [hm] at hw
    set w := wseq q m
    have he := ediv_err (c*w) n (by omega)
    have key : (c:ℝ)/(n:ℝ) * x^m - ((c*w/n : ℤ):ℝ)/(scale:ℝ)
        = (c:ℝ)/(n:ℝ) * (x^m - (w:ℝ)/(scale:ℝ)) + (((c*w:ℤ):ℝ)/(n:ℝ) - ((c*w/n : ℤ):ℝ))/(scale:ℝ) := by
      push_cast; field_simp; ring
    rw [key]
    calc _ ≤ |(c:ℝ)/(n:ℝ) * (x^m - (w:ℝ)/(scale:ℝ))| + |(((c*w:ℤ):ℝ)/(n:ℝ) - ((c*w/n : ℤ):ℝ))/(scale:ℝ)| :=
          abs_add_le _ _
      _ ≤ 35*(δ + 1/(scale:ℝ)) + 1/(scale:ℝ) := by
          gcongr
          · rw [abs_mul, abs_div, abs_of_pos hnpos, abs_sub_comm]
            calc |(c:ℝ)| / (n:ℝ) * |(w:ℝ)/(scale:ℝ) - x^m| ≤ |(c:ℝ)| / (n:ℝ) * ((n:ℝ) * (δ + 1/(scale:ℝ))) := by
                  gcongr
              _ = |(c:ℝ)| * (δ + 1/(scale:ℝ)) := by field_simp
              _ ≤ 35 * (δ + 1/(scale:ℝ)) := by gcongr
          · rw [abs_div, abs_of_pos hS, abs_sub_comm]
            gcongr
  · exfalso; apply h2; unfold cutoff at h1 ⊢; omega
  · simp; positivity

theorem sum_err (d : CaseData) (j : ℕ) (sel : ℤ × ℤ → ℤ) (hsel : ∀ c : ℤ × ℤ, sel c = c.1 ∨ sel c = c.2)
    (δ : ℝ) (hq0 : 0 ≤ d.qNumerator^j / scale^(j-1)) (hqS : d.qNumerator^j / scale^(j-1) ≤ scale)
    (hx : |((d.qNumerator^j / scale^(j-1) : ℤ):ℝ)/(scale:ℝ)
      - Real.exp (-Real.pi * (j:ℝ) / (9*Real.sqrt d.p))| ≤ δ) :
    |∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellReal d j sel i k
      - ((∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellInt d j sel (i:ℤ) (k:ℤ) : ℤ):ℝ)/(scale:ℝ)|
      ≤ 625*(35*(δ + 1/(scale:ℝ)) + 1/(scale:ℝ)) := by
  have e : ∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellReal d j sel i k
      - ((∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellInt d j sel (i:ℤ) (k:ℤ) : ℤ):ℝ)/(scale:ℝ)
      = ∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25,
          (cellReal d j sel i k - (cellInt d j sel (i:ℤ) (k:ℤ) : ℝ)/(scale:ℝ)) := by
    push_cast; rw [Finset.sum_div]; simp only [Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)).trans ?_
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
    (fun k _ => cell_err d j sel hsel δ hq0 hqS hx i k))).trans ?_
  simp; linarith

theorem quad (A B a b e : ℝ) (hA : |A - a| ≤ e) (hB : |B - b| ≤ e) (he : e ≤ 103/10000)
    (hab : |2*a-b| + |2*b-a| ≤ 62/10) : |(A^2 - A*B + B^2) - (a^2 - a*b + b^2)| < 1/10 := by
  have k : (A^2 - A*B + B^2) - (a^2 - a*b + b^2)
      = (A-a)*(2*a-b) + (B-b)*(2*b-a) + ((A-a)^2 - (A-a)*(B-b) + (B-b)^2) := by ring
  rw [k]
  have e0 : 0 ≤ e := le_trans (abs_nonneg _) hA
  have t1 : |(A-a)*(2*a-b)| ≤ e*|2*a-b| := by rw [abs_mul]; gcongr
  have t2 : |(B-b)*(2*b-a)| ≤ e*|2*b-a| := by rw [abs_mul]; gcongr
  have t3 : |(A-a)^2 - (A-a)*(B-b) + (B-b)^2| ≤ 3*e^2 := by
    have := abs_le.mp hA; have := abs_le.mp hB
    rw [abs_le]; constructor <;> nlinarith
  calc _ ≤ |(A-a)*(2*a-b)| + |(B-b)*(2*b-a)| + |(A-a)^2 - (A-a)*(B-b) + (B-b)^2| := abs_add_three _ _ _
    _ ≤ e*|2*a-b| + e*|2*b-a| + 3*e^2 := by gcongr
    _ < 1/10 := by nlinarith [abs_nonneg (2*a-b), abs_nonneg (2*b-a)]

theorem case_ok (d : CaseData) (j : ℕ) (hp : 0 < d.p) (δ : ℝ) (hδ : δ ≤ 1/10^8)
    (hq0 : 0 ≤ d.qNumerator^j / scale^(j-1)) (hqS : d.qNumerator^j / scale^(j-1) ≤ scale)
    (hx : |((d.qNumerator^j / scale^(j-1) : ℤ):ℝ)/(scale:ℝ)
      - Real.exp (-Real.pi * (j:ℝ) / (9*Real.sqrt d.p))| ≤ δ)
    (hα : (145:ℝ)/10000 ≤ Real.pi * (j:ℝ) / (9*Real.sqrt d.p))
    (s0 s1 : ℤ) (hs : rounded d j = (s0, s1)) (hbig : |2*s0 - s1| + |2*s1 - s0| ≤ 62*10^9) :
    |pieceSq d j - (integerSq d j : ℝ)/(scale:ℝ)^2| < 1/10 := by
  have hS : (0:ℝ) < (scale:ℝ) := by simp [scale]
  rw [rounded_eq, rounded2_sum, Prod.mk.injEq] at hs
  have hf : ∀ c : ℤ × ℤ, Prod.fst c = c.1 ∨ Prod.fst c = c.2 := fun c => Or.inl rfl
  have hn : ∀ c : ℤ × ℤ, Prod.snd c = c.1 ∨ Prod.snd c = c.2 := fun c => Or.inr rfl
  have bnd : ∀ sel : ℤ × ℤ → ℤ, (∀ c : ℤ × ℤ, sel c = c.1 ∨ sel c = c.2) → ∀ s : ℤ,
      (∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellInt d j sel (i:ℤ) (k:ℤ)) = s →
      |componentSum d j sel - (s:ℝ)/(scale:ℝ)| ≤ 103/10000 := by
    intro sel hsel s hs'
    have h1 := split_tail d j hp sel hsel hα
    have h2 := sum_err d j sel hsel δ hq0 hqS hx
    rw [hs'] at h2
    have h3 : 625*(35*(δ + 1/(scale:ℝ)) + 1/(scale:ℝ)) ≤ 3/10000 := by
      simp only [scale]; push_cast; nlinarith
    calc _ ≤ |componentSum d j sel - ∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellReal d j sel i k|
          + |∑ i ∈ Finset.range 25, ∑ k ∈ Finset.range 25, cellReal d j sel i k - (s:ℝ)/(scale:ℝ)| :=
          abs_sub_le _ _ _
      _ ≤ 103/10000 := by linarith
  have hA := bnd Prod.fst hf s0 hs.1
  have hB := bnd Prod.snd hn s1 hs.2
  have hI : (integerSq d j : ℝ)/(scale:ℝ)^2
      = ((s0:ℝ)/scale)^2 - ((s0:ℝ)/scale)*((s1:ℝ)/scale) + ((s1:ℝ)/scale)^2 := by
    have : integerSq d j = normIndex s0 s1 := by
      unfold integerSq; rw [rounded_eq, rounded2_sum, hs.1, hs.2]
    rw [this]; unfold normIndex; push_cast; field_simp
  have hab : |2*((s0:ℝ)/scale) - (s1:ℝ)/scale| + |2*((s1:ℝ)/scale) - (s0:ℝ)/scale| ≤ 62/10 := by
    have e1 : 2*((s0:ℝ)/scale) - (s1:ℝ)/scale = ((2*s0 - s1 : ℤ):ℝ)/scale := by push_cast; ring
    have e2 : 2*((s1:ℝ)/scale) - (s0:ℝ)/scale = ((2*s1 - s0 : ℤ):ℝ)/scale := by push_cast; ring
    rw [e1, e2, abs_div, abs_div, abs_of_pos hS, ← add_div, div_le_iff₀ hS]
    have : ((|2*s0 - s1| + |2*s1 - s0| : ℤ):ℝ) ≤ ((62*10^9 : ℤ):ℝ) := by exact_mod_cast hbig
    push_cast at this; simp only [scale]; push_cast; linarith
  unfold pieceSq
  simp only []
  rw [hI]
  exact quad _ _ _ _ _ hA hB le_rfl hab

theorem exp_window (t lo hi : ℝ) (h1 : lo ≤ t) (h2 : t ≤ hi) (h0 : 0 ≤ lo) (h3 : hi ≤ 1) :
    (∑ m ∈ Finset.range 7, (-hi)^m / (m.factorial:ℝ)) - hi^7 * (8/35280) ≤ Real.exp (-t) ∧
    Real.exp (-t) ≤ (∑ m ∈ Finset.range 7, (-lo)^m / (m.factorial:ℝ)) + lo^7 * (8/35280) := by
  have bA := Real.exp_bound (x := -hi) (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact h3) (n := 7) (by norm_num)
  have bB := Real.exp_bound (x := -lo) (by rw [abs_neg, abs_of_nonneg h0]; linarith) (n := 7) (by norm_num)
  rw [abs_neg, abs_of_nonneg (a := hi) (by linarith)] at bA
  rw [abs_neg, abs_of_nonneg (a := lo) h0] at bB
  have eA := (abs_le.mp bA).1
  have eB := (abs_le.mp bB).2
  have m1 : Real.exp (-hi) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
  have m2 : Real.exp (-t) ≤ Real.exp (-lo) := Real.exp_le_exp.mpr (by linarith)
  norm_num [Nat.factorial] at eA eB ⊢
  constructor <;> linarith

theorem x1_close (p : ℕ) (s1 s2 lo hi c : ℝ) (hs1 : 0 < s1) (hs2 : 0 ≤ s2) (hs1p : s1^2 ≤ (p:ℝ)) (hs2p : (p:ℝ) ≤ s2^2)
    (hlo : lo * (9*s2) ≤ 314159265358979323846/10^20) (hhi : 314159265358979323847/10^20 ≤ hi * (9*s1))
    (hlo0 : 0 ≤ lo) (hhi1 : hi ≤ 1)
    (hA : c - 2/10^9 ≤ (∑ m ∈ Finset.range 7, (-hi)^m / (m.factorial:ℝ)) - hi^7 * (8/35280))
    (hB : (∑ m ∈ Finset.range 7, (-lo)^m / (m.factorial:ℝ)) + lo^7 * (8/35280) ≤ c + 2/10^9) :
    |c - Real.exp (-(Real.pi/(9*Real.sqrt p)))| ≤ 2/10^9 ∧ lo ≤ Real.pi/(9*Real.sqrt p) := by
  have hpi1 := Real.pi_gt_d20
  have hpi2 := Real.pi_lt_d20
  have r1 : s1 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le hs1p
  have r2 : Real.sqrt p ≤ s2 := by
    rw [Real.sqrt_le_left]; · exact hs2p
    · exact hs2
  have hsp : 0 < Real.sqrt p := lt_of_lt_of_le hs1 r1
  have L : lo ≤ Real.pi/(9*Real.sqrt p) := by
    rw [le_div_iff₀ (by positivity)]; norm_num at hlo hpi1; nlinarith
  have H : Real.pi/(9*Real.sqrt p) ≤ hi := by
    rw [div_le_iff₀ (by positivity)]; norm_num at hhi hpi2; nlinarith
  obtain ⟨wA, wB⟩ := exp_window _ lo hi L H hlo0 hhi1
  refine ⟨?_, L⟩
  rw [abs_le]; constructor <;> linarith

theorem q4_close (c : ℤ) (x1 δ1 : ℝ) (hc0 : 0 ≤ c) (hcS : c ≤ scale) (hx0 : 0 ≤ x1) (hx1 : x1 ≤ 1)
    (h : |(c:ℝ)/(scale:ℝ) - x1| ≤ δ1) :
    |((c^4 / scale^3 : ℤ):ℝ)/(scale:ℝ) - x1^4| ≤ 4*δ1 + 1/(scale:ℝ) := by
  have hS : (0:ℝ) < (scale:ℝ) := by simp [scale]
  have e := ediv_err (c^4) (scale^3) (by simp [scale])
  set y : ℝ := (c:ℝ)/(scale:ℝ)
  have hy0 : 0 ≤ y := div_nonneg (by exact_mod_cast hc0) hS.le
  have hy1 : y ≤ 1 := by rw [div_le_one hS]; exact_mod_cast hcS
  have k : ((c^4 / scale^3 : ℤ):ℝ)/(scale:ℝ) - x1^4
      = (((c^4 / scale^3 : ℤ):ℝ) - ((c^4:ℤ):ℝ)/((scale^3:ℤ):ℝ))/(scale:ℝ) + (y - x1)*(y^3+y^2*x1+y*x1^2+x1^3) := by
    simp only [y]; push_cast; field_simp; ring
  rw [k]
  have hδ1 : 0 ≤ δ1 := le_trans (abs_nonneg _) h
  have hp : 0 ≤ y^3+y^2*x1+y*x1^2+x1^3 := by positivity
  have hp4 : y^3+y^2*x1+y*x1^2+x1^3 ≤ 4 := by
    have := pow_le_one₀ hy0 hy1 (n := 3); have := pow_le_one₀ hx0 hx1 (n := 3)
    nlinarith [mul_le_one₀ (pow_le_one₀ hy0 hy1 (n := 2)) hx0 hx1, mul_le_one₀ hy1 (pow_nonneg hx0 2) (pow_le_one₀ hx0 hx1 (n := 2))]
  calc _ ≤ |(((c^4 / scale^3 : ℤ):ℝ) - ((c^4:ℤ):ℝ)/((scale^3:ℤ):ℝ))/(scale:ℝ)| + |(y - x1)*(y^3+y^2*x1+y*x1^2+x1^3)| :=
        abs_add_le _ _
    _ ≤ 1/(scale:ℝ) + δ1*4 := by
        gcongr
        · rw [abs_div, abs_of_pos hS]; gcongr
        · rw [abs_mul, abs_of_nonneg hp]; gcongr
    _ = 4*δ1 + 1/(scale:ℝ) := by ring

theorem hx_one (d : CaseData) (h : |(d.qNumerator:ℝ)/(scale:ℝ) - Real.exp (-(Real.pi/(9*Real.sqrt d.p)))| ≤ 2/10^9) :
    |((d.qNumerator^1 / scale^(1-1) : ℤ):ℝ)/(scale:ℝ) - Real.exp (-Real.pi * ((1:ℕ):ℝ) / (9*Real.sqrt d.p))| ≤ 1/10^8 := by
  have e : -Real.pi * ((1:ℕ):ℝ) / (9*Real.sqrt d.p) = -(Real.pi/(9*Real.sqrt d.p)) := by push_cast; ring
  rw [e]; simp only [pow_one, Nat.sub_self, pow_zero, Int.ediv_one]
  linarith

theorem hx_four (d : CaseData) (hc0 : 0 ≤ d.qNumerator) (hcS : d.qNumerator ≤ scale)
    (h : |(d.qNumerator:ℝ)/(scale:ℝ) - Real.exp (-(Real.pi/(9*Real.sqrt d.p)))| ≤ 2/10^9) :
    |((d.qNumerator^4 / scale^(4-1) : ℤ):ℝ)/(scale:ℝ) - Real.exp (-Real.pi * ((4:ℕ):ℝ) / (9*Real.sqrt d.p))| ≤ 1/10^8 := by
  have e : Real.exp (-Real.pi * ((4:ℕ):ℝ) / (9*Real.sqrt d.p)) = Real.exp (-(Real.pi/(9*Real.sqrt d.p)))^4 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [e]
  have := q4_close d.qNumerator _ _ hc0 hcS (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by have : 0 ≤ Real.pi/(9*Real.sqrt d.p) := by positivity
                                 linarith)) h
  have hS : (1:ℝ)/(scale:ℝ) = 1/10^10 := by norm_num [scale]
  rw [hS] at this
  simp only [show (4:ℕ) - 1 = 3 from rfl]
  linarith

theorem alpha_of (d : CaseData) (j : ℕ) (hj : j = 1 ∨ j = 4) (lo : ℝ) (hlo : (145:ℝ)/10000 ≤ lo)
    (h : lo ≤ Real.pi/(9*Real.sqrt d.p)) : (145:ℝ)/10000 ≤ Real.pi * (j:ℝ) / (9*Real.sqrt d.p) := by
  have hp : 0 ≤ Real.pi/(9*Real.sqrt d.p) := by positivity
  rcases hj with rfl | rfl
  · push_cast; rw [mul_one]; linarith
  · have e : Real.pi * ((4:ℕ):ℝ) / (9*Real.sqrt d.p) = 4*(Real.pi/(9*Real.sqrt d.p)) := by push_cast; ring
    rw [e]; linarith


theorem xc_19 : |(9230413940:ℝ)/10^10 - Real.exp (-(Real.pi/(9*Real.sqrt (19:ℕ))))| ≤ 2/10^9 ∧
    (80081198238401/1000000000000000:ℝ) ≤ Real.pi/(9*Real.sqrt (19:ℕ)) :=
  x1_close 19 (217944947177/50000000000) (4358898943541/1000000000000) (80081198238401/1000000000000000) (4004059911921/50000000000000) ((9230413940:ℝ)/10^10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

set_option maxRecDepth 100000 in
theorem rv_19_1 : rounded ⟨19,7,2,(-16,5),9230413940⟩ 1 = (17154543813, 9249360879) := by rw [rounded_eq]; decide +kernel
set_option maxRecDepth 100000 in
theorem rv_19_4 : rounded ⟨19,7,2,(-16,5),9230413940⟩ 4 = (9331501339, 2090543919) := by rw [rounded_eq]; decide +kernel

theorem xc_109 : |(9671183089:ℝ)/10^10 - Real.exp (-(Real.pi/(9*Real.sqrt (109:ℕ))))| ≤ 2/10^9 ∧
    (33434444678509/1000000000000000:ℝ) ≤ Real.pi/(9*Real.sqrt (109:ℕ)) :=
  x1_close 109 (1044030650891/100000000000) (10440306508911/1000000000000) (33434444678509/1000000000000000) (33434444678513/1000000000000000) ((9671183089:ℝ)/10^10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

set_option maxRecDepth 100000 in
theorem rv_109_1 : rounded ⟨109,45,1,(-7,5),9671183089⟩ 1 = (7872971377, -12650643066) := by rw [rounded_eq]; decide +kernel
set_option maxRecDepth 100000 in
theorem rv_109_4 : rounded ⟨109,45,1,(-7,5),9671183089⟩ 4 = (8964109562, -5521408209) := by rw [rounded_eq]; decide +kernel

theorem xc_379 : |(9822294832:ℝ)/10^10 - Real.exp (-(Real.pi/(9*Real.sqrt (379:ℕ))))| ≤ 2/10^9 ∧
    (2241288543863/125000000000000:ℝ) ≤ Real.pi/(9*Real.sqrt (379:ℕ)) :=
  x1_close 379 (19467922333931/1000000000000) (4866980583483/250000000000) (2241288543863/125000000000000) (8965154175453/500000000000000) ((9822294832:ℝ)/10^10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

set_option maxRecDepth 100000 in
theorem rv_379_1 : rounded ⟨379,51,1,(-22,-7),9822294832⟩ 1 = (14991523473, 9474345458) := by rw [rounded_eq]; decide +kernel
set_option maxRecDepth 100000 in
theorem rv_379_4 : rounded ⟨379,51,1,(-22,-7),9822294832⟩ 4 = (11610405216, 5652642681) := by rw [rounded_eq]; decide +kernel

theorem xc_577 : |(9855732755:ℝ)/10^10 - Real.exp (-(Real.pi/(9*Real.sqrt (577:ℕ))))| ≤ 2/10^9 ∧
    (581272059701/40000000000000:ℝ) ≤ Real.pi/(9*Real.sqrt (577:ℕ)) :=
  x1_close 577 (1501301518683/62500000000) (24020824298929/1000000000000) (581272059701/40000000000000) (7265900746263/500000000000000) ((9855732755:ℝ)/10^10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)

set_option maxRecDepth 100000 in
theorem rv_577_1 : rounded ⟨577,363,1,(-19,8),9855732755⟩ 1 = (6917457972, -8408264233) := by rw [rounded_eq]; decide +kernel
set_option maxRecDepth 100000 in
theorem rv_577_4 : rounded ⟨577,363,1,(-19,8),9855732755⟩ 4 = (7376879709, -4111902294) := by rw [rounded_eq]; decide +kernel

theorem H2_proof : ∀ d ∈ examples, ∀ j : ℕ, j=1 ∨ j=4 →
    |pieceSq d j - (integerSq d j:ℝ)/(scale:ℝ)^2| < 1/10 := by
  intro d hd j hj
  simp only [examples, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · have hx := xc_19
    have hq : (((⟨19,7,2,(-16,5),9230413940⟩ : CaseData).qNumerator : ℤ) : ℝ)/(scale:ℝ) = (9230413940:ℝ)/10^10 := by norm_num [scale]
    have hx' : |((⟨19,7,2,(-16,5),9230413940⟩ : CaseData).qNumerator:ℝ)/(scale:ℝ) - Real.exp (-(Real.pi/(9*Real.sqrt (⟨19,7,2,(-16,5),9230413940⟩ : CaseData).p)))| ≤ 2/10^9 := by
      rw [hq]; exact hx.1
    have ha := alpha_of ⟨19,7,2,(-16,5),9230413940⟩ j hj _ (by norm_num) hx.2
    rcases hj with rfl | rfl
    · exact case_ok _ 1 (by norm_num) (1/10^8) le_rfl (by norm_num [scale]) (by norm_num [scale]) (hx_one _ hx') ha _ _ rv_19_1 (by norm_num)
    · exact case_ok _ 4 (by norm_num) (1/10^8) le_rfl (by norm_num [scale]) (by norm_num [scale])
        (hx_four _ (by norm_num) (by norm_num [scale]) hx') ha _ _ rv_19_4 (by norm_num)
  · have hx := xc_109
    have hq : (((⟨109,45,1,(-7,5),9671183089⟩ : CaseData).qNumerator : ℤ) : ℝ)/(scale:ℝ) = (9671183089:ℝ)/10^10 := by norm_num [scale]
    have hx' : |((⟨109,45,1,(-7,5),9671183089⟩ : CaseData).qNumerator:ℝ)/(scale:ℝ) - Real.exp (-(Real.pi/(9*Real.sqrt (⟨109,45,1,(-7,5),9671183089⟩ : CaseData).p)))| ≤ 2/10^9 := by
      rw [hq]; exact hx.1
    have ha := alpha_of ⟨109,45,1,(-7,5),9671183089⟩ j hj _ (by norm_num) hx.2
    rcases hj with rfl | rfl
    · exact case_ok _ 1 (by norm_num) (1/10^8) le_rfl (by norm_num [scale]) (by norm_num [scale]) (hx_one _ hx') ha _ _ rv_109_1 (by norm_num)
    · exact case_ok _ 4 (by norm_num) (1/10^8) le_rfl (by norm_num [scale]) (by norm_num [scale])
        (hx_four _ (by norm_num) (by norm_num [scale]) hx') ha _ _ rv_109_4 (by norm_num)
  · have hx := xc_379
    have hq : (((⟨379,51,1,(-22,-7),9822294832⟩ : CaseData).qNumerator : ℤ) : ℝ)/(scale:ℝ) = (9822294832:ℝ)/10^10 := by norm_num [scale]
    have hx' : |((⟨379,51,1,(-22,-7),9822294832⟩ : CaseData).qNumerator:ℝ)/(scale:ℝ) - Real.exp (-(Real.pi/(9*Real.sqrt (⟨379,51,1,(-22,-7),9822294832⟩ : CaseData).p)))| ≤ 2/10^9 := by
      rw [hq]; exact hx.1
    have ha := alpha_of ⟨379,51,1,(-22,-7),9822294832⟩ j hj _ (by norm_num) hx.2
    rcases hj with rfl | rfl
    · exact case_ok _ 1 (by norm_num) (1/10^8) le_rfl (by norm_num [scale]) (by norm_num [scale]) (hx_one _ hx') ha _ _ rv_379_1 (by norm_num)
    · exact case_ok _ 4 (by norm_num) (1/10^8) le_rfl (by norm_num [scale]) (by norm_num [scale])
        (hx_four _ (by norm_num) (by norm_num [scale]) hx') ha _ _ rv_379_4 (by norm_num)
  · have hx := xc_577
    have hq : (((⟨577,363,1,(-19,8),9855732755⟩ : CaseData).qNumerator : ℤ) : ℝ)/(scale:ℝ) = (9855732755:ℝ)/10^10 := by norm_num [scale]
    have hx' : |((⟨577,363,1,(-19,8),9855732755⟩ : CaseData).qNumerator:ℝ)/(scale:ℝ) - Real.exp (-(Real.pi/(9*Real.sqrt (⟨577,363,1,(-19,8),9855732755⟩ : CaseData).p)))| ≤ 2/10^9 := by
      rw [hq]; exact hx.1
    have ha := alpha_of ⟨577,363,1,(-19,8),9855732755⟩ j hj _ (by norm_num) hx.2
    rcases hj with rfl | rfl
    · exact case_ok _ 1 (by norm_num) (1/10^8) le_rfl (by norm_num [scale]) (by norm_num [scale]) (hx_one _ hx') ha _ _ rv_577_1 (by norm_num)
    · exact case_ok _ 4 (by norm_num) (1/10^8) le_rfl (by norm_num [scale]) (by norm_num [scale])
        (hx_four _ (by norm_num) (by norm_num [scale]) hx') ha _ _ rv_577_4 (by norm_num)
end OMA.S_mo_445277

theorem OMA.solution : OMA.R_mo_445277_R1.H2 := OMA.S_mo_445277.H2_proof
