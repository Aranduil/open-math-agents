import OMAStatements.S_oeis_a262179
open OMA.S_oeis_a262179

namespace A262179

noncomputable section PS

open PowerSeries Finset
open PowerSeries renaming derivative → D, coeff_derivative → cDer, coeff_zero_eq_constantCoeff_apply → cZero, coeff_C_mul → cMul, coeff_mul_C → mulC, coeff_succ_X_mul → cXM, coeff → cf, constantCoeff → cst
open Derivation renaming leibniz → leib
open Finset renaming sum_congr → sC
open Finset.HasAntidiagonal renaming antidiagonal → antiD, mem_antidiagonal → inAD
open _root_.Nat renaming factorial_succ → facS
private abbrev Pq := PowerSeries ℚ


def g : Pq := PowerSeries.mk (λ k ↦ 1 / ((2 * k + 1).factorial : ℚ))

lemma u_eq : u = g - 1 := rfl

lemma cfG (k : ℕ) : cf k g = 1 / ((2 * k + 1).factorial : ℚ) := by
  simp [g, coeff_mk]

lemma g₀ : cst g = 1 := by
  rw [← cZero, cfG]; simp

lemma c (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Pq) = C (ofNat(n) : ℚ) :=
  (map_ofNat (C (R := ℚ)) n).symm

lemma ode : X * D ℚ (D ℚ g) * 4 + D ℚ g * 6 = g := by
  rw [c 4, c 6]
  ext k
  rw [map_add, mulC, mulC]
  rcases k with _ | k
  · rw [coeff_zero_X_mul, cDer, cfG, cfG]
    norm_num [Nat.factorial]
  · rw [cXM, cDer, cDer, cfG, cfG]
    have e1 : 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 1 + 1 + 1 := by ring
    rw [e1, facS (2 * (k + 1) + 1 + 1), facS (2 * (k + 1) + 1)]
    have hF : ((2 * (k + 1) + 1).factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma pyth : (g + X * D ℚ g + X * D ℚ g) * (g + X * D ℚ g + X * D ℚ g)
    = 1 + X * (g * g) := by
  apply derivative.ext
  · simp only [map_add, leib, smul_eq_mul, derivative_X, Derivation.map_one_eq_zero]
    linear_combination (g + X * D ℚ g + X * D ℚ g) * ode
  · simp [g₀]

lemma D_pow (f : Pq) (n : ℕ) :
    D ℚ (f ^ (n + 1)) = ((n + 1 : ℕ) : Pq) * f ^ n * D ℚ f := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_assoc]

lemma pId (j : ℕ) :
    (((j + 2) * (j + 1) : ℕ) : Pq) * g ^ (j + 2)
      + ((4 * j + 6 : ℕ) : Pq) * (X * D ℚ (g ^ (j + 2)))
      + ((4 : ℕ) : Pq) * (X * D ℚ (X * D ℚ (g ^ (j + 2))))
    = (((j + 2) * (j + 1) : ℕ) : Pq) * g ^ j
      + (((j + 2) ^ 2 : ℕ) : Pq) * (X * g ^ (j + 2)) := by
  rw [D_pow g (j+1)]
  simp only [leib, Derivation.map_natCast, derivative_X, D_pow g j, smul_eq_mul]
  push_cast
  linear_combination ((j : Pq) + 2) * (j + 1) * g ^ j * pyth
    + ((j : Pq) + 2) * X * g ^ j * g * ode

lemma theta (f : Pq) (n : ℕ) : cf n (X * D ℚ f) = (n : ℚ) * cf n f := by
  rcases n with _ | n
  · simp
  · rw [cXM, cDer]; push_cast; ring

lemma cNat (a n : ℕ) (f : Pq) :
    cf n ((a : Pq) * f) = (a : ℚ) * cf n f := by
  rw [← map_natCast (C (R := ℚ)) a, cMul]

lemma gRec (j m : ℕ) :
    ((j:ℚ) + 2 * m + 4) * (j + 2 * m + 3) * cf (m + 1) (g ^ (j + 2))
      = ((j:ℚ) + 2) * (j + 1) * cf (m + 1) (g ^ j)
        + (j + 2) ^ 2 * cf m (g ^ (j + 2)) := by
  have h := congrArg (cf (m + 1)) (pId j)
  simp only [map_add, cNat, theta] at h
  rw [cXM] at h
  push_cast at h
  linear_combination h

def t (k : ℚ) (i : ℕ) : ℚ := (2 * k + 2 * i + 1) * (k + i + 1)

lemma q_formula (m : ℕ) : ∀ k : ℕ, q m k
    = (1/2 : ℚ) ^ m * (∏ i ∈ range m, t (k:ℚ) i) * cf m (g ^ (2 * k)) := by
  induction m with
  | zero => intro k; simp [q, g₀]
  | succ m ihm =>
    intro k
    induction k with
    | zero => simp [q]
    | succ k ihk =>
      have hq : q (m + 1) (k + 1) = q (m + 1) k
          + ((k + 1 : ℕ) : ℚ) ^ 2 * q m (k + 1) := by
        simp only [q]
        rw [Finset.sum_Icc_succ_top (by omega)]
      rw [hq, ihk, ihm (k + 1)]
      have hrec := gRec (2 * k) m
      have e2 : ∏ i ∈ range (m + 1), t (k : ℚ) i
          = (∏ i ∈ range m, t ((k + 1 : ℕ) : ℚ) i) * t (k : ℚ) 0 := by
        rw [Finset.prod_range_succ']
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        simp only [t]; push_cast; ring
      rw [e2, Finset.prod_range_succ, Nat.mul_succ]
      generalize (∏ i ∈ range m, t ((k + 1 : ℕ) : ℚ) i) = P
      simp only [t]
      push_cast at hrec ⊢
      linear_combination -((1/2 : ℚ) ^ (m + 1) * P / 2) * hrec

lemma dvdu : (X : Pq) ∣ u := by
  rw [X_dvd_iff, u_eq]; simp [g₀]

lemma Du : D ℚ u = D ℚ g := by
  rw [u_eq]; simp

lemma nextL (N : ℕ) : L (N + 1) = L N
    + C (((-1 : ℚ) ^ (N + 1)) / ((N + 1 : ℕ) : ℚ)) * u ^ (N + 1) := by
  unfold L
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma dvdL (N : ℕ) : (X : Pq) ∣ L N := by
  unfold L
  apply Finset.dvd_sum
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  exact Dvd.dvd.mul_left (dvd_trans dvdu (dvd_pow_self _ (by omega))) _

lemma gDL (N : ℕ) : g * D ℚ (L N)
    = -(D ℚ g) + (-1) ^ N * u ^ N * D ℚ g := by
  induction N with
  | zero => simp [L]
  | succ N ih =>
    have hc : C (((-1 : ℚ) ^ (N + 1)) / ((N + 1 : ℕ) : ℚ)) * ((N + 1 : ℕ) : Pq)
        = (-1) ^ (N + 1) := by
      rw [← map_natCast (C (R := ℚ)) (N + 1), ← map_mul]
      have hne : ((N + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ hne]
      simp
    have hd : D ℚ (C (((-1 : ℚ) ^ (N + 1)) / ((N + 1 : ℕ) : ℚ)) * u ^ (N + 1))
        = C (((-1 : ℚ) ^ (N + 1)) / ((N + 1 : ℕ) : ℚ))
          * (((N + 1 : ℕ) : Pq) * u ^ N * D ℚ g) := by
      rw [leib, derivative_C, D_pow, Du]; simp
    have hu : u = g - 1 := u_eq
    rw [nextL, map_add, hd, mul_add, ih]
    linear_combination (g * u ^ N * D ℚ g) * hc
      + ((-1) ^ N * u ^ N * D ℚ g) * hu

lemma ode_uniq (T h rho : Pq) (N : ℕ) (h0 : cf 0 T = 0)
    (heq : g * D ℚ T = h * T + rho) (hrho : X ^ N ∣ rho) :
    ∀ i, i ≤ N → cf i T = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · exact h0
    · have h1 := congrArg (cf i) heq
      have hR : ∑ p ∈ antiD i, cf p.1 h * cf p.2 T = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [ih p.2 (by omega) (by omega), mul_zero]
      have hLs : ∑ p ∈ antiD i, cf p.1 g * cf p.2 (D ℚ T)
          = cf (i + 1) T * ((i:ℚ) + 1) := by
        rw [Finset.sum_eq_single (0, i)]
        · rw [cDer, cZero, g₀, one_mul]
        · rintro ⟨a, b⟩ hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          dsimp only at hp ⊢
          have ha : a ≠ 0 := by
            rintro rfl
            apply hne
            rw [zero_add] at hp
            rw [hp]
          rw [cDer, ih (b + 1) (by omega) (by omega), zero_mul, mul_zero]
        · intro hn
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) hn
      rw [map_add, coeff_mul, coeff_mul, hR, hLs, (X_pow_dvd_iff.1 hrho) i (by omega)] at h1
      have hne : ((i:ℚ) + 1) ≠ 0 := by positivity
      rw [add_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_right hne

def ee (N K : ℕ) (j : ℕ) : Pq :=
  C (((-(K:ℚ)) ^ j) / (j.factorial : ℚ)) * L N ^ j

def EE (N K : ℕ) : Pq := ∑ j ∈ range (N + 1), ee N K j

lemma nextD (N K i : ℕ) : D ℚ (ee N K (i + 1))
    = C (-(K:ℚ)) * ee N K i * D ℚ (L N) := by
  unfold ee
  rw [leib, derivative_C, D_pow]
  simp only [smul_eq_mul, mul_zero, add_zero]
  have hc : C (((-(K:ℚ)) ^ (i + 1)) / ((i + 1).factorial : ℚ)) * ((i + 1 : ℕ) : Pq)
      = C (-(K:ℚ)) * C (((-(K:ℚ)) ^ i) / (i.factorial : ℚ)) := by
    rw [← map_natCast (C (R := ℚ)) (i + 1), ← map_mul, ← map_mul]
    congr 1
    rw [facS]
    have hne : (i.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  linear_combination (L N ^ i * D ℚ (L N)) * hc

lemma D_EE (N K : ℕ) : D ℚ (EE N K)
    = C (-(K:ℚ)) * (EE N K - ee N K N) * D ℚ (L N) := by
  have h1 : EE N K - ee N K N = ∑ j ∈ range N, ee N K j := by
    unfold EE; rw [Finset.sum_range_succ]; ring
  rw [h1]
  unfold EE
  rw [Finset.sum_range_succ', map_add, map_sum]
  have h0 : D ℚ (ee N K 0) = 0 := by simp [ee]
  rw [h0, add_zero, Finset.mul_sum, Finset.sum_mul]
  apply sC rfl
  intro i _
  rw [nextD]

lemma gDp (K : ℕ) : g * D ℚ (g ^ K) = (K : Pq) * g ^ K * D ℚ g := by
  rcases K with _ | K
  · simp
  · rw [D_pow]; ring

lemma coeff0_EE (N K : ℕ) : cf 0 (EE N K) = 1 := by
  have hL0 : cst (L N) = 0 := X_dvd_iff.1 (dvdL N)
  unfold EE
  rw [map_sum, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [ee]
  · intro i _
    simp [ee, hL0]

lemma expL (N K : ℕ) :
    ∑ j ∈ range (N + 1), cf N (L N ^ j) / (j.factorial : ℚ) * (-(K:ℚ)) ^ j
    = cf N (g ^ K) := by
  have hCK : C (-(K:ℚ)) = -(K : Pq) := by simp
  have h0 : cf 0 (EE N K - g ^ K) = 0 := by
    rw [map_sub, coeff0_EE]; simp [g₀]
  have hd1 : X ^ N ∣ ee N K N := Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (dvdL N) N) _
  have hd2 : (X : Pq) ^ N ∣ u ^ N := pow_dvd_pow_of_dvd dvdu N
  have hrho : X ^ N ∣ ee N K N * (-(K : Pq) * D ℚ g)
      + u ^ N * (C (-(K:ℚ)) * (EE N K - ee N K N) * (-1) ^ N * D ℚ g) :=
    dvd_add (Dvd.dvd.mul_right hd1 _) (Dvd.dvd.mul_right hd2 _)
  have heq : g * D ℚ (EE N K - g ^ K) = ((K : Pq) * D ℚ g) * (EE N K - g ^ K)
      + (ee N K N * (-(K : Pq) * D ℚ g)
      + u ^ N * (C (-(K:ℚ)) * (EE N K - ee N K N) * (-1) ^ N * D ℚ g)) := by
    rw [map_sub, mul_sub, D_EE, gDp]
    linear_combination (C (-(K:ℚ)) * (EE N K - ee N K N)) * gDL N
      + (-(EE N K - ee N K N) * D ℚ g) * hCK
  have hT := ode_uniq _ _ _ N h0 heq hrho N le_rfl
  rw [map_sub, sub_eq_zero] at hT
  rw [← hT]
  unfold EE ee
  rw [map_sum]
  apply sC rfl
  intro j _
  rw [cMul]; ring

def Z2 : Subring ℚ where
  carrier := {q | Odd q.den}
  mul_mem' a b := (a.mul b).of_dvd_nat (Rat.mul_den_dvd _ _)
  add_mem' a b := (a.mul b).of_dvd_nat (Rat.add_den_dvd _ _)
  one_mem' := odd_one
  zero_mem' := odd_one
  neg_mem' := by simp

lemma zOdd {p : ℚ} (n : ℕ) (hn : Odd n) (h : p * n ∈ Z2) : p ∈ Z2 := by
  rw [← mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 hn.pos.ne') p]
  exact Z2.mul_mem h (show Odd (n:ℚ)⁻¹.den by simpa [hn.pos.ne'])

def y : Pq := D ℚ g * g⁻¹ + D ℚ g * g⁻¹

lemma gy : g * y = D ℚ g + D ℚ g := by
  unfold y
  have hmul : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by rw [g₀]; exact one_ne_zero)
  linear_combination (2 * D ℚ g) * hmul

lemma riccati : y * 3 + X * D ℚ y * 2 = 1 - X * (y * y) := by
  have h := congrArg (D ℚ) gy
  simp only [leib, smul_eq_mul, map_add] at h
  have hg0 : g ≠ 0 := by
    intro h0
    have hc := g₀
    rw [h0] at hc
    simp at hc
  apply mul_left_cancel₀ hg0
  linear_combination (2 * X) * h + (X * y + 3) * gy + ode

lemma y₀ : cf 0 y * 3 = 1 := by
  have h := congrArg (cf 0) riccati
  rw [c 3, c 2, map_add, mulC, mulC, theta, map_sub, coeff_one, if_pos rfl,
    coeff_zero_X_mul] at h
  push_cast at h
  linear_combination h

lemma cfY (k : ℕ) : cf (k + 1) y * ((2 * k + 5 : ℕ) : ℚ)
    = -(∑ p ∈ antiD k, cf p.1 y * cf p.2 y) := by
  have h := congrArg (cf (k + 1)) riccati
  rw [c 3, c 2, map_add, mulC, mulC, theta, map_sub, coeff_one,
    if_neg (Nat.succ_ne_zero k), cXM, coeff_mul] at h
  push_cast at h ⊢
  linear_combination h

lemma y_Z2 (k : ℕ) : cf k y ∈ Z2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact zOdd 3 (by decide) (by push_cast; rw [y₀]; exact one_mem _)
    · apply zOdd (2 * k + 5) ⟨k + 2, by ring⟩
      rw [cfY]
      refine neg_mem (sum_mem λ p hp ↦ ?_)
      have := inAD.1 hp
      exact mul_mem (ih p.1 (by omega)) (ih p.2 (by omega))

lemma cfDL (N i : ℕ) (hi : i < N) :
    cf (i + 1) (L N) * ((i:ℚ) + 1) * 2 = -cf i y := by
  have h1 := gDL N
  have hinv : g⁻¹ * g = 1 := PowerSeries.inv_mul_cancel g (by rw [g₀]; exact one_ne_zero)
  have h2 : D ℚ (L N) * 2 + y
      = u ^ N * (g⁻¹ * 2 * (-1) ^ N * D ℚ g) := by
    linear_combination (2 * g⁻¹) * h1 + g⁻¹ * gy
      - (2 * D ℚ (L N) + y) * hinv
  have hdvd : X ^ N ∣ u ^ N * (g⁻¹ * 2 * (-1) ^ N * D ℚ g) :=
    Dvd.dvd.mul_right (pow_dvd_pow_of_dvd dvdu N) _
  have h3 := congrArg (cf i) h2
  rw [(X_pow_dvd_iff.1 hdvd) i hi, map_add, c 2, mulC, cDer] at h3
  linear_combination h3

lemma coeff_pow_diag (f : Pq) (hf : X ∣ f) (n : ℕ) :
    cf n (f ^ n) = (cf 1 f) ^ n := by
  obtain ⟨h, rfl⟩ := hf
  rw [mul_pow, show cf 1 (X * h) = cf 0 h from cXM 0 h]
  have h1 := coeff_X_pow_mul (h ^ n) n 0
  rw [zero_add] at h1
  rw [h1, cZero, cZero, map_pow]

lemma top_coeff (N : ℕ) : cf N (L N ^ N) = (-1/6 : ℚ) ^ N := by
  rcases N with _ | N
  · simp
  · rw [coeff_pow_diag _ (dvdL _)]
    congr 1
    have h := cfDL (N + 1) 0 (by omega)
    have h0 := y₀
    push_cast at h
    linear_combination h / 2 - h0 / 6

lemma hurwitz (N : ℕ) : ∀ j k : ℕ, k ≤ N →
    (k.factorial : ℚ) * cf k ((C (2:ℚ) * L N) ^ j)
      / (j.factorial : ℚ) ∈ Z2 := by
  intro j
  induction j with
  | zero =>
    intro k _
    rw [pow_zero, coeff_one]
    split_ifs <;> simp [*]
  | succ j ih =>
    intro k hk
    rcases k with _ | k
    · have h0 : cf 0 ((C (2:ℚ) * L N) ^ (j + 1)) = 0 := by
        have hL0 : cst (L N) = 0 := X_dvd_iff.1 (dvdL N)
        simp [hL0]
      simp [h0]
    · have hDA : ∀ b, b < N → cf b (D ℚ (C (2:ℚ) * L N))
          = -cf b y := by
        intro b hb
        rw [leib, derivative_C]
        simp only [smul_eq_mul, mul_zero, add_zero]
        rw [cMul, cDer]
        have h := cfDL N b hb
        linear_combination h
      generalize (C (2:ℚ) * L N) = A at ih hDA ⊢
      have hD : cf k (D ℚ (A ^ (j + 1))) = cf (k + 1) (A ^ (j + 1)) * ((k:ℚ) + 1) :=
        cDer _ _
      rw [D_pow, mul_assoc, cNat, coeff_mul] at hD
      have hsum : ∑ p ∈ antiD k, ((k.choose p.2 : ℕ) : ℚ)
            * ((p.1.factorial : ℚ) * cf p.1 (A ^ j) / (j.factorial : ℚ))
            * ((p.2.factorial : ℚ) * cf p.2 (D ℚ A))
          = (k.factorial : ℚ) / (j.factorial : ℚ)
            * ∑ p ∈ antiD k, cf p.1 (A ^ j) * cf p.2 (D ℚ A) := by
        rw [Finset.mul_sum]
        apply sC rfl
        intro p hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        have hch : ((k.choose p.2 : ℕ) : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ)
            = (k.factorial : ℚ) := by
          rw [← hp']
          exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
        rw [← hch]; ring
      have hkne : ((k:ℚ) + 1) ≠ 0 := by positivity
      have hjne : (j.factorial : ℚ) ≠ 0 := by positivity
      have hc : cf (k + 1) (A ^ (j + 1))
          = ((j + 1 : ℕ) : ℚ) * (∑ p ∈ antiD k, cf p.1 (A ^ j) * cf p.2 (D ℚ A))
            / ((k:ℚ) + 1) := by
        rw [eq_div_iff hkne]
        linear_combination (-1 : ℚ) * hD
      have key : (((k + 1).factorial : ℚ)) * cf (k + 1) (A ^ (j + 1))
            / ((j + 1).factorial : ℚ)
          = ∑ p ∈ antiD k, ((k.choose p.2 : ℕ) : ℚ)
            * ((p.1.factorial : ℚ) * cf p.1 (A ^ j) / (j.factorial : ℚ))
            * ((p.2.factorial : ℚ) * cf p.2 (D ℚ A)) := by
        rw [hsum, hc, facS, facS]
        push_cast
        field_simp
      rw [key]
      refine sum_mem λ p hp ↦ ?_
      have := inAD.1 hp
      rw [hDA p.2 (by omega)]
      exact mul_mem (mul_mem (natCast_mem _ _) (ih p.1 (by omega))) (mul_mem (natCast_mem _ _) (neg_mem (y_Z2 _)))

end PS

noncomputable def cc (N j : ℕ) : ℚ :=
  PowerSeries.coeff N (L N ^ j) / (j.factorial : ℚ)

lemma c_Z2 (N j : ℕ) : (2:ℚ) ^ j * (N.factorial : ℚ) * cc N j ∈ Z2 := by
  have h := hurwitz N j N le_rfl
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul] at h
  convert h using 1
  unfold cc
  ring

lemma den_iff {M : ℕ} (hM : M ≠ 0) (q : ℚ) : q.den ∣ M ↔ ∃ z : ℤ, (M:ℚ) * q = z := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨q.num * s, by push_cast; linear_combination (s:ℚ) * q.mul_den_eq_num⟩
  · rintro ⟨z, e⟩
    rw [show q = Rat.divInt z M by rw [Rat.divInt_eq_div, ← e]; field_simp; simp]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z M)

lemma int_of_Z2 (r : ℚ) (N : ℕ) (h2 : r ∈ Z2) (z : ℤ) (hz : r * (2:ℚ) ^ N = z) :
    ∃ w : ℤ, r = w :=
  ⟨r.num, ((Rat.den_eq_one_iff r).mp (((Nat.coprime_two_right.mpr h2).pow_right N).eq_one_of_dvd
    ((den_iff (by simp) r).2 ⟨z, by push_cast; linarith⟩))).symm⟩

section Poly

open Polynomial
open _root_.Int renaming castRingHom → zC
open Finset renaming range → rg
open Polynomial renaming coeff_C_mul → pCM

noncomputable def RZ (N : ℕ) : ℤ[X] :=
  ∏ i ∈ rg N, ((C (2:ℤ) * X + C (2 * (i:ℤ) + 1)) * (X + C ((i:ℤ) + 1)))

noncomputable def S2 (N : ℕ) : ℚ[X] :=
  ∑ j ∈ rg (N + 1), monomial j (cc N j * (-2 : ℚ) ^ j)

lemma primR (N : ℕ) : (RZ N).IsPrimitive := by
  induction N with
  | zero => unfold RZ; rw [Finset.prod_range_zero]; exact isPrimitive_one
  | succ N ih =>
    unfold RZ at ih ⊢
    rw [Finset.prod_range_succ]
    refine ih.mul (IsPrimitive.mul ?_ (monic_X_add_C _).isPrimitive)
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    rw [C_dvd_iff_dvd_coeff] at hr
    have h1 : r ∣ 2 := by simpa [coeff_add,pCM,coeff_C,Polynomial.coeff_one] using hr 1
    have h0 : r ∣ 2 * (N:ℤ) + 1 := by simpa [coeff_add,pCM,coeff_C] using hr 0
    apply isUnit_of_dvd_one
    have d := dvd_sub h0 (Dvd.dvd.mul_left h1 (N:ℤ))
    rwa [show 2 * (N:ℤ) + 1 - N * 2 = 1 by ring] at d

lemma evalR (N : ℕ) (k : ℚ) :
    eval k ((RZ N).map (zC ℚ)) = ∏ i ∈ rg N, t k i := by
  unfold RZ
  rw [Polynomial.map_prod, eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [t]
  try ring

lemma degR (N : ℕ) : ((RZ N).map (zC ℚ)).natDegree ≤ 2 * N := by
  refine natDegree_map_le.trans ?_
  unfold RZ
  refine (natDegree_prod_le _ _).trans ?_
  have h : ∀ i ∈ rg N,
      ((C (2:ℤ) * X + C (2 * (i:ℤ) + 1)) * (X + C ((i:ℤ) + 1))).natDegree ≤ 2 := by
    intro i _
    compute_degree
  refine (Finset.sum_le_sum h).trans ?_
  simp [mul_comm]

lemma degS (N : ℕ) : (S2 N).natDegree ≤ N := by
  unfold S2
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact (natDegree_monomial_le _).trans (by omega)

noncomputable def FF (N : ℕ) : ℚ[X] :=
  C ((1/2 : ℚ) ^ N) * (RZ N).map (zC ℚ) * S2 N

lemma degF (N : ℕ) : (FF N).natDegree ≤ 3 * N := by
  unfold FF
  refine natDegree_mul_le.trans ?_
  have h1 := (natDegree_C_mul_le ((1/2:ℚ) ^ N) ((RZ N).map (zC ℚ))).trans (degR N)
  have h2 := degS N
  omega

lemma qpoly (N : ℕ) : Qpoly N = FF N := by
  symm
  unfold Qpoly
  apply Lagrange.eq_interpolate_of_eval_eq
  · exact Nat.cast_injective.injOn
  · rw [Finset.card_range]
    exact (degree_le_of_natDegree_le (degF N)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self (3 * N))
  · intro k _
    unfold FF
    rw [eval_mul, eval_mul, eval_C, evalR, q_formula]
    congr 1
    rw [← expL N (2 * k)]
    unfold S2
    rw [eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    rw [eval_monomial]
    unfold cc
    push_cast
    ring

lemma sCF (N j : ℕ) (hj : j ≤ N) : (S2 N).coeff j = cc N j * (-2 : ℚ) ^ j := by
  unfold S2
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' (rg (N + 1)) j, if_pos (Finset.mem_range.mpr (by omega))]

lemma bwd (N M : ℕ)
    (h : ∀ k, ∃ z : ℤ, (M:ℚ) * (Qpoly N).coeff k = z) :
    ∀ j, j ≤ N → ∃ z : ℤ, (M:ℚ) * cc N j = z := by
  have hl : C (M:ℚ) * Qpoly N ∈ lifts (zC ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    have ⟨z, hz⟩ := h k
    exact ⟨z, by rw [pCM, hz]; simp⟩
  have ⟨Qi, hQi⟩ := (mem_lifts _).mp hl
  have hdvd : RZ N ∣ Qi := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (primR N), hQi, qpoly]
    exact ⟨C (M:ℚ) * C ((1/2 : ℚ) ^ N) * S2 N, by unfold FF; ring⟩
  have ⟨W, hW⟩ := hdvd
  have hmap : (RZ N).map (zC ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr (primR N).ne_zero
  have hT : C (M:ℚ) * C ((1/2 : ℚ) ^ N) * S2 N = W.map (zC ℚ) := by
    apply mul_left_cancel₀ hmap
    rw [← Polynomial.map_mul, ← hW, hQi, qpoly]
    unfold FF
    ring
  intro j hj
  have hc := congrArg (λ p ↦ p.coeff j) hT
  simp only [mul_assoc, pCM, sCF N j hj, coeff_map, eq_intCast] at hc
  refine ⟨W.coeff j * (-1) ^ j * 2 ^ (N - j), ?_⟩
  push_cast
  rw [← hc]
  have e : (-2 : ℚ) ^ j * (-1) ^ j * 2 ^ (N-j) = 2 ^ N := by
    rw [← mul_pow, show (-2:ℚ)*(-1)=2 by norm_num, ← pow_add, Nat.add_sub_of_le hj]
  rw [one_div, inv_pow]
  field_simp
  grind only

lemma fwd (N M : ℕ) (h : ∀ j, j ≤ N → ∃ z : ℤ, (M:ℚ) * cc N j = z) :
    ∀ k, ∃ z : ℤ, (M:ℚ) * (Qpoly N).coeff k = z := by
  have hr : ∀ j, j ≤ N → ∃ w : ℤ, (M:ℚ) * (1/2 : ℚ) ^ N * (cc N j * (-2 : ℚ) ^ j) = w := by
    intro j hj
    have ⟨zN, hzN⟩ := h N le_rfl
    have ⟨zj, hzj⟩ := h j hj
    have hM : (M:ℚ) = zN * (-6 : ℚ) ^ N * N.factorial := by
      rw [← hzN, cc, top_coeff, show (-1/6:ℚ) = (-6:ℚ)⁻¹ by norm_num, inv_pow]
      field_simp
    have e1 : (-6 : ℚ) ^ N * (1/2 : ℚ) ^ N = (-3) ^ N := by rw [← mul_pow]; norm_num
    have e2 : (-2 : ℚ) ^ j = (-1) ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    have hr1 : (M:ℚ) * (1/2 : ℚ) ^ N * (cc N j * (-2 : ℚ) ^ j)
        = ((zN * (-3) ^ N * (-1) ^ j : ℤ) : ℚ) * ((2:ℚ) ^ j * (N.factorial : ℚ) * cc N j) := by
      push_cast
      rw [hM]
      rw [e2, ← e1]
      ring
    have hZ : (M:ℚ) * (1/2 : ℚ) ^ N * (cc N j * (-2 : ℚ) ^ j) ∈ Z2 := by
      rw [hr1]; exact mul_mem (intCast_mem _ _) (c_Z2 N j)
    refine int_of_Z2 _ N hZ (zj * (-2) ^ j) ?_
    push_cast
    rw [← hzj, one_div, inv_pow]
    field_simp
  choose! w hw using hr
  intro k
  refine ⟨(RZ N * ∑ j ∈ rg (N + 1), monomial j (w j)).coeff k, ?_⟩
  rw [← pCM, qpoly]
  have hs : C (M:ℚ) * C ((1/2 : ℚ) ^ N) * S2 N
      = ∑ j ∈ rg (N + 1), (monomial j (w j)).map (zC ℚ) := by
    unfold S2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [map_monomial, ← C_mul, C_mul_monomial, eq_intCast, ← hw j (by omega)]
  have hF : C (M:ℚ) * FF N
      = (RZ N * ∑ j ∈ rg (N + 1), monomial j (w j)).map (zC ℚ) := by
    rw [Polynomial.map_mul, Polynomial.map_sum, ← hs]
    unfold FF
    ring
  rw [hF, coeff_map, eq_intCast]

end Poly

end A262179

theorem OMA.solution : type_of% @OMA.S_oeis_a262179.main := by
  rintro (_ | N) hn
  · simp at hn
  refine Nat.dvd_right_iff_eq.1 λ M ↦ ?_
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  simp only [a, A202367, Finset.lcm_dvd_iff, A262179.den_iff hM, Finset.mem_range, Nat.add_sub_cancel]
  refine ⟨λ h k _ ↦ A262179.fwd N M (λ j hj ↦ h j (by omega)) k, λ h j hj ↦ A262179.bwd N M (λ k ↦ ?_) j (by omega)⟩
  by_cases hk : k < 3 * N + 1
  · exact h k hk
  · have := A262179.degF N
    rw [← A262179.qpoly] at this
    exact ⟨0, by simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Qpoly N).natDegree < k)]⟩
