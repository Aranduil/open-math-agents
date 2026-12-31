import OMAStatements.S_oeis_a245926

/-! Bala's sum is the diagonal coefficient of F = (1+X)^2 (1-X^3)/(1-X)^3.
A single differentiated product supplies the binomial identity. The
logarithmic derivative of F has coefficients constant under scaling by p.
On subtracting the p-expanded logarithm only unit indices remain, so the
linear term vanishes on the diagonal and higher terms carry p^(2r).

The diagonal description follows the previous proof (LtsDwork, A333579 and
A370159). The elementary divisibility lemmas are adapted from A333481. -/

namespace A245926
open Finset PowerSeries

private noncomputable def Z : ℤ⟦X⟧ := mk 1
private noncomputable def H (n k : ℕ) : ℤ⟦X⟧ := (1+X)^(2*n)*Z^(2*k)
private noncomputable def F : ℤ⟦X⟧ := (1+X)^2*Z^2*((1+X)^2-X)
private lemma z : Z*(1-X) = 1 := mk_one_mul_one_sub_eq_one ℤ

private lemma dz : d⁄dX ℤ Z = Z^2 := by
  have h := congrArg (d⁄dX ℤ) z
  simp [Derivation.leibniz] at h
  linear_combination Z*h - d⁄dX ℤ Z*z

/-- Differentiate (1+X)/(1-X) times H. The terms involving Z H
cancel on taking the coefficient of X^(n-k-1). -/
private lemma step (n k d : ℕ) (hd : n=k+d+1) :
    2*(2*(k:ℤ)+1)*coeff d (H n (k+1)) = (d+1:ℤ)*coeff (d+1) (H n k) := by
  have e : d⁄dX ℤ (H n k + 2 • (X*(Z*H n k))) =
      (2*(d+1)) • (Z*H n k) + (2*(2*k+1)) • H n (k+1) := by
    have a : H n k + 2 • (X*(Z*H n k)) = (1+X)^(2*n+1)*Z^(2*k+1) := by
      rw [pow_succ, pow_succ Z, nsmul_eq_mul]
      unfold H
      linear_combination -((1+X)^(2*n)*Z^(2*k))*z
    rw [a,Derivation.leibniz,derivative_pow,derivative_pow,dz,
      Nat.add_sub_cancel,Nat.add_sub_cancel]
    simp only [map_add, Derivation.map_one_eq_zero, derivative_X, smul_eq_mul, nsmul_eq_mul,
      H, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, zero_add, mul_one,
      mul_add 2 k 1, pow_add]
    rw [show (n:ℤ⟦X⟧) = k+d+1 by simp [hd]]
    linear_combination -((2*k+1)*(1+X)^(2*n)*Z^(2*k+1))*z
  have t := congrArg (coeff d) e
  rw [coeff_derivative, map_add, map_nsmul, coeff_succ_X_mul, map_add, map_nsmul, map_nsmul] at t
  simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at t
  linear_combination -t

private lemma diag (n k : ℕ) (hk : k ≤ n) :
    (Nat.centralBinom k : ℤ)*coeff (n-k) (H n k) =
      (n.choose k:ℤ)*Nat.centralBinom n := by
  induction k with
  | zero =>
    have e : coeff n ((1+X : ℤ⟦X⟧)^(2*n)) = (2*n).choose n := by
      rw [← binomialSeries_nat (R:=ℤ), binomialSeries_coeff, Ring.choose_natCast]; simp
    simp [H, e, Nat.centralBinom]
  | succ k ih =>
    obtain ⟨d,hd⟩ : ∃ d, n=k+d+1 := ⟨n-k-1,by omega⟩
    have a := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ k)
    have b := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n k)
    have c := step n k d hd
    have i := ih (by omega)
    rw [show n-k = d+1 by omega] at i b
    rw [show n-(k+1) = d by omega]
    push_cast at a b
    apply mul_left_cancel₀ k.cast_add_one_ne_zero
    linear_combination coeff d (H n (k+1))*a + (Nat.centralBinom k:ℤ)*c +
      (d+1)*i - (Nat.centralBinom n:ℤ)*b

private lemma coeff_F (n : ℕ) : ∀ k ≤ n,
    (Nat.centralBinom n:ℤ)*coeff n
      (((1+X)^2*Z^2)^n * (((1+X)^2)^k * (-X)^(n-k) * (n.choose k:ℤ⟦X⟧))) =
    (-1:ℤ)^(n+k) * n.choose k * (n+k).choose k * Nat.centralBinom (n+k) := by
  intro k hk
  have a : (-1:ℤ)^(n-k) = (-1)^(n+k) := by
    conv_rhs => rw [show n+k = n-k+2*k by omega, pow_add, pow_mul]; norm_num
  have b : ((1+X)^2*Z^2)^n * (((1+X)^2)^k * (-X)^(n-k) * (n.choose k:ℤ⟦X⟧)) =
      C ((-1:ℤ)^(n+k)*n.choose k) * (X^(n-k)*H (n+k) n) := by
    rw [← a, map_mul, map_pow, map_neg,map_one,map_natCast, neg_pow]
    unfold H
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_add, pow_add]
    ring
  have u := diag (n+k) n (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at u
  rw [b, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), show n-(n-k) = k by omega]
  linear_combination (-1:ℤ)^(n+k)*n.choose k*u

open PowerSeries
open scoped BigOperators

/-! ### Part 1: Elementary `p`-adic divisibility on `ℚ` -/

/-- `pDiv p k q` means `q = p^k * a / b` for some `a : ℤ`, `b : ℕ` with `b ≠ 0` and `¬ (p ∣ b)`. -/
private def pDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), b ≠ 0 ∧ ¬ (p ∣ b) ∧ q = (p : ℚ) ^ k * (a : ℚ) / (b : ℚ)

private lemma pDiv_zero (p k : ℕ) (hp : p.Prime) : pDiv p k 0 := by
  refine ⟨0, 1, one_ne_zero, ?_, by simp⟩
  exact mt Nat.dvd_one.mp hp.ne_one

private lemma pDiv_of_int (p : ℕ) (hp : p.Prime) (z : ℤ) : pDiv p 0 (z : ℚ) := by
  refine ⟨z, 1, one_ne_zero, ?_, by simp⟩
  exact mt Nat.dvd_one.mp hp.ne_one

private lemma pDiv_mono {p k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {q : ℚ} (hq : pDiv p k₂ q) :
    pDiv p k₁ q := by
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb0, hpb, ?_⟩
  push_cast
  have hpow : (p : ℚ) ^ k₂ = (p : ℚ) ^ k₁ * (p : ℚ) ^ (k₂ - k₁) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow]
  ring

private lemma pDiv_add {p k : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : pDiv p k q₁) (h₂ : pDiv p k q₂) : pDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨a₁ * (b₂ : ℤ) + a₂ * (b₁ : ℤ), b₁ * b₂, mul_ne_zero hb₁ hb₂,
    fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂, ?_⟩
  have h1 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₁
  have h2 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb₂
  push_cast
  field_simp

private lemma pDiv_sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (g : ι → ℚ)
    (hg : ∀ i ∈ s, pDiv p k (g i)) : pDiv p k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using pDiv_zero p k hp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact pDiv_add hp (hg x (Finset.mem_insert_self x s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma pDiv_mul {p k₁ k₂ : ℕ} (hp : p.Prime) {q₁ q₂ : ℚ}
    (h₁ : pDiv p k₁ q₁) (h₂ : pDiv p k₂ q₂) : pDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, hpb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, hpb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂,
    fun h => (hp.dvd_mul.mp h).elim hpb₁ hpb₂, ?_⟩
  push_cast
  rw [pow_add]
  ring

private lemma pDiv_pow {p k : ℕ} (hp : p.Prime) {q : ℚ} (hq : pDiv p k q) :
    ∀ j : ℕ, pDiv p (j * k) (q ^ j) := by
  intro j
  induction j with
  | zero =>
    simpa using pDiv_of_int p hp 1
  | succ j ih =>
    rw [pow_succ, Nat.succ_mul]
    exact pDiv_mul hp ih hq

private lemma pDiv_int_dvd {p k : ℕ} (hp : p.Prime) (z : ℤ) (hz : pDiv p k (z : ℚ)) :
    (p : ℤ) ^ k ∣ z := by
  rcases hz with ⟨a, b, hb0, hpb, heq⟩
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hq : (z : ℚ) * (b : ℚ) = (p : ℚ) ^ k * (a : ℚ) := by
    rw [heq]; field_simp
  have hz_eq : z * (b : ℤ) = (p : ℤ) ^ k * a := by exact_mod_cast hq
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have hc : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
    have hc' : Nat.Coprime (p ^ k) b := hc.pow_left k
    exact_mod_cast hc'.isCoprime
  have hdvd : (p : ℤ) ^ k ∣ z * (b : ℤ) := ⟨a, hz_eq⟩
  exact hcop.dvd_of_dvd_mul_right hdvd

private lemma pDiv_div_nat {p k n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {q : ℚ}
    (hq : pDiv p k q) (hv : padicValNat p n ≤ k) :
    pDiv p (k - padicValNat p n) (q / (n : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p n
  have hs_dvd : p ^ s ∣ n := pow_padicValNat_dvd
  rcases hs_dvd with ⟨u, hu⟩
  have hu0 : u ≠ 0 := by
    intro h; rw [h, mul_zero] at hu; exact hn hu
  have hpu : ¬ (p ∣ u) := by
    intro hdiv
    rcases hdiv with ⟨w, rfl⟩
    have hdvd1 : p ^ (s + 1) ∣ n := ⟨w, by rw [hu, pow_succ]; ring⟩
    have hle : s + 1 ≤ padicValNat p n :=
      (padicValNat_dvd_iff_le hn).mp hdvd1
    omega
  rcases hq with ⟨a, b, hb0, hpb, rfl⟩
  refine ⟨a, b * u, mul_ne_zero hb0 hu0,
    fun h => (hp.dvd_mul.mp h).elim hpb hpu, ?_⟩
  have hpow : (p : ℚ) ^ k = (p : ℚ) ^ (k - s) * (p : ℚ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  have hnq : (n : ℚ) = (p : ℚ) ^ s * (u : ℚ) := by exact_mod_cast hu
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hb0q : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hu0q : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  rw [hpow, hnq]
  push_cast
  field_simp

private lemma pDiv_pow_div_factorial {p r j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hj : 2 ≤ j) (m : ℕ) :
    pDiv p (2 * r) (((m : ℚ) * (p : ℚ) ^ r) ^ j / (j.factorial : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : 4 * padicValNat p j.factorial < j :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 4 ≤ p-1 by omega))
      (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega))
  have hval : padicValNat p j.factorial ≤ j * r - 2 * r := by
    rw [← Nat.sub_mul]
    exact le_trans (show padicValNat p j.factorial ≤ j-2 by omega)
      (Nat.le_mul_of_pos_right _ hr)
  have hnum : pDiv p (j * r) (((m : ℚ) * (p : ℚ) ^ r) ^ j) := by
    have hbase : pDiv p r ((m : ℚ) * (p : ℚ) ^ r) := by
      refine ⟨m, 1, one_ne_zero, mt Nat.dvd_one.mp hp.ne_one, ?_⟩
      simp [mul_comm]
    exact pDiv_pow hp hbase j
  have h3j : 2 * r ≤ j * r := Nat.mul_le_mul_right r hj
  have hdiv := pDiv_div_nat hp (Nat.factorial_ne_zero j) hnum (by omega)
  exact pDiv_mono (by omega) hdiv


private noncomputable def th {R : Type} [CommRing R] (f : R⟦X⟧) := X*d⁄dX R f

private lemma ct {R : Type} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    coeff n (th f) = n * coeff n f := by
  cases n <;> simp [th, coeff_derivative, mul_comm]

private lemma th_exp {R : Type} [CommRing R] (p : ℕ) (h : p ≠ 0) (f : R⟦X⟧) :
    th (expand p h f) = p • expand p h (th f) := by
  ext n
  rw [ct, map_nsmul, coeff_expand, coeff_expand]
  split_ifs with e
  · obtain ⟨m,rfl⟩ := e
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h), ct, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  · simp

private lemma unique_eq (F G V : ℚ⟦X⟧)
    (hF : th F = F * V) (hG : th G = G * V)
    (h0 : constantCoeff F = constantCoeff G) (hV : coeff 0 V = 0) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n; simpa using h0
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr h)
    rw [← ct, ← ct, hF, hG, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases l : x.1 < n
    · rw [ih _ l]
    · rw [show x.2 = 0 by omega, hV, mul_zero, mul_zero]


private noncomputable def G := PowerSeries.map (Int.castRingHom ℚ) F
private noncomputable def A := mk fun i =>
  if i=0 then (0:ℚ) else if 2 ∣ i then -1 else 1
private noncomputable def B := mk fun i => if 3 ∣ i then (0:ℚ) else 1
private noncomputable def L := 2 • A + 3 • B
private noncomputable def psi (p : ℕ) := mk fun i =>
  if p ∣ i then (0:ℚ) else coeff i L/i

private lemma scaled {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (i : ℕ) :
    coeff (p*i) L = coeff i L := by
  have h (k : ℕ) (hk : k = 2 ∨ k = 3) : k ∣ p*i ↔ k ∣ i :=
    ⟨(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by omega : 0 < k) (by omega))).symm.dvd_of_dvd_mul_left, fun t => dvd_mul_of_dvd_right t _⟩
  simp [L,A,B, -nsmul_eq_mul,h 2 (.inl rfl), h 3 (.inr rfl),hp.ne_zero]

private lemma th_psi {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    th (psi p) = L - expand p hp.ne_zero L := by
  ext i
  rw [ct, map_sub, coeff_expand, psi, coeff_mk]
  by_cases h : p ∣ i
  · obtain ⟨k,rfl⟩ := h
    rw [scaled hp h5]
    simp [Nat.mul_div_cancel_left _ hp.pos]
  · have hi : i ≠ 0 := by rintro rfl; simp at h
    simp [h]
    field_simp

private lemma th_G (n : ℕ) : th (G^n) = G^n * (n • L) := by
  have a : (1+X)*A = X := by
    ext i
    rw [add_mul, one_mul, map_add, coeff_X]
    cases i with
    | zero => simp [A]
    | succ i =>
      rw [coeff_succ_X_mul, A, coeff_mk, coeff_mk]
      split_ifs <;> norm_num <;> omega
  have b : (1-X^3)*B = X+X^2 := by
    ext i
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', map_add, coeff_X, coeff_X_pow]
    simp only [B, coeff_mk]
    split_ifs <;> norm_num <;> omega
  let V : ℚ⟦X⟧ := mk 1
  have h : V*(1-X)=1 := mk_one_mul_one_sub_eq_one ℚ
  have d : d⁄dX ℚ V = V^2 := by
    have r := congrArg (d⁄dX ℚ) h
    simp [Derivation.leibniz] at r
    linear_combination V*r - d⁄dX ℚ V*h
  have m : G = (1+X)^2*V^3*(1-X^3) := by
    have u : PowerSeries.map (Int.castRingHom ℚ) Z = V := by ext j; simp [Z,V]
    simp only [G,F,map_mul,map_sub,map_add,map_one,map_X,map_pow,u]
    linear_combination -((1+X)^2*V^2*(1+X+X^2))*h
  have e : th G = G*L := by
    rw [th,m,L]
    simp only [map_sub,map_add,Derivation.map_one_eq_zero,Derivation.leibniz,
      derivative_pow, derivative_X, zero_add, zero_sub, d, Nat.reduceSub,
      Nat.cast_ofNat, smul_eq_mul, nsmul_eq_mul, mul_one, pow_one]
    linear_combination -2*(1+X)*V^3*(1-X^3)*a - 3*(1+X)^2*V^3*b +
      3*(1+X)^2*V^3*X*(1+X+X^2)*h
  induction n with
  | zero => simp [th]
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    simp only [th,Derivation.leibniz,smul_eq_mul] at ih e ⊢
    linear_combination G*ih+G^n*e

private lemma valid (p n : ℕ) : HasSubst (n • psi p) :=
  HasSubst.of_constantCoeff_zero (by
    change constantCoeff (n • psi p) = 0
    simp [psi, -nsmul_eq_mul])

/-- Integrating the terms not indexed by multiples of p gives exactly
the correction between two consecutive powers. -/
private lemma split_pow {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (n : ℕ) :
    G^(p*n) = expand p hp.ne_zero (G^n) * (exp ℚ).subst ((p*n) • psi p) := by
  let E := (exp ℚ).subst ((p*n) • psi p)
  let H := expand p hp.ne_zero (G^n)
  let J := expand p hp.ne_zero L
  have d : th E = E * ((p*n) • (L - J)) := by
    rw [show L - J = th (psi p) from (th_psi hp h5).symm]
    unfold E th
    rw [derivative_subst (valid p _), derivative_exp, map_nsmul]
    simp only [nsmul_eq_mul]; ring
  have b : th H = H * ((p*n) • J) := by
    unfold H J
    rw [th_exp, th_G, map_mul, map_nsmul]
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  refine unique_eq _ (H*E) _ (th_G _) ?_ ?_ (by simp [L, A, B, -nsmul_eq_mul])
  · simp only [th, Derivation.leibniz, smul_eq_mul, nsmul_eq_mul] at d b ⊢
    linear_combination H*d+E*b
  · have h : constantCoeff E = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, show E = _ from rfl, coeff_subst' (valid p _)]
      rw [finsum_eq_single _ 0 (by
        intro i hi
        rw [coeff_zero_eq_constantCoeff_apply, map_pow]
        simp [psi, hi, -nsmul_eq_mul])]
      simp
    have a : constantCoeff G = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, G, coeff_map]
      simp [F,Z]
    simp only [h,H,map_mul,constantCoeff_expand,map_pow,a,one_pow,mul_one]

private lemma psi_int {p : ℕ} (hp : p.Prime) (k m : ℕ) :
    pDiv p 0 (coeff m (psi p ^ k)) := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · simpa using pDiv_of_int p hp 1
    · exact pDiv_zero _ _ hp
  | succ k ih =>
    rw [pow_succ, coeff_mul]
    apply pDiv_sum hp
    intro i _
    refine pDiv_mul (k₂:=0) hp (ih _) ?_
    rw [psi, coeff_mk]
    split_ifs with h
    · exact pDiv_zero _ _ hp
    · have a : ∃ x : ℤ, coeff i.2 L = (x:ℚ) := by
        refine ⟨2*(if i.2=0 then 0 else if 2 ∣ i.2 then -1 else 1) +
          3*(if 3 ∣ i.2 then 0 else 1), ?_⟩
        simp [L,A,B,-nsmul_eq_mul]
      obtain ⟨x,hx⟩ := a
      exact ⟨x,i.2,by rintro he; simp [he] at h,h,by simp [hx]⟩

private lemma exp_term {p m r M : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r)
    (hM : p ∣ M) (z : ℤ) :
    pDiv p (2*r) ((z:ℚ)*(coeff M ((exp ℚ).subst ((m*p^r) • psi p)) - coeff M 1)) := by
  classical
  have hs := valid p (m*p^r)
  let g (d : ℕ) := coeff d (exp ℚ) • coeff M (((m*p^r) • psi p)^d)
  have hf : (Function.support g).Finite := coeff_subst_finite' hs (exp ℚ) M
  let s := insert 0 hf.toFinset
  have h : Function.support g ⊆ ↑s := fun i hi =>
    mem_insert_of_mem (Set.Finite.mem_toFinset hf |>.mpr hi)
  have a : g 0 = coeff M 1 := by simp [g]
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset g h,
    ← add_sum_erase s g (mem_insert_self _ _), a, add_sub_cancel_left, Finset.mul_sum]
  refine pDiv_sum hp _ _ fun j hj => ?_
  have cj : g j = ((m:ℚ)*p^r)^j/j.factorial * coeff M (psi p ^ j) := by
    simp only [g, coeff_exp, Algebra.algebraMap_self_apply, smul_eq_mul, nsmul_eq_mul,
      ← map_natCast (C (R:=ℚ)), mul_pow (C _), ← map_pow, coeff_C_mul]
    push_cast
    ring
  rw [cj]
  have ne := (mem_erase.mp hj).1
  rcases show j = 1 ∨ 2 ≤ j by omega with rfl|e
  · simpa [psi,hM] using pDiv_zero p (2*r) hp
  · have u := pDiv_mul hp (pDiv_of_int p hp z)
      (pDiv_mul hp (pDiv_pow_div_factorial hp h5 hr e m) (psi_int hp j M))
    simpa only [Nat.add_zero,Nat.zero_add] using u

private lemma map_F : PowerSeries.map (Int.castRingHom ℚ) F = G := rfl

private lemma master (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (m s D : ℕ) :
    (p:ℤ)^(2*(s+1)) ∣
    coeff (D*(m*p^(s+1))) (F^(m*p^(s+1))) - coeff (D*(m*p^s)) (F^(m*p^s)) := by
  let n := m*p^s
  let K := m*p^(s+1)
  let H := expand p hp.ne_zero (F^n)
  let E : ℚ⟦X⟧ := (exp ℚ).subst (K • psi p)
  have kn : K = p*n := by unfold K n; ring
  let B := PowerSeries.map (Int.castRingHom ℚ) H
  have b : B = expand p hp.ne_zero (G^n) := by
    ext i
    simp only [B, H, coeff_map, coeff_expand, apply_ite, map_zero, ← map_F, ← map_pow]
    split_ifs <;> rfl
  have d : PowerSeries.map (Int.castRingHom ℚ) (F^K) = B*E := by
    rw [map_pow, map_F,b]
    unfold E
    rw [kn,split_pow hp h5]
  have small : coeff (D*K) H = coeff (D*(m*p^s)) (F^(m*p^s)) := by
    rw [show D*K = p*(D*n) by rw [kn]; ring]
    rw [show H = _ from rfl, coeff_expand, if_pos (dvd_mul_right p _), Nat.mul_div_cancel_left _ hp.pos]
  change (p:ℤ)^(2*(s+1)) ∣ coeff (D*K) (F^K) - _
  rw [← small]
  apply pDiv_int_dvd hp
  rw [Int.cast_sub]
  change pDiv p _ (Int.castRingHom ℚ (coeff (D*K) (F^K)) - Int.castRingHom ℚ (coeff (D*K) H))
  rw [← coeff_map, ← coeff_map, d]
  change pDiv p _ (coeff (D*K) (B*E) - coeff (D*K) B)
  rw [← map_sub, ← mul_sub_one, coeff_mul]
  apply pDiv_sum hp
  intro ij hij
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  rw [map_sub]
  by_cases hi : p ∣ ij.1
  · have hm : p ∣ ij.2 := (Nat.dvd_add_right hi).mp (by rw [hij,kn]; exact dvd_mul_of_dvd_right (dvd_mul_right p _) _)
    rw [show B = _ from rfl,coeff_map,eq_intCast]
    exact exp_term (m:=m) hp h5 (by omega) hm _
  · rw [b, coeff_expand, if_neg hi, zero_mul]
    exact pDiv_zero _ _ hp

private lemma a_eq (n : ℕ) : OMA.S_oeis_a245926.a n = coeff n (F^n) := by
  have h : (Nat.centralBinom n:ℤ)*coeff n (F^n) =
      ∑ k ∈ range (n+1), (-1:ℤ)^(n+k)*n.choose k*(n+k).choose k*(2*n+2*k).choose (n+k) := by
    rw [F, mul_pow, sub_eq_add_neg, add_pow ((1+X : ℤ⟦X⟧)^2) (-X) n, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [coeff_F n k (by simpa using hk), Nat.centralBinom, Nat.mul_add]
  have nz : (Nat.centralBinom n:ℤ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos n).ne'
  rw [OMA.S_oeis_a245926.a, ← h]
  exact Int.mul_ediv_cancel_left _ nz

end A245926
open A245926

theorem OMA.solution : type_of% @OMA.S_oeis_a245926.main := by
  rintro p hp h5 n (_|s) _ hk
  · omega
  rw [Nat.add_sub_cancel, a_eq, a_eq]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  simpa only [one_mul] using master p hp h5 n s 1
