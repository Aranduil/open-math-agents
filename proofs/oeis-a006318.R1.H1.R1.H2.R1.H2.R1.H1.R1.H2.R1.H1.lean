import OMAReductions.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset Polynomial OMA.S_oeis_a006318

namespace OeisA006318B

private def B : ℕ := 1073741824

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range 40).all (fun d => d < 2 || n ≤ d || n % d != 0)

private lemma isPrimeB_of_prime {n : ℕ} (hp : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun d _ => ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases hd2 : d < 2
  · left; left; exact hd2
  · by_cases hdn : n ≤ d
    · left; right; exact hdn
    · right
      intro hmod
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private def T (m k : ℕ) : ℕ := (m + k).choose (2 * k) * catalan k

private lemma term_mul_fac (n k : ℕ) (hk : k ≤ n) :
    T n k * ((n - k).factorial * k.factorial * (k + 1).factorial) = (n + k).factorial := by
  unfold T
  have hcat : (k + 1) * catalan k = (2 * k).choose k := by
    rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_div_cancel' (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.succ_dvd_centralBinom k)
  have h2k : catalan k * k.factorial * (k + 1).factorial = (2 * k).factorial := by
    have hcb := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega, ← hcat] at hcb
    have hfac : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    calc catalan k * k.factorial * (k + 1).factorial
        = (k + 1) * catalan k * k.factorial * k.factorial := by rw [hfac]; ring
      _ = (2 * k).factorial := hcb
  have hnk := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ n + k by omega)
  rw [show n + k - 2 * k = n - k by omega] at hnk
  calc (n + k).choose (2 * k) * catalan k * ((n - k).factorial * k.factorial * (k + 1).factorial)
      = (n + k).choose (2 * k) * (catalan k * k.factorial * (k + 1).factorial) * (n - k).factorial := by ring
    _ = (n + k).choose (2 * k) * (2 * k).factorial * (n - k).factorial := by rw [h2k]
    _ = (n + k).factorial := hnk

private lemma T_rec_step (m k : ℕ) (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m) :
    (m + 2) * T (m + 1) k + (m - 1) * T (m - 1) k =
      (2 * m + 1) * T m k + 2 * (2 * m + 1) * T m (k - 1) := by
  have hpos : 0 < (m + 1 - k).factorial * k.factorial * (k + 1).factorial :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := term_mul_fac (m + 1) k (by omega)
  have h2 := term_mul_fac (m - 1) k (by omega)
  have h3 := term_mul_fac m k (by omega)
  have h4 := term_mul_fac m (k - 1) (by omega)
  have hf_sub1 : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
    have heq : m + 1 - k = (m - k) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hf_sub2 : (m - k).factorial = (m - k) * (m - 1 - k).factorial := by
    have heq : m - k = (m - 1 - k) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hf_k : k.factorial = k * (k - 1).factorial := by
    have heq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hf_k1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hf_mk1 : (m + 1 + k).factorial = (m + k + 1) * (m + k).factorial := by
    rw [show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ]
  have hf_mk : (m + k).factorial = (m + k) * (m - 1 + k).factorial := by
    have heq : m + k = (m - 1 + k) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hm4 : m - (k - 1) = m + 1 - k := by omega
  have hm4' : m + (k - 1) = m - 1 + k := by omega
  have hk4 : k - 1 + 1 = k := by omega
  rw [hm4, hm4', hk4] at h4
  have t1 : T (m + 1) k * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial) =
      (m + k + 1) * (m + k) * (m - 1 + k).factorial := by
    rw [h1, hf_mk1, hf_mk]; ring
  have t2 : T (m - 1) k * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial) =
      (m + 1 - k) * (m - k) * (m - 1 + k).factorial := by
    calc T (m - 1) k * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial)
        = (m + 1 - k) * (m - k) * (T (m - 1) k * ((m - 1 - k).factorial * k.factorial * (k + 1).factorial)) := by
          rw [hf_sub1, hf_sub2]; ring
      _ = (m + 1 - k) * (m - k) * (m - 1 + k).factorial := by rw [h2]
  have t3 : T m k * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial) =
      (m + 1 - k) * (m + k) * (m - 1 + k).factorial := by
    calc T m k * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial)
        = (m + 1 - k) * (T m k * ((m - k).factorial * k.factorial * (k + 1).factorial)) := by
          rw [hf_sub1]; ring
      _ = (m + 1 - k) * (m + k).factorial := by rw [h3]
      _ = (m + 1 - k) * (m + k) * (m - 1 + k).factorial := by rw [hf_mk]; ring
  have t4 : T m (k - 1) * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial) =
      k * (k + 1) * (m - 1 + k).factorial := by
    calc T m (k - 1) * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial)
        = k * (k + 1) * (T m (k - 1) * ((m + 1 - k).factorial * (k - 1).factorial * k.factorial)) := by
          rw [hf_k1, hf_k]; ring
      _ = k * (k + 1) * (m - 1 + k).factorial := by rw [h4]
  have hpoly : (m + 2) * ((m + k + 1) * (m + k)) + (m - 1) * ((m + 1 - k) * (m - k)) =
      (2 * m + 1) * ((m + 1 - k) * (m + k)) + 2 * (2 * m + 1) * (k * (k + 1)) := by
    zify [show k ≤ m + 1 by omega, show k ≤ m by omega, hm]
    ring
  calc ((m + 2) * T (m + 1) k + (m - 1) * T (m - 1) k) *
        ((m + 1 - k).factorial * k.factorial * (k + 1).factorial)
      = (m + 2) * (T (m + 1) k * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial)) +
        (m - 1) * (T (m - 1) k * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial)) := by ring
    _ = ((m + 2) * ((m + k + 1) * (m + k)) + (m - 1) * ((m + 1 - k) * (m - k))) *
        (m - 1 + k).factorial := by rw [t1, t2]; ring
    _ = ((2 * m + 1) * ((m + 1 - k) * (m + k)) + 2 * (2 * m + 1) * (k * (k + 1))) *
        (m - 1 + k).factorial := by rw [hpoly]
    _ = (2 * m + 1) * (T m k * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial)) +
        2 * (2 * m + 1) * (T m (k - 1) * ((m + 1 - k).factorial * k.factorial * (k + 1).factorial)) := by
          rw [t3, t4]; ring
    _ = ((2 * m + 1) * T m k + 2 * (2 * m + 1) * T m (k - 1)) *
        ((m + 1 - k).factorial * k.factorial * (k + 1).factorial) := by ring

private lemma T_rec_m (m : ℕ) (hm : 1 ≤ m) :
    (m + 2) * T (m + 1) m = (2 * m + 1) * T m m + 2 * (2 * m + 1) * T m (m - 1) := by
  have hpos : 0 < m.factorial * (m + 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := term_mul_fac (m + 1) m (by omega)
  have h3 := term_mul_fac m m le_rfl
  have h4 := term_mul_fac m (m - 1) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.factorial_one, one_mul, Nat.sub_self, Nat.factorial_zero] at h1 h3
  have hm4 : m - (m - 1) = 1 := by omega
  have hm4' : m + (m - 1) = 2 * m - 1 := by omega
  have hk4 : m - 1 + 1 = m := by omega
  rw [hm4, hm4', hk4, Nat.factorial_one, one_mul] at h4
  have hf1 : (m + 1 + m).factorial = (2 * m + 1) * (2 * m) * (2 * m - 1).factorial := by
    have ha : m + 1 + m = (2 * m) + 1 := by omega
    have hb : 2 * m = (2 * m - 1) + 1 := by omega
    rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ, ← hb]; ring
  have hf3 : (m + m).factorial = (2 * m) * (2 * m - 1).factorial := by
    have hb : 2 * m = (2 * m - 1) + 1 := by omega
    rw [show m + m = 2 * m by omega, hb, Nat.factorial_succ, ← hb]
  have hf_m : m.factorial = m * (m - 1).factorial := by
    have heq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ, ← heq]
  have hf_m1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have t4 : T m (m - 1) * (m.factorial * (m + 1).factorial) = m * (m + 1) * (2 * m - 1).factorial := by
    calc T m (m - 1) * (m.factorial * (m + 1).factorial)
        = m * (m + 1) * (T m (m - 1) * ((m - 1).factorial * m.factorial)) := by
          rw [hf_m1, hf_m]; ring
      _ = m * (m + 1) * (2 * m - 1).factorial := by rw [h4]
  calc (m + 2) * T (m + 1) m * (m.factorial * (m + 1).factorial)
      = (m + 2) * (T (m + 1) m * (m.factorial * (m + 1).factorial)) := by ring
    _ = (m + 2) * (m + 1 + m).factorial := by rw [h1]
    _ = ((2 * m + 1) * (2 * m) + 2 * (2 * m + 1) * (m * (m + 1))) * (2 * m - 1).factorial := by
        rw [hf1]; ring
    _ = (2 * m + 1) * (m + m).factorial + 2 * (2 * m + 1) * (m * (m + 1) * (2 * m - 1).factorial) := by
        rw [hf3]; ring
    _ = (2 * m + 1) * (T m m * (m.factorial * (m + 1).factorial)) +
        2 * (2 * m + 1) * (T m (m - 1) * (m.factorial * (m + 1).factorial)) := by rw [h3, t4]
    _ = ((2 * m + 1) * T m m + 2 * (2 * m + 1) * T m (m - 1)) * (m.factorial * (m + 1).factorial) := by ring

private lemma T_rec_succ (m : ℕ) :
    (m + 2) * T (m + 1) (m + 1) = 2 * (2 * m + 1) * T m m := by
  have hpos : 0 < (m + 1).factorial * (m + 1).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have h1 := term_mul_fac (m + 1) (m + 1) le_rfl
  have h3 := term_mul_fac m m le_rfl
  simp only [Nat.sub_self, Nat.factorial_zero, one_mul] at h1 h3
  have hf_m1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hf_m2 : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
  have hf2 : (m + 1 + (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (m + m).factorial := by
    have ha : m + 1 + (m + 1) = (2 * m + 1) + 1 := by omega
    have hb : 2 * m + 1 = (m + m) + 1 := by omega
    rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ, ← hb]; ring
  calc (m + 2) * T (m + 1) (m + 1) * ((m + 1).factorial * (m + 1).factorial)
      = T (m + 1) (m + 1) * ((m + 1).factorial * (m + 2).factorial) := by rw [hf_m2]; ring
    _ = (m + 1 + (m + 1)).factorial := h1
    _ = 2 * (2 * m + 1) * (m + 1) * (m + m).factorial := by rw [hf2]; ring
    _ = 2 * (2 * m + 1) * (m + 1) * (T m m * (m.factorial * (m + 1).factorial)) := by rw [h3]
    _ = 2 * (2 * m + 1) * T m m * ((m + 1).factorial * (m + 1).factorial) := by rw [hf_m1]; ring

private lemma schroder_rec (m : ℕ) (hm : 1 ≤ m) :
    (m + 2) * schroder (m + 1) + (m - 1) * schroder (m - 1) = 3 * (2 * m + 1) * schroder m := by
  have hS : ∀ n, schroder n = ∑ k ∈ Finset.range (n + 1), T n k := fun _ => rfl
  rw [hS, hS, hS]
  have hIco : ∑ k ∈ Finset.Ico 1 m, ((m + 2) * T (m + 1) k + (m - 1) * T (m - 1) k) =
      ∑ k ∈ Finset.Ico 1 m, ((2 * m + 1) * T m k + 2 * (2 * m + 1) * T m (k - 1)) :=
    Finset.sum_congr rfl fun k hk => T_rec_step m k hm (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hIco
  have hsplit_mp1 : ∑ k ∈ Finset.range (m + 2), T (m + 1) k =
      T (m + 1) 0 + (∑ k ∈ Finset.Ico 1 m, T (m + 1) k) + T (m + 1) m + T (m + 1) (m + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hr : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp)]
  have hsplit_mm1 : ∑ k ∈ Finset.range (m - 1 + 1), T (m - 1) k =
      T (m - 1) 0 + ∑ k ∈ Finset.Ico 1 m, T (m - 1) k := by
    rw [show m - 1 + 1 = m by omega]
    have hr : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp)]
  have hsplit_m : ∑ k ∈ Finset.range (m + 1), T m k =
      T m 0 + (∑ k ∈ Finset.Ico 1 m, T m k) + T m m := by
    rw [Finset.sum_range_succ]
    have hr : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.sum_insert (by simp)]
  have hshift : ∑ k ∈ Finset.Ico 1 m, T m (k - 1) = ∑ j ∈ Finset.range (m - 1), T m j := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
    · intro j hj; refine ⟨j + 1, ?_, by omega⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
    · intro k _; rfl
  have hsplit_m2 : ∑ k ∈ Finset.range (m + 1), T m k =
      (∑ k ∈ Finset.Ico 1 m, T m (k - 1)) + T m (m - 1) + T m m := by
    rw [hshift, Finset.sum_range_succ]
    have hm' : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm', Finset.sum_range_succ, ← hm']
  have h0_1 : T (m + 1) 0 = 1 := by simp [T, catalan_zero]
  have h0_2 : T (m - 1) 0 = 1 := by simp [T, catalan_zero]
  have h0_3 : T m 0 = 1 := by simp [T, catalan_zero]
  have hm_eq := T_rec_m m hm
  have hs_eq := T_rec_succ m
  rw [hsplit_mp1, hsplit_mm1]
  have h_eq1 : (m + 2) * (T (m + 1) 0 + (∑ k ∈ Finset.Ico 1 m, T (m + 1) k) + T (m + 1) m + T (m + 1) (m + 1)) +
      (m - 1) * (T (m - 1) 0 + ∑ k ∈ Finset.Ico 1 m, T (m - 1) k) =
      ((m + 2) + (m - 1)) +
      ((m + 2) * ∑ k ∈ Finset.Ico 1 m, T (m + 1) k + (m - 1) * ∑ k ∈ Finset.Ico 1 m, T (m - 1) k) +
      (m + 2) * T (m + 1) m + (m + 2) * T (m + 1) (m + 1) := by
    rw [h0_1, h0_2]; ring
  rw [h_eq1, hIco, hm_eq, hs_eq]
  have h1m : m + 2 + (m - 1) = 2 * m + 1 := by omega
  rw [h1m]
  have hrhs : 3 * (2 * m + 1) * ∑ k ∈ Finset.range (m + 1), T m k =
      (2 * m + 1) * (∑ k ∈ Finset.range (m + 1), T m k) +
      2 * (2 * m + 1) * (∑ k ∈ Finset.range (m + 1), T m k) := by ring
  rw [hrhs]
  conv_rhs =>
    arg 1; rw [hsplit_m, h0_3]
  conv_rhs =>
    arg 2; rw [hsplit_m2]
  ring

private def powMod (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powMod b m fuel (e / 2)
      let s := (h * h) % m
      if e % 2 = 0 then s else (s * b) % m

private lemma powMod_eq (b m : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → powMod b m fuel e = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simp at he; omega
    subst he0; simp [powMod]
  | succ fuel ih =>
    intro e he
    unfold powMod
    by_cases he0 : e = 0
    · subst he0; simp
    · simp only [he0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hlt]
      have hsq : b ^ (e / 2) % m * (b ^ (e / 2) % m) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      rw [hsq]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte, show 2 * (e / 2) = e by omega]
      · simp only [hev, ↓reduceIte]
        rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def invMod (p x : ℕ) : ℕ :=
  powMod x p 12 (p - 2)

private lemma invMod_mul_eq_one {p x : ℕ} [Fact p.Prime] (hp : p < 2 ^ 12)
    (hx : (x : ZMod p) ≠ 0) :
    ((invMod p x : ℕ) : ZMod p) * (x : ZMod p) = 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  unfold invMod
  rw [powMod_eq x p 12 (p - 2) (by omega), ZMod.natCast_mod, Nat.cast_pow]
  rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hx

private def schroderPackLoop (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | steps + 1, m, sm1, sm, acc =>
    let sm2 := ((3 * (2 * m + 1) * sm + (p - (m - 1)) * sm1) * invMod p (m + 2)) % p
    schroderPackLoop p steps (m + 1) sm sm2 (acc * B + sm2)

private def schroderPack (n : ℕ) : ℕ :=
  let p := 2 * n + 1
  schroderPackLoop p (n - 1) 1 1 2 (1 * B + 2)

private lemma schroderPackLoop_eq {p : ℕ} [Fact p.Prime] (hp : p < 2 ^ 12) :
    ∀ steps m sm1 sm acc,
      1 ≤ m → m + steps + 1 < p →
      sm1 = schroder (m - 1) % p →
      sm = schroder m % p →
      schroderPackLoop p steps m sm1 sm acc =
        acc * B ^ steps +
          ∑ j ∈ Finset.range steps, (schroder (m + 1 + j) % p) * B ^ (steps - 1 - j) := by
  intro steps
  induction steps with
  | zero =>
    intro m sm1 sm acc _ _ _ _
    simp [schroderPackLoop]
  | succ steps ih =>
    intro m sm1 sm acc hm hmp hsm1 hsm
    simp only [schroderPackLoop]
    set sm2 := ((3 * (2 * m + 1) * sm + (p - (m - 1)) * sm1) * invMod p (m + 2)) % p
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hsm2_eq : sm2 = schroder (m + 1) % p := by
      have hm2_ne : ((m + 2 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff (m + 2) p).mp h0)
        omega
      have hcast : (sm2 : ZMod p) = (schroder (m + 1) : ZMod p) := by
        apply mul_right_cancel₀ hm2_ne
        have hinv := invMod_mul_eq_one hp hm2_ne
        have hsm2_z : (sm2 : ZMod p) =
            ((3 * (2 * m + 1) : ℕ) * (sm : ZMod p) + ((p - (m - 1) : ℕ) : ZMod p) * (sm1 : ZMod p)) *
              ((invMod p (m + 2) : ℕ) : ZMod p) := by
          simp only [sm2, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add]
        rw [hsm2_z, mul_assoc, hinv, mul_one]
        have hsub : ((p - (m - 1) : ℕ) : ZMod p) = -((m - 1 : ℕ) : ZMod p) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        rw [hsub, hsm, hsm1, ZMod.natCast_mod, ZMod.natCast_mod]
        have hrec := congrArg (fun x : ℕ => (x : ZMod p)) (schroder_rec m hm)
        push_cast at hrec ⊢
        linear_combination -hrec
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp_pos), ZMod.val_natCast] at hval
      exact hval
    rw [ih (m + 1) sm sm2 (acc * B + sm2) (by omega) (by omega) (by simpa using hsm) hsm2_eq]
    rw [hsm2_eq]
    have hsplit : Finset.range (steps + 1) = insert 0 ((Finset.range steps).image (· + 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hj
        cases j with
        | zero => left; rfl
        | succ j => right; exact ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert (by simp),
      Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h)]
    simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
    have hsum : ∑ j ∈ Finset.range steps, (schroder (m + 1 + 1 + j) % p) * B ^ (steps - 1 - j) =
        ∑ j ∈ Finset.range steps, (schroder (m + 1 + (j + 1)) % p) * B ^ (steps - (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [show m + 1 + 1 + j = m + 1 + (j + 1) by omega,
        show steps - 1 - j = steps - (j + 1) by omega]
    rw [hsum, pow_succ]
    ring

private noncomputable def schroderPolyNat (n : ℕ) : Polynomial ℕ :=
  ∑ k ∈ Finset.range (n + 1), C (schroder k % (2 * n + 1)) * X ^ (n - k)

private lemma schroderPack_eq {n : ℕ} (hlo : 1 ≤ n) (hhi : n ≤ 626) [Fact (2 * n + 1).Prime] :
    schroderPack n = (schroderPolyNat n).eval B := by
  unfold schroderPack schroderPolyNat
  have hS0 : schroder 0 = 1 := by simp [schroder, catalan_zero]
  have hS1 : schroder 1 = 2 := by
    simp [schroder, Finset.sum_range_succ, catalan_zero, catalan_one]
  have h0 : 1 = schroder (1 - 1) % (2 * n + 1) := by
    rw [Nat.sub_self, hS0, Nat.mod_eq_of_lt (by omega)]
  have h1 : 2 = schroder 1 % (2 * n + 1) := by
    rw [hS1, Nat.mod_eq_of_lt (by omega)]
  rw [schroderPackLoop_eq (by omega) (n - 1) 1 1 2 (1 * B + 2) le_rfl (by omega) h0 h1]
  rw [eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hsplit : Finset.range (n + 1) =
      insert 0 (insert 1 ((Finset.range (n - 1)).image (· + 2))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hk
      rcases k with _ | _ | k
      · left; rfl
      · right; left; rfl
      · right; right; exact ⟨k, by omega, rfl⟩
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩) <;> omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
  rw [hS0, hS1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.sub_zero]
  have hsum : ∑ j ∈ Finset.range (n - 1), (schroder (1 + 1 + j) % (2 * n + 1)) * B ^ (n - 1 - 1 - j) =
      ∑ j ∈ Finset.range (n - 1), (schroder (j + 2) % (2 * n + 1)) * B ^ (n - (j + 2)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show 1 + 1 + j = j + 2 by omega, show n - 1 - 1 - j = n - (j + 2) by omega]
  rw [hsum]
  have hpow : B * B ^ (n - 1) = B ^ n := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  linarith

private lemma schroderPolyNat_map (n : ℕ) :
    (schroderPolyNat n).map (Nat.castRingHom (ZMod (2 * n + 1))) = schroderPoly (2 * n + 1) n := by
  unfold schroderPolyNat schroderPoly
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  simp only [eq_natCast, ZMod.natCast_mod]

private lemma coeff_schroderPolyNat_eq (n k : ℕ) :
    (schroderPolyNat n).coeff k = if k ≤ n then schroder (n - k) % (2 * n + 1) else 0 := by
  unfold schroderPolyNat
  rw [finsetSum_coeff]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn]
    rw [Finset.sum_eq_single (n - k)]
    · rw [coeff_C_mul, coeff_X_pow, if_pos (by omega), mul_one]
    · intro j hj hne
      have hjn : j < n + 1 := Finset.mem_range.mp hj
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hkn]
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j < n + 1 := Finset.mem_range.mp hj
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

private noncomputable def polyOfNat : ℕ → ℕ → Polynomial ℕ
  | 0, _ => 0
  | d + 1, N => C (N % B) + X * polyOfNat d (N / B)

private def allDigitsLt (M : ℕ) : ℕ → ℕ → Bool
  | 0, N => N == 0
  | d + 1, N => decide (N % B < M) && allDigitsLt M d (N / B)

private lemma allDigitsLt_spec {M d N : ℕ} (hM0 : 0 < M) :
    allDigitsLt M d N = true →
      (polyOfNat d N).eval B = N ∧
      (∀ k, (polyOfNat d N).coeff k < M) ∧
      (∀ k, d ≤ k → (polyOfNat d N).coeff k = 0) := by
  induction d generalizing N with
  | zero =>
    intro h
    simp only [allDigitsLt, beq_iff_eq] at h
    subst h
    refine ⟨by simp [polyOfNat], fun k => by simp [polyOfNat, hM0], fun k _ => by simp [polyOfNat]⟩
  | succ d ih =>
    intro h
    simp only [allDigitsLt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hmod, hrest⟩ := h
    obtain ⟨heval, hcoeff, hzero⟩ := ih hrest
    refine ⟨?_, ?_, ?_⟩
    · simp only [polyOfNat, eval_add, eval_C, eval_mul, eval_X, heval]
      rw [add_comm, Nat.div_add_mod]
    · intro k
      cases k with
      | zero => simp [polyOfNat, hmod]
      | succ k => simp [polyOfNat, hcoeff k]
    · intro k hk
      cases k with
      | zero => omega
      | succ k => simp [polyOfNat, hzero k (by omega)]

private lemma poly_eq_of_eval_B_aux :
    ∀ m (P Q : Polynomial ℕ),
      (∀ k, m ≤ k → P.coeff k = 0) →
      (∀ k, m ≤ k → Q.coeff k = 0) →
      (∀ k, P.coeff k < B) →
      (∀ k, Q.coeff k < B) →
      P.eval B = Q.eval B →
      P = Q := by
  intro m
  induction m with
  | zero =>
    intro P Q hP0 hQ0 _ _ _
    ext k
    rw [hP0 k (Nat.zero_le k), hQ0 k (Nat.zero_le k)]
  | succ m ih =>
    intro P Q hP0 hQ0 hPB hQB heq
    have hPsplit : X * P.divX + C (P.coeff 0) = P := Polynomial.X_mul_divX_add P
    have hQsplit : X * Q.divX + C (Q.coeff 0) = Q := Polynomial.X_mul_divX_add Q
    have hPe : B * P.divX.eval B + P.coeff 0 = P.eval B := by
      conv_rhs => rw [← hPsplit]
      simp
    have hQe : B * Q.divX.eval B + Q.coeff 0 = Q.eval B := by
      conv_rhs => rw [← hQsplit]
      simp
    have hB0 : P.coeff 0 < B := hPB 0
    have hBQ0 : Q.coeff 0 < B := hQB 0
    have hBval : B = 1073741824 := rfl
    rw [hBval] at hPe hQe hB0 hBQ0 heq
    have hc0 : P.coeff 0 = Q.coeff 0 := by omega
    have hdiv_eq : P.divX.eval B = Q.divX.eval B := by rw [hBval]; omega
    have hdiv : P.divX = Q.divX := by
      apply ih
      · intro k hk; rw [Polynomial.coeff_divX]; exact hP0 (k + 1) (by omega)
      · intro k hk; rw [Polynomial.coeff_divX]; exact hQ0 (k + 1) (by omega)
      · intro k; rw [Polynomial.coeff_divX]; exact hPB (k + 1)
      · intro k; rw [Polynomial.coeff_divX]; exact hQB (k + 1)
      · exact hdiv_eq
    rw [← hPsplit, ← hQsplit, hdiv, hc0]

private lemma poly_eq_of_eval_B {P Q : Polynomial ℕ}
    (hPB : ∀ k, P.coeff k < B) (hQB : ∀ k, Q.coeff k < B) (heq : P.eval B = Q.eval B) :
    P = Q := by
  apply poly_eq_of_eval_B_aux (max P.natDegree Q.natDegree + 1) P Q
  · intro k hk; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · intro k hk; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · exact hPB
  · exact hQB
  · exact heq

private def checkWitness (n Q R : ℕ) : Bool :=
  let p := 2 * n + 1
  let F := schroderPack n
  let lhs := F * Q + R + 1
  let b2n := B ^ (2 * n)
  let T := lhs - b2n
  let W := T / p
  decide (b2n ≤ lhs) &&
  decide (T % p = 0) &&
  decide (0 < R % B) &&
  allDigitsLt p (n + 1) Q &&
  allDigitsLt p n R &&
  allDigitsLt (B / p) (2 * n) W

private lemma schroderPoly_natDegree {p n : ℕ} [Fact p.Prime] :
    (schroderPoly p n).natDegree = n := by
  have hle : (schroderPoly p n).natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    refine le_trans (natDegree_C_mul_le _ _) ?_
    rw [natDegree_X_pow]
    omega
  have hcoeff : (schroderPoly p n).coeff n = 1 := by
    unfold schroderPoly
    rw [finsetSum_coeff]
    have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
    rw [Finset.sum_eq_single 0]
    · simp [schroder, catalan_zero]
    · intro k hk hne
      have hkn : k < n + 1 := Finset.mem_range.mp hk
      rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
    · intro h; exact absurd h0 h
  have hge : n ≤ (schroderPoly p n).natDegree :=
    le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  omega

private lemma not_dvd_of_checkWitness {n Q R : ℕ} (hlo : 313 < n) (hhi : n ≤ 626)
    [Fact (2 * n + 1).Prime] (hchk : checkWitness n Q R = true) :
    ¬ schroderPoly (2 * n + 1) n ∣ (X ^ (2 * n) - 1 : (ZMod (2 * n + 1))[X]) := by
  set p := 2 * n + 1
  set F := schroderPack n
  set lhs := F * Q + R + 1
  set b2n := B ^ (2 * n)
  set T := lhs - b2n
  set W := T / p
  have hp_pos : 0 < p := by omega
  have hBp_pos : 0 < B / p := by
    have : B = 1073741824 := rfl
    exact Nat.div_pos (by omega) hp_pos
  unfold checkWitness at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hge, hdvd⟩, hr0⟩, hQ⟩, hR⟩, hW⟩ := hchk
  obtain ⟨hQeval, hQcoeff, _⟩ := allDigitsLt_spec hp_pos hQ
  obtain ⟨hReval, hRcoeff, hRzero⟩ := allDigitsLt_spec hp_pos hR
  obtain ⟨hWeval, hWcoeff, hWzero⟩ := allDigitsLt_spec hBp_pos hW
  set fN := schroderPolyNat n
  set qN := polyOfNat (n + 1) Q
  set rN := polyOfNat n R
  set wN := polyOfNat (2 * n) W
  have hFeval : fN.eval B = F := (schroderPack_eq (by omega) hhi).symm
  have hLHS_eval : (fN * qN + rN + 1).eval B = (X ^ (2 * n) + C p * wN).eval B := by
    simp only [eval_add, eval_mul, eval_one, eval_pow, eval_X, eval_C,
      hFeval, hQeval, hReval, hWeval]
    have hmul : p * W = T := by
      have := Nat.div_add_mod T p
      rw [hdvd, add_zero] at this
      exact this
    rw [hmul]
    dsimp only [T, lhs, F, b2n] at hge ⊢
    omega
  have hLHS_lt : ∀ k, (fN * qN + rN + 1).coeff k < B := by
    intro k
    simp only [coeff_add, coeff_one]
    have hmul_le : (fN * qN).coeff k ≤ (n + 1) * (p * p) := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => fN.coeff i * qN.coeff j)]
      calc ∑ i ∈ Finset.range (k + 1), fN.coeff i * qN.coeff (k - i)
          ≤ ∑ i ∈ Finset.range (k + 1) ∩ Finset.range (n + 1), fN.coeff i * qN.coeff (k - i) := by
            apply Finset.sum_le_sum_of_ne_zero
            intro i hi hne
            rw [Finset.mem_inter]
            refine ⟨hi, Finset.mem_range.mpr ?_⟩
            by_contra hni
            have h0 : fN.coeff i = 0 := by
              rw [coeff_schroderPolyNat_eq, if_neg (by omega)]
            exact hne (by rw [h0, zero_mul])
        _ ≤ ∑ i ∈ Finset.range (n + 1), p * p := by
            refine le_trans (Finset.sum_le_sum_of_subset Finset.inter_subset_right) ?_
            apply Finset.sum_le_sum
            intro i hi
            have hf_lt : fN.coeff i < p := by
              rw [coeff_schroderPolyNat_eq]
              split_ifs
              · exact Nat.mod_lt _ hp_pos
              · exact hp_pos
            have hq_lt : qN.coeff (k - i) < p := hQcoeff (k - i)
            exact Nat.mul_le_mul (le_of_lt hf_lt) (le_of_lt hq_lt)
        _ = (n + 1) * (p * p) := by simp
    have hr_lt : rN.coeff k < p := hRcoeff k
    have h1_le : (if k = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hBval : B = 1073741824 := rfl
    have hpp : p * p ≤ 1253 * 1253 := Nat.mul_le_mul (by omega) (by omega)
    have hnp : (n + 1) * (p * p) ≤ 627 * (1253 * 1253) := Nat.mul_le_mul (by omega) hpp
    omega
  have hRHS_lt : ∀ k, (X ^ (2 * n) + C p * wN).coeff k < B := by
    intro k
    simp only [coeff_add, coeff_X_pow, coeff_C_mul]
    have hBval : B = 1073741824 := rfl
    by_cases hk : k = 2 * n
    · subst hk
      rw [if_pos rfl, hWzero (2 * n) le_rfl, mul_zero, add_zero]
      omega
    · rw [if_neg hk, zero_add]
      have hw : wN.coeff k < B / p := hWcoeff k
      have hle : p * (wN.coeff k + 1) ≤ p * (B / p) := Nat.mul_le_mul_left p hw
      have hdiv : p * (B / p) ≤ B := Nat.mul_div_le B p
      have hlt : p * wN.coeff k < p * (wN.coeff k + 1) := by rw [Nat.mul_add, mul_one]; omega
      omega
  have hpoly_nat : fN * qN + rN + 1 = X ^ (2 * n) + C p * wN :=
    poly_eq_of_eval_B hLHS_lt hRHS_lt hLHS_eval
  have hpoly_zmod := congrArg (Polynomial.map (Nat.castRingHom (ZMod p))) hpoly_nat
  have hCp : (C p : Polynomial ℕ).map (Nat.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_C, eq_natCast, ZMod.natCast_self, map_zero]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_pow,
    Polynomial.map_X, hCp, zero_mul, add_zero] at hpoly_zmod
  rw [schroderPolyNat_map] at hpoly_zmod
  set f := schroderPoly p n
  set q := qN.map (Nat.castRingHom (ZMod p))
  set r := rN.map (Nat.castRingHom (ZMod p))
  have hr_ne : r ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : (ZMod p)[X] => P.coeff 0) h0
    simp only [r, coeff_map, eq_natCast, coeff_zero] at hc
    have hrN0 : rN.coeff 0 = R % B := by
      have hn1 : n = (n - 1) + 1 := by omega
      simp only [rN]
      rw [hn1]
      simp [polyOfNat]
    rw [hrN0] at hc
    have hrlt : R % B < p := by rw [← hrN0]; exact hRcoeff 0
    have hval := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt hrlt, ZMod.val_zero] at hval
    omega
  have hr_deg : r.natDegree < n := by
    by_contra hge_deg
    have hzero_lead : r.coeff r.natDegree = 0 := by
      simp only [r, coeff_map, eq_natCast]
      rw [hRzero r.natDegree (by omega), Nat.cast_zero]
    exact (leadingCoeff_ne_zero.mpr hr_ne) hzero_lead
  intro hdvd_poly
  rcases hdvd_poly with ⟨g, hfg⟩
  have heq_r : f * (g - q) = r := by
    have h1 : f * q + r = X ^ (2 * n) - 1 := eq_sub_of_add_eq hpoly_zmod
    have h2 : f * g = f * q + r := by rw [← hfg, h1]
    linear_combination h2
  have hgq_ne : g - q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq_r; exact hr_ne heq_r.symm
  have hf_deg : f.natDegree = n := schroderPoly_natDegree
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hf_deg; omega
  have hdeg := congrArg Polynomial.natDegree heq_r
  rw [natDegree_mul hf_ne hgq_ne, hf_deg] at hdeg
  omega

private lemma sg_list_313_626 :
    (List.range 627).all (fun n =>
      n ≤ 313 || !isPrimeB n || !isPrimeB (2 * n + 1) ||
      n ∈ ([359, 419, 431, 443, 491, 509, 593] : List ℕ)) = true := by
  decide +kernel

private def Q_359 : ℕ := 0x400002cd00000b3400002c900000ae4000027500000514000015f000001180000074000003fc00002060000089c000021700000abc00001060000073800001ed00000844000028e0000055000002000000098000001d000000a0000000ef000004ec0000216000005ac000006300000a7400002b4000002dc00001a30000053400000c20000043c00000b1000002940000200000000d800001f8000004a800002c100000abc00000a3000008a80000147000002a0000013e00000b2c00001e100000acc000019e000009700000297000007a0000001c000000c000002c1000003a0000022200000afc00000d00000080c00001af00000a5c00001c3000009f8000001f000003bc000023e00000684000009300000520000012400000850000011000000860000010700000aa8000017d00000ab000002880000046c00001fe000003640000234000007b80000135000004ec000025c00000620000006a00000ac8000014400000a5400000b50000088800001060000027000002a300000180000000a000001d8000025e000004d4000020800000140000009f0000032c00001a900000420000012f00000564000024900000044000013100000244000013a0000053c000014a000002e40000211000005c4000024800000120000025c000006c4000024e0000015000000250000005c000001e0000080c00001860000076400000ae00000638000014f00000740000015a000002b000000f5000000ac000012f000006380000132000008a4000010c000000740000119000004cc00001dd0000026000000ab000009e000001c3000002f800001ad00000274000025e0000042800000f100000ab4000003a000002cc00001c40000008800001110000020c00000f600000068000004b000004d400001a900000b24000016b0000027800001360000056c00001c1000000dc00001db00000ab8000017600000b300000040000001e00000230000002f000002070000047c00001890000040000000c500000774000025e0000039800000ee0000023400001c70000010400001f600000494000012c00000a44000028800000a2c0000244000008d000002220000037400000bf00000a480000198000006f000000b300000a64000020e00000b3400001c7000000f400001d20000043000000c60000078c000029d0000023c00001e1000006f0000007f000000300000293000009c8000015100000444000024900000920000026d0000040c00002460000049800000c10000000c0000120000009f00000078000009280000161000003ac000019e00000498000013600000a1c000014a0000089c0000110000006000000277000004300000219000003c4000007d0000031400002ce00000a20000029c0000037800000df000006800000066000008c800001a80000075000002bc0000016000001f90000074c00001e6000003e00000213000005680000000000008d000000f8000002dc00000c6000006dc00001c10000064400002670000097400001af0000091000000a700000b0c00001c50000036c00000a40000083400002cd0000005c00001e1000008e4000027f0000041c00001b2000006c400000d7000003b80000006000000c4000028500000ae8000004e0000072400000f30000049400000cc00000090000014200000194000007300000a00000019c00000a5800002550000037000000bb000001b000000610000023400000bd0000070c000004d000001680000129000003a000001e7000002a40000019000007cc00001aa00000a94000026d000001d400000a0000005dc000006a000003cc0000007000008f400000ef00000788000015600000af40000171000002a0000000b
private def R_359 : ℕ := 0x2b9000008c80000071000003e400001b10000093c00000f900000398000008c000006f8000009f00000570000029d000001a400000090000005c0000106000004980000221000009540000155000002dc0000155000008f8000020600000b2400000620000065400001650000051800001a5000006640000129000007a00000215000008580000005000008a40000108000002e400000b6000000f800001bf00000740000022500000a04000015c000003900000051000007b8000000e000002840000240000002e000000530000012400002970000083c0000105000000b400001bb00000ae40000275000004bc00001230000027400001b4000000ec0000090000006e00000136000006380000052000001e4000000d000004c80000189000008480000211000002140000145000006a40000246000008e0000025f0000005c0000146000009dc000011100000848000004000000ad8000023c00000a3c00000520000079c00001c9000002d800000510000045c000028d000002e400001dd0000044800000c300000294000003300000384000006500000138000002c0000040800000ad0000016000001180000034c000015e0000023800000a3000001c400001da000001740000095000002dc00000a900000b30000021e000006ac000007a000007a0000029c000004e8000018d000005e8000029d0000043000002cc0000080000001b7000007d40000219000000f4000013e0000054c00001f6000005e000000f0000006a000001330000028400002760000051800000af000007dc000021800000a04000028b000005000000201000003980000195000008b000000bc000003a8000014100000ad800002240000033c00001de0000071400002590000009c00001f50000053800002550000096c000025d000009040000140000009d000001b8000007680000256000009b000000b600000614000026e000001d400001b0000003800000214000007fc00001510000001000002c200000ad4000021c00000190000017a000009bc000021f000003d0000019f000005e000001d100000478000009a0000043800000ce0000073c00001860000051000001c900000784000011d0000057c00000c70000092800000770000085400002910000037c000002b00000a30000011c00000894000021700000a84000025d00000618000019300000aa00000173000003bc00001980000049c000004e000008b000000370000095800002040000083c00001100000021800001c0000009f000001600000061c0000099000004d000001270000081c00001b60000006c00000b30000094000000d40000093000000650000067400002be0000073400000be000002ec000024d0000094400002860000013c00001880000072c000028b000006ec00001320000056800001cc0000077c00001b70000032c000022d0000062c0000015000001ec00000da00000688000000e000006cc00000dd000008f400000b10000058400002a2000003fc00001bd000002b0000001300000afc0000090000002000000272000005c400000a900000314000008f000004fc000024b000008ec000015900000b200000015000007f4000027e000002f40000244000009bc0000212000005e4000022d0000033400000b90000095400000d20000063c0000200000001240000122000002b00000188000008c800000e70000076000001ac000007300000112000002d80000158000006440000046000005b400001df00000720000019b000001e800000260000080800002a8000003cc000008100000084000023d0000016c000020b00000328000013b0000009c00001d8000009380000164000006b80000255
private lemma chk_359 : checkWitness 359 Q_359 R_359 = true := by decide +kernel
private def Q_419 : ℕ := 0x4000034500000d14000034100000cc400002ed000006f400002c700000a7c000016c000004a0000007d00000a1000003250000007c00002ba00000260000009e000002dc000020d0000066400002ee0000036400001a3000007a4000024100000cf4000005300000ac8000010800000b300000275000006540000092000003d8000029000000988000001d00000a0c000024900000c0800001ae00000cb800002e700000514000032000000044000002e0000031c000017a000003ec000019f00000a6400001ce000009b800000700000053c00000ad000000e4000006200000a14000028200000cfc000030c00000bb8000002600000a2c000023400000ce000000af0000014c000033c000008ac000007b000007f0000028e000001c4000031f00000230000017600000860000009b0000093c00002a200000c6c000028a000009a00000309000009b800001b7000002ac000025b0000096c000034600000668000021d00000258000025c000000c800003230000006000001aa0000082400001ec0000012000002b30000068000000e50000039000001f7000006f000002820000042c00000f30000060000002a10000070c00000e60000056c000004c0000016c00002af000006c800000e00000094400002a700000988000027b0000080c00000be00000a4000000ea00000780000027e000004a8000000700000b6c00000b300000b20000018f000007dc000016c0000016c00001e90000090400000de000009b400000b70000028400001c8000003f000002ee0000021c000029300000bc80000141000008ec00002b7000007d400000de000001e000000100000040400000d700000670000030600000240000004200000464000006100000ba4000017800000bd80000230000008500000322000002c400002250000036400001c800000a700000049000003cc00002250000044800003370000062400000740000034800002d300000a68000007900000900000016f000000c0000022000000b14000017d00000b08000023e0000055000002c40000028000002c600000a0400000ed00000d14000027600000a84000023e000003ec000034600000a04000018900000ba4000001c0000023c00002b500000c6800001ce00000860000010b000000200000302000001b4000013b000002d400001dc00000cbc0000020000001a40000068000002d000000bd0000074400000a500000288000006600000af8000026500000ab8000019b00000adc0000296000001b0000024a0000082c00002cc000004c8000013f00000ab000001a90000025c000026200000780000033d0000020000001cc00000318000022e00000530000009c0000041c00001370000016400000d600000680000013f000000dc000007d000007e4000026300000910000003f000006b80000261000002b000002790000083800001e300000c2400000150000042c00000280000073800000c0000009f0000019500000b2400001f300000354000003300000484000009d00000c0c000009000000408000006500000b4800000a4000008100000217000007540000189000001080000118000008e8000030500000a64000012100000494000018b0000019000002a300000974000022300000c780000324000005880000178000009dc00002d200000014000021a000001f000000fe000003b000002b800000b94000030f000002400000345000008b800001fc000004f000000e800000b9c000022200000c4400001ef000001a80000207000004d400002000000074c00002d10000064400002a30000045c0000112000004d0000021f000008440000305000004a400000c3000000a400003260000066400002c80000029000002de00000868000002e000006e8000002c00000838000018b00000b9800000040000052c000031500000c4c000005300000cf0000003c00000094000029d000009e00000144000005f8000030b0000093400002980000050c00001f20000052000000ed00000acc00001af0000042000001600000094000000d300000470000029800000abc0000200000000b400002d6000002e8000008800000b3000000660000060400002b20000092c000010e000008800000093000002b4000011a00000458000015e00000410000017a000005a000001bb000000a40000190
private def R_419 : ℕ := 0x270000059c000022e000007a400001fb000002dc000008000000c74000015d0000080800003230000084400000bb00000a8400002ee00000c5800000df000004fc000025500000c1c00000c600000a2c000019300000194000015f00000c78000013b00000af000000530000093000000f300000cc00000253000002a800001150000039c000025a0000095000002540000009400001c6000009fc00002f3000007f00000276000005cc0000119000002d400002fe000007dc00001d4000008ec000005800000a4400001c8000001fc00002250000086c00002f800000acc00001b200000168000011f000008c000002ce0000047400003350000068000002a20000081c000024c000006ac0000067000000b4000011600000784000019700000a440000029000006d000002a30000042c000029c0000085c0000114000002c80000189000001a0000032400000a78000018d00000868000018400000bcc0000132000009c00000292000008cc0000319000004f400001680000014c000022d0000085800002080000040c00002bf000008a8000023a00000400000017700000890000026a0000026c00000400000084800002f0000006b000000410000019000002e0000007900000093000006d00000183000004680000277000006a000001560000023c00000f100000acc0000048000004740000182000008fc00002f200000a1000000e40000000c00001790000071c000030f000008a00000202000006cc0000297000009e000000a400000ab800001f6000009c0000016000000be800001110000073c0000334000005f40000196000004f4000002c000009e400001d400000c2c00001a60000055c0000000000006c800002ed000004ac000024e00000718000030b0000028000001fb0000063800000ef00000428000026d000006f000001290000096c000027400000b14000016400000a5c00000e60000078800000ff00000874000024800000a9800002a700000cc800002d300000c4400001b000000c9400002560000088c00002e70000074000000b8000004f000002690000005800001e000000414000011b000000480000099000007ec00001fe0000068c000002100000be8000032f00000050000012a00000ccc00000240000021400001ac00000bb0000020a0000096c0000245000003ec0000065000007780000048000009e8000025200000718000027c00000b0400002920000042c000019e00000b6400002fa0000044800000110000019c000005200000a20000027e00000c64000030c00000d1400000490000026400000f40000057400001f00000047800001a400000268000015400000a9400002bb0000055c0000240000005b80000062000005d0000027d000002a000001ac0000085800002cb000003640000174000004540000183000008d40000026000005e000001e9000009d400001310000064800000b400000c28000002900000bac000027f000002540000326000004ec00000cf000006ec000012d000001cc000008c0000011c000002d0000067c000013a00000a6400001ca000000d000001210000050400001a800000c6400002ee0000003000002ac000000a400000e1000009f400000f100000380000022b00000498000024f00000aa000002bf00000bf4000029f000008ec00000a600000150000021f000000180000009000000b4000005c000003a800001340000025400000290000053c000032c00000cac00002720000048c000006f00000af8000024c00000ce8000019700000ce0000005b00000660000026300000c28000010200000cc8000025e00000d180000247000005ac000012200000c8400000bb000001e000002f400000b740000284000008b800000860000080000001da000001f00000182000006e8000010700000af400003310000019400001b10000076400000f800000920000006a00000bb800001e10000092c000001c00000a38000032c000001c8000033c000004e400001e50000091400002aa00000010000021500000254000022e00000ac800000730000020c000011200000b38000025b00000bdc0000154000005f0000000800000a50000013800000b60000018c00000070000021e00000810000029700000340000008600000768000012400000a3400002eb0000020c00000f8
private lemma chk_419 : checkWitness 419 Q_419 R_419 = true := by decide +kernel
private def Q_431 : ℕ := 0x4000035d00000d74000035900000d24000030500000754000030f0000012000002bd0000027c00001d70000031000002a60000063000002dd00000278000019d0000043800001cf000008ec00001ba00000be800001db0000060c000024f00000b980000203000000300000123000008380000192000004e000001e000000d30000018500000a80000010d000006640000352000003b4000004d0000076000000c100000cc0000032d00000a8400002f900000a6000000e000000a14000025900000440000035800000c94000001d000002c800000680000032400000c7000009d000001f500000338000007100000adc0000113000003cc00001e00000067800001d60000093000000e8000005c0000022d00000c4c00000360000094c0000158000008b0000001900000aa00000350000001b40000337000008a400000f2000000a000000970000061c000024400000cf4000005c00000530000007500000a3800001b1000000fc00000560000064c00000e80000064800000dc0000058000000530000072000002ff0000030800002ed00000bfc000000200000cec00002420000005000000b6000004780000017000001d8000024c0000093400000e90000027c000018a0000045400000f7000009f4000029700000c880000077000007f4000032f00000b540000201000002c4000013b00000b00000012e000004c0000009400000a4000000430000064c000016a000008540000028000003b400001110000063000001d00000026000002340000042c000008800000c2c0000092000000a800002b3000005b00000156000004ac000013e000007ac000003700000b9000001710000027400001dd00000d50000016300000b00000012b00000d4000002b400000cb80000230000008dc0000151000003ec000028a0000035000000fb000003ac000027300000d0c00002b0000006a800001850000057c00001ac000003c800002f70000008400000de0000016400001180000085800000eb0000050c00000c60000085800000b30000049800000770000029c0000204000004cc000035900000690000020700000b90000016a00000b20000029e0000033000000140000009c000025a000007b000001a90000025c0000100000002f000002b80000079c000016a000000dc000026700000780000013f000002f80000040000003bc0000027000005e0000007200000bbc00000f800000c0800001300000051c0000333000008e4000011d0000031000000f8000007b40000027000005900000048000005c8000032f000006dc000005700000aa4000009800000970000006600000a30000014d000007a4000020000000a74000017c00000264000018c00000238000008200000bc0000028e000003c4000018300000264000026500000b10000018a000000340000351000005f800001030000021800000a300000438000034a000006ec000024c00000640000015700000b3c00000340000056400000160000043400001c6000006d40000301000003e000002b2000007f400002c400000034000021900000228000022c000001100000092000001a8000025100000a300000057000006d4000021100000c9400000d400000244000014500000300000018500000418000035a00000ce8000015800000974000009f000007fc000020f0000021000000ed000000ec00001ca00000c840000229000006d800001c100000738000001500000840000013300000bb000002d20000090c00003510000065800002e50000014000001d400000d70000007e0000066400001ed00000494000033800000ca0000002a0000025c000017600000a100000150000004e0000032d000009680000278000006c000000610000033800001c200000800000028d00000960000013700000984000001300000b94000031f00000aec00001ae0000075c00002580000030000001a800000004000011100000bec00001bb0000025c0000205000006540000041000009ec00003420000026400003330000067c00001c800000b4800001ea00000cf00000182000002fc000014600000284000021700000c8c0000019000005c80000081000007d0000033c00000acc000032b000004280000143000004c400001c900000030000023d000002a000001580000007c000019f00000cac00000440000009c00000b400000ba400002240000023400002c1000005f0000008b0000098400000be000007140000031
private def R_431 : ℕ := 0x2fd0000072c00000d00000069000001c40000061c0000354000006440000213000000040000344000000f00000354000005b4000030c000009fc00001b10000037400001a40000013000000590000031000002030000073800000ba0000086800002dc00000d24000018b00000a3c000011b000000b400000690000058c000030400000418000002c000005a000002670000025000000e20000012000001690000054c00001fb00000ce40000036000000a0000030300000bb4000006b00000948000034000000324000008600000a4400000910000079c00002e7000005ac00001f300000d3000002a5000000980000194000005b8000022c000003900000165000008ac000012800000390000004900000d0c00000a500000c5000001d40000040800003010000083c00000db000009fc000004600000b98000022d000000b000001240000080c0000005000003d8000007a0000012400000c80000038000002cb000001a800000c2000001400000072000000880000044000005cc00002ce000002f000000a6000001a8000029d00000cd4000014b0000073c00000350000021c000023b000000880000248000003f0000013300000308000023600000a9800001d800000a9400001b50000051800000e10000071400001350000058c00001150000079c0000336000007200000077000008e0000026e00000a8800000530000075400001ce000002ac000027f000001c400000030000093400002020000081000001ab00000bac00001e40000001c00000db00000be400000bc0000058c0000297000007e8000007000000538000004b000004dc000012c00000bb8000013300000cb400003300000044c0000290000003bc000011e00000224000025f0000002000002a8000001e000000d1000008f8000007f000004d0000021e0000056c000021200000b3000001a90000036800001e5000004000000333000007d80000125000002a800000220000050c00000a8000009d0000035500000090000033e0000084800002570000000000001a5000007b4000028000000550000017700000bf4000002c00000cb4000014b00000b54000020a0000058800001420000016800000c50000075c000010d000004a400000b90000095c000015100000228000000f0000035800001d500000ce800002e1000008e000001100000042c000002b0000097c00002330000079000002920000056800001b400000684000011a0000057400000f10000058400000cc0000004c000030800000a6800001a7000003a40000206000003500000317000007b800000920000009c00001460000036000000aa00000590000035e00000078000027400000cc400000f4000000840000057000004c4000006e00000224000031a000007bc00000d40000097000000bd0000042800002e3000003e0000032300000200000004e00000c7000000f30000030c000030a0000080800002e80000017800001a70000044000003370000097400001ab0000035c000008b0000047400002a2000004a8000003a00000834000023b000008b40000266000007f8000030c00000b28000017c0000000800000af0000044c000015e000009100000216000007ac00003080000034800001bd000000c0000014a000007d4000019300000160000011700000cc40000171000002d80000311000009b0000024900000af800002be00000aa8000032d0000081800001870000025c00002bf000000b0000028e00000bb8000008c0000009c00002330000019400003240000092000001560000099c00001b400000a3000002510000021800001f8000006e400003200000093800001ca00000aa8000026a00000350000035b000009a800001290000063400000390000009800002f3000000b00000266000009e400002ab000000c0000026b00000a1c000003d00000a7c000025e00000530000024200000260000027e0000090c000019f0000091c00000ec00000584000028900000378000032500000438000018d0000088c000027c00000c14000001a0000010400000f300000180000007600000974000016e00000c44000027c0000089c00003400000059c000032c00000b6000000d50000006c000000800000d5c00001940000061000002e5000002540000054000002c8000004f00000cfc00000f1000000f800000a10000012c00001c600000ccc00000b20000052c000027700000a900000234000000d400000bb
private lemma chk_431 : checkWitness 431 Q_431 R_431 = true := by decide +kernel
private def Q_443 : ℕ := 0x4000037500000dd4000037100000d84000031d000007b40000357000004e00000067000008f40000048000002a8000023e0000006c00002ef000002d400000a3000007080000329000003e400000bb00000428000022e000003d400001d100000d2c000020800000d18000008e00000668000027f00000948000019200000db400001820000027c00000e10000070800001de000000980000282000009f8000018b0000074400003520000031c000021200000b7000000d4000001e000002c4000000dc000020b0000085c000006000000bfc000005f000008c800001ea00000b8000001d40000017800001e50000097000000fd00000c4800000e1000000200000369000006840000308000000e400000f700000bb8000019c0000068c00000f900000a3400002530000083000001dc00000ae8000016a0000030400000250000021c000007600000db8000018700000b3c00001a80000044800001960000054c000026b00000b48000002c00000c5c00002de0000088800000df0000015000001cd00000d7800001560000020c00002e50000004c00000e6000005bc00002460000009c00001d1000001940000296000007c000003010000050400001bc00000d0000001880000098800002e900000308000031f00000b54000027a0000009400000db000002ac000004500000b5800001b600000800000007e000004100000242000003d4000008e00000460000032600000a5c00000530000063800002cc0000076000000c90000025800003330000077800001e600000a7000001d200000bf800002fc0000055c000009f0000092800001d100000bc400002d5000009980000110000006e400001d40000099400000d300000b300000019000002d400002b60000065c000012500000258000008a00000398000003c000005f000000c300000684000021c000004bc00000e1000009f0000012100000b10000030c00000180000000f00000804000007600000b88000005600000b1400002fe0000046c0000200000006f4000024e000008340000215000001dc00002f400000b4000002070000083800001ce0000090c000028b0000088400001790000052000002600000091000002050000095c0000068000007e400002f400000150000018900000a64000006b0000023000002cd000003b8000024a0000095400000ea00000474000001c000000c800001dc0000069c0000284000007f40000217000000e0000022f00000a280000025000007e8000002300000a64000017f00000c94000034a000008a400000fe00000270000034a000001d0000033f00000260000022b000005e8000024c0000066c00001b700000acc00000b500000170000025e000008c400000d6000007b00000259000002740000293000009bc00002c500000860000010900000c2000001470000034800001cb000004680000100000000680000225000002e000001b7000000dc00000ca000006e400002ef0000098400000c20000053000003190000049c000027d00000bdc000028d00000558000015200000cd800002260000031c00002a100000950000013600000b38000036700000510000005100000c9400000bc00000c480000252000004580000009000002f0000006400000bdc000024a00000070000035f0000036400000b80000080000002c20000013c000034200000a2800001d4000000e8000011700000d6c000006f000004a800002df00000a940000038000003480000279000007d000000b900000bc400001aa00000bb00000376000008d400001fb00000c4c00002fe00000ba4000005a000007c0000018b0000043000002c8000005b400000a800000b8c00001570000043c00000bb0000077c000018a00000c2c0000232000003a800003550000086c00002260000048c00002bf0000068400001e200000c80000031b00000af400002720000097000003380000035800000cc000007c8000002b000009d40000229000004dc0000190000001300000161000006e4000004c00000c1800000ec00000ccc000003200000a2800002bf0000097c0000040000003b4000006a000005d8000036a00000aac0000370000005e8000015c00000798000012e00000738000027c000008180000183000000c400001140000040800000cc00000298000011100000b2800000b900000090000008b0000091c00002a20000099000000160000022000001cd00000bc800001ea000005d800001c30000091800002ee00000b18000008800000550000021a00000aa00000194000006a800000b9000000dc0000019
private def R_443 : ℕ := 0x34500000d6400003310000018c00000ed000009fc0000334000001680000297000008e000003230000034c00002730000039800000f4000008ec00003500000041000002100000068c00000370000017000002c10000001c000003c000007780000213000000d400001c500000560000007d00000730000015300000938000019f00000440000023f0000070000003550000060c000028a00000c3c00001510000026c00001430000022c00001d40000004c000035f0000058c000004d00000d9800002f200000bc800000c900000c7000001df0000078c000007900000cf0000021100000dc0000020d00000408000002c000005fc00001c3000005b4000024d000002cc000017800000ae80000197000004940000111000009ec000016f00000b3c00000f40000035400001df00000054000013e000002f400003510000097c000016c00000a04000033900000aec000009b00000a88000022200000a380000138000000a000002a80000010400003510000065400002a60000074c000035a0000065800001f00000071000000c500000978000020d000002e4000005a000008c4000011d00000a9c000000e0000032c00000bd00000b8c00001fe000005b0000001e00000000000011b00000c2c000002d000000a000001f200000a0c00000ca00000718000001600000b3000002ff00000028000024d00000b7c00002140000037400003720000096400000520000012400000d80000074c000000f0000018000002ba00000a70000016e000009fc00002a90000097c000006f000005dc00000110000008400000e0000008b400001cd00000b880000288000004d4000017a00000a5c000025600000cec000024300000720000008500000998000020e000002380000058000006640000208000003ec000001c000004b400002060000024000000aa00000c2800002a2000002d00000328000002b4000005100000458000027200000468000027200000a0000003180000074400001d200000c6800002670000044800001f6000008b8000003a00000ac400002b8000000c800001a40000065c00001a400000458000021600000548000004300000c8c00000260000037400000bd00000378000010a000004c4000036d00000c2c00000e500000dbc0000052000004cc000002b00000a30000032100000b2800001e2000003b0000013000000728000027c000009ac0000345000006ec00000270000038400003090000087c00001f20000056400000c60000066c00000a700000dd0000028a00000d0000001a6000004a8000035000000abc0000300000008ac000025900000d70000016700000338000034b000005b000002fd000004bc00002080000096c0000365000009f000000de0000047c00000270000063800002e200000c80000029f00000ad400003380000067c00002de0000039c000026c000005c400001eb00000410000021e00000dc0000017000000b9400001f40000078000001c2000009d400002920000066800002090000015800002ff0000067800000dc0000098000000d600000488000012e000009a000001f9000005b000001d800000b38000021500000a0c000030900000adc000023d000002a4000034d00000064000016900000a5c0000312000009f400002fd000000c0000021f00000a2c000015c00000084000007000000178000029d000004e0000019a00000a4c000009c000000ec000014a0000027000000e6000003dc000029900000a5c00000ac0000005c00000130000046000000210000052c00000e0000006bc00001a5000003fc000005500000460000016900000044000032700000bcc000010000000c28000007b0000012800002bc000005ec00000850000049c00000a000000c6c00001800000012400001b2000006b8000006400000acc0000145000000d000001280000055000000da0000023000002c600000520000022500000c48000029a000008f800002ea000003e400000f900000a7c00003530000026800002b900000c9c0000130000006c800002500000060800001470000048c0000075000002f800000aa000002c00000218000007f000003030000050800002da00000a1800000f800000dcc00002fb0000034400000f90000052c00001e50000034c000024600000b540000342000002f000000d10000070c00003150000084c00001bc00000ae800001080000064c00000800000007c0000066000005a400001cb000008b800002b7000005c400002a5000002a8000035c0000005000001f900000b880000312000002240000105
private lemma chk_443 : checkWitness 443 Q_443 R_443 = true := by decide +kernel
private def Q_491 : ℕ := 0x400003d500000f5400003d100000f04000037d0000093400000a00000048400002ab00000530000014a0000002400000ac0000023800000ec000000f800000570000041c00000230000011400000d6000008b00000170000001b4000003700000814000002900000ab00000237000008a000003bf00000d140000102000008f000002ea00000f50000031100000ef400000b800000888000027c00000a140000247000009e4000027d00000bcc000035d000001dc000024a000005280000318000008c4000014f00000c0400002d200000f4800001a90000071c000037b00000280000026d00000b1400000bf00000cb000002d100000b5c00002e800000190000005900000c98000019c00000bac000024c000002c0000029b0000065000002e400000414000008c000004ec000032a0000029000003d3000005f00000265000008c4000031000000ca4000029c000005d800001a0000009ac00003890000019400003ad00000f3c00001520000073000001e4000002b400003b8000008f800000a00000053000001cc00000ad000002fa00000478000011c00000e60000032c000007e8000031c000002e4000010d00000128000009700000e48000000e000008e000000c8000002d00000248000001cc000038a0000038c00002c500000bd4000008b00000d24000007d0000023c00000180000039800003b400000be00000162000001d8000016200000bb8000005a000009a4000005300000880000038900000c00000038a0000004c00001b700000b9400002920000042800000910000054c000022900000e40000016b00000094000022600000f48000017f000002a800002bd00000ae8000037800000ae80000058000008fc000033a00000070000019700000168000035900000cdc00003970000021800000b10000039c00001c000000514000037500000100000036000000490000039d00000ee4000035300000c88000019a000003d000002df000002f000002e600000094000008c00000bc0000012a000002a800001c9000004a8000038300000b04000031b00000d70000011f000000b8000026a0000014800003b3000001f800001cc00000d3400002ce00000618000030b00000470000001200000b6400002c000000e08000002800000e60000020c00000a3400002b000000afc0000377000001d8000006b000003ac000014500000860000021500000cd4000030300000ea400001ef000002e000003c200000128000020300000a3800001ae000009d40000145000001d800001fe00000650000011b0000047800003c400000a7400003140000091c00002ba00000ef400001d30000002c0000305000009bc000001a000008740000024000006580000014000007240000311000000ac00000410000061400000d30000079000003810000006c000035d00000110000001300000d9800000ed0000079c000023d00000af000000710000088800003ce00000f0c000022a000005940000206000003f800002e4000003f800002ff00000ab800000070000045000002f500000d34000005700000308000014e000002d400002c70000014800002b000000cec000020b00000064000021a0000062800002d30000014000000260000098c000009300000c54000029900000614000001c0000040800003cb00000994000013c000004c800001dd00000a2400000ca00000ed8000020b00000ac80000165000000d8000010500000e3000000180000064800002a200000ee000000080000066c000024900000f1800000a4000001540000240000004e800001500000061c00001550000045c000021b000006fc00002a500000608000032700000788000025900000468000005f00000730000008d00000a68000007f00000d2400003ca0000096c0000283000002dc00000e000000ca4000039400000c2c000026d00000860000015200000f5400000600000017000003560000093400000a500000be8000003a0000069000002b80000081c00000ab00000c980000174000005b4000007b000005fc00003560000040000000aa0000034c000027300000c4c000011b00000c00000009100000a000000143000002a4000013700000f14000002d00000290000000800000df00000184000008b000003a90000043800001d200000b48000008d00000d0800001950000081c000003c00000a8c000031d00000b1800002ad000004d800001b00000039c0000169000008c800002e100000490000018800000074000032100000400000028300000bd000002f40000059000001b30000022400002890000031800002b6000000f400002db00000dbc00000ca00000c4c0000081000008440000204000003e800001f900000a10000036c00000d2c00000550000094800002380000098c00003870000019c000014e000009ac00001c9000003f4000024100000d0000002540000088c000007700000f44000021700000398000023c0000076800001fe00000ca8000007c0000082000001f00000079000002dc0000073c000020600000e40000021a00000c0c00003d0
private def R_491 : ℕ := 0xe00000334000032600000e2c00000b600000680000019d000008a00000144000006a4000038f00000e30000025f00000a54000011a00000d6000003cb000003a000000210000016c000002600000b30000027400000dac00001bf000007b0000003900000d3c0000058000006a400003c5000003b80000179000003840000271000001b8000039600000268000018400000e0c000023d00000b20000023b00000a9800000a400000e80000019900000bac000006400000a180000246000004e8000019b000000d800003ca0000032000000a700000994000013e00000bb80000015000006f4000022600000a8000001f900000f04000036100000b8c00000bf0000023000003d30000001000000d500000954000021e0000020800002c000000df4000020b000005ec00003a10000038000001a7000009c0000033500000da4000037600000bbc000003300000674000009e00000068000005b00000b800000266000001f000001a9000001a400001ea0000099c000020600000bbc0000123000005e000001da0000075400002a500000b5400002ff0000062400000890000022800000910000016c00002890000061000002a300000d9c000037f000003e800003840000031000000c300000448000036e000007bc000016e000009b0000035d000004640000127000000dc00002a4000007e400002190000092c000035b00000c5800003aa0000037800002fe0000037800000ed00000a6c00002a5000002bc000038e000008cc0000075000003dc000020c00000204000020300000d54000006c00000abc00001f900000e08000039900000484000022600000614000001e00000e7000002f200000988000014a000004d800002890000017c00003cb00000d0000001c200000d8400003c500000d4000002c5000003c4000028200000a68000033700000d4800000d100000e5000002950000025c000020500000e30000002300000534000032400000978000021b00000dbc00001b20000025400002e000000a20000002b00000cd8000004600000dd4000019c00000c8400001d0000004c400000fa000006d8000006f00000c6c00003cd00000d5400002b8000004a800000c0000007a400001bc00000728000011b0000059800000fb00000040000002200000eb00000169000002f800001230000052c00000a00000035c00002ee00000ad4000008b00000de800003b4000001e400001fa0000036400002180000054000001ce000001f80000062000004f400002c60000087c0000035000006d0000024800000d2000000e800000dd0000021400000710000023d0000087800001cf0000083c00002080000035800002fa0000003800000d1000009e0000027300000b2c000002e0000093c00002e60000030c000017b00000f4c000003900000de400003bb0000061800000e600000460000011400000c3800002e5000005e800002d40000027c000036400000c5c00001720000075c00000cd00000df00000141000007c40000112000005c8000031b000004ac000034100000844000007200000f180000231000005f000003180000017c00001a500000afc0000014000007c800003d300000be8000038f00000b7c0000081000003cc00002a1000000f00000342000006c0000012a0000054c000019300000e580000006000001b400002b200000f04000001700000724000020600000918000010b00000e180000274000002cc00003950000039000002c200000180000004900000b1c00001cb00000b4400001f00000043000001a30000042000000ed00000f2800002f9000006ac00001e300000d1c00000f90000039400003af000003fc00002fb00000320000030a0000019c000029900000cf4000014c000002300000195000000dc000010500000b4000003a800000c0c000028e000003f4000032c00000270000031a0000086400001bc000000f400003b800000168000008c000002dc00000360000017800000f7000002e800002d50000047800003690000081000001ef0000072800002be00000c24000011a000002240000254000005fc00000c000000d54000014500000394000038d00000304000038800000964000006000000e48000037c0000022c00002c50000046800001d100000e580000026000004a40000263000009ac00000b8000002b000000ec00000d040000326000007440000064000009fc000007100000d4800003a50000004c000013d0000053c00001fc00000200000030c000005e40000151000008bc000002d00000054000017c00000d34000009e000000680000063000000ec00003510000061c000009400000754000027200000bd8000033700000c44000004100000a1000001510000024000000e5000007d4000037700000ea8000001400000a5c00002920000034400000e200000ec000001d90000010c000010700000e6800001ed000004d8000015100000ca400000a6000001c4000031900000404000021b000003340000360000006e800001cf00000f4400002780000088000003440000084c00003a5
private lemma chk_491 : checkWitness 491 Q_491 R_491 = true := by decide +kernel
private def Q_509 : ℕ := 0x400003f900000fe400003f500000f9400003a1000009c400000e80000099400000c100000bdc00002830000040c00000fd000006a000000fd0000072800001b700000d300000004000001e00000176000000a800001ba00000e64000032b00000640000028000000ed000002e800000eb800002fa000006fc00003ad000003f800001ff0000012400000ab00000cac00001bd000007bc00002de0000012c000037900000cd400003af000002ec000027d00000b5400002ed00000e2800002a3000003b800000ae00000a9400000f800000d780000087000006f8000024400000368000035a00000b9000000a900000434000023900000ed400003b300000178000021400000518000000d0000039c000000500000f8000000510000041400003c8000001300000224000004b0000004500000ed8000006800000a0c00000d50000004c000023e0000061c0000394000005d4000034d000000a400003040000097400001dc00000d6000003a10000002c00003da0000019000002d40000029c00001a7000005a0000028100000af8000038f0000033c000022a00000f84000010f00000bac00000ec00000f1400000ef000005c800002580000037c000023500000454000017f000006f800000b60000046800001a20000072000002eb000008a400001a1000008e400003250000046800003e90000016400000ce00000f0c00001c00000002c000020200000be800001fc000008c800001f600000b70000002e00000a1400003d200000c24000005000000420000038000000b4000002320000021000002ea00000b8400003a70000015c000018400000db4000023000000704000001300000de800003e100000e0c000014b00000ab400000cb00000dc8000034d00000048000004200000a40000027500000b6400000b200000904000023b00000d70000021800000a6000002590000072c00001f300000888000038a0000040c000022900000d18000030b00000418000003b00000f5400000e900000fd800000e3000007b00000240000008c4000010800000614000026800000c3c0000103000004f0000032000000150000032400000edc00000e300000f5800001f700000d78000013400000c4c000006700000b0c00001f0000009040000084000006a0000024200000be400000a100000db00000081000002e8000023c00000ba400002e40000057c0000259000001940000134000001f8000024d00000c7400003e200000fa0000023b000004f0000000c0000049800001c400000b2c00000fd00000078000011d00000bc40000399000000480000141000009440000007000009a8000022f0000008800002370000082c000038c00000a0400000fd0000055c00002c4000006e400002c200000fd000003f600000bac00003d80000077000001bd0000020000001e3000000a8000020f00000388000009f00000a9800000c90000091c0000112000001e8000032b000000fc00000f100000f88000031d00000efc00002e80000090800003c8000006f000003c00000026c00003e200000eb800000d80000017000003aa000003f000001e500000a14000036100000528000020100000b6000000140000053000001b700000e3c00003080000022c000027a00000f3c0000289000001e8000039100000e1800001ff000008c00000346000007e80000241000007ac000036100000e18000008100000eb800000e10000014800002df000004a40000235000009c000001be00000790000036700000d8800002b6000008e80000181000004f000000ef000007cc000012700000f2400002ed00000d5400002c90000097800001fd0000089400000250000000c00000dd0000031000000f800000b1800000950000055400000600000069c000031400000bd000001c600000b3400000bd0000098c000017300000b0c000009300000658000007000000cb800001590000091c000003a00000c9800000ca00000af400003d4000002a800000b0000004e4000020f00000648000005800000084000038e000001a8000004100000ed0000035200000a68000015100000fe800001fe000005bc00003510000012000001c7000002a4000026b00000950000028a00000468000026e0000070c00001a400000b68000025700000498000020f0000026000003a0000006a000002d1000001c0000018300000e8800000920000009000003bb00000e18000029b0000043c000006e000005d000002fd00000850000000200000dcc00003f40000090400001f90000097000002bf00000800000029900000b8000000a600000598000013e00000298000007400000ac000002e400000dac00000bf0000004000002c500000dc800001b4000005e4000019a00000c9c0000218000000c4000036f0000044000000df00000f240000227000008b4000037c000001bc000006e00000e14000035500000b4800001f6000009e800003db00000148000003000000658000036200000fb80000057000009fc000027400000ae800000e1000000a8000033d00000cc8000037700000638000015300000ad8000032700000760000007100000f24000000d00000f84000033800000e9000001710000053400002e80000085c00003ea0000073800003f0000008200000149
private def R_509 : ℕ := 0x16900000cf000003910000053400002690000077800003ab00000fdc000039c0000068c00000ab00000ce00000280000006f000000a900000520000032300000a2c00003f500000198000022600000fe000002bc00000c700000372000008a400000de00000b34000003c000001400000215000004f800003a0000008700000244000000d8000031700000a3c000004000000cb8000005200000cb000001a800000c7c000038900000090000026d0000025c000020300000c74000008300000410000021f000002ac00000e200000798000019500000214000001800000b000000307000000b400003c4000005800000331000004f400002f10000074c000017c00000560000021b000006e800003df00000130000007800000af000001ee000008f4000015a000000a800001e600000c1400002ec0000079400001ad000005c000002d50000067800002b4000008b8000007c00000c9000002220000025c00002e100000ecc000037400000598000033500000ae000000ff00000ed400000ae000005fc00000620000045000002c3000007780000249000003e000000250000070400003f300000938000018a0000046000002e20000056c00001440000025c000021e000001a8000035a000000f800001550000086800003dc000003d800003ca00000504000011f0000004400000a1000004c400003cb000009d00000213000002c8000016700000dec000000600000ad800002270000075c000011400000c0800000c400000260000002700000d7800002100000040c00001920000046c000001900000310000011e00000eb000000cf00000ae0000018f000007b000000a500000f0400001fe0000094c000013600000a5800000b90000054000003210000007400002e8000002fc0000240000002c8000039100000964000027000000f680000055000005a000001e4000005c800000fd000002dc00000aa0000068000002bb00000668000038f00000620000004500000ab8000015b000008c4000027800000434000009a00000a24000012400000b98000008700000720000001900000a3800001540000028c000010500000afc00003b200000b44000039000000120000029700000d5400002e9000007a8000020c00000388000029300000fbc000026900000a10000023c00000c5c000033b00000b940000388000003e400002980000052c000006500000cfc0000300000000c000000710000026400002f500000c70000021000000580000027c0000059800000900000085000000e40000052000003b500000f9c000031e00000a4c00002fa00000854000006c00000fc400002570000020800000a2000009e8000028e0000020400000be00000a9800002fe00000f1000001e40000098c00001f200000bb400000ca000007d0000015500000c9c00002e400000ce40000232000003b8000002000000b7c00000a400000718000021d0000032000002720000086c00000c2000004d4000010100000c5c00003460000037400003780000039c000019300000f4c000002100000ea400001270000041c000012e00000bf0000009600000fd0000020600000f800000295000007e4000029b00000bc4000009d0000047c000039b0000002400001af00000638000010c000003f4000024e000002540000121000000bc000018c00000ac000000ec00000afc000001e00000480000004c00000d64000018b0000013c000036d000009dc000026a000003e40000158000003cc000014a0000054000001e700000d6800002590000029000000a500000a7000002fb00000eec000014600000d48000023f0000046c00001930000017c000005200000da0000012300000b2c000020f00000808000008d00000fac000010d000008e000000dd0000044000003f90000024400002270000055c00003ef000007f0000002a00000c5c00003420000006000001dd000001280000197000007200000374000006dc00001c70000024400002d700000bc800001a00000048400001940000067c000031800000460000024d000002e400000e10000096c00002870000072c000013c00000d14000014a0000027800001bb00000ef0000001400000db0000030e000002a80000147000008ac000020f00000270000037500000b1800001f5000000e0000036700000048000017a0000085c000031f00000828000035700000688000014100000c00000029a0000095c0000347000001bc00003b100000094000028e00000b6400000180000084c00003a70000063c000037c00000c4000003b300000d04000037b00000f80000016900000ec00000251000009fc0000048000004f0000013c00000a34000017700000e6c00000bc00000c900000335000000e00000298000004600000017000004a400000770000059800000d0000005e800003170000036400001520000031c000031c00000fb4000001400000dc000000d200000438000002f0000077c000007300000c44000010300000de4000018600000e6c000031000000c1000001ec000000a000000f90000032000001f00000042800002a7000007e4000037b00000e34000026100000bb800003e900000914000010700000c3400003b300000ecc00002590000017400001520000054c0000317
private lemma chk_509 : checkWitness 509 Q_509 R_509 = true := by decide +kernel
private def Q_593 : ℕ := 0x400004a100001284000049d00001234000044900000c64000023800000ea8000047a000006e0000038b000008f8000037800000658000012700000034000043d00000cb4000020600000560000007400000dec00003670000041800004a2000009d8000042900000988000003c00000f5000002f3000000d800002be0000128000003850000101400001bc000000480000371000010a400003e5000003240000383000000ec0000263000007c800001dd0000070c000027100000f5800000ad00000d10000008e00000f08000028600001238000000f00001064000023700000e00000020900000e4c00004340000040800003d300000fe0000035d00001094000018e000003f400003cb00000e40000020e00001018000029500000870000039b0000118c000013900001178000031300000030000048500000108000031b000006e4000020b00000e900000047000006b000003ca000002c0000014a000007a800000c800000790000031900000bf000003640000058400003700000001c0000435000006ac0000168000000b8000008500000f3400003f30000012400001db00000468000035200000be000002db00000b7800002ab000002d8000025000000698000028800000230000046400000fd000001a400000164000009b00000bd8000004100001048000015900000078000045d0000004000000890000099800004670000108000000d40000038400001a500000338000000e000005e0000046200000418000031c00000270000012200000e2400003f40000016000001420000056c0000151000001b8000007700000b2000000da00000dbc000001b0000037400002c800000dc8000040300000604000028100000a980000162000011b000002fa000009a800000d20000081c000027500000780000029c00000020000029800000fdc00002b300000d9800003bc00000864000020b00000cdc00003040000046400001a700000cc40000338000010d8000046300000934000042c00000b1800001700000055400002a00000089800001c400000cd8000035c000000480000320000008d000003ba00000288000000200000b78000044300000414000010600000190000036900000f14000025e0000107400001ea000001d400000e600000bd800003d900000ce400001310000045c0000318000005c400003ad00000c48000018c00000ff800003ce0000058800000490000076400003de000001a0000000f0000052000002280000041000000260000074800000de0000096c000038100000f0c000006d0000003000003f100000b0c0000006000006a800000af00000550000024900001124000042f0000006c000045400000d080000074000007a000003f60000097400000e90000009c0000256000008c8000028200000488000028c000005d000001c900000e7c000006d00000cc800000e600001148000025f000001080000439000003fc0000028000006140000278000009d800001560000066c00003dd00000bf4000026200000460000031200000db8000006f00001120000041200000434000043f000004c000003350000086000002c200000d3400002a1000011cc00002e50000079800003c2000003c400002d9000006e0000004a00000d5c000043a0000119000003b800000130000008400000c1000001c40000042000000a10000037c000045300000654000019200000ee40000312000006d0000007d00000c1400002690000063400001b0000003f000002fa00000be800002c5000008fc00001f40000023c000001200000cd00000286000012800000408000002a400003a20000016c00003a500000e04000018b000009a400001b000000a34000039c00000ddc000002800000e8800004450000000c0000108000000bc00001b100000c7c000000c0000026c000021c00000564000032a0000024c000047c000004bc00002380000066400001fd00000144000027000000918000008700001238000015f00000d800000441000000e000001b30000023c000005000000d4000002920000110c00001bc0000093c00003ea000011a400002920000105c0000093000003dc000044400000984000034a00000218000042000000b3000002e300000ca400002490000112800002a000000d7c000029c00000e48000002400000b8c00004a0000008ec0000160000007040000272000004240000010000004d4000040700000904000049d00000d9000000de0000057800003ee00000044000002c00000f6000000fa0000058c000013d000000ac000008000000b4000000da00000670000023c00000920000041400000880000005000000634000036c0000118c00002a1000004c4000031e000002d800002e9000011c0000010a0000031c0000047000001dc000025300000164000027e00000f74000026e00000b4400003d500000508000007f00000930000024e00000d6000003de00000f68000012c0000104c000037500000f0c00000380000000400000c9000006e400003a000000fa800002210000112c000027c0000012800002a40000028c000018100000c94000020000000b3c00002140000079c00001cc0000118400000cf000009d8000002300000514000046200000828000019d0000124400000e400000e9c000009100000d60000005a000002c400000c300000ce4000028f0000071800003fe000006bc000009f000002a0000000500000ef4000024a0000072800003bd0000122c000018d00000bc4000016300000e84000000300000d9000003050000099c000031500001238000014e000007c000002c3000006e4000015600000f9c000014e0000043000003e6000000ac000005f00000ee40000458000005cc000000f0000024400002340000068c000037500001134000033600000c3800003c10000034800002ca000009d400002eb00000c08000009900000a78000047300000e3000000a8000010a4000007a00000040000047d00000670000046300000a4400001250000059c00000370000121c00000f6000004d4000032100000ce000003dc00000a5000001d4000011080000378000004200000078
private def R_593 : ℕ := 0x3b30000104c0000353000003cc00001b9000007f4000022b0000012c0000074000004b400001a20000121c000016f000010300000494000008a80000239000011ec0000260000000440000301000011dc0000418000002b4000016100000b1400003d00000037000001f600000fdc000004000001148000043100000d74000006d00000e8000003520000004c000028c00000448000044000000c3400001110000104000002a80000040400001b9000009e0000013e00000470000001f0000023400002a0000006b000001fa000008bc00003e50000016c000033e00000dc800003440000077c000046f000007cc000030200000a40000044000000ad000001ee000010b4000040400000c8c0000104000005e80000129000000280000268000009bc000013600000da4000010f0000123400003690000115c00001cc0000092c000009800001254000003800000c0c00003650000103800004030000013400001f00000070400003d5000006c0000008000000a94000024c0000114000002b500000990000008200000bf000002f500000edc00004950000060000002b70000074000000670000042c00003bb0000074800001e6000012600000151000004600000396000011f400002a900000ef400002230000001c00003010000021000002b40000043800001ff000008e0000044b00000b7800003f90000027c00002b00000101c000018700000c5c000018800000154000009b000009880000407000010f0000017b0000053c000022300000a480000117000009e00000409000005a4000034e000010bc00002fa0000019000000f10000085800000c9000002880000450000011f400003540000059800001d5000009d8000024300000ddc000034100000d88000032e000006c4000006300000ba00000406000011a00000374000006e8000009d000001d4000032f000005f4000027100000b9400000ce000010d8000038400000fe800000d400000b8000002c80000056c00000b400000eac0000249000005dc00003b600000f34000002d0000014c000025000000d3400001e900000150000049200000ab000004430000069c00003db000001dc00003ad000005e000003c20000081400002e2000002ec00003d90000103800003e8000007400000308000002ac00003c000000e8c000003300000440000023d000003bc000049c00000d88000033000000f8000002c8000005c000003da00000fa0000008900000ad0000020e00000120000048200000bd800002eb00000b5400001e500000f5800002a600001178000027600000e5c000039e000003e400004760000014000002210000012000002c00000092c000043700000c38000040400000874000023b00000f7c00002750000045800001fa000008c4000022000000df0000017a0000113400003f40000108000001a900000dc8000048c000009cc000015800000818000015b00000c28000024c00000b20000007800000884000041d00000a900000260000007b400003a600000d9c000010d000002e8000024600000a6c00002250000025400000bd00000f0400000f30000098c000030c00000010000004a000006c800003d800000cdc0000480000003b800002c5000004b800003800000002400001eb000005c4000022a00000cd80000094000011500000060000010c80000131000011a0000007e000009b000003ca0000073400000d4000009d0000007a0000086c000014d00000e08000008900000b38000032100000010000019100000dec0000028000011e400003820000054000000530000100800002e70000100c00003630000048800000450000014c000043300000d6400000c40000028800002ec00000604000029e000007a400001a8000007e400003ac000011ec000039600000dbc000034e0000079c000038a00001280000007700000458000017500000d4c000037900000fbc000016d00001158000019c0000101c00001790000016400000180000109c000028900000e4400002910000036c000008800000f08000042500000580000040a00000488000028300000d60000010900000de800001fa000009ac00000b10000000400001c20000035400001460000072c00003b0000010780000202000005740000062000000c800002ee00000b8000000cb000009c0000045900000ccc000049b0000023800000e900000cac000018500000e4000000c500000da4000041100000d6000002ee00000228000027a000000c4000029e00000618000020b000011b400003c200000288000037c0000079c000014700000650000006c000007540000498000007e000001770000105c0000482000002e8000039200000688000039500000434000032900000258000024d00000088000039d00000b640000171000006d80000020000007ac0000088000010a4000030a000010f40000108000010ec000026900001268000037e0000125c000026900000160000035d000009a800000d9000000e4000000800000564000015d000010e8000013700000e4c00002a800000c9c00002b6000011a0000038d00000600000017500000c4800001e500000f8c000029500000ea00000116000006880000289000002bc00003de00000b64000027a00000ca400001ec000007cc00004030000111400003b7000005a4000044100001050000043d000011440000002000008f800001a6000008fc00003f30000067c00003210000026c000007d0000062c00000a5000010a000003d8000009f4000020700001020000005000000454000026100000f80000002a00000d1000001c900000e1800002b10000007c000047d000009ac00003330000083c000034a00000eb800000c3000009800000117000000200000202000005d0000041e00000e08000025c000008fc00002d50000122000000e9000002d000001a50000082400002b300000498000025d0000086c000026a00001088000005900000434000000a00000c0c0000381000007c8000021b000004a000000600000100c0000375000002d0000008c0000039c00002d00000015400000580000014000002cf000008340000406
private lemma chk_593 : checkWitness 593 Q_593 R_593 = true := by decide +kernel

private lemma exists_witness (n : ℕ) (hlo : 313 < n) (hhi : n ≤ 626)
    (hpn : n.Prime) (hp2 : (2 * n + 1).Prime) :
    ∃ Q R, checkWitness n Q R = true := by
  have hrow := List.all_eq_true.mp sg_list_313_626 n (List.mem_range.mpr (by omega))
  simp only [show ¬ n ≤ 313 by omega, decide_false, isPrimeB_of_prime hpn,
    isPrimeB_of_prime hp2, Bool.not_true, Bool.false_or, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Q_359, R_359, chk_359⟩
  · exact ⟨Q_419, R_419, chk_419⟩
  · exact ⟨Q_431, R_431, chk_431⟩
  · exact ⟨Q_443, R_443, chk_443⟩
  · exact ⟨Q_491, R_491, chk_491⟩
  · exact ⟨Q_509, R_509, chk_509⟩
  · exact ⟨Q_593, R_593, chk_593⟩

end OeisA006318B

open OeisA006318B

theorem OMA.solution : OMA.R_oeis_a006318_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hpn hp2 _
  have : Fact (2 * n + 1).Prime := ⟨hp2⟩
  obtain ⟨Q, R, hchk⟩ := exists_witness n hlo hhi hpn hp2
  exact not_dvd_of_checkWitness hlo hhi hchk
