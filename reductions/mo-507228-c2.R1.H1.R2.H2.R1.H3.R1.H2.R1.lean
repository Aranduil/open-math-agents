import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1

-- Scott Patterson with OpenAI Codex, adapted from SunReduction and SunBlock
-- in sun-consecutive-lcm at 5cb1ddc.
/-!
For lengths 19 through 22 a site can use its factorial capacity and,
if no short prime has a strict maximum there, the common free modulus.
The latter divides the product of the other entries by a carry argument
in the binomial coefficient attached to the block.
-/
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1

theorem product_identity {k r : ℕ} (hr : 0 < r) (i : Fin k) :
    (r + i.val) * (∏ j ∈ univ.erase i, (r+j.val)) = k.factorial * ((r - 1) + k).choose k := by
  rw [Finset.mul_prod_erase _ (fun j : Fin k => r + j.val) (mem_univ i)]
  rw [Fin.prod_univ_eq_prod_range (fun j => r + j),
    ← Nat.ascFactorial_eq_prod_range, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.sub_add_cancel hr]

private lemma two_multiples {k r q : ℕ} {i j : Fin k} (hij : i ≠ j)
    (hi : q ∣ r + i.val) (hj : q ∣ r + j.val) :
    ∃ s : ℕ, 0 < s ∧ s + q ≤ k ∧ q ∣ r + s - 1 := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hq := Nat.le_of_dvd (show 0 < r + j.val - (r + i.val) by omega) (Nat.dvd_sub hj hi)
    exact ⟨i.val + 1, by omega, by omega, by rw [show r + (i.val + 1) - 1 = r + i.val by omega]; exact hi⟩
  · have hq := Nat.le_of_dvd (show 0 < r + i.val - (r + j.val) by omega) (Nat.dvd_sub hi hj)
    exact ⟨j.val + 1, by omega, by omega, by rw [show r + (j.val + 1) - 1 = r + j.val by omega]; exact hj⟩

private lemma carry {n k s q : ℕ} (hs : 0 < s) (ht : s + q ≤ k)
    (hd : q ∣ n + s) (hq : k < 2*q) : q ≤ k % q + n % q := by
  have h : q ≤ n % q + s := by
    by_contra! h'
    have e := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show s < q by omega), Nat.mod_eq_of_lt h'] at e
    omega
  rw [Nat.mod_eq_sub_mod (show q ≤ k by omega),
    Nat.mod_eq_of_lt (show k - q < q by omega)]
  omega

private lemma carry_factor {r k s p e : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hs : 0 < s) (ht : s + p^e ≤ k) (hd : p^e ∣ r + s - 1)
    (hq : k < 2*p^e) :
    0 < (((r-1)+k).choose k).factorization p := by
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at ht hq
    omega
  have hde : p^e ∣ (r - 1) + s := by rw [show r - 1 + s = r + s - 1 by omega]; exact hd
  let b := Nat.log p (r - 1 + k) + e + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (r - 1 + k) < b by dsimp [b]; omega)]
  apply Finset.card_pos.mpr
  exact ⟨e, mem_filter.mpr ⟨mem_Ico.mpr ⟨he, by dsimp [b]; omega⟩, carry hs ht hde hq⟩⟩

/-- If h*d divides the factorial for every h up to half the length,
then every prime below k occurs to sufficient order in the complement. -/
theorem short_bound {k d r p : ℕ} {i : Fin k} (hr : 0 < r) (h : ∀ p : ℕ, p.Prime → p < k →
      ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial)
    (hp : p.Prime) (hlt : p < k) :
    d.factorization p ≤ ((∏ j ∈ univ.erase i, (r+j.val))).factorization p := by
  obtain ⟨j,hji,hmax⟩ := h p hp hlt
  let e := (r + i.val).factorization p
  have hi : p^e ∣ r + i.val := Nat.ordProj_dvd _ _
  have hj : p^e ∣ r + j.val := (Nat.pow_dvd_pow p hmax).trans (Nat.ordProj_dvd _ _)
  obtain ⟨s,hs,ht,hd⟩ := two_multiples hji hj hi
  have lower (a : ℕ) (ha : p^a ≤ k/2) :
      a + d.factorization p ≤ k.factorial.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), pow_add]
    exact (mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd _ _)).trans
      (hD _ (pow_pos hp.pos _) ha)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  have heq : e + ((∏ j ∈ univ.erase i, (r+j.val))).factorization p =
      k.factorial.factorization p + (((r-1)+k).choose k).factorization p := by
    have eq := congrArg (fun a : ℕ => a.factorization p) (product_identity hr i)
    change ((r + i.val) * (∏ j ∈ univ.erase i, (r+j.val))).factorization p = (k.factorial * ((r-1+k).choose k)).factorization p at eq
    rw [Nat.factorization_mul (by omega) hco.ne', Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne', Finsupp.add_apply,
      Finsupp.add_apply] at eq
    exact eq
  by_cases hb : p^e ≤ k/2
  · have := lower e hb
    omega
  have hc := carry_factor hp hr hs ht hd (by omega)
  have h1 : 0 < e := by
    by_contra! he
    rw [show e = 0 by omega, pow_zero] at ht hb
    omega
  have h2 : p^(e-1) ≤ k/2 := by
    have hmul := Nat.mul_le_mul_left (p^(e-1)) hp.two_le
    rw [← pow_succ, Nat.sub_add_cancel h1] at hmul
    omega
  have := lower _ h2
  omega

/-- The criterion suffices at every free site in every positive block. -/
theorem universal_of_multiples {k d : ℕ} (hm : d ∣ (k-1).factorial)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial) :
    ∀ r : ℕ, 0 < r → ∀ i : Fin k,
      (∀ p : ℕ, p.Prime → p < k →
        ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p) →
      d ∣ (∏ j ∈ univ.erase i, (r+j.val)) := by
  intro r hr i hi
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hm (Nat.factorial_pos _)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hlt : p < k
    · exact short_bound hr hi hD hp hlt
    have hle := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
    have hzero : (k - 1).factorial.factorization p = 0 :=
      Nat.factorization_factorial_eq_zero_of_lt (by have := hp.pos; omega)
    exact hle.trans (hzero.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime d hp).le.trans (Nat.zero_le _)

private lemma half_dvd (k : ℕ) : (Icc 1 (k/2)).lcm (id : ℕ → ℕ) ∣ k.factorial := by
  apply Finset.lcm_dvd
  intro h hh
  obtain ⟨ha,hb⟩ := mem_Icc.mp hh
  exact Nat.dvd_factorial (m := h) ha (by omega)

/-- The lower envelope for free complementary products. -/
theorem free_divisor {r k : ℕ} (hr : 0 < r) (i : Fin k)
    (h : ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
         (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id) ∣
      (∏ j ∈ univ.erase i, (r+j.val)) := by
  refine universal_of_multiples (Nat.gcd_dvd_left _ _) ?_ r hr i h
  intro x hx hy
  have hv : x ∣ (Icc 1 (k/2)).lcm (id : ℕ → ℕ) :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hx,hy⟩)
  exact (mul_dvd_mul hv (dvd_refl _)).trans
    ((Nat.dvd_div_iff_mul_dvd (half_dvd k)).mp (Nat.gcd_dvd_right _ _))


def H1 : Prop :=
  let k : ℕ := 19
  ∀ n : ℕ, k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ i.val.factorial * (k-1-i.val).factorial ∨
        (a i ∣ Nat.lcm (Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id))
          (i.val.factorial * (k-1-i.val).factorial) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd (k-1).factorial (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i)*r + (∑ i, a i*i.val) = n

def H2 : Prop :=
  let k : ℕ := 20
  ∀ n : ℕ, k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ i.val.factorial * (k-1-i.val).factorial ∨
        (a i ∣ Nat.lcm (Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id))
          (i.val.factorial * (k-1-i.val).factorial) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd (k-1).factorial (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i)*r + (∑ i, a i*i.val) = n

def H3 : Prop :=
  let k : ℕ := 21
  ∀ n : ℕ, k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ i.val.factorial * (k-1-i.val).factorial ∨
        (a i ∣ Nat.lcm (Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id))
          (i.val.factorial * (k-1-i.val).factorial) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd (k-1).factorial (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i)*r + (∑ i, a i*i.val) = n

def H4 : Prop :=
  let k : ℕ := 22
  ∀ n : ℕ, k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ i.val.factorial * (k-1-i.val).factorial ∨
        (a i ∣ Nat.lcm (Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id))
          (i.val.factorial * (k-1-i.val).factorial) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd (k-1).factorial (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i)*r + (∑ i, a i*i.val) = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1.H2 := by
  intro h19 h20 h21 h22 k n hk hi hn
  have all : ∀ n : ℕ, k.factorial ≤ n →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ i.val.factorial * (k-1-i.val).factorial ∨
        (a i ∣ Nat.lcm (Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id))
          (i.val.factorial * (k-1-i.val).factorial) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd (k-1).factorial (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i)*r + (∑ i, a i*i.val) = n := by
    rcases (show k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 by omega) with rfl|rfl|rfl|rfl
    · exact h19
    · exact h20
    · exact h21
    · exact h22
  obtain ⟨r,hr,a,ha,hm,hs,hz⟩ := all n hn
  refine ⟨r,hr,a,?_,hm,hs,hz⟩
  intro i
  refine ⟨(ha i).1,?_⟩
  rcases (ha i).2 with d|⟨d,f⟩|⟨_,d⟩
  · exact d.trans (OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1.slotCap_dvd_W i)
  · exact d.trans (Nat.lcm_dvd (free_divisor hr i f) (OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1.slotCap_dvd_W i))
  · exact d.trans (Nat.gcd_dvd_right _ _)

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1
