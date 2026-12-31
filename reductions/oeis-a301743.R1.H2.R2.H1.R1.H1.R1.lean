import OMAReductions.R_oeis_a301743_R1_H2_R2_H1_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# A301743. Significant-part density from sub-linear trailing zeroes and a quadratic Cesàro budget

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The significant-part decomposition target is from
`OMAReductions.R_oeis_a301743_R1_H2_R2_H1_R1` (PR #400491), building on
@bjquinn (PR #385781).

Reduces `OMA.R_oeis_a301743_R1_H2_R2_H1_R1.H1` (many post-seed terms in
`[12, Q^2)` with significant part in `[10, Q^2)`) to two scale-free,
mutually independent hypotheses:
1. `H1`: sub-linear trailing-zero exponent (`v10 (a n) = o(n)`), which
   caps the count of single-nonzero-digit terms (`sig (a i) < 10`) in
   `[12, M)` at `o(M)` via `(d, t)` counting.
2. `H2`: a quadratic Cesàro bound on the zero-stripped significant parts
   `sig (a i) = a i / 10 ^ v10 (a i)` with ANY constant `C`
   (`∑_{12 ≤ i < M} sig (a i) ≤ C * M^2`; empirically `≈ 2.62 * M^2`
   through `M = 10^6`).

Applying Markov's inequality on the shorter prefix `[12, M)` where
`M = Q^2 / (2 * C)` bounds `#{i ∈ [12, M) : sig (a i) ≥ Q^2} ≤ M / 2`,
while `H1` bounds `#{i ∈ [12, M) : sig (a i) < 10} ≤ M / 4 + 9`.
The remaining `≥ Q^2 / (8 * C) - const` terms all lie in `[12, Q^2)` with
`10 ≤ sig (a i) < Q^2`, beating `10 * Q * R` once `Q / R = (b / (b - 1))^k`
exceeds `160 * C`.
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H1_R1_H1_R1
open OMA.S_oeis_a301743
open scoped Classical

private theorem pow_ten_v10_dvd (x : ℕ) :
    10 ^ min (x.factorization 2) (x.factorization 5) ∣ x := by
  let t := min (x.factorization 2) (x.factorization 5)
  have h2 : 2 ^ t ∣ x :=
    (Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd x 2)
  have h5 : 5 ^ t ∣ x :=
    (Nat.pow_dvd_pow 5 (min_le_right _ _)).trans (Nat.ordProj_dvd x 5)
  have hcop : Nat.Coprime (2 ^ t) (5 ^ t) :=
    Nat.Coprime.pow t t (by decide : Nat.Coprime 2 5)
  have hmul : 2 ^ t * 5 ^ t ∣ x := hcop.mul_dvd_of_dvd_of_dvd h2 h5
  simpa only [← mul_pow, show (2 : ℕ) * 5 = 10 by decide] using hmul

private theorem sig_mod_ten_ne_zero {x : ℕ} (hx : 0 < x) :
    (x / 10 ^ min (x.factorization 2) (x.factorization 5)) % 10 ≠ 0 := by
  let t := min (x.factorization 2) (x.factorization 5)
  have hdvd : 10 ^ t ∣ x := pow_ten_v10_dvd x
  intro hmod
  have h10y : 10 ∣ x / 10 ^ t := Nat.dvd_of_mod_eq_zero hmod
  have hsucc : 10 ^ (t + 1) ∣ x := by
    obtain ⟨k, hk⟩ := h10y
    refine ⟨k, ?_⟩
    have hx_eq : 10 ^ t * (x / 10 ^ t) = x := Nat.mul_div_cancel' hdvd
    rw [pow_succ, Nat.mul_assoc, ← hk, hx_eq]
  have h2 : 2 ^ (t + 1) ∣ x :=
    (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) (t + 1)).trans hsucc
  have h5 : 5 ^ (t + 1) ∣ x :=
    (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) (t + 1)).trans hsucc
  have hle2 : t + 1 ≤ x.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp h2
  have hle5 : t + 1 ≤ x.factorization 5 :=
    (Nat.prime_five.pow_dvd_iff_le_factorization hx.ne').mp h5
  have hmin : t + 1 ≤ t := le_min hle2 hle5
  omega

private theorem bernoulli_nat (r n : ℕ) : (r + n) * r ^ n ≤ r * (r + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc
      (r + (n + 1)) * (r ^ n * r)
          = (r * (r + (n + 1))) * r ^ n := by ring
      _ ≤ ((r + 1) * (r + n)) * r ^ n := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (r + 1) * ((r + n) * r ^ n) := by ring
      _ ≤ (r + 1) * (r * (r + 1) ^ n) := Nat.mul_le_mul_left _ ih
      _ = r * ((r + 1) ^ n * (r + 1)) := by ring

/-- Sub-linear trailing-zero exponent: `v10 (a n) = o(n)`. -/
def H1 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    ∀ M : ℕ, ∃ N₀, ∀ n ≥ N₀, ∀ t, 10 ^ t ∣ a n → M * t < n

/-- Quadratic Cesàro budget on the zero-stripped significant parts
`sig (a i) = a i / 10 ^ v10 (a i)` with any constant `C`. -/
def H2 : Prop :=
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0::v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1,109,878,8,6,14,20,3,4,2,37,63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i+1)) n = digitStr a (n+1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n+1) ∧ (∀ i ≤ n, a i ≠ a (n+1)) ∧ C r (a (n+1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n+1) ≤ x) →
    ∃ C : ℕ, ∃ N₀, ∀ M ≥ N₀,
      ∑ i ∈ Finset.Ico 12 M,
        a i / 10 ^ (min ((a i).factorization 2) ((a i).factorization 5)) ≤ C * (M * M)

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2_H1_R1.H1 := by
  intro hsub havg a seed law b hb K
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  let sig := fun x : ℕ => x / 10 ^ v10 x
  obtain ⟨C0, N2, hN2⟩ := havg a seed law
  let C1 := max C0 1
  have hC1_pos : 1 ≤ C1 := le_max_right C0 1
  have hN2' : ∀ M ≥ N2, ∑ i ∈ Finset.Ico 12 M, sig (a i) ≤ C1 * (M * M) :=
    fun M hM => (hN2 M hM).trans (Nat.mul_le_mul_right _ (le_max_left C0 1))
  obtain ⟨N1, hN1⟩ := hsub a seed law 36
  let T1 := (Finset.range N1).sup (fun i => v10 (a i))
  let r := b - 1
  have hr_pos : 1 ≤ r := by omega
  have hb_eq : r + 1 = b := by omega
  obtain ⟨k, hkK, hkB1, hkB2, hkB3⟩ :
      ∃ k, K ≤ k ∧ 2 * C1 * (max N1 N2 + 12) + 2 * C1 ≤ k ∧
        72 * C1 * (T1 + 1) ≤ k ∧ 160 * C1 * r + 400 * C1 ≤ k :=
    ⟨max K (max (2 * C1 * (max N1 N2 + 12) + 2 * C1)
      (max (72 * C1 * (T1 + 1)) (160 * C1 * r + 400 * C1))),
     le_max_left _ _,
     (le_max_left _ _).trans (le_max_right K _),
     (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right K _)),
     (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right K _))⟩
  refine ⟨k, hkK, ?_⟩
  let Q := b ^ k
  let R := (b - 1) ^ k
  let N := Q * Q
  let M := N / (2 * C1)
  let V := (Finset.Ico 12 N).image a
  let Good := V.filter fun x => ∃ y, 10 ≤ y ∧ y < N ∧ y % 10 ≠ 0 ∧ ∃ t, x = 10 ^ t * y
  change 10 * Q * R < Good.card
  have hk_lt_Q : k < Q := Nat.lt_pow_self hb
  have hQ_pos : 1 ≤ Q := Nat.one_le_pow k b (by omega)
  have hR_pos : 1 ≤ R := Nat.one_le_pow k (b - 1) (by omega)
  have hk_le_N : k ≤ N := hk_lt_Q.le.trans (Nat.le_mul_of_pos_right Q hQ_pos)
  have hB1 : 2 * C1 * (max N1 N2 + 12) + 2 * C1 ≤ N := hkB1.trans hk_le_N
  have hB2 : 72 * C1 * (T1 + 1) ≤ N := hkB2.trans hk_le_N
  have hB3 : 160 * C1 * r + 400 * C1 ≤ k := hkB3
  have h2CM_le_N : 2 * C1 * M ≤ N := Nat.mul_div_le N (2 * C1)
  have hN_lt_2CM1 : N < 2 * C1 * (M + 1) := by
    have hmod := Nat.mod_lt N (show 0 < 2 * C1 by omega)
    have hdiv := Nat.div_add_mod N (2 * C1)
    dsimp only [M]
    nlinarith
  have hM_ge : max N1 N2 + 12 ≤ M := by
    have h1 : (max N1 N2 + 12) * (2 * C1) ≤ N := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have hN1_le_M : N1 ≤ M := by have := le_max_left N1 N2; omega
  have hN2_le_M : N2 ≤ M := by have := le_max_right N1 N2; omega
  have h12_le_M : 12 ≤ M := by omega
  have hM_le_N : M ≤ N := Nat.div_le_self N (2 * C1)
  have h36T1_le_M : 36 * (T1 + 1) ≤ M := by
    have h1 : (36 * (T1 + 1)) * (2 * C1) ≤ N := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
  have hpos_ge12 : ∀ i ≥ 12, 0 < a i := by
    intro i hi
    cases i with
    | zero => omega
    | succ n =>
      obtain ⟨_, _, _, ⟨hpos, _, _⟩, _⟩ := law n (by omega)
      exact hpos
  have hinj_ge12 : Set.InjOn a ↑(Finset.Ico 12 N) := by
    intro i hi j hj hij
    have hi12 : 12 ≤ i := (Finset.mem_Ico.mp hi).1
    have hj12 : 12 ≤ j := (Finset.mem_Ico.mp hj).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · cases j with
      | zero => omega
      | succ n =>
        obtain ⟨_, _, _, ⟨_, hfresh, _⟩, _⟩ := law n (by omega)
        exact hfresh i (by omega) hij
    · cases i with
      | zero => omega
      | succ n =>
        obtain ⟨_, _, _, ⟨_, hfresh, _⟩, _⟩ := law n (by omega)
        exact hfresh j (by omega) hij.symm
  let Big := (Finset.Ico 12 M).filter (fun i => N ≤ sig (a i))
  let Small := (Finset.Ico 12 M).filter (fun i => sig (a i) < 10)
  let GoodI := (Finset.Ico 12 M).filter (fun i => 10 ≤ sig (a i) ∧ sig (a i) < N)
  have hcover : Finset.Ico 12 M ⊆ Big ∪ Small ∪ GoodI := by
    intro i hi
    by_cases hbig : N ≤ sig (a i)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hbig⟩))
    · by_cases hsm : sig (a i) < 10
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hsm⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by omega, by omega⟩)
  have hcard_total : M - 12 ≤ Big.card + Small.card + GoodI.card := by
    have h1 := Finset.card_le_card hcover
    rw [Nat.card_Ico] at h1
    exact h1.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) le_rfl))
  have hBig_bound : 2 * Big.card ≤ M := by
    have hmarkov : N * Big.card ≤ ∑ i ∈ Finset.Ico 12 M, sig (a i) := by
      calc
        N * Big.card = ∑ _i ∈ Big, N := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ Big, sig (a i) :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ Finset.Ico 12 M, sig (a i) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h1 : (2 * Big.card) * (C1 * M) ≤ M * (C1 * M) := by
      calc
        (2 * Big.card) * (C1 * M) = (2 * C1 * M) * Big.card := by ring
        _ ≤ N * Big.card := Nat.mul_le_mul_right _ h2CM_le_N
        _ ≤ C1 * (M * M) := hmarkov.trans (hN2' M hN2_le_M)
        _ = M * (C1 * M) := by ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  let T := M / 36 + 1
  have hSmall_bound : Small.card ≤ 9 * T := by
    let f := fun i : ℕ => (sig (a i), v10 (a i))
    have hsub_img : Small.image f ⊆ Finset.Ico 1 10 ×ˢ Finset.range T := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hi_ico, hi_sm⟩ := Finset.mem_filter.mp hi
      have hi12 : 12 ≤ i := (Finset.mem_Ico.mp hi_ico).1
      have hiM : i < M := (Finset.mem_Ico.mp hi_ico).2
      have hai_pos : 0 < a i := hpos_ge12 i hi12
      have hdvd : 10 ^ v10 (a i) ∣ a i := pow_ten_v10_dvd (a i)
      have hsig_pos : 1 ≤ sig (a i) := by
        have hmul_eq : 10 ^ v10 (a i) * sig (a i) = a i := Nat.mul_div_cancel' hdvd
        by_contra! h0
        have hs0 : sig (a i) = 0 := by omega
        rw [hs0, Nat.mul_zero] at hmul_eq
        omega
      have hv_lt : v10 (a i) < T := by
        by_cases hlt : i < N1
        · have hle : v10 (a i) ≤ T1 :=
            Finset.le_sup (f := fun j => v10 (a j)) (Finset.mem_range.mpr hlt)
          have hdiv : T1 + 1 ≤ M / 36 :=
            (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
          dsimp only [T]
          omega
        · have hbound := hN1 i (by omega) (v10 (a i)) hdvd
          have hdiv : v10 (a i) ≤ M / 36 :=
            (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
          dsimp only [T]
          omega
      exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hsig_pos, hi_sm⟩, Finset.mem_range.mpr hv_lt⟩
    have hf_inj : Set.InjOn f ↑Small := by
      intro i hi j hj hij
      have hi_ico : i ∈ Finset.Ico 12 M := (Finset.mem_filter.mp hi).1
      have hj_ico : j ∈ Finset.Ico 12 M := (Finset.mem_filter.mp hj).1
      have hi_N : i ∈ Finset.Ico 12 N :=
        Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi_ico).1, (Finset.mem_Ico.mp hi_ico).2.trans_le hM_le_N⟩
      have hj_N : j ∈ Finset.Ico 12 N :=
        Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj_ico).1, (Finset.mem_Ico.mp hj_ico).2.trans_le hM_le_N⟩
      have hsig_eq : sig (a i) = sig (a j) := congrArg Prod.fst hij
      have hv_eq : v10 (a i) = v10 (a j) := congrArg Prod.snd hij
      have hai_eq : a i = 10 ^ v10 (a i) * sig (a i) :=
        (Nat.mul_div_cancel' (pow_ten_v10_dvd (a i))).symm
      have haj_eq : a j = 10 ^ v10 (a j) * sig (a j) :=
        (Nat.mul_div_cancel' (pow_ten_v10_dvd (a j))).symm
      exact hinj_ge12 hi_N hj_N (by rw [hai_eq, haj_eq, hv_eq, hsig_eq])
    have hcard := Finset.card_le_card hsub_img
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_product, Nat.card_Ico, Finset.card_range] at hcard
    simpa using hcard
  have hGood_le : GoodI.card ≤ Good.card := by
    have hsub : GoodI.image a ⊆ Good := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hi_ico, h10, hltN⟩ := Finset.mem_filter.mp hi
      have hi_N : i ∈ Finset.Ico 12 N :=
        Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi_ico).1, (Finset.mem_Ico.mp hi_ico).2.trans_le hM_le_N⟩
      have hai_pos : 0 < a i := hpos_ge12 i (Finset.mem_Ico.mp hi_ico).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a hi_N,
        sig (a i), h10, hltN, sig_mod_ten_ne_zero hai_pos, v10 (a i), ?_⟩
      exact (Nat.mul_div_cancel' (pow_ten_v10_dvd (a i))).symm
    have hcard := Finset.card_le_card hsub
    have hinj_G : Set.InjOn a ↑GoodI := by
      apply hinj_ge12.mono
      intro i hi
      have hi_ico := (Finset.mem_filter.mp hi).1
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi_ico).1, (Finset.mem_Ico.mp hi_ico).2.trans_le hM_le_N⟩
    rwa [Finset.card_image_of_injOn hinj_G] at hcard
  have h4Small : 4 * Small.card ≤ M + 36 := by
    have h1 : 4 * Small.card ≤ 36 * T := by omega
    have h2 : 36 * (M / 36) ≤ M := Nat.mul_div_le M 36
    dsimp only [T] at h1
    omega
  have hM_lb : M ≤ 4 * Good.card + 84 := by omega
  have hN_lb : N ≤ 8 * C1 * Good.card + 170 * C1 := by
    have h1 : 2 * C1 * M ≤ 2 * C1 * (4 * Good.card + 84) := Nat.mul_le_mul_left _ hM_lb
    nlinarith
  have hQ_ge_160 : 160 * C1 * R ≤ Q := by
    have hbern := bernoulli_nat r k
    rw [hb_eq] at hbern
    have h1 : (160 * C1 * R) * r ≤ Q * r := by
      calc
        (160 * C1 * R) * r = (160 * C1 * r) * r ^ k := by dsimp only [R, r]; ring
        _ ≤ (r + k) * r ^ k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ r * b ^ k := hbern
        _ = Q * r := by dsimp only [Q]; ring
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hQR_ge3 : 3 ≤ Q * R := by
    have hQ3 : 3 ≤ Q := by omega
    exact hQ3.trans (Nat.le_mul_of_pos_right Q hR_pos)
  have hN_gt : 8 * C1 * (10 * Q * R) + 170 * C1 < N := by
    have h1 : 160 * C1 * Q * R ≤ N := by
      calc
        160 * C1 * Q * R = Q * (160 * C1 * R) := by ring
        _ ≤ Q * Q := Nat.mul_le_mul_left Q hQ_ge_160
        _ = N := rfl
    nlinarith
  have hfin : 8 * C1 * (10 * Q * R) < 8 * C1 * Good.card := by omega
  exact Nat.lt_of_mul_lt_mul_left hfin

end OMA.R_oeis_a301743_R1_H2_R2_H1_R1_H1_R1
