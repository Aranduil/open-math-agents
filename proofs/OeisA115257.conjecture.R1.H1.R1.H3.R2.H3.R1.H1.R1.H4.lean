import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H1_R1
import Mathlib


namespace A115257H3

open Polynomial Finset

/-! ### 1. Rabin's Irreducibility Criterion over `ZMod p` -/

private lemma pow_prime_pow_gcd {K : Type*} [CommRing K] {p : ℕ} {x : K} :
    ∀ a b : ℕ, x ^ (p ^ a) = x → x ^ (p ^ b) = x → x ^ (p ^ Nat.gcd a b) = x := by
  intro a b
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    intro ha hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    rcases eq_or_ne b 0 with rfl | hb0
    · simpa using ha
    rcases le_or_gt a b with hab | hba
    · have hc : x ^ (p ^ (b - a)) = x := by
        have h1 : x ^ (p ^ b) = (x ^ (p ^ a)) ^ (p ^ (b - a)) := by
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hab]
        rw [h1, ha] at hb
        exact hb
      have hg : Nat.gcd a b = Nat.gcd a (b - a) := by
        simpa [Nat.gcd_comm] using (Nat.gcd_sub_self_right hab).symm
      rw [hg]
      exact ih (a + (b - a)) (by omega) a (b - a) rfl ha hc
    · have hc : x ^ (p ^ (a - b)) = x := by
        have h1 : x ^ (p ^ a) = (x ^ (p ^ b)) ^ (p ^ (a - b)) := by
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hba.le]
        rw [h1, hb] at ha
        exact ha
      have hg : Nat.gcd a b = Nat.gcd (a - b) b := (Nat.gcd_sub_self_left hba.le).symm
      rw [hg]
      exact ih ((a - b) + b) (by omega) (a - b) b rfl hc hb

private lemma pow_prime_pow_mul {K : Type*} [CommRing K] {p e : ℕ} {x : K}
    (hx : x ^ (p ^ e) = x) : ∀ t : ℕ, 1 ≤ t → x ^ (p ^ (e * t)) = x := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simpa using hx
    · have h1 : x ^ (p ^ (e * (t + 1))) = (x ^ (p ^ (e * t))) ^ (p ^ e) := by
        rw [← pow_mul, ← pow_add, Nat.mul_succ]
      rw [h1, ih (by omega), hx]

theorem rabin_irreducible {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    {Q : (ZMod p)[X]} (hmon : Q.Monic) (hdeg : Q.natDegree = m)
    (hpow : Q ∣ X ^ (p ^ m) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ m → IsCoprime Q (X ^ (p ^ (m / q)) - X)) :
    Irreducible Q := by
  have hp : p.Prime := Fact.out
  by_contra hnirr
  have hQne : Q ≠ 0 := hmon.ne_zero
  have hQnu : ¬ IsUnit Q := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨R, hRirr, hRdvd⟩ := WfDvdMonoid.exists_irreducible_factor hQnu hQne
  have hRne : R ≠ 0 := hRirr.ne_zero
  let R' : (ZMod p)[X] := C R.leadingCoeff⁻¹ * R
  have hR'mon : R'.Monic := by
    dsimp [R']
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hRne)]
  have hunitR : IsUnit (C R.leadingCoeff⁻¹ : (ZMod p)[X]) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hRne)))
  have hR'dvd : R' ∣ Q := (associated_unit_mul_left R _ hunitR).dvd.trans hRdvd
  have hR'irr : Irreducible R' :=
    (associated_unit_mul_left R _ hunitR).symm.irreducible hRirr
  set e := R'.natDegree
  have he_pos : 1 ≤ e := hR'irr.natDegree_pos
  have he_le : e ≤ m := hdeg ▸ Polynomial.natDegree_le_of_dvd hR'dvd hQne
  have he_lt : e < m := by
    rcases eq_or_lt_of_le he_le with heq | hlt
    · exfalso
      obtain ⟨U, hU⟩ := hR'dvd
      have hUne : U ≠ 0 := by rintro rfl; simp at hU; exact hQne hU
      have hdegU : U.natDegree = 0 := by
        have := congrArg natDegree hU
        rw [natDegree_mul hR'mon.ne_zero hUne, hdeg] at this
        omega
      have hUunit : IsUnit U := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdegU]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro h0; apply hUne; rw [Polynomial.eq_C_of_natDegree_eq_zero hdegU, h0, map_zero]))
      exact hnirr (by rw [hU]; exact (associated_mul_unit_right R' U hUunit).irreducible hR'irr)
    · exact hlt
  have : Fact (Irreducible R') := ⟨hR'irr⟩
  let K := AdjoinRoot R'
  let x : K := AdjoinRoot.root R'
  have : Module.Finite (ZMod p) K :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hR'mon.ne_zero).basis
  have hfinrank : Module.finrank (ZMod p) K = e := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis hR'mon.ne_zero).basis,
      Fintype.card_fin]
    exact AdjoinRoot.powerBasis_dim hR'mon.ne_zero
  have : Finite K := Module.finite_of_finite (ZMod p)
  have : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ e := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := K)
    rw [ZMod.card, hfinrank] at this
    exact this
  have hxe : x ^ (p ^ e) = x := by
    rw [← hcard]
    exact FiniteField.pow_card x
  have hxm : x ^ (p ^ m) = x := by
    have hd : R' ∣ X ^ (p ^ m) - X := hR'dvd.trans hpow
    have h0 : AdjoinRoot.mk R' (X ^ (p ^ m) - X) = 0 := AdjoinRoot.mk_eq_zero.mpr hd
    rw [map_sub, map_pow, AdjoinRoot.mk_X] at h0
    exact sub_eq_zero.mp h0
  set g := Nat.gcd e m
  have hxg : x ^ (p ^ g) = x := pow_prime_pow_gcd e m hxe hxm
  have hfg : ∀ z : K, z ^ (p ^ g) = z := by
    have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    let φ : K →+* K := iterateFrobenius K p g
    have hφ : ∀ z : K, φ z = z ^ (p ^ g) := fun z => by
      simp [φ, iterateFrobenius_def]
    intro z
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [← hφ]
    rw [show AdjoinRoot.mk R' P = Polynomial.eval₂ (AdjoinRoot.of R') x P from by
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def]; rfl]
    rw [Polynomial.hom_eval₂]
    have hcomp : φ.comp (AdjoinRoot.of R') = AdjoinRoot.of R' := by
      ext c
      change (AdjoinRoot.of R' c) ^ (p ^ g) = AdjoinRoot.of R' c
      rw [← map_pow]
      congr 1
      have hc : ∀ k : ℕ, c ^ (p ^ k) = c := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      exact hc g
    rw [hcomp, show φ x = x from (hφ x).trans hxg]
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hpg_gt1 : 1 < p ^ g := by
    have hgpos : 1 ≤ g := Nat.gcd_pos_of_pos_left m he_pos
    exact one_lt_pow₀ (by omega : 1 < p) (by omega)
  let polyG : K[X] := X ^ (p ^ g) - X
  have hpolyG_ne : polyG ≠ 0 := by
    intro h0
    have := congrArg (fun q : K[X] => q.coeff (p ^ g)) h0
    simp [polyG, coeff_X_pow, coeff_X, show (1 : ℕ) ≠ p ^ g by omega] at this
  have hpolyG_deg : polyG.natDegree ≤ p ^ g :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by rw [natDegree_X]; omega))
  have hsub : (Finset.univ : Finset K) ⊆ polyG.roots.toFinset := by
    intro z _
    rw [Multiset.mem_toFinset, mem_roots hpolyG_ne, IsRoot, eval_sub, eval_pow, eval_X, hfg z, sub_self]
  have hle_pow : p ^ e ≤ p ^ g := by
    calc p ^ e = Fintype.card K := hcard.symm
      _ = (Finset.univ : Finset K).card := Finset.card_univ.symm
      _ ≤ polyG.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ polyG.roots.card := Multiset.toFinset_card_le _
      _ ≤ polyG.natDegree := Polynomial.card_roots' polyG
      _ ≤ p ^ g := hpolyG_deg
  have he_le_g : e ≤ g := (Nat.pow_le_pow_iff_right (by omega : 1 < p)).mp hle_pow
  have he_dvd_m : e ∣ m := by
    have hge : g = e := le_antisymm (Nat.gcd_le_left m he_pos) he_le_g
    rw [← hge]
    exact Nat.gcd_dvd_right e m
  set k := m / e
  have hk_ge2 : 2 ≤ k := by
    have hmul : k * e = m := Nat.div_mul_cancel he_dvd_m
    by_contra hlt; push Not at hlt
    interval_cases k
    · simp at hmul; omega
    · simp at hmul; omega
  let q := k.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
  have hq_dvd_m : q ∣ m := hq_dvd_k.trans (by
    rw [← Nat.div_mul_cancel he_dvd_m]; exact dvd_mul_right _ _)
  have ht_eq : m / q = e * (k / q) := by
    have hk_eq : k = q * (k / q) := (Nat.mul_div_cancel' hq_dvd_k).symm
    have h1 : m = e * k := by rw [mul_comm]; exact (Nat.div_mul_cancel he_dvd_m).symm
    rw [h1, hk_eq, show e * (q * (k / q)) = q * (e * (k / q)) by ring,
      Nat.mul_div_cancel_left _ hq_prime.pos, Nat.mul_div_cancel_left _ hq_prime.pos]
  have ht_pos : 1 ≤ k / q := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd_k) hq_prime.pos
  have hxmq : x ^ (p ^ (m / q)) = x := by
    rw [ht_eq]; exact pow_prime_pow_mul hxe (k / q) ht_pos
  have hR'_dvd_mq : R' ∣ X ^ (p ^ (m / q)) - X := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, map_pow, AdjoinRoot.mk_X, hxmq, sub_self]
  have hR'_dvd_one : R' ∣ 1 := (hcop q hq_prime hq_dvd_m).isUnit_of_dvd' hR'dvd hR'_dvd_mq |>.dvd
  exact hR'irr.not_isUnit (isUnit_of_dvd_one hR'_dvd_one)

/-! ### 2. Subset-Sum Exclusion via UFD Factorization -/

theorem no_monic_dvd_prod_of_no_subsum {p : ℕ} [Fact p.Prime] {A : (ZMod p)[X]}
    {Qs : List (ZMod p)[X]} (hprod : A = Qs.prod)
    (hirr : ∀ Q ∈ Qs, Irreducible Q)
    (hsub : ∀ S : List (ZMod p)[X], S.Sublist Qs → (S.map Polynomial.natDegree).sum ≠ d) :
    ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d → ¬ F ∣ A := by
  intro F hFmon hFdeg hFdvd
  rw [hprod] at hFdvd
  have hmem : ∀ (L : List (ZMod p)[X]) (G : (ZMod p)[X]),
      G ≠ 0 → (∀ Q ∈ L, Irreducible Q) → G ∣ L.prod →
      ∃ S : List (ZMod p)[X], S.Sublist L ∧ Associated G S.prod := by
    intro L
    induction L with
    | nil =>
      intro G _ _ hG
      exact ⟨[], List.Sublist.slnil, associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hG)⟩
    | cons Q L ih =>
      intro G hGne hLirr hG
      have hQirr : Irreducible Q := hLirr Q (by simp)
      have hLirr' : ∀ R ∈ L, Irreducible R := fun R hR => hLirr R (by simp [hR])
      rw [List.prod_cons] at hG
      by_cases hQG : Q ∣ G
      · obtain ⟨G', rfl⟩ := hQG
        have hG'ne : G' ≠ 0 := right_ne_zero_of_mul hGne
        have hG'dvd : G' ∣ L.prod := (mul_dvd_mul_iff_left hQirr.ne_zero).mp hG
        obtain ⟨S, hSsub, hSass⟩ := ih G' hG'ne hLirr' hG'dvd
        exact ⟨Q :: S, hSsub.cons_cons Q, by rw [List.prod_cons]; exact hSass.mul_left Q⟩
      · have hcop : IsCoprime Q G := (hQirr.prime.coprime_iff_not_dvd).mpr hQG
        have hGdvd : G ∣ L.prod := hcop.symm.dvd_of_dvd_mul_left hG
        obtain ⟨S, hSsub, hSass⟩ := ih G hGne hLirr' hGdvd
        exact ⟨S, hSsub.cons Q, hSass⟩
  obtain ⟨S, hSsub, hSass⟩ := hmem Qs F hFmon.ne_zero hirr hFdvd
  have hdeg_eq : F.natDegree = S.prod.natDegree := by
    obtain ⟨u, hu⟩ := hSass
    rw [← hu]
    have hu_ne : (u : (ZMod p)[X]) ≠ 0 := Units.ne_zero u
    have hu_deg : (u : (ZMod p)[X]).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    rw [Polynomial.natDegree_mul hFmon.ne_zero hu_ne, hu_deg, add_zero]
  have hprod_deg : ∀ L : List (ZMod p)[X], (∀ Q ∈ L, Q ≠ 0) →
      L.prod.natDegree = (L.map Polynomial.natDegree).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons Q L ih =>
      intro hne
      simp only [List.prod_cons, List.map_cons, List.sum_cons]
      have hQne : Q ≠ 0 := hne Q (by simp)
      have hLne : L.prod ≠ 0 := List.prod_ne_zero (fun h0 => hne 0 (by simp [h0]) rfl)
      rw [Polynomial.natDegree_mul hQne hLne, ih (fun R hR => hne R (by simp [hR]))]
  have hSne : ∀ Q ∈ S, Q ≠ 0 := fun Q hQ => (hirr Q (hSsub.subset hQ)).ne_zero
  exact hsub S hSsub (by rw [← hprod_deg S hSne, ← hdeg_eq, hFdeg])

/-! ### 3. Bit-Packed SIMD-in-GMP-`Nat` Polynomial Arithmetic over `ZMod p` -/

def laneVal (b x i : ℕ) : ℕ := (x >>> (i * b)) % (2 ^ b)

def mkMask (b len : ℕ) : ℕ :=
  ((Nat.shiftLeft 1 (len * b)) - 1) / ((Nat.shiftLeft 1 b) - 1)

def simdModP (p b s mu rMask laneMask x : ℕ) : ℕ :=
  let q := ((x * mu) >>> s) &&& laneMask
  let r := x - p * q
  let borrow := ((r + ((Nat.shiftLeft 1 (b - 1)) - p) * rMask) >>> (b - 1)) &&& rMask
  r - p * borrow

def simdMulModP (p b s mu rMask laneMask x y : ℕ) : ℕ :=
  simdModP p b s mu rMask laneMask (x * y)

def simdSubModP (p b s mu rMask laneMask x y : ℕ) : ℕ :=
  simdModP p b s mu rMask laneMask (x + p * rMask - y)

def simdAddModP (p b s mu rMask laneMask x y : ℕ) : ℕ :=
  simdModP p b s mu rMask laneMask (x + y)

noncomputable def decodePoly (p b len x : ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range len, C (laneVal b x i : ZMod p) * X ^ i

def ValidPacked (p b len x : ℕ) : Prop :=
  x < 2 ^ (len * b) ∧ ∀ i < len, laneVal b x i < p

def SimdParams (p w s b : ℕ) : Prop :=
  2 ≤ p ∧ 1 ≤ w ∧ w ≤ s ∧ s + w ≤ b ∧ 2 * p ≤ 2 ^ (b - 1) ∧ (2 ^ w - 1) * p < 2 ^ s

lemma shiftLeft_one_eq_pow (k : ℕ) : Nat.shiftLeft 1 k = 2 ^ k := by
  change (1 <<< k) = 2 ^ k
  rw [Nat.shiftLeft_eq, one_mul]

lemma mkMask_eq_sum (b : ℕ) (hb : 1 ≤ b) (len : ℕ) :
    mkMask b len = ∑ i ∈ range len, 2 ^ (i * b) := by
  unfold mkMask
  rw [shiftLeft_one_eq_pow, shiftLeft_one_eq_pow]
  have hB : 1 < 2 ^ b := one_lt_pow₀ (by decide) (by omega)
  have hgeom : (2 ^ b - 1) * ∑ i ∈ range len, (2 ^ b) ^ i = (2 ^ b) ^ len - 1 := by
    rw [mul_comm]; exact geom_sum_mul_of_one_le (by omega) len
  have hpow_eq : ∀ i, (2 ^ b) ^ i = 2 ^ (i * b) := fun i => by rw [← pow_mul, mul_comm]
  simp_rw [hpow_eq] at hgeom
  rw [← hgeom, Nat.mul_div_cancel_left _ (by omega)]

lemma sum_lanes_lt {b len : ℕ} {f : ℕ → ℕ} (hf : ∀ i < len, f i < 2 ^ b) :
    (∑ i ∈ range len, f i * 2 ^ (i * b)) < 2 ^ (len * b) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Finset.sum_range_succ]
    have hbd := ih (fun i hi => hf i (by omega))
    have hfL : f len ≤ 2 ^ b - 1 := by have := hf len (by omega); omega
    calc _ < 2 ^ (len * b) + (2 ^ b - 1) * 2 ^ (len * b) :=
          Nat.add_lt_add_of_lt_of_le hbd (Nat.mul_le_mul_right _ hfL)
      _ = 2 ^ b * 2 ^ (len * b) := by
          have : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by decide)
          calc 2 ^ (len * b) + (2 ^ b - 1) * 2 ^ (len * b)
              = (1 + (2 ^ b - 1)) * 2 ^ (len * b) := by ring
            _ = 2 ^ b * 2 ^ (len * b) := by rw [Nat.add_sub_cancel' this]
      _ = 2 ^ ((len + 1) * b) := by rw [← pow_add, show b + len * b = (len + 1) * b by ring]

lemma testBit_sum_lanes {b len i r : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < len, f j < 2 ^ b) (hi : i < len) (hr : r < b) :
    Nat.testBit (∑ j ∈ range len, f j * 2 ^ (j * b)) (i * b + r) = (f i).testBit r := by
  have hsplit : ∑ j ∈ range len, f j * 2 ^ (j * b) =
      (∑ j ∈ range i, f j * 2 ^ (j * b)) +
      (f i + 2 ^ b * ∑ j ∈ range (len - (i + 1)), f (i + 1 + j) * 2 ^ (j * b)) * 2 ^ (i * b) := by
    have h1 : ∑ j ∈ range len, f j * 2 ^ (j * b) =
        (∑ j ∈ range i, f j * 2 ^ (j * b)) + ∑ j ∈ range (len - i), f (i + j) * 2 ^ ((i + j) * b) := by
      have h := Finset.sum_range_add (fun j => f j * 2 ^ (j * b)) i (len - i)
      rwa [Nat.add_sub_cancel' hi.le] at h
    rw [h1, add_right_inj]
    have hlen_sub : len - i = (len - (i + 1)) + 1 := by omega
    rw [hlen_sub, Finset.sum_range_succ']
    simp only [add_zero]
    rw [add_comm, add_mul, mul_comm (2 ^ b), mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i + (j + 1) = i + 1 + j by omega,
      show (i + 1 + j) * b = b + (j * b + i * b) by ring, pow_add, pow_add]
    ring
  have hlo : (∑ j ∈ range i, f j * 2 ^ (j * b)) < 2 ^ (i * b) :=
    sum_lanes_lt (fun j hj => hf j (by omega))
  rw [hsplit, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by positivity)), Nat.div_eq_of_lt hlo, zero_add]
  have hsp : 2 ^ b = 2 ^ r * 2 ^ (b - r) := by rw [← pow_add, Nat.add_sub_cancel' hr.le]
  set hiSum := ∑ j ∈ range (len - (i + 1)), f (i + 1 + j) * 2 ^ (j * b)
  rw [hsp, show 2 ^ r * 2 ^ (b - r) * hiSum = 2 ^ (b - r) * hiSum * 2 ^ r by ring]
  rw [Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by positivity))]
  have h2even : 2 ^ (b - r) * hiSum % 2 = 0 := by
    have : 2 ^ (b - r) = 2 * 2 ^ (b - r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [this, mul_assoc, Nat.mul_mod_right]
  rw [Nat.add_mod, h2even, add_zero, Nat.mod_mod]

lemma laneVal_sum_lanes {b len i : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j < len, f j < 2 ^ b) (hi : i < len) :
    laneVal b (∑ j ∈ range len, f j * 2 ^ (j * b)) i = f i := by
  apply Nat.eq_of_testBit_eq
  intro r
  unfold laneVal
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hr : r < b
  · simp only [hr, decide_true, Bool.true_and]
    exact testBit_sum_lanes hf hi hr
  · simp only [hr, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow ((hf i hi).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

lemma sum_lanes_eq_of_lt {b len x : ℕ} (hx : x < 2 ^ (len * b)) :
    x = ∑ i ∈ range len, laneVal b x i * 2 ^ (i * b) := by
  have hfl : ∀ i < len, laneVal b x i < 2 ^ b := fun i _ => Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
  have hbd := sum_lanes_lt hfl
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < len * b
  · have hb : 0 < b := by by_contra h0; push Not at h0; interval_cases b; simp at hk
    let i := k / b; let r := k % b
    have hi : i < len := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : r < b := Nat.mod_lt k hb
    have hkeq : k = i * b + r := by dsimp [i, r]; rw [mul_comm]; exact (Nat.div_add_mod k b).symm
    rw [hkeq, testBit_sum_lanes hfl hi hr]
    unfold laneVal
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [hr]
  · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (hbd.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

lemma eq_sum_lanes_of_testBit {b len : ℕ} {f g : ℕ → ℕ}
    (_hf : ∀ i < len, f i < 2 ^ b) (_hg : ∀ i < len, g i < 2 ^ b)
    (h : ∀ i < len, f i = g i) :
    (∑ i ∈ range len, f i * 2 ^ (i * b)) = ∑ i ∈ range len, g i * 2 ^ (i * b) :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

lemma scalar_mod_p_exact {p w s b c : ℕ} (hp : SimdParams p w s b) (hc : c < 2 ^ w) :
    let mu := 2 ^ s / p
    let q := (c * mu) >>> s
    let r := c - p * q
    let borrow := (r + (2 ^ (b - 1) - p)) >>> (b - 1)
    q < 2 ^ w ∧ c * mu < 2 ^ b ∧ r < 2 * p ∧ p * q ≤ c ∧
      borrow ≤ 1 ∧ p * borrow ≤ r ∧ r - p * borrow = c % p := by
  obtain ⟨hp2, hw1, hws, hswb, h2p, hwp⟩ := hp
  intro mu q r borrow
  have hp_pos : 0 < p := by omega
  have h2s_pos : 0 < 2 ^ s := Nat.pos_of_ne_zero (by positivity)
  have hmu_le : p * mu ≤ 2 ^ s := Nat.mul_div_le (2 ^ s) p
  have hmu_rem : 2 ^ s - p * mu < p := by
    have hlt := Nat.mod_lt (2 ^ s) hp_pos
    have hdm := Nat.div_add_mod (2 ^ s) p
    have : 2 ^ s - p * mu = 2 ^ s % p := by dsimp [mu]; omega
    rwa [this]
  have hc_mu_lt_2b : c * mu < 2 ^ b := by
    have h1 : c * mu < 2 ^ w * 2 ^ s := by
      rcases eq_or_ne mu 0 with h0 | hne
      · simp [h0]
      · calc c * mu < 2 ^ w * mu := Nat.mul_lt_mul_of_pos_right hc (Nat.pos_of_ne_zero hne)
          _ ≤ 2 ^ w * 2 ^ s := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    exact h1.trans_le (by rw [← pow_add, add_comm]; exact Nat.pow_le_pow_right (by decide) hswb)
  have hq_eq : q = c * mu / 2 ^ s := Nat.shiftRight_eq_div_pow _ _
  have hpq_le : p * q ≤ c := by
    rw [hq_eq]
    have h1 : p * (c * mu / 2 ^ s) * 2 ^ s ≤ p * (c * mu) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left p (Nat.div_mul_le_self _ _)
    have h2 : p * (c * mu) ≤ c * 2 ^ s := by
      calc p * (c * mu) = c * (p * mu) := by ring
        _ ≤ c * 2 ^ s := Nat.mul_le_mul_left c hmu_le
    exact Nat.le_of_mul_le_mul_right (h1.trans h2) h2s_pos
  have hq_lt : q < 2 ^ w := by nlinarith
  have hr_lt : r < 2 * p := by
    have hdm : 2 ^ s * q + c * mu % 2 ^ s = c * mu := by
      rw [hq_eq]; exact Nat.div_add_mod (c * mu) (2 ^ s)
    have hmod_lt : c * mu % 2 ^ s < 2 ^ s := Nat.mod_lt _ h2s_pos
    have hmul : r * 2 ^ s < (2 * p) * 2 ^ s := by
      have h1 : r * 2 ^ s = c * (2 ^ s - p * mu) + p * (c * mu % 2 ^ s) := by
        have hsub : r * 2 ^ s = c * 2 ^ s - p * q * 2 ^ s := Nat.sub_mul c (p * q) (2 ^ s)
        have h3 : p * q * 2 ^ s + p * (c * mu % 2 ^ s) = c * (p * mu) := by
          calc p * q * 2 ^ s + p * (c * mu % 2 ^ s)
              = p * (2 ^ s * q + c * mu % 2 ^ s) := by ring
            _ = p * (c * mu) := by rw [hdm]
            _ = c * (p * mu) := by ring
        have h4 : c * (p * mu) ≤ c * 2 ^ s := Nat.mul_le_mul_left c hmu_le
        have h5 : c * (2 ^ s - p * mu) = c * 2 ^ s - c * (p * mu) := Nat.mul_sub_left_distrib c _ _
        rw [hsub, h5, ← h3]
        exact (Nat.sub_add_eq (c * 2 ^ s) (p * q * 2 ^ s) (p * (c * mu % 2 ^ s))).symm ▸ by
          have := Nat.sub_add_cancel (show p * (c * mu % 2 ^ s) ≤ c * 2 ^ s - p * q * 2 ^ s by omega)
          omega
      rw [h1]
      have hcp : c * (2 ^ s - p * mu) < 2 ^ s :=
        (Nat.mul_le_mul (by omega : c ≤ 2 ^ w - 1) hmu_rem.le).trans_lt hwp
      have hpm : p * (c * mu % 2 ^ s) < p * 2 ^ s := Nat.mul_lt_mul_of_pos_left hmod_lt hp_pos
      have hp1 : 2 ^ s ≤ p * 2 ^ s := Nat.le_mul_of_pos_left _ hp_pos
      rw [show (2 * p) * 2 ^ s = p * 2 ^ s + p * 2 ^ s by ring]
      exact (Nat.add_lt_add hcp hpm).trans_le (Nat.add_le_add_right hp1 _)
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hb_eq : borrow = (r + (2 ^ (b - 1) - p)) / 2 ^ (b - 1) := Nat.shiftRight_eq_div_pow _ _
  have hborrow_vals : (r < p ∧ borrow = 0) ∨ (p ≤ r ∧ borrow = 1) := by
    by_cases hrp : r < p
    · left; refine ⟨hrp, ?_⟩; rw [hb_eq]; exact Nat.div_eq_of_lt (by omega)
    · right; refine ⟨by omega, ?_⟩; rw [hb_eq]
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
  refine ⟨hq_lt, hc_mu_lt_2b, hr_lt, hpq_le, ?_, ?_, ?_⟩
  · rcases hborrow_vals with ⟨_, h0⟩ | ⟨_, h1⟩ <;> omega
  · rcases hborrow_vals with ⟨_, h0⟩ | ⟨hpr, h1⟩
    · simp [h0]
    · simp [h1, hpr]
  · have hmod_eq : r % p = c % p := by
      have : c = r + p * q := by omega
      rw [this, Nat.add_mul_mod_self_left]
    rw [← hmod_eq]
    rcases hborrow_vals with ⟨hrp, h0⟩ | ⟨_, h1⟩
    · simp [h0, Nat.mod_eq_of_lt hrp]
    · simp only [h1, mul_one]
      have hlt : r - p < p := by omega
      rw [show r = (r - p) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt,
        Nat.add_sub_cancel]

theorem simdModP_sound {p w s b len x : ℕ} (hp : SimdParams p w s b)
    (hx : x < 2 ^ (len * b)) (hlanes : ∀ i < len, laneVal b x i < 2 ^ w) :
    let mu := 2 ^ s / p
    let rMask := mkMask b len
    let laneMask := (2 ^ w - 1) * rMask
    let y := simdModP p b s mu rMask laneMask x
    ValidPacked p b len y ∧ ∀ i < len, laneVal b y i = laneVal b x i % p := by
  intro mu rMask laneMask y
  have hb_pos : 1 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  have h2w_lt_2b : 2 ^ w < 2 ^ b := by
    have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h2b_gt1 : 1 < 2 ^ b := one_lt_pow₀ (by decide) (by omega)
  have hsc : ∀ i < len,
      let ci := laneVal b x i; let qi := (ci * mu) >>> s
      let ri := ci - p * qi; let bi := (ri + (2 ^ (b - 1) - p)) >>> (b - 1)
      qi < 2 ^ w ∧ ci * mu < 2 ^ b ∧ ri < 2 * p ∧ p * qi ≤ ci ∧
        bi ≤ 1 ∧ p * bi ≤ ri ∧ ri - p * bi = ci % p :=
    fun i hi => scalar_mod_p_exact hp (hlanes i hi)
  have hrMask_eq : rMask = ∑ i ∈ range len, 1 * 2 ^ (i * b) := by
    simpa [rMask] using mkMask_eq_sum b hb_pos len
  have hlaneMask_eq : laneMask = ∑ i ∈ range len, (2 ^ w - 1) * 2 ^ (i * b) := by
    rw [show laneMask = (2 ^ w - 1) * rMask from rfl, hrMask_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hx_eq : x = ∑ i ∈ range len, laneVal b x i * 2 ^ (i * b) := sum_lanes_eq_of_lt hx
  have hmul_eq : x * mu = ∑ i ∈ range len, (laneVal b x i * mu) * 2 ^ (i * b) := by
    conv_lhs => rw [hx_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcmu_lt : ∀ i < len, laneVal b x i * mu < 2 ^ b := fun i hi => (hsc i hi).2.1
  have hq_lt : ∀ i < len, (laneVal b x i * mu) >>> s < 2 ^ b := fun i hi =>
    (hsc i hi).1.trans h2w_lt_2b
  have hM_lt : ∀ i < len, 2 ^ w - 1 < 2 ^ b := fun _ _ => by omega
  have hq_eq : ((x * mu) >>> s) &&& laneMask =
      ∑ i ∈ range len, ((laneVal b x i * mu) >>> s) * 2 ^ (i * b) := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hR := sum_lanes_lt hq_lt
    by_cases hk : k < len * b
    · let i := k / b; let r := k % b
      have hi : i < len := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr : r < b := Nat.mod_lt k hb_pos
      have hkeq : k = i * b + r := by dsimp [i, r]; rw [mul_comm]; exact (Nat.div_add_mod k b).symm
      rw [hkeq, hlaneMask_eq, testBit_sum_lanes hM_lt hi hr, Nat.testBit_two_pow_sub_one,
        testBit_sum_lanes hq_lt hi hr]
      by_cases hrw : r < w
      · simp only [hrw, decide_true, Bool.and_true]
        rw [hmul_eq, show s + (i * b + r) = i * b + (s + r) by omega,
          testBit_sum_lanes hcmu_lt hi (by have := hp.2.2.2.1; omega), Nat.testBit_shiftRight,
          add_comm s r]
      · simp only [hrw, decide_false, Bool.and_false]
        exact (Nat.testBit_lt_two_pow ((hsc i hi).1.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · have hge : len * b ≤ k := le_of_not_gt hk
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hlaneMask_eq ▸ sum_lanes_lt hM_lt)
          (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow (hR.trans_le (Nat.pow_le_pow_right (by decide) hge))]
      simp
  let rFun : ℕ → ℕ := fun i => laneVal b x i - p * ((laneVal b x i * mu) >>> s)
  have hr_lt_b : ∀ i < len, rFun i < 2 ^ b := fun i hi => by
    have h1 := (hsc i hi).2.2.1
    have h2 := hp.2.2.2.2.1
    have h3 : 2 ^ (b - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp only [rFun] at *
    omega
  have hr_eq : x - p * (((x * mu) >>> s) &&& laneMask) =
      ∑ i ∈ range len, rFun i * 2 ^ (i * b) := by
    rw [hq_eq]
    have hadd : (∑ i ∈ range len, rFun i * 2 ^ (i * b)) +
        p * (∑ i ∈ range len, ((laneVal b x i * mu) >>> s) * 2 ^ (i * b)) = x := by
      conv_rhs => rw [hx_eq]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle := (hsc i (Finset.mem_range.mp hi)).2.2.2.1
      dsimp only [rFun]
      have hca := Nat.sub_add_cancel hle
      calc (laneVal b x i - p * ((laneVal b x i * mu) >>> s)) * 2 ^ (i * b) +
            p * (((laneVal b x i * mu) >>> s) * 2 ^ (i * b))
          = ((laneVal b x i - p * ((laneVal b x i * mu) >>> s)) +
              p * ((laneVal b x i * mu) >>> s)) * 2 ^ (i * b) := by ring
        _ = laneVal b x i * 2 ^ (i * b) := by rw [hca]
    exact Nat.sub_eq_of_eq_add hadd.symm
  have hshift_lt : ∀ i < len, rFun i + (2 ^ (b - 1) - p) < 2 ^ b := fun i hi => by
    have h1 := (hsc i hi).2.2.1
    have h2 := hp.2.2.2.2.1
    have h3 : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb_pos]
    dsimp only [rFun] at *
    omega
  have hadd_eq : (∑ i ∈ range len, rFun i * 2 ^ (i * b)) + (2 ^ (b - 1) - p) * rMask =
      ∑ i ∈ range len, (rFun i + (2 ^ (b - 1) - p)) * 2 ^ (i * b) := by
    rw [hrMask_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  let bFun : ℕ → ℕ := fun i => (rFun i + (2 ^ (b - 1) - p)) >>> (b - 1)
  have hb_lt_b : ∀ i < len, bFun i < 2 ^ b := fun i hi => by
    have h1 : (rFun i + (2 ^ (b - 1) - p)) >>> (b - 1) ≤ 1 := (hsc i hi).2.2.2.2.1
    change (rFun i + (2 ^ (b - 1) - p)) >>> (b - 1) < 2 ^ b
    omega
  have h1_lt_b : ∀ i < len, (1 : ℕ) < 2 ^ b := fun _ _ => h2b_gt1
  have hborrow_eq : (((x - p * (((x * mu) >>> s) &&& laneMask)) +
      (2 ^ (b - 1) - p) * rMask) >>> (b - 1)) &&& rMask =
      ∑ i ∈ range len, bFun i * 2 ^ (i * b) := by
    rw [hr_eq, hadd_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have hB := sum_lanes_lt hb_lt_b
    by_cases hk : k < len * b
    · let i := k / b; let r := k % b
      have hi : i < len := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      have hr : r < b := Nat.mod_lt k hb_pos
      have hkeq : k = i * b + r := by dsimp [i, r]; rw [mul_comm]; exact (Nat.div_add_mod k b).symm
      rw [hkeq, hrMask_eq, testBit_sum_lanes h1_lt_b hi hr, testBit_sum_lanes hb_lt_b hi hr]
      cases r with
      | zero =>
        simp only [Nat.testBit_zero, add_zero, decide_true, Bool.and_true]
        rw [add_comm (b - 1) (i * b), testBit_sum_lanes hshift_lt hi (by omega : b - 1 < b)]
        rw [show decide (bFun i % 2 = 1) = (bFun i).testBit 0 by rw [Nat.testBit_zero, Nat.mod_two_of_bodd]]
        dsimp only [bFun]
        rw [Nat.testBit_shiftRight, add_zero]
      | succ r' =>
        have h10 : (1 : ℕ).testBit (r' + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (one_lt_pow₀ (by decide) (by omega))]
          simp
        rw [h10, Bool.and_false]
        have hble : bFun i ≤ 1 := (hsc i hi).2.2.2.2.1
        have : bFun i < 2 ^ (r' + 1) := by
          have : 2 ≤ 2 ^ (r' + 1) := Nat.le_self_pow (by omega) 2
          omega
        exact (Nat.testBit_lt_two_pow this).symm
    · have hge : len * b ≤ k := le_of_not_gt hk
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrMask_eq ▸ sum_lanes_lt h1_lt_b)
          (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow (hB.trans_le (Nat.pow_le_pow_right (by decide) hge))]
      simp
  have hy_eq : y = ∑ i ∈ range len, (laneVal b x i % p) * 2 ^ (i * b) := by
    dsimp only [y, simdModP]
    rw [shiftLeft_one_eq_pow]
    have hb_eq' : ((x - p * (((x * mu) >>> s) &&& laneMask)) + (2 ^ (b - 1) - p) * rMask) >>> (b - 1) &&& rMask =
        ∑ i ∈ range len, bFun i * 2 ^ (i * b) := hborrow_eq
    rw [hb_eq', hr_eq]
    have hadd : (∑ i ∈ range len, (laneVal b x i % p) * 2 ^ (i * b)) +
        p * (∑ i ∈ range len, bFun i * 2 ^ (i * b)) =
        ∑ i ∈ range len, rFun i * 2 ^ (i * b) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hsub_eq := (hsc i (Finset.mem_range.mp hi)).2.2.2.2.2.2
      have hle := (hsc i (Finset.mem_range.mp hi)).2.2.2.2.2.1
      have : laneVal b x i % p + p * bFun i = rFun i := by
        rw [← hsub_eq]; exact Nat.sub_add_cancel hle
      calc (laneVal b x i % p) * 2 ^ (i * b) + p * (bFun i * 2 ^ (i * b))
          = (laneVal b x i % p + p * bFun i) * 2 ^ (i * b) := by ring
        _ = rFun i * 2 ^ (i * b) := by rw [this]
    exact Nat.sub_eq_of_eq_add hadd.symm
  have hmod_lt : ∀ i < len, laneVal b x i % p < p := fun i _ => Nat.mod_lt _ (by have := hp.1; omega)
  have hmod_lt_b : ∀ i < len, laneVal b x i % p < 2 ^ b := fun i hi => by
    have := hmod_lt i hi; have := hp.2.2.2.2.1
    have : 2 ^ (b - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨⟨hy_eq ▸ sum_lanes_lt hmod_lt_b, fun i hi => ?_⟩, fun i hi => ?_⟩
  · rw [hy_eq, laneVal_sum_lanes hmod_lt_b hi]; exact hmod_lt i hi
  · rw [hy_eq, laneVal_sum_lanes hmod_lt_b hi]

theorem simdMulModP_sound {p w s b len nx ny x y : ℕ} (hp : SimdParams p w s b)
    (hx : ValidPacked p b nx x) (hy : ValidPacked p b ny y)
    (hlen : nx + ny ≤ len) (hfit : min nx ny * (p - 1) * (p - 1) < 2 ^ w) :
    let mu := 2 ^ s / p; let rMask := mkMask b len; let laneMask := (2 ^ w - 1) * rMask
    let z := simdMulModP p b s mu rMask laneMask x y
    ValidPacked p b len z ∧ decodePoly p b len z = decodePoly p b nx x * decodePoly p b ny y := by
  intro mu rMask laneMask z
  have hb_pos : 1 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  let c : ℕ → ℕ := fun k => ∑ i ∈ range nx, if i ≤ k ∧ k - i < ny then laneVal b x i * laneVal b y (k - i) else 0
  have hc_lt_w : ∀ k, c k < 2 ^ w := by
    intro k
    have hcard : (Finset.filter (fun i => i ≤ k ∧ k - i < ny) (range nx)).card ≤ min nx ny := by
      refine le_min ?_ ?_
      · exact (Finset.card_filter_le _ _).trans (by simp)
      · have hinj : Set.InjOn (fun i => k - i) (Finset.filter (fun i => i ≤ k ∧ k - i < ny) (range nx)) := by
          intro a ha b' hb' h
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb'
          have ha' := Finset.mem_range.mp ha.1
          have hb'' := Finset.mem_range.mp hb'.1
          dsimp only at h
          omega
        calc _ = ((Finset.filter (fun i => i ≤ k ∧ k - i < ny) (range nx)).image (fun i => k - i)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (range ny).card := Finset.card_le_card (fun u hu => by
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2)
          _ = ny := by simp
    have hsum_le : c k ≤ min nx ny * ((p - 1) * (p - 1)) := by
      dsimp only [c]
      rw [← Finset.sum_filter]
      calc _ ≤ ∑ _i ∈ Finset.filter (fun i => i ≤ k ∧ k - i < ny) (range nx), (p - 1) * (p - 1) :=
            Finset.sum_le_sum fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_range] at hi
              exact Nat.mul_le_mul (by have := hx.2 i hi.1; omega) (by have := hy.2 (k - i) hi.2.2; omega)
        _ = (Finset.filter (fun i => i ≤ k ∧ k - i < ny) (range nx)).card * ((p - 1) * (p - 1)) := by simp
        _ ≤ min nx ny * ((p - 1) * (p - 1)) := Nat.mul_le_mul_right _ hcard
    exact lt_of_le_of_lt (by simpa [mul_assoc] using hsum_le) hfit
  have h2w_lt_2b : 2 ^ w < 2 ^ b := by
    have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hprod_eq : x * y = ∑ k ∈ range len, c k * 2 ^ (k * b) := by
    trans (∑ i ∈ range nx, laneVal b x i * 2 ^ (i * b)) * (∑ j ∈ range ny, laneVal b y j * 2 ^ (j * b))
    · rw [← sum_lanes_eq_of_lt hx.1, ← sum_lanes_eq_of_lt hy.1]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hre : ∀ i ∈ range nx, ∀ j ∈ range ny,
        laneVal b x i * 2 ^ (i * b) * (laneVal b y j * 2 ^ (j * b)) =
        (laneVal b x i * laneVal b y j) * 2 ^ ((i + j) * b) := fun i _ j _ => by
      rw [show (i + j) * b = i * b + j * b by ring, pow_add]; ring
    trans ∑ i ∈ range nx, ∑ j ∈ range ny, (laneVal b x i * laneVal b y j) * 2 ^ ((i + j) * b)
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hre i hi j hj
    · dsimp only [c]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm (s := range len)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have heq_f : ∀ k ∈ range len,
          (if i ≤ k ∧ k - i < ny then laneVal b x i * laneVal b y (k - i) else 0) * 2 ^ (k * b) =
          if i ≤ k ∧ k - i < ny then (laneVal b x i * laneVal b y (k - i)) * 2 ^ (k * b) else 0 :=
        fun k _ => by split_ifs <;> simp
      rw [Finset.sum_congr rfl heq_f, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun j => i + j) (fun k => k - i) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
      · intro k hk
        rw [Finset.mem_filter] at hk
        exact Finset.mem_range.mpr hk.2.2
      · intro j _; omega
      · intro k hk; rw [Finset.mem_filter] at hk; omega
      · intro j _; simp
  have hxy_lt : x * y < 2 ^ (len * b) :=
    hprod_eq ▸ sum_lanes_lt (fun k _ => (hc_lt_w k).trans h2w_lt_2b)
  have hxy_lanes : ∀ k < len, laneVal b (x * y) k < 2 ^ w := fun k hk => by
    rw [hprod_eq, laneVal_sum_lanes (fun j _ => (hc_lt_w j).trans h2w_lt_2b) hk]
    exact hc_lt_w k
  obtain ⟨hv, hlv⟩ := simdModP_sound hp hxy_lt hxy_lanes
  refine ⟨hv, ?_⟩
  unfold decodePoly
  have hpoly_eq : ∀ k ∈ range len,
      C (laneVal b z k : ZMod p) * X ^ k =
      C ((c k : ℕ) : ZMod p) * X ^ k := fun k hk => by
    have hk' := Finset.mem_range.mp hk
    have hzk : laneVal b z k = laneVal b (x * y) k % p := hlv k hk'
    rw [hzk, hprod_eq, laneVal_sum_lanes (fun j _ => (hc_lt_w j).trans h2w_lt_2b) hk']
    simp
  rw [Finset.sum_congr rfl hpoly_eq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  trans ∑ i ∈ range nx, ∑ j ∈ range ny,
      (C (laneVal b x i : ZMod p) * C (laneVal b y j : ZMod p)) * X ^ (i + j)
  · dsimp only [c]
    simp_rw [Nat.cast_sum, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := range len)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hite : ∀ k ∈ range len,
        C ((if i ≤ k ∧ k - i < ny then laneVal b x i * laneVal b y (k - i) else 0 : ℕ) : ZMod p) * X ^ k =
        if i ≤ k ∧ k - i < ny then (C (laneVal b x i : ZMod p) * C (laneVal b y (k - i) : ZMod p)) * X ^ k else 0 :=
      fun k _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
    refine (Finset.sum_nbij' (fun j => i + j) (fun k => k - i) ?_ ?_ ?_ ?_ ?_).symm
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_range.mpr hk.2.2
    · intro j _; omega
    · intro k hk; rw [Finset.mem_filter] at hk; omega
    · intro j _; simp
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring

theorem simdAddModP_sound {p w s b len x y : ℕ} (hp : SimdParams p w s b)
    (hx : ValidPacked p b len x) (hy : ValidPacked p b len y) (hfit : 2 * (p - 1) < 2 ^ w) :
    let mu := 2 ^ s / p; let rMask := mkMask b len; let laneMask := (2 ^ w - 1) * rMask
    let z := simdAddModP p b s mu rMask laneMask x y
    ValidPacked p b len z ∧ decodePoly p b len z = decodePoly p b len x + decodePoly p b len y := by
  intro mu rMask laneMask z
  have h2w_lt_2b : 2 ^ w < 2 ^ b := by
    have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hadd_eq : x + y = ∑ i ∈ range len, (laneVal b x i + laneVal b y i) * 2 ^ (i * b) := by
    trans (∑ i ∈ range len, laneVal b x i * 2 ^ (i * b)) + (∑ i ∈ range len, laneVal b y i * 2 ^ (i * b))
    · rw [← sum_lanes_eq_of_lt hx.1, ← sum_lanes_eq_of_lt hy.1]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlt_w : ∀ i < len, laneVal b x i + laneVal b y i < 2 ^ w := fun i hi => by
    have := hx.2 i hi; have := hy.2 i hi; omega
  have hlt_b : ∀ i < len, laneVal b x i + laneVal b y i < 2 ^ b := fun i hi => (hlt_w i hi).trans h2w_lt_2b
  have hxy_lt : x + y < 2 ^ (len * b) := hadd_eq ▸ sum_lanes_lt hlt_b
  have hxy_l : ∀ i < len, laneVal b (x + y) i < 2 ^ w := fun i hi => by
    rw [hadd_eq, laneVal_sum_lanes hlt_b hi]; exact hlt_w i hi
  obtain ⟨hv, hlv⟩ := simdModP_sound hp hxy_lt hxy_l
  refine ⟨hv, ?_⟩
  unfold decodePoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hzk : laneVal b z i = laneVal b (x + y) i % p := hlv i hi'
  rw [hzk, hadd_eq, laneVal_sum_lanes hlt_b hi']
  simp [add_mul]

theorem simdSubModP_sound {p w s b len x y : ℕ} (hp : SimdParams p w s b)
    (hx : ValidPacked p b len x) (hy : ValidPacked p b len y) (hfit : 2 * p ≤ 2 ^ w) :
    let mu := 2 ^ s / p; let rMask := mkMask b len; let laneMask := (2 ^ w - 1) * rMask
    let z := simdSubModP p b s mu rMask laneMask x y
    ValidPacked p b len z ∧ decodePoly p b len z = decodePoly p b len x - decodePoly p b len y := by
  intro mu rMask laneMask z
  have hb_pos : 1 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  have h2w_lt_2b : 2 ^ w < 2 ^ b := by
    have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hrMask_eq : rMask = ∑ i ∈ range len, 1 * 2 ^ (i * b) := by
    simpa [rMask] using mkMask_eq_sum b hb_pos len
  have hsub_eq : x + p * rMask - y =
      ∑ i ∈ range len, (laneVal b x i + p - laneVal b y i) * 2 ^ (i * b) := by
    have hadd : (∑ i ∈ range len, (laneVal b x i + p - laneVal b y i) * 2 ^ (i * b)) + y =
        x + p * rMask := by
      conv_rhs => rw [sum_lanes_eq_of_lt hx.1, hrMask_eq, Finset.mul_sum]
      conv_lhs => arg 2; rw [sum_lanes_eq_of_lt hy.1]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hy.2 i (Finset.mem_range.mp hi)
      have hle : laneVal b y i ≤ laneVal b x i + p := by omega
      calc (laneVal b x i + p - laneVal b y i) * 2 ^ (i * b) + laneVal b y i * 2 ^ (i * b)
          = (laneVal b x i + p - laneVal b y i + laneVal b y i) * 2 ^ (i * b) := by ring
        _ = (laneVal b x i + p) * 2 ^ (i * b) := by rw [Nat.sub_add_cancel hle]
        _ = laneVal b x i * 2 ^ (i * b) + p * (1 * 2 ^ (i * b)) := by ring
    exact Nat.sub_eq_of_eq_add hadd.symm
  have hlt_w : ∀ i < len, laneVal b x i + p - laneVal b y i < 2 ^ w := fun i hi => by
    have := hx.2 i hi; omega
  have hlt_b : ∀ i < len, laneVal b x i + p - laneVal b y i < 2 ^ b := fun i hi => (hlt_w i hi).trans h2w_lt_2b
  have hxy_lt : x + p * rMask - y < 2 ^ (len * b) := hsub_eq ▸ sum_lanes_lt hlt_b
  have hxy_l : ∀ i < len, laneVal b (x + p * rMask - y) i < 2 ^ w := fun i hi => by
    rw [hsub_eq, laneVal_sum_lanes hlt_b hi]; exact hlt_w i hi
  obtain ⟨hv, hlv⟩ := simdModP_sound hp hxy_lt hxy_l
  refine ⟨hv, ?_⟩
  unfold decodePoly
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hzk : laneVal b z i = laneVal b (x + p * rMask - y) i % p := hlv i hi'
  rw [hzk, hsub_eq, laneVal_sum_lanes hlt_b hi']
  have hle : laneVal b y i ≤ laneVal b x i + p := by have := hy.2 i hi'; omega
  simp only [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
    map_sub, sub_mul]



lemma laneVal_zero (b i : ℕ) : laneVal b 0 i = 0 := by
  simp [laneVal]

lemma laneVal_of_ge {b len x i : ℕ} (hx : x < 2 ^ (len * b)) (hi : len ≤ i) :
    laneVal b x i = 0 := by
  unfold laneVal
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right b hi)))]
  simp

lemma validPacked_mono_p {p b len1 len2 x : ℕ} (hp : 0 < p) (h : len1 ≤ len2)
    (hx : ValidPacked p b len1 x) : ValidPacked p b len2 x := by
  refine ⟨hx.1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b h)), fun i _ => ?_⟩
  by_cases h1 : i < len1
  · exact hx.2 i h1
  · rw [laneVal_of_ge hx.1 (by omega)]; exact hp

lemma validPacked_shrink {p b len1 len2 x : ℕ} (h : len1 ≤ len2)
    (hsmall : x < 2 ^ (len1 * b)) (hx : ValidPacked p b len2 x) :
    ValidPacked p b len1 x ∧ decodePoly p b len2 x = decodePoly p b len1 x := by
  refine ⟨⟨hsmall, fun i hi => hx.2 i (lt_of_lt_of_le hi h)⟩, ?_⟩
  unfold decodePoly
  symm
  refine Finset.sum_subset (Finset.range_mono h) fun i hi1 hi2 => ?_
  rw [Finset.mem_range] at hi1 hi2
  rw [laneVal_of_ge hsmall (by omega)]
  simp

lemma decodePoly_mono {p b len1 len2 x : ℕ} (h : len1 ≤ len2) (hx : x < 2 ^ (len1 * b)) :
    decodePoly p b len2 x = decodePoly p b len1 x := by
  unfold decodePoly
  symm
  refine Finset.sum_subset (Finset.range_mono h) fun i hi1 hi2 => ?_
  rw [Finset.mem_range] at hi1 hi2
  rw [laneVal_of_ge hx (by omega)]
  simp

lemma decodePoly_shift_one {p b len : ℕ} (hp : 2 ≤ p) (hb : 2 ≤ b) (h2 : 2 ≤ len) :
    ValidPacked p b len (Nat.shiftLeft 1 b) ∧ decodePoly p b len (Nat.shiftLeft 1 b) = X := by
  have h1b : Nat.shiftLeft 1 b = 2 ^ b := shiftLeft_one_eq_pow b
  have hlt : 2 ^ b < 2 ^ (len * b) := Nat.pow_lt_pow_right (by decide) (by nlinarith)
  have hval : ∀ i, laneVal b (2 ^ b) i = if i = 1 then 1 else 0 := by
    intro i
    unfold laneVal
    rw [Nat.shiftRight_eq_div_pow]
    by_cases hi : i = 1
    · subst hi; simp only [one_mul, if_true]
      rw [Nat.div_self (by positivity), Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) (by omega))]
    · simp only [hi, if_false]
      rcases Nat.eq_zero_or_pos i with rfl | hip
      · simp
      · have hge2 : 2 ≤ i := by omega
        have : 2 ^ b < 2 ^ (i * b) := Nat.pow_lt_pow_right (by decide) (by nlinarith)
        rw [Nat.div_eq_of_lt this]; simp
  rw [h1b]
  refine ⟨⟨hlt, fun i _ => by rw [hval]; split_ifs <;> omega⟩, ?_⟩
  unfold decodePoly
  rw [Finset.sum_eq_single 1]
  · simp [hval]
  · intro i _ hi; simp [hval, hi]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

lemma decodePoly_one {p b len : ℕ} (hp : 2 ≤ p) (hb : 1 ≤ b) (hl : 1 ≤ len) :
    ValidPacked p b len 1 ∧ decodePoly p b len 1 = 1 := by
  have hlt : 1 < 2 ^ (len * b) := one_lt_pow₀ (by decide) (by nlinarith)
  have hval : ∀ i, laneVal b 1 i = if i = 0 then 1 else 0 := by
    intro i
    unfold laneVal
    rw [Nat.shiftRight_eq_div_pow]
    cases i with
    | zero =>
      simp only [zero_mul, pow_zero, Nat.div_one, if_true]
      exact Nat.mod_eq_of_lt (one_lt_pow₀ (by decide : 1 < 2) (by omega : b ≠ 0))
    | succ i' =>
      simp only [Nat.succ_ne_zero, if_false]
      have hpos_ib : 1 < 2 ^ ((i' + 1) * b) := one_lt_pow₀ (by decide : 1 < 2) (by nlinarith)
      rw [Nat.div_eq_of_lt hpos_ib]; simp
  refine ⟨⟨hlt, fun i _ => by rw [hval]; split_ifs <;> omega⟩, ?_⟩
  unfold decodePoly
  rw [Finset.sum_eq_single 0]
  · simp [hval]
  · intro i _ hi; simp [hval, hi]
  · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0

/-! #### Fast `O(log m)` Butterfly Reversal & `ValidPacked` preservation -/

def mkRevMasks (b : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, tot =>
    let half := 1 <<< k
    let grp := half <<< 1
    let shift := half * b
    let mask := ((1 <<< shift) - 1) * (((1 <<< (tot * b)) - 1) / ((1 <<< (grp * b)) - 1))
    (mask, shift) :: mkRevMasks b k tot

def applyRev : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (m, sh) :: ms, x => applyRev ms (((x &&& m) <<< sh) ||| ((x >>> sh) &&& m))

-- Soundness of lane permutation via mask check: if `x` is valid packed in `tot` lanes,
-- then a butterfly step with `mask = ∑_{i < tot, bit k i = 0} (2^b-1)*2^(i*b)` and `sh = 2^k * b`
-- swaps lane `i` with lane `i ^^^ 2^k`, keeping `ValidPacked p b tot`.
lemma validPacked_butterfly {p b k tot x : ℕ} (hb : 1 ≤ b) (hdvd : 2 ^ (k + 1) ∣ tot)
    (hx : ValidPacked p b tot x) :
    let half := 2 ^ k
    let grp := 2 ^ (k + 1)
    let sh := half * b
    let mask := (2 ^ sh - 1) * ((2 ^ (tot * b) - 1) / (2 ^ (grp * b) - 1))
    let y := ((x &&& mask) <<< sh) ||| ((x >>> sh) &&& mask)
    ValidPacked p b tot y ∧ ∀ i < tot, laneVal b y i = laneVal b x (i ^^^ half) := by
  intro half grp sh mask y
  have hgrp_pos : 0 < grp := Nat.pos_of_ne_zero (by positivity)
  have hhalf_pos : 0 < half := Nat.pos_of_ne_zero (by positivity)
  obtain ⟨t, ht⟩ := hdvd
  have hmask_eq : mask = ∑ j ∈ range t, (2 ^ sh - 1) * 2 ^ (j * (grp * b)) := by
    have hgeom : (2 ^ (grp * b) - 1) * ∑ j ∈ range t, (2 ^ (grp * b)) ^ j = (2 ^ (grp * b)) ^ t - 1 := by
      rw [mul_comm]; exact geom_sum_mul_of_one_le (Nat.one_le_pow _ _ (by decide)) t
    have hpow_tot : (2 ^ (grp * b)) ^ t = 2 ^ (tot * b) := by
      rw [← pow_mul, ht]; congr 1; ring
    have hpow_j : ∀ j, (2 ^ (grp * b)) ^ j = 2 ^ (j * (grp * b)) := fun j => by
      rw [← pow_mul, mul_comm]
    simp_rw [hpow_j] at hgeom
    have hgt : 1 < 2 ^ (grp * b) := one_lt_pow₀ (by decide) (by nlinarith)
    have hdiv : (2 ^ (tot * b) - 1) / (2 ^ (grp * b) - 1) = ∑ j ∈ range t, 2 ^ (j * (grp * b)) := by
      rw [← hpow_tot]
      have hpow_eq_t : (2 ^ (grp * b)) ^ t = 2 ^ (t * (grp * b)) := by rw [← pow_mul, mul_comm]
      rw [hpow_eq_t, ← hgeom, Nat.mul_div_cancel_left _ (by omega)]
    rw [show mask = (2 ^ sh - 1) * ((2 ^ (tot * b) - 1) / (2 ^ (grp * b) - 1)) from rfl,
      hdiv, Finset.mul_sum]
  have hmask_tb : ∀ pos < tot * b, mask.testBit pos = decide ((pos / b) % grp < half) := by
    intro pos hpos
    rw [hmask_eq]
    have hf : ∀ j < t, 2 ^ sh - 1 < 2 ^ (grp * b) := fun _ _ => by
      have : sh < grp * b := by
        dsimp only [sh, half, grp]; rw [pow_succ]; nlinarith [Nat.one_le_pow k 2 (by decide)]
      exact (Nat.sub_lt (by positivity) (by decide)).trans (Nat.pow_lt_pow_right (by decide) this)
    let j := pos / (grp * b)
    let r := pos % (grp * b)
    have hj : j < t := Nat.div_lt_of_lt_mul (by
      have : grp * b * t = tot * b := by rw [ht]; ring
      rwa [this])
    have hr : r < grp * b := Nat.mod_lt pos (by nlinarith)
    have hpos_eq : pos = j * (grp * b) + r := by
      dsimp only [j, r]; rw [mul_comm]; exact (Nat.div_add_mod pos (grp * b)).symm
    rw [hpos_eq, testBit_sum_lanes hf hj hr, Nat.testBit_two_pow_sub_one]
    have : (j * (grp * b) + r) / b % grp = r / b := by
      have h1 : (j * (grp * b) + r) / b = j * grp + r / b := by
        rw [show j * (grp * b) = b * (j * grp) by ring, Nat.mul_add_div hb]
      rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))]
    rw [this]
    have hiff : r < sh ↔ r / b < half := by
      dsimp only [sh]
      constructor
      · intro h; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      · intro h; by_contra hge; push Not at hge
        have : half ≤ r / b := (Nat.le_div_iff_mul_le hb).mpr hge; omega
    simp [hiff]
  have hmask_lt : mask < 2 ^ (tot * b) := by
    rw [hmask_eq]
    have hf : ∀ j < t, 2 ^ sh - 1 < 2 ^ (grp * b) := fun _ _ => by
      have : sh < grp * b := by dsimp only [sh, half, grp]; rw [pow_succ]; nlinarith [Nat.one_le_pow k 2 (by decide)]
      exact (Nat.sub_lt (by positivity) (by decide)).trans (Nat.pow_lt_pow_right (by decide) this)
    have hlt := sum_lanes_lt hf
    have heq_t : t * (grp * b) = tot * b := by rw [ht]; ring
    rwa [heq_t] at hlt
  have hgrp2 : grp = 2 * half := by dsimp [grp, half]; rw [pow_succ, mul_comm]
  have hbit_xor : ∀ i : ℕ, (i % grp < half → i ^^^ half = i + half) ∧
      (half ≤ i % grp → i ^^^ half = i - half) := by
    intro i
    have hsplit : i = (i / grp) * grp + i % grp := by
      rw [mul_comm]; exact (Nat.div_add_mod i grp).symm
    constructor
    · intro hlt
      apply Nat.eq_of_testBit_eq; intro n
      rw [Nat.testBit_xor]
      have : half.testBit n = decide (n = k) := by
        dsimp only [half]; rw [Nat.testBit_two_pow]; simp [eq_comm]
      rw [this]
      by_cases hnk : n = k
      · subst hnk
        have hib : i.testBit n = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : i / half = (i / grp) * 2 + (i % grp) / half := by
            have h1 : i = half * ((i / grp) * 2) + i % grp := by
              calc i = i / grp * grp + i % grp := by rw [mul_comm]; exact (Nat.div_add_mod i grp).symm
                _ = i / grp * (2 * half) + i % grp := by rw [hgrp2]
                _ = half * (i / grp * 2) + i % grp := by ring
            calc i / half = (half * (i / grp * 2) + i % grp) / half := congrArg (· / half) h1
              _ = i / grp * 2 + i % grp / half := Nat.mul_add_div hhalf_pos (i / grp * 2) (i % grp)
          have : i / 2 ^ n = (i / grp) * 2 + (i % grp) / half := hdiv
          rw [this, Nat.div_eq_of_lt hlt, add_zero, Nat.mul_mod_left]; simp
        have hsum : (i + half).testBit n = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (i + half) / half = (i / grp) * 2 + 1 + (i % grp) / half := by
            have h1 : i + half = half * ((i / grp) * 2 + 1) + i % grp := by
              calc i + half = (i / grp * grp + i % grp) + half := by rw [mul_comm]; rw [Nat.div_add_mod i grp]
                _ = (i / grp * (2 * half) + i % grp) + half := by rw [hgrp2]
                _ = half * (i / grp * 2 + 1) + i % grp := by ring
            calc (i + half) / half = (half * (i / grp * 2 + 1) + i % grp) / half := congrArg (· / half) h1
              _ = i / grp * 2 + 1 + i % grp / half := Nat.mul_add_div hhalf_pos (i / grp * 2 + 1) (i % grp)
          have : (i + half) / 2 ^ n = (i / grp) * 2 + 1 + (i % grp) / half := hdiv
          rw [this, Nat.div_eq_of_lt hlt, add_zero]; simp [Nat.add_mod]
        simp [hib, hsum]
      · simp only [hnk, decide_false, Bool.xor_false]
        have hno_carry : ∀ _q : ℕ, (i + half).testBit n = i.testBit n := by
          intro _
          rcases lt_or_gt_of_ne hnk with hlt' | hgt'
          · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have : half = 2 ^ n * (2 ^ (k - n)) := by
              dsimp [half]; rw [← pow_add, Nat.add_sub_cancel' hlt'.le]
            rw [this, Nat.add_mul_div_left _ _ (by positivity)]
            have hev : 2 ^ (k - n) % 2 = 0 := by
              have : 2 ^ (k - n) = 2 * 2 ^ (k - n - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              rw [this, Nat.mul_mod_right]
            rw [Nat.add_mod, hev, add_zero, Nat.mod_mod]
          · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            have hpow_sp : 2 ^ n = grp * 2 ^ (n - (k + 1)) := by
              dsimp [grp]; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
            rw [hpow_sp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            congr 2; congr 1
            have : (i + half) / grp = i / grp := by
              conv_lhs => rw [hsplit]
              conv_rhs => rw [hsplit]
              have hlt_grp : i % grp + half < grp := by
                have : grp = 2 * half := by dsimp [grp, half]; rw [pow_succ, mul_comm]
                omega
              rw [show (i / grp) * grp + i % grp + half = (i % grp + half) + (i / grp) * grp by ring,
                Nat.add_mul_div_right _ _ hgrp_pos, Nat.div_eq_of_lt hlt_grp, zero_add]
              rw [show (i / grp) * grp + i % grp = i % grp + (i / grp) * grp by ring,
                Nat.add_mul_div_right _ _ hgrp_pos, Nat.div_eq_of_lt (Nat.mod_lt i hgrp_pos), zero_add]
            exact congrArg (· / 2 ^ (n - (k + 1))) this
        exact (hno_carry 0).symm
    · intro hge
      have hlt_grp : i % grp < grp := Nat.mod_lt i hgrp_pos
      have hsub_ge : half ≤ i := by
        have := Nat.div_add_mod i grp; omega
      apply Nat.eq_of_testBit_eq; intro n
      rw [Nat.testBit_xor]
      have : half.testBit n = decide (n = k) := by
        dsimp only [half]; rw [Nat.testBit_two_pow]; simp [eq_comm]
      rw [this]
      by_cases hnk : n = k
      · subst hnk
        have hib : i.testBit n = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : i / half = (i / grp) * 2 + (i % grp) / half := by
            have h1 : i = half * ((i / grp) * 2) + i % grp := by
              calc i = i / grp * grp + i % grp := by rw [mul_comm]; exact (Nat.div_add_mod i grp).symm
                _ = i / grp * (2 * half) + i % grp := by rw [hgrp2]
                _ = half * (i / grp * 2) + i % grp := by ring
            calc i / half = (half * (i / grp * 2) + i % grp) / half := congrArg (· / half) h1
              _ = i / grp * 2 + i % grp / half := Nat.mul_add_div hhalf_pos (i / grp * 2) (i % grp)
          have : i / 2 ^ n = (i / grp) * 2 + (i % grp) / half := hdiv
          rw [this, show (i % grp) / half = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
          simp [Nat.add_mod]
        have hsd : (i - half).testBit n = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hseq : i - half = half * ((i / grp) * 2) + (i % grp - half) := by
            have h1 : i - half = (i / grp) * grp + (i % grp - half) := by omega
            calc i - half = i / grp * grp + (i % grp - half) := h1
              _ = i / grp * (2 * half) + (i % grp - half) := by rw [hgrp2]
              _ = half * (i / grp * 2) + (i % grp - half) := by ring
          have hdiv : (i - half) / half = (i / grp) * 2 + (i % grp - half) / half := by
            calc (i - half) / half = (half * (i / grp * 2) + (i % grp - half)) / half := congrArg (· / half) hseq
              _ = i / grp * 2 + (i % grp - half) / half := Nat.mul_add_div hhalf_pos (i / grp * 2) (i % grp - half)
          have : (i - half) / 2 ^ n = (i / grp) * 2 + (i % grp - half) / half := hdiv
          rw [this, Nat.div_eq_of_lt (show i % grp - half < half by omega), add_zero, Nat.mul_mod_left]; simp
        simp [hib, hsd]
      · simp only [hnk, decide_false, Bool.xor_false]
        rcases lt_or_gt_of_ne hnk with hlt' | hgt'
        · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hsp : half = 2 ^ n * (2 ^ (k - n)) := by
            dsimp [half]; rw [← pow_add, Nat.add_sub_cancel' hlt'.le]
          have hadd_i : i = (i - half) + 2 ^ (k - n) * 2 ^ n := by rw [← mul_comm (2^n), ← hsp]; omega
          conv_lhs => rw [hadd_i]
          rw [Nat.add_mul_div_right _ _ (by positivity)]
          have hev : 2 ^ (k - n) % 2 = 0 := by
            have : 2 ^ (k - n) = 2 * 2 ^ (k - n - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            rw [this, Nat.mul_mod_right]
          rw [Nat.add_mod, hev, add_zero, Nat.mod_mod]
        · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow_sp : 2 ^ n = grp * 2 ^ (n - (k + 1)) := by
            dsimp [grp]; rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow_sp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 2; congr 1
          have hseq : i - half = (i % grp - half) + (i / grp) * grp := by omega
          rw [hseq, Nat.add_mul_div_right _ _ hgrp_pos,
            Nat.div_eq_of_lt (show i % grp - half < grp by omega), zero_add]
  have hy_tb : ∀ pos < tot * b, y.testBit pos = x.testBit ((pos / b ^^^ half) * b + pos % b) := by
    intro pos hpos
    set i := pos / b
    set r := pos % b
    have hi : i < tot := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : r < b := Nat.mod_lt pos hb
    have hdm_i : i / grp * grp + i % grp = i := by rw [mul_comm]; exact Nat.div_add_mod i grp
    have hmod_lt_i : i % grp < grp := Nat.mod_lt i hgrp_pos
    have hpeq : pos = i * b + r := by rw [mul_comm]; exact (Nat.div_add_mod pos b).symm
    dsimp only [y]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hmod : i % grp < half
    · have hmask_pos : mask.testBit pos = true := by
        rw [hmask_tb pos hpos]; exact decide_eq_true hmod
      have hleft_false : (decide (sh ≤ pos) && (x.testBit (pos - sh) && mask.testBit (pos - sh))) = false := by
        by_cases hs : sh ≤ pos
        · simp only [hs, decide_true, Bool.true_and]
          have hige : half ≤ i := by
            by_contra h0; push Not at h0
            have : (i + 1) * b ≤ half * b := Nat.mul_le_mul_right b h0
            have : pos < sh := by dsimp [sh]; nlinarith
            omega
          have hdiv_sub : (pos - sh) / b = i - half := by
            have h1' : pos - sh = b * (i - half) + r := by
              have h2' : sh + (b * (i - half) + r) = pos := by
                dsimp [sh]; rw [hpeq]
                have : half * b + b * (i - half) = (half + (i - half)) * b := by ring
                rw [← add_assoc, this, Nat.add_sub_cancel' hige]
              omega
            rw [h1', Nat.mul_add_div hb, Nat.div_eq_of_lt hr, add_zero]
          have hmod_sub : half ≤ ((pos - sh) / b) % grp := by
            have hdig : 1 ≤ i / grp := by
              by_contra h0; push Not at h0
              have hq0 : i / grp = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
              rw [hq0, zero_mul, zero_add] at hdm_i
              omega
            have h1 : i - half = (i / grp - 1) * grp + (i % grp + half) := by
              have h2' : (i / grp - 1) * grp + grp = i / grp * grp := by
                have h3' : (i / grp - 1) * grp + grp = (i / grp - 1 + 1) * grp := by ring
                rw [h3', Nat.sub_add_cancel hdig]
              have h4' : i / grp * grp + i % grp = (i / grp - 1) * grp + (i % grp + half) + half := by
                rw [← h2', hgrp2]; ring
              omega
            rw [hdiv_sub, h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega)]; omega
          have hm0 : mask.testBit (pos - sh) = false := by
            rw [hmask_tb (pos - sh) (by omega)]; exact decide_eq_false (by omega)
          simp [hm0]
        · simp [hs]
      rw [hleft_false, Bool.false_or, hmask_pos, Bool.and_true]
      congr 1
      have : sh + pos = (i + half) * b + r := by dsimp [sh]; rw [hpeq]; ring
      rw [this, (hbit_xor i).1 hmod]
    · push Not at hmod
      have hmask_pos : mask.testBit pos = false := by
        rw [hmask_tb pos hpos]; exact decide_eq_false (by rw [not_lt]; exact hmod)
      have hige : half ≤ i := by
        have hdm2 := hdm_i
        by_cases hq : i / grp = 0
        · rw [hq, zero_mul, zero_add] at hdm2; omega
        · have h1q : 1 ≤ i / grp := Nat.pos_of_ne_zero hq
          have : grp ≤ i / grp * grp := by simpa using Nat.mul_le_mul_right grp h1q
          omega
      have hs : sh ≤ pos := by
        have : half * b ≤ i * b := Nat.mul_le_mul_right b hige
        dsimp [sh]; omega
      have hdiv_sub : (pos - sh) / b = i - half := by
        have h1' : pos - sh = b * (i - half) + r := by
          have h2' : sh + (b * (i - half) + r) = pos := by
            dsimp [sh]; rw [hpeq]
            have : half * b + b * (i - half) = (half + (i - half)) * b := by ring
            rw [← add_assoc, this, Nat.add_sub_cancel' hige]
          omega
        rw [h1', Nat.mul_add_div hb, Nat.div_eq_of_lt hr, add_zero]
      have hm_sub : mask.testBit (pos - sh) = true := by
        rw [hmask_tb (pos - sh) (by omega), hdiv_sub]
        have hlt' : (i - half) % grp < half := by
          have h1 : i - half = (i / grp) * grp + (i % grp - half) := by omega
          rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        exact decide_eq_true hlt'
      rw [hmask_pos, Bool.and_false, Bool.or_false]
      simp only [hs, decide_true, Bool.true_and, hm_sub, Bool.and_true]
      congr 1
      rw [(hbit_xor i).2 hmod]
      dsimp [sh]; rw [hpeq]
      have h2' : half * b + (i - half) * b = i * b := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hige]
      omega
  have hy_lt : y < 2 ^ (tot * b) := by
    have h1 : (x &&& mask) <<< sh < 2 ^ (tot * b) := by
      have htb_false : ∀ pos ≥ tot * b, ((x &&& mask) <<< sh).testBit pos = false := by
        intro pos hpos
        rw [Nat.testBit_shiftLeft]
        by_cases hs : sh ≤ pos
        · simp only [hs, decide_true, Bool.true_and, Nat.testBit_and]
          by_cases hlt : pos - sh < tot * b
          · have ht_pos : 1 ≤ t := by
              by_contra h0; push Not at h0; interval_cases t
              simp only [mul_zero] at ht; rw [ht] at hlt; simp at hlt
            have htot_ge_grp : grp ≤ tot := by rw [ht]; exact Nat.le_mul_of_pos_right grp ht_pos
            have hi'_lo : tot - half ≤ (pos - sh) / b := by
              have hhalf_le : half ≤ tot := by omega
              have h1' : (tot - half) * b ≤ pos - sh := by
                have h2' : (tot - half) * b + sh = tot * b := by
                  dsimp [sh]; rw [Nat.sub_mul]
                  exact Nat.sub_add_cancel (Nat.mul_le_mul_right b hhalf_le)
                omega
              exact (Nat.le_div_iff_mul_le hb).mpr h1'
            have hi'_hi : (pos - sh) / b < tot := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
            have hmod_ge : half ≤ ((pos - sh) / b) % grp := by
              have htot_eq : (t - 1) * grp + grp = tot := by
                have h1' : (t - 1) * grp + grp = ((t - 1) + 1) * grp := by ring
                rw [h1', Nat.sub_add_cancel ht_pos, mul_comm, ht]
              have hdiv_eq : (pos - sh) / b / grp = t - 1 := by
                have hlo' : (t - 1) * grp ≤ (pos - sh) / b := by omega
                have hhi' : (pos - sh) / b < t * grp := by rw [mul_comm, ← ht]; exact hi'_hi
                exact Nat.div_eq_of_lt_le hlo' (by
                  rw [Nat.sub_add_cancel ht_pos]; exact hhi')
              have hdm := Nat.div_add_mod ((pos - sh) / b) grp
              rw [hdiv_eq] at hdm; rw [mul_comm] at hdm; omega
            have hmf : mask.testBit (pos - sh) = false := by
              rw [hmask_tb _ hlt]; simp; omega
            simp [hmf]
          · have hlt_x : pos - sh ≥ tot * b := by omega
            have hfx : x.testBit (pos - sh) = false :=
              Nat.testBit_lt_two_pow (hx.1.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt_x))
            simp [hfx]
        · simp [hs]
      by_contra hge; push Not at hge
      set z := (x &&& mask) <<< sh
      have hne0 : z ≠ 0 := by
        have hpos_p : 0 < 2 ^ (tot * b) := by positivity
        omega
      have hge_log : tot * b ≤ z.log2 := (Nat.le_log2 hne0).mpr hge
      have hlo_l : 2 ^ z.log2 ≤ z := Nat.log2_self_le hne0
      have hhi_l : z < 2 * 2 ^ z.log2 := by
        have := Nat.lt_log2_self (n := z); rwa [pow_succ, mul_comm] at this
      have hbit : z.testBit z.log2 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt_le (by omega) hhi_l]; simp
      rw [htb_false _ hge_log] at hbit
      contradiction
    have h2 : (x >>> sh) &&& mask < 2 ^ (tot * b) :=
      lt_of_le_of_lt Nat.and_le_right hmask_lt
    exact Nat.or_lt_two_pow h1 h2
  have hl : ∀ i < tot, laneVal b y i = laneVal b x (i ^^^ half) := by
    intro i hi
    apply Nat.eq_of_testBit_eq; intro r
    unfold laneVal; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hr : r < b
    · simp only [hr, decide_true, Bool.true_and]
      have hpos : i * b + r < tot * b := by nlinarith
      rw [hy_tb (i * b + r) hpos]
      have hdiv : (i * b + r) / b = i := by rw [mul_comm i b, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, add_zero]
      have hmod : (i * b + r) % b = r := by rw [mul_comm i b, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      rw [hdiv, hmod]
    · simp [hr]
  refine ⟨⟨hy_lt, fun i hi => ?_⟩, hl⟩
  rw [hl i hi]
  have hlt_tot : i ^^^ half < tot := by
    by_cases hmod : i % grp < half
    · rw [(hbit_xor i).1 hmod]
      have hdm := Nat.div_add_mod i grp
      have hdt := Nat.div_add_mod tot grp
      have htot_mod : tot % grp = 0 := by rw [ht, Nat.mul_mod_right]
      have hdiv_lt : i / grp < tot / grp := by
        by_contra hge; push Not at hge
        have : grp * (tot / grp) ≤ grp * (i / grp) := Nat.mul_le_mul_left grp hge
        omega
      have : grp * (i / grp + 1) ≤ grp * (tot / grp) := Nat.mul_le_mul_left grp hdiv_lt
      nlinarith
    · rw [(hbit_xor i).2 (by omega)]
      have hdm := Nat.div_add_mod i grp; omega
  exact hx.2 _ hlt_tot



lemma validPacked_applyRev {p b : ℕ} (hb : 1 ≤ b) :
    ∀ k tot x : ℕ, 2 ^ k ∣ tot → ValidPacked p b tot x →
      ValidPacked p b tot (applyRev (mkRevMasks b k tot) x) := by
  intro k
  induction k with
  | zero =>
    intro tot x _ hx
    simpa [mkRevMasks, applyRev] using hx
  | succ k ih =>
    intro tot x hdvd hx
    have hstep := (validPacked_butterfly hb hdvd hx).1
    simp only [mkRevMasks, applyRev]
    have h1 : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    have h2 : ((2 ^ k) <<< 1) = 2 ^ (k + 1) := by rw [Nat.shiftLeft_eq, pow_one, pow_succ]
    have h3 : (1 <<< (2 ^ k * b)) = 2 ^ (2 ^ k * b) := by rw [Nat.shiftLeft_eq, one_mul]
    have h4 : (1 <<< (tot * b)) = 2 ^ (tot * b) := by rw [Nat.shiftLeft_eq, one_mul]
    have h5 : (1 <<< (2 ^ (k + 1) * b)) = 2 ^ (2 ^ (k + 1) * b) := by rw [Nat.shiftLeft_eq, one_mul]
    simp only [h1, h2, h3, h4, h5]
    refine ih tot _ ((Nat.pow_dvd_pow 2 (Nat.le_succ k)).trans hdvd) ?_
    exact hstep

lemma validPacked_shift_shrink {p b tot sh m x : ℕ} (hp : 0 < p) (hb : 1 ≤ b)
    (hx : ValidPacked p b tot x) (hsub : sh + m ≤ tot) :
    ValidPacked p b m ((x >>> (sh * b)) &&& ((Nat.shiftLeft 1 (m * b)) - 1)) := by
  have hlt : ((x >>> (sh * b)) &&& ((Nat.shiftLeft 1 (m * b)) - 1)) < 2 ^ (m * b) := by
    rw [shiftLeft_one_eq_pow]
    have hle := Nat.and_le_right (n := x >>> (sh * b)) (m := 2 ^ (m * b) - 1)
    have hpos : 0 < 2 ^ (m * b) := by positivity
    omega
  refine ⟨hlt, fun i hi => ?_⟩
  have hl : laneVal b ((x >>> (sh * b)) &&& ((Nat.shiftLeft 1 (m * b)) - 1)) i =
      laneVal b x (sh + i) := by
    apply Nat.eq_of_testBit_eq; intro r
    unfold laneVal
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hr : r < b
    · rw [shiftLeft_one_eq_pow, Nat.testBit_two_pow_sub_one]
      have hpos : i * b + r < m * b := by nlinarith
      simp only [hr, decide_true, Bool.true_and, hpos, Bool.and_true]
      congr 1; ring
    · simp [hr]
  rw [hl]
  exact hx.2 (sh + i) (by omega)

lemma validPacked_shift_no_mask {p b tot sh m x : ℕ} (hp : 0 < p) (hb : 1 ≤ b)
    (hx : ValidPacked p b tot x) (hm : sh + m = tot) (hsmall : x >>> (sh * b) < 2 ^ (m * b)) :
    ValidPacked p b m (x >>> (sh * b)) := by
  have h := validPacked_shift_shrink (p := p) (b := b) (tot := tot) (sh := sh) (m := m) (x := x) hp hb hx (by omega)
  have heq : (x >>> (sh * b)) &&& (Nat.shiftLeft 1 (m * b) - 1) = x >>> (sh * b) := by
    rw [shiftLeft_one_eq_pow]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hk : k < m * b
    · simp [hk]
    · simp only [hk, decide_false, Bool.and_false]
      rw [Nat.testBit_lt_two_pow (hsmall.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_not_lt hk)))]
  rwa [heq] at h

lemma validPacked_and_mask {p b tot m x : ℕ} (hp : 0 < p) (hb : 1 ≤ b)
    (hx : ValidPacked p b tot x) (hm : m ≤ tot) :
    ValidPacked p b m (x &&& ((Nat.shiftLeft 1 (m * b)) - 1)) := by
  simpa using validPacked_shift_shrink (sh := 0) hp hb hx (by omega)

lemma and_two_pow_sub_one_eq_self {x k : ℕ} (hx : x < 2 ^ k) :
    x &&& (Nat.shiftLeft 1 k - 1) = x := by
  rw [shiftLeft_one_eq_pow]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < k
  · simp [hi]
  · simp only [hi, decide_false, Bool.and_false]
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_not_lt hi)))]

lemma shiftRight_zero_iff_lt {x k : ℕ} : x >>> k = 0 ↔ x < 2 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff]
  simp [show (2 ^ k) ≠ 0 by positivity]

/-! #### Verified Barrett multiplication modulo monic `Q` of degree `m` -/

def barrettMul (p b s mu rMask laneMask m maskMB Q invRevQ : ℕ)
    (revMs : List (ℕ × ℕ)) (revShift : ℕ) (x y : ℕ) : ℕ × Bool :=
  let t := simdMulModP p b s mu rMask laneMask x y
  let tHi := t >>> (m * b)
  let rHi := applyRev revMs tHi >>> revShift
  let qRev := simdMulModP p b s mu rMask laneMask rHi invRevQ &&& maskMB
  let q := applyRev revMs qRev >>> revShift
  let qQ := simdMulModP p b s mu rMask laneMask q Q
  let r := simdSubModP p b s mu rMask laneMask t qQ
  (r &&& maskMB, (r >>> (m * b) == 0) && (q < 2 ^ (m * b)))

theorem barrettMul_sound {p w s b len m logM Q invRevQ x y : ℕ}
    (hp : SimdParams p w s b)
    (hm : 1 ≤ m) (hlogM : m ≤ 2 ^ logM)
    (hlen : 2 * m + 2 ≤ len)
    (hfit : (m + 1) * (p - 1) * (p - 1) < 2 ^ w)
    (hfit_sub : 2 * p ≤ 2 ^ w)
    (hQ : ValidPacked p b (m + 1) Q)
    (hinv : ValidPacked p b m invRevQ)
    (hx : ValidPacked p b m x)
    (hy : ValidPacked p b m y) :
    let mu := 2 ^ s / p
    let rMask := mkMask b len
    let laneMask := (2 ^ w - 1) * rMask
    let maskMB := Nat.shiftLeft 1 (m * b) - 1
    let revMs := mkRevMasks b logM (2 ^ logM)
    let revShift := (2 ^ logM - m) * b
    let res := barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift x y
    res.2 = true →
      ValidPacked p b m res.1 ∧
      decodePoly p b (m + 1) Q ∣
        decodePoly p b m x * decodePoly p b m y - decodePoly p b m res.1 := by
  intro mu rMask laneMask maskMB revMs revShift res hok
  have hp_pos : 0 < p := by have := hp.1; omega
  have hb_pos : 1 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  dsimp only [res, barrettMul] at hok ⊢
  rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨hr0, hq_lt⟩ := hok
  set t := simdMulModP p b s mu rMask laneMask x y
  set tHi := t >>> (m * b)
  set rHi := applyRev revMs tHi >>> revShift
  set qRev := simdMulModP p b s mu rMask laneMask rHi invRevQ &&& maskMB
  set q := applyRev revMs qRev >>> revShift
  set qQ := simdMulModP p b s mu rMask laneMask q Q
  set r := simdSubModP p b s mu rMask laneMask t qQ
  have hfit_m : min m m * (p - 1) * (p - 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hfit
  have hfit_qQ : min m (m + 1) * (p - 1) * (p - 1) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hfit
  obtain ⟨ht_v, ht_eq⟩ := simdMulModP_sound hp hx hy (by omega : m + m ≤ len) hfit_m
  -- Show q is ValidPacked p b m using validPacked_applyRev!
  have htHi_v : ValidPacked p b (2 ^ logM) tHi := by
    have h1 : ValidPacked p b (len - m) tHi := by
      have hsh_lt : tHi < 2 ^ ((len - m) * b) := by
        dsimp only [tHi]
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show m * b + (len - m) * b = len * b by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega : m ≤ len)]]
        exact ht_v.1
      exact validPacked_shift_no_mask hp_pos hb_pos ht_v (by omega) hsh_lt
    -- Shrink to 2^logM if needed? We only need `tHi < 2^(m*b)` from `t < 2^(2m*b)`!
    have ht_2m : t < 2 ^ ((2 * m) * b) := by
      have := ht_eq
      have hdg : ∀ i, 2 * m ≤ i → laneVal b t i = 0 := by
        intro i hi
        by_cases hlt : i < len
        · have hco := congrArg (fun P : (ZMod p)[X] => P.coeff i) ht_eq
          have hL : (decodePoly p b len t).coeff i = (laneVal b t i : ZMod p) := by
            unfold decodePoly
            rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
            · simp [coeff_C_mul, coeff_X_pow]
            · intro j _ hj; simp [coeff_C_mul, coeff_X_pow, hj.symm]
            · intro hi'; exact absurd (Finset.mem_range.mpr hlt) hi'
          have hR : (decodePoly p b m x * decodePoly p b m y).coeff i = 0 := by
            rw [Polynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ab hab => ?_
            have hsum : ab.1 + ab.2 = i := by simpa using hab
            by_cases ha : ab.1 < m
            · have hb' : m ≤ ab.2 := by omega
              have : (decodePoly p b m y).coeff ab.2 = 0 := by
                unfold decodePoly; rw [Polynomial.finsetSum_coeff]
                refine Finset.sum_eq_zero fun j hj => ?_
                have := Finset.mem_range.mp hj
                simp [coeff_C_mul, coeff_X_pow, show ab.2 ≠ j by omega]
              rw [this, mul_zero]
            · have : (decodePoly p b m x).coeff ab.1 = 0 := by
                unfold decodePoly; rw [Polynomial.finsetSum_coeff]
                refine Finset.sum_eq_zero fun j hj => ?_
                have := Finset.mem_range.mp hj
                simp [coeff_C_mul, coeff_X_pow, show ab.1 ≠ j by omega]
              rw [this, zero_mul]
          rw [hL, hR] at hco
          have hdiv := (ZMod.natCast_eq_zero_iff (laneVal b t i) p).mp hco
          exact Nat.eq_zero_of_dvd_of_lt hdiv (ht_v.2 i hlt)
        · exact laneVal_of_ge ht_v.1 (by omega)
      have ht_sum : t = ∑ i ∈ range len, laneVal b t i * 2 ^ (i * b) := sum_lanes_eq_of_lt ht_v.1
      rw [ht_sum]
      have hsub : ∑ i ∈ range len, laneVal b t i * 2 ^ (i * b) =
          ∑ i ∈ range (2 * m), laneVal b t i * 2 ^ (i * b) := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi2 => ?_
        rw [Finset.mem_range] at hi2
        rw [hdg i (by omega), zero_mul]
      rw [hsub]
      exact sum_lanes_lt (fun i hi => (ht_v.2 i (by omega)).trans_le (by
        have := hp.2.2.2.2.1; have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show b - 1 ≤ b by omega); omega))
    have htHi_m : tHi < 2 ^ (m * b) := by
      dsimp only [tHi]; rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add, show m * b + m * b = 2 * m * b by ring]; exact ht_2m
    have htHi_vm : ValidPacked p b m tHi := by
      refine ⟨htHi_m, fun i hi => ?_⟩
      have := validPacked_shift_shrink hp_pos hb_pos ht_v (sh := m) (m := m) (by omega)
      have h := this.2 i hi
      rwa [and_two_pow_sub_one_eq_self htHi_m] at h
    exact validPacked_mono_p hp_pos hlogM htHi_vm
  have hrev_tHi := validPacked_applyRev hb_pos logM (2 ^ logM) tHi (dvd_refl _) htHi_v
  have hrHi_lt : rHi < 2 ^ (m * b) := by
    dsimp only [rHi, revShift]
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, show (2 ^ logM - m) * b + m * b = 2 ^ logM * b by
      rw [← Nat.add_mul, Nat.sub_add_cancel hlogM]]
    exact hrev_tHi.1
  have hrHi_v : ValidPacked p b m rHi :=
    validPacked_shift_no_mask hp_pos hb_pos hrev_tHi (Nat.sub_add_cancel hlogM) hrHi_lt
  -- Wait: use hfit_qRev or just check applyRev preserves < p!
  have hqRev_raw := (simdMulModP_sound hp hrHi_v hinv (by omega : m + m ≤ len) hfit_m).1
  have hqRev_vm : ValidPacked p b m qRev := validPacked_and_mask hp_pos hb_pos hqRev_raw (by omega)
  have hqRev_vtot : ValidPacked p b (2 ^ logM) qRev := validPacked_mono_p hp_pos hlogM hqRev_vm
  have hrev_qRev := validPacked_applyRev hb_pos logM (2 ^ logM) qRev (dvd_refl _) hqRev_vtot
  have hq_v : ValidPacked p b m q :=
    validPacked_shift_no_mask hp_pos hb_pos hrev_qRev (by omega) hq_lt
  obtain ⟨hqQ_v, hqQ_eq⟩ := simdMulModP_sound hp hq_v hQ (by omega : m + (m + 1) ≤ len) hfit_qQ
  obtain ⟨hr_v, hr_eq⟩ := simdSubModP_sound hp ht_v hqQ_v hfit_sub
  have hr_lt : r < 2 ^ (m * b) := shiftRight_zero_iff_lt.mp hr0
  have hr_and : r &&& maskMB = r := and_two_pow_sub_one_eq_self hr_lt
  obtain ⟨hr_vm, hdec_r⟩ := validPacked_shrink (by omega : m ≤ len) hr_lt hr_v
  rw [hr_and]
  refine ⟨hr_vm, ⟨decodePoly p b m q, ?_⟩⟩
  rw [← hdec_r, hr_eq, ht_eq, hqQ_eq]
  ring

/-! #### Verified `powModQ`, Brent-Kung `compModQ`, and `frobPow` -/

def powModQ (p b s mu rMask laneMask m maskMB Q invRevQ : ℕ)
    (revMs : List (ℕ × ℕ)) (revShift : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → ℕ × Bool
  | 0, e, _, acc, ok => (acc, ok && (e == 0))
  | fuel + 1, e, base, acc, ok =>
    if e == 0 then (acc, ok)
    else
      let (acc', ok1) :=
        if e &&& 1 == 1 then
          barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift acc base
        else (acc, true)
      let (base', ok2) :=
        if e >>> 1 == 0 then (base, true)
        else barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift base base
      powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fuel (e >>> 1) base' acc' (ok && ok1 && ok2)

lemma powModQ_sound {p w s b len m logM Q invRevQ : ℕ}
    (hp : SimdParams p w s b) (hm : 1 ≤ m) (hlogM : m ≤ 2 ^ logM)
    (hlen : 2 * m + 2 ≤ len)
    (hfit : (m + 1) * (p - 1) * (p - 1) < 2 ^ w) (hfit_sub : 2 * p ≤ 2 ^ w)
    (hQ : ValidPacked p b (m + 1) Q) (hinv : ValidPacked p b m invRevQ) :
    let mu := 2 ^ s / p; let rMask := mkMask b len; let laneMask := (2 ^ w - 1) * rMask
    let maskMB := Nat.shiftLeft 1 (m * b) - 1
    let revMs := mkRevMasks b logM (2 ^ logM); let revShift := (2 ^ logM - m) * b
    ∀ fuel e base acc ok,
      ValidPacked p b m base → ValidPacked p b m acc →
      let res := powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fuel e base acc ok
      res.2 = true →
        ValidPacked p b m res.1 ∧
        decodePoly p b (m + 1) Q ∣
          decodePoly p b m acc * (decodePoly p b m base) ^ e - decodePoly p b m res.1 := by
  intro mu rMask laneMask maskMB revMs revShift fuel
  induction fuel with
  | zero =>
    intro e base acc ok _ hacc res hok
    dsimp only [res, powModQ] at hok ⊢
    rw [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨_, rfl⟩
    exact ⟨hacc, by simp⟩
  | succ fuel ih =>
    intro e base acc ok hbase hacc res hok
    dsimp only [res, powModQ] at hok ⊢
    by_cases he0 : e == 0
    · simp only [he0, if_true] at hok ⊢
      have he : e = 0 := beq_iff_eq.mp he0
      subst he; exact ⟨hacc, by simp⟩
    · simp only [he0, if_false] at hok ⊢
      set Qp := decodePoly p b (m + 1) Q
      have hacc'_imp :
          let p1 := if (e &&& 1 == 1) then
              barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift acc base
            else (acc, true)
          p1.2 = true → ValidPacked p b m p1.1 ∧
            Qp ∣ decodePoly p b m acc * (decodePoly p b m base) ^ (e % 2) - decodePoly p b m p1.1 := by
        intro p1 hp1
        dsimp only [p1] at hp1 ⊢
        by_cases hodd : (e &&& 1 == 1)
        · simp only [hodd, if_true] at hp1 ⊢
          have he1 : e % 2 = 1 := by
            have := beq_iff_eq.mp hodd
            rw [Nat.and_one_is_mod] at this; exact this
          rw [he1, pow_one]
          exact barrettMul_sound hp hm hlogM hlen hfit hfit_sub hQ hinv hacc hbase hp1
        · simp only [hodd, if_false] at hp1 ⊢
          have he0' : e % 2 = 0 := by
            have hne : e &&& 1 ≠ 1 := fun h => hodd (beq_iff_eq.mpr h)
            rw [Nat.and_one_is_mod] at hne; omega
          refine ⟨hacc, ?_⟩; simp [he0']
      have hsq_p :
          let p2 := if (e >>> 1 == 0) then (base, true)
            else barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift base base
          p2.2 = true → ValidPacked p b m p2.1 ∧
            (e / 2 = 0 ∨ Qp ∣ decodePoly p b m base * decodePoly p b m base - decodePoly p b m p2.1) := by
        intro p2 hok2
        dsimp only [p2] at hok2 ⊢
        by_cases h0 : (e >>> 1 == 0)
        · simp only [h0, if_true]
          exact ⟨hbase, by
            have : e >>> 1 = 0 := beq_iff_eq.mp h0
            rw [Nat.shiftRight_eq_div_pow, pow_one] at this; exact Or.inl this⟩
        · simp only [h0, if_false] at hok2 ⊢
          have ⟨hv, hd⟩ := barrettMul_sound hp hm hlogM hlen hfit hfit_sub hQ hinv hbase hbase hok2
          exact ⟨hv, Or.inr hd⟩
      -- extract ok1 = true and ok2 = true
      set p1 := if (e &&& 1 == 1) then
          barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift acc base
        else (acc, true)
      set p2 := if (e >>> 1 == 0) then (base, true)
        else barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift base base
      have hrest : (powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fuel
          (e >>> 1) p2.1 p1.1 (ok && p1.2 && p2.2)).2 = true := hok
      have hmono_ok : ∀ fl ee bb aa ob,
          (powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fl ee bb aa ob).2 = true →
          ob = true := by
        intro fl; induction fl with
        | zero => intro ee bb aa ob h; dsimp [powModQ] at h; exact (Bool.and_eq_true _ _ |>.mp h).1
        | succ fl ihf =>
          intro ee bb aa ob h; dsimp [powModQ] at h
          by_cases hez : (ee == 0) = true
          · simp only [hez, if_true] at h; exact h
          · simp only [hez, Bool.false_eq_true, if_false] at h
            have := ihf _ _ _ _ h
            exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp this).1).1
      have hobs := hmono_ok _ _ _ _ _ hrest
      have hok1 : p1.2 = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hobs).1).2
      have hok2 : p2.2 = true := (Bool.and_eq_true _ _ |>.mp hobs).2
      obtain ⟨hp1v, hp1d⟩ := hacc'_imp hok1
      obtain ⟨hp2v, hp2d⟩ := hsq_p hok2
      obtain ⟨hrv, hrd⟩ := ih (e >>> 1) p2.1 p1.1 (ok && p1.2 && p2.2) hp2v hp1v hrest
      refine ⟨hrv, ?_⟩
      have he_eq : e = e % 2 + 2 * (e / 2) := (Nat.mod_add_div e 2).symm
      have hesh : e >>> 1 = e / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
      rw [hesh] at hrd
      rcases hp2d with hd0 | hd2
      · have hzero_keep : ∀ fl bb aa ob,
            (powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fl 0 bb aa ob).1 = aa := by
          intro fl; cases fl <;> simp [powModQ]
        have hpeq : (powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fuel (e >>> 1) p2.1 p1.1 (ok && p1.2 && p2.2)).1 = p1.1 := by
          rw [hesh, hd0]; exact hzero_keep fuel p2.1 p1.1 (ok && p1.2 && p2.2)
        have he_eq' : e = e % 2 := by omega
        change Qp ∣ decodePoly p b m acc * decodePoly p b m base ^ e -
          decodePoly p b m (powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fuel (e >>> 1) p2.1 p1.1 (ok && p1.2 && p2.2)).1
        rw [hpeq, show (decodePoly p b m base) ^ e = (decodePoly p b m base) ^ (e % 2) by congr 1]
        exact hp1d
      · have hpow_step : Qp ∣ (decodePoly p b m base * decodePoly p b m base) ^ (e / 2) -
            (decodePoly p b m p2.1) ^ (e / 2) :=
          hd2.trans (sub_dvd_pow_sub_pow (decodePoly p b m base * decodePoly p b m base)
            (decodePoly p b m p2.1) (e / 2))
        have hstep1 : Qp ∣ decodePoly p b m acc * (decodePoly p b m base) ^ e -
            decodePoly p b m p1.1 * (decodePoly p b m base) ^ (2 * (e / 2)) := by
          have hpowe : (decodePoly p b m base) ^ e =
              (decodePoly p b m base) ^ (e % 2) * (decodePoly p b m base) ^ (2 * (e / 2)) := by
            rw [← pow_add, ← he_eq]
          have : decodePoly p b m acc * (decodePoly p b m base) ^ e -
              decodePoly p b m p1.1 * (decodePoly p b m base) ^ (2 * (e / 2)) =
              (decodePoly p b m acc * (decodePoly p b m base) ^ (e % 2) - decodePoly p b m p1.1) *
                (decodePoly p b m base) ^ (2 * (e / 2)) := by
            rw [hpowe]; ring
          rw [this]; exact dvd_mul_of_dvd_left hp1d _
        have hstep2 : Qp ∣ decodePoly p b m p1.1 * (decodePoly p b m base) ^ (2 * (e / 2)) -
            decodePoly p b m p1.1 * (decodePoly p b m p2.1) ^ (e / 2) := by
          rw [show (decodePoly p b m base) ^ (2 * (e / 2)) =
              (decodePoly p b m base * decodePoly p b m base) ^ (e / 2) by rw [← sq, ← pow_mul],
            ← mul_sub]
          exact dvd_mul_of_dvd_right hpow_step _
        have hcomb := dvd_add (dvd_add hstep1 hstep2) hrd
        have hring : decodePoly p b m acc * (decodePoly p b m base) ^ e -
            decodePoly p b m (powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fuel (e >>> 1) p2.1 p1.1 (ok && p1.2 && p2.2)).1 =
            (decodePoly p b m acc * (decodePoly p b m base) ^ e - decodePoly p b m p1.1 * (decodePoly p b m base) ^ (2 * (e / 2))) +
            (decodePoly p b m p1.1 * (decodePoly p b m base) ^ (2 * (e / 2)) - decodePoly p b m p1.1 * (decodePoly p b m p2.1) ^ (e / 2)) +
            (decodePoly p b m p1.1 * (decodePoly p b m p2.1) ^ (e / 2) - decodePoly p b m (powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fuel (e >>> 1) p2.1 p1.1 (ok && p1.2 && p2.2)).1) := by ring
        have hgoal : Qp ∣ decodePoly p b m acc * (decodePoly p b m base) ^ e -
            decodePoly p b m (powModQ p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift fuel (e >>> 1) p2.1 p1.1 (ok && p1.2 && p2.2)).1 :=
          hring.symm ▸ hcomb
        exact hgoal

/-! #### Verified Brent-Kung modular composition `g(h) mod Q` -/

def buildBabies (p b s mu rMask laneMask m maskMB Q invRevQ : ℕ)
    (revMs : List (ℕ × ℕ)) (revShift : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool → List ℕ × ℕ × Bool
  | 0, cur, _, acc, ok => (acc.reverse, cur, ok)
  | k + 1, cur, h, acc, ok =>
    let (nx, ok1) := barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift cur h
    buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift k nx h (cur :: acc) (ok && ok1)

lemma buildBabies_sound {p w s b len m logM Q invRevQ : ℕ}
    (hp : SimdParams p w s b) (hm : 1 ≤ m) (hlogM : m ≤ 2 ^ logM)
    (hlen : 2 * m + 2 ≤ len)
    (hfit : (m + 1) * (p - 1) * (p - 1) < 2 ^ w) (hfit_sub : 2 * p ≤ 2 ^ w)
    (hQ : ValidPacked p b (m + 1) Q) (hinv : ValidPacked p b m invRevQ) :
    let mu := 2 ^ s / p; let rMask := mkMask b len; let laneMask := (2 ^ w - 1) * rMask
    let maskMB := Nat.shiftLeft 1 (m * b) - 1
    let revMs := mkRevMasks b logM (2 ^ logM); let revShift := (2 ^ logM - m) * b
    ∀ k cur h acc ok,
      ValidPacked p b m cur → ValidPacked p b m h →
      (∀ r (hr : r < acc.length), ValidPacked p b m acc[r] ∧
        decodePoly p b (m + 1) Q ∣
          decodePoly p b m cur - decodePoly p b m acc[r] * (decodePoly p b m h) ^ (r + 1)) →
      let res := buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift k cur h acc ok
      res.2.2 = true →
        res.1.length = acc.length + k ∧
        ValidPacked p b m res.2.1 ∧
        (decodePoly p b (m + 1) Q ∣
          decodePoly p b m cur * (decodePoly p b m h) ^ k - decodePoly p b m res.2.1) ∧
        ∀ i (hi : i < k),
          ∃ (hidx : acc.length + i < res.1.length),
            ValidPacked p b m res.1[acc.length + i] ∧
            decodePoly p b (m + 1) Q ∣
              decodePoly p b m cur * (decodePoly p b m h) ^ i -
                decodePoly p b m res.1[acc.length + i] := by
  intro mu rMask laneMask maskMB revMs revShift k
  induction k with
  | zero =>
    intro cur h acc ok hcur _ _ res hok
    dsimp only [res, buildBabies] at hok ⊢
    refine ⟨by simp, hcur, by simp, fun i hi => by omega⟩
  | succ k ih =>
    intro cur h acc ok hcur hh hacc res hok
    dsimp only [res, buildBabies] at hok ⊢
    set step := barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift cur h
    have hmono : ∀ kk c hh' a o,
        (buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift kk c hh' a o).2.2 = true →
        o = true := by
      intro kk; induction kk with
      | zero => intro _ _ _ _ hh; exact hh
      | succ kk ihk =>
        intro _ _ _ _ hh; dsimp [buildBabies] at hh
        exact (Bool.and_eq_true _ _ |>.mp (ihk _ _ _ _ hh)).1
    have hok1 : step.2 = true := (Bool.and_eq_true _ _ |>.mp (hmono _ _ _ _ _ hok)).2
    obtain ⟨hstep_v, hstep_d⟩ := barrettMul_sound hp hm hlogM hlen hfit hfit_sub hQ hinv hcur hh hok1
    have hacc' : ∀ r (hr : r < (cur :: acc).length), ValidPacked p b m (cur :: acc)[r] ∧
        decodePoly p b (m + 1) Q ∣
          decodePoly p b m step.1 - decodePoly p b m (cur :: acc)[r] * (decodePoly p b m h) ^ (r + 1) := by
      intro r hr
      cases r with
      | zero =>
        simp only [List.getElem_cons_zero, pow_one]
        exact ⟨hcur, by
          have := dvd_neg.mpr hstep_d
          convert this using 1; ring⟩
      | succ r' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hr
        obtain ⟨hv, hd⟩ := hacc r' hr
        simp only [List.getElem_cons_succ]
        refine ⟨hv, ?_⟩
        have hmul := dvd_mul_of_dvd_left hd (decodePoly p b m h)
        have := dvd_add (dvd_neg.mpr hstep_d) hmul
        convert this using 1; ring
    obtain ⟨hlen', hlast_v, hlast_d, hall'⟩ :=
      ih step.1 h (cur :: acc) (ok && step.2) hstep_v hh hacc' hok
    have hlen_rev : (buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift k step.1 h (cur :: acc) (ok && step.2)).1.length =
        acc.length + (k + 1) := by
      simp only [List.length_cons] at hlen'; omega
    refine ⟨hlen_rev, hlast_v, ?_, fun i hi => ?_⟩
    · have h1 := dvd_mul_of_dvd_left hstep_d ((decodePoly p b m h) ^ k)
      have := dvd_add h1 hlast_d
      convert this using 1; rw [pow_succ']; ring
    · cases i with
      | zero =>
        simp only [pow_zero, mul_one, add_zero]
        have hrev_eq : ∀ kk c hh' a o,
            (buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift kk c hh' a o).1 =
            a.reverse ++ ((buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift kk c hh' [] o).1) := by
          intro kk; induction kk with
          | zero => intro _ _ a _; simp [buildBabies]
          | succ kk ihk =>
            intro c hh' a o
            dsimp only [buildBabies]
            rw [ihk _ _ (c :: a) _, ihk _ _ [c] _]
            simp [List.reverse_cons, List.append_assoc]
        -- Easier: derive i = 0 directly from hacc' and hall' isn't needed — store direct index!
        have hget : ∀ kk c hh' a o (j : ℕ) (hj : j < a.length),
            (buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift kk c hh' a o).1[j]'(by
              have := (by
                clear hj; induction kk generalizing c a o with
                | zero => simp [buildBabies]
                | succ kk ihk =>
                  dsimp [buildBabies]; rw [ihk]; simp; omega :
                (buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift kk c hh' a o).1.length = a.length + kk)
              omega) = a[a.length - 1 - j]'(by omega) := by
          intro kk; induction kk with
          | zero => intro _ _ a _ j hj; simp [buildBabies, List.getElem_reverse]
          | succ kk ihk =>
            intro c hh' a o j hj
            dsimp only [buildBabies]
            set st := barrettMul p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift c hh'
            have hidx := ihk st.1 hh' (c :: a) (o && st.2) j (by simp; omega)
            have hsub : (c :: a)[(c :: a).length - 1 - j]'(by simp only [List.length_cons]; omega) = a[a.length - 1 - j]'(by omega) := by
              simp only [List.length_cons, Nat.add_sub_cancel]
              have hpos : a.length - j = (a.length - 1 - j) + 1 := by omega
              simp [hpos]
            exact hidx.trans hsub
        have he0 := hget k step.1 h (cur :: acc) (ok && step.2) acc.length (by simp)
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, List.getElem_cons_zero] at he0
        refine ⟨by omega, ?_⟩
        rw [he0]; exact ⟨hcur, by simp⟩
      | succ i' =>
        obtain ⟨hidx', hv, hd⟩ := hall' i' (by omega)
        refine ⟨by simp only [List.length_cons] at hidx'; omega, ?_⟩
        have hget_eq : (buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift k step.1 h (cur :: acc) (ok && step.2)).1[acc.length + (i' + 1)]'(by simp only [List.length_cons] at hidx'; omega) =
            (buildBabies p b s mu rMask laneMask m maskMB Q invRevQ revMs revShift k step.1 h (cur :: acc) (ok && step.2)).1[(cur :: acc).length + i']'hidx' := by
          congr 1; simp; omega
        rw [hget_eq]
        refine ⟨hv, ?_⟩
        have h1 := dvd_mul_of_dvd_left hstep_d ((decodePoly p b m h) ^ i')
        have := dvd_add h1 hd
        convert this using 1; rw [pow_succ']; ring

def evalBlockLoop (b maskB gBlock : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | r, br :: bs, acc =>
    let c := (gBlock >>> (r * b)) &&& maskB
    evalBlockLoop b maskB gBlock (r + 1) bs (acc + c * br)

lemma evalBlockLoop_sound {p w s b len m bsCount gBlock : ℕ}
    (hp : SimdParams p w s b) (hbm : m ≤ len) (hbs_fit : bsCount * (p - 1) * (p - 1) < 2 ^ w)
    (hg : ValidPacked p b bsCount gBlock) :
    ∀ (r : ℕ) (bs : List ℕ) (acc : ℕ),
      r + bs.length ≤ bsCount →
      (∀ br ∈ bs, ValidPacked p b m br) →
      (∀ i < m, laneVal b acc i ≤ r * (p - 1) * (p - 1)) →
      acc < 2 ^ (m * b) →
      let out := evalBlockLoop b (Nat.shiftLeft 1 b - 1) gBlock r bs acc
      out < 2 ^ (m * b) ∧
      (∀ i < m, laneVal b out i ≤ (r + bs.length) * (p - 1) * (p - 1)) ∧
      (∀ i < m, (laneVal b out i : ZMod p) =
        (laneVal b acc i : ZMod p) + ∑ j ∈ range bs.length,
          (laneVal b gBlock (r + j) : ZMod p) * (laneVal b (bs.getD j 0) i : ZMod p)) := by
  have hb_pos : 1 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  have h2w_lt_2b : 2 ^ w < 2 ^ b := by
    have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  intro r bs
  induction bs generalizing r with
  | nil =>
    intro acc _ _ hle hlt
    exact ⟨hlt, by simpa [evalBlockLoop] using hle, by simp [evalBlockLoop]⟩
  | cons br bs ih =>
    intro acc hlen hbs hle hlt
    dsimp only [evalBlockLoop]
    set c := (gBlock >>> (r * b)) &&& (Nat.shiftLeft 1 b - 1)
    have hc_eq : c = laneVal b gBlock r := by
      dsimp only [c, laneVal]; rw [shiftLeft_one_eq_pow, Nat.and_two_pow_sub_one_eq_mod]
    have hbr_v : ValidPacked p b m br := hbs br (by simp)
    have hc_lt_p : c < p := hc_eq ▸ hg.2 r (by simp at hlen; omega)
    have hadd_eq : acc + c * br = ∑ i ∈ range m, (laneVal b acc i + c * laneVal b br i) * 2 ^ (i * b) := by
      trans (∑ i ∈ range m, laneVal b acc i * 2 ^ (i * b)) + c * (∑ i ∈ range m, laneVal b br i * 2 ^ (i * b))
      · rw [← sum_lanes_eq_of_lt hlt, ← sum_lanes_eq_of_lt hbr_v.1]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hlane_le : ∀ i < m, laneVal b acc i + c * laneVal b br i ≤ (r + 1) * (p - 1) * (p - 1) := by
      intro i hi
      have h1 := hle i hi
      have h2 : c * laneVal b br i ≤ (p - 1) * (p - 1) :=
        Nat.mul_le_mul (by omega) (by have := hbr_v.2 i hi; omega)
      calc laneVal b acc i + c * laneVal b br i
          ≤ r * (p - 1) * (p - 1) + (p - 1) * (p - 1) := Nat.add_le_add h1 h2
        _ = (r + 1) * (p - 1) * (p - 1) := by ring
    have hlane_lt_b : ∀ i < m, laneVal b acc i + c * laneVal b br i < 2 ^ b := fun i hi => by
      have h1 := hlane_le i hi
      have h2 : (r + 1) * (p - 1) * (p - 1) ≤ bsCount * (p - 1) * (p - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by simp at hlen; omega))
      exact (lt_of_le_of_lt (h1.trans h2) hbs_fit).trans h2w_lt_2b
    have hacc'_lt : acc + c * br < 2 ^ (m * b) := hadd_eq ▸ sum_lanes_lt hlane_lt_b
    have hacc'_le : ∀ i < m, laneVal b (acc + c * br) i ≤ (r + 1) * (p - 1) * (p - 1) := fun i hi => by
      rw [hadd_eq, laneVal_sum_lanes hlane_lt_b hi]; exact hlane_le i hi
    obtain ⟨hout_lt, hout_le, hout_eq⟩ := ih (r + 1) (acc + c * br) (by simp at hlen ⊢; omega)
      (fun x hx => hbs x (by simp [hx])) hacc'_le hacc'_lt
    refine ⟨hout_lt, by
        simp only [List.length_cons] at hout_le ⊢
        rw [show r + (bs.length + 1) = r + 1 + bs.length by omega]
        exact hout_le, fun i hi => ?_⟩
    rw [hout_eq i hi, hadd_eq, laneVal_sum_lanes hlane_lt_b hi, hc_eq]
    simp only [List.length_cons, Finset.sum_range_succ', add_zero, List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_add, Nat.cast_mul]
    rw [show ∑ k ∈ range bs.length, (laneVal b gBlock (r + (k + 1)) : ZMod p) * (laneVal b (bs.getD k 0) i : ZMod p) =
        ∑ k ∈ range bs.length, (laneVal b gBlock (r + 1 + k) : ZMod p) * (laneVal b (bs.getD k 0) i : ZMod p) from
      Finset.sum_congr rfl fun k _ => by
        rw [show r + (k + 1) = r + 1 + k by omega]]
    ring

def giantHorner (p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ : ℕ)
    (revMs : List (ℕ × ℕ)) (revShift bsCount hS g : ℕ) (babies : List ℕ) : ℕ → ℕ → Bool → ℕ × Bool
  | 0, acc, ok => (acc, ok)
  | j + 1, acc, ok =>
    let block := (g >>> (j * bsCount * b)) &&& ((Nat.shiftLeft 1 (bsCount * b)) - 1)
    let raw := evalBlockLoop b (Nat.shiftLeft 1 b - 1) block 0 babies 0
    let cj := simdModP p b s mu rMaskM laneMaskM raw
    let (prod, ok1) := barrettMul p b s mu rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift acc hS
    let acc' := simdAddModP p b s mu rMaskM laneMaskM prod cj
    giantHorner p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount hS g babies j acc' (ok && ok1)

def compModQ (p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ : ℕ)
    (revMs : List (ℕ × ℕ)) (revShift bsCount g h : ℕ) : ℕ × Bool :=
  let (babies, hS, ok1) := buildBabies p b s mu rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount 1 h [] true
  let nBlocks := (m + bsCount - 1) / bsCount
  giantHorner p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount hS g babies nBlocks 0 ok1

def frobPow (p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ : ℕ)
    (revMs : List (ℕ × ℕ)) (revShift bsCount : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool → ℕ × Bool
  | 0, k, _, acc, ok => (acc, ok && (k == 0))
  | fuel + 1, k, h, acc, ok =>
    if k == 0 then (acc, ok)
    else
      let (acc', ok1) :=
        if k &&& 1 == 1 then
          compModQ p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount acc h
        else (acc, true)
      let (h', ok2) :=
        if k >>> 1 == 0 then (h, true)
        else compModQ p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount h h
      frobPow p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount fuel (k >>> 1) h' acc' (ok && ok1 && ok2)

/-! #### Lucas `centralBinom` mod `p` and subset-sum bitset -/

def chooseSmall (p n k : ℕ) : ℕ :=
  if k > n then 0
  else (Nat.choose n k) % p

def lucasCB (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => if b == 0 then 1 else 0
  | fuel + 1, a, b =>
    if a == 0 && b == 0 then 1
    else
      let ai := a % p
      let bi := b % p
      if bi > ai then 0
      else (Nat.choose ai bi % p) * lucasCB p fuel (a / p) (b / p) % p

lemma lucasCB_eq {p : ℕ} [Fact p.Prime] :
    ∀ fuel a b : ℕ, a < p ^ fuel → lucasCB p fuel a b = Nat.choose a b % p := by
  have hp : p.Prime := Fact.out
  intro fuel
  induction fuel with
  | zero =>
    intro a b ha
    simp only [pow_zero] at ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [lucasCB]
    cases b with
    | zero => simp [Nat.mod_eq_of_lt hp.one_lt]
    | succ b' => simp [Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ b')]
  | succ fuel ih =>
    intro a b ha
    dsimp only [lucasCB]
    by_cases hab : (a == 0 && b == 0) = true
    · rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hab
      rcases hab with ⟨rfl, rfl⟩
      simp [Nat.mod_eq_of_lt hp.one_lt]
    · simp only [hab, Bool.false_eq_true, if_false]
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := a) (k := b)
      have ha_div : a / p < p ^ fuel :=
        Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
      rw [ih (a / p) (b / p) ha_div]
      by_cases hgt : b % p > a % p
      · simp only [hgt, if_true]
        have h0 : Nat.choose (a % p) (b % p) = 0 := Nat.choose_eq_zero_of_lt hgt
        rw [h0, zero_mul] at hluc
        exact hluc.symm
      · simp only [hgt, if_false]
        change (Nat.choose (a % p) (b % p) % p) * (Nat.choose (a / p) (b / p) % p) % p =
          Nat.choose a b % p
        rw [← Nat.mul_mod]
        exact hluc.symm

def mkAnGo (p b n : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc =>
    let cb := lucasCB p 12 (2 * (n - k)) (n - k)
    let sq := (cb * cb) % p
    mkAnGo p b n k ((acc <<< b) ||| sq)

def mkAn (p b n : ℕ) : ℕ :=
  mkAnGo p b n (n + 1) 0

def foldDPRec : List ℕ → ℕ → ℕ
  | [], dp => dp
  | d :: ds, dp => foldDPRec ds (dp ||| (dp <<< d))

lemma testBit_foldDP_sublist : ∀ (ds S : List ℕ) (dp : ℕ) (k : ℕ),
    S.Sublist ds → dp.testBit k = true → (foldDPRec ds dp).testBit (k + S.sum) = true := by
  intro ds
  induction ds with
  | nil =>
    intro S dp k hS hk
    cases hS; simp [foldDPRec, hk]
  | cons d ds ih =>
    intro S dp k hS hk
    dsimp only [foldDPRec]
    have hpres : ∀ x : ℕ, dp.testBit x = true → (dp ||| (dp <<< d)).testBit x = true := by
      intro x hx; rw [Nat.testBit_or, hx, Bool.true_or]
    have hshift : ∀ x : ℕ, dp.testBit x = true → (dp ||| (dp <<< d)).testBit (x + d) = true := by
      intro x hx
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [show d ≤ x + d by omega, hx]
    cases hS with
    | cons _ hS' =>
      exact ih S (dp ||| (dp <<< d)) k hS' (hpres k hk)
    | cons_cons _ hS' =>
      simp only [List.sum_cons]
      have := ih _ (dp ||| (dp <<< d)) (k + d) hS' (hshift k hk)
      convert this using 2; omega

def noOddRange (dp : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, cnt + 1 => !(dp.testBit d) && noOddRange dp (d + 2) cnt

lemma noOddRange_sound' : ∀ cnt d dp x,
    Odd d → noOddRange dp d cnt = true → Odd x → d ≤ x → x < d + 2 * cnt → dp.testBit x = false := by
  intro cnt
  induction cnt with
  | zero => intro d _ x _ _ _ h1 h2; omega
  | succ cnt ih =>
    intro d dp x hd h ho h1 h2
    dsimp only [noOddRange] at h
    rw [Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · have hge2 : d + 2 ≤ x := by obtain ⟨a, rfl⟩ := hd; obtain ⟨c, rfl⟩ := ho; omega
      exact ih (d + 2) dp x (by obtain ⟨a, rfl⟩ := hd; exact ⟨a + 1, by omega⟩) h.2 ho hge2 (by omega)



lemma validPacked_of_deg_lt {p b len1 len2 x : ℕ} (h : len1 ≤ len2)
    (hx : ValidPacked p b len2 x) (hzero : ∀ i, len1 ≤ i → i < len2 → laneVal b x i = 0) :
    x < 2 ^ (len1 * b) ∧ ValidPacked p b len1 x := by
  have hlt : x < 2 ^ (len1 * b) := by
    rw [sum_lanes_eq_of_lt hx.1]
    have hsub : ∑ i ∈ range len2, laneVal b x i * 2 ^ (i * b) =
        ∑ i ∈ range len1, laneVal b x i * 2 ^ (i * b) := by
      symm
      refine Finset.sum_subset (Finset.range_mono h) fun i hi1 hi2 => ?_
      rw [Finset.mem_range] at hi1 hi2
      rw [hzero i (by omega) hi1, zero_mul]
    rw [hsub]
    refine sum_lanes_lt fun i _ => by unfold laneVal; exact Nat.mod_lt _ (by positivity)
  exact ⟨hlt, (validPacked_shrink h hlt hx).1⟩

lemma decodePoly_coeff {p b len x i : ℕ} :
    (decodePoly p b len x).coeff i = if i < len then (laneVal b x i : ZMod p) else 0 := by
  unfold decodePoly
  rw [Polynomial.finset_sum_coeff]
  by_cases hi : i < len
  · simp only [hi, if_true]
    rw [Finset.sum_eq_single i]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro j _ hj; simp [coeff_C_mul, coeff_X_pow, hj.symm]
    · intro hi'; exact absurd (Finset.mem_range.mpr hi) hi'
  · simp only [hi, if_false]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    simp [coeff_C_mul, coeff_X_pow, show i ≠ j by omega]

lemma decodePoly_eq_zero_above {p b len1 len2 x : ℕ} {y : (ZMod p)[X]} (h : len1 ≤ len2)
    (hx : ValidPacked p b len2 x) (hdec : decodePoly p b len2 x = y)
    (hcoeff : ∀ i, len1 ≤ i → i < len2 → y.coeff i = 0) :
    ValidPacked p b len1 x ∧ decodePoly p b len1 x = y := by
  have hzero : ∀ i, len1 ≤ i → i < len2 → laneVal b x i = 0 := fun i h1 h2 => by
    have hc := congrArg (fun P : (ZMod p)[X] => P.coeff i) hdec
    rw [decodePoly_coeff, if_pos h2, hcoeff i h1 h2] at hc
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hc) (hx.2 i h2)
  obtain ⟨hlt, hv⟩ := validPacked_of_deg_lt h hx hzero
  exact ⟨hv, (validPacked_shrink h hlt hx).2.symm.trans hdec⟩

lemma validPacked_zero (p b len : ℕ) (hp : 0 < p) : ValidPacked p b len 0 :=
  ⟨by positivity, fun i _ => by rw [laneVal_zero]; exact hp⟩

lemma decodePoly_zero (p b len : ℕ) : decodePoly p b len 0 = 0 := by
  unfold decodePoly; simp [laneVal_zero]

/-! #### Fast boolean validators (`O(log len)` depth) -/

def checkValidNat (p b maskB x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => x == 0
  | 1, _ => x < p
  | _, 0 => x < p
  | len, fuel + 1 =>
    let half := len / 2
    let loMask := (Nat.shiftLeft 1 (half * b)) - 1
    checkValidNat p b maskB (x &&& loMask) half fuel &&
    checkValidNat p b maskB (x >>> (half * b)) (len - half) fuel

lemma checkValidNat_sound {p b maskB : ℕ} (hp : 0 < p) (hb : 1 ≤ b) (hpb : p ≤ 2 ^ b) :
    ∀ len fuel x : ℕ, len ≤ 2 ^ fuel → checkValidNat p b maskB x len fuel = true → ValidPacked p b len x := by
  intro len fuel
  induction fuel generalizing len with
  | zero =>
    intro x hlen h
    simp only [pow_zero] at hlen
    rcases len with _ | _ | len'
    · simp only [checkValidNat, beq_iff_eq] at h; subst h
      exact ⟨by simp, fun i hi => by omega⟩
    · change decide (x < p) = true at h
      have hx : x < p := of_decide_eq_true h
      exact ⟨by rw [zero_add, one_mul]; exact hx.trans_le hpb, fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; unfold laneVal; simpa [Nat.mod_eq_of_lt (hx.trans_le hpb)] using hx⟩
    · omega
  | succ fuel ih =>
    intro x hlen h
    rcases len with _ | _ | len'
    · simp only [checkValidNat, beq_iff_eq] at h; subst h
      exact ⟨by simp, fun i hi => by omega⟩
    · change decide (x < p) = true at h
      have hx : x < p := of_decide_eq_true h
      exact ⟨by rw [zero_add, one_mul]; exact hx.trans_le hpb, fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0; unfold laneVal; simpa [Nat.mod_eq_of_lt (hx.trans_le hpb)] using hx⟩
    · change (checkValidNat p b maskB (x &&& (Nat.shiftLeft 1 ((len' + 2) / 2 * b) - 1)) ((len' + 2) / 2) fuel &&
        checkValidNat p b maskB (x >>> ((len' + 2) / 2 * b)) ((len' + 2) - (len' + 2) / 2) fuel) = true at h
      rw [Bool.and_eq_true] at h
      set L := len' + 2
      set half := L / 2
      set loMask := Nat.shiftLeft 1 (half * b) - 1
      have hhalf_le : half ≤ 2 ^ fuel := by rw [pow_succ] at hlen; omega
      have hhi_le : L - half ≤ 2 ^ fuel := by rw [pow_succ] at hlen; omega
      have hlo := ih half (x &&& loMask) hhalf_le h.1
      have hhi := ih (L - half) (x >>> (half * b)) hhi_le h.2
      have hlt : x < 2 ^ (L * b) := by
        have hhi_lt : x < 2 ^ ((L - half) * b) * 2 ^ (half * b) := by
          have := hhi.1
          rw [Nat.shiftRight_eq_div_pow] at this
          exact Nat.lt_mul_of_div_lt this (by positivity)
        rw [← pow_add, show (L - half) * b + half * b = L * b by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]] at hhi_lt
        exact hhi_lt
      refine ⟨hlt, fun i hi => ?_⟩
      by_cases h1 : i < half
      · have hlv : laneVal b (x &&& loMask) i = laneVal b x i := by
          apply Nat.eq_of_testBit_eq; intro r
          unfold laneVal
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
            Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          by_cases hr : r < b
          · simp only [hr, decide_true, Bool.true_and, Nat.testBit_and]
            dsimp only [loMask]
            rw [shiftLeft_one_eq_pow, Nat.testBit_two_pow_sub_one]
            simp [show i * b + r < half * b by nlinarith]
          · simp [hr]
        rw [← hlv]; exact hlo.2 i h1
      · have hlv : laneVal b (x >>> (half * b)) (i - half) = laneVal b x i := by
          apply Nat.eq_of_testBit_eq; intro r
          unfold laneVal
          rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
            Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          by_cases hr : r < b
          · simp only [hr, decide_true, Bool.true_and]
            congr 1
            have : half * b + ((i - half) * b + r) = i * b + r := by
              rw [← add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
            exact this
          · simp [hr]
        rw [← hlv]; exact hhi.2 (i - half) (by omega)

def isPrimeBoolGo (n d : ℕ) : ℕ → Bool
  | 0 => d * d > n
  | fuel + 1 => if d * d > n then true else if n % d == 0 then false else isPrimeBoolGo n (d + 1) fuel

def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeBoolGo n 2 105

lemma isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  by_cases h2 : n < 2
  · simp [h2] at h
  · simp only [h2, if_false] at h
    have hgo : ∀ fuel d, 2 ≤ d → (∀ k, 2 ≤ k → k < d → ¬ k ∣ n) →
        isPrimeBoolGo n d fuel = true → n.Prime := by
      intro fuel
      induction fuel with
      | zero =>
        intro d hd hno hgt
        simp only [isPrimeBoolGo, decide_eq_true_eq] at hgt
        refine Nat.prime_def_lt'.mpr ⟨by omega, fun k hk1 hk2 hdvd => ?_⟩
        by_cases hkd : k < d
        · exact hno k hk1 hkd hdvd
        · have hm : k * (n / k) = n := Nat.mul_div_cancel' hdvd
          have hq_ge : 2 ≤ n / k := by
            by_contra h0; push Not at h0
            interval_cases (n / k) <;> simp at hm <;> omega
          have hq_lt : n / k < d := by nlinarith
          exact hno (n / k) hq_ge hq_lt ⟨k, by rw [mul_comm]; exact hm.symm⟩
      | succ fuel ih =>
        intro d hd hno hres
        dsimp only [isPrimeBoolGo] at hres
        by_cases hgt : d * d > n
        · refine Nat.prime_def_lt'.mpr ⟨by omega, fun k hk1 hk2 hdvd => ?_⟩
          by_cases hkd : k < d
          · exact hno k hk1 hkd hdvd
          · have hm : k * (n / k) = n := Nat.mul_div_cancel' hdvd
            have hq_ge : 2 ≤ n / k := by
              by_contra h0; push Not at h0
              interval_cases (n / k) <;> simp at hm <;> omega
            have hq_lt : n / k < d := by nlinarith
            exact hno (n / k) hq_ge hq_lt ⟨k, by rw [mul_comm]; exact hm.symm⟩
        · simp only [hgt, if_false] at hres
          by_cases hmod : n % d == 0
          · simp [hmod] at hres
          · simp only [hmod, if_false] at hres
            refine ih (d + 1) (by omega) (fun k hk1 hk2 hdvd => ?_) hres
            rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk2) with rfl | hlt
            · exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
            · exact hno k hk1 hlt hdvd
    exact hgo 105 2 (le_refl 2) (fun _ h1 h2 => by omega) h

def stripAll (q : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if q ≥ 2 && m % q == 0 then stripAll q fuel (m / q) else m

lemma stripAll_prime_dvd {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : r ≠ q) :
    ∀ fuel m, r ∣ m → r ∣ stripAll q fuel m := by
  intro fuel
  induction fuel with
  | zero => intro m hm; exact hm
  | succ fuel ih =>
    intro m hm
    dsimp only [stripAll]
    split_ifs with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have hqd : q ∣ m := Nat.dvd_of_mod_eq_zero hc.2
      have hm' : m = q * (m / q) := (Nat.mul_div_cancel' hqd).symm
      have hr' : r ∣ m / q := by
        rw [hm'] at hm
        exact (hr.dvd_mul.mp hm).resolve_left (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
      exact ih (m / q) hr'
    · exact hm

/-! #### Frobenius modular composition soundness in `(ZMod p)[X] / (Q)` -/

lemma mk_comp_eq_pow {p a e : ℕ} [Fact p.Prime] {Q g h : (ZMod p)[X]} (hdeg : 1 ≤ Q.natDegree)
    (hg : Q ∣ g - X ^ (p ^ a)) (hh : Q ∣ h - X ^ (p ^ e)) :
    Q ∣ g.comp h - X ^ (p ^ (a + e)) := by
  have hnt : Nontrivial (AdjoinRoot Q) := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have hd : Q ∣ (1 : (ZMod p)[X]) := AdjoinRoot.mk_eq_zero.mp (by rw [map_one, ← h01])
    have := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd)
    omega
  have : CharP (AdjoinRoot Q) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot Q)).injective p
  let φ : AdjoinRoot Q →+* AdjoinRoot Q := iterateFrobenius (AdjoinRoot Q) p e
  have hφ : ∀ z, φ z = z ^ (p ^ e) := fun z => by simp [φ, iterateFrobenius_def]
  have hφ_of : φ.comp (AdjoinRoot.of Q) = AdjoinRoot.of Q := by
    ext c
    change (AdjoinRoot.of Q c) ^ (p ^ e) = AdjoinRoot.of Q c
    rw [← map_pow]; congr 1
    clear * -
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have hmh : AdjoinRoot.mk Q h = (AdjoinRoot.root Q) ^ (p ^ e) :=
    sub_eq_zero.mp (by simpa [map_sub, map_pow, AdjoinRoot.mk_X] using AdjoinRoot.mk_eq_zero.mpr hh)
  have hQcomp : AdjoinRoot.mk Q (Q.comp h) = 0 := by
    rw [show AdjoinRoot.mk Q (Q.comp h) = Polynomial.eval₂ (AdjoinRoot.of Q) (AdjoinRoot.mk Q h) Q by
      change AdjoinRoot.mk Q (Polynomial.eval₂ C h Q) = _
      rw [Polynomial.hom_eval₂]; congr 1]
    rw [hmh, ← hφ (AdjoinRoot.root Q)]
    rw [show Polynomial.eval₂ (AdjoinRoot.of Q) (φ (AdjoinRoot.root Q)) Q =
        Polynomial.eval₂ (φ.comp (AdjoinRoot.of Q)) (φ (AdjoinRoot.root Q)) Q by rw [hφ_of]]
    rw [← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root Q, map_zero]
  apply AdjoinRoot.mk_eq_zero.mp
  obtain ⟨S, hS⟩ := hg
  have hg_eq : g = X ^ (p ^ a) + Q * S := by linear_combination hS
  rw [hg_eq, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.mul_comp]
  simp only [map_sub, map_add, map_pow, map_mul, hQcomp, zero_mul, add_zero, hmh, AdjoinRoot.mk_X]
  rw [← pow_mul, ← pow_add, add_comm e a, sub_self]

/-! #### `giantHorner_sound`, `compModQ_sound`, `frobPow_sound` -/

lemma giantHorner_sound {p w s b lenQ m logM bsCount totG Q invRevQ h hS g : ℕ} {babies : List ℕ}
    (hp : SimdParams p w s b) (hm : 1 ≤ m) (hlogM : m ≤ 2 ^ logM)
    (hlenQ : 2 * m + 2 ≤ lenQ)
    (hfit : (m + 1) * (p - 1) * (p - 1) < 2 ^ w) (hfit_sub : 2 * p ≤ 2 ^ w)
    (hbs_fit : bsCount * (p - 1) * (p - 1) < 2 ^ w)
    (hQ : ValidPacked p b (m + 1) Q) (hinv : ValidPacked p b m invRevQ)
    (hhS : ValidPacked p b m hS)
    (hhS_d : decodePoly p b (m + 1) Q ∣ (decodePoly p b m h) ^ bsCount - decodePoly p b m hS)
    (hbabies_len : babies.length = bsCount)
    (hbabies_v : ∀ br ∈ babies, ValidPacked p b m br)
    (hbabies_d : ∀ i (hi : i < bsCount),
      decodePoly p b (m + 1) Q ∣ (decodePoly p b m h) ^ i - decodePoly p b m (babies.getD i 0))
    (hg : ValidPacked p b totG g) :
    let mu := 2 ^ s / p
    let rMaskM := mkMask b m; let laneMaskM := (2 ^ w - 1) * rMaskM
    let rMaskQ := mkMask b lenQ; let laneMaskQ := (2 ^ w - 1) * rMaskQ
    let maskMB := Nat.shiftLeft 1 (m * b) - 1
    let revMs := mkRevMasks b logM (2 ^ logM); let revShift := (2 ^ logM - m) * b
    let Qp := decodePoly p b (m + 1) Q; let Hp := decodePoly p b m h
    ∀ nB acc ok,
      nB * bsCount ≤ totG →
      ValidPacked p b m acc →
      let res := giantHorner p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount hS g babies nB acc ok
      res.2 = true →
        ValidPacked p b m res.1 ∧
        Qp ∣ (decodePoly p b m acc) * (Hp ^ (nB * bsCount)) +
          ∑ r ∈ range (nB * bsCount), C (laneVal b g r : ZMod p) * Hp ^ r -
          decodePoly p b m res.1 := by
  intro mu rMaskM laneMaskM rMaskQ laneMaskQ maskMB revMs revShift Qp Hp nB
  have hp_pos : 0 < p := by have := hp.1; omega
  have hb_pos : 1 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  induction nB with
  | zero =>
    intro acc ok _ hacc res hok
    dsimp only [res, giantHorner] at hok ⊢
    exact ⟨hacc, by simp⟩
  | succ nB ih =>
    intro acc ok hnB hacc res hok
    dsimp only [res, giantHorner] at hok ⊢
    set block := (g >>> (nB * bsCount * b)) &&& ((Nat.shiftLeft 1 (bsCount * b)) - 1)
    set raw := evalBlockLoop b (Nat.shiftLeft 1 b - 1) block 0 babies 0
    set cj := simdModP p b s mu rMaskM laneMaskM raw
    set st := barrettMul p b s mu rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift acc hS
    set acc' := simdAddModP p b s mu rMaskM laneMaskM st.1 cj
    have hmono : ∀ j a o,
        (giantHorner p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount hS g babies j a o).2 = true →
        o = true := by
      intro j; induction j with
      | zero => intro _ _ h0; exact h0
      | succ j ihj =>
        intro a o h0; dsimp [giantHorner] at h0
        exact (Bool.and_eq_true _ _ |>.mp (ihj _ _ h0)).1
    have hok1 : st.2 = true := (Bool.and_eq_true _ _ |>.mp (hmono _ _ _ hok)).2
    have hblk_v : ValidPacked p b bsCount block :=
      validPacked_shift_shrink hp_pos hb_pos hg (sh := nB * bsCount) (m := bsCount) (by nlinarith)
    have hblk_l : ∀ j < bsCount, laneVal b block j = laneVal b g (nB * bsCount + j) := by
      intro j hj
      apply Nat.eq_of_testBit_eq; intro r
      unfold laneVal
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hr : r < b
      · simp only [hr, decide_true, Bool.true_and]
        dsimp only [block]
        rw [Nat.testBit_and, Nat.testBit_shiftRight, shiftLeft_one_eq_pow, Nat.testBit_two_pow_sub_one]
        simp only [show j * b + r < bsCount * b by nlinarith, decide_true, Bool.and_true]
        congr 1; ring
      · simp [hr]
    obtain ⟨hraw_lt, hraw_le, hraw_eq⟩ := evalBlockLoop_sound hp (le_refl m) hbs_fit hblk_v 0 babies 0
      (by rw [hbabies_len]; omega) hbabies_v
      (fun i _ => by simp [laneVal_zero]) (by positivity)
    have hraw_w : ∀ i < m, laneVal b raw i < 2 ^ w := fun i hi => by
      have := hraw_le i hi
      rw [zero_add, hbabies_len] at this
      exact lt_of_le_of_lt this hbs_fit
    obtain ⟨hcj_v, hcj_l⟩ := simdModP_sound hp hraw_lt hraw_w
    have hcj_d : Qp ∣ (∑ j ∈ range bsCount, C (laneVal b g (nB * bsCount + j) : ZMod p) * Hp ^ j) -
        decodePoly p b m cj := by
      have hcj_poly : decodePoly p b m cj =
          ∑ j ∈ range bsCount, C (laneVal b g (nB * bsCount + j) : ZMod p) * decodePoly p b m (babies.getD j 0) := by
        apply Polynomial.ext; intro i
        rw [decodePoly_coeff, Polynomial.finset_sum_coeff]
        by_cases hi : i < m
        · simp only [hi, if_true]
          rw [hcj_l i hi, ZMod.natCast_mod, hraw_eq i hi, laneVal_zero, Nat.cast_zero, zero_add, hbabies_len]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          rw [zero_add, hblk_l j hj', coeff_C_mul, decodePoly_coeff, if_pos hi]
        · simp only [hi, if_false]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [coeff_C_mul, decodePoly_coeff, if_neg hi, mul_zero]
      rw [hcj_poly, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right (hbabies_d j hj') _
    obtain ⟨hst_v, hst_d⟩ := barrettMul_sound hp hm hlogM hlenQ hfit hfit_sub hQ hinv hacc hhS hok1
    obtain ⟨hacc'_v, hacc'_eq⟩ := simdAddModP_sound hp hst_v hcj_v (by omega : 2 * (p - 1) < 2 ^ w)
    obtain ⟨hres_v, hres_d⟩ := ih acc' (ok && st.2) (by nlinarith) hacc'_v hok
    refine ⟨hres_v, ?_⟩
    have h1 : Qp ∣ decodePoly p b m acc * Hp ^ bsCount - decodePoly p b m st.1 := by
      have := dvd_add (dvd_mul_of_dvd_right hhS_d (decodePoly p b m acc)) hst_d
      convert this using 1; ring
    have h2 : Qp ∣ (decodePoly p b m acc * Hp ^ bsCount +
        ∑ j ∈ range bsCount, C (laneVal b g (nB * bsCount + j) : ZMod p) * Hp ^ j) -
        decodePoly p b m acc' := by
      rw [hacc'_eq]
      have := dvd_add h1 hcj_d
      convert this using 1; ring
    have hmul2 := dvd_mul_of_dvd_left h2 (Hp ^ (nB * bsCount))
    have hsplit : ∑ r ∈ range ((nB + 1) * bsCount), C (laneVal b g r : ZMod p) * Hp ^ r =
        (∑ r ∈ range (nB * bsCount), C (laneVal b g r : ZMod p) * Hp ^ r) +
        (∑ j ∈ range bsCount, C (laneVal b g (nB * bsCount + j) : ZMod p) * Hp ^ j) * Hp ^ (nB * bsCount) := by
      rw [show (nB + 1) * bsCount = nB * bsCount + bsCount by ring, Finset.sum_range_add, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    have hcomb := dvd_add hmul2 hres_d
    rw [hsplit, show (nB + 1) * bsCount = nB * bsCount + bsCount by ring, pow_add]
    convert hcomb using 1; ring

lemma compModQ_sound {p w s b lenQ m logM bsCount Q invRevQ g h : ℕ}
    (hp : SimdParams p w s b) (hm : 1 ≤ m) (hlogM : m ≤ 2 ^ logM)
    (hlenQ : 2 * m + 2 ≤ lenQ)
    (hfit : (m + 1) * (p - 1) * (p - 1) < 2 ^ w) (hfit_sub : 2 * p ≤ 2 ^ w)
    (hbs_pos : 1 ≤ bsCount) (hbs_fit : bsCount * (p - 1) * (p - 1) < 2 ^ w)
    (hQ : ValidPacked p b (m + 1) Q) (hinv : ValidPacked p b m invRevQ)
    (hg : ValidPacked p b m g) (hh : ValidPacked p b m h) :
    let mu := 2 ^ s / p
    let rMaskM := mkMask b m; let laneMaskM := (2 ^ w - 1) * rMaskM
    let rMaskQ := mkMask b lenQ; let laneMaskQ := (2 ^ w - 1) * rMaskQ
    let maskMB := Nat.shiftLeft 1 (m * b) - 1
    let revMs := mkRevMasks b logM (2 ^ logM); let revShift := (2 ^ logM - m) * b
    let res := compModQ p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount g h
    res.2 = true →
      ValidPacked p b m res.1 ∧
      decodePoly p b (m + 1) Q ∣
        (decodePoly p b m g).comp (decodePoly p b m h) - decodePoly p b m res.1 := by
  intro mu rMaskM laneMaskM rMaskQ laneMaskQ maskMB revMs revShift res hok
  have hp_pos : 0 < p := by have := hp.1; omega
  have hb_pos : 1 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  dsimp only [res, compModQ] at hok ⊢
  obtain ⟨h1v, h1e⟩ := decodePoly_one hp.1 hb_pos hm
  set bres := buildBabies p b s mu rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount 1 h [] true
  have hb_ok : bres.2.2 = true := by
    have hmono : ∀ j a o,
        (giantHorner p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount bres.2.1 g bres.1 j a o).2 = true →
        o = true := by
      intro j; induction j with
      | zero => intro _ _ h0; exact h0
      | succ j ihj =>
        intro a o h0; dsimp [giantHorner] at h0
        exact (Bool.and_eq_true _ _ |>.mp (ihj _ _ h0)).1
    exact hmono _ _ _ hok
  obtain ⟨hblen, hhSv, hhSd, hball⟩ := buildBabies_sound hp hm hlogM hlenQ hfit hfit_sub hQ hinv
    bsCount 1 h [] true h1v hh (fun _ hr => by simp at hr) hb_ok
  simp only [List.length_nil, zero_add] at hblen hball
  rw [h1e] at hhSd
  simp only [one_mul] at hhSd
  have hbv : ∀ br ∈ bres.1, ValidPacked p b m br := by
    intro br hbr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbr
    exact (hball i (hblen ▸ hi)).2.1
  have hbd : ∀ i (hi : i < bsCount),
      decodePoly p b (m + 1) Q ∣ (decodePoly p b m h) ^ i - decodePoly p b m (bres.1.getD i 0) := by
    intro i hi
    obtain ⟨hidx, _, hd⟩ := hball i hi
    rw [List.getD_eq_getElem bres.1 0 hidx]
    rw [h1e, one_mul] at hd
    exact hd
  set nBlocks := (m + bsCount - 1) / bsCount
  have hm_le_nb : m ≤ nBlocks * bsCount := by
    have hdm := Nat.div_add_mod (m + bsCount - 1) bsCount
    have hml := Nat.mod_lt (m + bsCount - 1) (by omega : 0 < bsCount)
    change m ≤ ((m + bsCount - 1) / bsCount) * bsCount
    rw [mul_comm] at hdm
    omega
  have hg_nb : ValidPacked p b (nBlocks * bsCount) g := validPacked_mono_p hp_pos hm_le_nb hg
  obtain ⟨hres_v, hres_d⟩ := giantHorner_sound hp hm hlogM hlenQ hfit hfit_sub hbs_fit hQ hinv hhSv hhSd
    hblen hbv hbd hg_nb nBlocks 0 bres.2.2 (le_refl _) (validPacked_zero p b m hp_pos) hok
  refine ⟨hres_v, ?_⟩
  rw [decodePoly_zero, zero_mul, zero_add] at hres_d
  have hsum_eq : ∑ r ∈ range (nBlocks * bsCount), C (laneVal b g r : ZMod p) * (decodePoly p b m h) ^ r =
      (decodePoly p b m g).comp (decodePoly p b m h) := by
    have hsub : ∑ r ∈ range (nBlocks * bsCount), C (laneVal b g r : ZMod p) * (decodePoly p b m h) ^ r =
        ∑ r ∈ range m, C (laneVal b g r : ZMod p) * (decodePoly p b m h) ^ r := by
      symm
      refine Finset.sum_subset (Finset.range_mono hm_le_nb) fun r _ hr2 => ?_
      rw [Finset.mem_range] at hr2
      rw [laneVal_of_ge hg.1 (by omega)]; simp
    rw [hsub]
    unfold decodePoly
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun r _ => by simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rwa [hsum_eq] at hres_d

lemma frobPow_sound {p w s b lenQ m logM bsCount Q invRevQ : ℕ} [Fact p.Prime]
    (hp : SimdParams p w s b) (hm : 1 ≤ m) (hlogM : m ≤ 2 ^ logM)
    (hlenQ : 2 * m + 2 ≤ lenQ)
    (hfit : (m + 1) * (p - 1) * (p - 1) < 2 ^ w) (hfit_sub : 2 * p ≤ 2 ^ w)
    (hbs_pos : 1 ≤ bsCount) (hbs_fit : bsCount * (p - 1) * (p - 1) < 2 ^ w)
    (hQ : ValidPacked p b (m + 1) Q) (hinv : ValidPacked p b m invRevQ)
    (hQdeg : 1 ≤ (decodePoly p b (m + 1) Q).natDegree) :
    let mu := 2 ^ s / p
    let rMaskM := mkMask b m; let laneMaskM := (2 ^ w - 1) * rMaskM
    let rMaskQ := mkMask b lenQ; let laneMaskQ := (2 ^ w - 1) * rMaskQ
    let maskMB := Nat.shiftLeft 1 (m * b) - 1
    let revMs := mkRevMasks b logM (2 ^ logM); let revShift := (2 ^ logM - m) * b
    let Qp := decodePoly p b (m + 1) Q
    ∀ fuel k h acc ok a e,
      ValidPacked p b m h → ValidPacked p b m acc →
      Qp ∣ decodePoly p b m h - X ^ (p ^ e) →
      Qp ∣ decodePoly p b m acc - X ^ (p ^ a) →
      let res := frobPow p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount fuel k h acc ok
      res.2 = true →
        ValidPacked p b m res.1 ∧
        Qp ∣ decodePoly p b m res.1 - X ^ (p ^ (a + k * e)) := by
  intro mu rMaskM laneMaskM rMaskQ laneMaskQ maskMB revMs revShift Qp fuel
  induction fuel with
  | zero =>
    intro k h acc ok a e _ hacc _ hacc_d res hok
    dsimp only [res, frobPow] at hok ⊢
    rw [Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨_, rfl⟩
    exact ⟨hacc, by simpa using hacc_d⟩
  | succ fuel ih =>
    intro k h acc ok a e hh hacc hhd haccd res hok
    dsimp only [res, frobPow] at hok ⊢
    by_cases hk0 : k == 0
    · simp only [hk0, if_true] at hok ⊢
      have hk : k = 0 := beq_iff_eq.mp hk0; subst hk
      exact ⟨hacc, by simpa using haccd⟩
    · simp only [hk0, if_false] at hok ⊢
      set p1 := if (k &&& 1 == 1) then
          compModQ p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount acc h
        else (acc, true)
      set p2 := if (k >>> 1 == 0) then (h, true)
        else compModQ p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount h h
      have hmono : ∀ fl kk hh' aa o,
          (frobPow p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount fl kk hh' aa o).2 = true →
          o = true := by
        intro fl; induction fl with
        | zero => intro _ _ _ _ h0; exact (Bool.and_eq_true _ _ |>.mp h0).1
        | succ fl ihf =>
          intro kk _ _ _ h0; dsimp [frobPow] at h0
          by_cases hkz : (kk == 0) = true
          · simp only [hkz, if_true] at h0; exact h0
          · simp only [hkz, Bool.false_eq_true, if_false] at h0
            exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (ihf _ _ _ _ h0)).1).1
      have hobs := hmono _ _ _ _ _ hok
      have hok1 : p1.2 = true := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hobs).1).2
      have hok2 : p2.2 = true := (Bool.and_eq_true _ _ |>.mp hobs).2
      have hp1_s : ValidPacked p b m p1.1 ∧ Qp ∣ decodePoly p b m p1.1 - X ^ (p ^ (a + (k % 2) * e)) := by
        dsimp only [p1] at hok1 ⊢
        by_cases hodd : (k &&& 1 == 1)
        · simp only [hodd, if_true] at hok1 ⊢
          have hk1 : k % 2 = 1 := by have := beq_iff_eq.mp hodd; rw [Nat.and_one_is_mod] at this; exact this
          rw [hk1, one_mul]
          obtain ⟨hv, hd⟩ := compModQ_sound hp hm hlogM hlenQ hfit hfit_sub hbs_pos hbs_fit hQ hinv hacc hh hok1
          refine ⟨hv, ?_⟩
          have hc := mk_comp_eq_pow hQdeg haccd hhd
          have := dvd_add (dvd_neg.mpr hd) hc
          convert this using 1; ring
        · simp only [hodd, if_false] at hok1 ⊢
          have hk0' : k % 2 = 0 := by
            have hne : k &&& 1 ≠ 1 := fun x => hodd (beq_iff_eq.mpr x)
            rw [Nat.and_one_is_mod] at hne; omega
          rw [hk0', zero_mul, add_zero]; exact ⟨hacc, haccd⟩
      have hp2_s : ValidPacked p b m p2.1 ∧ (k / 2 = 0 ∨ Qp ∣ decodePoly p b m p2.1 - X ^ (p ^ (2 * e))) := by
        dsimp only [p2] at hok2 ⊢
        by_cases h0 : (k >>> 1 == 0) = true
        · simp only [h0, if_true]
          have : k >>> 1 = 0 := beq_iff_eq.mp h0
          rw [Nat.shiftRight_eq_div_pow, pow_one] at this
          exact ⟨hh, Or.inl this⟩
        · simp only [h0, Bool.false_eq_true, if_false] at hok2 ⊢
          have hok2' : (compModQ p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount h h).2 = true := hok2
          obtain ⟨hv, hd⟩ := compModQ_sound hp hm hlogM hlenQ hfit hfit_sub hbs_pos hbs_fit hQ hinv hh hh hok2'
          refine ⟨hv, Or.inr ?_⟩
          have hc := mk_comp_eq_pow hQdeg hhd hhd
          rw [show e + e = 2 * e by omega] at hc
          have := dvd_add (dvd_neg.mpr hd) hc
          convert this using 1; ring
      have hesh : k >>> 1 = k / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
      rcases hp2_s.2 with hd0 | hd2
      · have hdiv0 : k >>> 1 = 0 := by rw [hesh, hd0]
        rw [hdiv0] at hok ⊢
        cases fuel with
        | zero =>
          dsimp only [frobPow] at hok ⊢
          refine ⟨hp1_s.1, ?_⟩
          have hke : k = k % 2 := by omega
          conv_rhs => arg 2; arg 2; arg 2; rw [hke]
          exact hp1_s.2
        | succ fuel' =>
          dsimp only [frobPow] at hok ⊢
          simp only [beq_self_eq_true, if_true] at hok ⊢
          refine ⟨hp1_s.1, ?_⟩
          have hke : k = k % 2 := by omega
          conv_rhs => arg 2; arg 2; arg 2; rw [hke]
          exact hp1_s.2
      · obtain ⟨hrv, hrd⟩ := ih (k >>> 1) p2.1 p1.1 (ok && p1.2 && p2.2) (a + (k % 2) * e) (2 * e)
          hp2_s.1 hp1_s.1 hd2 hp1_s.2 hok
        refine ⟨hrv, ?_⟩
        rw [hesh] at hrd
        have heq : a + (k % 2) * e + k / 2 * (2 * e) = a + k * e := by
          have := Nat.mod_add_div k 2; nlinarith
        rwa [heq] at hrd

/-! #### Verified Factor Irreducibility Check (`checkBez` & `checkFactor`) -/

def checkBez (p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskB maskMB Q invRevQ : ℕ)
    (revMs : List (ℕ × ℕ)) (revShift bsCount h1 : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], rem => rem == 1
  | (q, U, V) :: rest, rem =>
    if !isPrimeBool q || !(rem % q == 0) then false
    else if !checkValidNat p b maskB U m 12 || !checkValidNat p b maskB V m 12 then false
    else
      let (hmq, ok1) := frobPow p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount 12 (m / q) h1 (Nat.shiftLeft 1 b) true
      if !ok1 then false
      else
        let diff := simdSubModP p b s mu rMaskM laneMaskM hmq (Nat.shiftLeft 1 b)
        let t1 := simdMulModP p b s mu rMaskQ laneMaskQ U Q
        let t2 := simdMulModP p b s mu rMaskQ laneMaskQ V diff
        let sum := simdAddModP p b s mu rMaskQ laneMaskQ t1 t2
        if sum != 1 then false
        else checkBez p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskB maskMB Q invRevQ revMs revShift bsCount h1 rest (stripAll q 12 rem)

lemma checkBez_sound {p w s b lenQ m logM bsCount Q invRevQ h1 : ℕ} [Fact p.Prime]
    (hp : SimdParams p w s b) (hm : 2 ≤ m) (hlogM : m ≤ 2 ^ logM) (hmlen : m ≤ 2 ^ 12)
    (hlenQ : lenQ = 2 * m + 2)
    (hfit : (m + 1) * (p - 1) * (p - 1) < 2 ^ w) (hfit_sub : 2 * p ≤ 2 ^ w)
    (hbs_pos : 1 ≤ bsCount) (hbs_fit : bsCount * (p - 1) * (p - 1) < 2 ^ w)
    (hQ : ValidPacked p b (m + 1) Q) (hinv : ValidPacked p b m invRevQ)
    (hQdeg : 1 ≤ (decodePoly p b (m + 1) Q).natDegree)
    (hh1v : ValidPacked p b m h1)
    (hh1d : decodePoly p b (m + 1) Q ∣ decodePoly p b m h1 - X ^ p) :
    let mu := 2 ^ s / p
    let rMaskM := mkMask b m; let laneMaskM := (2 ^ w - 1) * rMaskM
    let rMaskQ := mkMask b lenQ; let laneMaskQ := (2 ^ w - 1) * rMaskQ
    let maskB := Nat.shiftLeft 1 b - 1; let maskMB := Nat.shiftLeft 1 (m * b) - 1
    let revMs := mkRevMasks b logM (2 ^ logM); let revShift := (2 ^ logM - m) * b
    ∀ bez rem,
      checkBez p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskB maskMB Q invRevQ revMs revShift bsCount h1 bez rem = true →
      ∀ r : ℕ, r.Prime → r ∣ rem → IsCoprime (decodePoly p b (m + 1) Q) (X ^ (p ^ (m / r)) - X) := by
  intro mu rMaskM laneMaskM rMaskQ laneMaskQ maskB maskMB revMs revShift bez
  have hp_pos : 0 < p := by have := hp.1; omega
  have hb_ge2 : 2 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  have hb_pos : 1 ≤ b := by omega
  have hpb : p ≤ 2 ^ b := by
    have := hp.2.2.2.2.1
    have : 2 ^ (b - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  obtain ⟨hXv, hXe⟩ := decodePoly_shift_one hp.1 hb_ge2 hm
  induction bez with
  | nil =>
    intro rem h r hr hd
    simp only [checkBez, beq_iff_eq] at h; subst h
    exact absurd hd hr.not_dvd_one
  | cons entry rest ih =>
    intro rem h r hr hd
    rcases entry with ⟨q, U, V⟩
    dsimp only [checkBez] at h
    by_cases hchk1 : (!isPrimeBool q || !(rem % q == 0)) = true
    · rw [if_pos hchk1] at h; contradiction
    rw [if_neg hchk1] at h
    have hchk1' : isPrimeBool q = true ∧ rem % q = 0 := by
      cases hpq : isPrimeBool q <;> cases hrm : (rem % q == 0) <;> simp [hpq, hrm] at hchk1
      exact ⟨rfl, beq_iff_eq.mp hrm⟩
    have hq_prime : q.Prime := isPrimeBool_sound hchk1'.1
    by_cases hchk2 : (!checkValidNat p b maskB U m 12 || !checkValidNat p b maskB V m 12) = true
    · rw [if_pos hchk2] at h; contradiction
    rw [if_neg hchk2] at h
    have hchk2' : checkValidNat p b maskB U m 12 = true ∧ checkValidNat p b maskB V m 12 = true := by
      cases hu : checkValidNat p b maskB U m 12 <;> cases hv : checkValidNat p b maskB V m 12 <;> simp [hu, hv] at hchk2
      exact ⟨rfl, rfl⟩
    have hUv : ValidPacked p b m U := checkValidNat_sound hp_pos hb_pos hpb m 12 U hmlen hchk2'.1
    have hVv : ValidPacked p b m V := checkValidNat_sound hp_pos hb_pos hpb m 12 V hmlen hchk2'.2
    set fres := frobPow p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount 12 (m / q) h1 (Nat.shiftLeft 1 b) true
    by_cases hchk3 : (!fres.2) = true
    · rw [if_pos hchk3] at h; contradiction
    rw [if_neg hchk3] at h
    have hfok : fres.2 = true := by cases hfr : fres.2 <;> simp [hfr] at hchk3; rfl
    set diff := simdSubModP p b s mu rMaskM laneMaskM fres.1 (Nat.shiftLeft 1 b)
    set t1 := simdMulModP p b s mu rMaskQ laneMaskQ U Q
    set t2 := simdMulModP p b s mu rMaskQ laneMaskQ V diff
    set sum := simdAddModP p b s mu rMaskQ laneMaskQ t1 t2
    by_cases hchk4 : (sum != 1) = true
    · rw [if_pos hchk4] at h; contradiction
    rw [if_neg hchk4] at h
    have hsum1 : sum = 1 := by simpa [bne_iff_ne] using hchk4
    by_cases hrq : r = q
    · subst hrq
      obtain ⟨hfrv, hfrd⟩ := frobPow_sound hp (by omega) hlogM (by omega) hfit hfit_sub hbs_pos hbs_fit
        hQ hinv hQdeg 12 (m / r) h1 (Nat.shiftLeft 1 b) true 0 1 hh1v hXv
        (by simpa using hh1d) (by rw [hXe]; simp) hfok
      simp only [zero_add, mul_one] at hfrd
      obtain ⟨hdiffv, hdiffe⟩ := simdSubModP_sound hp hfrv hXv hfit_sub
      obtain ⟨ht1v, ht1e⟩ := simdMulModP_sound hp hUv hQ (by omega : m + (m + 1) ≤ lenQ)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hfit)
      obtain ⟨ht2v, ht2e⟩ := simdMulModP_sound hp hVv hdiffv (by omega : m + m ≤ lenQ)
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hfit)
      obtain ⟨_, hsume⟩ := simdAddModP_sound hp ht1v ht2v (by omega : 2 * (p - 1) < 2 ^ w)
      have h1e := (decodePoly_one hp.1 hb_pos (by omega : 1 ≤ lenQ)).2
      obtain ⟨S, hS⟩ := hfrd
      have h1sum : decodePoly p b lenQ sum = 1 := by rw [hsum1, h1e]
      rw [ht1e, ht2e, hdiffe, hXe] at hsume
      rw [h1sum] at hsume
      refine ⟨decodePoly p b m U + decodePoly p b m V * S, decodePoly p b m V, ?_⟩
      linear_combination -hsume - decodePoly p b m V * hS
    · exact ih (stripAll q 12 rem) h r hr (stripAll_prime_dvd hq_prime hr hrq 12 rem hd)

def checkFactor (p w s b m logM bsCount Q invRevQ : ℕ) (bez : List (ℕ × ℕ × ℕ)) : Bool :=
  let maskB := Nat.shiftLeft 1 b - 1
  if m == 1 then
    checkValidNat p b maskB Q 2 10 && (((Q >>> b) &&& maskB) == 1)
  else if m < 2 || m > 1024 || !(m ≤ 1 <<< logM) || bsCount < 1 || bsCount > m + 1 then false
  else if !checkValidNat p b maskB Q (m + 1) 12 || !(((Q >>> (m * b)) &&& maskB) == 1) then false
  else if !checkValidNat p b maskB invRevQ m 12 then false
  else
    let mu := (1 <<< s) / p
    let lenQ := 2 * m + 2
    let rMaskM := mkMask b m; let laneMaskM := ((1 <<< w) - 1) * rMaskM
    let rMaskQ := mkMask b lenQ; let laneMaskQ := ((1 <<< w) - 1) * rMaskQ
    let maskMB := (1 <<< (m * b)) - 1
    let revMs := mkRevMasks b logM (1 <<< logM)
    let revShift := ((1 <<< logM) - m) * b
    let (h1, ok1) := powModQ p b s mu rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift 16 p (1 <<< b) 1 true
    if !ok1 then false
    else
      let (hm, ok2) := frobPow p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount 12 m h1 (1 <<< b) true
      if !ok2 || !(hm == (1 <<< b)) then false
      else checkBez p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskB maskMB Q invRevQ revMs revShift bsCount h1 bez m

lemma decodePoly_monic_of_lead_one {p b m Q : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    (hQ : ValidPacked p b (m + 1) Q) (hlead : laneVal b Q m = 1) :
    (decodePoly p b (m + 1) Q).Monic ∧ (decodePoly p b (m + 1) Q).natDegree = m := by
  have hne1 : (1 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) this
    omega
  have hcm : (decodePoly p b (m + 1) Q).coeff m = 1 := by
    rw [decodePoly_coeff, if_pos (by omega), hlead, Nat.cast_one]
  have hgt : ∀ i, m < i → (decodePoly p b (m + 1) Q).coeff i = 0 := fun i hi => by
    rw [decodePoly_coeff, if_neg (by omega)]
  have hdeg : (decodePoly p b (m + 1) Q).natDegree = m :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcm]; exact hne1))
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcm], hdeg⟩

lemma checkFactor_sound {p w s b m logM bsCount Q invRevQ : ℕ} {bez : List (ℕ × ℕ × ℕ)} [Fact p.Prime]
    (hp : SimdParams p w s b)
    (hfit : (m + 1) * (p - 1) * (p - 1) < 2 ^ w) (hfit_sub : 2 * p ≤ 2 ^ w)
    (h : checkFactor p w s b m logM bsCount Q invRevQ bez = true) :
    ValidPacked p b (m + 1) Q ∧
    (decodePoly p b (m + 1) Q).Monic ∧
    (decodePoly p b (m + 1) Q).natDegree = m ∧
    Irreducible (decodePoly p b (m + 1) Q) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hb_ge2 : 2 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  have hb_pos : 1 ≤ b := by omega
  have hpb : p ≤ 2 ^ b := by
    have := hp.2.2.2.2.1
    have : 2 ^ (b - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  dsimp only [checkFactor] at h
  by_cases hm1 : (m == 1) = true
  · simp only [hm1, if_true, Bool.and_eq_true, beq_iff_eq] at h
    have hm_eq : m = 1 := beq_iff_eq.mp hm1
    subst hm_eq
    have hQv : ValidPacked p b 2 Q := checkValidNat_sound hp_pos hb_pos hpb 2 10 Q (by decide) h.1
    have hlead : laneVal b Q 1 = 1 := by
      unfold laneVal; rw [one_mul]
      rw [shiftLeft_one_eq_pow, Nat.and_two_pow_sub_one_eq_mod] at h; exact h.2
    obtain ⟨hmon, hdeg⟩ := decodePoly_monic_of_lead_one hp.1 hQv hlead
    exact ⟨hQv, hmon, hdeg, Polynomial.irreducible_of_degree_eq_one (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; rfl)⟩
  · simp only [hm1, Bool.false_eq_true, if_false] at h
    by_cases hbad : (m < 2 || m > 1024 || !(m ≤ 1 <<< logM) || bsCount < 1 || bsCount > m + 1) = true
    · rw [if_pos hbad] at h; contradiction
    rw [if_neg hbad] at h
    have hbad' : 2 ≤ m ∧ m ≤ 1024 ∧ m ≤ 2 ^ logM ∧ 1 ≤ bsCount ∧ bsCount ≤ m + 1 := by
      rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hbad
      push Not at hbad
      rcases hbad with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      have h3' : m ≤ 1 <<< logM := by simpa [Bool.not_eq_true'] using h3
      rw [Nat.shiftLeft_eq, one_mul] at h3'
      exact ⟨Nat.succ_le_of_lt (by simpa using h1),
        by simpa using h2, h3',
        Nat.pos_of_ne_zero (by simpa using h4),
        by simpa using h5⟩
    rcases hbad' with ⟨hm_ge2, hm_le, hlogM, hbs_pos, hbs_le⟩
    have hmaskB_eq : Nat.shiftLeft 1 b - 1 = (1 <<< b) - 1 := rfl
    by_cases hbadQ : (!checkValidNat p b (Nat.shiftLeft 1 b - 1) Q (m + 1) 12 || !(((Q >>> (m * b)) &&& (Nat.shiftLeft 1 b - 1)) == 1)) = true
    · rw [if_pos hbadQ] at h; contradiction
    rw [if_neg hbadQ] at h
    have hbadQ' : checkValidNat p b (Nat.shiftLeft 1 b - 1) Q (m + 1) 12 = true ∧
        ((Q >>> (m * b)) &&& (Nat.shiftLeft 1 b - 1)) = 1 := by
      cases hq1 : checkValidNat p b (Nat.shiftLeft 1 b - 1) Q (m + 1) 12
      · exfalso; exact hbadQ (by rw [hq1]; rfl)
      · cases hq2 : (((Q >>> (m * b)) &&& (Nat.shiftLeft 1 b - 1)) == 1)
        · exfalso; exact hbadQ (by rw [hq1, hq2]; rfl)
        · exact ⟨rfl, beq_iff_eq.mp hq2⟩
    have hQv : ValidPacked p b (m + 1) Q := checkValidNat_sound hp_pos hb_pos hpb (m + 1) 12 Q (by omega) hbadQ'.1
    have hlead : laneVal b Q m = 1 := by
      unfold laneVal; rw [shiftLeft_one_eq_pow, Nat.and_two_pow_sub_one_eq_mod] at hbadQ'; exact hbadQ'.2
    obtain ⟨hmon, hdeg⟩ := decodePoly_monic_of_lead_one hp.1 hQv hlead
    by_cases hbadI : (!checkValidNat p b (Nat.shiftLeft 1 b - 1) invRevQ m 12) = true
    · rw [if_pos hbadI] at h; contradiction
    rw [if_neg hbadI] at h
    have hinvV : ValidPacked p b m invRevQ := checkValidNat_sound hp_pos hb_pos hpb m 12 invRevQ (by omega) (by
      cases hi : checkValidNat p b (Nat.shiftLeft 1 b - 1) invRevQ m 12
      · exfalso; exact hbadI (by rw [hi]; rfl)
      · rfl)
    have hpow_sh : ∀ t, (1 <<< t) = 2 ^ t := fun t => by rw [Nat.shiftLeft_eq, one_mul]
    simp only [hpow_sh, shiftLeft_one_eq_pow] at h
    set mu := 2 ^ s / p
    set lenQ := 2 * m + 2
    set rMaskM := mkMask b m; set laneMaskM := (2 ^ w - 1) * rMaskM
    set rMaskQ := mkMask b lenQ; set laneMaskQ := (2 ^ w - 1) * rMaskQ
    set maskMB := Nat.shiftLeft 1 (m * b) - 1
    set revMs := mkRevMasks b logM (2 ^ logM)
    set revShift := (2 ^ logM - m) * b
    have hmb_eq : 2 ^ (m * b) - 1 = maskMB := by dsimp [maskMB]; rw [hpow_sh]
    simp only [hmb_eq] at h
    set pres := powModQ p b s mu rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift 16 p (2 ^ b) 1 true
    by_cases hok1f : (!pres.2) = true
    · rw [if_pos hok1f] at h; contradiction
    rw [if_neg hok1f] at h
    have hok1 : pres.2 = true := by cases hp' : pres.2 <;> simp [hp'] at hok1f; rfl
    set fres := frobPow p b s mu rMaskM laneMaskM rMaskQ laneMaskQ m maskMB Q invRevQ revMs revShift bsCount 12 m pres.1 (2 ^ b) true
    by_cases hok2f : (!fres.2 || !(fres.1 == 2 ^ b)) = true
    · rw [if_pos hok2f] at h; contradiction
    rw [if_neg hok2f] at h
    have hok2' : fres.2 = true ∧ fres.1 = 2 ^ b := by
      cases hf1 : fres.2
      · simp [hf1] at hok2f
      · cases hf2 : (fres.1 == 2 ^ b)
        · simp [hf1, hf2] at hok2f
        · exact ⟨rfl, beq_iff_eq.mp hf2⟩
    have hok2 : fres.2 = true := hok2'.1
    have hfm_eq : fres.1 = 2 ^ b := hok2'.2
    obtain ⟨hXv, hXe⟩ := decodePoly_shift_one hp.1 hb_ge2 hm_ge2
    obtain ⟨h1v, h1e⟩ := decodePoly_one hp.1 hb_pos (by omega : 1 ≤ m)
    rw [shiftLeft_one_eq_pow] at hXv hXe
    obtain ⟨hp1v, hp1d⟩ := powModQ_sound hp (by omega) hlogM (le_refl _) hfit hfit_sub hQv hinvV
      16 p (2 ^ b) 1 true hXv h1v hok1
    change ValidPacked p b m pres.1 at hp1v
    change decodePoly p b (m + 1) Q ∣ decodePoly p b m 1 * (decodePoly p b m (2 ^ b)) ^ p - decodePoly p b m pres.1 at hp1d
    rw [h1e, hXe, one_mul] at hp1d
    have hp1d' : decodePoly p b (m + 1) Q ∣ decodePoly p b m pres.1 - X ^ p := by
      have hneg := dvd_neg.mpr hp1d
      have hring : -(X ^ p - decodePoly p b m pres.1) = decodePoly p b m pres.1 - X ^ p := by ring
      rwa [hring] at hneg
    have hbs_fit : bsCount * (p - 1) * (p - 1) < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbs_le)) hfit
    obtain ⟨_, hfrd⟩ := frobPow_sound hp (by omega) hlogM (le_refl _) hfit hfit_sub hbs_pos hbs_fit
      hQv hinvV (by omega) 12 m pres.1 (2 ^ b) true 0 1 hp1v hXv
      (by simpa using hp1d') (by rw [hXe]; simp) hok2
    change decodePoly p b (m + 1) Q ∣ decodePoly p b m fres.1 - X ^ (p ^ (0 + m * 1)) at hfrd
    rw [hfm_eq, hXe, zero_add, mul_one] at hfrd
    have hpow : decodePoly p b (m + 1) Q ∣ X ^ (p ^ m) - X := by
      have hneg := dvd_neg.mpr hfrd
      have hring : -((X : (ZMod p)[X]) - X ^ (p ^ m)) = X ^ (p ^ m) - X := by ring
      rwa [hring] at hneg
    have hcop := checkBez_sound hp hm_ge2 hlogM (by omega) rfl hfit hfit_sub hbs_pos hbs_fit
      hQv hinvV (by omega) hp1v hp1d' bez m
      (by
        have heq_b : Nat.shiftLeft 1 b - 1 = 2 ^ b - 1 := by rw [shiftLeft_one_eq_pow]
        rw [heq_b]
        exact h)
    exact ⟨hQv, hmon, hdeg, rabin_irreducible (by omega) hmon hdeg hpow hcop⟩

/-! #### `mkAn_sound` & `checkEntry` & `checkRange` -/

lemma mkAnGo_sound {p b n : ℕ} (hp : 2 ≤ p) (hb : 1 ≤ b) (hpb : p ≤ 2 ^ b) :
    ∀ k acc : ℕ, k ≤ n + 1 → ValidPacked p b (n + 1 - k) acc →
      ValidPacked p b (n + 1) (mkAnGo p b n k acc) ∧
      ∀ i < n + 1, laneVal b (mkAnGo p b n k acc) i =
        if i < k then
          let cb := lucasCB p 12 (2 * (n - i)) (n - i)
          (cb * cb) % p
        else laneVal b acc (i - k) := by
  intro k
  induction k with
  | zero =>
    intro acc _ hacc
    refine ⟨by simpa [mkAnGo] using hacc, fun i _ => by simp [mkAnGo]⟩
  | succ k ih =>
    intro acc hk hacc
    dsimp only [mkAnGo]
    set cb := lucasCB p 12 (2 * (n - k)) (n - k)
    set sq := (cb * cb) % p
    have hsq_lt_p : sq < p := Nat.mod_lt _ (by omega)
    have hsq_lt_b : sq < 2 ^ b := hsq_lt_p.trans_le hpb
    set acc' := (acc <<< b) ||| sq
    have hacc'_eq : acc' = acc * 2 ^ b + sq := by
      dsimp only [acc']
      rw [Nat.shiftLeft_eq]
      apply Nat.eq_of_testBit_eq; intro pos
      rw [Nat.testBit_or]
      by_cases hpos : pos < b
      · have hlow : (acc * 2 ^ b).testBit pos = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq,
            show 2 ^ b = 2 ^ pos * 2 ^ (b - pos) by rw [← pow_add, Nat.add_sub_cancel' hpos.le],
            show acc * (2 ^ pos * 2 ^ (b - pos)) = 2 ^ pos * (acc * 2 ^ (b - pos)) by ring,
            Nat.mul_div_cancel_left _ (by positivity)]
          have hev : 2 ^ (b - pos) % 2 = 0 := by
            rw [show 2 ^ (b - pos) = 2 * 2 ^ (b - pos - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
              Nat.mul_mod_right]
          simp [Nat.mul_mod, hev]
        rw [hlow, Bool.false_or]
        have : (acc * 2 ^ b + sq) / 2 ^ pos = acc * 2 ^ (b - pos) + sq / 2 ^ pos := by
          rw [show 2 ^ b = 2 ^ pos * 2 ^ (b - pos) by rw [← pow_add, Nat.add_sub_cancel' hpos.le],
            show acc * (2 ^ pos * 2 ^ (b - pos)) = 2 ^ pos * (acc * 2 ^ (b - pos)) by ring,
            Nat.mul_add_div (by positivity)]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, this]
        have hev : 2 ^ (b - pos) % 2 = 0 := by
          rw [show 2 ^ (b - pos) = 2 * 2 ^ (b - pos - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
            Nat.mul_mod_right]
        rw [Nat.add_mod, Nat.mul_mod, hev, mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]
      · push Not at hpos
        rw [Nat.testBit_lt_two_pow (hsq_lt_b.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos)),
          Bool.or_false]
        have h1 : (acc * 2 ^ b).testBit pos = acc.testBit (pos - b) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            show 2 ^ pos = 2 ^ b * 2 ^ (pos - b) by rw [← pow_add, Nat.add_sub_cancel' hpos],
            ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
        have h2 : (acc * 2 ^ b + sq).testBit pos = acc.testBit (pos - b) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
            show 2 ^ pos = 2 ^ b * 2 ^ (pos - b) by rw [← pow_add, Nat.add_sub_cancel' hpos],
            ← Nat.div_div_eq_div_mul,
            show acc * 2 ^ b + sq = 2 ^ b * acc + sq by ring,
            Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hsq_lt_b, add_zero]
        exact h1.trans h2.symm
    have hacc'_lt : acc' < 2 ^ ((n + 1 - k) * b) := by
      rw [hacc'_eq, show (n + 1 - k) * b = (n + 1 - (k + 1)) * b + b by
        rw [show n + 1 - k = (n + 1 - (k + 1)) + 1 by omega, Nat.succ_mul], pow_add]
      have h1 := hacc.1
      nlinarith
    have hacc'_l : ∀ j, laneVal b acc' j = if j = 0 then sq else laneVal b acc (j - 1) := by
      intro j; rw [hacc'_eq]
      cases j with
      | zero =>
        unfold laneVal; simp only [zero_mul, Nat.shiftRight_zero, if_true]
        rw [show acc * 2 ^ b + sq = sq + acc * 2 ^ b by ring, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hsq_lt_b]
      | succ j' =>
        unfold laneVal; simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          show (j' + 1) * b = b + j' * b by ring, pow_add, ← Nat.div_div_eq_div_mul,
          show acc * 2 ^ b + sq = 2 ^ b * acc + sq by ring,
          Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hsq_lt_b, add_zero]
    have hacc'_v : ValidPacked p b (n + 1 - k) acc' := by
      refine ⟨hacc'_lt, fun j hj => ?_⟩
      rw [hacc'_l j]
      split_ifs with h0
      · exact hsq_lt_p
      · exact hacc.2 (j - 1) (by omega)
    obtain ⟨hv, hl⟩ := ih acc' (by omega) hacc'_v
    refine ⟨hv, fun i hi => ?_⟩
    rw [hl i hi]
    by_cases h1 : i < k
    · simp [h1, show i < k + 1 by omega]
    · by_cases h2 : i = k
      · subst h2; simp [hacc'_l 0, cb, sq]
      · simp only [h1, show ¬(i < k + 1) by omega, if_false, hacc'_l (i - k),
          show i - k ≠ 0 by omega, show i - k - 1 = i - (k + 1) by omega]

lemma mkAn_sound {p b n : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hb : 1 ≤ b) (hpb : p ≤ 2 ^ b)
    (hpow : 2 * n < p ^ 12) :
    ValidPacked p b (n + 1) (mkAn p b n) ∧
    decodePoly p b (n + 1) (mkAn p b n) =
      ∑ i ∈ range (n + 1), C (((n - i).centralBinom : ZMod p) ^ 2) * X ^ i := by
  obtain ⟨hv, hl⟩ := mkAnGo_sound hp hb hpb (n + 1) 0 (le_refl _) (by
    simp only [Nat.sub_self]; exact validPacked_zero p b 0 (by omega))
  refine ⟨hv, ?_⟩
  unfold decodePoly mkAn
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [hl i hi', if_pos hi']
  have hluc : lucasCB p 12 (2 * (n - i)) (n - i) = (n - i).centralBinom % p := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact lucasCB_eq 12 (2 * (n - i)) (n - i) (by omega)
  simp [hluc, sq]

structure CertEntry where
  n : ℕ
  p : ℕ
  w : ℕ
  s : ℕ
  b : ℕ
  factors : List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ))

def checkSimdParams (p w s b : ℕ) : Bool :=
  (2 ≤ p) && (1 ≤ w) && (w ≤ s) && (s + w ≤ b) &&
  (2 * p ≤ Nat.shiftLeft 1 (b - 1)) && (((Nat.shiftLeft 1 w) - 1) * p < Nat.shiftLeft 1 s)

lemma checkSimdParams_sound {p w s b : ℕ} (h : checkSimdParams p w s b = true) :
    SimdParams p w s b := by
  unfold checkSimdParams at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, shiftLeft_one_eq_pow] at h
  rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

def log2CeilGo (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc => if m ≤ Nat.shiftLeft 1 acc then acc else log2CeilGo m fuel (acc + 1)

def log2Ceil (m : ℕ) : ℕ := log2CeilGo m 12 0

def sqrtCeilGo (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc => if m ≤ acc * acc then acc else sqrtCeilGo m fuel (acc + 1)

def sqrtCeil (m : ℕ) : ℕ := sqrtCeilGo m 35 1

def checkFactorsAndProd (p w s b n mu rMaskAn laneMaskAn : ℕ) :
    List (ℕ × ℕ × ℕ × List (ℕ × ℕ × ℕ)) → ℕ → ℕ → List ℕ → Bool
  | [], prod, degSum, degs =>
    (degSum == n) && (prod == mkAn p b n) && noOddRange (foldDPRec degs 1) 3 ((n / 2 - 1) / 2)
  | (m, Q, invRevQ, bez) :: rest, prod, degSum, degs =>
    if degSum + m > n then false
    else if !checkFactor p w s b m (log2Ceil m) (sqrtCeil m) Q invRevQ bez then false
    else
      let prod' := simdMulModP p b s mu rMaskAn laneMaskAn prod Q
      checkFactorsAndProd p w s b n mu rMaskAn laneMaskAn rest prod' (degSum + m) (m :: degs)

lemma checkFactorsAndProd_sound {p w s b n : ℕ} [Fact p.Prime]
    (hp : SimdParams p w s b) (hfitAn : (n + 1) * (p - 1) * (p - 1) < 2 ^ w)
    (hfit_sub : 2 * p ≤ 2 ^ w) (hn7 : 7 ≤ n) (hpow12 : 2 * n < p ^ 12) :
    let mu := 2 ^ s / p; let rMaskAn := mkMask b (n + 2); let laneMaskAn := (2 ^ w - 1) * rMaskAn
    ∀ fs prod degSum degs,
      degSum ≤ n →
      ValidPacked p b (degSum + 1) prod →
      (decodePoly p b (degSum + 1) prod).natDegree ≤ degSum →
      checkFactorsAndProd p w s b n mu rMaskAn laneMaskAn fs prod degSum degs = true →
      ∃ Qs : List (ZMod p)[X],
        (∀ Q ∈ Qs, Irreducible Q) ∧
        decodePoly p b (degSum + 1) prod * Qs.prod =
          ∑ i ∈ range (n + 1), C (((n - i).centralBinom : ZMod p) ^ 2) * X ^ i ∧
        noOddRange (foldDPRec (Qs.map Polynomial.natDegree ++ degs) 1) 3 ((n / 2 - 1) / 2) = true := by
  intro mu rMaskAn laneMaskAn fs
  have hp_pos : 0 < p := by have := hp.1; omega
  have hb_pos : 1 ≤ b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  have hpb : p ≤ 2 ^ b := by
    have := hp.2.2.2.2.1
    have : 2 ^ (b - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  induction fs with
  | nil =>
    intro prod degSum degs hle hprod _ hchk
    simp only [checkFactorsAndProd, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨rfl, hpeq⟩, hno⟩
    obtain ⟨_, hAn⟩ := mkAn_sound hp.1 hb_pos hpb hpow12
    exact ⟨[], by simp, by rw [List.prod_nil, mul_one, hpeq, hAn], by simpa using hno⟩
  | cons f rest ih =>
    intro prod degSum degs hle hprod hdeg_p hchk
    rcases f with ⟨m, Q, invRevQ, bez⟩
    dsimp only [checkFactorsAndProd] at hchk
    by_cases hgt : degSum + m > n
    · simp [hgt] at hchk
    simp only [hgt, if_false] at hchk
    by_cases hbad : (!checkFactor p w s b m (log2Ceil m) (sqrtCeil m) Q invRevQ bez) = true
    · simp [hbad] at hchk
    simp only [hbad, Bool.false_eq_true, if_false] at hchk
    have hfok : checkFactor p w s b m (log2Ceil m) (sqrtCeil m) Q invRevQ bez = true := by
      simpa using hbad
    have hfit_m : (m + 1) * (p - 1) * (p - 1) < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hfitAn
    obtain ⟨hQv, hQmon, hQdeg, hQirr⟩ := checkFactor_sound hp hfit_m hfit_sub hfok
    set prod' := simdMulModP p b s mu rMaskAn laneMaskAn prod Q
    have hfit_mul : min (degSum + 1) (m + 1) * (p - 1) * (p - 1) < 2 ^ w :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) hfitAn
    obtain ⟨hprod'v, hprod'e⟩ := simdMulModP_sound hp hprod hQv (by omega : (degSum + 1) + (m + 1) ≤ n + 2) hfit_mul
    have hmul_deg : (decodePoly p b (degSum + 1) prod * decodePoly p b (m + 1) Q).natDegree ≤ degSum + m := by
      by_cases hp0 : decodePoly p b (degSum + 1) prod = 0
      · simp [hp0]
      · exact (Polynomial.natDegree_mul hp0 hQmon.ne_zero).le.trans (by omega)
    obtain ⟨hprod'_sm, hprod'_deq⟩ := decodePoly_eq_zero_above (by omega : degSum + m + 1 ≤ n + 2)
      hprod'v hprod'e (fun i h1 _ => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hmul_deg (by omega)))
    obtain ⟨Qs, hQirrs, hprod_eq, hno⟩ :=
      ih prod' (degSum + m) (m :: degs) (by omega) hprod'_sm (by rw [hprod'_deq]; exact hmul_deg) hchk
    refine ⟨decodePoly p b (m + 1) Q :: Qs, fun R hR => ?_, ?_, ?_⟩
    · simp only [List.mem_cons] at hR
      rcases hR with rfl | hR'
      · exact hQirr
      · exact hQirrs R hR'
    · rw [List.prod_cons, ← mul_assoc, ← hprod'_deq, hprod_eq]
    · have hswap : ∀ (x y dp : ℕ), (dp ||| (dp <<< x)) ||| ((dp ||| (dp <<< x)) <<< y) =
          (dp ||| (dp <<< y)) ||| ((dp ||| (dp <<< y)) <<< x) := by
        intro x y dp; apply Nat.eq_of_testBit_eq; intro k
        have hside : ∀ a b : ℕ, ((dp ||| (dp <<< a)) ||| ((dp ||| (dp <<< a)) <<< b)).testBit k =
            (dp.testBit k || (decide (a ≤ k) && dp.testBit (k - a)) ||
              (decide (b ≤ k) && dp.testBit (k - b)) ||
              (decide (a + b ≤ k) && dp.testBit (k - (a + b)))) := by
          intro a b
          rcases Nat.eq_zero_or_pos a with rfl | ha_pos
          · simp [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
          rcases Nat.eq_zero_or_pos b with rfl | hb_pos
          · simp [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
            cases dp.testBit k <;> cases (decide (a ≤ k) && dp.testBit (k - a)) <;> rfl
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]
          by_cases ha : a ≤ k <;> by_cases hb : b ≤ k
          · simp only [ha, hb, decide_true, Bool.true_and]
            by_cases hab : a + b ≤ k
            · have : a ≤ k - b := by omega
              simp [hab, this, show k - b - a = k - (a + b) by omega, Bool.or_assoc]
            · have : ¬(a ≤ k - b) := by omega
              simp [hab, this, Bool.or_assoc]
          · simp [ha, hb, show ¬(a + b ≤ k) by omega, show ¬(a ≤ k - b) by omega]
          · simp [ha, hb, show ¬(a + b ≤ k) by omega, show ¬(a ≤ k - b) by omega]
          · simp [ha, hb, show ¬(a + b ≤ k) by omega]
        rw [hside x y, hside y x, show x + y = y + x by omega]
        cases dp.testBit k <;> cases (decide (x ≤ k) && dp.testBit (k - x)) <;>
          cases (decide (y ≤ k) && dp.testBit (k - y)) <;>
          cases (decide (y + x ≤ k) && dp.testBit (k - (y + x))) <;> rfl
      have hmid : ∀ (L1 L2 : List ℕ) (a dp : ℕ),
          foldDPRec (a :: (L1 ++ L2)) dp = foldDPRec (L1 ++ (a :: L2)) dp := by
        intro L1; induction L1 with
        | nil => intro _ _ _; rfl
        | cons x xs ih1 =>
          intro L2 a dp; simp only [List.cons_append, foldDPRec]
          rw [hswap a x dp]; exact ih1 L2 a (dp ||| (dp <<< x))
      simp only [List.map_cons, List.cons_append, hQdeg]
      rwa [hmid (Qs.map Polynomial.natDegree) degs m 1]

def checkEntry (e : CertEntry) : Bool :=
  (7 ≤ e.n) && (e.n < 1024) && isPrimeBool e.p && (e.p ≤ 10000) &&
  checkSimdParams e.p e.w e.s e.b &&
  ((e.n + 1) * (e.p - 1) * (e.p - 1) < Nat.shiftLeft 1 e.w) &&
  (2 * e.p ≤ Nat.shiftLeft 1 e.w) &&
  (2 * e.n < e.p ^ 12) &&
  let mu := (Nat.shiftLeft 1 e.s) / e.p
  let rMaskAn := mkMask e.b (e.n + 2)
  let laneMaskAn := ((Nat.shiftLeft 1 e.w) - 1) * rMaskAn
  checkFactorsAndProd e.p e.w e.s e.b e.n mu rMaskAn laneMaskAn e.factors 1 0 []

theorem checkEntry_sound {e : CertEntry} (h : checkEntry e = true) :
    e.p.Prime ∧ e.p ≤ 10000 ∧
    ∀ d : ℕ, Odd d → 3 ≤ d → d ≤ e.n / 2 →
      ∀ F : (ZMod e.p)[X], F.Monic → F.natDegree = d →
        ¬ F ∣ ∑ i ∈ range (e.n + 1), C (((e.n - i).centralBinom : ZMod e.p) ^ 2) * X ^ i := by
  unfold checkEntry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, shiftLeft_one_eq_pow] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hn7, hnlt⟩, hprime⟩, hp_le⟩, hsimd⟩, hfitAn⟩, hfit_sub⟩, hpow12⟩, hfp⟩
  have hp_prime : e.p.Prime := isPrimeBool_sound hprime
  haveI : Fact e.p.Prime := ⟨hp_prime⟩
  have hp : SimdParams e.p e.w e.s e.b := checkSimdParams_sound hsimd
  have hb_pos : 1 ≤ e.b := by have := hp.2.1; have := hp.2.2.1; have := hp.2.2.2.1; omega
  obtain ⟨h1v, h1e⟩ := decodePoly_one hp.1 hb_pos (le_refl 1)
  obtain ⟨Qs, hirr, hprod, hno⟩ :=
    checkFactorsAndProd_sound hp hfitAn hfit_sub hn7 hpow12 e.factors 1 0 []
      (by omega) h1v (by rw [h1e]; simp) hfp
  rw [h1e, one_mul] at hprod
  rw [List.append_nil] at hno
  refine ⟨hp_prime, hp_le, fun d hodd hd3 hdle => ?_⟩
  refine no_monic_dvd_prod_of_no_subsum hprod.symm hirr (fun S hS hsum => ?_)
  have hbit := testBit_foldDP_sublist (Qs.map Polynomial.natDegree) (S.map Polynomial.natDegree) 1 0
    (hS.map Polynomial.natDegree) (by decide)
  rw [zero_add, hsum] at hbit
  have hfalse := noOddRange_sound' ((e.n / 2 - 1) / 2) 3 (foldDPRec (Qs.map Polynomial.natDegree) 1) d
    ⟨1, by omega⟩ hno hodd hd3 (by obtain ⟨k, rfl⟩ := hodd; omega)
  rw [hfalse] at hbit
  contradiction

def checkRange : ℕ → ℕ → List CertEntry → Bool
  | nCur, nHi, [] => nCur > nHi
  | nCur, nHi, e :: es => (e.n == nCur) && checkEntry e && checkRange (nCur + 2) nHi es

theorem checkRange_sound :
    ∀ (es : List CertEntry) (nCur nHi : ℕ),
      Odd nCur → checkRange nCur nHi es = true →
      ∀ n d : ℕ, Odd n → nCur ≤ n → n ≤ nHi → Odd d → 3 ≤ d → d ≤ n / 2 →
        ∃ p : ℕ, p.Prime ∧ p ≤ 10000 ∧
          ∀ F : (ZMod p)[X], F.Monic → F.natDegree = d →
            ¬ F ∣ ∑ i ∈ range (n + 1), C (((n - i).centralBinom : ZMod p) ^ 2) * X ^ i := by
  intro es
  induction es with
  | nil =>
    intro nCur nHi _ h n _ _ h1 h2
    simp only [checkRange, decide_eq_true_eq] at h; omega
  | cons e es ih =>
    intro nCur nHi hoddC h n d hoddN h1 h2 hd ho3 hdle
    simp only [checkRange, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨heq, hent⟩, hrest⟩
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · subst heq
      obtain ⟨hp, hple, hno⟩ := checkEntry_sound hent
      exact ⟨e.p, hp, hple, hno d hd ho3 hdle⟩
    · have hge2 : nCur + 2 ≤ n := by
        obtain ⟨a, rfl⟩ := hoddC; obtain ⟨c, rfl⟩ := hoddN; omega
      exact ih (nCur + 2) nHi (by obtain ⟨a, rfl⟩ := hoddC; exact ⟨a + 1, by omega⟩)
        hrest n d hoddN hge2 h2 hd ho3 hdle

end A115257H3

private lemma checkRange_cons_of {e : A115257H3.CertEntry} {es : List A115257H3.CertEntry} {nCur nHi : ℕ}
    (h1 : e.n = nCur) (h2 : A115257H3.checkEntry e = true)
    (h3 : A115257H3.checkRange (nCur + 2) nHi es = true) :
    A115257H3.checkRange nCur nHi (e :: es) = true := by
  simp [A115257H3.checkRange, h1, h2, h3]

private def e_193 : A115257H3.CertEntry :=
  ⟨193, 397, 25, 34, 60, [
    (54, 0x100000000000014800000000000015c0000000000001270000000000000ba00000000000012b00000000000014400000000000018c00000000000016300000000000003100000000000002100000000000011100000000000004200000000000014a0000000000001570000000000000c700000000000018500000000000017b00000000000007900000000000017c0000000000000df00000000000005100000000000007b00000000000003d00000000000005600000000000001c0000000000000540000000000000810000000000000330000000000001860000000000000790000000000000ed0000000000000af0000000000000d400000000000012a00000000000014200000000000018b00000000000013a00000000000011e0000000000000470000000000000b200000000000009f00000000000010500000000000007e00000000000017a00000000000017200000000000007c0000000000000f50000000000000aa0000000000001710000000000001720000000000001700000000000000340000000000000d9000000000000152, 0x16200000000000010a0000000000000f600000000000001a00000000000016300000000000001300000000000006200000000000002e00000000000014700000000000005300000000000008800000000000008900000000000008b00000000000014000000000000011600000000000015f00000000000006a00000000000004d0000000000001830000000000000ae00000000000009700000000000003400000000000001300000000000003b0000000000000120000000000000d50000000000000a00000000000001540000000000000060000000000000890000000000000e60000000000001100000000000000b10000000000000150000000000000d20000000000000a70000000000000e500000000000003f00000000000017700000000000000d0000000000001050000000000001690000000000001520000000000000290000000000000380000000000000b00000000000000d600000000000000500000000000012300000000000017800000000000013100000000000002e000000000000045000000000000001, [(2, 0x3200000000000016200000000000012b0000000000000f10000000000000b20000000000001110000000000000970000000000000fc0000000000000910000000000001130000000000000450000000000000a50000000000000a800000000000010400000000000008c0000000000000af00000000000001b00000000000015d0000000000000590000000000000c000000000000002700000000000017c00000000000017d00000000000010b0000000000000fd00000000000000b00000000000003c0000000000000a500000000000011300000000000015f0000000000000880000000000000e800000000000016e00000000000003400000000000017e0000000000000490000000000000150000000000000f00000000000000f60000000000001390000000000000160000000000001790000000000000eb0000000000001540000000000000380000000000000da00000000000015000000000000004e0000000000000350000000000000c00000000000000d30000000000000f00000000000000dd, 0x12f0000000000000870000000000000c50000000000000b400000000000011c0000000000001710000000000000b50000000000000330000000000000e900000000000011500000000000010f00000000000011d0000000000000100000000000000b10000000000001700000000000000b70000000000000be0000000000001450000000000000e900000000000010e0000000000000720000000000000ca00000000000005e00000000000016c0000000000001870000000000000f60000000000000540000000000001540000000000000250000000000001030000000000001490000000000000fe00000000000004e0000000000000c300000000000013f00000000000005d0000000000000610000000000001250000000000000280000000000000e400000000000002200000000000015c00000000000008400000000000017b00000000000000d0000000000000180000000000001120000000000000030000000000000090000000000000bb00000000000015d00000000000018200000000000015d00000000000011f), (3, 0x1540000000000000560000000000000350000000000000eb00000000000011c0000000000000e30000000000000020000000000000650000000000000270000000000000ce00000000000006000000000000012e00000000000013b0000000000000ce00000000000012700000000000009b00000000000005600000000000011300000000000014f0000000000000670000000000001400000000000000aa00000000000005e00000000000010e00000000000015c00000000000005d00000000000001a0000000000000290000000000000360000000000000090000000000000440000000000001850000000000000220000000000000120000000000001270000000000000960000000000000800000000000000700000000000000cc0000000000000540000000000001860000000000000500000000000001120000000000000420000000000000cd00000000000006400000000000005b00000000000015f0000000000000de00000000000007a00000000000006e0000000000000d100000000000017b, 0xf60000000000000e000000000000010a00000000000008900000000000002400000000000005300000000000005400000000000004400000000000014b00000000000005900000000000000e00000000000005200000000000014b0000000000000b600000000000015f0000000000000e60000000000000870000000000000760000000000000590000000000000a70000000000001620000000000000f800000000000010a00000000000009600000000000018800000000000015500000000000010a00000000000007600000000000000d0000000000000ec0000000000000c80000000000000ab00000000000011f00000000000008e00000000000003f00000000000006f00000000000001d0000000000000a000000000000017e0000000000000020000000000000ba00000000000018b00000000000002400000000000014800000000000005500000000000002c0000000000001700000000000000650000000000001500000000000000940000000000000820000000000000f00000000000001630000000000000b0)]),
    (139, 0x10000000000000490000000000001660000000000000c500000000000001600000000000003100000000000016200000000000014000000000000012a0000000000000e800000000000007e00000000000018200000000000011800000000000007d0000000000001330000000000001310000000000000950000000000000d50000000000000df0000000000000e800000000000015700000000000009d0000000000000af00000000000014e00000000000007e0000000000000e100000000000000600000000000014400000000000015300000000000010200000000000015600000000000017b00000000000013700000000000018b00000000000015c0000000000000df00000000000015600000000000001b00000000000000f0000000000000c700000000000018500000000000007d0000000000000e600000000000004c00000000000005300000000000011b0000000000000ad00000000000009800000000000011900000000000018400000000000012a00000000000006d0000000000000a50000000000000b300000000000008b0000000000001270000000000001190000000000000ed0000000000001000000000000001510000000000000b200000000000013d00000000000005a0000000000001820000000000000f400000000000018900000000000015700000000000000800000000000010200000000000018500000000000018600000000000018c00000000000016100000000000009500000000000013f0000000000001410000000000000b800000000000009100000000000014c00000000000000b0000000000000bf0000000000001700000000000000c900000000000009500000000000003e00000000000005100000000000014c00000000000006100000000000002600000000000006b00000000000016100000000000001e00000000000007b00000000000009c00000000000016600000000000010200000000000016900000000000003f0000000000000e40000000000001690000000000000350000000000000f90000000000000c400000000000016300000000000007d0000000000000c40000000000000c70000000000000850000000000000e100000000000010c00000000000018a0000000000000120000000000000090000000000001040000000000000790000000000001180000000000000f10000000000000b400000000000005000000000000017d0000000000001100000000000000d500000000000007e00000000000012500000000000000100000000000010a00000000000001300000000000004f0000000000000b60000000000000e70000000000000f50000000000000740000000000000b300000000000007c00000000000013f0000000000000c8000000000000062000000000000141000000000000042000000000000070, 0xe200000000000008800000000000017f00000000000000d00000000000009800000000000015c0000000000000400000000000000540000000000000300000000000000080000000000000d70000000000000910000000000000d000000000000013700000000000003a00000000000018400000000000007600000000000000000000000000010b0000000000000b300000000000002c00000000000010a0000000000000b20000000000000b80000000000000680000000000001880000000000001020000000000000860000000000000270000000000000ba00000000000006200000000000017900000000000003600000000000001700000000000015600000000000005500000000000002500000000000014e00000000000011d00000000000008000000000000016a00000000000011000000000000012800000000000001c00000000000000300000000000012a0000000000000c10000000000000cc0000000000000e80000000000001070000000000000890000000000000f700000000000013500000000000004a0000000000001670000000000000be00000000000016a00000000000000400000000000002b0000000000000e20000000000001180000000000001050000000000000320000000000000350000000000000f90000000000000b80000000000000f800000000000011400000000000006600000000000018b00000000000014800000000000017700000000000011400000000000012b0000000000000bf0000000000000830000000000000fa0000000000000ae00000000000001700000000000012500000000000004c0000000000000180000000000000980000000000000da0000000000000e900000000000017d0000000000001350000000000000790000000000000fb0000000000000cf00000000000001600000000000018200000000000016c00000000000002a0000000000000130000000000000800000000000000dc00000000000011800000000000015d0000000000001530000000000000fa00000000000008400000000000004b00000000000014f0000000000000c800000000000015900000000000001100000000000004f00000000000017f0000000000000f100000000000008b0000000000000dd00000000000011e0000000000000e80000000000000b50000000000000cd0000000000000470000000000000540000000000000460000000000001780000000000000df0000000000000080000000000000e700000000000017600000000000000700000000000008b00000000000007d0000000000000620000000000000730000000000000db00000000000010600000000000007400000000000015b00000000000005700000000000014900000000000006b0000000000000cf000000000000144000000000000001, [(139, 0x8c00000000000005c0000000000000e200000000000017a0000000000001530000000000000d200000000000006f00000000000002600000000000009700000000000003e00000000000006a00000000000006000000000000007b00000000000009600000000000013800000000000003d00000000000014900000000000001600000000000011900000000000014900000000000017500000000000016f00000000000006100000000000007000000000000004500000000000001000000000000017300000000000006700000000000017f00000000000018c0000000000000fc00000000000010500000000000007a0000000000000950000000000001340000000000001710000000000000e000000000000014500000000000013700000000000000000000000000013200000000000004d00000000000000b00000000000004800000000000004f00000000000000900000000000008a00000000000013a0000000000001090000000000000e800000000000003a0000000000000380000000000000430000000000001100000000000000360000000000000f000000000000013a00000000000004700000000000015400000000000011a00000000000010200000000000009d0000000000000120000000000000ce00000000000003c00000000000007e0000000000000060000000000001420000000000000f700000000000002b0000000000000a30000000000000d800000000000008500000000000018c0000000000000a500000000000012b0000000000000760000000000000b200000000000002e0000000000000f500000000000005d0000000000000e300000000000017e00000000000005100000000000002000000000000013600000000000009400000000000009d0000000000000b40000000000000d600000000000001d0000000000000c800000000000007c0000000000000660000000000001120000000000000410000000000000700000000000001180000000000000dd0000000000000c10000000000000440000000000000da00000000000014500000000000010e00000000000002f00000000000003000000000000012700000000000015b00000000000016a0000000000000f30000000000000d50000000000000ca00000000000017d00000000000002c0000000000000e500000000000010d0000000000000d300000000000015500000000000000c0000000000000e000000000000002300000000000000500000000000010e0000000000000e400000000000006500000000000009a00000000000008400000000000000d00000000000004f00000000000015a00000000000008c00000000000009100000000000000300000000000002a00000000000004900000000000005d000000000000002000000000000173, 0x4b0000000000000b80000000000001200000000000000cb0000000000000ca00000000000005000000000000010700000000000015d0000000000000df0000000000000ad00000000000007000000000000017f0000000000000420000000000000f20000000000000eb0000000000000a000000000000003300000000000011d0000000000000d800000000000014800000000000015f0000000000000a70000000000000ba0000000000000d200000000000015200000000000001d00000000000018500000000000002c0000000000001690000000000000290000000000000b60000000000000a20000000000000b00000000000001310000000000000f300000000000016b0000000000000bc0000000000001160000000000001670000000000001820000000000001330000000000000080000000000000390000000000000d800000000000009c0000000000000f60000000000000400000000000001870000000000000c200000000000016100000000000004e00000000000003c0000000000000650000000000001800000000000000350000000000000c50000000000000f20000000000000a900000000000011500000000000007a0000000000000520000000000000bb00000000000012700000000000012a0000000000000860000000000000b700000000000011900000000000016b00000000000017b00000000000002300000000000012200000000000003e0000000000001040000000000000400000000000000f20000000000001710000000000000900000000000000520000000000000960000000000000ef00000000000004b0000000000000fd0000000000000470000000000000eb0000000000000ac0000000000001530000000000001550000000000000420000000000000b400000000000008d0000000000001100000000000000d00000000000000d30000000000000780000000000001440000000000000be00000000000003e00000000000008300000000000018a0000000000000c800000000000016700000000000017400000000000001b00000000000012900000000000004d0000000000000a80000000000000c200000000000009500000000000017300000000000009c00000000000017500000000000018400000000000008b0000000000000440000000000000c60000000000000f800000000000010100000000000003400000000000009700000000000009d0000000000000990000000000000e00000000000000cf0000000000001630000000000000f30000000000000440000000000000e400000000000007a00000000000001a0000000000000610000000000001740000000000000ad00000000000003a0000000000000ac00000000000009b00000000000003700000000000013700000000000011b0000000000000b3)])
  ]⟩

private def e_195 : A115257H3.CertEntry :=
  ⟨195, 131, 22, 30, 52, [
    (195, 0x10000000000004000000000002400000000000070000000000035000000000006400000000000310000000000015000000000006b000000000006300000000000140000000000009000000000002200000000000410000000000022000000000004a00000000000640000000000040000000000000400000000000240000000000037000000000003400000000000350000000000037000000000004b000000000005e0000000000054000000000003a000000000003100000000000050000000000059000000000000c0000000000035000000000003e000000000001b000000000002b000000000000c000000000001c00000000000070000000000019000000000002600000000000370000000000014000000000003f00000000000790000000000003000000000002b000000000000f00000000000010000000000007000000000003a00000000000310000000000027000000000003d000000000000b000000000001c00000000000210000000000030000000000007900000000000090000000000065000000000002b00000000000030000000000001000000000002b00000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000010000000000000d000000000001c0000000000051000000000000700000000000410000000000054000000000002300000000000030000000000050000000000002400000000000050000000000081000000000000500000000000220000000000007000000000007d0000000000010000000000000d0000000000059000000000004d0000000000051000000000005900000000000260000000000072000000000004a000000000006500000000000410000000000014000000000005e000000000003000000000000510000000000075000000000006c000000000002900000000000300000000000070000000000001c00000000000640000000000015000000000005900000000000500000000000079000000000005b000000000000c0000000000029000000000003c0000000000004000000000001c0000000000065000000000004100000000000190000000000071000000000002c00000000000700000000000001000000000003d000000000005b0000000000024000000000000b0000000000029000000000000c00000000000040000000000029, 0xa000000000004e0000000000050000000000002f000000000002e00000000000220000000000042000000000003600000000000130000000000010000000000007f000000000005500000000000420000000000010000000000002a000000000002c00000000000470000000000026000000000004f00000000000290000000000074000000000000000000000000330000000000046000000000002b000000000005400000000000630000000000009000000000002a000000000006b00000000000420000000000012000000000000a00000000000260000000000055000000000000a000000000007a0000000000040000000000006e000000000003800000000000070000000000007000000000006d0000000000080000000000005f0000000000040000000000005e000000000001b000000000003900000000000190000000000021000000000003e00000000000590000000000058000000000005b00000000000300000000000056000000000003f000000000007a000000000007600000000000500000000000059000000000001d000000000006900000000000440000000000078000000000002900000000000710000000000030000000000003c000000000001b000000000000b00000000000110000000000041000000000001c000000000005e0000000000071000000000001b0000000000075000000000004c000000000005b000000000003a0000000000004000000000004700000000000250000000000009000000000003e000000000001d000000000005400000000000190000000000012000000000006a0000000000009000000000005300000000000020000000000045000000000007a000000000002200000000000400000000000009000000000003d00000000000390000000000028000000000007a0000000000030000000000006e000000000001e0000000000004000000000000c000000000003b000000000007600000000000140000000000047000000000003a000000000003c0000000000033000000000005900000000000220000000000012000000000003e00000000000630000000000021000000000005f000000000003c0000000000080000000000001a00000000000120000000000000000000000003d000000000002f00000000000750000000000006000000000002d000000000007f000000000005d0000000000037000000000007e0000000000004000000000007b00000000000140000000000056000000000004a000000000006400000000000540000000000016000000000001d000000000006900000000000660000000000063000000000007b00000000000060000000000012000000000004100000000000490000000000027000000000000c000000000006900000000000390000000000075000000000004d00000000000440000000000053000000000004f0000000000038000000000000b0000000000071000000000007a000000000005a0000000000070000000000004b0000000000077000000000005d00000000000010000000000042000000000004e000000000001f000000000004e000000000004b000000000006d00000000000300000000000077000000000001a0000000000052000000000006f000000000000e0000000000050000000000002a00000000000600000000000038000000000004b00000000000590000000000056000000000006f000000000007f0000000000001, [(3, 0x1d000000000007200000000000750000000000079000000000004d0000000000017000000000004a000000000002b00000000000550000000000035000000000003b0000000000066000000000003a0000000000075000000000007c000000000006a0000000000060000000000000d000000000001c00000000000180000000000064000000000004f0000000000020000000000003e0000000000060000000000004c000000000002700000000000220000000000003000000000001b0000000000006000000000005a0000000000067000000000007a0000000000008000000000004b000000000001d0000000000064000000000003c0000000000033000000000003a0000000000042000000000007c0000000000022000000000001000000000000710000000000075000000000004c000000000000a000000000008000000000000710000000000004000000000008200000000000580000000000059000000000003900000000000720000000000063000000000001b0000000000011000000000005b000000000007800000000000270000000000007000000000003300000000000140000000000013000000000007b000000000001400000000000530000000000011000000000004e00000000000330000000000078000000000000c000000000004b000000000003600000000000820000000000005000000000002a00000000000350000000000069000000000006d00000000000420000000000082000000000000c0000000000013000000000003e000000000004c000000000003c0000000000003000000000001c0000000000069000000000007f00000000000030000000000077000000000004a000000000006d0000000000030000000000006c000000000000b00000000000670000000000040000000000007b000000000004c000000000007f0000000000010000000000000c000000000007f0000000000045000000000000f0000000000035000000000004200000000000690000000000076000000000008000000000000700000000000035000000000004b00000000000600000000000070000000000007b000000000006d00000000000660000000000052000000000005f00000000000340000000000036000000000000b000000000001c0000000000046000000000002400000000000370000000000013000000000005b000000000005b0000000000069000000000003d00000000000610000000000037000000000003100000000000260000000000046000000000004f000000000001800000000000040000000000016000000000007e0000000000043000000000002000000000000560000000000054000000000007c00000000000810000000000078000000000007c0000000000007000000000007a0000000000047000000000007b000000000001c00000000000780000000000071000000000006d000000000003e0000000000061000000000005c0000000000004000000000001b000000000003c000000000004b000000000007100000000000770000000000042000000000003d0000000000072000000000001700000000000790000000000006000000000003d000000000000000000000000450000000000047000000000007e0000000000002000000000005300000000000630000000000078000000000001c00000000000380000000000073000000000002a0000000000057000000000006e, 0x490000000000065000000000001c0000000000036000000000003a00000000000490000000000020000000000000b000000000007b000000000002f000000000005600000000000310000000000054000000000001c000000000005800000000000290000000000076000000000004b00000000000470000000000075000000000005e000000000001f000000000001b000000000002d000000000005a00000000000520000000000049000000000004400000000000810000000000033000000000005a00000000000740000000000035000000000007d000000000006d0000000000012000000000005a0000000000028000000000007b000000000001a000000000007000000000000460000000000069000000000005200000000000410000000000027000000000006c0000000000018000000000003f000000000006f000000000006800000000000490000000000004000000000004d0000000000056000000000007b000000000007600000000000040000000000072000000000006c000000000000d0000000000034000000000005000000000000280000000000045000000000006d00000000000220000000000065000000000000d000000000007200000000000310000000000017000000000007900000000000250000000000000000000000003e000000000001e0000000000009000000000007b00000000000000000000000082000000000003000000000000310000000000014000000000003800000000000110000000000058000000000001e000000000006a0000000000062000000000003800000000000770000000000002000000000003a0000000000025000000000001c0000000000035000000000001100000000000310000000000021000000000004200000000000010000000000049000000000003f000000000006000000000000610000000000076000000000002e000000000004a000000000001f000000000003700000000000810000000000076000000000006b00000000000220000000000054000000000007a0000000000029000000000006c000000000001f000000000000c00000000000320000000000050000000000002b000000000004100000000000630000000000060000000000000c000000000007d000000000006100000000000020000000000011000000000005a000000000005600000000000320000000000016000000000002300000000000270000000000078000000000002e000000000000000000000000000000000000067000000000005f000000000003c000000000000b000000000005c000000000000b00000000000800000000000053000000000000a000000000005f000000000004a000000000005a000000000000a0000000000002000000000003a000000000000a0000000000080000000000000b000000000007a000000000000d0000000000004000000000005c000000000006000000000000390000000000045000000000006600000000000180000000000073000000000004f00000000000700000000000009000000000003000000000000180000000000073000000000006e00000000000010000000000022000000000005b0000000000033000000000006300000000000040000000000033000000000005000000000000070000000000010000000000007300000000000700000000000014000000000005300000000000050000000000027000000000005b000000000001b), (5, 0x4000000000004f000000000001a0000000000013000000000001100000000000150000000000012000000000006d000000000002c0000000000022000000000004e000000000005100000000000260000000000063000000000006d00000000000140000000000064000000000002d000000000004f0000000000065000000000000a00000000000720000000000059000000000008000000000000060000000000077000000000007e000000000001c00000000000320000000000034000000000004000000000000520000000000055000000000001700000000000590000000000012000000000003800000000000670000000000075000000000000f0000000000053000000000003a000000000000d00000000000580000000000063000000000006f000000000006b000000000006b000000000002e0000000000081000000000007200000000000290000000000048000000000007a000000000004c000000000001f00000000000290000000000038000000000000b00000000000370000000000080000000000002a000000000004e0000000000014000000000007d0000000000010000000000002900000000000670000000000062000000000004d000000000001e0000000000005000000000005d000000000000c000000000001400000000000080000000000017000000000002d000000000001e00000000000470000000000068000000000004c000000000001d0000000000029000000000006d000000000000a0000000000034000000000007400000000000780000000000050000000000007700000000000630000000000065000000000006900000000000690000000000048000000000003a0000000000057000000000000a000000000007c00000000000440000000000051000000000001b000000000004a00000000000280000000000011000000000007300000000000180000000000076000000000007d000000000000e00000000000810000000000040000000000003d000000000000100000000000250000000000022000000000000a000000000006c0000000000047000000000001400000000000810000000000060000000000003d0000000000054000000000001d00000000000290000000000027000000000001c000000000005d000000000000e000000000006e0000000000045000000000003e00000000000790000000000024000000000002d0000000000028000000000003c000000000001e000000000003500000000000720000000000045000000000003500000000000250000000000045000000000007300000000000610000000000000000000000003a000000000007e0000000000074000000000007c000000000005d000000000002d000000000000c000000000001e0000000000025000000000006000000000000310000000000010000000000002e0000000000054000000000005a0000000000034000000000003600000000000180000000000012000000000003c0000000000079000000000004600000000000290000000000068000000000002400000000000810000000000011000000000005d00000000000160000000000009000000000005e00000000000620000000000034000000000006d000000000006100000000000710000000000021000000000005800000000000220000000000077000000000007b000000000006e0000000000076000000000004c0000000000058, 0x37000000000001d000000000000b00000000000610000000000082000000000004a00000000000410000000000029000000000002a000000000006b000000000003d000000000002f0000000000051000000000006a0000000000062000000000005000000000000340000000000037000000000007e000000000001b00000000000340000000000025000000000005f000000000007a000000000003f00000000000330000000000021000000000006100000000000450000000000042000000000002f000000000005b00000000000580000000000057000000000003f000000000006d0000000000064000000000004400000000000740000000000032000000000001300000000000560000000000026000000000005d000000000007d000000000000300000000000210000000000017000000000007f0000000000075000000000000c000000000005600000000000350000000000051000000000005e0000000000046000000000006f00000000000440000000000069000000000001f000000000005c000000000007d000000000003c000000000005f0000000000074000000000000b0000000000067000000000001e000000000005f00000000000000000000000073000000000001d000000000007a000000000004400000000000580000000000036000000000001c000000000003c000000000001b000000000005500000000000170000000000017000000000001300000000000050000000000063000000000004f000000000000300000000000430000000000012000000000002a000000000005700000000000410000000000061000000000004d0000000000064000000000002d0000000000016000000000005e000000000007a000000000006900000000000290000000000073000000000001d0000000000018000000000006f000000000003000000000000780000000000031000000000002a000000000003e000000000002c000000000003500000000000090000000000033000000000007d0000000000064000000000007500000000000550000000000025000000000001700000000000720000000000060000000000005a00000000000430000000000054000000000001e00000000000480000000000061000000000002d0000000000058000000000004400000000000150000000000050000000000003a0000000000031000000000005e000000000005c0000000000073000000000005700000000000210000000000013000000000003600000000000800000000000004000000000002f00000000000150000000000000000000000001600000000000250000000000040000000000003800000000000630000000000007000000000004700000000000020000000000067000000000003300000000000060000000000005000000000005000000000000190000000000001000000000002c000000000002600000000000660000000000017000000000007d000000000000d000000000002e000000000003500000000000580000000000035000000000003b000000000006d000000000006a000000000006500000000000480000000000054000000000006d00000000000720000000000016000000000002e000000000003100000000000170000000000032000000000003a00000000000090000000000023000000000007d000000000007f000000000003b000000000005a000000000003c000000000004f0000000000043), (13, 0x5100000000000040000000000033000000000004000000000000100000000000071000000000003e000000000001b0000000000076000000000004f0000000000035000000000002d000000000007b000000000007a000000000005c00000000000500000000000007000000000000f000000000006b0000000000014000000000000e00000000000300000000000051000000000007100000000000510000000000050000000000006100000000000570000000000053000000000002f00000000000520000000000013000000000001a000000000004b00000000000480000000000073000000000002c000000000007b000000000001400000000000520000000000000000000000004b000000000001a000000000004000000000000360000000000051000000000004d000000000001f00000000000090000000000053000000000002e000000000003800000000000280000000000040000000000002d0000000000003000000000001f000000000001c0000000000013000000000003f000000000002e00000000000430000000000043000000000007a0000000000079000000000005f0000000000014000000000003e00000000000340000000000045000000000002d0000000000016000000000004f0000000000070000000000001e000000000002d000000000003e000000000004e00000000000270000000000019000000000004c000000000005b00000000000750000000000006000000000002f0000000000021000000000002e000000000004e00000000000760000000000013000000000003a000000000007a000000000000f000000000002e000000000001700000000000390000000000016000000000008200000000000260000000000049000000000002d000000000000e000000000006d0000000000037000000000002400000000000450000000000076000000000002a000000000004f000000000007b000000000002a000000000000f000000000001f00000000000240000000000031000000000006d000000000007100000000000030000000000017000000000002100000000000780000000000003000000000007c000000000002b0000000000042000000000005a000000000002d00000000000230000000000003000000000004c0000000000068000000000003f0000000000059000000000005e0000000000019000000000007200000000000520000000000082000000000003a000000000002f0000000000008000000000005d000000000007d000000000000200000000000620000000000058000000000007d000000000006800000000000150000000000061000000000006e000000000002c000000000000a000000000001d00000000000620000000000045000000000006a000000000002000000000000580000000000073000000000003e00000000000550000000000000000000000004f0000000000047000000000003d000000000004a000000000003e0000000000037000000000000d000000000003400000000000190000000000045000000000004f00000000000050000000000023000000000003c0000000000012000000000007e000000000002d0000000000053000000000000d000000000005a000000000005300000000000450000000000045000000000005c00000000000610000000000050000000000004a000000000006e00000000000590000000000000000000000003e, 0x53000000000003600000000000020000000000066000000000006f000000000000a0000000000076000000000004400000000000140000000000022000000000004800000000000640000000000075000000000002d000000000005f000000000002c000000000004d000000000005d0000000000007000000000007e00000000000810000000000004000000000002e0000000000006000000000001a0000000000064000000000007d0000000000071000000000006f0000000000027000000000001300000000000650000000000075000000000000c00000000000560000000000000000000000000f000000000006c000000000006000000000000240000000000045000000000001f000000000002e000000000002d000000000003b0000000000014000000000002a000000000004f00000000000710000000000077000000000004100000000000080000000000041000000000004d0000000000070000000000005c0000000000005000000000000c000000000001a000000000002200000000000640000000000030000000000000f00000000000360000000000077000000000006c00000000000170000000000020000000000005e000000000007c000000000007c000000000003a00000000000520000000000080000000000000300000000000630000000000057000000000006d0000000000034000000000000b000000000003300000000000260000000000006000000000003e000000000007e000000000007a000000000004d00000000000040000000000007000000000001f000000000006f0000000000065000000000006b000000000005a0000000000012000000000005e000000000006b0000000000025000000000008000000000000300000000000031000000000004b000000000007e000000000001b000000000003d00000000000210000000000024000000000005d000000000004e00000000000370000000000070000000000005f00000000000420000000000020000000000002c000000000005d000000000003a000000000007c000000000006c000000000005c000000000004e0000000000036000000000002100000000000080000000000038000000000002b0000000000030000000000003d000000000006c000000000006b000000000002a000000000007d000000000001a0000000000021000000000007c000000000002500000000000380000000000060000000000003e000000000002600000000000010000000000081000000000003d0000000000068000000000002500000000000590000000000008000000000005e000000000005b000000000000600000000000820000000000012000000000005900000000000540000000000023000000000001700000000000820000000000052000000000002300000000000530000000000023000000000004b000000000000100000000000790000000000073000000000007d000000000005b00000000000330000000000023000000000006900000000000650000000000032000000000002c00000000000390000000000050000000000007f000000000000c000000000003d000000000002500000000000820000000000007000000000005e00000000000450000000000010000000000000c000000000001a000000000004e000000000001b0000000000066000000000003400000000000620000000000050000000000003a00000000000340000000000067)])
  ]⟩

private def e_197 : A115257H3.CertEntry :=
  ⟨197, 13, 15, 19, 36, [
    (4, 0x1000000003000000002000000009000000002, 0x200000000700000000a000000001, [(2, 0x1000000001000000005, 0x100000000b000000001000000009)]),
    (193, 0x100000000100000000500000000a00000000000000000a00000000100000000900000000b00000000b00000000500000000200000000600000000600000000a00000000500000000400000000200000000800000000800000000c00000000200000000c00000000500000000a00000000400000000000000000a00000000100000000400000000300000000900000000400000000000000000900000000a00000000900000000200000000b00000000200000000200000000000000000400000000800000000600000000500000000a00000000700000000600000000b00000000200000000800000000300000000900000000b00000000000000000900000000000000000b00000000300000000300000000300000000100000000a00000000000000000300000000c00000000600000000c00000000800000000500000000400000000c00000000c00000000b00000000900000000100000000c00000000300000000900000000a00000000200000000300000000800000000b00000000b00000000a00000000200000000900000000000000000900000000500000000100000000a00000000900000000c00000000a00000000100000000700000000600000000400000000200000000900000000c00000000b00000000100000000500000000300000000200000000600000000600000000b00000000100000000000000000400000000900000000200000000500000000900000000500000000900000000200000000400000000a00000000400000000600000000600000000500000000200000000900000000300000000a00000000900000000c00000000600000000000000000500000000b00000000a00000000700000000600000000c00000000c00000000200000000600000000200000000500000000100000000900000000000000000200000000200000000b00000000a00000000400000000800000000c00000000900000000c00000000400000000200000000300000000500000000500000000900000000300000000900000000600000000a00000000500000000000000000600000000900000000c00000000500000000200000000100000000200000000300000000000000000000000000800000000c00000000c00000000200000000600000000c00000000b00000000500000000c00000000000000000000000000c000000005, 0xb00000000c00000000500000000500000000100000000000000000b00000000a00000000c00000000700000000300000000100000000700000000100000000500000000200000000b00000000200000000a00000000400000000100000000800000000600000000000000000300000000600000000300000000600000000200000000a00000000c00000000200000000a00000000c00000000900000000c00000000200000000800000000400000000500000000000000000100000000700000000c00000000b00000000300000000200000000600000000800000000c00000000a00000000a00000000400000000600000000200000000b00000000600000000200000000600000000600000000300000000b00000000a00000000700000000700000000500000000000000000800000000600000000700000000a00000000200000000600000000100000000900000000000000000b00000000400000000500000000a00000000500000000b00000000800000000100000000c00000000100000000400000000100000000600000000700000000900000000200000000200000000500000000600000000600000000300000000600000000a00000000100000000800000000000000000800000000100000000000000000900000000c00000000500000000600000000800000000300000000000000000000000000400000000100000000a00000000900000000700000000c00000000900000000200000000900000000b00000000b00000000700000000900000000500000000200000000700000000b00000000300000000300000000500000000700000000500000000000000000000000000000000000800000000700000000a00000000700000000000000000500000000800000000900000000700000000900000000800000000200000000100000000400000000500000000300000000600000000600000000500000000600000000a00000000900000000900000000100000000c00000000800000000400000000600000000500000000a00000000300000000800000000700000000800000000300000000800000000800000000000000000200000000400000000800000000400000000100000000a00000000800000000b00000000b00000000300000000400000000500000000c00000000900000000c000000001, [(193, 0x300000000400000000c00000000b00000000500000000900000000500000000200000000000000000100000000c00000000c000000008, 0xa00000000600000000800000000500000000100000000200000000300000000700000000400000000500000000b00000000400000000700000000300000000000000000c00000000200000000200000000400000000900000000700000000500000000c00000000500000000700000000300000000b00000000500000000c00000000700000000100000000600000000100000000700000000200000000900000000c00000000900000000100000000500000000500000000900000000200000000300000000400000000900000000200000000000000000b00000000300000000600000000b00000000a00000000600000000a00000000700000000300000000600000000600000000800000000900000000500000000300000000c00000000600000000300000000600000000500000000400000000c00000000c00000000500000000200000000600000000600000000600000000400000000c00000000200000000500000000c00000000c00000000a00000000700000000400000000100000000200000000300000000900000000300000000800000000500000000100000000400000000000000000500000000c00000000900000000000000000300000000300000000a00000000300000000800000000300000000a00000000000000000800000000a00000000a00000000000000000000000000700000000200000000700000000800000000700000000400000000200000000400000000c00000000600000000100000000800000000000000000600000000000000000300000000100000000900000000600000000700000000100000000000000000600000000700000000400000000200000000300000000700000000b00000000400000000b00000000800000000000000000500000000000000000900000000600000000a00000000800000000600000000600000000c00000000900000000600000000000000000b00000000400000000200000000400000000800000000800000000300000000b00000000700000000200000000b00000000800000000c00000000700000000200000000300000000300000000c00000000c00000000a00000000100000000c00000000600000000500000000300000000400000000b00000000500000000700000000200000000300000000c000000004000000006000000009000000000)])
  ]⟩

private def e_199 : A115257H3.CertEntry :=
  ⟨199, 547, 26, 36, 64, [
    (2, 0x100000000000000ba0000000000000219, 0x1690000000000000001, [(2, 0x64, 0x320000000000000112)]),
    (4, 0x100000000000000ad000000000000012b00000000000000930000000000000219, 0x6d000000000000005c00000000000001760000000000000001, [(2, 0x1d900000000000000f2000000000000000b, 0x54000000000000008b00000000000001410000000000000094)]),
    (6, 0x100000000000001f9000000000000021f000000000000004c000000000000018700000000000001cd000000000000005f, 0x5c000000000000000000000000000001f7000000000000007f000000000000002a0000000000000001, [(2, 0x1d1000000000000020f000000000000017e0000000000000189000000000000015c, 0x1b9000000000000007d00000000000000080000000000000159000000000000019b0000000000000097), (3, 0x3d00000000000001b900000000000000030000000000000201000000000000015c, 0x1fb0000000000000063000000000000011a000000000000014600000000000001a5000000000000012d)]),
    (10, 0x100000000000000b800000000000001c1000000000000022100000000000001d800000000000001bb000000000000008d000000000000021d000000000000004600000000000001b10000000000000145, 0x1d500000000000000010000000000000156000000000000016900000000000000d200000000000000b2000000000000013f0000000000000028000000000000016b0000000000000001, [(2, 0x1cf00000000000001ab000000000000011200000000000001ed000000000000015b000000000000004600000000000000a200000000000001f200000000000000b9, 0x122000000000000018d000000000000015d000000000000005f000000000000008b00000000000000fd0000000000000221000000000000005d00000000000000e10000000000000192), (5, 0xcd000000000000017d0000000000000116000000000000008200000000000001cd000000000000010e000000000000021f00000000000000680000000000000194, 0x1650000000000000128000000000000000200000000000000650000000000000100000000000000012100000000000001da000000000000013100000000000000820000000000000039)]),
    (34, 0x1000000000000004600000000000001c600000000000001a8000000000000005c00000000000000e50000000000000135000000000000012600000000000000fc000000000000011d000000000000014b00000000000001e900000000000001a7000000000000002400000000000001630000000000000022000000000000003800000000000000e8000000000000008e0000000000000191000000000000008f000000000000009c000000000000010e000000000000012a000000000000005f000000000000019f00000000000001a500000000000001de000000000000004500000000000000ae00000000000000b200000000000000370000000000000040000000000000021d000000000000016e, 0x1f00000000000001ce00000000000001e1000000000000008600000000000000d8000000000000009f00000000000001de00000000000001ae00000000000001c500000000000001ea00000000000000c8000000000000011a000000000000021f00000000000001520000000000000209000000000000000800000000000001a8000000000000004f000000000000008d000000000000014b0000000000000021000000000000009300000000000001e5000000000000020200000000000000f5000000000000020300000000000001ee00000000000001fb000000000000006e00000000000000da00000000000000c8000000000000004600000000000001dd0000000000000001, [(2, 0x5e000000000000004f00000000000000d000000000000001c7000000000000006a000000000000013700000000000000f800000000000001e3000000000000017a000000000000022100000000000001eb000000000000011d000000000000008300000000000001f500000000000000ce000000000000020e00000000000001c700000000000000b7000000000000010b00000000000000380000000000000062000000000000008d000000000000016b00000000000001b9000000000000015e00000000000001d40000000000000182000000000000008e00000000000000de0000000000000129000000000000002500000000000001a6000000000000004a, 0x179000000000000018d00000000000001430000000000000062000000000000021800000000000000d6000000000000007e000000000000018f000000000000006a000000000000019f000000000000021a0000000000000008000000000000002d0000000000000029000000000000021000000000000001fb0000000000000066000000000000018b0000000000000104000000000000018d0000000000000001000000000000010d000000000000019b00000000000001d0000000000000009100000000000000ed0000000000000142000000000000006000000000000000ae0000000000000220000000000000016f000000000000012e000000000000021f0000000000000074), (17, 0x1de0000000000000146000000000000008c0000000000000181000000000000013700000000000000a400000000000001920000000000000040000000000000012e000000000000011a000000000000007c00000000000001cd000000000000009b000000000000001f00000000000001420000000000000067000000000000018c00000000000001e60000000000000003000000000000010c00000000000001d2000000000000014e000000000000020c000000000000014600000000000001400000000000000109000000000000000d0000000000000105000000000000006f00000000000001120000000000000067000000000000012700000000000000c5, 0x3000000000000008000000000000001ef000000000000000c00000000000001bf00000000000000930000000000000168000000000000013e00000000000000a5000000000000020d00000000000001b3000000000000005b000000000000011e0000000000000144000000000000019e000000000000017f000000000000009600000000000001400000000000000071000000000000013200000000000000d200000000000001a1000000000000008400000000000002050000000000000192000000000000005a00000000000001ce000000000000004100000000000001c60000000000000210000000000000009d000000000000018d00000000000000d40000000000000216)]),
    (143, 0x1000000000000020f00000000000001a200000000000000a50000000000000063000000000000004300000000000001d700000000000000620000000000000150000000000000010100000000000001e30000000000000013000000000000014d000000000000004b000000000000008a00000000000000620000000000000054000000000000013a00000000000001f1000000000000007e000000000000012200000000000001ce0000000000000182000000000000020500000000000000a6000000000000014100000000000000ff0000000000000190000000000000002b000000000000011300000000000002140000000000000023000000000000005f0000000000000153000000000000014a0000000000000135000000000000010300000000000000940000000000000149000000000000012d00000000000001480000000000000035000000000000008000000000000001ba000000000000017a00000000000001b80000000000000007000000000000007500000000000000350000000000000145000000000000017d0000000000000062000000000000003600000000000001a600000000000001670000000000000095000000000000009d00000000000000e6000000000000004c000000000000020f000000000000005f00000000000000ca00000000000000f3000000000000019e00000000000000d70000000000000066000000000000019000000000000000f300000000000000ec0000000000000216000000000000014b0000000000000086000000000000000600000000000000a4000000000000011d00000000000000cd000000000000002c00000000000001af000000000000002f00000000000000a6000000000000015c0000000000000081000000000000007d000000000000019100000000000000b90000000000000108000000000000011d000000000000016b0000000000000125000000000000012700000000000000420000000000000114000000000000001100000000000000f40000000000000095000000000000016d0000000000000042000000000000019d00000000000001a00000000000000038000000000000001c00000000000000a5000000000000004e000000000000021b00000000000001b000000000000001140000000000000134000000000000005e0000000000000212000000000000003100000000000001010000000000000053000000000000008a00000000000001cc000000000000017c00000000000000f50000000000000020000000000000009000000000000000f500000000000001c900000000000000590000000000000021000000000000006d00000000000000b6000000000000008f00000000000001030000000000000126000000000000018a00000000000000b900000000000001b6000000000000002c00000000000000a70000000000000014000000000000009d00000000000001e000000000000001c4000000000000004700000000000001e5000000000000015100000000000000d500000000000000fb00000000000000d6000000000000013c0000000000000111, 0x12b00000000000000e800000000000001a700000000000000aa00000000000000ba0000000000000120000000000000012a000000000000008100000000000000c300000000000001fb000000000000001d00000000000000dd00000000000001a700000000000000f4000000000000018a00000000000000ce00000000000000dc000000000000020e00000000000001f800000000000001bb00000000000001b900000000000001bd000000000000004b0000000000000206000000000000000400000000000001dc00000000000000ed000000000000008e000000000000017b00000000000001be000000000000012f0000000000000210000000000000017400000000000001ae00000000000000b70000000000000084000000000000011200000000000001a8000000000000016c000000000000012d000000000000009100000000000000b500000000000000c9000000000000006e000000000000007500000000000001f2000000000000020100000000000000a0000000000000013200000000000000df000000000000017d000000000000012400000000000001130000000000000138000000000000019d00000000000001fd000000000000022000000000000000d200000000000001e900000000000000c900000000000000b8000000000000006e000000000000011e00000000000000010000000000000098000000000000019a00000000000001bf000000000000020a00000000000001a3000000000000006b000000000000001000000000000001d600000000000000ff00000000000001e300000000000001910000000000000081000000000000016a000000000000003f00000000000000fc000000000000011f00000000000000b900000000000001d10000000000000211000000000000002c0000000000000165000000000000015a00000000000000d900000000000001c20000000000000057000000000000004d000000000000000c0000000000000019000000000000015000000000000000b2000000000000011a00000000000001cf00000000000000ca000000000000018900000000000000d70000000000000124000000000000012600000000000000ac000000000000003b00000000000001290000000000000000000000000000016a00000000000001d3000000000000006c00000000000000bc00000000000000a600000000000001a300000000000001910000000000000104000000000000015300000000000001c700000000000000b3000000000000008e0000000000000213000000000000000200000000000000a100000000000001ca000000000000006f000000000000007800000000000000c100000000000001800000000000000150000000000000021200000000000001e600000000000000fb00000000000001c300000000000001000000000000000042000000000000009a000000000000015f000000000000019e000000000000006a00000000000000a000000000000001e50000000000000173000000000000019e000000000000021100000000000000140000000000000001, [(11, 0x11100000000000001cc000000000000000f0000000000000018000000000000014700000000000000dd000000000000017c00000000000000b100000000000000fb0000000000000192000000000000013f000000000000011c000000000000012c00000000000000e6000000000000013d00000000000001ae0000000000000091000000000000011400000000000001d3000000000000020900000000000001060000000000000193000000000000011f00000000000000c500000000000001ea0000000000000132000000000000008d0000000000000209000000000000017500000000000001c300000000000001a4000000000000005f00000000000000f50000000000000056000000000000014600000000000000ec000000000000009a000000000000021400000000000001be00000000000000de00000000000001bd000000000000018500000000000001910000000000000138000000000000014500000000000001c800000000000001d700000000000001cb000000000000012d00000000000001740000000000000186000000000000001a00000000000000c000000000000001a1000000000000018d00000000000000840000000000000168000000000000009a000000000000013d000000000000006500000000000001de000000000000014d00000000000001ad0000000000000165000000000000005a00000000000000850000000000000119000000000000021b00000000000000a000000000000001be00000000000001b400000000000000e4000000000000020c000000000000002a000000000000007400000000000000e0000000000000010c00000000000001e8000000000000006400000000000000d1000000000000022100000000000001560000000000000175000000000000011f000000000000014300000000000001d2000000000000016800000000000000e40000000000000167000000000000006c0000000000000206000000000000015100000000000000bc0000000000000214000000000000019100000000000000c300000000000001d400000000000000ac00000000000000e3000000000000015100000000000000ad00000000000000a200000000000000010000000000000166000000000000005300000000000001630000000000000140000000000000009d000000000000000a00000000000000cc000000000000014a00000000000000f9000000000000022000000000000001f2000000000000002a0000000000000201000000000000002e00000000000001e4000000000000020f00000000000000dd000000000000002e000000000000016a0000000000000153000000000000020300000000000001c5000000000000015f00000000000001710000000000000057000000000000004400000000000000a7000000000000020500000000000000f20000000000000083000000000000019c000000000000017000000000000001810000000000000221000000000000014e0000000000000096000000000000014700000000000001ef000000000000014a, 0x8500000000000001c9000000000000007300000000000001c300000000000000e4000000000000004b000000000000007f0000000000000041000000000000005800000000000000be00000000000000940000000000000182000000000000021100000000000000b30000000000000113000000000000007f000000000000002f00000000000001aa00000000000000720000000000000174000000000000000b0000000000000181000000000000004c0000000000000119000000000000000d00000000000001be000000000000006700000000000001e8000000000000000400000000000000aa000000000000020a000000000000018700000000000001b9000000000000021e000000000000016400000000000000b400000000000000eb00000000000001e800000000000001e60000000000000170000000000000009b0000000000000078000000000000010c000000000000014c000000000000004700000000000001a600000000000000d100000000000001a80000000000000141000000000000004500000000000001bd00000000000001b700000000000000d600000000000000930000000000000127000000000000009400000000000001ca000000000000004d00000000000000f5000000000000017c000000000000005f00000000000000c800000000000001df0000000000000171000000000000016700000000000000290000000000000063000000000000008500000000000000fc000000000000000100000000000000240000000000000067000000000000011500000000000000350000000000000099000000000000017b00000000000001fa0000000000000200000000000000012300000000000001c300000000000000b60000000000000067000000000000003f000000000000015100000000000001d8000000000000017300000000000000320000000000000211000000000000019b00000000000000f000000000000000d700000000000000f8000000000000006100000000000000cc00000000000000e900000000000001a300000000000000430000000000000030000000000000013800000000000000ca00000000000000be000000000000001c0000000000000047000000000000019900000000000000fa00000000000000c70000000000000030000000000000020800000000000000bb000000000000003f000000000000016800000000000000e0000000000000008200000000000001a800000000000001be00000000000001da0000000000000096000000000000016f0000000000000191000000000000021900000000000000e2000000000000000900000000000001560000000000000164000000000000019b00000000000000f10000000000000159000000000000003900000000000001130000000000000108000000000000018600000000000000a00000000000000034000000000000009600000000000000a600000000000000e800000000000001d20000000000000011000000000000014a000000000000000a000000000000013b00000000000000f30000000000000166), (13, 0x214000000000000008d00000000000000ee000000000000022200000000000000a70000000000000034000000000000000f00000000000001f500000000000000dd00000000000000d800000000000001ce0000000000000158000000000000006f0000000000000054000000000000017d000000000000007700000000000000980000000000000140000000000000014d0000000000000069000000000000003300000000000001d000000000000001f100000000000000ad000000000000005d00000000000001ea000000000000001b000000000000019f00000000000000a6000000000000009200000000000001cd000000000000005800000000000000a000000000000001ad000000000000002a0000000000000004000000000000017800000000000000040000000000000128000000000000003e0000000000000182000000000000004e00000000000000b1000000000000013e00000000000001330000000000000056000000000000004f000000000000009d00000000000001fb000000000000009a00000000000000a9000000000000016900000000000000c40000000000000095000000000000019400000000000001fd00000000000000eb0000000000000171000000000000012b000000000000004500000000000000f400000000000001d80000000000000091000000000000011c000000000000012d00000000000000b30000000000000131000000000000018700000000000000cd000000000000016e000000000000008600000000000000b500000000000000df000000000000015b0000000000000216000000000000015d00000000000000450000000000000126000000000000009d00000000000000a400000000000000a3000000000000001e000000000000017500000000000002180000000000000204000000000000003000000000000001ba00000000000001df0000000000000053000000000000005600000000000000d5000000000000017000000000000001cc00000000000000690000000000000195000000000000011e000000000000009d0000000000000200000000000000003200000000000001bb000000000000016e000000000000011c000000000000003300000000000000d50000000000000048000000000000013e0000000000000057000000000000009900000000000000d600000000000002210000000000000078000000000000003e000000000000007e0000000000000170000000000000007100000000000000fa000000000000003a000000000000016500000000000000660000000000000099000000000000001700000000000000470000000000000008000000000000012c00000000000000bb00000000000000340000000000000126000000000000006d000000000000010a000000000000000700000000000002080000000000000128000000000000011e000000000000013e000000000000013500000000000000bb00000000000001f800000000000001a600000000000001f60000000000000033000000000000019300000000000001ef, 0x1440000000000000170000000000000000e00000000000002170000000000000110000000000000003300000000000000360000000000000132000000000000006400000000000000c9000000000000006e00000000000000c000000000000000d7000000000000000b00000000000001a9000000000000009f000000000000004d00000000000001050000000000000072000000000000016200000000000000a400000000000001a7000000000000006b000000000000011c0000000000000123000000000000017c00000000000001db000000000000017d0000000000000080000000000000011000000000000000ef0000000000000164000000000000006d000000000000004f000000000000007f000000000000016200000000000001b000000000000001f8000000000000001c000000000000009e00000000000001f000000000000001c300000000000001ae00000000000001b600000000000001750000000000000098000000000000021200000000000001f900000000000000cb000000000000001b00000000000001a100000000000000e8000000000000004600000000000001830000000000000135000000000000011c000000000000001a000000000000019e0000000000000068000000000000009a000000000000014b000000000000016c00000000000000a800000000000001e2000000000000012900000000000000a40000000000000204000000000000011400000000000001600000000000000114000000000000004c00000000000001c0000000000000020900000000000001b300000000000001c900000000000001a2000000000000013700000000000001ad000000000000006600000000000000eb00000000000001f3000000000000022000000000000001a30000000000000008000000000000007800000000000001a0000000000000021b00000000000001a700000000000000670000000000000016000000000000003f000000000000011500000000000001ca00000000000000d2000000000000018b000000000000012700000000000001b2000000000000017c000000000000006a000000000000015400000000000001f500000000000000a500000000000000c400000000000001d300000000000000ae000000000000014200000000000000890000000000000188000000000000013c000000000000019200000000000001810000000000000146000000000000017a000000000000012000000000000000d800000000000001dd000000000000009c0000000000000020000000000000005a00000000000000020000000000000084000000000000013b00000000000001e2000000000000018c00000000000001bc0000000000000119000000000000013f000000000000022100000000000001f300000000000000e3000000000000014b000000000000017900000000000000c7000000000000009a00000000000001dc00000000000000f8000000000000006700000000000000a800000000000000a300000000000000ac00000000000000d700000000000001e400000000000001c2)])
  ]⟩

private def e_201 : A115257H3.CertEntry :=
  ⟨201, 173, 23, 31, 56, [
    (201, 0x1000000000000040000000000002400000000000036000000000000380000000000000d000000000000150000000000005c0000000000007e00000000000031000000000000400000000000002600000000000031000000000000a900000000000039000000000000790000000000005f000000000000060000000000008e0000000000007c00000000000049000000000000060000000000007e000000000000a30000000000001600000000000019000000000000310000000000007700000000000033000000000000960000000000000e0000000000006d000000000000590000000000009600000000000033000000000000330000000000001700000000000018000000000000040000000000003800000000000074000000000000a9000000000000600000000000009d0000000000000a0000000000007c000000000000820000000000000d00000000000028000000000000190000000000008800000000000094000000000000010000000000007a000000000000a30000000000008e00000000000006000000000000790000000000008a00000000000054000000000000710000000000002100000000000010000000000000a700000000000074000000000000600000000000004000000000000054000000000000a00000000000002f0000000000009500000000000038000000000000870000000000006a0000000000005a0000000000004d000000000000380000000000004d000000000000ac00000000000029000000000000220000000000009d0000000000000f000000000000900000000000000a000000000000490000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000010000000000000900000000000002b000000000000330000000000003400000000000054000000000000160000000000009e000000000000170000000000005300000000000098000000000000170000000000009d000000000000370000000000008a0000000000002200000000000018000000000000310000000000009600000000000077000000000000180000000000009e00000000000085000000000000580000000000006400000000000017000000000000820000000000001f, 0x1e0000000000002f0000000000004a000000000000a5000000000000750000000000004a000000000000010000000000003c0000000000009e000000000000a20000000000006f0000000000004a000000000000740000000000008c000000000000a3000000000000750000000000009600000000000043000000000000010000000000007c0000000000004a0000000000002a0000000000007f00000000000004000000000000890000000000005c0000000000007d0000000000005f0000000000002300000000000027000000000000a5000000000000390000000000007b0000000000005600000000000042000000000000830000000000001b000000000000570000000000002c000000000000960000000000000100000000000041000000000000790000000000007e00000000000024000000000000020000000000003c0000000000002c0000000000009a000000000000a2000000000000000000000000000c0000000000006e000000000000320000000000006c00000000000048000000000000a7000000000000730000000000000700000000000012000000000000860000000000009300000000000087000000000000a1000000000000a70000000000000800000000000048000000000000250000000000009c00000000000079000000000000660000000000007b000000000000430000000000004e0000000000007a00000000000025000000000000240000000000000a000000000000a40000000000006f00000000000035000000000000660000000000002c0000000000003e0000000000005f000000000000a60000000000007c0000000000004f000000000000250000000000007b000000000000370000000000009a000000000000a7000000000000330000000000002c0000000000005c00000000000061000000000000170000000000001c0000000000002900000000000079000000000000740000000000000d000000000000a40000000000000e00000000000037000000000000420000000000004a0000000000003c000000000000460000000000009600000000000085000000000000a80000000000009d000000000000720000000000003600000000000099000000000000a30000000000007c00000000000009000000000000520000000000004f0000000000004000000000000066000000000000240000000000002b000000000000500000000000006f0000000000004f0000000000001b000000000000ac000000000000500000000000009d000000000000290000000000000c0000000000009300000000000010000000000000640000000000002d0000000000003900000000000079000000000000270000000000000d000000000000560000000000005100000000000076000000000000a200000000000063000000000000460000000000003b00000000000068000000000000a1000000000000390000000000009a0000000000007a000000000000910000000000002100000000000018000000000000670000000000008000000000000030000000000000a30000000000001a00000000000068000000000000190000000000002a00000000000019000000000000700000000000002e0000000000004a00000000000047000000000000640000000000002f0000000000005e0000000000007600000000000064000000000000320000000000004a000000000000400000000000000400000000000000000000000000610000000000006f0000000000003f00000000000049000000000000730000000000006d00000000000049000000000000690000000000006800000000000025000000000000a0000000000000570000000000009600000000000015000000000000500000000000001b000000000000aa00000000000099000000000000a900000000000001, [(3, 0x75000000000000490000000000005c0000000000009f000000000000a8000000000000870000000000002a0000000000008400000000000076000000000000560000000000005300000000000045000000000000510000000000003f0000000000006700000000000001000000000000470000000000002500000000000094000000000000030000000000004a000000000000650000000000005b0000000000004b000000000000110000000000001d000000000000890000000000004d00000000000014000000000000a2000000000000a10000000000006a0000000000007c000000000000010000000000000e0000000000006400000000000070000000000000a300000000000063000000000000460000000000002c00000000000001000000000000530000000000002100000000000081000000000000aa0000000000005d000000000000920000000000009a0000000000004100000000000009000000000000890000000000005700000000000008000000000000850000000000004400000000000061000000000000890000000000008200000000000009000000000000740000000000002e0000000000008e0000000000005a0000000000007a00000000000014000000000000070000000000001c0000000000007c0000000000005900000000000009000000000000a90000000000003b000000000000ab0000000000001d0000000000006d000000000000320000000000008a00000000000062000000000000050000000000005a0000000000000b000000000000730000000000002b000000000000ac0000000000002800000000000003000000000000970000000000002100000000000007000000000000620000000000004b00000000000041000000000000610000000000000f00000000000015000000000000a300000000000087000000000000730000000000005d00000000000052000000000000300000000000009f0000000000005300000000000036000000000000a40000000000002a000000000000140000000000005f0000000000005a0000000000004e0000000000009d0000000000001f0000000000002c0000000000002f0000000000008a0000000000006c0000000000001700000000000081000000000000410000000000007e0000000000005a000000000000a30000000000002e000000000000510000000000000a000000000000820000000000004a000000000000aa00000000000008000000000000080000000000000b0000000000009c000000000000960000000000004e0000000000001b00000000000032000000000000150000000000008d000000000000150000000000008d000000000000410000000000009d0000000000002f0000000000000e000000000000420000000000001b0000000000008f00000000000038000000000000230000000000002f0000000000005a0000000000005c0000000000004f0000000000005a0000000000007e00000000000026000000000000ac0000000000009d000000000000ac000000000000850000000000000c00000000000029000000000000710000000000004300000000000051000000000000650000000000006c000000000000470000000000009a0000000000004600000000000090000000000000840000000000008400000000000062000000000000a30000000000000f00000000000013000000000000310000000000001f0000000000009e0000000000003c0000000000003e0000000000008a0000000000007300000000000087000000000000960000000000005d000000000000ab000000000000760000000000006100000000000005000000000000220000000000000e0000000000009e00000000000020000000000000a70000000000007c000000000000760000000000002c, 0x100000000000003a000000000000180000000000004d0000000000002e0000000000004b0000000000006c00000000000027000000000000080000000000001b000000000000870000000000007200000000000060000000000000610000000000003d0000000000003500000000000046000000000000040000000000002a0000000000004c0000000000001000000000000057000000000000850000000000001a00000000000060000000000000210000000000001c00000000000018000000000000550000000000003500000000000050000000000000000000000000009a0000000000007b000000000000390000000000008e0000000000007700000000000000000000000000800000000000007c000000000000950000000000001d00000000000005000000000000040000000000001400000000000048000000000000160000000000000a0000000000001a000000000000470000000000004e00000000000001000000000000110000000000005a0000000000007a0000000000007c000000000000820000000000001c000000000000a40000000000000400000000000097000000000000370000000000008900000000000087000000000000910000000000000600000000000009000000000000750000000000003b0000000000005e0000000000005c000000000000830000000000005c0000000000005b0000000000002d0000000000001500000000000085000000000000550000000000005e0000000000004400000000000018000000000000210000000000001c000000000000a8000000000000140000000000000100000000000007000000000000430000000000006900000000000064000000000000310000000000005b00000000000035000000000000a1000000000000220000000000005f0000000000006e000000000000970000000000009e0000000000003c000000000000410000000000004f00000000000062000000000000530000000000002c000000000000aa000000000000220000000000009900000000000095000000000000210000000000004d0000000000002e00000000000096000000000000500000000000008300000000000007000000000000450000000000004b000000000000880000000000005e000000000000760000000000000c0000000000001e0000000000000e0000000000007d0000000000004700000000000031000000000000540000000000002b000000000000030000000000008f0000000000007c000000000000210000000000002d0000000000000b0000000000004a00000000000087000000000000a4000000000000230000000000007e00000000000065000000000000890000000000001e0000000000003b0000000000008e0000000000006300000000000009000000000000650000000000005000000000000059000000000000460000000000000d0000000000008200000000000038000000000000340000000000007b0000000000002200000000000022000000000000420000000000001f00000000000020000000000000850000000000003d0000000000001c0000000000002800000000000050000000000000980000000000003500000000000057000000000000440000000000009d000000000000600000000000004d000000000000710000000000003d0000000000003e00000000000093000000000000ac00000000000005000000000000290000000000005e0000000000000a00000000000018000000000000a50000000000000200000000000036000000000000ac000000000000640000000000007a000000000000850000000000005b000000000000a1000000000000610000000000004c0000000000009e00000000000061000000000000780000000000000b000000000000a20000000000000600000000000046), (67, 0x9b0000000000005d00000000000087000000000000410000000000007f000000000000000000000000006b0000000000006b0000000000007c0000000000002d000000000000170000000000006200000000000020000000000000160000000000005200000000000036000000000000270000000000003b00000000000048000000000000a5000000000000930000000000006d0000000000006400000000000031000000000000140000000000009200000000000094000000000000700000000000001e00000000000084000000000000140000000000008f0000000000007d0000000000004f000000000000300000000000009e000000000000a40000000000002f0000000000006800000000000020000000000000700000000000004b00000000000092000000000000740000000000005c00000000000034000000000000140000000000007c0000000000000d000000000000910000000000000d0000000000006700000000000073000000000000870000000000009600000000000001000000000000110000000000009b000000000000300000000000007d000000000000a8000000000000a20000000000002200000000000005000000000000070000000000003d0000000000001c000000000000060000000000002d000000000000640000000000007500000000000052000000000000890000000000005d00000000000005000000000000510000000000000a000000000000840000000000009a0000000000008500000000000076000000000000080000000000008c000000000000670000000000001d00000000000009000000000000820000000000001800000000000052000000000000a30000000000001c000000000000ac000000000000040000000000009e0000000000006700000000000006000000000000730000000000008200000000000038000000000000530000000000009a0000000000008d00000000000040000000000000a60000000000000b00000000000016000000000000940000000000000c00000000000087000000000000800000000000000a0000000000006600000000000073000000000000670000000000003500000000000005000000000000480000000000008f00000000000051000000000000850000000000003600000000000028000000000000360000000000004c000000000000760000000000003f00000000000032000000000000a3000000000000190000000000007a000000000000250000000000001a00000000000045000000000000300000000000000b00000000000027000000000000420000000000005b0000000000005d0000000000001c00000000000036000000000000650000000000008500000000000033000000000000700000000000000e000000000000320000000000002f0000000000003600000000000054000000000000430000000000006f0000000000004d0000000000007d000000000000350000000000009e0000000000007d000000000000340000000000000100000000000087000000000000110000000000000b00000000000080000000000000700000000000006c0000000000004f0000000000000d0000000000005a0000000000001c000000000000160000000000000b000000000000960000000000004a000000000000940000000000006f000000000000aa0000000000006f00000000000006000000000000110000000000005b0000000000002a0000000000006200000000000089000000000000200000000000007d0000000000009b000000000000070000000000001a0000000000000900000000000079000000000000020000000000008a000000000000830000000000008c000000000000490000000000002c0000000000001700000000000008000000000000480000000000007d, 0x1b00000000000038000000000000640000000000006800000000000089000000000000320000000000005e0000000000008a00000000000031000000000000490000000000000e000000000000a7000000000000740000000000001b00000000000023000000000000a8000000000000960000000000003f00000000000033000000000000a90000000000005c0000000000005c000000000000690000000000006b0000000000009800000000000018000000000000a400000000000014000000000000540000000000008100000000000035000000000000160000000000001c0000000000001700000000000006000000000000230000000000002c000000000000800000000000002b0000000000008e0000000000004400000000000009000000000000760000000000003e00000000000093000000000000310000000000002b00000000000049000000000000a1000000000000280000000000004c000000000000a4000000000000590000000000003c000000000000230000000000001300000000000035000000000000a20000000000002c00000000000080000000000000a30000000000002300000000000087000000000000aa0000000000005100000000000092000000000000a00000000000008f000000000000a10000000000001e00000000000088000000000000700000000000000d0000000000003a00000000000066000000000000a6000000000000030000000000000d0000000000001b000000000000470000000000005f000000000000520000000000003a0000000000008c00000000000068000000000000720000000000002100000000000047000000000000a60000000000001a000000000000210000000000001b000000000000720000000000001a0000000000008e000000000000a70000000000003c000000000000a10000000000009e0000000000000b0000000000009a0000000000008100000000000011000000000000300000000000002b0000000000000f000000000000a900000000000012000000000000510000000000000c0000000000006d000000000000510000000000009a000000000000390000000000005500000000000069000000000000440000000000004b000000000000580000000000002c000000000000350000000000001b0000000000005f0000000000003a000000000000540000000000001800000000000094000000000000600000000000005e00000000000069000000000000800000000000003f00000000000002000000000000040000000000003b000000000000450000000000008f00000000000020000000000000ac0000000000008f000000000000a40000000000003f0000000000006e00000000000045000000000000a5000000000000020000000000000000000000000009000000000000060000000000006e0000000000007f000000000000a9000000000000020000000000000d000000000000850000000000001300000000000081000000000000940000000000009e0000000000008a0000000000004d000000000000930000000000000c0000000000006500000000000056000000000000970000000000001f000000000000910000000000000f0000000000000600000000000033000000000000430000000000002f000000000000710000000000009a000000000000890000000000008800000000000054000000000000180000000000004100000000000025000000000000730000000000002e0000000000004b000000000000140000000000000900000000000040000000000000230000000000000c0000000000003a0000000000007b0000000000008d0000000000009d000000000000040000000000002900000000000023000000000000540000000000004a000000000000820000000000007800000000000084)])
  ]⟩

private def e_203 : A115257H3.CertEntry :=
  ⟨203, 191, 23, 31, 56, [
    (2, 0x1000000000000800000000000002b, 0x3f00000000000001, [(2, 0x32, 0x1900000000000048)]),
    (4, 0x100000000000012000000000000380000000000003400000000000095, 0x8f0000000000004d000000000000ad00000000000001, [(2, 0x4e0000000000004600000000000045, 0x59000000000000020000000000002200000000000065)]),
    (14, 0x10000000000006f00000000000051000000000000690000000000006100000000000084000000000000a5000000000000670000000000006c000000000000540000000000008500000000000055000000000000af0000000000007600000000000020, 0xb0000000000000a7000000000000a400000000000042000000000000b600000000000067000000000000370000000000009f000000000000870000000000008d0000000000002b000000000000100000000000005000000000000001, [(2, 0xb5000000000000280000000000008a000000000000bc000000000000590000000000001e0000000000002200000000000086000000000000200000000000000300000000000019000000000000990000000000006c, 0xbe000000000000720000000000006c00000000000022000000000000aa000000000000330000000000007b00000000000063000000000000260000000000004a0000000000005e000000000000b40000000000004200000000000014), (7, 0x2000000000000ad0000000000005f000000000000670000000000000b0000000000001b0000000000000f000000000000a30000000000001300000000000099000000000000730000000000005e0000000000009a, 0x4e000000000000740000000000009d0000000000004a0000000000007b000000000000420000000000008b0000000000006a0000000000000d00000000000015000000000000a5000000000000880000000000006f00000000000071)]),
    (24, 0x1000000000000090000000000000f000000000000180000000000001000000000000086000000000000170000000000007a000000000000500000000000007500000000000035000000000000400000000000000200000000000013000000000000050000000000006c0000000000007600000000000018000000000000100000000000004f0000000000006b000000000000b1000000000000480000000000001b0000000000002d, 0x8600000000000041000000000000010000000000005f000000000000b3000000000000bb00000000000023000000000000890000000000001e0000000000004f00000000000036000000000000090000000000007e00000000000082000000000000bc0000000000007e000000000000100000000000003100000000000010000000000000770000000000005a00000000000042000000000000b600000000000001, [(2, 0x30000000000000ae000000000000b5000000000000ae000000000000440000000000009700000000000064000000000000b100000000000074000000000000550000000000003a000000000000660000000000000f0000000000000b0000000000005c0000000000002600000000000076000000000000b400000000000007000000000000530000000000006a0000000000008100000000000016, 0x500000000000004d00000000000096000000000000500000000000001c0000000000002a00000000000006000000000000900000000000005900000000000076000000000000550000000000003f0000000000001800000000000024000000000000a7000000000000200000000000005400000000000021000000000000500000000000009f00000000000005000000000000150000000000007500000000000058), (3, 0x5f0000000000008a000000000000b8000000000000670000000000001c0000000000007f000000000000b400000000000012000000000000640000000000006b000000000000b900000000000040000000000000910000000000001b0000000000008c0000000000001f000000000000bb00000000000015000000000000a3000000000000bc000000000000180000000000007c00000000000076, 0xbd0000000000002f000000000000ab0000000000002000000000000066000000000000920000000000004b0000000000001f0000000000001700000000000043000000000000b9000000000000a20000000000001b00000000000021000000000000730000000000000900000000000014000000000000020000000000002d00000000000085000000000000b200000000000091000000000000b7000000000000b6)]),
    (159, 0x10000000000007800000000000005000000000000370000000000004e000000000000a70000000000005b0000000000003c0000000000008200000000000021000000000000a8000000000000440000000000004100000000000046000000000000160000000000001700000000000026000000000000b6000000000000560000000000005e0000000000009f000000000000100000000000008c00000000000071000000000000180000000000000900000000000071000000000000880000000000006000000000000032000000000000460000000000009a000000000000b600000000000009000000000000850000000000008a000000000000730000000000002e000000000000b90000000000007200000000000091000000000000580000000000000500000000000024000000000000690000000000009a000000000000570000000000009200000000000082000000000000a10000000000008200000000000012000000000000b70000000000000900000000000093000000000000760000000000007900000000000072000000000000410000000000002400000000000067000000000000250000000000006c0000000000005d0000000000003c000000000000ae00000000000031000000000000ad0000000000007e00000000000010000000000000610000000000005d00000000000058000000000000290000000000003a00000000000020000000000000760000000000007f000000000000910000000000005300000000000090000000000000020000000000009000000000000009000000000000080000000000002a0000000000002d0000000000001300000000000012000000000000ac00000000000073000000000000120000000000005f00000000000041000000000000570000000000001a000000000000a10000000000007f00000000000058000000000000ab0000000000000e00000000000050000000000000b7000000000000ab000000000000400000000000001700000000000000000000000000490000000000001e00000000000032000000000000560000000000000200000000000082000000000000a1000000000000810000000000004900000000000007000000000000350000000000004e0000000000008400000000000006000000000000310000000000009c0000000000003f00000000000023000000000000180000000000005c00000000000096000000000000350000000000003c000000000000a6000000000000b800000000000050000000000000350000000000005d0000000000002d000000000000210000000000008f000000000000aa0000000000004500000000000025000000000000ae0000000000005f0000000000004000000000000009000000000000b600000000000053000000000000ad00000000000033000000000000b0000000000000760000000000001000000000000089000000000000670000000000000a0000000000003f000000000000260000000000007e0000000000005f00000000000079, 0x4c0000000000005c000000000000280000000000008c000000000000ab000000000000730000000000007a0000000000001e000000000000280000000000001600000000000002000000000000480000000000007000000000000078000000000000430000000000009c00000000000001000000000000350000000000002800000000000012000000000000b000000000000024000000000000b3000000000000aa0000000000003e000000000000420000000000004000000000000045000000000000aa00000000000012000000000000ba0000000000007a00000000000097000000000000300000000000006c0000000000005c000000000000090000000000005f000000000000b30000000000000700000000000065000000000000b10000000000008a0000000000007f00000000000020000000000000450000000000001c0000000000005f000000000000900000000000003b00000000000012000000000000a000000000000085000000000000be000000000000b400000000000054000000000000a7000000000000530000000000001b0000000000001900000000000006000000000000630000000000009b00000000000096000000000000670000000000007c0000000000003300000000000038000000000000b60000000000001c0000000000001d00000000000098000000000000760000000000001f0000000000003d00000000000043000000000000940000000000006b00000000000047000000000000a10000000000004b0000000000007000000000000030000000000000850000000000003f0000000000009300000000000042000000000000b40000000000008600000000000066000000000000640000000000006a0000000000006d0000000000009f0000000000001d0000000000006800000000000056000000000000a20000000000007b000000000000580000000000002e0000000000009800000000000001000000000000b600000000000034000000000000aa000000000000740000000000008a0000000000004a0000000000005e0000000000001e000000000000200000000000009b00000000000073000000000000b7000000000000060000000000005b0000000000001a0000000000009f0000000000008c0000000000001200000000000012000000000000b10000000000008900000000000063000000000000250000000000002a0000000000005e0000000000009f000000000000be0000000000006d0000000000006c0000000000000f00000000000005000000000000a400000000000052000000000000b600000000000070000000000000200000000000007e000000000000050000000000002b000000000000090000000000005c00000000000047000000000000b30000000000001f0000000000006c0000000000000a0000000000008d000000000000a50000000000009d000000000000010000000000005c0000000000004b000000000000a7000000000000460000000000004700000000000001, [(3, 0x48000000000000420000000000002d0000000000001700000000000015000000000000950000000000000f00000000000010000000000000000000000000005500000000000006000000000000ac000000000000810000000000005f0000000000003d000000000000520000000000003f000000000000a60000000000003200000000000097000000000000960000000000003400000000000096000000000000080000000000003b0000000000002b0000000000007100000000000089000000000000b5000000000000740000000000002d000000000000ae000000000000810000000000009100000000000098000000000000ae000000000000a0000000000000170000000000003d0000000000001a000000000000b5000000000000450000000000001b00000000000025000000000000540000000000003c000000000000960000000000007800000000000079000000000000890000000000008a0000000000002a000000000000280000000000003c0000000000003200000000000026000000000000200000000000009100000000000078000000000000ac00000000000047000000000000570000000000006f00000000000044000000000000100000000000003b0000000000006b000000000000750000000000003500000000000006000000000000270000000000001a000000000000ae000000000000010000000000004a0000000000004800000000000052000000000000b00000000000006800000000000003000000000000b2000000000000910000000000008300000000000085000000000000a60000000000009e0000000000009b0000000000000300000000000088000000000000460000000000008400000000000006000000000000170000000000009900000000000014000000000000ab0000000000000f0000000000002c000000000000390000000000005f00000000000014000000000000b9000000000000550000000000000a000000000000650000000000004a0000000000007700000000000050000000000000bc00000000000068000000000000b7000000000000b9000000000000a50000000000007600000000000079000000000000a600000000000066000000000000be00000000000052000000000000170000000000007a000000000000120000000000001b000000000000a2000000000000b700000000000091000000000000ab000000000000a500000000000068000000000000760000000000009c000000000000a1000000000000850000000000004a00000000000099000000000000a70000000000005e0000000000001f0000000000004800000000000010000000000000b400000000000020000000000000b20000000000009d000000000000390000000000003000000000000035000000000000420000000000005e00000000000056000000000000ad000000000000080000000000007c000000000000680000000000009d000000000000120000000000004100000000000084, 0x7b000000000000260000000000004f0000000000006400000000000023000000000000af0000000000005c00000000000061000000000000000000000000003b000000000000160000000000009b00000000000021000000000000180000000000005c00000000000073000000000000440000000000000f00000000000067000000000000320000000000009b0000000000006f0000000000005f00000000000068000000000000870000000000007f0000000000003d000000000000770000000000006800000000000067000000000000090000000000007f000000000000140000000000009e00000000000061000000000000b2000000000000770000000000000900000000000086000000000000460000000000003d00000000000081000000000000960000000000006e00000000000046000000000000b10000000000008100000000000045000000000000b700000000000062000000000000b90000000000002300000000000025000000000000000000000000008c0000000000003700000000000060000000000000800000000000002d00000000000018000000000000960000000000009a0000000000003700000000000028000000000000290000000000005e0000000000003a0000000000005a000000000000570000000000000e0000000000002e0000000000000600000000000036000000000000ad0000000000000e000000000000a1000000000000940000000000009800000000000019000000000000b8000000000000400000000000009d000000000000b4000000000000aa000000000000190000000000003f0000000000000b000000000000bc000000000000330000000000007c000000000000890000000000004f0000000000006500000000000036000000000000150000000000000e000000000000520000000000006800000000000091000000000000a50000000000004b0000000000004b00000000000016000000000000b300000000000056000000000000700000000000001d000000000000850000000000002d000000000000840000000000008a000000000000b8000000000000b3000000000000b600000000000029000000000000b6000000000000480000000000000d000000000000240000000000004a0000000000005c000000000000aa000000000000bd0000000000004e000000000000b7000000000000090000000000001e0000000000002a000000000000710000000000007b00000000000006000000000000a00000000000007b0000000000004f00000000000073000000000000500000000000007b000000000000980000000000008200000000000040000000000000b70000000000007200000000000034000000000000ac0000000000007400000000000044000000000000730000000000001a0000000000006f0000000000009f0000000000000d00000000000027000000000000780000000000005f000000000000690000000000003a0000000000004c0000000000002a0000000000002a), (53, 0x7a0000000000004d00000000000047000000000000660000000000003600000000000083000000000000660000000000006d0000000000001600000000000019000000000000120000000000000800000000000059000000000000410000000000005a00000000000053000000000000090000000000007a0000000000008e0000000000003100000000000023000000000000b600000000000015000000000000590000000000008800000000000075000000000000740000000000007a000000000000080000000000000d0000000000003c000000000000970000000000005f0000000000001b000000000000bd0000000000004f000000000000820000000000003b000000000000270000000000000c00000000000090000000000000a2000000000000b20000000000001e000000000000780000000000004600000000000092000000000000a3000000000000570000000000009a0000000000004a000000000000170000000000003200000000000075000000000000a3000000000000280000000000003e00000000000077000000000000000000000000007800000000000066000000000000a90000000000002b000000000000b10000000000000c000000000000a400000000000007000000000000090000000000004c000000000000680000000000001c0000000000009d0000000000001f00000000000020000000000000040000000000006800000000000046000000000000ac00000000000007000000000000a6000000000000b50000000000003b0000000000009c0000000000008a00000000000099000000000000b0000000000000b60000000000001a0000000000007800000000000097000000000000b00000000000004a0000000000005a0000000000004f000000000000b10000000000002200000000000041000000000000780000000000009c000000000000780000000000007d0000000000002f000000000000670000000000002d000000000000100000000000008a000000000000ba00000000000079000000000000930000000000004c0000000000002c000000000000af000000000000150000000000009200000000000091000000000000220000000000004d00000000000081000000000000b900000000000044000000000000470000000000004c0000000000007c0000000000001a000000000000b70000000000009c000000000000840000000000002e0000000000002900000000000087000000000000130000000000007e000000000000610000000000000f0000000000005d0000000000005a0000000000001000000000000082000000000000200000000000008200000000000058000000000000500000000000004d000000000000870000000000002d000000000000330000000000002e000000000000490000000000007f000000000000710000000000008000000000000043000000000000ab000000000000b4000000000000140000000000009e0000000000003f0000000000001e, 0xa4000000000000b7000000000000b0000000000000a3000000000000340000000000001900000000000013000000000000900000000000001b0000000000006b0000000000006300000000000055000000000000a900000000000034000000000000900000000000007a000000000000040000000000005c0000000000002400000000000031000000000000920000000000002a0000000000005b000000000000470000000000004e000000000000490000000000008e000000000000130000000000006200000000000054000000000000690000000000009c0000000000009f0000000000007b0000000000004e0000000000005b000000000000710000000000007e000000000000bc00000000000096000000000000aa0000000000001b000000000000010000000000008e0000000000001a000000000000150000000000000e00000000000028000000000000530000000000000a0000000000001d0000000000008c0000000000006900000000000002000000000000be0000000000008b000000000000b90000000000003a0000000000009600000000000056000000000000640000000000008e0000000000000a0000000000005d00000000000033000000000000b50000000000008b0000000000001f0000000000007c000000000000730000000000003400000000000038000000000000140000000000002600000000000028000000000000bd000000000000bd000000000000a20000000000002b000000000000350000000000007c0000000000009b0000000000002a000000000000550000000000007d000000000000bb00000000000000000000000000a80000000000000d0000000000009f0000000000004b0000000000009500000000000086000000000000a0000000000000850000000000004c0000000000007d000000000000a70000000000001d0000000000009600000000000036000000000000550000000000007000000000000021000000000000420000000000008600000000000091000000000000b0000000000000210000000000008f000000000000670000000000000b00000000000055000000000000200000000000002000000000000080000000000000120000000000007c000000000000a90000000000006c0000000000000000000000000067000000000000490000000000002d000000000000140000000000001100000000000077000000000000b30000000000001e0000000000008800000000000000000000000000bb00000000000003000000000000be0000000000009f000000000000950000000000000a000000000000390000000000005e0000000000005f0000000000005200000000000011000000000000870000000000008e000000000000240000000000008200000000000096000000000000230000000000002e000000000000a800000000000005000000000000bc000000000000390000000000005e000000000000620000000000007b000000000000200000000000006300000000000000)])
  ]⟩

private def e_205 : A115257H3.CertEntry :=
  ⟨205, 139, 22, 30, 52, [
    (2, 0x100000000000310000000000080, 0x5a0000000000001, [(2, 0x7a, 0x3d0000000000023)]),
    (2, 0x100000000000090000000000040, 0x820000000000001, [(2, 0x1f, 0x550000000000023)]),
    (6, 0x10000000000071000000000004b000000000006a000000000002200000000000300000000000051, 0x8800000000000800000000000057000000000002d000000000001a0000000000001, [(2, 0x460000000000081000000000003300000000000250000000000018, 0x340000000000006000000000003a00000000000860000000000069000000000003c), (3, 0x640000000000050000000000004c0000000000061000000000007f, 0x36000000000006800000000000160000000000019000000000005d0000000000046)]),
    (10, 0x100000000000000000000000016000000000005d00000000000510000000000032000000000006b0000000000020000000000004a00000000000670000000000055, 0x86000000000007c00000000000460000000000044000000000000b000000000007d000000000002e000000000007500000000000000000000000001, [(2, 0x2000000000005100000000000220000000000062000000000000d00000000000030000000000058000000000004d000000000003a, 0x74000000000007b000000000001e000000000004a000000000006e000000000002400000000000510000000000080000000000000e0000000000088), (5, 0x830000000000026000000000003800000000000630000000000062000000000006a0000000000031000000000000d000000000006e, 0x4b000000000002400000000000270000000000016000000000005c000000000004e000000000002600000000000380000000000054000000000006e)]),
    (185, 0x1000000000006f000000000002a0000000000023000000000005c000000000003b00000000000690000000000031000000000006b00000000000610000000000033000000000000a0000000000037000000000000800000000000830000000000086000000000007900000000000030000000000002000000000005700000000000840000000000060000000000006e0000000000081000000000007e0000000000022000000000007a000000000004000000000000890000000000038000000000000600000000000490000000000035000000000005900000000000640000000000027000000000004c00000000000250000000000033000000000006d000000000004400000000000230000000000030000000000006e0000000000054000000000002200000000000540000000000013000000000001b0000000000065000000000007f0000000000058000000000000b00000000000340000000000079000000000002d000000000003000000000000080000000000013000000000007f0000000000070000000000004d000000000004a000000000004700000000000310000000000054000000000006b00000000000200000000000008000000000003900000000000260000000000042000000000003300000000000820000000000015000000000002100000000000710000000000067000000000000b00000000000720000000000060000000000001e0000000000065000000000007a000000000003d00000000000460000000000039000000000005b000000000000e00000000000850000000000060000000000003f00000000000400000000000070000000000004d000000000004e000000000005d0000000000054000000000005d00000000000890000000000083000000000003000000000000520000000000035000000000001a000000000004f0000000000018000000000007e0000000000080000000000008500000000000020000000000030000000000000e0000000000079000000000008300000000000780000000000059000000000004b000000000000100000000000290000000000014000000000000d000000000004100000000000190000000000054000000000000a000000000003500000000000120000000000022000000000001500000000000740000000000047000000000000600000000000630000000000024000000000001a000000000002c00000000000410000000000041000000000001a000000000003b00000000000080000000000064000000000003d000000000005c0000000000032000000000003c0000000000063000000000001e00000000000860000000000014000000000003c000000000007300000000000870000000000086000000000004f00000000000740000000000086000000000004f000000000005f000000000006d000000000008900000000000300000000000009000000000006b000000000005e000000000000600000000000220000000000067000000000004400000000000210000000000055000000000007f000000000002800000000000010000000000041000000000006a0000000000043000000000006b000000000003700000000000820000000000058000000000000100000000000350000000000012000000000004f, 0x45000000000006100000000000310000000000039000000000006b000000000008a0000000000006000000000001b000000000006f000000000002900000000000340000000000049000000000007400000000000010000000000029000000000002f000000000004700000000000350000000000000000000000002b000000000005b00000000000270000000000043000000000006c0000000000028000000000002c000000000008600000000000750000000000084000000000007d0000000000012000000000007a0000000000017000000000002a00000000000530000000000075000000000002e00000000000600000000000039000000000006c00000000000740000000000033000000000005c00000000000370000000000060000000000001900000000000580000000000029000000000004e000000000004d0000000000013000000000003600000000000680000000000029000000000005f0000000000054000000000000c0000000000036000000000001b000000000006f0000000000082000000000003a00000000000770000000000009000000000001d000000000003f0000000000024000000000006400000000000190000000000031000000000003a000000000006e0000000000055000000000003c0000000000066000000000001c000000000004f000000000008100000000000640000000000081000000000005f0000000000047000000000005000000000000160000000000089000000000001900000000000020000000000068000000000004e0000000000072000000000005100000000000100000000000024000000000002c000000000002e00000000000140000000000006000000000005e000000000006300000000000370000000000036000000000006c0000000000015000000000007d00000000000090000000000049000000000004b000000000006600000000000320000000000007000000000004d0000000000067000000000006800000000000090000000000043000000000003c00000000000090000000000047000000000000f000000000004400000000000130000000000066000000000007800000000000120000000000018000000000005c000000000001e000000000008800000000000440000000000077000000000003a000000000003300000000000550000000000010000000000001b000000000002b0000000000052000000000005100000000000080000000000054000000000004800000000000760000000000010000000000003d0000000000002000000000006c000000000002b0000000000056000000000000200000000000740000000000065000000000003c000000000007b0000000000046000000000002600000000000020000000000025000000000003d0000000000020000000000004b0000000000031000000000003200000000000510000000000046000000000000500000000000070000000000071000000000004f000000000002e00000000000640000000000047000000000002d0000000000019000000000005f00000000000720000000000073000000000003100000000000370000000000041000000000001200000000000210000000000069000000000002f000000000001c0000000000001, [(5, 0x8900000000000500000000000082000000000004900000000000670000000000034000000000004a00000000000180000000000066000000000003f00000000000370000000000085000000000000b0000000000009000000000006c00000000000760000000000076000000000007800000000000880000000000035000000000008a000000000001f000000000007800000000000490000000000032000000000002b00000000000740000000000000000000000003e000000000000c0000000000002000000000002d000000000001a0000000000018000000000001f0000000000082000000000002e0000000000015000000000000b000000000007c0000000000038000000000001c00000000000050000000000048000000000000000000000000810000000000003000000000001d00000000000380000000000043000000000002700000000000540000000000014000000000002e00000000000800000000000054000000000003d000000000005b0000000000049000000000001a000000000004d000000000002e0000000000063000000000006d0000000000056000000000007b000000000001d0000000000013000000000005a000000000007e0000000000045000000000000300000000000280000000000024000000000005700000000000450000000000075000000000000100000000000590000000000026000000000000600000000000110000000000063000000000001f00000000000640000000000024000000000000b000000000002e0000000000039000000000002b0000000000020000000000006d0000000000018000000000000400000000000230000000000000000000000003b00000000000290000000000023000000000005a0000000000075000000000004b000000000000800000000000570000000000005000000000007b000000000003100000000000150000000000025000000000007c0000000000088000000000002d000000000000d0000000000063000000000003e0000000000040000000000005500000000000420000000000061000000000001b00000000000180000000000043000000000002f00000000000780000000000013000000000001c000000000003c000000000003f000000000003f0000000000053000000000005d000000000000b00000000000310000000000068000000000008300000000000080000000000062000000000004f00000000000660000000000004000000000005000000000000870000000000080000000000005200000000000260000000000058000000000002600000000000450000000000078000000000001800000000000560000000000066000000000003e000000000003c000000000000e0000000000079000000000007f0000000000012000000000006f000000000007f0000000000006000000000002900000000000340000000000041000000000000c0000000000057000000000005900000000000650000000000013000000000007d000000000004c000000000007f0000000000029000000000005400000000000780000000000089000000000005a0000000000026000000000007c0000000000021000000000002d000000000000000000000000350000000000035, 0xd00000000000100000000000060000000000001900000000000070000000000063000000000004d000000000003b000000000005300000000000860000000000074000000000005e000000000005e000000000008a0000000000043000000000002b00000000000050000000000067000000000003e0000000000033000000000006a000000000007b000000000004f000000000005b0000000000035000000000002e0000000000026000000000000e0000000000000000000000006700000000000630000000000082000000000008a000000000000c0000000000003000000000007200000000000800000000000006000000000003b000000000004d0000000000083000000000006f000000000004e000000000007a0000000000069000000000000c00000000000710000000000071000000000007100000000000000000000000000000000000000d000000000000c00000000000060000000000032000000000002b00000000000380000000000000000000000005500000000000720000000000012000000000001900000000000090000000000068000000000006d0000000000018000000000005500000000000050000000000019000000000001c000000000007b000000000005a000000000007200000000000430000000000074000000000001a000000000004e000000000006200000000000120000000000066000000000003500000000000370000000000065000000000000b0000000000019000000000005400000000000890000000000035000000000003e000000000007d000000000001500000000000750000000000016000000000003a00000000000390000000000081000000000005d000000000003a00000000000130000000000053000000000001b0000000000056000000000004d0000000000014000000000005a000000000005e000000000000a000000000004c000000000004800000000000140000000000007000000000001100000000000540000000000041000000000007200000000000560000000000001000000000002d000000000001d00000000000180000000000061000000000007500000000000250000000000030000000000002a0000000000026000000000003f0000000000081000000000002d00000000000530000000000015000000000003b0000000000079000000000000a0000000000082000000000002100000000000030000000000088000000000002a00000000000370000000000021000000000002b000000000007a000000000005c00000000000750000000000020000000000001100000000000350000000000014000000000000400000000000690000000000054000000000006d00000000000330000000000074000000000005d000000000003d000000000004d0000000000063000000000001a000000000001b0000000000014000000000005e000000000002d0000000000074000000000004b0000000000046000000000003b000000000008700000000000550000000000004000000000005100000000000820000000000035000000000001b0000000000065000000000002b0000000000070000000000007e000000000006b0000000000032000000000003a00000000000310000000000046000000000000b), (37, 0x790000000000045000000000002f00000000000660000000000027000000000007000000000000800000000000030000000000002d000000000004a000000000004f0000000000081000000000002c0000000000021000000000002800000000000790000000000050000000000007e000000000001b0000000000075000000000006e000000000007200000000000320000000000044000000000001e0000000000062000000000001a0000000000007000000000002c0000000000074000000000003f0000000000077000000000006c000000000003b00000000000140000000000005000000000000d0000000000058000000000002a000000000000c000000000003400000000000430000000000070000000000000f0000000000058000000000008a00000000000330000000000086000000000006e000000000001600000000000440000000000047000000000000f000000000000d000000000001e0000000000067000000000007700000000000410000000000072000000000004d000000000005a000000000001e00000000000090000000000083000000000001f00000000000450000000000019000000000006900000000000320000000000047000000000002c000000000006e00000000000340000000000010000000000004e000000000001c000000000007500000000000410000000000052000000000001400000000000230000000000028000000000002600000000000320000000000040000000000005a00000000000490000000000029000000000008a000000000000100000000000740000000000022000000000007a000000000000a000000000000e00000000000830000000000025000000000007c000000000003900000000000650000000000037000000000003e00000000000080000000000077000000000003800000000000460000000000020000000000008600000000000710000000000036000000000001a0000000000021000000000003d0000000000033000000000002c000000000001a00000000000570000000000010000000000004f000000000004a0000000000080000000000000b00000000000360000000000019000000000003400000000000660000000000048000000000000c00000000000700000000000048000000000006c000000000003c0000000000037000000000003d0000000000034000000000007a000000000002a0000000000006000000000001300000000000790000000000021000000000003c000000000007800000000000800000000000057000000000003d000000000000d000000000003e00000000000660000000000043000000000002e0000000000051000000000002c000000000005b000000000001f000000000003c000000000006d00000000000350000000000016000000000000a000000000005a000000000004e0000000000083000000000003e0000000000054000000000006e000000000000a0000000000059000000000000b000000000007b0000000000020000000000006d0000000000045000000000005200000000000610000000000061000000000000800000000000690000000000046000000000001d0000000000065000000000000800000000000050000000000077, 0x4a0000000000068000000000003d000000000006b000000000002e0000000000009000000000003f000000000004700000000000090000000000029000000000005f0000000000076000000000007f00000000000190000000000055000000000004300000000000500000000000071000000000005a0000000000063000000000005d00000000000780000000000077000000000002600000000000610000000000015000000000006d000000000003600000000000370000000000081000000000007a000000000006b000000000001c000000000007c000000000000a000000000000c000000000002e00000000000400000000000042000000000006d000000000002d00000000000550000000000007000000000000c000000000007d000000000000b00000000000820000000000032000000000007700000000000240000000000085000000000005200000000000010000000000011000000000006f00000000000360000000000088000000000004d000000000005c0000000000088000000000000a0000000000002000000000000e00000000000000000000000069000000000004e0000000000036000000000000f000000000004a000000000001100000000000250000000000008000000000006e0000000000018000000000006f000000000003300000000000010000000000075000000000001400000000000850000000000014000000000004d000000000006d000000000004d0000000000028000000000006d000000000002e000000000004c000000000004200000000000740000000000033000000000006f00000000000130000000000088000000000001d000000000005000000000000370000000000005000000000004200000000000420000000000058000000000005700000000000560000000000066000000000006e0000000000072000000000005d0000000000024000000000000b00000000000690000000000051000000000004b000000000001e0000000000059000000000007c000000000001200000000000220000000000061000000000000d0000000000081000000000000f00000000000550000000000080000000000003f000000000006f000000000007200000000000850000000000054000000000000800000000000770000000000040000000000002f0000000000080000000000006d000000000000e000000000001c000000000000f000000000001a00000000000470000000000040000000000004a00000000000830000000000017000000000002d000000000006e0000000000087000000000002f0000000000012000000000003700000000000010000000000079000000000007c000000000003e000000000001f000000000005500000000000120000000000032000000000001100000000000100000000000052000000000003f000000000005b0000000000073000000000004800000000000850000000000071000000000007c00000000000520000000000039000000000006a0000000000002000000000004e0000000000067000000000001800000000000270000000000045000000000004f000000000002f0000000000049000000000008200000000000740000000000009000000000000e0000000000020000000000004b)])
  ]⟩

private def e_207 : A115257H3.CertEntry :=
  ⟨207, 23, 17, 22, 40, [
    (8, 0x100000000160000000007000000001300000000120000000006000000000b000000000a0000000007, 0x110000000002000000000b0000000013000000000e000000001100000000010000000001, [(2, 0x11000000000e00000000070000000015000000000000000000110000000004, 0x1000000000110000000003000000000c0000000006000000000200000000060000000013)]),
    (42, 0x10000000003000000000c000000000f000000000c0000000000000000001100000000020000000006000000000f000000000a0000000015000000000b00000000120000000005000000000c0000000001000000000200000000160000000013000000000900000000160000000006000000000a00000000120000000000000000000600000000120000000015000000000f000000001000000000000000000012000000000b000000000f00000000040000000015000000000e00000000080000000006000000000d000000000c0000000009, 0x800000000020000000003000000000b000000000300000000060000000008000000000a0000000015000000000a000000000b0000000016000000000f0000000010000000000300000000100000000003000000000700000000000000000002000000000e000000000700000000020000000008000000000200000000110000000002000000000f0000000012000000000300000000050000000015000000000600000000100000000009000000000e00000000020000000007000000001400000000140000000001, [(2, 0xc00000000010000000014000000000f0000000012000000000e0000000015000000000e0000000012000000000c000000000f000000000d000000000a00000000110000000016000000000e000000000b000000001600000000130000000004000000001000000000110000000016000000000f0000000014000000000c0000000012000000001000000000110000000002000000000f000000001300000000070000000007000000000b000000001000000000020000000009000000000b0000000011000000000e, 0x15000000000600000000070000000014000000000c000000000a000000001300000000050000000004000000000500000000070000000006000000001400000000040000000012000000000a0000000002000000000b0000000015000000000c000000000b000000000e0000000015000000000f0000000007000000000300000000040000000001000000000c000000000f000000000f000000000a000000001400000000040000000004000000000f000000000d00000000080000000013000000000a000000000c000000000d), (3, 0x10000000002000000000400000000020000000015000000001300000000150000000014000000000a0000000009000000000e0000000010000000000e000000000b000000000a0000000000000000000b000000000e00000000030000000001000000000e000000000800000000160000000007000000000a000000000b000000000a0000000003000000001300000000080000000003000000000e000000001600000000020000000004000000001100000000040000000008000000001600000000060000000004, 0xa0000000006000000000400000000160000000011000000000b0000000006000000000b000000000700000000000000000015000000000c000000000000000000160000000000000000000b00000000110000000012000000000a0000000001000000000b0000000005000000001000000000060000000002000000000300000000100000000009000000000f0000000009000000000a0000000004000000000e00000000160000000016000000000800000000120000000003000000000d000000000800000000130000000005), (7, 0xf000000000c0000000013000000000900000000160000000005000000000a000000000000000000060000000003000000001400000000140000000014000000000500000000160000000004000000001600000000020000000008000000001100000000040000000010000000000e000000000a000000000b0000000012000000000c0000000012000000001000000000160000000007000000001200000000110000000000000000001200000000080000000001000000000f000000000600000000090000000011, 0x10000000002000000000d000000000800000000150000000005000000000a000000000e000000000e000000000b000000000a00000000020000000007000000000d000000000e00000000020000000014000000000400000000110000000015000000000c000000000b0000000016000000000e00000000150000000005000000000300000000040000000011000000000a000000000e0000000003000000000a000000000400000000130000000011000000000700000000110000000003000000001100000000010000000011)]),
    (157, 0x100000000020000000010000000001100000000150000000008000000000c00000000000000000001000000000f00000000150000000006000000000b0000000000000000000e000000000c000000000b0000000014000000000e0000000016000000000f000000000b000000000e00000000030000000016000000001000000000000000000011000000000700000000160000000011000000000c0000000002000000000e00000000110000000008000000001400000000020000000012000000001300000000030000000012000000000f0000000016000000001100000000110000000014000000000b0000000003000000000600000000110000000015000000000c000000001100000000080000000010000000000b000000000c0000000010000000000d000000001100000000010000000012000000001500000000100000000013000000000900000000070000000014000000000e000000000f0000000007000000000b000000000d0000000003000000000200000000000000000016000000000f00000000090000000003000000000b0000000001000000000c000000000100000000080000000008000000000a000000000d000000000e000000000d000000000700000000160000000001000000000e000000000900000000070000000007000000001600000000080000000006000000000f000000000500000000050000000004000000000f0000000007000000000d00000000050000000013000000000a0000000007000000000e000000000d000000000d00000000010000000000000000000c000000000000000000050000000008000000000400000000050000000005000000000900000000130000000005000000000500000000050000000008000000000a0000000006000000000000000000010000000007000000000800000000060000000001000000000800000000010000000005000000001100000000140000000005000000001100000000090000000009000000000500000000150000000012000000000a0000000004000000001100000000000000000006000000000800000000130000000007, 0x100000000090000000006000000000d0000000013000000000a00000000140000000014000000000200000000130000000010000000001300000000080000000013000000000b00000000090000000004000000000c000000000c000000000c000000000e000000000a000000001200000000000000000012000000000c000000000900000000130000000002000000000a000000001600000000000000000007000000000a00000000130000000004000000000f000000000b00000000040000000015000000001400000000060000000014000000001600000000080000000002000000000a0000000006000000000f000000001600000000150000000008000000000000000000130000000007000000001400000000000000000012000000000a000000000d00000000160000000001000000000e00000000070000000001000000001400000000030000000010000000000a0000000009000000000b000000000c0000000009000000000c0000000004000000000e0000000008000000000f0000000001000000001200000000100000000013000000000e0000000004000000000400000000060000000014000000000400000000150000000012000000000200000000160000000007000000000e000000000200000000010000000004000000000c000000001200000000020000000007000000000500000000070000000006000000000f000000000100000000100000000001000000000e00000000140000000011000000000f000000000500000000030000000014000000000c00000000130000000014000000001600000000130000000004000000000c0000000013000000000a000000000f000000000d00000000040000000006000000001600000000050000000015000000000a00000000050000000008000000000b00000000000000000006000000000b000000000d000000000f000000000200000000020000000011000000000200000000020000000010000000000b0000000001000000000c0000000011000000000e0000000004000000000c0000000010000000000b00000000150000000001, [(157, 0x1000000000d0000000013000000000a00000000120000000009000000000c0000000015000000000700000000110000000006000000000a0000000012000000000100000000150000000015000000000b0000000008000000000c000000000d000000000b0000000014000000000a, 0x16000000000800000000080000000003000000000e00000000130000000009000000001600000000000000000006000000000400000000010000000003000000000f00000000150000000007000000000d0000000004000000000d00000000150000000007000000000800000000010000000009000000001200000000080000000010000000000b0000000005000000000c00000000030000000015000000000c000000000700000000120000000012000000000300000000140000000001000000001400000000110000000014000000000400000000020000000015000000000a000000000300000000130000000014000000000e000000001200000000030000000016000000000a000000000d000000000b0000000012000000001400000000070000000007000000000d000000000f000000000e0000000015000000000d0000000013000000001200000000000000000006000000000d00000000050000000007000000000b00000000080000000006000000000e0000000006000000000700000000090000000002000000000d000000000e0000000007000000000100000000150000000010000000000c000000001200000000100000000016000000000b0000000013000000001000000000080000000000000000000000000000070000000015000000000f0000000010000000000a00000000090000000012000000000800000000040000000014000000000e000000001500000000030000000016000000000a00000000030000000004000000001200000000130000000004000000000800000000090000000013000000000c0000000005000000000900000000100000000004000000000c00000000000000000010000000001500000000160000000012000000000e000000000f00000000160000000009000000000400000000010000000013000000000d000000000b00000000080000000016000000000a000000000a00000000060000000013000000001500000000160000000012000000000c0000000010000000000800000000010000000003000000000a000000000e00000000080000000008)])
  ]⟩

private def e_209 : A115257H3.CertEntry :=
  ⟨209, 41, 19, 25, 44, [
    (4, 0x100000000004000000000240000000001f00000000015, 0x1d000000000150000000002500000000001, [(2, 0x220000000002700000000005, 0x250000000001b0000000000900000000006)]),
    (205, 0x100000000000000000000000000000000000000000000000000000240000000000c0000000001e0000000001d000000000080000000000f00000000000000000000270000000002700000000002000000000270000000000400000000014000000000030000000001f0000000000800000000014000000000020000000000d0000000001f000000000210000000001d000000000040000000000d000000000100000000000600000000014000000000010000000001900000000014000000000040000000001a00000000001000000000210000000000800000000007000000000260000000001800000000011000000000280000000001900000000021000000000040000000000c000000000050000000001700000000000000000000000000000000600000000011000000000080000000000b0000000001300000000007000000000110000000001a000000000190000000000c0000000001500000000008000000000250000000000e0000000000e0000000000b000000000040000000000800000000009000000000120000000000a0000000000d0000000001e00000000024000000000080000000000b0000000000d0000000001800000000022000000000010000000001f0000000001d00000000000000000000010000000001d0000000001100000000017000000000120000000002700000000004000000000030000000000f00000000026000000000250000000001f00000000013000000000120000000002600000000008000000000100000000001300000000018000000000200000000000a00000000002000000000160000000000600000000013000000000090000000001a00000000005000000000060000000001f000000000190000000000a00000000017000000000080000000001b000000000220000000000600000000021000000000000000000000c0000000000a00000000013000000000150000000001500000000025000000000120000000000e0000000001d00000000015000000000120000000001f0000000001a00000000004000000000250000000000a0000000001d0000000000b0000000001d00000000013000000000150000000001d00000000015000000000240000000000f00000000008000000000030000000002500000000001000000000020000000001100000000024000000000160000000000f0000000000c0000000001800000000015000000000050000000002000000000022000000000040000000001200000000015000000000130000000001400000000007000000000100000000001a0000000000d000000000120000000000f000000000040000000000b0000000000a000000000040000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024, 0x11000000000190000000000b000000000100000000001800000000012000000000180000000000c00000000022000000000020000000000c0000000000e0000000001e0000000001f0000000001a0000000001d000000000280000000000c00000000020000000000180000000001c000000000030000000000600000000003000000000210000000001f0000000002300000000004000000000250000000001b0000000001700000000002000000000240000000000100000000016000000000280000000000e000000000110000000000e0000000000d0000000000c00000000024000000000110000000001c000000000040000000001c000000000120000000000d000000000010000000001e000000000090000000000e000000000110000000001d0000000001b0000000001d000000000030000000001600000000002000000000190000000000900000000023000000000090000000000c00000000019000000000050000000001200000000014000000000060000000000d0000000001500000000012000000000120000000000300000000014000000000020000000001a00000000009000000000220000000000e0000000000800000000003000000000100000000000c0000000000a0000000001d000000000020000000000f0000000001d000000000260000000001e000000000270000000001d0000000001b0000000002500000000025000000000080000000000400000000024000000000080000000001b00000000012000000000160000000000d000000000280000000001e000000000200000000001600000000024000000000220000000000a000000000280000000000a00000000027000000000060000000000b00000000006000000000150000000000000000000022000000000190000000000c0000000001f00000000028000000000210000000001b0000000001600000000000000000000210000000000e000000000090000000001c000000000000000000001a0000000000500000000008000000000270000000000d00000000008000000000100000000000300000000020000000000060000000001000000000014000000000190000000001c00000000024000000000050000000001c00000000020000000000140000000000e000000000240000000001300000000005000000000040000000000b0000000000d0000000000a000000000170000000000100000000018000000000090000000001700000000014000000000190000000000a000000000230000000000f0000000000800000000024000000000130000000001b00000000011000000000050000000001b000000000060000000000e000000000200000000002400000000020000000000010000000001d000000000010000000001c0000000000a00000000003000000000270000000001700000000026000000000160000000000a000000000030000000000a000000000210000000000c0000000000b0000000001d000000000050000000000000000000000000000000000000000000000000000001, [(5, 0x13000000000130000000002200000000000000000000180000000001c00000000024000000000280000000000200000000001000000000090000000000300000000009000000000250000000001e0000000001a000000000210000000000c00000000015000000000230000000001f0000000001a0000000001a0000000001c0000000001100000000006000000000260000000001300000000008000000000220000000000e000000000100000000001d00000000023000000000270000000001d000000000180000000001e0000000002800000000007000000000270000000002500000000023000000000190000000001700000000024000000000140000000002200000000005000000000020000000000700000000009000000000110000000000b0000000001f0000000002300000000027000000000220000000000d00000000023000000000100000000000e00000000013000000000120000000000c00000000003000000000080000000001500000000005000000000140000000001a0000000001f000000000260000000000e0000000001d0000000002300000000007000000000160000000001a0000000001d0000000000f0000000000c000000000080000000002600000000000000000000050000000000700000000023000000000040000000002000000000012000000000010000000001600000000023000000000200000000001300000000000000000000260000000000a000000000010000000001e000000000170000000001a00000000001000000000010000000000a00000000020000000000010000000002100000000006000000000090000000000800000000001000000000020000000001800000000027000000000030000000000d0000000000a0000000000f000000000230000000000e00000000004000000000150000000001900000000016000000000250000000000b0000000001f00000000005000000000260000000000600000000010000000000080000000000c000000000250000000001c0000000000e000000000110000000000500000000015000000000050000000001800000000021000000000060000000001f0000000001e0000000001000000000003000000000080000000001a00000000013000000000200000000002800000000019000000000140000000001800000000026000000000280000000000a00000000006000000000280000000000d000000000250000000001b00000000024000000000180000000001e0000000001400000000005000000000200000000000a00000000020000000000170000000000800000000021000000000180000000000d000000000190000000000b00000000023000000000220000000001b000000000180000000001f00000000001000000000140000000000d000000000260000000001d00000000021000000000200000000002700000000005000000000080000000001b0000000001a000000000010000000000d0000000000f000000000010000000001d0000000002000000000023, 0x27000000000170000000001300000000028000000000100000000002200000000021000000000110000000001a000000000280000000002800000000024000000000150000000001c000000000240000000001f00000000025000000000090000000001a00000000013000000000040000000002000000000007000000000280000000000d00000000000000000000040000000000e000000000170000000000700000000014000000000140000000001d0000000001000000000019000000000030000000001b000000000170000000000c0000000000e000000000150000000001e000000000180000000000b0000000001f0000000001b0000000001c000000000210000000001a0000000000b000000000170000000000f0000000000b000000000130000000001f0000000001700000000024000000000260000000000b000000000010000000001100000000011000000000160000000000b0000000001c000000000010000000000e000000000040000000000c0000000001700000000000000000000080000000002800000000023000000000110000000002100000000009000000000040000000001d000000000170000000001e000000000160000000000700000000028000000000020000000001b000000000070000000000500000000003000000000160000000000e0000000001c0000000001a000000000210000000001f0000000000a0000000000d0000000000f0000000000a0000000001e00000000022000000000020000000001300000000025000000000060000000000b00000000007000000000170000000002100000000028000000000090000000000f000000000240000000001400000000010000000000080000000000400000000005000000000190000000000b00000000014000000000250000000001a00000000003000000000030000000000700000000022000000000110000000000e0000000000c000000000010000000002200000000026000000000070000000001f000000000140000000001a000000000230000000001c000000000010000000000e00000000026000000000210000000000500000000008000000000260000000002200000000006000000000260000000000a0000000000b0000000001a0000000001700000000025000000000050000000000d0000000001900000000002000000000240000000000600000000004000000000210000000001f00000000010000000000280000000001000000000021000000000230000000001800000000006000000000110000000001b0000000000d00000000028000000000090000000001d000000000270000000001d00000000017000000000080000000001e000000000010000000001800000000000000000000010000000000a000000000060000000000b00000000023000000000270000000000e0000000001c00000000025000000000220000000000f00000000013000000000160000000000b0000000000b000000000150000000000b000000000230000000001e0000000002400000000025), (41, 0xd000000000080000000000a000000000010000000001f000000000250000000000e0000000001a00000000021000000000100000000001700000000016000000000220000000000a00000000006000000000070000000001b000000000130000000001e00000000026000000000060000000000e0000000001600000000016000000000000000000000c00000000012000000000020000000000d00000000012000000000140000000000300000000000000000000250000000000f0000000000200000000022000000000130000000000b000000000280000000001e0000000001f0000000001e0000000000c0000000001600000000028000000000060000000001e00000000008000000000140000000000f00000000014000000000150000000002600000000026000000000200000000000b0000000001a0000000000300000000014000000000090000000000400000000018000000000060000000002300000000014000000000210000000001d00000000013000000000210000000000300000000010000000000180000000001a000000000050000000000a000000000260000000000600000000004000000000180000000001c000000000160000000001b000000000000000000000c0000000000c00000000009000000000250000000002700000000025000000000260000000001800000000020000000000110000000000b000000000200000000002300000000019000000000200000000001c000000000280000000001f000000000000000000001d0000000001800000000006000000000230000000002600000000009000000000060000000000d0000000002300000000008000000000170000000000300000000020000000000220000000000400000000023000000000030000000000e0000000000b0000000001e000000000200000000001d00000000010000000000070000000000400000000017000000000250000000002700000000021000000000130000000002500000000002000000000150000000001a0000000001200000000018000000000120000000001d000000000080000000001b000000000060000000001800000000000000000000150000000000b00000000022000000000220000000001900000000016000000000230000000000d000000000180000000001b0000000000e0000000001d0000000000400000000028000000000220000000002800000000000000000000240000000001e0000000000400000000028000000000090000000000b00000000024000000000100000000000100000000019000000000280000000000a00000000010000000000170000000001d0000000000c0000000002500000000028000000000240000000001600000000019000000000130000000000f00000000002000000000150000000000f00000000007000000000030000000000c0000000001f0000000001a0000000000f00000000020000000000050000000001e0000000002000000000017000000000220000000000e0000000001700000000013, 0xc000000000270000000001e000000000090000000000f000000000190000000002100000000005000000000060000000000e0000000000b0000000000200000000022000000000240000000000e0000000000a0000000001a0000000001c000000000210000000001f0000000002200000000010000000000280000000001c00000000019000000000100000000001d0000000000800000000015000000000220000000000300000000018000000000060000000001c00000000004000000000220000000000a00000000001000000000080000000000b0000000000d00000000025000000000260000000001100000000003000000000100000000002300000000006000000000200000000001c000000000190000000001e0000000001e00000000010000000000070000000001f0000000000000000000010000000000270000000000b0000000001c000000000130000000000c00000000010000000000070000000000e0000000002500000000011000000000190000000002800000000015000000000200000000000400000000020000000000190000000000e00000000019000000000240000000000c0000000001000000000020000000000150000000000a000000000120000000002300000000024000000000100000000000400000000017000000000090000000000b000000000280000000000f00000000000000000000060000000000b00000000027000000000070000000001a0000000000f000000000220000000001e0000000001d0000000001f0000000001b0000000001d000000000220000000002600000000014000000000210000000000c0000000002100000000019000000000170000000000f000000000080000000000f0000000000f0000000002000000000001000000000160000000000c000000000060000000002200000000000000000000060000000000300000000001000000000080000000001e000000000180000000001f000000000180000000000700000000021000000000230000000000a00000000019000000000240000000000900000000001000000000260000000000b00000000006000000000190000000001d000000000100000000001100000000023000000000050000000002300000000025000000000220000000001a00000000027000000000260000000000f0000000000b000000000200000000001400000000010000000000080000000001b00000000014000000000220000000002300000000005000000000280000000001a00000000016000000000020000000000b000000000250000000000f0000000001400000000002000000000210000000001a0000000000500000000021000000000050000000000c0000000000f000000000210000000001c0000000001400000000021000000000090000000000a0000000000c00000000019000000000050000000001c000000000100000000000500000000025000000000050000000000f000000000230000000001e00000000024000000000170000000000d0000000002500000000018)])
  ]⟩

private def e_211 : A115257H3.CertEntry :=
  ⟨211, 191, 23, 31, 56, [
    (1, 0x100000000000042, 0, []),
    (210, 0x100000000000081000000000000750000000000007f0000000000009300000000000083000000000000920000000000008d000000000000220000000000000f000000000000080000000000001f0000000000009d000000000000970000000000007c0000000000009d0000000000009b000000000000150000000000007b000000000000260000000000000000000000000017000000000000830000000000001500000000000005000000000000400000000000007a0000000000000d000000000000880000000000008b00000000000000000000000000b10000000000001c0000000000004a0000000000000800000000000008000000000000a2000000000000840000000000008d0000000000009c000000000000180000000000009900000000000054000000000000230000000000004a000000000000b3000000000000110000000000000200000000000059000000000000430000000000008d000000000000b6000000000000810000000000001a0000000000000d0000000000003b000000000000b50000000000008400000000000056000000000000bc000000000000a0000000000000a200000000000032000000000000640000000000007c000000000000220000000000004a000000000000a1000000000000810000000000009500000000000094000000000000520000000000009700000000000029000000000000110000000000008300000000000015000000000000ae0000000000001b0000000000000f000000000000b700000000000053000000000000400000000000001d00000000000072000000000000850000000000004b0000000000003400000000000060000000000000b2000000000000240000000000000d0000000000001b00000000000005000000000000370000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000086000000000000560000000000007e0000000000000f0000000000008e0000000000000b000000000000b6000000000000880000000000003c000000000000200000000000007c000000000000370000000000001f00000000000072000000000000370000000000002f000000000000540000000000006e00000000000098, 0x1d000000000000080000000000003400000000000066000000000000480000000000002b0000000000003900000000000062000000000000930000000000006d0000000000008f0000000000001300000000000087000000000000990000000000003a00000000000002000000000000600000000000006a000000000000a700000000000019000000000000ae000000000000b800000000000040000000000000590000000000008f00000000000087000000000000b6000000000000010000000000009300000000000021000000000000130000000000009c000000000000b2000000000000ba00000000000021000000000000780000000000005e00000000000016000000000000bb0000000000006000000000000040000000000000900000000000009d0000000000008e0000000000008000000000000084000000000000680000000000006a000000000000b000000000000044000000000000470000000000006e00000000000074000000000000790000000000000a0000000000001f0000000000005800000000000072000000000000ae000000000000070000000000002c00000000000045000000000000b800000000000015000000000000b30000000000008c0000000000001b000000000000600000000000000400000000000028000000000000030000000000007f000000000000940000000000005a00000000000021000000000000a3000000000000ad0000000000004b0000000000000f0000000000003d0000000000004c00000000000097000000000000270000000000005c000000000000a9000000000000a70000000000002d0000000000003f00000000000082000000000000990000000000000c0000000000008e0000000000002f00000000000022000000000000b40000000000004d00000000000048000000000000800000000000001b000000000000430000000000002a0000000000002b0000000000007f000000000000ac0000000000007a000000000000850000000000009f0000000000009700000000000040000000000000a2000000000000b90000000000009500000000000057000000000000b00000000000002f000000000000630000000000005d0000000000009b00000000000008000000000000430000000000009a0000000000009e00000000000000000000000000920000000000006100000000000071000000000000080000000000009500000000000071000000000000bc000000000000ba000000000000050000000000004300000000000050000000000000360000000000002100000000000042000000000000750000000000002900000000000008000000000000170000000000008b000000000000b800000000000098000000000000ba00000000000048000000000000560000000000005f000000000000a20000000000000900000000000055000000000000640000000000008700000000000044000000000000680000000000003200000000000066000000000000190000000000008d0000000000009e0000000000004e0000000000001c0000000000009b00000000000083000000000000350000000000003a000000000000890000000000006d00000000000014000000000000b5000000000000b2000000000000510000000000002300000000000033000000000000b10000000000000d0000000000002d0000000000004400000000000004000000000000a10000000000009700000000000082000000000000440000000000002e00000000000093000000000000790000000000004d0000000000005d00000000000052000000000000a500000000000088000000000000530000000000002d000000000000af000000000000530000000000009d0000000000007f000000000000320000000000009e000000000000a60000000000003e0000000000004e0000000000009c000000000000050000000000002c0000000000004500000000000020000000000000620000000000003e00000000000001, [(2, 0x920000000000007e0000000000000f0000000000009f000000000000530000000000002f00000000000068000000000000af00000000000013000000000000290000000000003e00000000000072000000000000970000000000003e000000000000150000000000005e000000000000030000000000000e00000000000048000000000000b100000000000066000000000000830000000000002c000000000000050000000000007500000000000002000000000000950000000000005100000000000059000000000000830000000000004f00000000000059000000000000580000000000008f0000000000004b00000000000030000000000000420000000000006d00000000000056000000000000720000000000005000000000000031000000000000b4000000000000b80000000000000a000000000000010000000000009000000000000015000000000000b3000000000000a9000000000000310000000000001a000000000000110000000000001e0000000000005f00000000000077000000000000560000000000003d00000000000013000000000000020000000000009f000000000000b100000000000086000000000000320000000000009300000000000098000000000000260000000000009f0000000000009f0000000000000c00000000000015000000000000340000000000001d000000000000950000000000005900000000000060000000000000a2000000000000100000000000005a000000000000a20000000000004b0000000000003d00000000000077000000000000290000000000000f000000000000970000000000001200000000000030000000000000ae000000000000a7000000000000620000000000009f000000000000090000000000002b00000000000024000000000000820000000000008d000000000000510000000000007d0000000000000e000000000000370000000000002e0000000000008b000000000000710000000000003600000000000055000000000000880000000000005900000000000055000000000000080000000000009b000000000000b40000000000006f0000000000008400000000000014000000000000270000000000002100000000000008000000000000b40000000000000100000000000031000000000000910000000000008b0000000000004d0000000000000c000000000000760000000000004d00000000000076000000000000a8000000000000b1000000000000ba00000000000000000000000000070000000000000c0000000000007f00000000000099000000000000110000000000009c0000000000006a000000000000380000000000006c000000000000830000000000005d0000000000005800000000000096000000000000a20000000000001f000000000000900000000000003d00000000000055000000000000a4000000000000980000000000003400000000000057000000000000310000000000009e000000000000bb0000000000000b0000000000001f000000000000470000000000009c00000000000050000000000000ad000000000000530000000000001f000000000000610000000000008f0000000000007d000000000000b9000000000000740000000000003500000000000043000000000000a800000000000081000000000000760000000000007d000000000000a700000000000019000000000000960000000000004400000000000092000000000000360000000000006600000000000076000000000000bb000000000000180000000000003b00000000000042000000000000840000000000008f000000000000b50000000000006a000000000000310000000000005a000000000000090000000000003b000000000000180000000000007500000000000060000000000000ab0000000000009d000000000000930000000000009a000000000000370000000000008300000000000084000000000000b0000000000000a7000000000000ac, 0x590000000000002000000000000071000000000000290000000000006900000000000088000000000000370000000000006600000000000044000000000000310000000000003e00000000000069000000000000940000000000002500000000000055000000000000b00000000000001c0000000000002b0000000000008d00000000000023000000000000520000000000003a0000000000008e0000000000001e00000000000011000000000000130000000000005c000000000000a400000000000021000000000000b400000000000068000000000000a20000000000000000000000000009000000000000650000000000002e0000000000000d00000000000016000000000000a80000000000003c0000000000005b0000000000000e0000000000004f0000000000008f0000000000002800000000000006000000000000310000000000009d00000000000014000000000000ac0000000000005100000000000062000000000000b9000000000000570000000000003b0000000000007900000000000085000000000000630000000000001600000000000081000000000000910000000000002b0000000000000c0000000000007d0000000000003f00000000000095000000000000330000000000005c0000000000005e000000000000620000000000003f00000000000018000000000000b2000000000000bb0000000000000e0000000000006e000000000000860000000000004900000000000076000000000000440000000000004f000000000000bb00000000000048000000000000230000000000001000000000000029000000000000790000000000000800000000000028000000000000ad00000000000083000000000000060000000000006c0000000000004a00000000000013000000000000520000000000006e00000000000072000000000000a200000000000038000000000000ba0000000000001a0000000000002b000000000000410000000000007a000000000000a70000000000008e000000000000700000000000002800000000000041000000000000a800000000000057000000000000940000000000000f00000000000019000000000000470000000000009e00000000000012000000000000670000000000005f000000000000a40000000000007a0000000000002e000000000000b80000000000008a0000000000007f00000000000020000000000000bc0000000000000800000000000063000000000000bb0000000000003b000000000000390000000000006b00000000000019000000000000bd000000000000a70000000000002e0000000000006e000000000000a10000000000002700000000000004000000000000b0000000000000370000000000005a00000000000071000000000000170000000000004d00000000000080000000000000ac00000000000059000000000000440000000000006f000000000000670000000000005900000000000033000000000000630000000000007200000000000051000000000000910000000000002700000000000005000000000000570000000000003a0000000000003900000000000080000000000000810000000000003e000000000000230000000000003300000000000006000000000000550000000000001f000000000000750000000000005500000000000007000000000000950000000000009b0000000000002e000000000000040000000000009f000000000000140000000000008400000000000048000000000000bd000000000000490000000000001d000000000000490000000000005c00000000000063000000000000a30000000000001100000000000038000000000000860000000000007e0000000000007c0000000000004d00000000000071000000000000680000000000008c0000000000009700000000000057000000000000620000000000007f00000000000017000000000000860000000000004e000000000000510000000000007300000000000048), (3, 0x7e000000000000100000000000005800000000000065000000000000a500000000000058000000000000ad0000000000005200000000000070000000000000290000000000001c0000000000006300000000000051000000000000ac0000000000000a000000000000880000000000003200000000000019000000000000ae000000000000bd000000000000420000000000001300000000000024000000000000bd000000000000630000000000003b000000000000a80000000000002f000000000000b10000000000008e0000000000008c00000000000033000000000000b90000000000004b000000000000480000000000003e000000000000ae0000000000009e000000000000b5000000000000630000000000005600000000000077000000000000280000000000007400000000000014000000000000910000000000005e000000000000280000000000009e00000000000043000000000000720000000000004200000000000025000000000000ba00000000000038000000000000670000000000005400000000000023000000000000b60000000000002d0000000000009e0000000000000d0000000000005d0000000000006c00000000000054000000000000b2000000000000660000000000008100000000000057000000000000760000000000003600000000000049000000000000010000000000005c0000000000008c0000000000006100000000000068000000000000b3000000000000620000000000003f0000000000002200000000000086000000000000a700000000000025000000000000110000000000004a0000000000009f0000000000007a0000000000007a00000000000020000000000000160000000000007c000000000000b50000000000003400000000000044000000000000350000000000003f0000000000007a00000000000026000000000000650000000000003c0000000000005b0000000000001d0000000000009b00000000000084000000000000b9000000000000b3000000000000a90000000000006e000000000000970000000000002800000000000020000000000000720000000000009200000000000054000000000000170000000000008b00000000000039000000000000040000000000000a00000000000033000000000000060000000000001e000000000000aa000000000000030000000000004c00000000000011000000000000b3000000000000bd0000000000004a000000000000ac000000000000250000000000000700000000000087000000000000500000000000000c0000000000009e00000000000072000000000000950000000000004b0000000000000e0000000000008e000000000000560000000000006300000000000023000000000000b80000000000000a00000000000001000000000000bc0000000000004000000000000083000000000000b800000000000034000000000000bd0000000000003f000000000000800000000000005500000000000003000000000000bd000000000000860000000000005c000000000000b3000000000000770000000000000b000000000000b80000000000002b00000000000052000000000000ab000000000000860000000000001800000000000008000000000000ab0000000000009500000000000030000000000000890000000000005000000000000075000000000000bd00000000000084000000000000b2000000000000710000000000009100000000000017000000000000b200000000000065000000000000af0000000000007000000000000088000000000000b700000000000074000000000000870000000000009f0000000000008900000000000034000000000000a1000000000000850000000000000f00000000000098000000000000490000000000004c0000000000009900000000000023000000000000740000000000007f00000000000026000000000000250000000000001f000000000000790000000000007f, 0x2b0000000000003600000000000046000000000000a40000000000002e000000000000830000000000001b00000000000061000000000000010000000000002b000000000000b500000000000093000000000000ab00000000000029000000000000ba000000000000a2000000000000ba000000000000650000000000006800000000000003000000000000b80000000000008600000000000040000000000000a200000000000005000000000000140000000000005800000000000020000000000000410000000000002d00000000000059000000000000010000000000004b0000000000009f0000000000002a000000000000310000000000006700000000000029000000000000170000000000001400000000000004000000000000a30000000000002e00000000000011000000000000500000000000003d0000000000008d0000000000005c0000000000008d0000000000005a00000000000078000000000000600000000000009e00000000000059000000000000be0000000000009b0000000000007c000000000000be0000000000003d0000000000008f000000000000b10000000000003f000000000000b3000000000000ac000000000000980000000000008200000000000024000000000000a6000000000000210000000000003c000000000000b9000000000000b1000000000000020000000000007400000000000082000000000000840000000000003c0000000000007c00000000000021000000000000ae0000000000009b000000000000b00000000000000700000000000019000000000000b200000000000025000000000000aa0000000000002b0000000000004f0000000000006700000000000047000000000000890000000000001d00000000000040000000000000950000000000000c0000000000000f0000000000000100000000000084000000000000b4000000000000b00000000000003c000000000000b6000000000000720000000000008a00000000000036000000000000ac00000000000072000000000000ab000000000000490000000000000000000000000014000000000000a20000000000001a0000000000002700000000000095000000000000ad0000000000001500000000000082000000000000720000000000001e000000000000200000000000002a0000000000002b000000000000b70000000000001b0000000000003c000000000000280000000000006f0000000000005b000000000000a600000000000052000000000000850000000000004e0000000000007a000000000000370000000000009a0000000000005e00000000000007000000000000430000000000000f0000000000001000000000000097000000000000b4000000000000ba000000000000b8000000000000390000000000001000000000000083000000000000890000000000008b0000000000005d000000000000830000000000006d000000000000970000000000002300000000000043000000000000480000000000000f0000000000006b0000000000009e00000000000089000000000000800000000000008600000000000028000000000000660000000000009d00000000000014000000000000bd00000000000045000000000000b80000000000002b000000000000860000000000007e0000000000000b000000000000030000000000000a00000000000034000000000000a40000000000003b00000000000031000000000000930000000000002e000000000000600000000000000b000000000000b800000000000027000000000000420000000000006a000000000000140000000000007a0000000000000b00000000000014000000000000b10000000000009200000000000023000000000000970000000000001b0000000000006c000000000000be0000000000009d0000000000002d000000000000400000000000002a000000000000810000000000004100000000000054000000000000450000000000005600000000000035), (5, 0xb20000000000002c000000000000b9000000000000ad000000000000a1000000000000b900000000000078000000000000b90000000000007900000000000000000000000000990000000000005a000000000000750000000000009f000000000000600000000000003a000000000000940000000000004a000000000000770000000000006a00000000000073000000000000af0000000000009c0000000000008b000000000000270000000000006f000000000000ad0000000000008900000000000049000000000000780000000000008d00000000000086000000000000b8000000000000320000000000006d000000000000040000000000004200000000000012000000000000a70000000000009900000000000015000000000000270000000000004b000000000000a700000000000057000000000000a900000000000052000000000000af00000000000019000000000000750000000000001c0000000000005e0000000000003e000000000000690000000000007f000000000000820000000000006100000000000071000000000000b10000000000007b0000000000006f000000000000300000000000007a000000000000aa0000000000008d000000000000a7000000000000a70000000000005100000000000073000000000000330000000000006f000000000000b40000000000005f0000000000004c0000000000000c000000000000970000000000004300000000000022000000000000ad0000000000003200000000000033000000000000120000000000005800000000000016000000000000060000000000005500000000000016000000000000980000000000001e0000000000007d000000000000860000000000006c00000000000025000000000000460000000000006a000000000000b5000000000000900000000000009600000000000002000000000000260000000000004a0000000000006e000000000000bd000000000000bc00000000000057000000000000860000000000007d000000000000390000000000001a000000000000ab0000000000006300000000000011000000000000ad0000000000009c0000000000003700000000000031000000000000b1000000000000820000000000003f0000000000000c0000000000006b000000000000990000000000008a0000000000000c000000000000750000000000008d0000000000005c000000000000ac0000000000002a000000000000910000000000001d00000000000053000000000000ae00000000000045000000000000ac0000000000003d000000000000ba00000000000066000000000000840000000000004c0000000000004000000000000050000000000000910000000000009c0000000000007000000000000084000000000000790000000000002a0000000000001b000000000000b200000000000014000000000000620000000000007c0000000000003700000000000043000000000000ae000000000000970000000000001e0000000000008f00000000000077000000000000870000000000002d0000000000002e0000000000005b000000000000b20000000000004d0000000000005b0000000000002b00000000000054000000000000540000000000004c0000000000001300000000000034000000000000300000000000000700000000000024000000000000600000000000002300000000000027000000000000a60000000000004c0000000000001000000000000003000000000000650000000000005b0000000000008b0000000000004b0000000000003700000000000077000000000000690000000000000e00000000000068000000000000530000000000004a000000000000b60000000000008f000000000000390000000000007a0000000000005c00000000000022000000000000670000000000003c0000000000003200000000000094000000000000720000000000000500000000000083000000000000a500000000000008, 0x9b000000000000b7000000000000950000000000008b000000000000a9000000000000b6000000000000ba00000000000099000000000000b70000000000004b000000000000ad0000000000001f0000000000001000000000000039000000000000a40000000000002e000000000000480000000000004700000000000095000000000000a200000000000022000000000000240000000000005c0000000000000000000000000044000000000000b10000000000005c00000000000053000000000000460000000000009600000000000097000000000000960000000000001c000000000000100000000000006700000000000055000000000000a0000000000000900000000000008c0000000000008f0000000000002d000000000000b600000000000040000000000000af000000000000790000000000007c00000000000001000000000000ab0000000000007500000000000099000000000000740000000000001200000000000059000000000000660000000000000d000000000000a1000000000000670000000000005c0000000000006f0000000000009e0000000000004e000000000000a3000000000000bd0000000000009f0000000000006a0000000000002a00000000000024000000000000ba0000000000009c000000000000b7000000000000a5000000000000630000000000009f0000000000008e000000000000760000000000001f0000000000000b0000000000009200000000000066000000000000410000000000008e000000000000ba000000000000880000000000005a0000000000005a000000000000230000000000005b000000000000430000000000009300000000000053000000000000a70000000000004700000000000060000000000000160000000000002e000000000000220000000000005f0000000000006e000000000000b1000000000000bd00000000000052000000000000b10000000000009d00000000000015000000000000ab000000000000b90000000000001400000000000015000000000000140000000000008f0000000000009f00000000000014000000000000770000000000001e000000000000aa0000000000007f000000000000a1000000000000b30000000000002a0000000000006500000000000014000000000000500000000000006400000000000078000000000000060000000000005e000000000000a10000000000002600000000000032000000000000b10000000000002700000000000051000000000000a50000000000004f0000000000000900000000000069000000000000030000000000008900000000000094000000000000b90000000000008a00000000000044000000000000940000000000008c0000000000002d000000000000be000000000000370000000000008f000000000000970000000000002500000000000054000000000000ae00000000000072000000000000300000000000002f000000000000260000000000006f0000000000005e0000000000007000000000000030000000000000b1000000000000b10000000000005e000000000000690000000000008400000000000092000000000000110000000000005000000000000031000000000000ad0000000000002e00000000000028000000000000af00000000000091000000000000550000000000001000000000000014000000000000710000000000005c0000000000008a00000000000023000000000000200000000000006e0000000000008e0000000000005e000000000000be000000000000b500000000000038000000000000210000000000007500000000000072000000000000920000000000005b000000000000210000000000004100000000000026000000000000630000000000000200000000000086000000000000a70000000000001d000000000000040000000000002100000000000072000000000000510000000000001a000000000000ae000000000000380000000000000600000000000068), (7, 0x88000000000000a8000000000000100000000000000d0000000000002f00000000000007000000000000480000000000008e0000000000005b000000000000a70000000000008200000000000064000000000000ac000000000000410000000000000d000000000000310000000000004d0000000000001300000000000047000000000000690000000000008a0000000000008f000000000000250000000000005500000000000047000000000000b30000000000006500000000000066000000000000bc00000000000042000000000000180000000000002a0000000000001e000000000000a2000000000000360000000000000b000000000000b400000000000045000000000000150000000000006d00000000000070000000000000ba000000000000a00000000000005d000000000000930000000000008e000000000000af0000000000008a0000000000003a0000000000008300000000000051000000000000750000000000006a0000000000000c000000000000000000000000000e00000000000012000000000000800000000000003e000000000000710000000000002b0000000000006e00000000000006000000000000b40000000000004300000000000028000000000000970000000000008b0000000000003f0000000000002700000000000025000000000000bd000000000000a1000000000000b500000000000057000000000000890000000000005b000000000000710000000000001f000000000000b300000000000031000000000000a500000000000054000000000000490000000000000c000000000000ba00000000000031000000000000330000000000001e000000000000b40000000000001f000000000000990000000000002d00000000000067000000000000930000000000000b000000000000160000000000008f0000000000004e0000000000003a000000000000870000000000009f0000000000001e0000000000004e000000000000830000000000005c00000000000004000000000000ab0000000000006e00000000000043000000000000bb000000000000b1000000000000130000000000007a000000000000750000000000004e0000000000002e000000000000590000000000007d000000000000420000000000008f00000000000083000000000000b600000000000027000000000000340000000000008500000000000021000000000000580000000000002e0000000000009f0000000000009700000000000070000000000000b80000000000002100000000000068000000000000950000000000008f000000000000b10000000000005c00000000000020000000000000a50000000000009e00000000000012000000000000860000000000002c000000000000b00000000000008e0000000000006e000000000000690000000000005b000000000000940000000000002e0000000000007e0000000000006000000000000087000000000000220000000000009800000000000082000000000000b1000000000000960000000000005d000000000000a7000000000000230000000000004b0000000000004800000000000055000000000000050000000000009c0000000000003500000000000097000000000000100000000000005b000000000000100000000000005b0000000000004700000000000036000000000000330000000000004f0000000000008200000000000061000000000000b8000000000000380000000000006800000000000092000000000000be0000000000001b0000000000001e0000000000008c0000000000009200000000000079000000000000910000000000001100000000000033000000000000a600000000000092000000000000940000000000006d0000000000006f0000000000000900000000000065000000000000ba0000000000009d0000000000004a0000000000009a0000000000009c0000000000008b000000000000800000000000006900000000000056, 0x2f00000000000015000000000000030000000000008a000000000000a9000000000000780000000000006c000000000000330000000000007900000000000041000000000000030000000000000000000000000037000000000000be000000000000ba000000000000ba000000000000410000000000009b000000000000bc0000000000004000000000000085000000000000640000000000002e0000000000009b0000000000002e00000000000012000000000000a4000000000000530000000000008c0000000000000400000000000068000000000000630000000000006d00000000000025000000000000140000000000006f000000000000ab0000000000002d000000000000920000000000007600000000000063000000000000300000000000001a0000000000006100000000000023000000000000620000000000003e000000000000300000000000009d0000000000001600000000000028000000000000620000000000004d0000000000000f00000000000003000000000000be0000000000008b00000000000061000000000000a5000000000000070000000000001e000000000000420000000000000b0000000000004b00000000000097000000000000bb0000000000004e000000000000a6000000000000b40000000000009a0000000000003e0000000000001700000000000064000000000000ac0000000000006d000000000000090000000000000b000000000000aa000000000000140000000000009400000000000083000000000000130000000000007300000000000063000000000000630000000000001f0000000000007e0000000000005b0000000000006d0000000000005f000000000000bd000000000000390000000000001c0000000000007e0000000000003e000000000000750000000000009800000000000062000000000000a40000000000008b000000000000710000000000008d00000000000086000000000000440000000000002b0000000000006a000000000000a7000000000000330000000000001f000000000000b70000000000008c000000000000110000000000008d000000000000700000000000009d000000000000b30000000000009800000000000030000000000000680000000000000c00000000000020000000000000a40000000000009a0000000000003e0000000000007d0000000000002c000000000000380000000000002200000000000003000000000000440000000000004b0000000000006b000000000000790000000000009b000000000000660000000000004000000000000094000000000000120000000000001b00000000000082000000000000b90000000000003d00000000000089000000000000520000000000005d0000000000002b0000000000001100000000000037000000000000840000000000003e000000000000910000000000002000000000000009000000000000370000000000001b00000000000024000000000000670000000000006b0000000000002d000000000000740000000000000400000000000080000000000000bd0000000000003800000000000059000000000000bd0000000000006d0000000000008e0000000000001e00000000000075000000000000270000000000002400000000000034000000000000310000000000006d0000000000004b000000000000730000000000005b000000000000150000000000000c000000000000420000000000002e0000000000002a0000000000005400000000000001000000000000430000000000004b0000000000005b00000000000024000000000000b800000000000069000000000000490000000000002000000000000021000000000000310000000000004b00000000000029000000000000450000000000001200000000000063000000000000870000000000006b0000000000005a0000000000004a00000000000040000000000000a10000000000009f000000000000b20000000000005b000000000000a6)])
  ]⟩

private def e_213 : A115257H3.CertEntry :=
  ⟨213, 23, 17, 22, 40, [
    (2, 0x100000000110000000012, 0x60000000001, [(2, 0x12, 0x90000000013)]),
    (2, 0x1000000000a0000000004, 0xd0000000001, [(2, 0xc, 0x60000000007)]),
    (4, 0x1000000000f000000000f000000000f000000000f, 0x4000000000300000000080000000001, [(2, 0x1200000000110000000013, 0x400000000000000000008000000000f)]),
    (8, 0x1000000001500000000070000000004000000000e0000000014000000000b00000000100000000011, 0x1000000000f000000000b00000000140000000016000000001400000000020000000001, [(2, 0x80000000003000000000d000000000c000000001000000000060000000011, 0x110000000010000000000c000000000d00000000040000000005000000000b0000000003)]),
    (197, 0x1000000000a000000001500000000060000000003000000001100000000060000000001000000000f0000000011000000000e00000000030000000014000000000600000000060000000011000000000c0000000006000000000a0000000007000000000300000000160000000014000000000700000000090000000004000000001000000000020000000009000000000d0000000002000000000c0000000016000000001000000000010000000008000000000d0000000000000000000c000000000100000000040000000003000000001200000000040000000001000000000200000000020000000014000000000d000000000c00000000010000000016000000001200000000130000000004000000001300000000080000000004000000001400000000080000000004000000000a000000000500000000000000000003000000000d000000000600000000090000000002000000000c0000000013000000001300000000000000000010000000000f000000000c000000000900000000110000000005000000000c00000000160000000000000000001000000000160000000011000000000c000000000e000000001500000000130000000009000000000200000000100000000014000000000d000000001100000000050000000007000000001100000000040000000015000000001600000000020000000008000000000f000000000c0000000002000000000700000000040000000000000000000e0000000001000000000c00000000080000000006000000000d000000000e00000000140000000009000000001500000000090000000001000000000e000000000100000000040000000009000000000800000000070000000010000000000f0000000015000000000a00000000050000000000000000000400000000070000000006000000001200000000160000000014000000000a00000000070000000011000000000d0000000011000000000e00000000150000000008000000000700000000100000000009000000000c000000000500000000100000000004000000000200000000080000000004000000000600000000120000000009000000000d0000000004000000000e00000000140000000011000000000f00000000110000000015000000001500000000060000000015000000000e000000001400000000120000000006000000000e0000000014000000001500000000080000000002000000000f000000001100000000130000000005000000000e0000000005000000000200000000090000000011000000000500000000070000000006000000000b000000000f000000000c000000000100000000030000000003, 0x20000000015000000000a00000000050000000007000000000e00000000130000000009000000001300000000080000000013000000000d000000000a000000000a000000001100000000100000000006000000000d0000000005000000000d000000001300000000030000000003000000000500000000050000000014000000001200000000130000000002000000000b000000000b0000000008000000000a0000000002000000000a0000000004000000000f000000001300000000090000000009000000000a0000000009000000000f00000000080000000001000000000d000000000c00000000040000000011000000000c0000000009000000000d000000000e0000000005000000000e0000000004000000000b000000000f00000000070000000007000000000a000000000d0000000009000000000d0000000015000000000700000000150000000009000000000e0000000005000000000900000000060000000016000000000b00000000030000000007000000001200000000050000000008000000000a0000000004000000000100000000010000000013000000000c000000000a000000001600000000130000000002000000000e0000000002000000000c000000000f000000001500000000000000000014000000001100000000030000000014000000000900000000120000000005000000000a000000001500000000010000000005000000000c000000000a0000000014000000000a0000000009000000001200000000140000000016000000000a000000000d000000000f000000001500000000110000000013000000000d0000000002000000000b00000000110000000015000000001000000000060000000012000000000e00000000040000000002000000000b000000000e0000000005000000000f00000000050000000002000000001400000000160000000012000000000a000000000a000000000800000000150000000001000000000c0000000000000000000100000000000000000014000000000800000000090000000004000000000e00000000120000000016000000000b0000000014000000000100000000120000000009000000000500000000110000000008000000000b0000000005000000000f0000000010000000000f0000000001000000001600000000010000000014000000000000000000040000000004000000000b0000000015000000000f0000000000000000001500000000060000000009000000000a000000001200000000000000000010000000000d0000000005000000000000000000100000000003000000000c000000000a000000000d0000000001, [(197, 0x2000000000c00000000030000000006000000000a0000000009000000000a0000000003000000001100000000130000000011000000000d0000000005000000000e000000000d000000000c00000000050000000014000000000a0000000010000000000800000000020000000008, 0x15000000000e00000000130000000016000000001300000000160000000004000000000b000000000300000000140000000013000000000000000000030000000009000000000600000000010000000000000000001400000000110000000013000000000700000000130000000000000000000e00000000110000000007000000000c000000000b000000000b0000000002000000000f00000000040000000005000000000200000000110000000009000000000a000000000400000000140000000003000000000c0000000011000000000800000000120000000005000000000f00000000110000000012000000001000000000160000000004000000001400000000100000000006000000000e0000000002000000000d00000000070000000005000000000b000000000300000000080000000001000000000c0000000014000000001000000000090000000002000000000100000000100000000002000000000d000000000c00000000040000000006000000000a000000000f00000000040000000002000000000900000000070000000014000000000500000000040000000009000000000900000000070000000000000000000e000000000900000000120000000004000000000e00000000110000000015000000000e00000000040000000007000000001600000000000000000007000000000b0000000000000000000500000000100000000004000000000b00000000000000000003000000000d000000001200000000150000000013000000000c0000000001000000000900000000140000000010000000000b000000001300000000040000000012000000000f0000000015000000000f00000000160000000007000000000f0000000013000000000e000000000800000000070000000003000000000a00000000070000000000000000001600000000090000000015000000000500000000000000000006000000000d000000001000000000160000000006000000000c000000000c000000000c0000000013000000000f0000000009000000000f000000000b0000000001000000000700000000110000000010000000000b00000000070000000005000000000f0000000003000000000c0000000004000000001200000000110000000012000000001300000000020000000014000000000d000000000f000000000f00000000110000000009000000000500000000050000000007000000000400000000150000000013000000000400000000020000000014000000000200000000020000000016000000000a000000000c000000000c0000000007000000001500000000000000000009000000000f0000000007)])
  ]⟩

private def e_215 : A115257H3.CertEntry :=
  ⟨215, 577, 27, 37, 64, [
    (2, 0x100000000000000ed00000000000001c7, 0x1540000000000000001, [(2, 0x1d9, 0x20d00000000000000b9)]),
    (14, 0x100000000000000f1000000000000019e000000000000016e000000000000000400000000000001c8000000000000023100000000000001e7000000000000019300000000000000d1000000000000014100000000000001ee00000000000001580000000000000116000000000000017c, 0x1db000000000000008500000000000000bc00000000000000c9000000000000003a00000000000000e300000000000001940000000000000165000000000000009a00000000000000910000000000000027000000000000022000000000000001500000000000000001, [(2, 0xc000000000000011d000000000000022b000000000000008b0000000000000172000000000000001600000000000001e600000000000001d10000000000000226000000000000000e0000000000000107000000000000012c0000000000000008, 0x1b40000000000000120000000000000015b000000000000007d00000000000000040000000000000232000000000000021e00000000000001ac00000000000001a200000000000000f1000000000000002c0000000000000214000000000000004a00000000000001ae), (7, 0x3000000000000001f8000000000000006e000000000000007300000000000001420000000000000126000000000000002e0000000000000180000000000000019400000000000000d400000000000001fd000000000000019e0000000000000195, 0xf500000000000000bf000000000000020500000000000001f800000000000001d9000000000000003f0000000000000060000000000000002700000000000000630000000000000027000000000000018500000000000002320000000000000215000000000000006c)]),
    (36, 0x100000000000001c000000000000000bd00000000000000e500000000000000a2000000000000013a00000000000001a1000000000000020100000000000001f7000000000000017500000000000001f700000000000000dd00000000000000a300000000000000b300000000000000b2000000000000009c00000000000002150000000000000157000000000000014500000000000000ef000000000000008300000000000001f9000000000000012100000000000000b5000000000000023b00000000000000b0000000000000015d000000000000015800000000000000a5000000000000022600000000000000b100000000000001190000000000000226000000000000011d0000000000000186000000000000000d0000000000000015, 0x2150000000000000135000000000000017c000000000000023000000000000000dc000000000000011d00000000000000bb00000000000000b0000000000000013d0000000000000173000000000000017400000000000000680000000000000117000000000000016b000000000000005f00000000000000580000000000000038000000000000005b00000000000001be000000000000003a00000000000000040000000000000191000000000000003b000000000000017000000000000000cb00000000000001b0000000000000013100000000000001dd00000000000000c8000000000000010f000000000000003000000000000000b1000000000000012f000000000000012800000000000000810000000000000001, [(2, 0x39000000000000002a0000000000000172000000000000016f00000000000001610000000000000185000000000000001f00000000000000d800000000000000a6000000000000001d00000000000001e900000000000000d0000000000000016f000000000000012f000000000000007700000000000000320000000000000087000000000000013400000000000001d700000000000000840000000000000162000000000000022a000000000000000c00000000000000e800000000000000e4000000000000014600000000000001a600000000000000af00000000000000cd0000000000000072000000000000009b0000000000000020000000000000003600000000000002350000000000000210, 0x9200000000000000cd00000000000000ab0000000000000006000000000000006f0000000000000087000000000000019800000000000001e50000000000000230000000000000001b000000000000011300000000000000ca000000000000004e0000000000000048000000000000022e00000000000001790000000000000017000000000000023100000000000001b6000000000000022300000000000001fa00000000000000f700000000000000cd000000000000013600000000000000b100000000000001e3000000000000014a00000000000000e300000000000000ba000000000000004700000000000001ea0000000000000007000000000000017f00000000000000440000000000000238000000000000023f), (3, 0xf200000000000001ef00000000000000b50000000000000205000000000000005c000000000000002400000000000000a9000000000000005f000000000000009800000000000001eb0000000000000073000000000000009c000000000000023200000000000000d600000000000001e7000000000000006d0000000000000085000000000000021e0000000000000060000000000000007e00000000000000dd0000000000000053000000000000014900000000000000d900000000000001fe00000000000001c300000000000000c9000000000000014e000000000000006200000000000000df00000000000000680000000000000166000000000000001d00000000000002240000000000000229, 0x15000000000000006500000000000000c8000000000000010400000000000000de000000000000008f000000000000017800000000000000da00000000000000c900000000000000ab00000000000001be00000000000000fb0000000000000042000000000000001f000000000000020200000000000001ef00000000000001b6000000000000018f000000000000017900000000000000e700000000000001f7000000000000012a00000000000000e300000000000001c800000000000001430000000000000164000000000000013500000000000001480000000000000230000000000000018b000000000000001700000000000001ab000000000000015200000000000001c000000000000001ba00000000000000b2)]),
    (163, 0x100000000000000e800000000000001c200000000000001d200000000000000f5000000000000016e0000000000000189000000000000010d0000000000000014000000000000006b000000000000021a000000000000007f0000000000000147000000000000006f0000000000000026000000000000000d00000000000000e6000000000000023100000000000001d7000000000000000f00000000000000a200000000000000a500000000000001cd000000000000000a000000000000023e000000000000010f0000000000000062000000000000019c0000000000000142000000000000005a0000000000000090000000000000002000000000000000400000000000000030000000000000020100000000000000e400000000000001ff000000000000006e00000000000000a50000000000000232000000000000017a00000000000001160000000000000228000000000000009b00000000000001fd000000000000008800000000000000ce000000000000022300000000000001bc00000000000000f200000000000001110000000000000119000000000000000000000000000000f800000000000001f10000000000000141000000000000006a00000000000000d40000000000000124000000000000012100000000000001f9000000000000019700000000000001600000000000000156000000000000019e00000000000001f0000000000000022e00000000000000950000000000000043000000000000015500000000000000c300000000000001a00000000000000180000000000000004400000000000000630000000000000095000000000000014800000000000000a4000000000000001200000000000001b20000000000000096000000000000012e000000000000014f000000000000013d000000000000002700000000000001a20000000000000162000000000000021600000000000001da000000000000021e00000000000001ef000000000000010e0000000000000207000000000000021900000000000001ae000000000000018d000000000000003c000000000000010c000000000000015500000000000001b000000000000001dc00000000000001940000000000000175000000000000016e00000000000001c200000000000000b700000000000000f900000000000001c700000000000000e7000000000000010f000000000000023200000000000002070000000000000044000000000000002f000000000000008700000000000001f80000000000000195000000000000004e0000000000000063000000000000011c00000000000001d8000000000000010c000000000000012a0000000000000005000000000000016000000000000001d0000000000000020500000000000000470000000000000093000000000000008e000000000000018300000000000000c2000000000000019800000000000001c100000000000001060000000000000136000000000000001000000000000001c3000000000000022d00000000000000f2000000000000018f000000000000023500000000000000b000000000000001730000000000000134000000000000023000000000000000bf0000000000000059000000000000017a000000000000016900000000000001bf00000000000000950000000000000205000000000000019a000000000000021700000000000001490000000000000152000000000000014b000000000000010400000000000000aa000000000000008e00000000000001530000000000000062000000000000004f, 0x9f000000000000012f000000000000005e00000000000000e700000000000001eb000000000000005f0000000000000101000000000000002b00000000000001b3000000000000005f000000000000019000000000000001a900000000000000ee0000000000000158000000000000017e000000000000008800000000000001c5000000000000003a0000000000000098000000000000023a00000000000000f200000000000001bd00000000000000b500000000000000d0000000000000008300000000000001a500000000000000cc000000000000000100000000000001fe000000000000022200000000000001250000000000000185000000000000007a00000000000001f20000000000000197000000000000021a000000000000004900000000000000db000000000000008b000000000000022400000000000000e7000000000000020900000000000000fd00000000000000cc0000000000000222000000000000009c000000000000007a0000000000000098000000000000015200000000000001ef00000000000000ff00000000000002320000000000000201000000000000005600000000000000e9000000000000011300000000000000750000000000000157000000000000013f00000000000000600000000000000040000000000000007500000000000001ee00000000000000740000000000000012000000000000010900000000000001fd0000000000000224000000000000014d0000000000000221000000000000002b000000000000005a00000000000000ae000000000000016f00000000000000d100000000000001df000000000000020c00000000000001dc0000000000000224000000000000003f00000000000000c5000000000000017a000000000000017d000000000000002600000000000001ea000000000000011500000000000000e3000000000000006d000000000000011400000000000001b4000000000000008d0000000000000184000000000000019000000000000001dc00000000000000e10000000000000007000000000000010e00000000000001aa000000000000019000000000000000e9000000000000006d000000000000008b00000000000000c500000000000001d000000000000001a6000000000000010300000000000001ef0000000000000075000000000000018200000000000001f1000000000000018e000000000000014100000000000000de0000000000000184000000000000014400000000000000a400000000000000e600000000000001500000000000000214000000000000011800000000000001f300000000000001090000000000000010000000000000004d00000000000000fa000000000000009c000000000000001800000000000001a0000000000000002a0000000000000144000000000000012d0000000000000157000000000000013900000000000001240000000000000180000000000000009f00000000000002250000000000000086000000000000000800000000000001b500000000000000bf00000000000001c500000000000001f200000000000001ac000000000000007a000000000000003a000000000000013e000000000000014700000000000000610000000000000202000000000000010900000000000000ee000000000000007d00000000000001d5000000000000013d00000000000000ee000000000000004700000000000000800000000000000221000000000000012f000000000000012200000000000001590000000000000001, [(163, 0x1ae00000000000001e400000000000001cf0000000000000071000000000000011b0000000000000236000000000000016300000000000001a4000000000000011200000000000001f500000000000001ca00000000000001090000000000000071000000000000015b0000000000000165000000000000022400000000000000d6000000000000019600000000000001a800000000000001de00000000000000de0000000000000031000000000000012c00000000000000ce000000000000007d0000000000000192000000000000022f000000000000015f000000000000005b000000000000007c00000000000001c9000000000000012c00000000000000d600000000000001b80000000000000125000000000000021f000000000000008e0000000000000101000000000000004700000000000001cb0000000000000021000000000000009e0000000000000232000000000000016100000000000001fa00000000000000d800000000000001480000000000000048000000000000020200000000000001ad000000000000015100000000000001250000000000000109000000000000014d00000000000000cf00000000000001a80000000000000146000000000000012a000000000000003f000000000000019c000000000000007000000000000001a0000000000000017c000000000000005d00000000000001b6000000000000023800000000000000df00000000000000c4000000000000014500000000000001d90000000000000029000000000000019500000000000001000000000000000078000000000000010600000000000000c500000000000000c2000000000000017600000000000000da000000000000004700000000000000fd000000000000000f000000000000011b000000000000013900000000000001ed0000000000000065000000000000007c0000000000000195000000000000002f0000000000000173000000000000016800000000000001af00000000000001c300000000000000ce00000000000000d2000000000000017400000000000000f000000000000000920000000000000117000000000000014a00000000000001d7000000000000007a000000000000010f000000000000012c000000000000012d00000000000000de000000000000020000000000000000190000000000000232000000000000005700000000000001e6000000000000015c00000000000000ce0000000000000100000000000000013700000000000000fc000000000000014a000000000000005f0000000000000053000000000000019200000000000002100000000000000202000000000000004f0000000000000048000000000000020600000000000000e70000000000000040000000000000004500000000000001c8000000000000001c0000000000000011000000000000019b000000000000023e000000000000009000000000000000ef000000000000017400000000000000f3000000000000001900000000000000aa00000000000001cb0000000000000042000000000000010b00000000000000bc0000000000000173000000000000014f00000000000001f9000000000000008b000000000000011c00000000000001a200000000000001640000000000000018000000000000006c00000000000001010000000000000083000000000000011f00000000000001c50000000000000215000000000000020700000000000001300000000000000128000000000000008500000000000001a6, 0x85000000000000000c00000000000000dc0000000000000032000000000000011000000000000001a9000000000000007f00000000000000fd0000000000000010000000000000020d000000000000022b000000000000017f000000000000011e000000000000000c00000000000001c100000000000000370000000000000175000000000000007900000000000001ef0000000000000125000000000000018f000000000000008c00000000000000f0000000000000011f000000000000001300000000000001e900000000000000ca000000000000018c00000000000001ba00000000000001e30000000000000071000000000000001900000000000000fe0000000000000014000000000000022600000000000002110000000000000190000000000000010c0000000000000228000000000000009d00000000000000260000000000000073000000000000007b00000000000001720000000000000134000000000000010700000000000001c9000000000000012800000000000001fd00000000000000cb000000000000000b000000000000007500000000000000a6000000000000013a0000000000000052000000000000012000000000000000f0000000000000008b00000000000000c400000000000001b30000000000000019000000000000016400000000000000ba0000000000000227000000000000008c000000000000004200000000000001f70000000000000198000000000000002d000000000000020e000000000000001000000000000001cc00000000000001990000000000000137000000000000002d000000000000011e000000000000016300000000000000c70000000000000161000000000000019800000000000001f900000000000001c900000000000000c0000000000000023a0000000000000189000000000000011e000000000000002d00000000000001b300000000000001aa00000000000000f200000000000000b2000000000000003a000000000000015500000000000001c600000000000001ce0000000000000017000000000000011200000000000001f900000000000000d400000000000000ce000000000000015a00000000000000230000000000000024000000000000014100000000000000e3000000000000001e00000000000000360000000000000001000000000000013f000000000000015b0000000000000234000000000000016b0000000000000101000000000000021c00000000000001bb00000000000000da0000000000000113000000000000012a00000000000000ba00000000000000ed00000000000000c40000000000000084000000000000004d00000000000000bd00000000000000ae000000000000004a00000000000000f500000000000000a50000000000000106000000000000011b000000000000005c00000000000001b600000000000001f9000000000000004d000000000000015e00000000000001ac00000000000000ca00000000000000320000000000000094000000000000001c0000000000000167000000000000011d000000000000011300000000000001c0000000000000019200000000000000210000000000000235000000000000018700000000000001df000000000000016f00000000000001d300000000000001d400000000000000be000000000000020e00000000000000f10000000000000203000000000000014d00000000000002120000000000000034000000000000004400000000000000e900000000000000570000000000000044)])
  ]⟩

private def e_217 : A115257H3.CertEntry :=
  ⟨217, 601, 27, 37, 64, [
    (4, 0x1000000000000004800000000000000ad000000000000010100000000000000c5, 0x24c00000000000000cb00000000000002110000000000000001, [(2, 0x48000000000000000300000000000001c7, 0x23200000000000002460000000000000124000000000000009a)]),
    (16, 0x1000000000000006d0000000000000245000000000000021600000000000001f2000000000000010e00000000000001fa000000000000009b0000000000000015000000000000006a000000000000021900000000000001050000000000000194000000000000002e00000000000000b500000000000000ae000000000000014c, 0x87000000000000017f00000000000000a1000000000000015100000000000001870000000000000205000000000000021c00000000000000e900000000000002210000000000000103000000000000005d00000000000001e4000000000000002800000000000001e200000000000001ec0000000000000001, [(2, 0x53000000000000021a000000000000012100000000000000d6000000000000001d000000000000001e0000000000000028000000000000018c000000000000007d0000000000000235000000000000001200000000000000bf000000000000007200000000000001580000000000000078, 0x1d4000000000000012c00000000000001de000000000000006d000000000000014b000000000000019500000000000000e20000000000000102000000000000012c000000000000024900000000000001d80000000000000153000000000000001400000000000001f600000000000001f000000000000000b4)]),
    (26, 0x10000000000000242000000000000014800000000000000d2000000000000007700000000000001bd00000000000002430000000000000134000000000000014b000000000000015400000000000000f800000000000001ac000000000000009600000000000000c6000000000000009f00000000000001ab00000000000001a4000000000000007a00000000000000d50000000000000011000000000000002b0000000000000169000000000000013e00000000000001470000000000000118000000000000005200000000000001fc, 0x17100000000000001270000000000000082000000000000010300000000000000e6000000000000024700000000000001e6000000000000005700000000000000dd000000000000015e0000000000000186000000000000023e000000000000007f00000000000001b1000000000000001a000000000000006e000000000000005300000000000000b90000000000000183000000000000007b000000000000021e000000000000009400000000000001db00000000000000c900000000000000170000000000000001, [(2, 0x15000000000000011a00000000000001990000000000000151000000000000020100000000000000de00000000000001ac00000000000000be000000000000005800000000000000d80000000000000017000000000000001c00000000000000a30000000000000101000000000000017800000000000000f8000000000000014600000000000001cc0000000000000077000000000000016500000000000000a10000000000000168000000000000013000000000000000630000000000000209, 0x1d90000000000000015000000000000014100000000000001b2000000000000017700000000000001e40000000000000225000000000000002d0000000000000167000000000000002b000000000000004200000000000001fc0000000000000037000000000000005f00000000000001f300000000000001f0000000000000016a000000000000011b000000000000005d00000000000000a20000000000000250000000000000025800000000000000e80000000000000048000000000000019400000000000000cf), (13, 0x236000000000000001c0000000000000158000000000000019300000000000001490000000000000103000000000000012100000000000000de00000000000001e400000000000000ea00000000000000e60000000000000195000000000000019e00000000000001a2000000000000003c000000000000015100000000000002290000000000000254000000000000008e00000000000001f700000000000002270000000000000093000000000000011f00000000000001f00000000000000045, 0x2a000000000000001f00000000000001a700000000000001c40000000000000148000000000000013f000000000000018000000000000000e3000000000000002c00000000000001b8000000000000015600000000000001bb0000000000000034000000000000012600000000000001560000000000000252000000000000004900000000000001fc000000000000024c00000000000001580000000000000025000000000000008a000000000000012300000000000000e000000000000001c90000000000000064)]),
    (30, 0x100000000000001a5000000000000023c0000000000000029000000000000005600000000000000cc0000000000000001000000000000018b0000000000000115000000000000018300000000000002380000000000000114000000000000012d0000000000000236000000000000012c0000000000000224000000000000023b0000000000000253000000000000007900000000000001e3000000000000009b00000000000001fe0000000000000007000000000000006400000000000000c10000000000000079000000000000022f000000000000020100000000000001870000000000000192000000000000019e, 0x1e7000000000000008a000000000000001700000000000000aa00000000000000a9000000000000000600000000000001a700000000000000f200000000000001860000000000000057000000000000004e0000000000000065000000000000021c000000000000000d000000000000004300000000000000bc0000000000000073000000000000000700000000000000f100000000000001ad00000000000000f600000000000000aa00000000000000b90000000000000236000000000000005c00000000000001b8000000000000004e000000000000024000000000000000b40000000000000001, [(2, 0x13c00000000000001d000000000000001ba000000000000014700000000000000f700000000000001e800000000000001f2000000000000009300000000000000b1000000000000002e000000000000016500000000000002550000000000000132000000000000024600000000000001030000000000000206000000000000025300000000000000820000000000000075000000000000022f0000000000000099000000000000009300000000000001e1000000000000017f000000000000005500000000000000f5000000000000004e0000000000000044000000000000024b, 0x10000000000000001ea000000000000010700000000000000b2000000000000012300000000000000ef00000000000001be000000000000002e00000000000001780000000000000125000000000000013c00000000000000d0000000000000009a00000000000001d0000000000000019700000000000001bb0000000000000197000000000000002500000000000000750000000000000255000000000000019a0000000000000007000000000000019e0000000000000224000000000000016f0000000000000098000000000000016500000000000001c8000000000000017800000000000000ab), (3, 0xc7000000000000014600000000000000fc00000000000001de000000000000004e00000000000000f500000000000000a80000000000000163000000000000009a00000000000001ce000000000000006b000000000000000c000000000000017500000000000000e100000000000001bd000000000000020f000000000000004800000000000000ab000000000000002b000000000000016700000000000001d2000000000000014c0000000000000021000000000000000f0000000000000186000000000000004600000000000001ff00000000000001870000000000000248, 0xd200000000000000a200000000000001b500000000000001e40000000000000112000000000000000f00000000000000cf0000000000000014000000000000000900000000000000fa00000000000001230000000000000037000000000000016e00000000000002570000000000000101000000000000007c000000000000002c000000000000008c000000000000019e00000000000000ed00000000000001e800000000000001d1000000000000001a0000000000000088000000000000007a0000000000000033000000000000005000000000000001f50000000000000202000000000000013b), (5, 0x4d0000000000000225000000000000009b00000000000000f400000000000001d0000000000000015900000000000000b900000000000001b700000000000001f1000000000000009000000000000001e900000000000000b50000000000000219000000000000015300000000000000bb000000000000023d00000000000001f500000000000001e4000000000000020b000000000000020300000000000002030000000000000117000000000000019900000000000002290000000000000059000000000000018e0000000000000252000000000000009c0000000000000043, 0x24f00000000000000c90000000000000188000000000000002300000000000001fb00000000000000500000000000000245000000000000000d00000000000000fa000000000000017a00000000000001b80000000000000246000000000000015000000000000000a7000000000000003d000000000000019600000000000000800000000000000151000000000000017600000000000000bb00000000000000bc000000000000018400000000000000f90000000000000208000000000000012200000000000000520000000000000122000000000000014a000000000000005a0000000000000160)]),
    (141, 0x1000000000000001a000000000000010e0000000000000247000000000000016000000000000000960000000000000114000000000000005b000000000000001e000000000000005100000000000001a4000000000000017a00000000000000c60000000000000056000000000000007c000000000000013000000000000001a7000000000000023800000000000000d500000000000002230000000000000114000000000000016b00000000000002570000000000000036000000000000007d000000000000021c000000000000018d00000000000000ab000000000000016300000000000001aa0000000000000072000000000000013d00000000000000d7000000000000024500000000000000130000000000000106000000000000024600000000000001b200000000000001b7000000000000000d000000000000000500000000000001a9000000000000011d00000000000000cf00000000000000ef00000000000000ad000000000000007d000000000000000c00000000000000d100000000000001800000000000000165000000000000003200000000000000890000000000000009000000000000022900000000000000b1000000000000017c000000000000014400000000000001b30000000000000180000000000000016f000000000000012200000000000001cf000000000000002900000000000000f4000000000000017800000000000001df0000000000000170000000000000016200000000000001c700000000000002110000000000000156000000000000000c0000000000000222000000000000017f00000000000000a2000000000000011b00000000000001d100000000000001cc0000000000000245000000000000020a000000000000001c00000000000000cf00000000000000ff00000000000000cb000000000000021200000000000001ad00000000000000e8000000000000007500000000000001e000000000000001ae000000000000012700000000000001a300000000000001b30000000000000127000000000000020d000000000000022a0000000000000255000000000000001600000000000001da000000000000013d00000000000000140000000000000142000000000000023800000000000001d9000000000000015000000000000001fd00000000000001c7000000000000014e00000000000000e8000000000000021c00000000000001f3000000000000020800000000000001a3000000000000001700000000000002190000000000000182000000000000000b00000000000001ac00000000000001d1000000000000019b000000000000023d00000000000001ce00000000000000dd00000000000001480000000000000229000000000000021f00000000000001cc000000000000008500000000000001b700000000000001c90000000000000057000000000000007f000000000000016300000000000001320000000000000092000000000000015300000000000000c90000000000000022000000000000009500000000000002080000000000000090, 0xdb000000000000019d00000000000000ac0000000000000202000000000000018b000000000000012d000000000000015400000000000000bf00000000000000db000000000000007300000000000000fa000000000000024d000000000000007b000000000000021800000000000001c700000000000000b9000000000000021a00000000000001a1000000000000020e000000000000019c00000000000000890000000000000251000000000000002900000000000000a700000000000000f600000000000001ab00000000000001b300000000000001e8000000000000000e00000000000001c4000000000000011000000000000000850000000000000092000000000000002300000000000000110000000000000007000000000000010d0000000000000136000000000000015f00000000000001840000000000000132000000000000004600000000000001c30000000000000211000000000000023d00000000000000e1000000000000006d000000000000011800000000000001d200000000000000d30000000000000171000000000000003800000000000000a500000000000000060000000000000015000000000000011f000000000000004a000000000000016e00000000000001e600000000000001bb000000000000015b0000000000000087000000000000013b0000000000000219000000000000023a000000000000023c000000000000007c0000000000000012000000000000016f0000000000000142000000000000021900000000000000bb00000000000002270000000000000148000000000000015400000000000001c80000000000000189000000000000004f000000000000021a0000000000000195000000000000013f0000000000000053000000000000019c00000000000000c60000000000000232000000000000004900000000000000e00000000000000186000000000000005a000000000000014c000000000000012b00000000000001f8000000000000003d0000000000000054000000000000018500000000000001f10000000000000176000000000000024d000000000000000c0000000000000057000000000000008c000000000000009600000000000001f9000000000000016c0000000000000229000000000000020a00000000000000ff000000000000020700000000000000b1000000000000024c000000000000009100000000000000760000000000000130000000000000020500000000000001b100000000000000bd000000000000020d000000000000018b000000000000015100000000000000d700000000000001ec0000000000000097000000000000017e000000000000005e000000000000008800000000000000c100000000000000100000000000000076000000000000007e00000000000001e2000000000000006300000000000001e4000000000000016a000000000000011000000000000001e800000000000000d6000000000000010400000000000000580000000000000196000000000000023f0000000000000001, [(3, 0x1d2000000000000007a000000000000001e000000000000000b0000000000000047000000000000004900000000000002070000000000000149000000000000025000000000000001d90000000000000018000000000000002b00000000000000210000000000000164000000000000018c00000000000001050000000000000208000000000000011a0000000000000196000000000000024c00000000000001fe0000000000000198000000000000019500000000000000e800000000000001cc000000000000015b00000000000001fc000000000000019e00000000000001fd000000000000006e0000000000000257000000000000018700000000000001cb00000000000001ed000000000000023700000000000002100000000000000222000000000000002500000000000000e2000000000000004f000000000000013b000000000000005700000000000001cb0000000000000244000000000000023100000000000000be00000000000000ae0000000000000157000000000000011100000000000001280000000000000206000000000000011000000000000001ae00000000000000a1000000000000018e0000000000000083000000000000020b000000000000016e00000000000001bb00000000000001db000000000000015b000000000000009900000000000001ee0000000000000084000000000000019b000000000000004a000000000000000000000000000000e10000000000000137000000000000003f0000000000000221000000000000021a00000000000001ad000000000000024300000000000002070000000000000058000000000000021600000000000001f700000000000001a5000000000000013500000000000001490000000000000216000000000000015000000000000000b8000000000000018100000000000001980000000000000075000000000000024300000000000000db000000000000009000000000000000f0000000000000023b00000000000000080000000000000001000000000000015300000000000001770000000000000063000000000000005300000000000002190000000000000229000000000000010f00000000000001a6000000000000013d000000000000005b0000000000000179000000000000007b0000000000000041000000000000001b0000000000000035000000000000002700000000000000af00000000000001be00000000000001bf00000000000000b400000000000001e3000000000000012000000000000001950000000000000035000000000000018c000000000000017b000000000000015b00000000000000e5000000000000018d0000000000000230000000000000000100000000000001c7000000000000009a000000000000005f00000000000000fb00000000000001660000000000000049000000000000007b000000000000012b00000000000001ff0000000000000164000000000000008f000000000000023e000000000000020e000000000000017a0000000000000017, 0xd0000000000000000800000000000000f50000000000000205000000000000012c00000000000002550000000000000076000000000000024f000000000000012f00000000000000540000000000000133000000000000018500000000000001f7000000000000011c00000000000000b4000000000000016d00000000000001c8000000000000002a00000000000000d10000000000000161000000000000010d000000000000017d00000000000001040000000000000139000000000000018300000000000000ec000000000000005f000000000000002500000000000000fa00000000000000ee000000000000001c000000000000005f00000000000000ec00000000000001140000000000000201000000000000011a00000000000001690000000000000037000000000000021c000000000000025800000000000001b400000000000000eb00000000000000ee000000000000008a000000000000007b000000000000000b0000000000000219000000000000002b0000000000000042000000000000017400000000000000b800000000000001070000000000000254000000000000015500000000000000f5000000000000005b000000000000020300000000000001a600000000000001ae0000000000000182000000000000023200000000000000f7000000000000017e000000000000005f00000000000000f4000000000000005400000000000001b0000000000000023000000000000000d90000000000000160000000000000021100000000000000e100000000000000c200000000000001b90000000000000178000000000000005700000000000001ba00000000000001f500000000000000ae0000000000000194000000000000014800000000000001bc000000000000017c00000000000001be000000000000020c00000000000000bf00000000000001da00000000000000f100000000000000c6000000000000014c000000000000007e00000000000000ef0000000000000224000000000000003f00000000000000d400000000000001d800000000000001ba00000000000001e90000000000000154000000000000007a000000000000021400000000000001660000000000000126000000000000015c00000000000000f8000000000000001600000000000001e4000000000000024a000000000000024800000000000002010000000000000061000000000000021a000000000000020100000000000000e10000000000000046000000000000013a000000000000001b00000000000000d30000000000000007000000000000021000000000000000a70000000000000120000000000000010c00000000000001a7000000000000012d0000000000000069000000000000003f00000000000000d4000000000000003400000000000000a20000000000000140000000000000010100000000000000e000000000000001460000000000000223000000000000007d00000000000000e400000000000000e7000000000000008d000000000000001e0000000000000210), (47, 0x15700000000000000ea000000000000017800000000000000bc000000000000023500000000000000120000000000000135000000000000008f0000000000000231000000000000021d000000000000020300000000000000e7000000000000005a00000000000000e300000000000000c700000000000000460000000000000122000000000000016300000000000000070000000000000062000000000000023400000000000000d00000000000000195000000000000009700000000000000ef00000000000001ac0000000000000239000000000000006300000000000000e400000000000000450000000000000082000000000000015e000000000000021d0000000000000170000000000000009100000000000001aa00000000000001d600000000000001f000000000000000bd000000000000015e0000000000000046000000000000001c0000000000000183000000000000003b000000000000020e0000000000000075000000000000007200000000000000b70000000000000003000000000000007b000000000000004900000000000001e1000000000000000a00000000000001c300000000000001ad0000000000000227000000000000014f0000000000000119000000000000011c00000000000002450000000000000004000000000000003000000000000000d00000000000000035000000000000006f00000000000001a3000000000000021e00000000000000fe000000000000023b000000000000012b00000000000001c100000000000002330000000000000102000000000000008c000000000000010e0000000000000222000000000000011500000000000000ef00000000000001850000000000000029000000000000007500000000000000b000000000000000c1000000000000018d000000000000000200000000000001ad00000000000001ae000000000000016100000000000000dc000000000000002a0000000000000243000000000000001200000000000001a7000000000000002e000000000000021800000000000000780000000000000081000000000000010400000000000000df00000000000000480000000000000228000000000000006900000000000002530000000000000119000000000000010e00000000000001b1000000000000017600000000000000a4000000000000010e0000000000000214000000000000002000000000000000a8000000000000012d00000000000000c300000000000001dd00000000000000cf00000000000001310000000000000066000000000000008f00000000000001eb000000000000018f000000000000015a00000000000001e80000000000000203000000000000007a00000000000000780000000000000005000000000000006f00000000000001b7000000000000002200000000000001190000000000000157000000000000015400000000000000fc00000000000001af00000000000001c500000000000000a3000000000000013c00000000000001770000000000000028, 0x24900000000000000cb00000000000001ee000000000000004e000000000000016f00000000000001ec00000000000000f40000000000000105000000000000000200000000000002190000000000000096000000000000011a000000000000016f000000000000005300000000000000de000000000000019000000000000001bf00000000000001b0000000000000002600000000000001870000000000000187000000000000015b000000000000003300000000000001ad000000000000006700000000000001780000000000000038000000000000010a0000000000000225000000000000007f000000000000013700000000000001db000000000000001a00000000000000ab00000000000000ea0000000000000211000000000000008a00000000000001ad00000000000001ab00000000000000a1000000000000007d000000000000013200000000000000af000000000000012800000000000001b8000000000000023300000000000000f6000000000000010b00000000000000380000000000000115000000000000004b0000000000000150000000000000014a00000000000001b1000000000000012d00000000000000c90000000000000122000000000000005e00000000000000ed00000000000001260000000000000034000000000000015f00000000000001da000000000000018c00000000000000ea0000000000000034000000000000011100000000000001a70000000000000206000000000000003c00000000000001c1000000000000022300000000000001cb000000000000019a000000000000019e00000000000001da000000000000001b0000000000000205000000000000014200000000000000f500000000000000ea0000000000000191000000000000006f00000000000000a300000000000000fa00000000000001cf000000000000018f000000000000020a00000000000001ac00000000000000b900000000000000df00000000000000100000000000000110000000000000020d00000000000000c00000000000000192000000000000018100000000000000e400000000000001e7000000000000003200000000000000950000000000000202000000000000007d00000000000001f700000000000001eb00000000000000820000000000000044000000000000014300000000000001cc00000000000000da00000000000001d10000000000000063000000000000001e000000000000004b0000000000000128000000000000000500000000000000a9000000000000015e0000000000000157000000000000006000000000000000a800000000000001ae00000000000000f400000000000002530000000000000187000000000000020200000000000002520000000000000147000000000000017d0000000000000125000000000000024500000000000001530000000000000237000000000000023a00000000000000b800000000000000990000000000000018000000000000014600000000000000ed0000000000000236000000000000016b)])
  ]⟩

private def e_219 : A115257H3.CertEntry :=
  ⟨219, 491, 26, 35, 64, [
    (2, 0x10000000000000047000000000000009b, 0x1a40000000000000001, [(2, 0x1e9, 0x1ea00000000000000d2)]),
    (2, 0x100000000000000450000000000000004, 0x1a60000000000000001, [(2, 0x3, 0xf700000000000001a4)]),
    (4, 0x100000000000001e000000000000001ba00000000000001060000000000000170, 0xb700000000000000aa000000000000000b0000000000000001, [(2, 0x16f00000000000001bd, 0x17c00000000000000ed000000000000010e)]),
    (211, 0x1000000000000016e00000000000001a1000000000000018700000000000001d700000000000000bb00000000000000c200000000000001a100000000000001b80000000000000058000000000000011a00000000000000aa00000000000000c50000000000000155000000000000011800000000000001e300000000000000730000000000000184000000000000011100000000000000310000000000000112000000000000011900000000000001ab000000000000011000000000000000db00000000000000e5000000000000010e00000000000000b7000000000000019b000000000000014e000000000000019c000000000000006c0000000000000196000000000000016600000000000000a700000000000000bc00000000000000770000000000000094000000000000004e000000000000006e000000000000002b000000000000019800000000000001b100000000000001b000000000000000af0000000000000141000000000000004e0000000000000151000000000000019b000000000000001b0000000000000122000000000000011b000000000000003300000000000001c90000000000000068000000000000018c000000000000004600000000000000160000000000000118000000000000009300000000000001060000000000000024000000000000017900000000000001990000000000000114000000000000017a000000000000015a00000000000000f200000000000000110000000000000030000000000000007000000000000000a2000000000000002f00000000000001cf000000000000017400000000000001c4000000000000013e000000000000012400000000000000ab000000000000000b000000000000007500000000000000f300000000000001a100000000000001b1000000000000019600000000000000db00000000000001ca00000000000000a600000000000000e50000000000000002000000000000003100000000000001b600000000000001cf000000000000018f0000000000000188000000000000019d00000000000001990000000000000001000000000000004e00000000000000d500000000000000de0000000000000182000000000000010300000000000001dc00000000000001b8000000000000019d00000000000001a600000000000000a300000000000000d30000000000000029000000000000000a00000000000000f70000000000000059000000000000014d000000000000011f00000000000001ba000000000000015e00000000000001c0000000000000012a0000000000000038000000000000009300000000000001dc000000000000000a0000000000000057000000000000008d00000000000000b400000000000001310000000000000118000000000000008c00000000000001e500000000000001370000000000000089000000000000001800000000000001a900000000000001690000000000000023000000000000002400000000000001ae000000000000000f00000000000000fb00000000000000f200000000000000fc000000000000009100000000000000250000000000000192000000000000008c0000000000000055000000000000008200000000000001b2000000000000006400000000000001be000000000000012700000000000000ee000000000000012900000000000001bd000000000000011800000000000000960000000000000184000000000000001e000000000000014c0000000000000130000000000000002700000000000000b300000000000001aa000000000000002200000000000000b600000000000001b4000000000000003b0000000000000144000000000000002c000000000000019a00000000000000e2000000000000004f000000000000009b00000000000000f100000000000001370000000000000184000000000000009a000000000000012e000000000000002b00000000000001b4000000000000010b00000000000001590000000000000080000000000000007800000000000000b600000000000000f5000000000000019d00000000000001a1000000000000001100000000000000fe000000000000018a000000000000011900000000000000b3000000000000011c0000000000000067000000000000011b000000000000009e000000000000013a00000000000001c00000000000000106000000000000015200000000000001dc000000000000002000000000000000b200000000000001e00000000000000178000000000000007b00000000000001520000000000000127000000000000015d0000000000000042, 0x6a000000000000007400000000000001890000000000000182000000000000003e00000000000000e500000000000000e5000000000000004700000000000000d90000000000000060000000000000001e00000000000001c2000000000000012f00000000000001770000000000000091000000000000003500000000000000fb000000000000015e000000000000015700000000000000ae00000000000000900000000000000043000000000000016f000000000000001f0000000000000010000000000000001f00000000000000ab00000000000000e40000000000000186000000000000001200000000000000dc000000000000018f000000000000013d000000000000005800000000000000a0000000000000000f0000000000000144000000000000004700000000000001b3000000000000005f00000000000000400000000000000004000000000000016e000000000000000600000000000000280000000000000103000000000000019400000000000000d5000000000000004a000000000000010e00000000000001640000000000000071000000000000015e000000000000008a000000000000004a000000000000005a0000000000000080000000000000009b00000000000000d200000000000000cd000000000000007800000000000001c0000000000000003b0000000000000136000000000000000000000000000000b900000000000001aa0000000000000106000000000000016100000000000000dd000000000000000a00000000000000f100000000000000a0000000000000015e000000000000014f000000000000002c00000000000001a80000000000000158000000000000011b00000000000001b7000000000000003300000000000000c200000000000000de00000000000000a600000000000000ce000000000000012f000000000000014d00000000000000d400000000000000ea0000000000000129000000000000000000000000000000ed00000000000000be0000000000000137000000000000014e000000000000000a000000000000000d000000000000012d000000000000011300000000000001ab000000000000004e0000000000000196000000000000016d000000000000010900000000000000e000000000000000f4000000000000005800000000000000f0000000000000006200000000000001b50000000000000036000000000000015100000000000001e4000000000000010900000000000000dc00000000000001ad00000000000001c3000000000000012f000000000000009b000000000000017700000000000000620000000000000190000000000000018e00000000000000e30000000000000074000000000000018b00000000000001b800000000000000a0000000000000018900000000000000830000000000000124000000000000003e000000000000011100000000000000b0000000000000003c00000000000001d9000000000000019d000000000000018d00000000000001bb00000000000001bb0000000000000070000000000000000200000000000000db0000000000000186000000000000008f00000000000001b80000000000000103000000000000010e000000000000000a00000000000001c400000000000001c800000000000001c2000000000000004500000000000001ca0000000000000172000000000000017d000000000000000e00000000000001dc00000000000001d400000000000000bf0000000000000166000000000000005f000000000000012300000000000001a40000000000000041000000000000012d00000000000001b200000000000000e6000000000000018400000000000000e7000000000000004000000000000000a400000000000000ad000000000000009f000000000000012c000000000000017800000000000001830000000000000125000000000000007f000000000000011500000000000000d00000000000000008000000000000004700000000000001bf000000000000001a000000000000004600000000000000b3000000000000012800000000000001cf00000000000001e3000000000000016c000000000000005f00000000000000970000000000000048000000000000015000000000000000650000000000000185000000000000009b000000000000005200000000000001cb000000000000014d000000000000007a000000000000010e00000000000001c9000000000000009100000000000001e9000000000000005d000000000000016800000000000001de000000000000007d0000000000000001, [(211, 0x13b0000000000000149000000000000008a000000000000010900000000000001680000000000000054000000000000003a00000000000000aa000000000000008400000000000001aa0000000000000010000000000000015c000000000000002b00000000000000ff000000000000018100000000000001d2000000000000002e00000000000001ab00000000000000130000000000000004000000000000018f000000000000003f000000000000001c00000000000001c8000000000000008e0000000000000088000000000000003a000000000000012c0000000000000173000000000000008a000000000000013300000000000000f40000000000000128000000000000015e000000000000004800000000000000b2000000000000002100000000000000420000000000000011000000000000017800000000000000c0000000000000008000000000000001b500000000000000ee000000000000008f00000000000000e1000000000000010100000000000000350000000000000097000000000000000400000000000001e70000000000000089000000000000005500000000000001ad00000000000001da0000000000000096000000000000012800000000000000e0000000000000009f00000000000000e800000000000000d10000000000000195000000000000006000000000000000710000000000000137000000000000007f00000000000000da0000000000000095000000000000010f000000000000003600000000000000a300000000000001ca00000000000001430000000000000122000000000000018000000000000000b0000000000000006f00000000000000100000000000000145000000000000008200000000000000160000000000000169000000000000017f00000000000001b200000000000000c500000000000001ab00000000000001c900000000000001b0000000000000001200000000000000b50000000000000071000000000000008c00000000000000d400000000000001cf00000000000000d30000000000000125000000000000008b0000000000000187000000000000006c000000000000015400000000000000cd0000000000000011000000000000007400000000000000f7000000000000018f0000000000000152000000000000000300000000000000a800000000000001ce00000000000000f2000000000000010800000000000000460000000000000173000000000000005b0000000000000173000000000000001e0000000000000137000000000000005e00000000000000270000000000000187000000000000016f000000000000019f000000000000004600000000000001dd00000000000000ef00000000000001cb000000000000007700000000000000c7000000000000001e000000000000002f00000000000000090000000000000092000000000000001a00000000000000d9000000000000004800000000000001e3000000000000004000000000000000a8000000000000019c00000000000001b900000000000001760000000000000071000000000000003c000000000000016b0000000000000169000000000000008d00000000000001c6000000000000009600000000000001ad0000000000000144000000000000011700000000000001ad0000000000000030000000000000015300000000000001c600000000000000a900000000000001c7000000000000005f00000000000000a2000000000000007c000000000000010a00000000000000ad000000000000004b0000000000000056000000000000004e0000000000000066000000000000009400000000000000e500000000000000b800000000000000d800000000000000c500000000000001090000000000000008000000000000001200000000000001e100000000000000b3000000000000008d000000000000002f00000000000000d80000000000000099000000000000007300000000000001bd000000000000002c00000000000000ea0000000000000097000000000000009700000000000001e9000000000000016e00000000000000720000000000000002000000000000018b00000000000001e30000000000000146000000000000018a000000000000011100000000000000a600000000000000cc00000000000000210000000000000056000000000000010800000000000000b1000000000000015d000000000000016200000000000001bb000000000000009e00000000000000df0000000000000140000000000000007800000000000000ca000000000000006d, 0xbd000000000000008f00000000000001e000000000000000000000000000000147000000000000008200000000000000d700000000000000d8000000000000007a0000000000000137000000000000013600000000000000a6000000000000013f000000000000009d000000000000003e000000000000015e000000000000013a00000000000000da000000000000019e000000000000017a000000000000000e00000000000001e9000000000000012f000000000000011300000000000001b2000000000000011400000000000000480000000000000183000000000000008c00000000000000fc00000000000000ae00000000000000d0000000000000014c000000000000010f0000000000000163000000000000013500000000000001d200000000000001b800000000000001b900000000000001a6000000000000004600000000000000a3000000000000005f000000000000019900000000000001df00000000000001e6000000000000016400000000000000570000000000000121000000000000003400000000000001a500000000000000230000000000000128000000000000014b000000000000004f000000000000003d000000000000017200000000000001dc000000000000015c000000000000017000000000000000b5000000000000018a000000000000007f000000000000018c00000000000000f4000000000000011100000000000000600000000000000143000000000000005d00000000000000e000000000000000b4000000000000001b00000000000001ba0000000000000080000000000000003d0000000000000076000000000000018d0000000000000116000000000000013a0000000000000171000000000000019700000000000000600000000000000076000000000000008f000000000000004c000000000000007d000000000000012300000000000001ba00000000000000ea0000000000000011000000000000008200000000000000f5000000000000008a000000000000011b00000000000000f200000000000000ed000000000000017a000000000000014e00000000000000cd00000000000001d0000000000000009d00000000000000bb000000000000008a00000000000001bb000000000000009c000000000000002a0000000000000192000000000000008d000000000000011a00000000000000d500000000000000fc00000000000000d600000000000001ae00000000000001320000000000000067000000000000005a0000000000000128000000000000002600000000000000fc000000000000011500000000000001740000000000000177000000000000010a000000000000006600000000000001d400000000000000520000000000000176000000000000000b000000000000013d000000000000017a000000000000019d0000000000000094000000000000017b000000000000001a00000000000001a5000000000000019b0000000000000037000000000000018200000000000001520000000000000196000000000000011d000000000000004a000000000000009000000000000000d400000000000000e30000000000000027000000000000009f0000000000000186000000000000009200000000000000d60000000000000140000000000000005a0000000000000183000000000000019e000000000000013e00000000000001410000000000000109000000000000015c00000000000001db00000000000000cb0000000000000074000000000000006b00000000000000620000000000000035000000000000005700000000000001a500000000000001db000000000000006700000000000000500000000000000140000000000000018d0000000000000199000000000000004c0000000000000103000000000000010100000000000001e6000000000000003f00000000000000760000000000000177000000000000012e00000000000001ba0000000000000125000000000000006d000000000000004500000000000001d7000000000000014500000000000000260000000000000191000000000000007a00000000000000bb00000000000000c5000000000000000a00000000000000c7000000000000005300000000000000210000000000000147000000000000006f00000000000001af00000000000001480000000000000057000000000000008c000000000000003c0000000000000083000000000000016100000000000000cb000000000000016f00000000000001530000000000000048000000000000015d000000000000016300000000000001c4)])
  ]⟩

private def e_221 : A115257H3.CertEntry :=
  ⟨221, 109, 22, 29, 52, [
    (2, 0x1000000000002c0000000000001, 0x410000000000001, [(2, 0x33, 0x500000000000010)]),
    (4, 0x1000000000005b000000000000200000000000660000000000052, 0x63000000000006800000000000120000000000001, [(2, 0x680000000000036000000000005a, 0x2e000000000006b0000000000018000000000005d)]),
    (30, 0x1000000000001e00000000000660000000000027000000000002200000000000340000000000035000000000004f000000000000600000000000520000000000004000000000000f000000000004600000000000250000000000068000000000002f0000000000002000000000006a000000000004e00000000000050000000000026000000000006900000000000230000000000008000000000003300000000000050000000000057000000000000c0000000000006000000000006a0000000000052, 0x5f0000000000044000000000004f000000000005300000000000190000000000000000000000005d0000000000046000000000004a0000000000002000000000001c000000000002e0000000000017000000000005c0000000000058000000000000b000000000004200000000000050000000000031000000000004800000000000380000000000015000000000001600000000000270000000000011000000000001500000000000090000000000023000000000004f0000000000001, [(2, 0xc000000000000c000000000004f000000000004c000000000000e000000000000d000000000000100000000000310000000000069000000000003d0000000000014000000000006700000000000560000000000044000000000004a000000000006300000000000120000000000035000000000002a000000000002b0000000000005000000000006600000000000590000000000014000000000003b000000000002a000000000001f0000000000023000000000002d, 0x3f00000000000430000000000046000000000003c0000000000005000000000002200000000000210000000000041000000000003e000000000002400000000000490000000000068000000000002e000000000001b000000000001a0000000000048000000000000d000000000003f00000000000330000000000068000000000006000000000000000000000000002000000000005b00000000000340000000000053000000000005f000000000000800000000000030000000000005), (3, 0x65000000000000300000000000350000000000048000000000004e0000000000014000000000001500000000000200000000000066000000000001d000000000004900000000000570000000000065000000000006a00000000000190000000000063000000000001100000000000560000000000018000000000000c0000000000043000000000002900000000000350000000000059000000000005a00000000000360000000000027000000000005d0000000000037, 0x1e00000000000040000000000016000000000002a000000000000f000000000005f0000000000023000000000005b000000000001b000000000004800000000000360000000000019000000000000b00000000000500000000000061000000000001f000000000005f000000000003a000000000002000000000000140000000000021000000000002e0000000000052000000000004a0000000000004000000000006a000000000002d000000000001100000000000380000000000005), (5, 0x1000000000006c00000000000590000000000042000000000006900000000000610000000000058000000000002100000000000170000000000003000000000003e000000000000000000000000510000000000001000000000001300000000000080000000000049000000000005e0000000000046000000000001b0000000000032000000000000a00000000000390000000000053000000000004f0000000000069000000000003e000000000005d0000000000029, 0x30000000000004f000000000002f0000000000051000000000002a000000000005d000000000002000000000000260000000000063000000000002c00000000000550000000000019000000000001100000000000390000000000058000000000002f0000000000066000000000006c000000000005400000000000460000000000025000000000006400000000000200000000000010000000000000c000000000002a00000000000370000000000043000000000004b0000000000036)]),
    (185, 0x100000000000390000000000015000000000000f00000000000350000000000018000000000003b000000000005b000000000003b000000000001400000000000450000000000009000000000001b0000000000061000000000005a0000000000015000000000000b000000000002a000000000005100000000000350000000000046000000000005800000000000020000000000046000000000006800000000000070000000000047000000000000e00000000000600000000000014000000000000a00000000000060000000000069000000000005a0000000000059000000000004e0000000000009000000000003a000000000004500000000000560000000000006000000000004e00000000000340000000000050000000000005e000000000006a0000000000063000000000001100000000000020000000000061000000000005d00000000000640000000000022000000000001e0000000000006000000000002c0000000000010000000000000a000000000004b0000000000022000000000001a00000000000480000000000043000000000001e000000000000300000000000370000000000017000000000003a000000000000f0000000000027000000000002800000000000160000000000022000000000005600000000000140000000000063000000000002b0000000000035000000000002f0000000000004000000000004f000000000001b0000000000055000000000001c000000000001c00000000000530000000000009000000000004d0000000000018000000000005700000000000500000000000001000000000006000000000000320000000000043000000000000000000000000550000000000034000000000001d000000000000e0000000000058000000000004b00000000000340000000000001000000000004e000000000004e0000000000055000000000001e000000000001700000000000550000000000035000000000004a000000000004c000000000001a000000000000100000000000120000000000038000000000000300000000000080000000000054000000000002f00000000000200000000000032000000000000000000000000230000000000009000000000006b000000000001b000000000003e000000000005a000000000002a000000000006a000000000004b000000000001f0000000000053000000000003a0000000000025000000000003d000000000004000000000000230000000000046000000000003c000000000002d000000000000f00000000000330000000000055000000000002e00000000000370000000000031000000000005c0000000000041000000000002f000000000001d000000000003a000000000003a0000000000059000000000005c000000000005d000000000003700000000000280000000000028000000000001e0000000000015000000000005e00000000000150000000000038000000000001a0000000000016000000000005a0000000000012000000000001d00000000000060000000000052000000000001c00000000000360000000000042000000000006400000000000050000000000064000000000000300000000000690000000000017000000000005d000000000003e00000000000150000000000053, 0x53000000000000a000000000004f000000000003a00000000000120000000000007000000000002b0000000000030000000000000d000000000004700000000000000000000000030000000000001a0000000000031000000000000600000000000250000000000031000000000001c000000000003a000000000005e000000000001f0000000000047000000000005c0000000000019000000000000200000000000010000000000009000000000004200000000000470000000000069000000000000d00000000000330000000000049000000000004a000000000003c00000000000520000000000037000000000002e0000000000020000000000003f000000000002e000000000003400000000000310000000000048000000000003b000000000004700000000000070000000000017000000000003f000000000006b000000000006c0000000000038000000000004f0000000000043000000000004a000000000003f0000000000023000000000001900000000000000000000000038000000000004a000000000005a000000000001c000000000002200000000000400000000000006000000000003a0000000000004000000000004c00000000000090000000000065000000000006200000000000060000000000032000000000006c0000000000007000000000005e0000000000064000000000002c000000000001200000000000390000000000011000000000004e000000000004500000000000270000000000059000000000004c000000000001f000000000001f000000000005d0000000000002000000000004f00000000000350000000000052000000000002200000000000060000000000056000000000003d000000000006000000000000300000000000050000000000003800000000000260000000000042000000000000b0000000000006000000000000a0000000000016000000000005f000000000001900000000000410000000000056000000000003f00000000000460000000000004000000000002f00000000000470000000000041000000000002400000000000130000000000022000000000001900000000000580000000000013000000000005e00000000000170000000000023000000000001000000000000310000000000035000000000002c0000000000036000000000003000000000000590000000000042000000000005c000000000001300000000000380000000000031000000000005f0000000000025000000000003600000000000540000000000002000000000000d0000000000069000000000000e0000000000000000000000000b0000000000020000000000000d000000000004c00000000000370000000000017000000000003b000000000005f0000000000016000000000000a0000000000065000000000001800000000000300000000000015000000000001a0000000000063000000000001e00000000000030000000000033000000000002600000000000000000000000019000000000001400000000000520000000000067000000000000b00000000000110000000000024000000000001b000000000004500000000000630000000000051000000000002f0000000000058000000000004300000000000340000000000001, [(5, 0x63000000000004b000000000004b000000000003c00000000000040000000000045000000000006b00000000000190000000000002000000000004d00000000000430000000000006000000000002700000000000320000000000015000000000002600000000000060000000000027000000000006c000000000001b00000000000290000000000026000000000004e00000000000460000000000053000000000004500000000000680000000000049000000000001e0000000000003000000000003f000000000000c0000000000014000000000000f0000000000059000000000000000000000000500000000000024000000000003d00000000000460000000000026000000000000f00000000000160000000000004000000000005d000000000004e000000000001500000000000340000000000029000000000000d000000000003c000000000006c000000000000d00000000000170000000000002000000000002c000000000000a000000000002f0000000000058000000000002500000000000610000000000024000000000004c000000000002700000000000380000000000062000000000003c0000000000019000000000001d000000000004600000000000340000000000052000000000002a0000000000016000000000004d00000000000580000000000045000000000005e000000000001f000000000000d000000000003a000000000001c0000000000034000000000000d000000000002f0000000000040000000000006700000000000670000000000032000000000005f000000000000f0000000000062000000000003c000000000006c00000000000380000000000018000000000003d0000000000001000000000001400000000000500000000000062000000000003d000000000002e0000000000052000000000001e000000000005000000000000420000000000060000000000002c000000000005d000000000004600000000000320000000000058000000000001b000000000003e000000000003e000000000005a000000000000a000000000004a00000000000210000000000027000000000002d000000000001d0000000000027000000000005a000000000000f000000000004300000000000060000000000012000000000004f0000000000068000000000000e0000000000013000000000002e000000000004e000000000005400000000000230000000000052000000000001700000000000270000000000009000000000001e0000000000053000000000002c0000000000057000000000000f0000000000010000000000003f000000000003d00000000000180000000000038000000000001d000000000004f0000000000039000000000001300000000000240000000000016000000000002900000000000240000000000030000000000002d00000000000160000000000006000000000005800000000000070000000000024000000000005f00000000000540000000000014000000000005f000000000005e000000000005200000000000100000000000023000000000000f000000000002f0000000000045000000000000f0000000000001000000000001a0000000000015000000000004100000000000120000000000007, 0x65000000000004c000000000006b0000000000044000000000000200000000000440000000000011000000000003c00000000000080000000000069000000000000f00000000000640000000000000000000000002500000000000270000000000013000000000003700000000000670000000000027000000000000900000000000380000000000024000000000000f000000000003200000000000270000000000057000000000002f0000000000063000000000001d0000000000017000000000000a000000000004800000000000530000000000008000000000003b000000000004b000000000004b00000000000690000000000067000000000002d000000000002a00000000000000000000000051000000000005a00000000000510000000000028000000000001000000000000660000000000056000000000002a00000000000520000000000011000000000003c000000000006a000000000001c000000000003d000000000002d000000000005d0000000000033000000000000e0000000000043000000000003f0000000000000000000000000200000000000080000000000031000000000003a0000000000016000000000000a00000000000070000000000034000000000001e0000000000009000000000003d000000000005a000000000001200000000000590000000000044000000000001a000000000005d000000000001d000000000003000000000000140000000000038000000000006100000000000230000000000017000000000002100000000000610000000000008000000000002a0000000000062000000000004c000000000002500000000000500000000000058000000000003c000000000005e000000000000a0000000000051000000000005b00000000000400000000000047000000000000100000000000680000000000050000000000000c00000000000080000000000051000000000006500000000000630000000000057000000000003b000000000003c000000000005700000000000630000000000069000000000003f0000000000046000000000000000000000000460000000000028000000000003e000000000002f0000000000054000000000000d000000000001d00000000000460000000000000000000000000d00000000000590000000000064000000000004300000000000410000000000035000000000002d0000000000055000000000004a0000000000018000000000004000000000000460000000000024000000000001600000000000650000000000035000000000000700000000000360000000000038000000000002700000000000290000000000017000000000000700000000000680000000000049000000000002000000000000220000000000047000000000000a00000000000690000000000029000000000005b00000000000110000000000046000000000003b0000000000066000000000000d000000000001a00000000000200000000000056000000000003c0000000000031000000000004c000000000006b0000000000034000000000000900000000000470000000000039000000000003000000000000120000000000040000000000005a000000000001a000000000003000000000000060000000000066), (37, 0x64000000000001e000000000004600000000000510000000000052000000000006400000000000020000000000021000000000002e000000000005c0000000000050000000000004e00000000000330000000000045000000000001e000000000006b0000000000036000000000001f000000000001f00000000000530000000000010000000000006600000000000540000000000049000000000004c0000000000020000000000003b0000000000041000000000003a000000000006800000000000180000000000042000000000004a000000000004c000000000004a000000000004d0000000000065000000000002200000000000640000000000052000000000003d00000000000040000000000054000000000004700000000000470000000000031000000000004600000000000570000000000044000000000001800000000000690000000000051000000000000800000000000540000000000063000000000000b0000000000064000000000004e00000000000330000000000050000000000003b00000000000660000000000038000000000002f000000000002b00000000000650000000000015000000000003f000000000000d000000000002d000000000005b000000000003b0000000000062000000000005f0000000000030000000000002500000000000090000000000014000000000001200000000000000000000000063000000000004800000000000420000000000060000000000001500000000000170000000000016000000000001c0000000000066000000000000e000000000004600000000000130000000000051000000000002e0000000000051000000000004600000000000410000000000024000000000003e00000000000130000000000030000000000006c000000000003b000000000004b00000000000400000000000042000000000005600000000000250000000000062000000000004c0000000000062000000000000e0000000000063000000000000e000000000005c0000000000039000000000004c000000000002f000000000004d000000000001b0000000000049000000000000b000000000001a000000000000f00000000000370000000000010000000000000c00000000000020000000000046000000000006000000000000360000000000018000000000006b0000000000031000000000005800000000000480000000000034000000000000c0000000000068000000000001d00000000000440000000000069000000000005b000000000004a00000000000280000000000065000000000000e000000000004d000000000001e0000000000000000000000002a0000000000054000000000001d0000000000064000000000005000000000000260000000000064000000000001b00000000000240000000000050000000000001a0000000000031000000000003c0000000000050000000000004c000000000002f000000000003b0000000000007000000000003b0000000000007000000000005a00000000000430000000000044000000000006a0000000000053000000000003a0000000000052000000000002a000000000000300000000000580000000000008000000000003f000000000003f0000000000039, 0x35000000000000d000000000001c00000000000390000000000054000000000001d000000000005e000000000006b0000000000036000000000002c000000000004a00000000000610000000000006000000000004000000000000680000000000068000000000003900000000000530000000000037000000000001c000000000006a000000000003600000000000040000000000032000000000001e00000000000380000000000031000000000006b000000000001a0000000000059000000000005b000000000001b0000000000064000000000000a000000000001a00000000000380000000000050000000000005a00000000000330000000000031000000000005f000000000004a000000000001c0000000000042000000000006a000000000001900000000000360000000000034000000000006900000000000500000000000047000000000005a0000000000033000000000003200000000000100000000000057000000000002900000000000310000000000018000000000005d000000000005d00000000000500000000000061000000000005e00000000000540000000000040000000000000000000000000250000000000033000000000003e000000000002f000000000006700000000000190000000000012000000000004d0000000000017000000000000900000000000030000000000038000000000002e0000000000010000000000003f000000000003b000000000001c000000000003d000000000001900000000000660000000000008000000000005d0000000000065000000000002100000000000280000000000004000000000006900000000000470000000000036000000000005d00000000000160000000000033000000000005a0000000000039000000000002c0000000000061000000000002f000000000004900000000000510000000000001000000000002500000000000670000000000025000000000001f000000000005e0000000000034000000000000000000000000050000000000033000000000002800000000000490000000000009000000000006400000000000260000000000057000000000003d00000000000680000000000057000000000003f000000000005e000000000004c00000000000450000000000011000000000005d000000000001a00000000000410000000000055000000000004c00000000000500000000000054000000000004a0000000000038000000000005b000000000004e0000000000054000000000002400000000000480000000000066000000000002c000000000002f000000000001b0000000000040000000000006800000000000380000000000010000000000003a000000000003b00000000000030000000000021000000000006700000000000620000000000025000000000000a0000000000018000000000004d00000000000300000000000033000000000002200000000000350000000000060000000000003c00000000000660000000000057000000000003800000000000250000000000019000000000003600000000000420000000000011000000000005a000000000004d0000000000004000000000003a000000000005a000000000002700000000000040000000000036000000000001e)])
  ]⟩

private def e_223 : A115257H3.CertEntry :=
  ⟨223, 97, 21, 28, 52, [
    (14, 0x1000000000002f0000000000039000000000002c0000000000011000000000001f000000000003f000000000001e000000000002000000000000370000000000009000000000000d000000000002e0000000000031000000000003e, 0x4d0000000000052000000000005f0000000000047000000000003f000000000004b0000000000043000000000000b00000000000080000000000047000000000002b000000000001200000000000320000000000001, [(2, 0x2100000000000240000000000000000000000003e0000000000024000000000002c000000000004b000000000000c000000000004d000000000003f000000000002c000000000001a0000000000010, 0x1f000000000004c00000000000190000000000016000000000003100000000000310000000000029000000000003d000000000003b00000000000380000000000043000000000000100000000000350000000000007), (7, 0x1b000000000002a0000000000059000000000004000000000000250000000000030000000000003c000000000002100000000000370000000000005000000000002800000000000010000000000016, 0x40000000000005c00000000000540000000000055000000000002f000000000001c000000000000b000000000001e00000000000520000000000018000000000001a000000000001400000000000020000000000007)]),
    (14, 0x100000000000550000000000012000000000001f000000000004700000000000480000000000021000000000003500000000000000000000000049000000000001b000000000004200000000000270000000000057000000000003b, 0x400000000000500000000000033000000000001f000000000003c000000000003b00000000000330000000000040000000000000200000000000350000000000004000000000001d000000000000c0000000000001, [(2, 0x100000000000330000000000057000000000002a000000000003d0000000000011000000000005100000000000100000000000050000000000005a000000000004c000000000002a0000000000035, 0x2b00000000000350000000000056000000000000f00000000000380000000000025000000000004f000000000004c00000000000160000000000057000000000002000000000000540000000000045000000000001d), (7, 0x5a0000000000054000000000002d000000000002a0000000000006000000000005600000000000540000000000014000000000002100000000000000000000000049000000000004c0000000000018, 0xd000000000003600000000000050000000000043000000000000d0000000000014000000000004b0000000000002000000000004d000000000001e00000000000150000000000029000000000003f000000000003d)]),
    (195, 0x10000000000042000000000003a000000000002e000000000006000000000000270000000000049000000000003400000000000590000000000028000000000003e00000000000460000000000007000000000000100000000000210000000000022000000000004c000000000005e00000000000560000000000041000000000001a000000000000b0000000000030000000000003e000000000000f000000000000500000000000100000000000016000000000005c000000000000b000000000005c000000000002e0000000000040000000000000f000000000004f000000000004c0000000000038000000000005400000000000450000000000024000000000005700000000000170000000000007000000000001f0000000000009000000000000c0000000000058000000000003a0000000000036000000000003f0000000000053000000000003200000000000100000000000001000000000002e000000000004d000000000000d000000000003900000000000030000000000033000000000005800000000000250000000000044000000000004200000000000270000000000009000000000000100000000000240000000000033000000000000400000000000570000000000014000000000004800000000000020000000000057000000000002f000000000000300000000000010000000000031000000000001900000000000420000000000009000000000001f0000000000057000000000002d0000000000057000000000004400000000000140000000000013000000000003e000000000005b000000000002900000000000520000000000052000000000000d000000000000e000000000004a000000000000d000000000003d000000000000f0000000000026000000000001a00000000000310000000000021000000000005800000000000300000000000058000000000001e000000000005600000000000120000000000012000000000005a000000000001d000000000000f000000000000d000000000000d00000000000230000000000058000000000005b000000000005600000000000070000000000043000000000003a00000000000200000000000038000000000001f000000000004500000000000570000000000055000000000004a00000000000140000000000004000000000005b0000000000058000000000002f0000000000018000000000000000000000000410000000000031000000000002b000000000000c0000000000042000000000001b0000000000042000000000001900000000000360000000000058000000000001b000000000001f00000000000010000000000006000000000003b000000000004e000000000003c0000000000059000000000003c0000000000008000000000004f000000000001400000000000000000000000021000000000003a000000000003c000000000004e0000000000043000000000002f000000000002a000000000002f0000000000051000000000001a0000000000047000000000004e000000000002700000000000460000000000042000000000004b00000000000230000000000026000000000000f000000000005700000000000190000000000006000000000003000000000000540000000000004000000000003c000000000004e0000000000029000000000000800000000000580000000000028000000000003a000000000003c000000000001d00000000000490000000000043, 0x4d0000000000009000000000005b000000000003f0000000000022000000000003e00000000000430000000000007000000000005b0000000000025000000000005400000000000600000000000050000000000001e000000000001b000000000000e0000000000017000000000002d000000000005d000000000002a0000000000048000000000004b000000000004a000000000001f0000000000031000000000001c000000000002700000000000030000000000018000000000004e000000000005e0000000000042000000000003f000000000005d00000000000320000000000018000000000000000000000000550000000000008000000000005b0000000000058000000000002100000000000320000000000005000000000000b0000000000034000000000000f000000000003600000000000260000000000037000000000003f000000000002a0000000000014000000000003b000000000004c000000000004b0000000000026000000000001b00000000000340000000000022000000000005e00000000000460000000000058000000000002600000000000270000000000002000000000005c000000000004500000000000190000000000049000000000003f000000000003c000000000005b000000000000600000000000380000000000006000000000004900000000000460000000000042000000000002a000000000004e000000000004b000000000002600000000000320000000000039000000000000500000000000500000000000000000000000004d00000000000470000000000021000000000005700000000000440000000000042000000000005b000000000002100000000000160000000000018000000000003d00000000000130000000000023000000000005900000000000060000000000025000000000003a0000000000034000000000002f0000000000009000000000001e000000000002e0000000000025000000000005700000000000380000000000055000000000001a0000000000047000000000003f0000000000024000000000003e000000000004700000000000590000000000007000000000000200000000000270000000000054000000000002d00000000000340000000000048000000000005c0000000000003000000000005400000000000000000000000011000000000000d0000000000003000000000000f000000000001800000000000300000000000021000000000003a000000000003000000000000410000000000015000000000003600000000000360000000000002000000000000d000000000001f0000000000020000000000006000000000000040000000000053000000000001c00000000000570000000000021000000000005100000000000450000000000051000000000002700000000000150000000000010000000000003400000000000250000000000006000000000001d00000000000190000000000006000000000003b0000000000032000000000003a000000000000e00000000000170000000000017000000000000e00000000000470000000000013000000000001500000000000150000000000006000000000003f000000000004e000000000005b000000000000c000000000000b00000000000290000000000043000000000000a000000000002d000000000005e0000000000032000000000001a0000000000038000000000001e000000000001f0000000000001, [(3, 0x10000000000058000000000001d0000000000043000000000004000000000000600000000000024000000000002b00000000000380000000000042000000000005700000000000170000000000022000000000003a000000000004d000000000002e0000000000022000000000003b000000000001300000000000200000000000036000000000000700000000000550000000000056000000000005f0000000000033000000000005b00000000000310000000000044000000000003900000000000290000000000023000000000004500000000000000000000000024000000000001100000000000340000000000024000000000002600000000000380000000000034000000000005f000000000003b000000000002900000000000130000000000048000000000000100000000000130000000000015000000000002b0000000000013000000000001e000000000000e0000000000000000000000002d0000000000031000000000004a000000000001400000000000490000000000055000000000005d0000000000006000000000001400000000000220000000000013000000000004b000000000004d0000000000047000000000003800000000000030000000000011000000000003e00000000000400000000000046000000000002d000000000000e0000000000051000000000001c000000000001600000000000390000000000054000000000004200000000000170000000000006000000000004400000000000550000000000049000000000000c000000000002c0000000000016000000000000d0000000000055000000000004f0000000000043000000000000200000000000170000000000055000000000003100000000000190000000000003000000000003c000000000005c00000000000450000000000041000000000003a0000000000032000000000004e0000000000011000000000005800000000000230000000000026000000000005f000000000004e000000000005c0000000000042000000000000a000000000004a0000000000024000000000005f000000000000b00000000000110000000000040000000000000c000000000000400000000000190000000000036000000000004d0000000000008000000000002300000000000220000000000030000000000000e0000000000025000000000003a0000000000039000000000004b0000000000014000000000002b000000000005e000000000005d00000000000090000000000018000000000002700000000000550000000000028000000000000e0000000000029000000000001e0000000000002000000000003b0000000000045000000000002f000000000002f000000000001200000000000090000000000018000000000003900000000000220000000000059000000000003c0000000000058000000000000f000000000000b000000000003e0000000000052000000000002f0000000000030000000000001e000000000000600000000000260000000000027000000000005a00000000000400000000000022000000000002b000000000003b0000000000054000000000000a0000000000043000000000002a0000000000040000000000003b0000000000032000000000000d0000000000043000000000000c000000000002a0000000000035000000000000b00000000000490000000000047000000000002b000000000003f000000000000f, 0x40000000000002c00000000000300000000000035000000000000a000000000000800000000000140000000000046000000000002d000000000005b000000000000c0000000000014000000000004e00000000000470000000000051000000000001e000000000004c000000000002800000000000130000000000003000000000003c000000000001500000000000310000000000053000000000001b0000000000041000000000004300000000000520000000000045000000000006000000000000570000000000046000000000005b00000000000250000000000055000000000000f000000000003900000000000400000000000044000000000003a000000000000a000000000005c0000000000011000000000005e0000000000023000000000005e000000000001c000000000000200000000000170000000000056000000000005000000000000510000000000042000000000005500000000000100000000000016000000000004a000000000002e000000000002d000000000000c000000000003d000000000004c0000000000055000000000002d0000000000020000000000004b00000000000060000000000034000000000004a000000000005a0000000000050000000000003e0000000000000000000000002a0000000000009000000000005400000000000060000000000051000000000005f0000000000001000000000001c0000000000024000000000005b000000000005100000000000280000000000016000000000005d00000000000590000000000034000000000002800000000000370000000000042000000000005d000000000001d0000000000018000000000001b000000000002b0000000000039000000000003800000000000460000000000022000000000002d0000000000023000000000000c000000000003c00000000000580000000000011000000000005b00000000000550000000000001000000000001c000000000004d000000000001900000000000560000000000035000000000002e0000000000048000000000003500000000000030000000000043000000000003500000000000450000000000030000000000003b00000000000150000000000049000000000004100000000000490000000000018000000000000d0000000000013000000000005e00000000000240000000000011000000000004500000000000460000000000050000000000004400000000000350000000000026000000000000800000000000590000000000056000000000004f000000000003c00000000000580000000000041000000000004100000000000290000000000002000000000004b0000000000038000000000002b00000000000440000000000057000000000002a000000000002d000000000005c0000000000034000000000000a000000000003a00000000000560000000000017000000000000b000000000002a000000000004300000000000100000000000056000000000002c000000000000b000000000003d000000000003800000000000480000000000016000000000002600000000000140000000000058000000000005d0000000000022000000000005a0000000000034000000000000a0000000000010000000000003a00000000000300000000000039000000000002800000000000020000000000059000000000000d0000000000040000000000002c0000000000018000000000000c0000000000023), (5, 0x250000000000060000000000005d0000000000027000000000001e000000000004700000000000100000000000014000000000004a0000000000038000000000005100000000000320000000000022000000000001f000000000001e000000000000700000000000270000000000012000000000004d000000000004f0000000000030000000000002900000000000600000000000050000000000002d000000000004200000000000590000000000056000000000003f0000000000054000000000001a00000000000300000000000046000000000003f000000000000f000000000003d0000000000052000000000003a00000000000280000000000042000000000004f0000000000006000000000004a000000000001b000000000001e00000000000120000000000042000000000003a0000000000021000000000003b00000000000230000000000025000000000002e0000000000006000000000005d000000000005d00000000000510000000000056000000000001d000000000002e000000000003a000000000001e0000000000006000000000000100000000000030000000000022000000000003f000000000005100000000000460000000000027000000000004c0000000000051000000000005e000000000003400000000000080000000000043000000000005b0000000000011000000000002f000000000003a000000000003300000000000590000000000055000000000001f000000000003200000000000140000000000018000000000003100000000000110000000000016000000000005e00000000000300000000000028000000000002c000000000004f00000000000550000000000019000000000005300000000000490000000000043000000000004100000000000470000000000023000000000003600000000000070000000000042000000000000b000000000001d000000000004c000000000002c0000000000018000000000002c00000000000070000000000002000000000003f00000000000270000000000008000000000002e000000000003a000000000000e0000000000016000000000003e00000000000300000000000002000000000003d000000000004b0000000000043000000000001300000000000030000000000011000000000005f0000000000022000000000004e000000000001c000000000004c000000000002e000000000002d00000000000250000000000025000000000000e000000000003a000000000000000000000000540000000000042000000000005d000000000001d0000000000060000000000002a0000000000009000000000002d000000000000b000000000004e000000000005e00000000000030000000000035000000000000a000000000005c00000000000100000000000024000000000002100000000000120000000000010000000000000a0000000000031000000000004d000000000002500000000000160000000000025000000000002e000000000002d000000000001a000000000001900000000000470000000000003000000000001c000000000000c000000000004b000000000004a0000000000046000000000001500000000000370000000000015000000000003b000000000005d000000000005a00000000000340000000000026000000000005f0000000000003000000000002100000000000530000000000041000000000004a0000000000052, 0x34000000000003e00000000000550000000000055000000000001200000000000350000000000003000000000001700000000000190000000000004000000000001c0000000000058000000000005a000000000001a00000000000160000000000034000000000005e00000000000530000000000037000000000002800000000000560000000000039000000000005400000000000530000000000036000000000002800000000000000000000000033000000000005a000000000001f000000000004500000000000420000000000039000000000001a000000000000b0000000000022000000000001a0000000000051000000000003a000000000000400000000000340000000000023000000000003e0000000000000000000000004e000000000000b00000000000140000000000025000000000000c0000000000002000000000000800000000000020000000000046000000000002b0000000000003000000000000b0000000000058000000000005e00000000000270000000000012000000000004a0000000000028000000000001b000000000002c000000000002f000000000001b000000000005100000000000320000000000045000000000000b0000000000030000000000001300000000000580000000000029000000000004b00000000000120000000000045000000000003b000000000004e000000000003e0000000000016000000000001c00000000000560000000000054000000000002e0000000000034000000000002d00000000000540000000000040000000000000700000000000080000000000050000000000001a000000000004c0000000000056000000000000c000000000005f00000000000210000000000034000000000001300000000000510000000000028000000000001e000000000001f00000000000150000000000017000000000001b00000000000000000000000012000000000004e000000000003400000000000500000000000041000000000004f00000000000460000000000019000000000002900000000000070000000000036000000000003300000000000510000000000052000000000000b0000000000056000000000001e000000000001a00000000000190000000000043000000000000200000000000210000000000032000000000002c0000000000017000000000005c0000000000012000000000003d000000000003c000000000005f0000000000032000000000000900000000000110000000000010000000000002300000000000260000000000050000000000001c000000000003e00000000000520000000000027000000000000f00000000000270000000000053000000000001200000000000250000000000029000000000005b00000000000590000000000018000000000002c00000000000470000000000059000000000003f0000000000033000000000001e000000000003e0000000000037000000000003b0000000000041000000000005300000000000530000000000027000000000003f000000000003f00000000000120000000000029000000000000200000000000290000000000049000000000004b000000000004400000000000360000000000031000000000005c000000000003d000000000001e000000000004e000000000002700000000000200000000000050000000000003b0000000000047000000000004d000000000005e000000000005f0000000000017), (13, 0x5f000000000001f00000000000450000000000030000000000005d000000000005b0000000000040000000000005b00000000000570000000000037000000000003c00000000000550000000000058000000000002400000000000550000000000048000000000000d000000000004f000000000004d000000000004f00000000000180000000000050000000000004e000000000004c000000000004c00000000000430000000000041000000000003d000000000000f000000000000a0000000000035000000000005900000000000480000000000031000000000001700000000000250000000000040000000000001e0000000000010000000000004700000000000050000000000001000000000003d000000000003100000000000430000000000038000000000004f00000000000050000000000029000000000001c00000000000540000000000059000000000002200000000000180000000000000000000000003e000000000001a000000000003d0000000000001000000000004c0000000000035000000000003f000000000002200000000000450000000000060000000000001e000000000001b0000000000024000000000005b000000000005a000000000004100000000000030000000000050000000000004c0000000000052000000000000000000000000160000000000036000000000001100000000000170000000000023000000000003b000000000001e000000000004b00000000000190000000000059000000000003e0000000000009000000000000f000000000003e000000000000a000000000001c000000000000f00000000000050000000000054000000000003b000000000005600000000000410000000000007000000000003d000000000002d00000000000440000000000039000000000003d0000000000035000000000000f00000000000380000000000056000000000001700000000000390000000000024000000000004a000000000003b00000000000370000000000050000000000003c000000000001d0000000000028000000000003a000000000004100000000000270000000000043000000000000b000000000002300000000000420000000000013000000000003f000000000000f000000000004c00000000000270000000000020000000000003b0000000000032000000000000f0000000000059000000000001d000000000000f0000000000049000000000002500000000000300000000000031000000000005e000000000003b0000000000038000000000003f00000000000020000000000031000000000005f00000000000390000000000048000000000000a000000000005b000000000003a0000000000000000000000001300000000000410000000000003000000000003f000000000000c000000000000400000000000310000000000027000000000000e0000000000050000000000005c0000000000008000000000000f0000000000014000000000002e000000000003c000000000000d0000000000038000000000002b000000000000e000000000002e000000000002c000000000003e000000000003d000000000000f000000000005c00000000000140000000000057000000000004600000000000040000000000055000000000000300000000000090000000000031000000000000e000000000000300000000000400000000000028000000000002d0000000000016, 0x80000000000059000000000002d000000000001d00000000000600000000000040000000000005d000000000005f000000000003b00000000000060000000000000000000000005b000000000005100000000000570000000000054000000000002b000000000003a000000000003f000000000005d000000000004d00000000000230000000000026000000000000f000000000004a0000000000014000000000000800000000000050000000000024000000000001e000000000000b000000000000f00000000000410000000000025000000000004d000000000004b000000000001a000000000000d0000000000003000000000005f0000000000038000000000004f000000000003e000000000003000000000000390000000000018000000000001f000000000004800000000000540000000000053000000000002d0000000000059000000000001700000000000410000000000016000000000000b000000000002400000000000540000000000055000000000000c0000000000059000000000001100000000000110000000000034000000000000f000000000004e000000000000c00000000000020000000000047000000000002a00000000000000000000000003000000000001d00000000000250000000000019000000000001e000000000002f000000000001d00000000000330000000000023000000000002a0000000000016000000000001a000000000003a000000000005c000000000003f0000000000059000000000003000000000000480000000000027000000000003700000000000130000000000057000000000003b0000000000047000000000002a0000000000031000000000005b0000000000003000000000002e000000000001e0000000000050000000000003a000000000002f000000000005d000000000005600000000000200000000000026000000000000f00000000000450000000000045000000000002b00000000000440000000000021000000000005b0000000000055000000000001f000000000005d000000000001c0000000000023000000000004200000000000500000000000057000000000001400000000000500000000000060000000000000c000000000004c000000000002d000000000005f000000000002100000000000180000000000001000000000004400000000000230000000000018000000000001b000000000002e0000000000032000000000001f000000000002d0000000000048000000000003c000000000001f000000000001200000000000240000000000042000000000000b0000000000018000000000000900000000000580000000000008000000000003f00000000000300000000000004000000000001b0000000000031000000000003d0000000000012000000000002e000000000005c00000000000000000000000036000000000000d0000000000053000000000004e00000000000230000000000022000000000004400000000000230000000000059000000000005e000000000005500000000000480000000000009000000000004d0000000000002000000000000b00000000000400000000000022000000000004c000000000001d0000000000053000000000003e0000000000059000000000004d000000000002800000000000110000000000005000000000005e000000000000700000000000340000000000042000000000001a00000000000030000000000019)])
  ]⟩

private def e_225 : A115257H3.CertEntry :=
  ⟨225, 547, 27, 37, 64, [
    (2, 0x1000000000000008d000000000000012f, 0x1960000000000000001, [(2, 0x11d, 0x1a00000000000000151)]),
    (6, 0x100000000000001c5000000000000002200000000000001ae000000000000007b000000000000021000000000000001dd, 0xf900000000000000b8000000000000020f0000000000000032000000000000005e0000000000000001, [(2, 0x1b00000000000000c000000000000001ee0000000000000193000000000000004a, 0xc9000000000000007a00000000000000f400000000000000e9000000000000021c0000000000000070), (3, 0x6a0000000000000160000000000000001500000000000000390000000000000185, 0x215000000000000002100000000000001e2000000000000019f00000000000001680000000000000145)]),
    (20, 0x1000000000000018c0000000000000046000000000000012d00000000000000290000000000000142000000000000020a00000000000000d300000000000000e800000000000000350000000000000193000000000000003600000000000000bb00000000000001db000000000000007100000000000000b00000000000000197000000000000009300000000000001220000000000000073000000000000012f, 0x4d000000000000003500000000000000140000000000000200000000000000015d00000000000000fb000000000000008500000000000000fe00000000000001ae000000000000009e000000000000016f00000000000001a800000000000001d60000000000000177000000000000007500000000000001c70000000000000019000000000000013000000000000000970000000000000001, [(2, 0x8a000000000000016b0000000000000024000000000000000d000000000000013b000000000000010f000000000000012000000000000000c600000000000000e40000000000000215000000000000009500000000000001e8000000000000007c0000000000000046000000000000021c00000000000000200000000000000148000000000000003f000000000000003e, 0x219000000000000004500000000000001f800000000000000890000000000000175000000000000002100000000000001e300000000000000b5000000000000014800000000000001dd000000000000009700000000000000c80000000000000081000000000000013e000000000000008d0000000000000172000000000000008e000000000000009e00000000000001b700000000000001c0), (5, 0x15300000000000000bb000000000000012c000000000000014600000000000000a600000000000000cf000000000000021100000000000001eb00000000000001cc0000000000000199000000000000008100000000000001cc000000000000006000000000000000560000000000000045000000000000000d000000000000014100000000000001b400000000000000d3, 0xe00000000000000164000000000000003f00000000000000d500000000000000bd00000000000000200000000000000145000000000000020200000000000001cd0000000000000021000000000000006b00000000000001d300000000000000db0000000000000044000000000000010c000000000000011000000000000001af0000000000000000000000000000010100000000000001f8)]),
    (197, 0x1000000000000006c0000000000000021000000000000020e00000000000001630000000000000210000000000000006300000000000000e40000000000000187000000000000000600000000000000b5000000000000017c000000000000013d000000000000005b00000000000001cf00000000000000f5000000000000010300000000000000be000000000000020e00000000000000f500000000000001d6000000000000019c000000000000018d000000000000012c0000000000000061000000000000000e000000000000002d00000000000001c000000000000000c0000000000000012a0000000000000068000000000000010b0000000000000019000000000000010e000000000000016f000000000000013f000000000000014d00000000000000d5000000000000019a00000000000000f1000000000000008000000000000000c4000000000000001f00000000000000c9000000000000002800000000000001ff0000000000000020000000000000010c000000000000018600000000000001b6000000000000012500000000000001560000000000000036000000000000014400000000000000720000000000000155000000000000000e0000000000000182000000000000004d00000000000000ee000000000000012d00000000000001c9000000000000014c00000000000001b800000000000001fd00000000000000d900000000000000de0000000000000134000000000000013200000000000000fa00000000000000b7000000000000009900000000000001020000000000000074000000000000003c00000000000001df00000000000000a100000000000000dc000000000000015100000000000001490000000000000202000000000000020700000000000000ad00000000000000ae00000000000001a1000000000000018e00000000000001ca000000000000020500000000000000c9000000000000005d00000000000001b6000000000000010100000000000001330000000000000055000000000000017300000000000000e100000000000001e100000000000000e0000000000000002c00000000000001230000000000000200000000000000019d0000000000000082000000000000006100000000000001e4000000000000014a00000000000000c100000000000000280000000000000170000000000000020a00000000000000ff000000000000012d000000000000022000000000000000da000000000000001b00000000000001ef00000000000001b200000000000001420000000000000069000000000000011d00000000000000fb00000000000000bc000000000000021500000000000001bc000000000000013f000000000000022200000000000001a50000000000000058000000000000007f000000000000010000000000000001bb00000000000001940000000000000144000000000000018800000000000000d300000000000001190000000000000149000000000000013d0000000000000105000000000000009b0000000000000057000000000000019400000000000001c6000000000000010d00000000000000220000000000000016000000000000010a000000000000016300000000000000cc00000000000001b10000000000000104000000000000019100000000000001de00000000000000ef000000000000006f000000000000005200000000000000900000000000000029000000000000008700000000000001c600000000000001be0000000000000094000000000000019100000000000000cc000000000000001700000000000001f500000000000000570000000000000046000000000000011000000000000000b3000000000000010400000000000000e50000000000000073000000000000017c0000000000000110000000000000004800000000000000c4000000000000000c00000000000000be000000000000014e00000000000000bd00000000000001c40000000000000218000000000000004100000000000001a90000000000000004000000000000001800000000000001b7000000000000011900000000000000e30000000000000162000000000000009800000000000001f900000000000000e7000000000000011500000000000000e300000000000001190000000000000212, 0x18c00000000000000c50000000000000126000000000000000c00000000000001af00000000000001cf00000000000002040000000000000094000000000000004f000000000000020f00000000000001db000000000000016000000000000000160000000000000183000000000000000e000000000000013e0000000000000118000000000000000200000000000000150000000000000149000000000000008d00000000000001a800000000000001c500000000000001ff000000000000008d0000000000000092000000000000005d000000000000019c000000000000011400000000000000a8000000000000015c0000000000000127000000000000005e000000000000017000000000000000f200000000000001220000000000000144000000000000008d0000000000000145000000000000000200000000000000b9000000000000021800000000000000ff00000000000001fd000000000000004600000000000000f800000000000001c4000000000000004e0000000000000115000000000000015f000000000000014b00000000000000d700000000000000b2000000000000006e00000000000000a5000000000000000f000000000000010300000000000001880000000000000051000000000000013100000000000001ea000000000000017100000000000001c6000000000000014300000000000000b80000000000000155000000000000001000000000000001aa000000000000004400000000000000d700000000000000db00000000000001c10000000000000188000000000000006200000000000000b600000000000000c700000000000001ab000000000000011600000000000001cc000000000000016a000000000000006600000000000001b500000000000001ae000000000000001b0000000000000013000000000000004e000000000000009d000000000000016000000000000000c900000000000000d2000000000000019e00000000000000ad00000000000001750000000000000103000000000000011e00000000000000100000000000000162000000000000017400000000000001960000000000000156000000000000001e000000000000012800000000000001d700000000000001c200000000000000c80000000000000141000000000000001300000000000001c2000000000000014200000000000000f80000000000000099000000000000010900000000000000ee0000000000000123000000000000003a00000000000001cc000000000000007800000000000001f80000000000000209000000000000021a000000000000010d000000000000020f000000000000019f000000000000012f000000000000022000000000000001bc00000000000001cf00000000000001400000000000000003000000000000021300000000000000c70000000000000219000000000000001a000000000000020b00000000000001b7000000000000002c00000000000000f2000000000000010100000000000001ef00000000000001360000000000000032000000000000017100000000000000fe00000000000000fa000000000000008900000000000001ce000000000000007600000000000001f200000000000001e300000000000001f7000000000000005d000000000000020d0000000000000120000000000000011b00000000000000bd00000000000000dd000000000000011700000000000001110000000000000128000000000000004900000000000000f900000000000001b300000000000002000000000000000113000000000000015b0000000000000145000000000000006d00000000000001a4000000000000012100000000000000f700000000000000f700000000000000d7000000000000008200000000000000a000000000000001e00000000000000089000000000000010c0000000000000085000000000000017f00000000000000cc000000000000001d00000000000001bd00000000000000730000000000000100000000000000005600000000000000900000000000000026000000000000009a00000000000001920000000000000089000000000000015c00000000000000e4000000000000009e0000000000000043000000000000009000000000000001b70000000000000001, [(197, 0x3d000000000000021f0000000000000187000000000000003500000000000001d30000000000000133000000000000020900000000000000b0000000000000000c0000000000000159000000000000021600000000000000770000000000000168000000000000007f00000000000001dc00000000000000ea000000000000005e00000000000001640000000000000167000000000000017e00000000000001e30000000000000003000000000000019900000000000000df00000000000000a700000000000001ef000000000000012900000000000001df00000000000001dc000000000000019000000000000000da000000000000011400000000000001e00000000000000017000000000000015200000000000001dd000000000000001e0000000000000204000000000000012400000000000000f80000000000000127000000000000018000000000000001a80000000000000207000000000000001800000000000000ec00000000000001a8000000000000019a000000000000015800000000000000780000000000000194000000000000000c000000000000006d00000000000000df0000000000000152000000000000006a000000000000020100000000000000d30000000000000078000000000000013d00000000000000d4000000000000005f00000000000001e700000000000001e500000000000000a900000000000000c90000000000000218000000000000000200000000000001b100000000000000ee00000000000001650000000000000171000000000000019d000000000000012000000000000000cb00000000000001070000000000000016000000000000011b0000000000000174000000000000016e000000000000013d000000000000004a0000000000000176000000000000019d000000000000005e00000000000000e5000000000000008b00000000000001ce00000000000000810000000000000026000000000000002000000000000000ea00000000000001a7000000000000006c0000000000000113000000000000006700000000000000e3000000000000011800000000000000f9000000000000016500000000000001fb0000000000000085000000000000018200000000000001b900000000000001ea000000000000017c00000000000000c8000000000000002700000000000001bd00000000000001bc000000000000003f000000000000009000000000000000c2000000000000020200000000000001a3000000000000016400000000000000ca00000000000001a900000000000000c700000000000000d7000000000000010d00000000000001c800000000000001c8000000000000001400000000000001ed000000000000011e00000000000000880000000000000011000000000000007200000000000000a700000000000000060000000000000137000000000000008800000000000000d50000000000000133000000000000010800000000000000fd000000000000006300000000000000c3000000000000004400000000000001a70000000000000004000000000000000100000000000000b3000000000000003f000000000000011200000000000001f900000000000001f700000000000000a1000000000000021600000000000000cc00000000000001b5000000000000011e00000000000000e7000000000000016f000000000000006100000000000000ae00000000000001f1000000000000020700000000000001190000000000000003000000000000000d000000000000020500000000000000a700000000000001cb00000000000001c100000000000000a900000000000000b50000000000000014000000000000002c000000000000006d000000000000010300000000000000a100000000000001b100000000000001a600000000000000f1000000000000015c000000000000005d000000000000012300000000000001b900000000000000da000000000000020e000000000000008a0000000000000011000000000000006d00000000000000fd000000000000004c00000000000000880000000000000009000000000000014d00000000000001ec000000000000009a00000000000000a70000000000000010000000000000012e0000000000000213, 0x20000000000000000fb00000000000000c3000000000000012b0000000000000105000000000000013300000000000001b60000000000000176000000000000009600000000000001c300000000000001db00000000000001430000000000000169000000000000007100000000000001f00000000000000222000000000000015b00000000000001000000000000000152000000000000021e0000000000000071000000000000004b0000000000000027000000000000006d00000000000001bc000000000000005e00000000000000980000000000000208000000000000000600000000000001800000000000000076000000000000003c000000000000000800000000000001dc000000000000021500000000000001cc000000000000015b00000000000000a1000000000000012800000000000001110000000000000207000000000000000100000000000001cc00000000000000730000000000000087000000000000019200000000000001b0000000000000015000000000000000e200000000000001ff00000000000000e700000000000000c5000000000000017e00000000000001c400000000000001a000000000000001ca0000000000000203000000000000012c0000000000000199000000000000004b000000000000021f000000000000008e00000000000000f5000000000000010f00000000000000b600000000000000fa000000000000001f000000000000009500000000000000c0000000000000021900000000000001ad00000000000000e0000000000000012b00000000000000df000000000000014c0000000000000045000000000000004f000000000000006a00000000000000c4000000000000010c000000000000010100000000000000ca000000000000005400000000000000720000000000000047000000000000016100000000000000870000000000000123000000000000016700000000000000270000000000000065000000000000009e00000000000001c900000000000000aa00000000000000640000000000000203000000000000010c00000000000001060000000000000191000000000000007e000000000000016d00000000000001d8000000000000004200000000000000b7000000000000013300000000000000c6000000000000004800000000000000da00000000000000320000000000000127000000000000001600000000000001ae0000000000000067000000000000012e000000000000010500000000000001370000000000000074000000000000018700000000000001d5000000000000005f00000000000001ec00000000000001c7000000000000002c000000000000019200000000000000360000000000000222000000000000011700000000000001cd000000000000002200000000000000bd000000000000020a00000000000001eb00000000000000f100000000000001ee000000000000017900000000000001d2000000000000011e000000000000012c000000000000015d00000000000000a8000000000000013600000000000000370000000000000189000000000000005e000000000000001a000000000000012a00000000000000a8000000000000009c000000000000014900000000000001a900000000000000a6000000000000014400000000000001b500000000000000b600000000000000ae000000000000014900000000000000120000000000000036000000000000003f00000000000002190000000000000165000000000000012a000000000000017d00000000000001ec0000000000000216000000000000011f000000000000001200000000000000f200000000000000820000000000000041000000000000014d000000000000021a00000000000000b20000000000000069000000000000019b000000000000012000000000000000cc000000000000012f000000000000000200000000000000f1000000000000020c000000000000021300000000000001130000000000000018000000000000014e0000000000000195000000000000004b00000000000000fe000000000000018a00000000000001a9000000000000014b000000000000005c00000000000000bf00000000000001f700000000000000f700000000000000460000000000000020)])
  ]⟩

private def e_227 : A115257H3.CertEntry :=
  ⟨227, 199, 24, 32, 56, [
    (4, 0x10000000000002500000000000096000000000000850000000000000b, 0x7200000000000019000000000000a200000000000001, [(2, 0xaa0000000000006500000000000020, 0x90000000000000a30000000000007100000000000041)]),
    (22, 0x10000000000008a0000000000001c0000000000006f0000000000007b0000000000004600000000000059000000000000c3000000000000af0000000000005a0000000000003b00000000000060000000000000b300000000000006000000000000860000000000003a0000000000002e000000000000bf000000000000310000000000002300000000000086000000000000500000000000006a, 0xb50000000000002f0000000000000f0000000000006600000000000028000000000000ad00000000000050000000000000300000000000000f000000000000330000000000007c0000000000005d000000000000a300000000000079000000000000bd000000000000c30000000000003400000000000089000000000000b00000000000006f0000000000003d00000000000001, [(2, 0xb0000000000002a0000000000005100000000000014000000000000630000000000001c000000000000920000000000003000000000000038000000000000610000000000005d000000000000b90000000000009a0000000000005d000000000000660000000000007f0000000000002c0000000000002f00000000000060000000000000a200000000000017, 0x5d00000000000046000000000000060000000000005e0000000000004d0000000000006d0000000000000b0000000000000c000000000000000000000000004e000000000000b300000000000041000000000000a00000000000001800000000000010000000000000380000000000002d000000000000330000000000002a00000000000025000000000000150000000000008a), (11, 0x720000000000003700000000000078000000000000190000000000000f0000000000008d0000000000004300000000000000000000000000410000000000005300000000000081000000000000200000000000007b000000000000bb0000000000001c0000000000008e000000000000970000000000007a000000000000510000000000009600000000000057, 0xab0000000000003e0000000000006b0000000000005a0000000000008000000000000005000000000000c6000000000000bb000000000000a7000000000000630000000000004e0000000000008c00000000000081000000000000bc0000000000009a0000000000001b00000000000072000000000000570000000000005f000000000000640000000000002300000000000079)]),
    (201, 0x10000000000001c00000000000001000000000000280000000000007400000000000020000000000000bd000000000000590000000000001b000000000000960000000000006100000000000072000000000000a800000000000056000000000000370000000000003b000000000000800000000000002200000000000011000000000000b100000000000080000000000000070000000000001e000000000000140000000000007d000000000000b00000000000003e000000000000b00000000000000c00000000000065000000000000650000000000000400000000000079000000000000380000000000004400000000000045000000000000770000000000008e00000000000006000000000000030000000000004e0000000000007e0000000000008a00000000000085000000000000c500000000000064000000000000be0000000000009600000000000025000000000000550000000000005c000000000000950000000000005f0000000000005b0000000000007f0000000000005600000000000085000000000000ab000000000000a40000000000002700000000000015000000000000160000000000004a000000000000620000000000001400000000000024000000000000930000000000001e00000000000029000000000000000000000000002d000000000000a50000000000009500000000000063000000000000b300000000000043000000000000070000000000003b0000000000005c0000000000008a000000000000ab000000000000a40000000000003f0000000000000a00000000000050000000000000b200000000000057000000000000bc000000000000030000000000009e0000000000007300000000000081000000000000470000000000009b000000000000300000000000004a000000000000c6000000000000430000000000003d0000000000001b0000000000009d000000000000bf0000000000002a00000000000047000000000000b200000000000088000000000000a7000000000000b70000000000002000000000000075000000000000b40000000000001e000000000000a2000000000000be000000000000a60000000000000c00000000000070000000000000210000000000008f000000000000050000000000002c000000000000ba000000000000320000000000000a000000000000100000000000002d00000000000034000000000000090000000000003b0000000000004c0000000000001e00000000000045000000000000560000000000000c0000000000000d000000000000a000000000000089000000000000bb000000000000890000000000009e000000000000ac00000000000006000000000000a40000000000007a0000000000002100000000000041000000000000450000000000007400000000000095000000000000080000000000009f000000000000be000000000000330000000000002000000000000085000000000000a2000000000000900000000000004b000000000000a5000000000000c20000000000009a000000000000ab000000000000a6000000000000c1000000000000530000000000008c0000000000003800000000000089000000000000b20000000000009c000000000000bf0000000000009800000000000049000000000000b70000000000004f0000000000003d00000000000005000000000000490000000000003b0000000000002b000000000000350000000000006b000000000000810000000000005b0000000000000b000000000000a800000000000052000000000000a00000000000001b00000000000099000000000000c30000000000003800000000000054000000000000c40000000000008b0000000000000400000000000007000000000000c20000000000009500000000000026000000000000950000000000008d, 0xa50000000000000d00000000000036000000000000740000000000009a000000000000b0000000000000300000000000002500000000000040000000000000b40000000000006c0000000000004b0000000000008300000000000061000000000000c00000000000008e0000000000006a0000000000002f00000000000048000000000000a3000000000000550000000000005f0000000000008a000000000000290000000000002600000000000021000000000000770000000000007c000000000000a10000000000007b000000000000580000000000009e000000000000bd000000000000810000000000007f00000000000064000000000000ac0000000000002a0000000000006e000000000000ae000000000000bc0000000000009f000000000000210000000000000a0000000000008e0000000000007f0000000000002f00000000000032000000000000430000000000007f00000000000071000000000000a5000000000000950000000000008500000000000074000000000000430000000000001b00000000000044000000000000be00000000000002000000000000af0000000000009e0000000000006c00000000000096000000000000150000000000007d0000000000001f0000000000006a000000000000760000000000004c000000000000ad0000000000002b00000000000053000000000000bd0000000000004b000000000000640000000000005b0000000000005b00000000000093000000000000410000000000007c000000000000b80000000000001700000000000006000000000000a700000000000061000000000000150000000000004c000000000000ad000000000000750000000000009200000000000064000000000000360000000000007c00000000000057000000000000c10000000000003e000000000000a300000000000044000000000000a1000000000000520000000000003a000000000000330000000000001d00000000000082000000000000990000000000001200000000000039000000000000240000000000009500000000000085000000000000910000000000004200000000000041000000000000c100000000000080000000000000210000000000005900000000000036000000000000150000000000009e000000000000070000000000000a0000000000007f0000000000004c000000000000c10000000000006c0000000000003d000000000000aa0000000000000f000000000000ad00000000000086000000000000380000000000001e00000000000047000000000000090000000000003a000000000000aa0000000000004b000000000000c100000000000004000000000000a0000000000000980000000000001b0000000000009c00000000000051000000000000b70000000000008900000000000049000000000000b1000000000000a400000000000022000000000000250000000000002800000000000004000000000000c20000000000007f00000000000033000000000000430000000000001f000000000000760000000000008d00000000000025000000000000bc0000000000003f000000000000af000000000000b9000000000000bc00000000000038000000000000a200000000000098000000000000520000000000007500000000000000000000000000790000000000002500000000000079000000000000c20000000000004e000000000000220000000000001100000000000048000000000000190000000000009c000000000000c30000000000001a0000000000003e00000000000048000000000000a40000000000008a0000000000004a000000000000970000000000002a0000000000007b00000000000083000000000000880000000000007400000000000099000000000000ba000000000000ab00000000000001, [(3, 0x200000000000007a000000000000740000000000005f0000000000001600000000000087000000000000920000000000009e0000000000001e00000000000082000000000000740000000000009f0000000000003500000000000009000000000000420000000000005d000000000000620000000000006700000000000050000000000000300000000000005f00000000000016000000000000a10000000000002b000000000000c20000000000009b00000000000088000000000000c2000000000000040000000000004f00000000000006000000000000340000000000009f00000000000067000000000000950000000000005600000000000039000000000000210000000000008400000000000088000000000000390000000000005300000000000049000000000000a20000000000005c0000000000007b0000000000005800000000000021000000000000ab000000000000b60000000000003f000000000000490000000000002300000000000008000000000000c40000000000004b0000000000000b0000000000004500000000000097000000000000a4000000000000660000000000000c0000000000000a000000000000320000000000003e0000000000004f00000000000095000000000000b600000000000045000000000000810000000000002c000000000000010000000000007b0000000000005f0000000000005e000000000000ad0000000000005e00000000000036000000000000250000000000006900000000000059000000000000b60000000000006f0000000000007a0000000000003c000000000000c10000000000000e0000000000005c0000000000004a0000000000009900000000000096000000000000410000000000001d000000000000800000000000002700000000000086000000000000540000000000003400000000000087000000000000900000000000002800000000000036000000000000580000000000002000000000000012000000000000640000000000007500000000000096000000000000510000000000002000000000000022000000000000750000000000004e0000000000006c000000000000500000000000007e0000000000004a0000000000004d000000000000820000000000003c0000000000003b00000000000069000000000000660000000000006f0000000000008f0000000000000700000000000082000000000000990000000000004d0000000000005a0000000000009500000000000043000000000000ab000000000000bb00000000000080000000000000920000000000009a000000000000ad0000000000005500000000000047000000000000710000000000008100000000000020000000000000a4000000000000730000000000009d000000000000a40000000000001c000000000000bc000000000000ae0000000000000100000000000058000000000000af0000000000005c00000000000030000000000000a4000000000000730000000000008e000000000000b00000000000000300000000000066000000000000c5000000000000a000000000000069000000000000c50000000000005a00000000000096000000000000b900000000000011000000000000110000000000003a0000000000000f000000000000990000000000002a00000000000073000000000000140000000000006b0000000000006a0000000000000b00000000000072000000000000770000000000005d0000000000002a000000000000610000000000007c0000000000007a00000000000067000000000000210000000000002e00000000000095000000000000840000000000007f0000000000009000000000000060000000000000370000000000001d0000000000007d0000000000007e00000000000051000000000000be, 0x4c000000000000a1000000000000330000000000007800000000000093000000000000a200000000000045000000000000a4000000000000180000000000003b000000000000690000000000008e0000000000003d0000000000008b00000000000065000000000000a90000000000008f000000000000920000000000007100000000000054000000000000470000000000004400000000000097000000000000680000000000005f0000000000006f000000000000bc000000000000b10000000000000e0000000000007d0000000000004a0000000000005d0000000000000100000000000004000000000000480000000000000600000000000001000000000000940000000000003c000000000000b300000000000058000000000000b40000000000007f00000000000048000000000000c60000000000004c000000000000c30000000000002b000000000000be000000000000c300000000000058000000000000610000000000009c00000000000097000000000000950000000000009b0000000000004a0000000000003c000000000000590000000000001a000000000000aa000000000000860000000000006d0000000000008f00000000000059000000000000070000000000002a0000000000004f0000000000002700000000000092000000000000020000000000000d0000000000005d00000000000035000000000000a60000000000008e0000000000001d0000000000004e00000000000076000000000000bc000000000000c0000000000000880000000000003e0000000000003e00000000000099000000000000c10000000000004f0000000000001600000000000038000000000000700000000000004c00000000000099000000000000940000000000005d000000000000b70000000000004a000000000000620000000000003200000000000024000000000000c4000000000000b60000000000000f0000000000006a000000000000520000000000009d00000000000033000000000000ab000000000000b30000000000000f000000000000910000000000008d000000000000b3000000000000b20000000000008a000000000000ab0000000000008f0000000000001e00000000000025000000000000b500000000000012000000000000040000000000005c000000000000410000000000000600000000000008000000000000390000000000003b00000000000034000000000000b900000000000063000000000000aa000000000000be000000000000b7000000000000470000000000002900000000000007000000000000ad0000000000003f000000000000ba000000000000350000000000005b000000000000900000000000009c00000000000044000000000000b10000000000001400000000000067000000000000b500000000000046000000000000090000000000008a000000000000b8000000000000bd0000000000004d00000000000031000000000000510000000000001600000000000007000000000000bd000000000000300000000000006200000000000043000000000000390000000000005e0000000000000b00000000000005000000000000b70000000000003b000000000000410000000000003d000000000000210000000000008e000000000000450000000000007b000000000000ab0000000000003e000000000000ab0000000000003b000000000000ba00000000000024000000000000700000000000002f0000000000005f00000000000055000000000000bd000000000000a0000000000000bd00000000000070000000000000790000000000000300000000000069000000000000a5000000000000a700000000000015000000000000800000000000000c0000000000005500000000000088000000000000b90000000000002f00000000000053), (67, 0x82000000000000090000000000003e00000000000009000000000000ae0000000000009d000000000000ba00000000000072000000000000a70000000000002e00000000000023000000000000730000000000006c000000000000ae0000000000008b00000000000047000000000000590000000000002d000000000000c500000000000063000000000000650000000000008800000000000019000000000000a300000000000055000000000000b000000000000092000000000000b50000000000005d00000000000058000000000000a900000000000069000000000000050000000000007e0000000000008400000000000074000000000000360000000000003b0000000000003c0000000000007c0000000000003700000000000000000000000000bc000000000000c40000000000007e0000000000004e0000000000007a0000000000007b000000000000a40000000000005400000000000018000000000000980000000000009e0000000000000c0000000000002b0000000000005d000000000000920000000000002f0000000000008300000000000075000000000000b5000000000000860000000000003b000000000000bf000000000000c60000000000002e00000000000021000000000000a500000000000016000000000000800000000000006e00000000000028000000000000b800000000000076000000000000b300000000000058000000000000c60000000000005a0000000000007e00000000000042000000000000130000000000000b00000000000026000000000000a7000000000000550000000000002c000000000000840000000000004e0000000000004b000000000000690000000000008200000000000048000000000000af000000000000460000000000004000000000000094000000000000140000000000001a00000000000064000000000000bf000000000000ad000000000000c6000000000000a500000000000005000000000000990000000000007a0000000000009d000000000000570000000000005f00000000000092000000000000aa0000000000008400000000000083000000000000850000000000007f000000000000a30000000000001c000000000000a4000000000000a40000000000005b000000000000b40000000000000e000000000000a700000000000046000000000000400000000000005b00000000000076000000000000040000000000004d000000000000440000000000000c000000000000810000000000001d0000000000005b0000000000008b000000000000900000000000007000000000000073000000000000010000000000009b000000000000c40000000000000c0000000000004000000000000037000000000000280000000000006a0000000000004c0000000000002f0000000000001e0000000000000900000000000099000000000000020000000000001f00000000000016000000000000bd000000000000aa00000000000001000000000000ac0000000000004600000000000067000000000000a80000000000006c00000000000094000000000000c60000000000002b0000000000000100000000000068000000000000370000000000004f000000000000c200000000000083000000000000160000000000007d000000000000a4000000000000b7000000000000830000000000006200000000000001000000000000680000000000000e000000000000b9000000000000410000000000007d0000000000008b000000000000c20000000000008e00000000000077000000000000ad000000000000570000000000007c000000000000410000000000003f0000000000001200000000000065000000000000ba00000000000063000000000000aa000000000000ba0000000000006d00000000000067, 0xc50000000000006d0000000000004a00000000000005000000000000b9000000000000b6000000000000b40000000000002c000000000000c1000000000000c60000000000003b000000000000430000000000003d00000000000042000000000000840000000000009500000000000084000000000000a30000000000002500000000000030000000000000630000000000006f00000000000004000000000000bf0000000000000600000000000006000000000000040000000000005e0000000000006d00000000000024000000000000bf000000000000990000000000008b000000000000330000000000002b00000000000006000000000000ae000000000000560000000000005800000000000034000000000000a200000000000083000000000000630000000000003900000000000058000000000000bd000000000000020000000000006b0000000000000b000000000000ab0000000000005d00000000000068000000000000350000000000004e000000000000a2000000000000c5000000000000a60000000000006e0000000000000e00000000000073000000000000490000000000003f00000000000039000000000000be000000000000bc0000000000007c000000000000750000000000005b000000000000590000000000000f0000000000000f000000000000310000000000001e00000000000072000000000000900000000000007a000000000000500000000000007a00000000000000000000000000a40000000000004e0000000000008d0000000000001f000000000000af0000000000006f000000000000720000000000003e000000000000bb000000000000af0000000000009000000000000083000000000000a200000000000087000000000000400000000000003f000000000000070000000000006200000000000047000000000000bb0000000000009f000000000000060000000000006a0000000000009400000000000072000000000000480000000000001a000000000000c00000000000000f000000000000c500000000000073000000000000b70000000000001400000000000052000000000000080000000000006a00000000000059000000000000be0000000000007f000000000000b4000000000000870000000000005800000000000053000000000000bd0000000000000a0000000000006800000000000082000000000000560000000000006c00000000000031000000000000380000000000006900000000000045000000000000680000000000004b000000000000340000000000009e0000000000006d000000000000540000000000009800000000000084000000000000a40000000000004f000000000000bf0000000000004e000000000000370000000000009d00000000000008000000000000610000000000009d000000000000770000000000005e00000000000099000000000000a100000000000029000000000000ad0000000000001600000000000065000000000000200000000000007a0000000000007d00000000000058000000000000100000000000006b0000000000008d0000000000004a000000000000780000000000003a0000000000005c00000000000052000000000000250000000000000a000000000000650000000000001f000000000000790000000000009a000000000000390000000000007a000000000000440000000000006c00000000000088000000000000bc000000000000b0000000000000270000000000003f000000000000730000000000005c0000000000006100000000000065000000000000450000000000008c00000000000036000000000000050000000000004c000000000000540000000000000500000000000081000000000000110000000000007b000000000000080000000000007700000000000046)])
  ]⟩

private def e_229 : A115257H3.CertEntry :=
  ⟨229, 53, 20, 26, 48, [
    (2, 0x100000000000e000000000017, 0x27000000000001, [(2, 0x2, 0x1000000000007)]),
    (4, 0x100000000000e00000000000600000000001f000000000016, 0x2b00000000001f000000000027000000000001, [(2, 0x2600000000002d000000000007, 0x1f00000000001d00000000002c000000000034)]),
    (223, 0x100000000001d00000000000600000000000100000000000700000000001a00000000002c00000000000a00000000000400000000002300000000001100000000002000000000002400000000002e00000000000400000000002000000000001f00000000001000000000002600000000001600000000002800000000003300000000002200000000000900000000003200000000001500000000000200000000002900000000001200000000001800000000001c00000000001400000000000100000000001c00000000000300000000002100000000000800000000003100000000001a00000000001100000000002000000000000b00000000001800000000001e00000000000b00000000003000000000000a00000000002300000000003200000000000e00000000003400000000002300000000000c00000000000700000000000c00000000000300000000002800000000000c00000000003300000000002000000000002700000000001800000000001b00000000003000000000003400000000002f00000000000800000000001200000000000b00000000003400000000000a00000000003000000000001e00000000000900000000002000000000003200000000001500000000001d00000000000100000000001c00000000002900000000001000000000000e00000000002400000000000900000000001b00000000000700000000001d00000000001000000000000200000000001500000000002d00000000002900000000002200000000001000000000000900000000000500000000002600000000002800000000002100000000000e00000000001e00000000001d00000000002400000000000000000000000400000000000700000000001a00000000002200000000000600000000003000000000000a00000000000200000000000300000000001200000000001700000000000500000000001500000000001200000000000400000000000200000000001300000000002a00000000001000000000000700000000001200000000000800000000002600000000000700000000002f00000000000a00000000001100000000002d00000000000b00000000002300000000002f00000000001f00000000000200000000000100000000001300000000000c00000000001700000000001d00000000002a00000000000000000000000d00000000000900000000000500000000000000000000002f00000000002200000000003400000000001600000000002a00000000000a00000000001c00000000001d00000000001400000000000d00000000000c00000000002e00000000000700000000000500000000002100000000000e00000000001e00000000000200000000001900000000000600000000001600000000003300000000002900000000002700000000001d00000000002300000000000e00000000000e00000000001f00000000000b00000000001400000000001800000000000500000000003300000000000300000000000e00000000001f00000000001600000000001b00000000000700000000001b00000000003400000000002b00000000000f00000000001d00000000002500000000000c00000000001d00000000000800000000000900000000000200000000001200000000003000000000002f00000000002b00000000002a00000000003100000000003400000000002000000000001c00000000002b00000000002d00000000002100000000002600000000002900000000000b00000000002400000000002e00000000000500000000002f00000000001400000000000f00000000000c000000000022000000000031, 0x2200000000001600000000001600000000001000000000001400000000002500000000002f00000000001800000000002b00000000002100000000000100000000001a00000000001900000000002d00000000000900000000001700000000002300000000001500000000000b00000000003100000000002b00000000002b00000000000b00000000002200000000002e00000000002c00000000003400000000001700000000000400000000000e00000000001000000000000b00000000000e00000000003400000000002c00000000002c00000000002f00000000001d00000000003200000000002600000000001600000000000000000000000600000000001300000000003300000000001600000000000700000000003200000000000100000000001200000000000c00000000000e00000000002f00000000001a00000000001b00000000001100000000002c00000000001400000000000600000000002300000000000400000000000000000000001200000000000d00000000000200000000000d00000000002500000000003400000000000500000000003300000000000800000000002700000000001000000000002000000000002000000000001b00000000002700000000002d00000000003400000000001b00000000001c00000000000c00000000000000000000000600000000002300000000000a00000000000a00000000001800000000001000000000003300000000002300000000001100000000000800000000001400000000003000000000002800000000002a00000000000b00000000000400000000000600000000003200000000000d00000000000f00000000003000000000001f00000000001800000000001e00000000002600000000003100000000000400000000001c00000000002500000000001600000000002400000000000d00000000001200000000001100000000001400000000001800000000000300000000000b00000000002500000000001600000000001b00000000000d00000000003100000000001000000000001200000000002200000000000000000000000c00000000000b00000000003200000000001500000000002d00000000002500000000001f00000000000300000000000100000000001100000000002200000000001200000000001100000000001a00000000001900000000002100000000001500000000000300000000000300000000001100000000002d00000000001a00000000001100000000000200000000000700000000002e00000000003200000000002000000000000900000000002f00000000002d00000000003100000000001400000000001200000000003100000000002e00000000002400000000002b00000000000e00000000001d00000000000800000000003100000000002a00000000001500000000001b00000000000300000000000300000000002600000000000800000000002800000000002100000000001b00000000000f00000000000b00000000002000000000003100000000001200000000001800000000002e00000000000a00000000000a00000000000c00000000003000000000002300000000003200000000002800000000000700000000000000000000002200000000002200000000002400000000002000000000002400000000002800000000000e00000000001700000000000300000000000200000000000a00000000000600000000001100000000003100000000000f00000000000b000000000012000000000034000000000009000000000033000000000032000000000014000000000028000000000018000000000001, [(223, 0x1500000000002300000000000e00000000000900000000001c00000000000300000000000e00000000000000000000000900000000002f00000000001f00000000001300000000000500000000002d00000000000700000000000c00000000000d00000000001300000000000100000000001400000000000400000000000100000000000700000000000d00000000001100000000002100000000001700000000001300000000001700000000002f00000000000900000000001200000000000300000000001700000000002800000000000d00000000002200000000000300000000003100000000001a00000000001f00000000002100000000001200000000000300000000000000000000002600000000001c00000000000400000000001a00000000001c00000000001500000000002500000000000d, 0x2000000000002d00000000000b00000000002b00000000001c00000000001600000000001000000000001500000000000e00000000000900000000001b00000000002600000000002a00000000001300000000002900000000002100000000002400000000002a00000000001600000000001300000000002e00000000001d00000000001b00000000001100000000000000000000002600000000001d00000000002d00000000002400000000002800000000002800000000000300000000001500000000002700000000000700000000002000000000001000000000001300000000000d00000000002500000000003100000000001600000000000800000000000f00000000000300000000002700000000002800000000001300000000001400000000002100000000001600000000002800000000003000000000001900000000002900000000003100000000000100000000000500000000000700000000002f00000000000700000000003200000000001c00000000001700000000003200000000001d00000000001100000000002f00000000003100000000001900000000003400000000001e00000000000700000000001b00000000002600000000002e00000000001f00000000002500000000000000000000002f00000000003200000000002700000000000700000000001200000000002700000000001400000000002900000000002a00000000000400000000000000000000001c00000000003100000000002700000000001600000000000600000000000500000000000e00000000001c00000000000400000000000b00000000002b00000000000700000000002d00000000000900000000003300000000001900000000001900000000000900000000000e00000000001900000000000800000000000f00000000001e00000000001b00000000000600000000003300000000001e00000000002c00000000000400000000002a00000000002600000000000700000000001e00000000001500000000002100000000002200000000002200000000002600000000001e00000000001900000000002000000000002a00000000001200000000002c00000000000400000000002900000000002800000000001b00000000002f00000000000800000000000000000000000400000000000600000000003300000000001a00000000001200000000003000000000000600000000002d00000000001500000000002200000000000900000000001f00000000001300000000002900000000002900000000001900000000000e00000000001300000000000200000000000600000000001a00000000001800000000001900000000003300000000002600000000002b00000000000800000000000200000000003200000000002600000000001800000000003300000000001500000000002400000000001e00000000000600000000001900000000000400000000001e00000000001300000000003300000000002400000000002000000000001700000000000600000000000d00000000000f00000000001000000000003100000000000100000000002c00000000001100000000000100000000001000000000000b00000000000a00000000001200000000001b00000000000d00000000002c00000000001100000000003400000000001900000000001200000000002a00000000001500000000002f00000000000400000000002d00000000001600000000003000000000000900000000000a00000000001e00000000001600000000001100000000000c00000000000800000000000700000000001600000000000500000000001d)])
  ]⟩

private def e_231 : A115257H3.CertEntry :=
  ⟨231, 73, 21, 28, 52, [
    (1, 0x10000000000025, 0, []),
    (1, 0x1000000000002e, 0, []),
    (229, 0x100000000000430000000000000000000000001b000000000001f000000000000c000000000000b0000000000035000000000004200000000000170000000000035000000000001e000000000000b0000000000007000000000001e00000000000260000000000029000000000000c00000000000440000000000039000000000003c0000000000016000000000003c000000000003500000000000250000000000042000000000002f000000000003c00000000000150000000000047000000000002c0000000000047000000000001c000000000002e000000000003e000000000000900000000000120000000000033000000000001900000000000250000000000004000000000003a000000000003a00000000000390000000000043000000000003f0000000000013000000000002800000000000270000000000004000000000000c00000000000070000000000013000000000000e0000000000007000000000002e0000000000024000000000002a000000000004200000000000350000000000045000000000003e0000000000038000000000003a000000000001e000000000002d000000000001c00000000000480000000000017000000000000c000000000000800000000000090000000000012000000000003700000000000010000000000025000000000002700000000000240000000000021000000000001c000000000003c000000000002300000000000260000000000021000000000000d000000000003000000000000280000000000036000000000001900000000000200000000000037000000000001a000000000002d000000000003f00000000000080000000000001000000000003e0000000000040000000000001c000000000001b000000000003300000000000380000000000014000000000001d000000000000f0000000000033000000000002e000000000002600000000000360000000000032000000000000a00000000000400000000000006000000000000100000000000470000000000046000000000000300000000000270000000000034000000000002b0000000000035000000000000e000000000001c0000000000037000000000002f0000000000011000000000003f000000000000100000000000010000000000028000000000000f0000000000019000000000003e000000000002e000000000000c000000000003f000000000002b0000000000013000000000003e00000000000260000000000013000000000001f0000000000038000000000002900000000000360000000000032000000000002e000000000004300000000000060000000000018000000000001300000000000400000000000022000000000003100000000000130000000000044000000000003f0000000000048000000000003b000000000000f000000000002000000000000470000000000006000000000004400000000000280000000000030000000000003a000000000000e00000000000200000000000038000000000001e000000000001e0000000000038000000000003e000000000000f000000000002700000000000460000000000020000000000002a00000000000120000000000017000000000000900000000000010000000000002000000000001e000000000001300000000000450000000000029000000000002f000000000002f0000000000037000000000003000000000000070000000000043000000000002d000000000003500000000000290000000000032000000000001100000000000430000000000022000000000001100000000000460000000000004000000000001d0000000000038000000000000e0000000000020000000000000f000000000003f000000000002f000000000003400000000000050000000000044000000000000800000000000230000000000032000000000000900000000000010000000000025000000000002700000000000130000000000041000000000001f000000000001d0000000000043000000000000c000000000001600000000000090000000000018, 0x150000000000017000000000003e000000000003f0000000000043000000000000c000000000002200000000000380000000000025000000000001c000000000004300000000000060000000000031000000000003200000000000010000000000043000000000002200000000000330000000000043000000000003a000000000001e00000000000080000000000037000000000001e000000000001a00000000000460000000000041000000000001700000000000240000000000048000000000001f000000000003d000000000002600000000000160000000000012000000000002f00000000000010000000000042000000000003f000000000003c000000000002a00000000000110000000000048000000000002a000000000003c0000000000004000000000001c00000000000070000000000011000000000000f0000000000012000000000003c0000000000031000000000003f000000000002d0000000000028000000000002b000000000004500000000000320000000000022000000000003d0000000000047000000000002c000000000000c00000000000130000000000031000000000003c00000000000390000000000000000000000003900000000000430000000000009000000000003200000000000230000000000024000000000002100000000000040000000000035000000000000d0000000000048000000000003b000000000002d0000000000038000000000004300000000000140000000000043000000000001400000000000000000000000005000000000001d000000000003e0000000000017000000000002b00000000000210000000000010000000000001a0000000000012000000000002800000000000030000000000005000000000001a000000000001f00000000000090000000000011000000000001a00000000000230000000000026000000000001500000000000120000000000019000000000003600000000000100000000000009000000000001d0000000000033000000000002100000000000170000000000007000000000000d000000000001500000000000290000000000023000000000001f0000000000036000000000002c00000000000430000000000020000000000004000000000000470000000000039000000000002b0000000000038000000000002400000000000260000000000014000000000002d00000000000080000000000039000000000001a000000000002b000000000002e00000000000220000000000024000000000003600000000000470000000000024000000000001c00000000000240000000000033000000000000100000000000060000000000013000000000003a000000000002f00000000000160000000000022000000000003b00000000000440000000000010000000000002a000000000003200000000000240000000000043000000000001d000000000002b000000000000300000000000210000000000007000000000004100000000000070000000000026000000000000600000000000150000000000043000000000000b000000000003e0000000000048000000000000f000000000004700000000000420000000000021000000000002e0000000000007000000000002e00000000000110000000000023000000000000c0000000000007000000000003c0000000000038000000000002600000000000460000000000009000000000002a00000000000160000000000035000000000003f000000000000500000000000020000000000016000000000001f0000000000009000000000001a0000000000027000000000003b00000000000040000000000043000000000002a00000000000360000000000025000000000000c00000000000070000000000045000000000001c0000000000028000000000003d000000000002400000000000080000000000008000000000002b00000000000130000000000026000000000002900000000000170000000000041000000000002b000000000002400000000000060000000000001, [(229, 0x140000000000002000000000004000000000000310000000000029000000000002d00000000000060000000000046000000000003f000000000001800000000000160000000000009000000000000f000000000004500000000000150000000000043000000000002d00000000000030000000000043000000000000000000000000120000000000041000000000004400000000000260000000000014000000000000d000000000002c000000000001300000000000280000000000043000000000002f000000000002e0000000000011000000000003700000000000280000000000046000000000003f0000000000014000000000000d0000000000009000000000002f00000000000250000000000043000000000003b000000000002a000000000003a000000000001200000000000270000000000002000000000002d00000000000130000000000035000000000000400000000000200000000000030000000000002f000000000003d000000000002d00000000000150000000000034000000000003400000000000120000000000033000000000002a0000000000015000000000000a0000000000029000000000000e000000000002b000000000001c000000000003200000000000470000000000046, 0x35000000000002d0000000000015000000000000e0000000000011000000000004500000000000470000000000010000000000002c000000000003c0000000000005000000000004800000000000010000000000000000000000004100000000000010000000000022000000000001c0000000000004000000000003b00000000000110000000000013000000000004300000000000360000000000029000000000000400000000000120000000000048000000000003c0000000000028000000000003800000000000050000000000030000000000003e000000000001d0000000000035000000000001e000000000000b000000000003000000000000000000000000005000000000000d000000000002700000000000440000000000011000000000002c000000000002d000000000002a000000000002800000000000300000000000014000000000000a0000000000023000000000003900000000000290000000000040000000000001e000000000001300000000000290000000000045000000000001c0000000000048000000000003f000000000001a000000000001300000000000210000000000004000000000001d000000000003f000000000001700000000000060000000000015000000000001f0000000000025000000000001e000000000002c000000000003b0000000000023000000000000d0000000000043000000000001a000000000003f0000000000026000000000001b00000000000100000000000011000000000002100000000000280000000000002000000000003f000000000003e00000000000480000000000015000000000001700000000000420000000000032000000000001c0000000000037000000000002c0000000000023000000000002c0000000000005000000000000300000000000070000000000037000000000003a000000000000e0000000000021000000000003e0000000000016000000000004200000000000270000000000010000000000000b000000000003a0000000000026000000000003d000000000001b0000000000025000000000000200000000000460000000000005000000000000e0000000000017000000000002b000000000000e000000000003d00000000000140000000000045000000000000c000000000001b000000000002700000000000070000000000018000000000001600000000000150000000000028000000000003d000000000002b00000000000230000000000009000000000000f000000000002600000000000370000000000008000000000003b000000000000a0000000000018000000000001a000000000001700000000000260000000000007000000000002300000000000070000000000010000000000002c00000000000110000000000000000000000004500000000000400000000000027000000000004000000000000110000000000048000000000000900000000000460000000000028000000000000d0000000000021000000000002f00000000000090000000000023000000000001b000000000001300000000000150000000000001000000000004000000000000480000000000016000000000003700000000000110000000000006000000000001b000000000002000000000000300000000000021000000000002c000000000002a000000000003700000000000120000000000034000000000002e000000000000f0000000000020000000000000600000000000100000000000019000000000003f0000000000010000000000000a000000000003a000000000000700000000000470000000000017000000000002d0000000000041000000000003d0000000000012000000000001d0000000000021000000000000400000000000260000000000010000000000002e00000000000260000000000045000000000000b000000000003b00000000000460000000000035000000000001b00000000000040000000000031000000000002b0000000000027000000000002a000000000001400000000000150000000000047)])
  ]⟩

private def e_233 : A115257H3.CertEntry :=
  ⟨233, 109, 22, 29, 52, [
    (8, 0x1000000000001900000000000590000000000003000000000001b000000000002b000000000000c00000000000580000000000007, 0x130000000000053000000000001e000000000003c0000000000031000000000006400000000000540000000000001, [(2, 0x2e000000000000f000000000002700000000000170000000000049000000000000c0000000000027, 0xb000000000005f0000000000044000000000002c0000000000061000000000000900000000000690000000000029)]),
    (8, 0x1000000000000b00000000000680000000000027000000000004c000000000004a000000000000b00000000000670000000000045, 0x3d000000000001b00000000000600000000000029000000000002e000000000001100000000000620000000000001, [(2, 0x5100000000000440000000000052000000000001d000000000006b000000000006a000000000005d, 0x300000000000038000000000005c000000000006400000000000660000000000029000000000003e0000000000053)]),
    (28, 0x10000000000017000000000003f000000000001b00000000000370000000000006000000000006700000000000330000000000042000000000003800000000000450000000000019000000000001b000000000002d0000000000057000000000005f0000000000049000000000006500000000000660000000000028000000000000300000000000550000000000054000000000006a00000000000600000000000015000000000003b000000000001e0000000000056, 0x60000000000002900000000000410000000000000000000000006100000000000580000000000036000000000004a000000000002f000000000002c0000000000014000000000006900000000000620000000000012000000000001b000000000003900000000000320000000000015000000000005a00000000000210000000000020000000000005d0000000000069000000000002b000000000004e000000000001e00000000000560000000000001, [(2, 0x24000000000001b000000000001e000000000002e0000000000019000000000002f000000000001400000000000290000000000041000000000006600000000000310000000000047000000000004f000000000004800000000000610000000000056000000000002b00000000000090000000000043000000000003c000000000000d00000000000150000000000029000000000003b0000000000037000000000001e0000000000035, 0x25000000000002500000000000610000000000015000000000004f00000000000570000000000053000000000000b000000000000800000000000130000000000047000000000002900000000000230000000000018000000000003d000000000004c000000000003f000000000004100000000000660000000000004000000000002c0000000000055000000000004d00000000000510000000000023000000000001100000000000240000000000065), (7, 0x2a000000000001d00000000000460000000000053000000000005b0000000000044000000000005c00000000000000000000000028000000000004f00000000000610000000000056000000000006900000000000430000000000005000000000006b0000000000034000000000000a000000000002600000000000590000000000019000000000004c00000000000060000000000057000000000004e0000000000008000000000004c, 0x5d000000000003a000000000004d00000000000230000000000059000000000004c000000000001b000000000002b0000000000034000000000005e0000000000051000000000003c000000000002f00000000000640000000000057000000000000d0000000000045000000000006a000000000006600000000000590000000000064000000000001b000000000001f0000000000049000000000002c000000000002200000000000570000000000052)]),
    (38, 0x1000000000002f000000000002c0000000000068000000000003f000000000001a000000000006b000000000002f000000000001c000000000002a000000000000d000000000004f0000000000032000000000005e00000000000100000000000057000000000005b0000000000032000000000001600000000000240000000000033000000000003d000000000003f000000000001400000000000090000000000035000000000000300000000000240000000000004000000000001a00000000000170000000000015000000000003e000000000004c0000000000068000000000002e00000000000520000000000050000000000003c, 0xd000000000000b000000000004e0000000000032000000000001e00000000000610000000000031000000000003f0000000000036000000000005e0000000000009000000000001e00000000000650000000000068000000000005400000000000410000000000010000000000005400000000000520000000000012000000000003700000000000610000000000051000000000000a0000000000017000000000004c00000000000000000000000015000000000000c000000000000d000000000001d0000000000046000000000005d00000000000330000000000035000000000005e000000000003e0000000000001, [(2, 0x3b000000000000f000000000004c000000000003e0000000000024000000000001a000000000001a00000000000200000000000029000000000003e000000000002d000000000002e00000000000050000000000049000000000000d000000000000e000000000005f0000000000045000000000005c00000000000010000000000014000000000003d0000000000009000000000004d0000000000011000000000003400000000000000000000000046000000000000c000000000006600000000000190000000000032000000000006200000000000280000000000051000000000001f0000000000063, 0x27000000000000a00000000000290000000000069000000000005100000000000340000000000010000000000003500000000000350000000000050000000000001c000000000000200000000000220000000000006000000000003c000000000003b000000000000d000000000001b00000000000410000000000037000000000001c00000000000080000000000059000000000000b00000000000170000000000063000000000003e00000000000100000000000008000000000000a000000000003f00000000000230000000000019000000000000b0000000000019000000000005000000000000130000000000011), (19, 0x3a0000000000040000000000004c000000000001c0000000000036000000000002a000000000002b00000000000630000000000017000000000000200000000000680000000000016000000000000200000000000050000000000064000000000004c0000000000057000000000006100000000000140000000000062000000000005d000000000001f000000000000f000000000000600000000000080000000000027000000000001a0000000000003000000000001f00000000000090000000000043000000000003100000000000680000000000024000000000005100000000000650000000000021, 0x1d000000000001d000000000006800000000000610000000000033000000000003e0000000000044000000000004600000000000430000000000062000000000001e000000000002b000000000002f00000000000430000000000010000000000000f000000000003e000000000001e000000000004500000000000160000000000010000000000000a000000000000b00000000000500000000000049000000000004d00000000000500000000000046000000000002a000000000003b000000000000c0000000000051000000000001f000000000004900000000000410000000000061000000000002b000000000006b)]),
    (151, 0x1000000000000700000000000170000000000024000000000002c0000000000039000000000004100000000000540000000000059000000000001d00000000000450000000000036000000000000f00000000000310000000000025000000000006b0000000000048000000000005c000000000005f000000000006a0000000000043000000000002d000000000001b000000000004e000000000002d000000000003a00000000000090000000000012000000000003800000000000140000000000003000000000003f0000000000008000000000006b00000000000330000000000069000000000003e000000000002c000000000006a0000000000015000000000005b000000000001e000000000001000000000000600000000000045000000000004800000000000190000000000054000000000000b0000000000033000000000003e000000000004a0000000000040000000000001f00000000000600000000000013000000000000f000000000004b00000000000010000000000067000000000001f000000000004200000000000480000000000012000000000003b00000000000090000000000025000000000000c000000000001e000000000002900000000000520000000000041000000000005d00000000000440000000000064000000000003b0000000000020000000000002200000000000220000000000034000000000006a00000000000600000000000040000000000002a000000000001f00000000000410000000000002000000000004e000000000001300000000000550000000000028000000000003e0000000000001000000000000f00000000000390000000000004000000000005f000000000003b000000000000e000000000002c0000000000004000000000002a0000000000027000000000003d00000000000380000000000014000000000004100000000000420000000000004000000000006400000000000610000000000061000000000000e000000000000e000000000005c000000000001b000000000000e0000000000057000000000002d000000000001200000000000570000000000061000000000003a0000000000065000000000005c00000000000340000000000051000000000000c0000000000069000000000006c0000000000021000000000003f00000000000410000000000064000000000005e000000000004d00000000000600000000000032000000000003b000000000000f0000000000034000000000005700000000000520000000000062000000000001f0000000000030000000000002c000000000002e000000000004f000000000001e00000000000020000000000047, 0x1f00000000000610000000000016000000000005f000000000002d000000000000700000000000380000000000007000000000000e00000000000510000000000068000000000000e0000000000048000000000001c00000000000010000000000029000000000004a0000000000041000000000001f000000000002000000000000690000000000028000000000004f000000000000f0000000000039000000000002d00000000000050000000000059000000000002100000000000070000000000005000000000004e000000000000d000000000002b00000000000100000000000056000000000002e000000000000b00000000000210000000000021000000000001c000000000003e0000000000043000000000002e0000000000027000000000001b00000000000480000000000059000000000005c000000000001c0000000000031000000000001a000000000006300000000000640000000000057000000000002a0000000000020000000000006b000000000003500000000000390000000000053000000000005200000000000300000000000065000000000000e000000000004a000000000003e00000000000060000000000015000000000001a000000000001400000000000360000000000063000000000000b000000000002300000000000400000000000025000000000001e000000000003f0000000000033000000000002b0000000000020000000000000d000000000001d000000000004b000000000002f000000000003d0000000000032000000000005200000000000400000000000032000000000003e0000000000010000000000003f000000000006b00000000000260000000000043000000000001e000000000004d0000000000045000000000001d000000000002e000000000002100000000000360000000000055000000000002e00000000000040000000000042000000000004e000000000002700000000000410000000000025000000000000a0000000000022000000000002200000000000210000000000021000000000006500000000000670000000000030000000000006c000000000005100000000000480000000000055000000000000700000000000590000000000017000000000005600000000000250000000000060000000000006a000000000004f000000000005f000000000000a00000000000650000000000002000000000004400000000000350000000000066000000000002500000000000300000000000011000000000005800000000000490000000000025000000000001200000000000090000000000034000000000001a00000000000660000000000001, [(151, 0x42000000000001600000000000430000000000061000000000000600000000000590000000000022000000000005d0000000000056000000000006b000000000006500000000000210000000000050000000000003900000000000200000000000037000000000000f000000000000a0000000000010000000000002a0000000000054000000000002200000000000500000000000049000000000005000000000000520000000000051000000000003200000000000220000000000058000000000003d0000000000016000000000004d000000000002400000000000390000000000027000000000000a000000000000d000000000002800000000000350000000000003000000000000c0000000000026000000000006b000000000002b00000000000550000000000066000000000003a000000000005b00000000000250000000000027000000000003f000000000005a0000000000007000000000003e000000000004500000000000160000000000035000000000000100000000000030000000000011000000000002b000000000003e0000000000052000000000004e00000000000450000000000053000000000004b00000000000530000000000029000000000004f00000000000640000000000055000000000002600000000000550000000000057000000000000a000000000006c000000000001d000000000006a000000000003b000000000002600000000000270000000000005000000000003d000000000003300000000000250000000000034000000000003a0000000000006000000000003e00000000000010000000000041000000000003b00000000000040000000000033000000000006b0000000000058000000000005a00000000000440000000000061000000000004d000000000002b00000000000120000000000055000000000001e0000000000064000000000000f000000000002b, 0x2b000000000003d000000000000500000000000280000000000049000000000005800000000000530000000000003000000000004f000000000003f000000000002c000000000003d0000000000014000000000004500000000000550000000000052000000000003e000000000003e000000000001e0000000000044000000000001a000000000002c0000000000067000000000000c0000000000000000000000003a0000000000046000000000001d0000000000012000000000003b00000000000080000000000023000000000005c0000000000018000000000004b000000000003a000000000001300000000000480000000000042000000000004c000000000004600000000000470000000000054000000000005f000000000005f00000000000670000000000047000000000004f000000000005a000000000004d000000000005d0000000000033000000000005f000000000000e000000000005b000000000002a0000000000040000000000001600000000000190000000000009000000000000a000000000006300000000000030000000000007000000000005d000000000001a0000000000030000000000003200000000000010000000000058000000000000d00000000000140000000000027000000000005d00000000000570000000000034000000000002d0000000000053000000000002b0000000000056000000000002c000000000006a00000000000690000000000059000000000001b0000000000069000000000000f00000000000070000000000003000000000003a000000000006c000000000001f000000000000800000000000230000000000034000000000005000000000000350000000000056000000000000500000000000220000000000021000000000003400000000000210000000000042000000000002b00000000000360000000000043000000000005c000000000002700000000000120000000000051000000000001d000000000002c000000000004c000000000005b000000000000d000000000005b000000000003b0000000000063000000000004a0000000000015000000000000900000000000690000000000066000000000006b000000000004000000000000000000000000036000000000003e00000000000630000000000051000000000006600000000000040000000000058000000000000e000000000003f00000000000410000000000055000000000005100000000000230000000000045000000000001d000000000005a000000000002e00000000000280000000000049000000000004d00000000000320000000000049000000000001b000000000003d)])
  ]⟩

private def e_235 : A115257H3.CertEntry :=
  ⟨235, 101, 22, 29, 52, [
    (2, 0x100000000000040000000000006, 0x610000000000001, [(2, 0x33, 0x4c0000000000033)]),
    (2, 0x10000000000043000000000004c, 0x220000000000001, [(2, 0x37, 0x4e0000000000058)]),
    (6, 0x1000000000000e0000000000036000000000001100000000000350000000000023000000000005c, 0x2100000000000040000000000040000000000002900000000000570000000000001, [(2, 0x1e00000000000050000000000009000000000003c000000000001b, 0x2c00000000000120000000000038000000000001500000000000270000000000007), (3, 0xc0000000000013000000000004c0000000000063000000000005f, 0x3d000000000002a0000000000022000000000001f00000000000340000000000027)]),
    (6, 0x1000000000005e00000000000200000000000025000000000001800000000000000000000000022, 0x5a0000000000062000000000003c000000000001100000000000070000000000001, [(2, 0x580000000000020000000000005d00000000000180000000000035, 0x3d000000000004a000000000003d0000000000031000000000002e0000000000016), (3, 0x220000000000023000000000004200000000000150000000000027, 0x10000000000013000000000000d0000000000044000000000003e000000000004d)]),
    (94, 0x100000000000290000000000030000000000004c0000000000023000000000000400000000000110000000000006000000000005f000000000002b000000000002e000000000005a000000000005b000000000004f0000000000002000000000002600000000000540000000000016000000000003100000000000210000000000061000000000004b000000000002f000000000000a00000000000130000000000010000000000001a000000000002a0000000000023000000000000d000000000001400000000000000000000000061000000000000e0000000000062000000000003d00000000000570000000000027000000000004f000000000003c0000000000008000000000002c00000000000530000000000047000000000001300000000000050000000000001000000000002d0000000000036000000000005e000000000001f000000000000f000000000005e00000000000080000000000043000000000003f000000000006000000000000210000000000029000000000005100000000000090000000000004000000000000d00000000000410000000000022000000000005f000000000004b000000000000c000000000006200000000000190000000000029000000000004f00000000000640000000000025000000000003400000000000040000000000017000000000005f000000000005a0000000000033000000000005d00000000000000000000000046000000000002400000000000530000000000064000000000003a000000000004c000000000001c0000000000063000000000005d0000000000029000000000004400000000000280000000000051, 0x45000000000001700000000000290000000000042000000000003e0000000000022000000000002a00000000000300000000000016000000000001e00000000000350000000000064000000000004100000000000190000000000044000000000005d000000000001100000000000410000000000044000000000001a00000000000150000000000013000000000001d000000000003900000000000360000000000064000000000005c0000000000015000000000000f000000000000d000000000000f000000000000a00000000000170000000000059000000000001900000000000230000000000002000000000001600000000000590000000000020000000000001d000000000005f000000000005900000000000570000000000000000000000001b000000000001d00000000000610000000000056000000000003e0000000000047000000000004100000000000240000000000060000000000003b000000000006100000000000260000000000025000000000005100000000000280000000000013000000000002f0000000000036000000000001e0000000000003000000000000c0000000000044000000000000b00000000000190000000000025000000000000f0000000000022000000000004f000000000000000000000000160000000000011000000000000c000000000003c0000000000012000000000004f0000000000005000000000005d000000000001c000000000006200000000000230000000000062000000000004000000000000180000000000006000000000002100000000000540000000000011000000000003c0000000000001, [(2, 0x320000000000010000000000004a000000000005e0000000000016000000000003e0000000000015000000000002b00000000000350000000000019000000000001d000000000005c0000000000033000000000004e000000000006100000000000220000000000050000000000002f000000000001f000000000000f00000000000290000000000054000000000001200000000000330000000000010000000000004800000000000330000000000064000000000005500000000000470000000000032000000000001e000000000001a000000000004a0000000000009000000000004a000000000005b000000000002e000000000005d000000000004d0000000000008000000000002c000000000004c0000000000002000000000002c000000000004100000000000580000000000052000000000005d000000000001700000000000490000000000005000000000000a0000000000039000000000005500000000000510000000000047000000000001000000000000450000000000026000000000001e0000000000062000000000002f0000000000058000000000003d0000000000043000000000004300000000000370000000000005000000000003b000000000001c000000000004b0000000000057000000000003b000000000001c0000000000059000000000000100000000000420000000000000000000000002200000000000510000000000036000000000002e0000000000044000000000005a000000000004e0000000000001000000000002700000000000520000000000033000000000005f000000000004a000000000005a, 0x510000000000040000000000005400000000000570000000000004000000000005f000000000000d000000000002600000000000330000000000039000000000003300000000000250000000000049000000000005a0000000000031000000000002c000000000001f000000000000a000000000000e00000000000490000000000058000000000001f000000000005d00000000000250000000000029000000000004b000000000005b0000000000005000000000003c000000000000c0000000000027000000000001100000000000170000000000006000000000001b00000000000290000000000005000000000002e00000000000090000000000039000000000002a000000000000c000000000001f000000000003a000000000003a0000000000022000000000003b0000000000061000000000005c000000000005300000000000380000000000015000000000003c000000000001500000000000380000000000040000000000001300000000000280000000000042000000000006300000000000540000000000048000000000004900000000000580000000000058000000000001c0000000000019000000000003e000000000005b0000000000052000000000002300000000000440000000000018000000000000b000000000003a0000000000004000000000005a00000000000280000000000063000000000000800000000000170000000000024000000000003f000000000000b000000000001e0000000000055000000000003b00000000000500000000000013000000000003d000000000005b000000000005a0000000000001000000000001b), (47, 0x100000000000047000000000004a000000000004700000000000570000000000016000000000004a0000000000035000000000003a00000000000390000000000020000000000001a000000000004d000000000001c000000000001a00000000000420000000000046000000000000c000000000000400000000000030000000000058000000000005000000000000530000000000063000000000002c0000000000015000000000000c000000000004f000000000001e000000000000c0000000000041000000000002000000000000280000000000032000000000000c000000000005c0000000000020000000000003b000000000002e000000000000200000000000020000000000027000000000000d0000000000038000000000001b000000000000c000000000005400000000000180000000000038000000000002e000000000004f0000000000049000000000001f0000000000060000000000006000000000000440000000000059000000000003d00000000000530000000000014000000000000a000000000001200000000000030000000000052000000000003700000000000020000000000007000000000001e00000000000410000000000029000000000003f000000000001d00000000000260000000000013000000000000b000000000002e000000000005700000000000200000000000008000000000004f00000000000250000000000021000000000004f00000000000220000000000028000000000001c0000000000053000000000003f000000000005600000000000250000000000016000000000000b0000000000054, 0x2f000000000004a000000000005b00000000000590000000000047000000000001f00000000000240000000000003000000000000f0000000000000000000000004c0000000000050000000000001c00000000000240000000000008000000000000b0000000000042000000000004600000000000220000000000034000000000004d000000000005a000000000005a000000000003d000000000003400000000000200000000000043000000000000b00000000000280000000000057000000000005b00000000000310000000000031000000000001600000000000550000000000036000000000003400000000000390000000000031000000000001400000000000070000000000009000000000005d000000000002c000000000003c00000000000550000000000021000000000003900000000000310000000000003000000000004f00000000000510000000000032000000000004a000000000002100000000000050000000000059000000000004b0000000000030000000000003d000000000001e000000000004b00000000000370000000000063000000000002400000000000090000000000012000000000005d0000000000037000000000002c0000000000047000000000004800000000000610000000000055000000000004000000000000180000000000009000000000004f000000000003c000000000000b0000000000037000000000002a0000000000060000000000000e000000000005f000000000003c000000000000b0000000000041000000000003e00000000000360000000000011000000000002300000000000280000000000007)]),
    (125, 0x10000000000057000000000002d00000000000510000000000062000000000000e00000000000540000000000036000000000002c000000000005b0000000000016000000000005b000000000003c0000000000035000000000004800000000000150000000000028000000000003b0000000000030000000000000e000000000000b0000000000015000000000004100000000000530000000000009000000000003e00000000000280000000000049000000000000f000000000005600000000000390000000000012000000000003d000000000005c0000000000037000000000003a000000000005f00000000000290000000000026000000000000f00000000000280000000000034000000000005a00000000000260000000000035000000000001800000000000030000000000037000000000002c000000000000c000000000003b0000000000005000000000003f0000000000037000000000004b00000000000610000000000008000000000002a000000000004700000000000450000000000013000000000005e0000000000023000000000000b0000000000016000000000003900000000000280000000000056000000000005e00000000000110000000000046000000000005d000000000000f000000000003a000000000004700000000000100000000000024000000000005d000000000000b0000000000040000000000005900000000000450000000000064000000000005000000000000040000000000037000000000000a000000000003a000000000005d000000000006000000000000590000000000006000000000001d0000000000037000000000003000000000000580000000000008000000000002000000000000370000000000057000000000005d000000000000b00000000000540000000000025000000000001b000000000004d0000000000006000000000003d000000000000b00000000000480000000000007000000000005500000000000410000000000064000000000003d0000000000052000000000001e0000000000040000000000000d000000000002800000000000040000000000062000000000001200000000000590000000000044000000000003f, 0x50000000000000a000000000001a000000000000b0000000000045000000000005a0000000000057000000000000e000000000000d000000000004f00000000000040000000000033000000000001600000000000130000000000035000000000000b00000000000550000000000009000000000004d000000000000e00000000000120000000000031000000000001d0000000000027000000000005e0000000000016000000000000400000000000390000000000020000000000005600000000000090000000000012000000000003a000000000000c000000000002c000000000001f00000000000200000000000060000000000003c000000000005c00000000000360000000000019000000000001d000000000006400000000000460000000000053000000000002a000000000000b000000000006200000000000160000000000012000000000002f000000000006000000000000480000000000020000000000003c00000000000450000000000052000000000001c0000000000059000000000004c000000000000800000000000350000000000045000000000003f000000000001b00000000000530000000000027000000000005d000000000001a000000000005b00000000000640000000000025000000000005f000000000004b000000000005600000000000160000000000054000000000000b00000000000180000000000058000000000003b00000000000560000000000033000000000002100000000000160000000000016000000000001e0000000000034000000000001a0000000000058000000000004500000000000210000000000052000000000003b000000000002300000000000510000000000040000000000002b000000000001200000000000280000000000008000000000005e000000000003c00000000000010000000000041000000000000a000000000004d000000000000f000000000005d000000000004c00000000000110000000000004000000000003600000000000330000000000003000000000004f0000000000001000000000004100000000000080000000000000000000000005a0000000000032000000000000e0000000000001, [(5, 0x42000000000002b000000000002b000000000004f000000000005c000000000000c0000000000045000000000000f00000000000610000000000008000000000004b000000000001100000000000240000000000004000000000002300000000000600000000000014000000000004d00000000000380000000000045000000000005a00000000000520000000000029000000000004400000000000610000000000042000000000002a000000000000000000000000270000000000029000000000004e000000000003b00000000000330000000000037000000000002f00000000000130000000000049000000000003600000000000050000000000047000000000000d000000000001000000000000370000000000047000000000004800000000000280000000000006000000000004200000000000200000000000014000000000001a000000000001f0000000000057000000000004c000000000004d0000000000032000000000004c00000000000470000000000045000000000005e0000000000010000000000002e0000000000031000000000006100000000000110000000000042000000000001a000000000002f0000000000048000000000006400000000000420000000000002000000000002700000000000050000000000053000000000004a0000000000033000000000004f000000000002e0000000000010000000000002d0000000000012000000000005900000000000230000000000023000000000003e0000000000003000000000004c000000000005f00000000000380000000000025000000000005a000000000004c00000000000520000000000009000000000001800000000000240000000000016000000000002600000000000320000000000025000000000003e000000000003d000000000001100000000000540000000000023000000000004e00000000000500000000000006000000000001e000000000000b00000000000490000000000009000000000003e000000000001a00000000000280000000000001000000000001e000000000003a000000000003d000000000000e000000000004500000000000400000000000011, 0x1e0000000000024000000000001c0000000000040000000000001b000000000000f00000000000410000000000032000000000001b000000000001f0000000000013000000000004300000000000320000000000036000000000002c000000000004c000000000002d000000000003d0000000000064000000000000c00000000000490000000000003000000000000d0000000000023000000000000e00000000000110000000000039000000000003c000000000003100000000000500000000000058000000000002800000000000210000000000001000000000005e000000000001d000000000004e0000000000012000000000001e000000000004300000000000180000000000023000000000003e00000000000460000000000046000000000000e000000000000a000000000000400000000000310000000000049000000000003400000000000270000000000047000000000000d000000000000f0000000000012000000000000200000000000630000000000051000000000002500000000000020000000000060000000000005000000000000630000000000025000000000000d0000000000053000000000000900000000000640000000000010000000000003b000000000000300000000000390000000000057000000000005600000000000130000000000058000000000002c000000000001c000000000003a0000000000015000000000002b0000000000020000000000001a0000000000047000000000002000000000000300000000000038000000000004d000000000005d0000000000039000000000003d000000000000f0000000000046000000000000d0000000000022000000000004e000000000000300000000000580000000000055000000000003d0000000000060000000000001e000000000004c000000000005d0000000000026000000000000c00000000000190000000000042000000000000000000000000070000000000009000000000004b0000000000023000000000002a00000000000140000000000045000000000004b000000000001900000000000320000000000000000000000000a0000000000046000000000001d0000000000044)])
  ]⟩

private def e_237 : A115257H3.CertEntry :=
  ⟨237, 1193, 29, 40, 80, [
    (4, 0x1000000000000000000fb0000000000000000036a000000000000000000ec0000000000000000019e, 0x2850000000000000000005b000000000000000003ae00000000000000000001, [(2, 0x1a20000000000000000048d00000000000000000382, 0x4290000000000000000031e00000000000000000048000000000000000000c3)]),
    (233, 0x1000000000000000003b20000000000000000013c000000000000000002d4000000000000000003b2000000000000000004a2000000000000000000ee000000000000000003a7000000000000000003250000000000000000047200000000000000000225000000000000000000f700000000000000000115000000000000000003ce000000000000000001ad000000000000000000cb000000000000000004230000000000000000036600000000000000000325000000000000000002d300000000000000000396000000000000000000bf000000000000000002a5000000000000000001bc000000000000000003be000000000000000000fc00000000000000000436000000000000000003950000000000000000016600000000000000000117000000000000000003230000000000000000011c000000000000000002f60000000000000000049e00000000000000000177000000000000000004630000000000000000025f0000000000000000031900000000000000000334000000000000000002f30000000000000000038a00000000000000000346000000000000000000d20000000000000000036c000000000000000002ab000000000000000003120000000000000000001f000000000000000001fb000000000000000003ff0000000000000000034a000000000000000001a30000000000000000010f0000000000000000037d000000000000000001100000000000000000043c0000000000000000036000000000000000000114000000000000000002d8000000000000000000b7000000000000000003400000000000000000009e0000000000000000019d00000000000000000308000000000000000001e0000000000000000000810000000000000000028b0000000000000000017400000000000000000223000000000000000002a2000000000000000001a8000000000000000003790000000000000000043c0000000000000000013d000000000000000001ce000000000000000000c40000000000000000010d000000000000000003f6000000000000000002c90000000000000000033e0000000000000000048e000000000000000001a5000000000000000003e20000000000000000030c000000000000000002fa000000000000000000340000000000000000021b0000000000000000019100000000000000000260000000000000000002ac000000000000000003e2000000000000000000e800000000000000000191000000000000000001a2000000000000000002b90000000000000000011400000000000000000128000000000000000000f00000000000000000044c0000000000000000004d0000000000000000043a000000000000000000e50000000000000000036b000000000000000002ca00000000000000000225000000000000000004590000000000000000020a000000000000000004080000000000000000049a0000000000000000002a0000000000000000043500000000000000000005000000000000000004410000000000000000003d0000000000000000007e000000000000000001d60000000000000000017f0000000000000000024d000000000000000001df0000000000000000045b000000000000000000970000000000000000014e00000000000000000224000000000000000001e9000000000000000000180000000000000000018100000000000000000345000000000000000001cc0000000000000000001e000000000000000002fa00000000000000000414000000000000000000a00000000000000000001b00000000000000000349000000000000000002350000000000000000031a0000000000000000004b000000000000000001ef000000000000000002d200000000000000000086000000000000000001f8000000000000000001f5000000000000000000ab000000000000000001f60000000000000000027e00000000000000000220000000000000000004670000000000000000040900000000000000000365000000000000000001eb000000000000000001ba000000000000000003a70000000000000000002a0000000000000000005d000000000000000002cb000000000000000002be000000000000000000ab0000000000000000019d000000000000000001010000000000000000001c0000000000000000007400000000000000000239000000000000000003b30000000000000000019d000000000000000003c0000000000000000003090000000000000000047e000000000000000003810000000000000000016c000000000000000000cf0000000000000000003e000000000000000004180000000000000000027e00000000000000000015000000000000000002b3000000000000000002b3000000000000000002fe000000000000000001e800000000000000000343000000000000000001a10000000000000000015000000000000000000182000000000000000002960000000000000000048b000000000000000000a90000000000000000013d000000000000000003e00000000000000000038b000000000000000003c60000000000000000038f000000000000000002cf0000000000000000018600000000000000000036000000000000000001920000000000000000023d0000000000000000026c0000000000000000023f0000000000000000032300000000000000000384000000000000000003760000000000000000045b000000000000000001c6000000000000000001ea0000000000000000046f000000000000000002cc00000000000000000209000000000000000001e000000000000000000267000000000000000001db0000000000000000008b0000000000000000017300000000000000000461000000000000000000ba000000000000000004050000000000000000009d0000000000000000021e00000000000000000262000000000000000001af00000000000000000453000000000000000002290000000000000000035d000000000000000003350000000000000000005e000000000000000002dd000000000000000000300000000000000000004400000000000000000103000000000000000003f400000000000000000134000000000000000000ec00000000000000000073000000000000000001f800000000000000000225000000000000000002c60000000000000000040c, 0x1ff0000000000000000019d0000000000000000013700000000000000000233000000000000000002f20000000000000000016d000000000000000001cc000000000000000002ca0000000000000000005d00000000000000000045000000000000000001cf000000000000000002f30000000000000000015700000000000000000404000000000000000002da000000000000000001440000000000000000024c000000000000000000cf000000000000000003c3000000000000000001f10000000000000000005800000000000000000266000000000000000003db00000000000000000046000000000000000000d9000000000000000003100000000000000000040f000000000000000001550000000000000000032800000000000000000224000000000000000000cf000000000000000004150000000000000000033d000000000000000003aa0000000000000000036c0000000000000000035300000000000000000088000000000000000003d70000000000000000004700000000000000000422000000000000000002ba00000000000000000121000000000000000000420000000000000000035d0000000000000000029600000000000000000162000000000000000003e40000000000000000026e00000000000000000242000000000000000004590000000000000000000d000000000000000003f8000000000000000000a200000000000000000106000000000000000000c200000000000000000048000000000000000001e7000000000000000002a8000000000000000000400000000000000000013300000000000000000134000000000000000000e20000000000000000024600000000000000000342000000000000000000d5000000000000000000bc000000000000000002f8000000000000000003e300000000000000000236000000000000000001c80000000000000000020e00000000000000000121000000000000000003a1000000000000000002d3000000000000000002f40000000000000000038f000000000000000003270000000000000000001500000000000000000178000000000000000003e500000000000000000225000000000000000001310000000000000000045f0000000000000000038900000000000000000221000000000000000003ff0000000000000000031700000000000000000256000000000000000000ae000000000000000001fc0000000000000000007e000000000000000002690000000000000000000d0000000000000000012a0000000000000000000f00000000000000000467000000000000000004250000000000000000036b0000000000000000044d000000000000000001cb00000000000000000255000000000000000004060000000000000000007f000000000000000003c3000000000000000000570000000000000000022f000000000000000002b0000000000000000004220000000000000000029e000000000000000003b4000000000000000000580000000000000000028700000000000000000342000000000000000003b600000000000000000496000000000000000001530000000000000000008900000000000000000054000000000000000003790000000000000000006e0000000000000000013a000000000000000000cc000000000000000001660000000000000000045b0000000000000000042d000000000000000003d2000000000000000004050000000000000000025d00000000000000000471000000000000000003400000000000000000006b0000000000000000005e000000000000000003040000000000000000004d000000000000000001e8000000000000000000180000000000000000037d00000000000000000021000000000000000002a600000000000000000173000000000000000001db000000000000000003f20000000000000000029c00000000000000000348000000000000000002a30000000000000000028b0000000000000000031c0000000000000000046600000000000000000025000000000000000000160000000000000000035d000000000000000001b7000000000000000000040000000000000000014e0000000000000000008b0000000000000000004e000000000000000002aa0000000000000000035d000000000000000003880000000000000000034d00000000000000000247000000000000000001aa000000000000000000e20000000000000000026a0000000000000000002d000000000000000002f9000000000000000000050000000000000000005f000000000000000003670000000000000000047f0000000000000000042a00000000000000000279000000000000000001f0000000000000000003b80000000000000000028b0000000000000000009e000000000000000000af0000000000000000006f00000000000000000203000000000000000001a90000000000000000020d000000000000000004560000000000000000047f000000000000000000ad0000000000000000020e000000000000000002bd0000000000000000036f000000000000000002f9000000000000000002800000000000000000043e000000000000000002b8000000000000000000200000000000000000022b00000000000000000334000000000000000000e100000000000000000367000000000000000001b3000000000000000004060000000000000000017000000000000000000152000000000000000001ce0000000000000000002f000000000000000004230000000000000000026e00000000000000000317000000000000000000860000000000000000020800000000000000000009000000000000000001900000000000000000042a000000000000000001b30000000000000000009c0000000000000000040d000000000000000000c8000000000000000000700000000000000000023e0000000000000000039b00000000000000000053000000000000000002bc000000000000000000350000000000000000049a0000000000000000013a000000000000000000f40000000000000000008a00000000000000000440000000000000000002430000000000000000038200000000000000000270000000000000000001680000000000000000044000000000000000000413000000000000000000f700000000000000000001, [(233, 0x46c0000000000000000031f00000000000000000373000000000000000004690000000000000000010f000000000000000000040000000000000000041200000000000000000497000000000000000002c30000000000000000047d000000000000000002d600000000000000000279000000000000000002260000000000000000031f000000000000000001a900000000000000000389000000000000000000ab000000000000000004300000000000000000018f000000000000000000d000000000000000000359000000000000000000c500000000000000000225000000000000000000df000000000000000003db0000000000000000031e0000000000000000038e0000000000000000038a00000000000000000159000000000000000003420000000000000000028b000000000000000000910000000000000000047d00000000000000000297000000000000000003630000000000000000002600000000000000000361000000000000000003110000000000000000034d00000000000000000108000000000000000001d50000000000000000041c000000000000000001d1000000000000000001580000000000000000041f000000000000000003af00000000000000000014000000000000000000020000000000000000045e000000000000000000d20000000000000000044c000000000000000002b9000000000000000001840000000000000000035a000000000000000004040000000000000000043900000000000000000321000000000000000001b50000000000000000043200000000000000000164000000000000000003f50000000000000000013c00000000000000000388000000000000000001ef0000000000000000005c00000000000000000354000000000000000001210000000000000000016e0000000000000000007f0000000000000000021100000000000000000271000000000000000001ab00000000000000000467000000000000000002f7000000000000000003d0000000000000000000b3000000000000000003f600000000000000000434000000000000000000ba000000000000000000c60000000000000000011f0000000000000000007b00000000000000000091000000000000000003e0000000000000000001e2000000000000000001c8000000000000000002f10000000000000000025e000000000000000002110000000000000000020c000000000000000004a1000000000000000002dc000000000000000003ba000000000000000002cd0000000000000000020c0000000000000000045e000000000000000001d8000000000000000002e8000000000000000004610000000000000000008a000000000000000000cd0000000000000000042700000000000000000160000000000000000000dd0000000000000000039d000000000000000001b300000000000000000382000000000000000003dc000000000000000001fe0000000000000000033100000000000000000014000000000000000002c0000000000000000002b5000000000000000001710000000000000000016d000000000000000003a8000000000000000000180000000000000000026c000000000000000001430000000000000000042800000000000000000358000000000000000002e3000000000000000001f5000000000000000000c3000000000000000002770000000000000000044b00000000000000000299000000000000000002be0000000000000000025a0000000000000000031d000000000000000003dd0000000000000000022800000000000000000036000000000000000002220000000000000000003300000000000000000192000000000000000002090000000000000000014f000000000000000000ad0000000000000000029a0000000000000000000b000000000000000004010000000000000000035d0000000000000000041e0000000000000000022700000000000000000282000000000000000003d2000000000000000003a7000000000000000000d10000000000000000025c000000000000000003970000000000000000027b0000000000000000000f000000000000000001d1000000000000000000de00000000000000000191000000000000000001a8000000000000000002290000000000000000049b0000000000000000032c000000000000000001ed000000000000000001ca000000000000000002a9000000000000000003d10000000000000000024a00000000000000000366000000000000000004170000000000000000048b00000000000000000019000000000000000001f60000000000000000023d000000000000000004860000000000000000012b000000000000000001c500000000000000000193000000000000000003e80000000000000000007f000000000000000000c1000000000000000003a100000000000000000370000000000000000000e5000000000000000002fa000000000000000003be0000000000000000037a00000000000000000016000000000000000000230000000000000000046a000000000000000002d0000000000000000004000000000000000000020d000000000000000001ec000000000000000002cf000000000000000000700000000000000000041e000000000000000000380000000000000000017f000000000000000003de000000000000000001140000000000000000013800000000000000000182000000000000000001da00000000000000000347000000000000000004180000000000000000008a0000000000000000023f000000000000000001910000000000000000031b000000000000000000e60000000000000000025400000000000000000456000000000000000002120000000000000000022a0000000000000000037e00000000000000000152000000000000000002ee000000000000000000d70000000000000000043e00000000000000000006000000000000000004970000000000000000039d00000000000000000212000000000000000002d2000000000000000003ed00000000000000000180000000000000000003e0000000000000000002390000000000000000006e000000000000000000b9000000000000000001b20000000000000000000d0000000000000000002800000000000000000102, 0x16200000000000000000264000000000000000000660000000000000000044d00000000000000000396000000000000000002a8000000000000000001220000000000000000007d0000000000000000045700000000000000000073000000000000000002a90000000000000000014500000000000000000285000000000000000001ab0000000000000000001300000000000000000162000000000000000000120000000000000000008300000000000000000014000000000000000004020000000000000000033e000000000000000003e2000000000000000004a400000000000000000150000000000000000002ba0000000000000000024d0000000000000000019b000000000000000002b60000000000000000029e0000000000000000026f000000000000000001a9000000000000000002280000000000000000015b000000000000000001360000000000000000010c000000000000000001b20000000000000000019000000000000000000339000000000000000004290000000000000000036e0000000000000000015d00000000000000000037000000000000000001e4000000000000000003cc0000000000000000038300000000000000000036000000000000000002b90000000000000000041500000000000000000278000000000000000002e400000000000000000277000000000000000001a800000000000000000157000000000000000000120000000000000000039d000000000000000001d4000000000000000000a60000000000000000001e0000000000000000006f00000000000000000276000000000000000001480000000000000000012400000000000000000275000000000000000001e20000000000000000045700000000000000000144000000000000000002de0000000000000000018b0000000000000000015b0000000000000000026c00000000000000000031000000000000000000460000000000000000008300000000000000000470000000000000000002a40000000000000000049a000000000000000000fc000000000000000004180000000000000000045b0000000000000000034a000000000000000001230000000000000000044e0000000000000000037f000000000000000001060000000000000000033e000000000000000003410000000000000000024d000000000000000000a000000000000000000019000000000000000003a100000000000000000100000000000000000000ad00000000000000000044000000000000000003c9000000000000000003ab0000000000000000027b00000000000000000108000000000000000000b7000000000000000000630000000000000000015f0000000000000000003e00000000000000000143000000000000000004630000000000000000037b0000000000000000007700000000000000000070000000000000000001d000000000000000000116000000000000000003b800000000000000000035000000000000000000e8000000000000000001b40000000000000000048d000000000000000001350000000000000000015400000000000000000320000000000000000000e800000000000000000136000000000000000002e2000000000000000002b6000000000000000003910000000000000000002b0000000000000000013f0000000000000000044100000000000000000033000000000000000002a8000000000000000003fe0000000000000000025300000000000000000212000000000000000004a50000000000000000004e00000000000000000497000000000000000004270000000000000000015a0000000000000000034c00000000000000000268000000000000000002ff000000000000000000e9000000000000000000b0000000000000000001bd00000000000000000290000000000000000002a50000000000000000045a000000000000000001ee0000000000000000028c000000000000000000290000000000000000045a0000000000000000041800000000000000000094000000000000000000bb000000000000000001790000000000000000025d00000000000000000322000000000000000001a800000000000000000218000000000000000000ac000000000000000003fc0000000000000000022c000000000000000000320000000000000000025b0000000000000000046f000000000000000002fa000000000000000003190000000000000000027500000000000000000208000000000000000003f90000000000000000026b00000000000000000204000000000000000000c6000000000000000002c80000000000000000037f00000000000000000340000000000000000000740000000000000000013b0000000000000000006f000000000000000002f5000000000000000001580000000000000000035f0000000000000000000d000000000000000003cc000000000000000001730000000000000000016e00000000000000000395000000000000000003520000000000000000017b0000000000000000023d0000000000000000015b0000000000000000040f000000000000000003090000000000000000042600000000000000000173000000000000000002a9000000000000000000c60000000000000000041f000000000000000002f50000000000000000026900000000000000000343000000000000000004620000000000000000002800000000000000000468000000000000000003a2000000000000000002c30000000000000000018d000000000000000002a90000000000000000011200000000000000000293000000000000000002ff0000000000000000030200000000000000000352000000000000000001dd000000000000000002260000000000000000036d0000000000000000047f0000000000000000006e0000000000000000036800000000000000000434000000000000000002d100000000000000000045000000000000000001b5000000000000000002790000000000000000009a000000000000000000120000000000000000005e000000000000000001be000000000000000000b700000000000000000158000000000000000001200000000000000000005f0000000000000000024700000000000000000298000000000000000003dc000000000000000001af000000000000000001e4)])
  ]⟩

private def e_239 : A115257H3.CertEntry :=
  ⟨239, 71, 21, 28, 52, [
    (18, 0x10000000000012000000000002c0000000000012000000000001800000000000140000000000004000000000002300000000000390000000000015000000000001c00000000000240000000000000000000000002f0000000000039000000000000b000000000000900000000000310000000000031, 0x28000000000002b000000000002700000000000180000000000009000000000000f000000000003800000000000360000000000041000000000002f000000000000f0000000000019000000000002200000000000100000000000041000000000004300000000000350000000000001, [(2, 0x260000000000038000000000003d0000000000012000000000003e000000000000c0000000000003000000000001a000000000001d0000000000001000000000001a00000000000290000000000018000000000003e000000000001a000000000003f0000000000032, 0x40000000000003c00000000000280000000000031000000000003600000000000130000000000016000000000003d0000000000023000000000001300000000000330000000000019000000000002e0000000000007000000000000400000000000090000000000034000000000000e), (3, 0x1a000000000000e000000000000d00000000000450000000000027000000000001400000000000190000000000034000000000000300000000000310000000000023000000000004300000000000420000000000018000000000000c0000000000018000000000000f, 0x2c00000000000450000000000036000000000001f00000000000380000000000037000000000003b00000000000460000000000003000000000001900000000000420000000000002000000000002a000000000000500000000000290000000000022000000000001a0000000000022)]),
    (100, 0x10000000000030000000000002c00000000000240000000000009000000000002e0000000000026000000000001b0000000000000000000000001a000000000001f0000000000018000000000000d000000000000500000000000310000000000033000000000003f00000000000120000000000031000000000002000000000000010000000000030000000000003c00000000000210000000000010000000000002d00000000000170000000000019000000000002b000000000000f00000000000320000000000031000000000003000000000000420000000000022000000000003f000000000000c000000000002a00000000000310000000000026000000000003500000000000440000000000036000000000002900000000000250000000000045000000000002f000000000003a0000000000005000000000004000000000000040000000000011000000000001300000000000380000000000017000000000000d000000000002d000000000001b00000000000010000000000037000000000002d0000000000027000000000000f0000000000003000000000002f000000000000a00000000000290000000000010000000000000c000000000001d0000000000040000000000004600000000000370000000000032000000000000e0000000000022000000000001e0000000000038000000000000f0000000000043000000000004300000000000060000000000024000000000001900000000000440000000000001000000000003100000000000330000000000030000000000002e00000000000100000000000026000000000000300000000000220000000000040000000000002300000000000080000000000044000000000003500000000000420000000000032, 0x2f0000000000004000000000001500000000000280000000000026000000000001e00000000000380000000000036000000000001f00000000000050000000000045000000000001b000000000003900000000000290000000000033000000000001f0000000000000000000000002e000000000002e0000000000041000000000002700000000000450000000000028000000000000d0000000000000000000000003d000000000001a000000000001c000000000000b000000000000600000000000060000000000005000000000000b0000000000013000000000001b00000000000390000000000019000000000001f0000000000013000000000000e0000000000025000000000002b000000000001e000000000002f0000000000010000000000001b000000000002d0000000000039000000000002500000000000170000000000039000000000002c000000000000700000000000220000000000019000000000003a00000000000260000000000024000000000002e000000000003d00000000000100000000000010000000000002a0000000000017000000000003200000000000440000000000003000000000002b000000000001c00000000000100000000000000000000000000d0000000000044000000000002e0000000000007000000000003e000000000001f000000000004600000000000010000000000026000000000002a000000000000e000000000000c0000000000035000000000002500000000000380000000000003000000000001a0000000000038000000000003b00000000000000000000000040000000000002d0000000000007000000000000e00000000000350000000000019000000000003b00000000000170000000000001, [(2, 0x1f000000000003f000000000001f000000000004000000000000000000000000028000000000002700000000000360000000000045000000000001200000000000040000000000008000000000002c000000000002f0000000000015000000000002c000000000000300000000000040000000000029000000000001e0000000000004000000000002c000000000001c00000000000000000000000044000000000000300000000000050000000000009000000000002000000000000380000000000030000000000003f000000000001300000000000200000000000027000000000001b00000000000010000000000017000000000000200000000000260000000000041000000000001b000000000000a000000000002b0000000000016000000000000e000000000002a00000000000080000000000035000000000001f000000000000e000000000000500000000000210000000000016000000000003f0000000000043000000000001e000000000000400000000000070000000000030000000000001e000000000003600000000000410000000000015000000000001c000000000000a0000000000033000000000003c0000000000008000000000001c00000000000290000000000015000000000001c000000000001e0000000000042000000000002f00000000000170000000000045000000000003a000000000001800000000000070000000000039000000000000d0000000000001000000000003f000000000003100000000000460000000000040000000000002800000000000180000000000043000000000001d000000000001e0000000000021000000000000b0000000000035000000000003600000000000320000000000039, 0xa0000000000035000000000000000000000000020000000000042000000000002c00000000000180000000000004000000000002b0000000000010000000000001c000000000001e0000000000039000000000001a00000000000130000000000007000000000002f00000000000310000000000017000000000001b000000000002e0000000000013000000000003300000000000150000000000026000000000000600000000000400000000000010000000000000c000000000001e00000000000380000000000001000000000003d000000000002900000000000200000000000043000000000003d0000000000033000000000004100000000000050000000000035000000000001b000000000003f000000000000d000000000001c000000000003c00000000000000000000000022000000000004000000000000110000000000038000000000004100000000000390000000000005000000000002f00000000000430000000000025000000000001f000000000000d000000000001e0000000000025000000000003c000000000003c00000000000130000000000023000000000000100000000000010000000000030000000000000000000000000090000000000007000000000000a0000000000002000000000001600000000000350000000000025000000000001c0000000000018000000000000500000000000090000000000044000000000003d0000000000000000000000000e0000000000005000000000000a000000000001e000000000000a000000000003e0000000000026000000000000900000000000300000000000036000000000000a0000000000030000000000000a000000000002f000000000001200000000000250000000000009), (5, 0x24000000000003b000000000000a000000000002e0000000000046000000000002c000000000003f000000000004200000000000030000000000001000000000001c000000000001b000000000000f000000000001c000000000001100000000000340000000000022000000000001c000000000000e000000000001d00000000000400000000000015000000000002c000000000004600000000000110000000000005000000000000f00000000000300000000000036000000000003c000000000003b000000000002a0000000000036000000000003300000000000070000000000046000000000002a0000000000019000000000001d000000000003c0000000000016000000000000c0000000000039000000000001b000000000003a000000000000d00000000000170000000000008000000000002e0000000000023000000000002f0000000000028000000000001600000000000340000000000033000000000001700000000000260000000000034000000000003b000000000001f000000000001b0000000000016000000000002e000000000002a000000000000a000000000004200000000000460000000000035000000000001f00000000000220000000000029000000000000a0000000000040000000000002f0000000000002000000000000d0000000000002000000000002e000000000002c000000000001f00000000000350000000000035000000000002b00000000000460000000000017000000000003a000000000002500000000000390000000000011000000000000b00000000000240000000000014000000000003c0000000000023000000000002a0000000000014000000000003300000000000310000000000014, 0x1000000000002f0000000000043000000000001f0000000000000000000000003400000000000030000000000015000000000001f00000000000360000000000034000000000000d0000000000032000000000003c0000000000023000000000001300000000000080000000000003000000000002700000000000000000000000010000000000002c00000000000210000000000040000000000001d000000000000c0000000000027000000000002700000000000460000000000039000000000003d000000000003d000000000002d0000000000044000000000000900000000000010000000000008000000000003a000000000003f000000000001e000000000003c000000000001d000000000003500000000000390000000000006000000000000c00000000000060000000000022000000000001c00000000000110000000000023000000000000800000000000260000000000009000000000000d000000000000e000000000001b000000000001000000000000030000000000002000000000000b0000000000006000000000003c0000000000026000000000000c0000000000016000000000002200000000000020000000000038000000000000a00000000000420000000000008000000000001c0000000000024000000000003f000000000000a00000000000090000000000043000000000001f00000000000280000000000045000000000001f000000000000a00000000000140000000000036000000000001e00000000000440000000000015000000000003a000000000003f00000000000420000000000000000000000001c000000000000e0000000000021000000000003600000000000300000000000006000000000002d0000000000038)]),
    (121, 0x1000000000000900000000000340000000000044000000000002900000000000440000000000008000000000001100000000000460000000000034000000000002e000000000001e000000000002a000000000000f00000000000380000000000025000000000004100000000000280000000000019000000000003d0000000000021000000000001f000000000002000000000000250000000000006000000000001e000000000002900000000000140000000000039000000000000300000000000220000000000033000000000002c00000000000080000000000017000000000002f0000000000020000000000000b0000000000030000000000004400000000000270000000000000000000000003200000000000040000000000022000000000004500000000000040000000000012000000000001500000000000390000000000040000000000002700000000000320000000000030000000000001b0000000000022000000000003a00000000000150000000000029000000000001f0000000000044000000000003700000000000310000000000023000000000001e000000000000c00000000000360000000000022000000000002c0000000000012000000000002700000000000190000000000013000000000000d00000000000200000000000034000000000004200000000000020000000000000000000000003c000000000003700000000000300000000000014000000000002b000000000000a000000000003c0000000000020000000000002e0000000000011000000000003600000000000400000000000001000000000001e0000000000042000000000001c0000000000024000000000003d00000000000010000000000002000000000000f000000000003e000000000001a000000000003600000000000190000000000043000000000001a000000000002600000000000310000000000015000000000001e000000000001d000000000000f000000000000e000000000000700000000000320000000000001000000000000d000000000002f00000000000450000000000046000000000003d0000000000039, 0x36000000000003a000000000000e000000000002700000000000140000000000021000000000000f000000000003c00000000000210000000000003000000000001d00000000000030000000000009000000000000c00000000000450000000000024000000000002c00000000000220000000000043000000000000e00000000000350000000000039000000000000300000000000140000000000033000000000002300000000000250000000000015000000000004300000000000040000000000036000000000004000000000000440000000000017000000000003100000000000430000000000045000000000000700000000000450000000000012000000000001f00000000000190000000000014000000000002c0000000000043000000000002c0000000000030000000000002d000000000000600000000000230000000000007000000000001a000000000001a00000000000040000000000041000000000002b0000000000012000000000004300000000000280000000000013000000000003a000000000001e000000000000c00000000000200000000000042000000000001c000000000001c000000000003600000000000030000000000017000000000001b000000000000e0000000000033000000000003e000000000001c000000000003b00000000000250000000000025000000000003400000000000070000000000032000000000001900000000000120000000000013000000000004000000000000050000000000016000000000001b000000000001e0000000000035000000000003b000000000003c000000000002a000000000001400000000000240000000000046000000000004400000000000340000000000034000000000004100000000000310000000000029000000000002c000000000002f000000000002200000000000340000000000005000000000000700000000000160000000000045000000000001100000000000310000000000044000000000003000000000000460000000000001000000000000d0000000000044000000000001d000000000003e0000000000001, [(11, 0xa000000000003d00000000000200000000000019000000000000200000000000300000000000040000000000003c00000000000320000000000001000000000003600000000000170000000000003000000000003f000000000000600000000000180000000000021000000000002c0000000000002000000000001d000000000002e0000000000012000000000001400000000000240000000000017000000000002a00000000000380000000000010000000000000c000000000002f00000000000020000000000003000000000001a000000000000400000000000070000000000014000000000003700000000000380000000000046000000000002d000000000004200000000000040000000000041000000000001b000000000001f000000000000600000000000190000000000022000000000001c00000000000130000000000012000000000000a00000000000320000000000026000000000001f000000000001d00000000000190000000000005000000000001000000000000210000000000015000000000001a000000000001e0000000000025000000000000800000000000150000000000040000000000003100000000000320000000000032000000000001e0000000000039000000000001b000000000001c000000000001f00000000000270000000000023000000000003d000000000001a000000000000e000000000003e00000000000070000000000016000000000001d000000000002b0000000000027000000000001d000000000002f000000000002d0000000000041000000000001000000000000190000000000007000000000000e000000000001900000000000000000000000005000000000001300000000000050000000000038000000000000d0000000000024000000000003900000000000220000000000036000000000003c00000000000400000000000009000000000000400000000000030000000000041000000000002e000000000003e00000000000220000000000007000000000003300000000000280000000000010000000000000a0000000000032, 0x420000000000037000000000002b0000000000013000000000000e000000000003b000000000000d000000000002a00000000000390000000000045000000000000300000000000170000000000033000000000003a00000000000070000000000014000000000001d0000000000004000000000001b000000000001c000000000000100000000000420000000000009000000000003d000000000003a000000000003100000000000300000000000021000000000003d00000000000440000000000006000000000000f00000000000420000000000002000000000003d000000000001200000000000250000000000004000000000002a000000000002a0000000000037000000000003c0000000000006000000000003300000000000350000000000017000000000001f00000000000400000000000023000000000003900000000000100000000000011000000000001b000000000002d00000000000290000000000029000000000000d00000000000410000000000025000000000002c00000000000060000000000042000000000003700000000000200000000000027000000000000a000000000000d000000000001a00000000000460000000000017000000000001700000000000380000000000015000000000003200000000000040000000000043000000000002c0000000000046000000000003f00000000000260000000000037000000000003a0000000000011000000000000100000000000150000000000012000000000003c000000000000e0000000000021000000000001a00000000000030000000000002000000000002d000000000000800000000000050000000000003000000000002500000000000370000000000008000000000002800000000000010000000000036000000000002500000000000040000000000030000000000002e000000000003c000000000002800000000000390000000000019000000000002c0000000000040000000000000c00000000000060000000000037000000000004300000000000060000000000040000000000001d00000000000070000000000013)])
  ]⟩

private def e_241 : A115257H3.CertEntry :=
  ⟨241, 29, 18, 23, 44, [
    (28, 0x10000000000c0000000001b0000000001100000000007000000000190000000001a000000000180000000000f0000000001100000000011000000000030000000000c0000000001c00000000015000000000130000000000f00000000012000000000030000000001b0000000000b0000000000a0000000001c0000000000200000000018000000000020000000000c000000000100000000000c, 0x1b000000000110000000000c000000000150000000001a000000000050000000000400000000013000000000080000000000100000000018000000000110000000000a0000000000800000000001000000000140000000000d0000000001c000000000130000000000a0000000000900000000010000000000080000000001700000000005000000000010000000001100000000001, [(2, 0x1a0000000000a000000000020000000000e000000000030000000001b0000000000d0000000000a0000000001400000000014000000000080000000000a000000000110000000001a000000000160000000000a0000000000e000000000000000000000a000000000170000000000d0000000000e0000000000d00000000003000000000160000000000700000000005, 0x700000000004000000000010000000000000000000016000000000040000000000c00000000007000000000000000000000c00000000007000000000180000000001400000000003000000000130000000000d00000000018000000000050000000001400000000016000000000130000000000c0000000001a00000000005000000000000000000001b0000000001800000000012), (7, 0x19000000000040000000000b0000000000a0000000000800000000003000000000060000000000300000000013000000000010000000000a0000000000e0000000000c0000000000f0000000000d00000000001000000000130000000000d00000000009000000000030000000001500000000019000000000070000000000d000000000170000000001500000000017, 0xf000000000110000000001b0000000000500000000009000000000050000000000a000000000170000000000500000000008000000000090000000001a0000000001100000000004000000000050000000000b000000000180000000000000000000013000000000040000000001200000000014000000000050000000000000000000019000000000130000000000100000000001)]),
    (28, 0x100000000016000000000000000000001800000000015000000000000000000000c0000000001a0000000000b000000000110000000001b0000000001700000000007000000000120000000000f0000000000d0000000000f0000000001a00000000011000000000160000000000000000000015000000000060000000001c0000000000c0000000000b000000000060000000001400000000002, 0x1a0000000001200000000012000000000160000000000d00000000014000000000060000000000300000000014000000000060000000001b00000000001000000000150000000000c0000000000e0000000000600000000004000000000040000000000b0000000000a0000000000f0000000000c000000000160000000000e00000000000000000000140000000000700000000001, [(2, 0xc00000000019000000000060000000000100000000003000000000150000000001b000000000030000000000f0000000000f0000000001600000000018000000000090000000000d0000000001c000000000180000000001a000000000180000000000e0000000001300000000009000000000150000000001100000000016000000000040000000000c00000000009, 0x1b0000000001c000000000070000000000f0000000000000000000009000000000030000000000d00000000000000000000070000000000f000000000060000000000a000000000150000000000f000000000010000000000f000000000190000000000d00000000010000000000050000000001b000000000130000000001300000000001000000000070000000000d00000000009), (7, 0x1a000000000070000000000900000000007000000000000000000000b0000000001400000000008000000000150000000001c0000000000c00000000016000000000000000000001600000000007000000000170000000000400000000000000000000080000000000e0000000000c000000000060000000001700000000010000000000160000000001a0000000000a, 0x150000000000a0000000000f000000000070000000001a000000000010000000000a000000000090000000000c0000000000e00000000007000000000160000000000e0000000000f00000000004000000000150000000000b00000000007000000000150000000000f0000000000b000000000130000000000d00000000006000000000190000000000f0000000000e00000000001)]),
    (185, 0x10000000001c0000000000b000000000010000000000f0000000001a00000000007000000000060000000000c000000000170000000000b0000000000c0000000001b0000000001c00000000007000000000040000000000700000000009000000000120000000001c0000000001900000000002000000000130000000000b000000000020000000000c000000000190000000000b000000000170000000001b0000000000e000000000160000000001b0000000001700000000019000000000040000000001c000000000160000000001600000000013000000000190000000000000000000017000000000010000000000900000000009000000000060000000000f00000000008000000000140000000000c000000000170000000001400000000007000000000120000000000a00000000007000000000030000000001b00000000011000000000170000000000900000000008000000000180000000000f0000000000b0000000001b0000000000f000000000180000000000c0000000001b0000000000500000000017000000000110000000000e000000000120000000001400000000007000000000170000000001c0000000001200000000002000000000050000000001800000000000000000000070000000000e000000000090000000001300000000006000000000160000000000300000000017000000000030000000000a00000000009000000000100000000000200000000005000000000030000000000200000000019000000000080000000000c000000000070000000000c000000000120000000001b0000000000100000000003000000000030000000000f0000000000d00000000003000000000010000000000600000000018000000000160000000000000000000015000000000140000000000f00000000018000000000010000000000700000000019000000000180000000000600000000003000000000140000000001000000000014000000000180000000000700000000016000000000010000000000b000000000000000000000e0000000000100000000010000000000110000000000b0000000000b0000000000b0000000001400000000005000000000070000000001800000000000000000000120000000000d00000000009000000000170000000001200000000010000000000000000000001c0000000000a0000000000d0000000001c000000000150000000000e0000000001a0000000001400000000003000000000030000000001800000000004000000000030000000001b000000000110000000000c00000000006000000000010000000000d00000000002000000000180000000000100000000010000000000070000000001b00000000000000000000000000000001700000000007, 0xc0000000001b0000000000b0000000001b00000000013000000000060000000000b0000000000600000000018000000000120000000001000000000007000000000170000000000f000000000020000000000d000000000100000000000800000000008000000000080000000000b000000000120000000000b000000000140000000001b00000000009000000000090000000001500000000019000000000170000000001a000000000120000000001a0000000000200000000005000000000170000000000a000000000120000000001b0000000001900000000019000000000080000000001300000000015000000000110000000001a0000000000a000000000180000000000b0000000000300000000004000000000000000000000e000000000010000000001c0000000000f0000000000d000000000080000000001c0000000000c000000000000000000000d0000000001b0000000000a0000000000700000000015000000000130000000000e00000000011000000000010000000001600000000015000000000120000000000e000000000030000000000700000000015000000000160000000000400000000005000000000010000000001b000000000090000000000d00000000002000000000120000000000c00000000010000000000000000000001000000000007000000000090000000000a0000000001a0000000000900000000003000000000180000000000400000000013000000000100000000001900000000016000000000070000000000a0000000001400000000018000000000150000000001a00000000015000000000190000000000200000000013000000000190000000000e0000000001500000000009000000000000000000000f00000000016000000000150000000000a00000000012000000000070000000001c000000000160000000000e000000000150000000000b000000000150000000001a0000000000f0000000001a00000000019000000000080000000000800000000014000000000030000000001b000000000120000000000a000000000080000000000b0000000001300000000019000000000140000000000a000000000110000000000b0000000000a0000000001500000000001000000000190000000001c0000000001a0000000000f0000000000d0000000000200000000015000000000030000000001100000000017000000000000000000000000000000013000000000000000000000a000000000090000000000c0000000000000000000015000000000030000000001a000000000110000000001b0000000000a00000000016000000000050000000000900000000007000000000160000000000e00000000007000000000130000000000100000000001, [(5, 0xc000000000140000000000d000000000180000000000f00000000017000000000160000000000a0000000000a0000000000000000000008000000000170000000000500000000017000000000140000000000f00000000000000000000150000000000a000000000020000000000f00000000009000000000160000000000c000000000090000000000100000000016000000000130000000000100000000012000000000130000000001b0000000001c0000000000e0000000001900000000014000000000160000000000a0000000000e000000000080000000000000000000006000000000060000000000b0000000000400000000005000000000000000000000e0000000001b000000000050000000001500000000013000000000170000000001c0000000001b0000000001b0000000000e000000000020000000001a000000000180000000001500000000007000000000100000000000b0000000000d000000000030000000001700000000014000000000060000000001400000000007000000000070000000001600000000006000000000170000000000e000000000180000000000500000000004000000000050000000001700000000010000000000080000000000e0000000000a0000000000900000000009000000000000000000001800000000015000000000100000000000e000000000150000000000e0000000001a000000000090000000000a0000000000a0000000001c000000000010000000001000000000003000000000190000000001800000000002000000000060000000000a00000000014000000000080000000000900000000012000000000160000000000d0000000000b00000000004000000000010000000001a0000000000d0000000000d0000000001900000000017000000000110000000000d00000000004000000000070000000000600000000010000000000040000000000e000000000140000000000700000000010000000000160000000000600000000001000000000010000000000000000000008000000000170000000000a0000000001b00000000007000000000110000000000e000000000140000000001700000000001000000000070000000001c00000000007000000000070000000001000000000016000000000030000000000300000000017000000000010000000000f000000000100000000000b0000000000e000000000100000000000b000000000030000000001a0000000000600000000000000000000150000000000e00000000019000000000100000000001c000000000190000000000100000000007000000000050000000000f0000000000b00000000011000000000100000000000100000000002000000000000000000001b, 0x16000000000130000000000d00000000013000000000050000000000a000000000010000000000c0000000000e0000000000d0000000000b00000000002000000000060000000000f00000000001000000000080000000000d0000000000800000000008000000000170000000000c0000000000c0000000000e0000000000a00000000009000000000120000000000b00000000011000000000150000000000d000000000030000000001c0000000000a000000000170000000000c000000000140000000000c000000000150000000000f000000000060000000000b00000000014000000000170000000001a000000000050000000000900000000019000000000010000000001300000000019000000000070000000001600000000006000000000180000000001a00000000015000000000190000000000800000000016000000000110000000000300000000010000000000040000000000c000000000020000000000e0000000000600000000000000000000080000000000c0000000001500000000001000000000140000000001c00000000005000000000010000000000f0000000000e0000000000f0000000000100000000000000000000070000000000e0000000000c000000000070000000000600000000000000000000070000000000500000000004000000000170000000000d0000000001b000000000110000000001b0000000001600000000004000000000150000000000c000000000120000000000200000000003000000000080000000000400000000019000000000030000000001a000000000110000000001c000000000030000000000f00000000006000000000160000000000e000000000140000000000000000000014000000000050000000000f0000000001c000000000140000000000600000000002000000000020000000000500000000016000000000180000000000e000000000160000000000f0000000001900000000004000000000060000000001a0000000000100000000019000000000060000000000b00000000000000000000060000000000900000000019000000000000000000001700000000005000000000110000000001100000000016000000000040000000001300000000004000000000120000000001a000000000060000000000c000000000090000000000c0000000001a0000000000f0000000000b00000000015000000000080000000000c0000000000300000000019000000000100000000000a0000000000c000000000100000000001c0000000001200000000009000000000050000000001a000000000150000000001b000000000110000000000200000000003000000000090000000000a0000000000f000000000110000000000c0000000001c), (37, 0x6000000000180000000001c00000000003000000000070000000001a0000000001000000000001000000000130000000000400000000005000000000180000000000800000000012000000000030000000000a0000000000b0000000000900000000015000000000090000000000e000000000100000000001a0000000000b000000000090000000001b0000000000d0000000000d0000000000400000000019000000000020000000000b0000000001400000000017000000000000000000000d000000000040000000000e000000000110000000000f0000000001c0000000000f000000000090000000001b0000000001c000000000130000000000e000000000180000000000f0000000001a000000000000000000000000000000016000000000120000000001b000000000170000000001a0000000000f0000000000e00000000016000000000100000000000a0000000000500000000008000000000020000000000d0000000001500000000003000000000130000000000a0000000000b0000000000b0000000001b000000000120000000001300000000018000000000090000000000d0000000000f00000000009000000000050000000000e0000000000000000000019000000000190000000000c0000000000e000000000020000000000400000000000000000000190000000001b00000000002000000000030000000000b0000000000d0000000000e0000000000b00000000009000000000030000000001b000000000030000000001a00000000000000000000110000000000f0000000000d00000000005000000000060000000000b000000000070000000000a000000000170000000000a0000000001c0000000000e00000000012000000000070000000001b00000000004000000000000000000000d0000000000a0000000001c0000000000b0000000000a000000000050000000000200000000008000000000120000000000d0000000000500000000009000000000090000000001c000000000090000000000000000000008000000000130000000000c00000000018000000000110000000000d000000000010000000000e000000000090000000000d00000000015000000000090000000000a0000000000300000000012000000000160000000000f0000000000c0000000000c0000000000f0000000001c000000000130000000000f0000000000f000000000040000000000e0000000001c000000000010000000000200000000010000000000020000000001a0000000000d00000000013000000000160000000000d0000000001800000000010000000000090000000001b00000000017000000000120000000001b00000000002000000000050000000001100000000001, 0x1b000000000170000000000d000000000030000000001900000000011000000000170000000000a00000000007000000000180000000000f000000000040000000001300000000015000000000190000000001b0000000001b000000000030000000000b0000000001b000000000040000000001b00000000018000000000040000000000200000000015000000000150000000000b0000000000b000000000150000000000d0000000001a000000000000000000000900000000018000000000170000000000300000000012000000000090000000000c00000000017000000000110000000001b0000000000c0000000000e000000000070000000000c000000000040000000001b00000000017000000000030000000000d0000000000400000000014000000000060000000000a00000000012000000000100000000000b000000000070000000000700000000018000000000180000000000600000000007000000000040000000000300000000004000000000150000000000700000000013000000000040000000000a00000000014000000000020000000001900000000001000000000120000000001c00000000018000000000130000000000e000000000070000000000300000000005000000000100000000000b00000000013000000000130000000000e00000000010000000000100000000001400000000014000000000160000000001200000000002000000000020000000000a0000000001c00000000014000000000000000000000800000000012000000000110000000000c0000000001800000000016000000000140000000000e0000000001b0000000001c000000000130000000001300000000018000000000050000000000d0000000000b0000000000b0000000000b0000000000300000000000000000000060000000000c0000000000d0000000000500000000012000000000130000000001c0000000001c0000000001b000000000010000000001600000000011000000000160000000001a0000000001c000000000180000000000f000000000010000000001900000000006000000000030000000000600000000014000000000100000000001300000000007000000000100000000000000000000004000000000190000000000f0000000001a000000000060000000000d0000000000d000000000030000000001800000000017000000000160000000000b000000000090000000000e0000000000100000000002000000000020000000000f000000000170000000000000000000019000000000110000000000b0000000000b00000000018000000000140000000001a00000000009000000000120000000000e000000000170000000001b0000000000d0000000001600000000008)])
  ]⟩

private def e_243 : A115257H3.CertEntry :=
  ⟨243, 199, 24, 32, 56, [
    (56, 0x10000000000009b00000000000074000000000000c20000000000008b000000000000a00000000000007700000000000097000000000000b9000000000000a70000000000003e0000000000005600000000000045000000000000c4000000000000480000000000001200000000000048000000000000c6000000000000ae000000000000520000000000008600000000000012000000000000c5000000000000a300000000000018000000000000a600000000000084000000000000a0000000000000480000000000002b0000000000000d000000000000c00000000000009300000000000093000000000000a8000000000000660000000000009d00000000000033000000000000130000000000000600000000000023000000000000300000000000002700000000000053000000000000a6000000000000040000000000009c0000000000006900000000000090000000000000c000000000000048000000000000b800000000000007000000000000780000000000009f0000000000001f00000000000043, 0x5400000000000084000000000000780000000000003b000000000000440000000000001a0000000000001300000000000085000000000000810000000000004300000000000000000000000000a20000000000008200000000000093000000000000490000000000000f0000000000005000000000000049000000000000000000000000007e000000000000b300000000000055000000000000080000000000003e00000000000031000000000000210000000000005f000000000000ac0000000000006f000000000000030000000000008e000000000000c00000000000008c00000000000027000000000000bc000000000000aa0000000000000e000000000000bc0000000000004f000000000000bb0000000000005e00000000000096000000000000b70000000000002f0000000000006e000000000000280000000000006b000000000000780000000000009f00000000000079000000000000240000000000002b0000000000009d0000000000001d0000000000002c00000000000001, [(2, 0x240000000000008d000000000000b1000000000000a90000000000007400000000000032000000000000300000000000001f000000000000520000000000008300000000000026000000000000bf0000000000001c0000000000003c000000000000a300000000000043000000000000620000000000002700000000000098000000000000a90000000000003300000000000060000000000000a4000000000000b8000000000000b4000000000000560000000000008b0000000000008000000000000089000000000000ae000000000000940000000000000e0000000000008f00000000000005000000000000890000000000007300000000000087000000000000bb000000000000a8000000000000a50000000000004d000000000000760000000000001600000000000029000000000000750000000000003c00000000000028000000000000a80000000000004a00000000000057000000000000b70000000000007600000000000006000000000000520000000000004b, 0x15000000000000a700000000000072000000000000390000000000007c00000000000083000000000000ac000000000000bd000000000000540000000000009500000000000025000000000000820000000000001d0000000000000d000000000000ad0000000000003600000000000068000000000000140000000000004400000000000094000000000000630000000000004600000000000091000000000000290000000000009c0000000000002400000000000019000000000000a3000000000000100000000000009f0000000000004c000000000000140000000000000f00000000000068000000000000b60000000000005400000000000056000000000000a50000000000004e00000000000031000000000000b2000000000000a200000000000083000000000000090000000000002f000000000000a3000000000000a300000000000071000000000000b9000000000000470000000000002300000000000052000000000000a3000000000000a000000000000017000000000000bf), (7, 0xbf00000000000006000000000000350000000000009600000000000047000000000000170000000000001c0000000000001000000000000079000000000000b5000000000000190000000000003c000000000000b7000000000000c0000000000000550000000000004d000000000000c60000000000008f000000000000160000000000005c000000000000460000000000009c00000000000036000000000000930000000000003f0000000000008c000000000000b5000000000000b100000000000091000000000000a80000000000006f0000000000009c0000000000007300000000000092000000000000920000000000002600000000000062000000000000870000000000006a00000000000085000000000000980000000000003b0000000000006800000000000080000000000000600000000000003800000000000089000000000000630000000000001d000000000000500000000000000c0000000000001d000000000000bb0000000000001100000000000081, 0x9f000000000000490000000000007500000000000043000000000000c20000000000004b0000000000001b00000000000068000000000000a30000000000004f000000000000ab000000000000840000000000000700000000000000000000000000c50000000000008100000000000053000000000000670000000000006700000000000060000000000000a6000000000000540000000000003f00000000000030000000000000440000000000009f000000000000c30000000000004b0000000000001e000000000000c30000000000003f0000000000002a000000000000c1000000000000940000000000002100000000000012000000000000920000000000009800000000000039000000000000990000000000002b0000000000006b0000000000006100000000000072000000000000b1000000000000700000000000008a0000000000007500000000000062000000000000630000000000002a000000000000b5000000000000a10000000000008500000000000087000000000000c0)]),
    (187, 0x1000000000000300000000000002a00000000000044000000000000880000000000003600000000000023000000000000030000000000008e0000000000000a0000000000006c0000000000008c00000000000037000000000000090000000000004a0000000000001600000000000051000000000000350000000000003b0000000000002c0000000000001f000000000000230000000000000d0000000000007c00000000000071000000000000830000000000006d00000000000062000000000000860000000000009c00000000000043000000000000c4000000000000660000000000002200000000000092000000000000650000000000002b0000000000008d0000000000004b0000000000006b0000000000009d0000000000008e000000000000190000000000008d00000000000081000000000000b0000000000000030000000000005e000000000000b70000000000008b00000000000024000000000000510000000000003f0000000000007c00000000000037000000000000c60000000000002c000000000000a8000000000000320000000000005300000000000086000000000000c20000000000007e000000000000b7000000000000ba0000000000005b00000000000075000000000000ab0000000000002e000000000000ae000000000000a300000000000031000000000000160000000000003c0000000000007c000000000000830000000000007e0000000000001f00000000000041000000000000900000000000004200000000000002000000000000a50000000000006c0000000000007b0000000000004e0000000000008a0000000000009400000000000096000000000000570000000000007d0000000000008200000000000070000000000000af00000000000005000000000000210000000000001600000000000059000000000000490000000000006f0000000000001e00000000000021000000000000c40000000000003f0000000000004a0000000000007200000000000047000000000000ab0000000000006f000000000000c60000000000001200000000000040000000000000740000000000004a0000000000006b0000000000007d000000000000c50000000000004900000000000077000000000000610000000000005a0000000000003c000000000000130000000000004a000000000000130000000000001900000000000041000000000000be0000000000005e0000000000005d0000000000003800000000000030000000000000370000000000009d000000000000090000000000009e000000000000830000000000000e0000000000005c000000000000c500000000000026000000000000820000000000004f0000000000009000000000000000000000000000b0000000000000470000000000000c00000000000020000000000000ba00000000000017000000000000a0000000000000c50000000000009e000000000000aa0000000000003c000000000000a0000000000000a300000000000067000000000000b7000000000000800000000000002700000000000094000000000000b6000000000000bb00000000000091000000000000370000000000004f000000000000b00000000000000600000000000040000000000000a7000000000000350000000000006a000000000000390000000000002b0000000000001a000000000000bc0000000000003a000000000000b30000000000001c000000000000a600000000000061000000000000710000000000008a000000000000b6000000000000bb00000000000078, 0x3d0000000000007a000000000000970000000000008700000000000010000000000000a9000000000000a10000000000005300000000000038000000000000240000000000008c000000000000b9000000000000440000000000002f000000000000c6000000000000be000000000000be000000000000c300000000000027000000000000c6000000000000940000000000000e000000000000060000000000008300000000000066000000000000940000000000007b00000000000041000000000000990000000000006a0000000000008a0000000000001300000000000039000000000000ae0000000000007b0000000000006a00000000000030000000000000b00000000000004b0000000000004d0000000000009f000000000000b8000000000000300000000000002a0000000000000d00000000000071000000000000080000000000002800000000000027000000000000710000000000001b000000000000a600000000000016000000000000770000000000008600000000000011000000000000250000000000002100000000000080000000000000c0000000000000b0000000000000070000000000004300000000000090000000000000bc0000000000001f000000000000160000000000008f000000000000190000000000002800000000000019000000000000c5000000000000af0000000000009c000000000000160000000000006400000000000024000000000000a40000000000002e0000000000004b0000000000005a000000000000590000000000008d0000000000006b0000000000008c0000000000009e000000000000320000000000002d0000000000001100000000000065000000000000120000000000007a0000000000003500000000000022000000000000a700000000000023000000000000be00000000000098000000000000bc0000000000000f00000000000068000000000000be000000000000c4000000000000a6000000000000680000000000008b00000000000079000000000000450000000000007e000000000000c300000000000015000000000000470000000000005000000000000070000000000000230000000000006a000000000000a700000000000091000000000000c10000000000000000000000000007000000000000560000000000003800000000000022000000000000640000000000002900000000000013000000000000580000000000003f0000000000000c0000000000004a0000000000004f0000000000008d000000000000c000000000000095000000000000890000000000009800000000000021000000000000a10000000000009e00000000000004000000000000b0000000000000b100000000000072000000000000720000000000001e0000000000009d00000000000077000000000000080000000000006200000000000016000000000000a20000000000001c000000000000370000000000007700000000000079000000000000460000000000005e0000000000004200000000000091000000000000b8000000000000340000000000009f00000000000032000000000000030000000000006a000000000000ad00000000000093000000000000c50000000000008300000000000054000000000000320000000000003100000000000071000000000000210000000000001c00000000000028000000000000b6000000000000b10000000000003b000000000000c6000000000000a70000000000007d00000000000024000000000000490000000000009700000000000001, [(11, 0xae0000000000002600000000000004000000000000a00000000000006200000000000055000000000000420000000000009e0000000000006500000000000031000000000000820000000000002a0000000000004600000000000035000000000000bb0000000000009e00000000000054000000000000020000000000008c00000000000093000000000000b1000000000000350000000000001f0000000000005e000000000000b3000000000000130000000000001800000000000008000000000000260000000000000700000000000002000000000000520000000000009400000000000047000000000000600000000000003b00000000000087000000000000b700000000000018000000000000a90000000000008900000000000052000000000000b00000000000008e000000000000b70000000000002e000000000000bf000000000000ae000000000000bb000000000000930000000000007300000000000049000000000000ac0000000000005900000000000074000000000000300000000000004d000000000000b900000000000080000000000000170000000000008a0000000000008a0000000000000f000000000000b7000000000000bc000000000000190000000000003b00000000000021000000000000010000000000006100000000000019000000000000400000000000006a000000000000500000000000000e000000000000aa00000000000063000000000000200000000000001c000000000000980000000000000d0000000000003a00000000000029000000000000b600000000000072000000000000410000000000009a000000000000c50000000000004a000000000000390000000000000600000000000029000000000000450000000000004c0000000000008100000000000050000000000000450000000000001400000000000045000000000000020000000000002c00000000000024000000000000aa000000000000350000000000007f0000000000004500000000000013000000000000ac0000000000003e00000000000054000000000000080000000000000900000000000063000000000000c60000000000007a000000000000420000000000002f000000000000210000000000001300000000000099000000000000be0000000000001100000000000070000000000000bb000000000000220000000000006d000000000000b60000000000004e0000000000006f000000000000260000000000009d0000000000009500000000000099000000000000ad0000000000006a00000000000009000000000000b200000000000022000000000000990000000000001b00000000000021000000000000760000000000007d0000000000006d000000000000410000000000009f00000000000064000000000000800000000000005b0000000000008700000000000006000000000000a000000000000094000000000000180000000000003a0000000000001a000000000000a70000000000002d000000000000010000000000004c000000000000b900000000000095000000000000af0000000000004e000000000000c3000000000000a100000000000089000000000000840000000000006100000000000013000000000000310000000000004b0000000000000900000000000070000000000000c3000000000000be0000000000003a000000000000030000000000000c000000000000c40000000000004d000000000000860000000000005e0000000000009d000000000000b70000000000006d, 0x29000000000000c3000000000000190000000000003f000000000000c100000000000052000000000000630000000000009f000000000000140000000000004d000000000000240000000000006b0000000000001b0000000000000e000000000000720000000000002e00000000000010000000000000820000000000005a000000000000980000000000005a000000000000b90000000000002000000000000068000000000000030000000000003f0000000000006a0000000000000d000000000000250000000000003d00000000000019000000000000a1000000000000390000000000008c0000000000004c0000000000001d000000000000390000000000007a00000000000060000000000000bf00000000000074000000000000660000000000003e0000000000007f0000000000004700000000000011000000000000b50000000000002e000000000000a300000000000019000000000000440000000000003a00000000000002000000000000430000000000007a0000000000007300000000000074000000000000530000000000007b000000000000ac0000000000000200000000000028000000000000ba000000000000540000000000006e000000000000c5000000000000a90000000000006a0000000000007f000000000000bd000000000000210000000000004f0000000000005a0000000000002600000000000087000000000000b50000000000000b000000000000a70000000000003600000000000048000000000000260000000000008d00000000000088000000000000b50000000000002600000000000021000000000000310000000000007b0000000000004e000000000000750000000000008d00000000000077000000000000b500000000000059000000000000b70000000000004a00000000000077000000000000770000000000001a000000000000a9000000000000220000000000000600000000000094000000000000270000000000005e0000000000009d000000000000a30000000000004300000000000075000000000000a20000000000009d00000000000000000000000000570000000000003c00000000000041000000000000350000000000000e0000000000005e0000000000008a00000000000076000000000000840000000000002e00000000000003000000000000710000000000000500000000000004000000000000c3000000000000c40000000000001a0000000000002800000000000090000000000000c500000000000053000000000000b3000000000000a4000000000000740000000000008e0000000000007e000000000000770000000000001c0000000000009600000000000090000000000000c600000000000003000000000000390000000000007a000000000000aa000000000000c0000000000000670000000000001e000000000000c5000000000000830000000000000a0000000000009f00000000000054000000000000100000000000006f0000000000006f000000000000310000000000006f000000000000a7000000000000aa0000000000009e000000000000920000000000008d0000000000003f00000000000000000000000000bc00000000000021000000000000bf000000000000b70000000000006b0000000000003d000000000000250000000000008c000000000000760000000000009300000000000018000000000000290000000000005800000000000046000000000000670000000000007c00000000000000000000000000420000000000003200000000000016), (17, 0x9d0000000000002a00000000000010000000000000170000000000002100000000000055000000000000650000000000002f00000000000088000000000000ac0000000000002f0000000000004600000000000033000000000000aa0000000000007e0000000000001e00000000000026000000000000040000000000000900000000000012000000000000720000000000001a00000000000097000000000000960000000000003a0000000000008f000000000000b50000000000008f0000000000009f0000000000004600000000000077000000000000970000000000006e0000000000005200000000000086000000000000a7000000000000820000000000008b0000000000009200000000000068000000000000680000000000002e000000000000a4000000000000ac0000000000009a00000000000097000000000000b10000000000001e0000000000009e00000000000065000000000000320000000000002e00000000000053000000000000700000000000003c000000000000a400000000000011000000000000bd0000000000005f00000000000095000000000000b2000000000000bf0000000000001200000000000090000000000000130000000000000f0000000000008c000000000000850000000000005b0000000000005600000000000005000000000000220000000000005c0000000000002f000000000000c4000000000000860000000000000d000000000000af000000000000100000000000009e000000000000810000000000001800000000000009000000000000490000000000009c0000000000003c000000000000be0000000000004a0000000000000e000000000000c30000000000001c0000000000003f000000000000720000000000000c0000000000005f0000000000002500000000000070000000000000b90000000000000d000000000000280000000000001100000000000084000000000000bd00000000000039000000000000b800000000000063000000000000620000000000001d00000000000014000000000000250000000000001c0000000000006f000000000000750000000000006400000000000036000000000000990000000000005c0000000000004e0000000000009c000000000000850000000000005a00000000000080000000000000a0000000000000830000000000004e000000000000550000000000000b0000000000004500000000000005000000000000a80000000000001f00000000000063000000000000240000000000001400000000000052000000000000430000000000007000000000000072000000000000370000000000002a0000000000009600000000000099000000000000570000000000000a0000000000003d000000000000c1000000000000bb0000000000001f0000000000000f000000000000250000000000002d000000000000900000000000007d00000000000032000000000000680000000000004c000000000000070000000000000a0000000000005f00000000000046000000000000c30000000000005f0000000000002d000000000000200000000000006d00000000000068000000000000050000000000001e000000000000b7000000000000a40000000000001e0000000000008e0000000000003b00000000000047000000000000ac00000000000000000000000000b2000000000000950000000000009600000000000094000000000000830000000000008e0000000000005800000000000048000000000000a100000000000089, 0x26000000000000320000000000006d0000000000002d0000000000004b00000000000039000000000000ae0000000000008d000000000000bd000000000000980000000000002100000000000024000000000000310000000000001e0000000000009e00000000000029000000000000090000000000006100000000000051000000000000720000000000001800000000000058000000000000140000000000002800000000000005000000000000830000000000003d000000000000c2000000000000020000000000008b0000000000009d0000000000004300000000000067000000000000c2000000000000530000000000002d000000000000240000000000003b000000000000980000000000008100000000000021000000000000040000000000004e0000000000001a000000000000a10000000000004f00000000000043000000000000a6000000000000a60000000000007d0000000000000900000000000056000000000000940000000000000b0000000000005d00000000000019000000000000530000000000000f000000000000850000000000003c000000000000b400000000000081000000000000020000000000006e000000000000bc0000000000008b00000000000069000000000000b9000000000000b3000000000000b100000000000006000000000000a90000000000002a000000000000c5000000000000170000000000005d0000000000000a000000000000530000000000003d000000000000c50000000000009000000000000068000000000000b00000000000009d000000000000c60000000000009a000000000000b60000000000000f000000000000ae00000000000069000000000000a9000000000000a50000000000006700000000000016000000000000380000000000008400000000000076000000000000610000000000009000000000000068000000000000ac000000000000c50000000000009d0000000000000f0000000000000c0000000000008a00000000000092000000000000a30000000000004600000000000077000000000000960000000000008b000000000000130000000000007a000000000000630000000000003b0000000000005f000000000000a6000000000000aa0000000000007a000000000000ae0000000000000a00000000000047000000000000930000000000002b000000000000160000000000002c000000000000370000000000000e000000000000b6000000000000a60000000000005b000000000000a9000000000000ae000000000000350000000000002900000000000008000000000000160000000000002c00000000000059000000000000060000000000004d00000000000052000000000000bb00000000000043000000000000180000000000005600000000000057000000000000a700000000000040000000000000170000000000006a0000000000001a0000000000007a000000000000c20000000000004b000000000000b10000000000008900000000000085000000000000a000000000000085000000000000750000000000007e000000000000930000000000005900000000000002000000000000a3000000000000b10000000000005000000000000081000000000000220000000000006d00000000000005000000000000530000000000001b000000000000b4000000000000ab0000000000002e0000000000006000000000000091000000000000310000000000001900000000000001000000000000c4000000000000940000000000009300000000000062)])
  ]⟩

private def e_245 : A115257H3.CertEntry :=
  ⟨245, 73, 21, 28, 52, [
    (2, 0x100000000000130000000000013, 0x360000000000001, [(2, 0xb, 0x2a0000000000022)]),
    (68, 0x10000000000026000000000000d000000000002c000000000003c0000000000048000000000001b00000000000120000000000032000000000000f0000000000037000000000001c000000000003900000000000250000000000042000000000000b0000000000020000000000001b000000000001f000000000000900000000000190000000000000000000000002d00000000000250000000000038000000000003a0000000000027000000000003f000000000000900000000000010000000000026000000000001b00000000000000000000000002000000000003f000000000004200000000000240000000000009000000000003e000000000002d0000000000009000000000001600000000000030000000000010000000000003a0000000000028000000000001e0000000000012000000000000f0000000000003000000000002100000000000050000000000001000000000000f000000000003b0000000000037000000000000d000000000003b000000000003d0000000000030000000000003b000000000000a00000000000240000000000034000000000001700000000000180000000000036000000000000f0000000000041, 0x50000000000036000000000000e000000000002b0000000000040000000000001900000000000040000000000036000000000003b000000000001000000000000310000000000045000000000001b000000000001800000000000020000000000038000000000000100000000000000000000000041000000000001f00000000000140000000000000000000000001a0000000000006000000000001700000000000210000000000020000000000003c0000000000044000000000002e000000000000600000000000330000000000000000000000004400000000000290000000000014000000000002f00000000000080000000000017000000000002b0000000000020000000000000c00000000000110000000000015000000000002a0000000000033000000000001f000000000001f000000000002c0000000000004000000000003f0000000000004000000000002c0000000000007000000000000a0000000000012000000000001a0000000000041000000000003200000000000450000000000041000000000000b000000000003b000000000001a0000000000013000000000002c00000000000230000000000001, [(2, 0x18000000000003600000000000090000000000021000000000003d000000000003600000000000170000000000041000000000003b0000000000001000000000001f000000000000d0000000000029000000000000f000000000004400000000000290000000000032000000000000c000000000003a0000000000043000000000003100000000000090000000000026000000000004600000000000070000000000027000000000003a000000000003200000000000020000000000028000000000003b000000000000a0000000000034000000000002e00000000000320000000000033000000000002b0000000000013000000000002a000000000002c0000000000048000000000000d00000000000250000000000007000000000001900000000000360000000000039000000000002e000000000002e000000000003a0000000000018000000000001200000000000160000000000025000000000000300000000000390000000000002000000000003b0000000000018000000000001c000000000002200000000000340000000000004000000000001c000000000003000000000000010000000000017, 0x45000000000001a000000000003600000000000310000000000028000000000004100000000000230000000000014000000000003900000000000360000000000024000000000001600000000000190000000000035000000000002c0000000000000000000000000d0000000000024000000000000500000000000470000000000026000000000000f000000000001c000000000003a0000000000039000000000001600000000000300000000000038000000000003c00000000000110000000000032000000000003200000000000360000000000047000000000003d00000000000130000000000046000000000003f000000000004500000000000400000000000001000000000000f0000000000019000000000000700000000000390000000000044000000000002900000000000000000000000013000000000003200000000000250000000000015000000000003e0000000000001000000000000400000000000020000000000040000000000001e000000000003a00000000000020000000000030000000000002f000000000003b000000000000d00000000000420000000000034000000000000b0000000000046), (17, 0x3c00000000000400000000000028000000000000d0000000000044000000000003c0000000000016000000000001f000000000003a00000000000020000000000035000000000002d000000000004800000000000480000000000012000000000000000000000000450000000000018000000000000a0000000000002000000000003a000000000004500000000000090000000000001000000000001b0000000000039000000000001c000000000001e000000000003a00000000000290000000000038000000000001a00000000000190000000000028000000000003e000000000000a000000000002d000000000001f000000000003200000000000400000000000029000000000002900000000000200000000000017000000000004200000000000020000000000008000000000003900000000000090000000000040000000000000d000000000003e0000000000003000000000003f0000000000017000000000003e0000000000032000000000004200000000000450000000000026000000000003f000000000001000000000000430000000000042000000000001c000000000001b000000000001f, 0x15000000000003c000000000002c000000000002a00000000000220000000000015000000000000d00000000000280000000000011000000000000e0000000000042000000000000b00000000000120000000000016000000000001a000000000003d00000000000430000000000036000000000002c000000000003e00000000000480000000000048000000000002f0000000000039000000000000300000000000050000000000038000000000003d0000000000007000000000003d000000000000b000000000002e000000000000600000000000340000000000016000000000003d00000000000300000000000038000000000001a000000000001a0000000000020000000000000c000000000002400000000000290000000000030000000000002000000000000330000000000020000000000004500000000000260000000000046000000000002f000000000002f00000000000360000000000025000000000000f0000000000019000000000003e000000000002200000000000470000000000047000000000002a0000000000040000000000002800000000000320000000000013000000000002a000000000001b)]),
    (175, 0x100000000000140000000000028000000000003a00000000000240000000000022000000000000f00000000000330000000000025000000000001e00000000000050000000000045000000000002e0000000000032000000000002800000000000370000000000003000000000001b000000000003d000000000003f000000000002f000000000003e000000000003a000000000001f0000000000002000000000002e000000000000000000000000330000000000048000000000001d00000000000430000000000033000000000003100000000000290000000000019000000000000700000000000090000000000028000000000002c000000000003a0000000000019000000000000400000000000100000000000004000000000003f0000000000044000000000000a000000000003300000000000230000000000019000000000000b000000000001e000000000002a0000000000000000000000003a000000000000f00000000000180000000000033000000000000e0000000000044000000000002000000000000180000000000010000000000003f000000000003c000000000001a000000000002d000000000003f00000000000320000000000029000000000000c000000000002b0000000000001000000000001a00000000000410000000000005000000000000c0000000000008000000000000d0000000000014000000000003300000000000100000000000004000000000001800000000000250000000000001000000000002d000000000000d000000000003a0000000000029000000000001300000000000310000000000007000000000001c000000000003600000000000320000000000007000000000002100000000000160000000000032000000000001b000000000003f0000000000027000000000002a000000000003e000000000003c000000000002f00000000000360000000000046000000000001100000000000140000000000037000000000002b000000000001e0000000000045000000000003a000000000001d0000000000001000000000003e00000000000240000000000028000000000001700000000000090000000000006000000000004000000000000000000000000034000000000001b000000000001b000000000000d00000000000070000000000047000000000003d0000000000033000000000003b000000000002300000000000280000000000002000000000000400000000000070000000000017000000000003b0000000000022000000000000a0000000000003000000000000600000000000370000000000003000000000001600000000000030000000000012000000000002700000000000030000000000035000000000003a0000000000003000000000001b00000000000450000000000017000000000000f00000000000230000000000014000000000002b000000000000c000000000001800000000000130000000000024000000000000d0000000000029000000000000500000000000310000000000013000000000004600000000000460000000000014000000000003d, 0x350000000000047000000000001a00000000000360000000000032000000000000b0000000000002000000000003c000000000001b000000000001800000000000320000000000002000000000001000000000000160000000000012000000000003f0000000000006000000000000a000000000000500000000000000000000000024000000000000200000000000380000000000000000000000002c000000000002900000000000010000000000014000000000001b0000000000019000000000001e000000000000c000000000000000000000000460000000000014000000000000500000000000150000000000029000000000001d0000000000002000000000003d00000000000130000000000034000000000001f0000000000033000000000003700000000000390000000000025000000000000a000000000003d000000000002a0000000000026000000000000c000000000000d000000000001c0000000000044000000000001300000000000380000000000024000000000003800000000000230000000000018000000000001c00000000000060000000000040000000000002200000000000370000000000048000000000003b0000000000005000000000003a000000000001b0000000000037000000000002500000000000250000000000036000000000002b000000000002a000000000003a000000000003b0000000000037000000000000e000000000003b000000000003d0000000000048000000000004100000000000130000000000014000000000002e000000000002f0000000000030000000000000f0000000000037000000000001700000000000220000000000026000000000002a00000000000060000000000029000000000001c0000000000026000000000003100000000000250000000000014000000000001100000000000010000000000037000000000003d000000000000f000000000001f00000000000320000000000009000000000003a000000000002f00000000000480000000000035000000000000900000000000260000000000034000000000003b000000000001e000000000001b0000000000036000000000002f000000000002c0000000000017000000000002f000000000003000000000000370000000000040000000000003a000000000002100000000000380000000000001000000000000f000000000002600000000000200000000000000000000000000700000000000320000000000029000000000001f00000000000300000000000038000000000000b0000000000028000000000001a00000000000460000000000036000000000001200000000000420000000000020000000000002000000000000040000000000044000000000002e0000000000023000000000002400000000000390000000000033000000000001000000000000250000000000004000000000002100000000000360000000000034000000000000c000000000001a0000000000018000000000004600000000000210000000000027000000000004400000000000350000000000001, [(5, 0xd00000000000330000000000014000000000001c0000000000026000000000002e000000000003b00000000000300000000000020000000000001600000000000110000000000018000000000004500000000000130000000000015000000000003c000000000003100000000000120000000000008000000000003c0000000000000000000000001800000000000050000000000022000000000003e0000000000001000000000001f000000000000300000000000270000000000045000000000001a00000000000000000000000027000000000003500000000000350000000000024000000000001d0000000000013000000000000b0000000000047000000000001300000000000400000000000018000000000002400000000000020000000000020000000000003c000000000002a0000000000017000000000003a00000000000440000000000048000000000000300000000000410000000000008000000000000b0000000000033000000000003c000000000003000000000000160000000000000000000000000a0000000000026000000000000700000000000300000000000017000000000000800000000000310000000000012000000000000c000000000002a0000000000006000000000000a000000000003200000000000270000000000010000000000000f000000000001100000000000440000000000041000000000001d0000000000018000000000004000000000000250000000000027000000000004800000000000300000000000027000000000001900000000000210000000000009000000000001a000000000000a0000000000027000000000000e0000000000019000000000001100000000000160000000000017000000000000e000000000004700000000000330000000000010000000000002a0000000000003000000000003700000000000010000000000020000000000001b00000000000360000000000002000000000003100000000000200000000000003000000000002d000000000001000000000000320000000000029000000000003800000000000040000000000007000000000004600000000000110000000000037000000000003400000000000110000000000007000000000001b000000000000d000000000001c000000000001a000000000004600000000000390000000000029000000000002e00000000000260000000000043000000000001f000000000002a00000000000300000000000014000000000003d0000000000003000000000003a0000000000030000000000004600000000000290000000000013000000000000c00000000000390000000000038000000000001d000000000002c000000000003100000000000040000000000046000000000001b00000000000430000000000029000000000000c00000000000270000000000044000000000002b00000000000180000000000027000000000003f00000000000310000000000041000000000004400000000000030000000000006000000000001400000000000310000000000045, 0x1b000000000002500000000000430000000000000000000000003200000000000020000000000005000000000002e000000000003f000000000001c0000000000005000000000000300000000000380000000000046000000000000900000000000110000000000047000000000003f000000000003a000000000001d00000000000040000000000041000000000002c000000000001b000000000001200000000000450000000000021000000000002f000000000004600000000000220000000000019000000000001a000000000002f00000000000300000000000016000000000000f00000000000090000000000043000000000003a00000000000450000000000009000000000001a0000000000039000000000002400000000000050000000000034000000000000e000000000001600000000000250000000000004000000000000c0000000000042000000000001d000000000003d000000000001a000000000003e000000000003300000000000050000000000036000000000002f0000000000043000000000002500000000000310000000000021000000000001d000000000003e0000000000016000000000003f0000000000007000000000001100000000000370000000000001000000000000a000000000000200000000000000000000000008000000000002300000000000420000000000014000000000001b0000000000033000000000002a0000000000027000000000000a0000000000031000000000002000000000000280000000000009000000000001c0000000000043000000000002b00000000000390000000000028000000000001b000000000000100000000000150000000000018000000000001b0000000000007000000000003d000000000003f000000000003a00000000000250000000000027000000000000d0000000000015000000000002d00000000000190000000000011000000000004100000000000000000000000028000000000000d0000000000012000000000000d00000000000230000000000030000000000003f00000000000450000000000047000000000003d000000000003f0000000000018000000000000d0000000000035000000000000c000000000004100000000000020000000000007000000000001c000000000003c000000000002800000000000460000000000012000000000000a0000000000006000000000002c000000000003b000000000000100000000000440000000000043000000000001c0000000000013000000000003200000000000250000000000032000000000002800000000000290000000000034000000000001d000000000002900000000000110000000000027000000000003f0000000000037000000000001f0000000000010000000000002e0000000000048000000000003100000000000300000000000039000000000001e0000000000012000000000001e0000000000003000000000000400000000000120000000000040000000000002400000000000370000000000002000000000000100000000000480000000000044), (7, 0x2d000000000001d000000000002f00000000000390000000000039000000000002e0000000000007000000000000e00000000000330000000000031000000000004800000000000100000000000030000000000002a00000000000110000000000028000000000002600000000000390000000000040000000000003500000000000110000000000033000000000002f000000000001f000000000004300000000000360000000000020000000000003600000000000310000000000047000000000003b000000000000d00000000000420000000000025000000000003f0000000000000000000000001e0000000000045000000000004600000000000370000000000040000000000002b000000000000c0000000000017000000000003d000000000000b00000000000320000000000037000000000001c0000000000025000000000000300000000000030000000000036000000000002f0000000000027000000000003400000000000110000000000011000000000001f00000000000070000000000019000000000000900000000000250000000000022000000000001b0000000000016000000000000e0000000000015000000000000400000000000310000000000047000000000002c0000000000020000000000000a000000000001d0000000000018000000000000c0000000000016000000000000200000000000070000000000027000000000002100000000000190000000000040000000000001100000000000200000000000048000000000000300000000000210000000000006000000000000a0000000000046000000000003d0000000000030000000000001d00000000000190000000000031000000000000a0000000000029000000000003300000000000070000000000007000000000002f0000000000009000000000001f0000000000000000000000003d000000000002800000000000140000000000020000000000002e00000000000430000000000020000000000003e0000000000041000000000000e000000000000300000000000380000000000040000000000000e000000000002b000000000000d000000000002e0000000000016000000000000500000000000150000000000031000000000000a00000000000230000000000020000000000002b00000000000110000000000040000000000003a000000000001f000000000000700000000000230000000000029000000000003900000000000040000000000018000000000001500000000000070000000000007000000000002f0000000000014000000000002c0000000000030000000000003f000000000001700000000000000000000000041000000000001800000000000320000000000048000000000000d000000000003700000000000050000000000003000000000000f0000000000032000000000002b0000000000019000000000000d000000000004400000000000450000000000029000000000001800000000000140000000000042000000000001c00000000000180000000000036000000000003c, 0xa000000000002e0000000000026000000000000b0000000000034000000000002b00000000000230000000000017000000000001e000000000002f0000000000043000000000003300000000000320000000000017000000000004300000000000400000000000004000000000003f0000000000028000000000002300000000000270000000000000000000000003500000000000400000000000021000000000002a000000000004300000000000070000000000038000000000003b000000000001f000000000001e0000000000018000000000002e000000000000c000000000002b000000000000800000000000100000000000043000000000001d00000000000420000000000026000000000001f000000000003a000000000003c000000000002e000000000000a00000000000370000000000035000000000001b00000000000140000000000031000000000003e000000000003a000000000002100000000000210000000000038000000000002d000000000004700000000000190000000000042000000000003d000000000002d0000000000039000000000001e000000000002e000000000002800000000000000000000000044000000000003b000000000001a0000000000029000000000001b00000000000190000000000008000000000001c0000000000022000000000003c000000000001a000000000001f00000000000070000000000022000000000000e000000000002d000000000000300000000000060000000000013000000000000f000000000002b000000000003d00000000000090000000000031000000000003900000000000310000000000048000000000003d000000000003c0000000000028000000000000b00000000000290000000000003000000000002a0000000000024000000000001900000000000480000000000004000000000000e0000000000008000000000003c000000000003c00000000000190000000000021000000000004200000000000320000000000016000000000003a000000000003b000000000002d0000000000031000000000000f000000000000f000000000000f000000000001700000000000450000000000042000000000001a0000000000042000000000002c0000000000025000000000002c0000000000006000000000001c000000000001500000000000150000000000000000000000001e000000000001e000000000003000000000000150000000000014000000000003c0000000000037000000000003e000000000002f0000000000024000000000000a000000000003300000000000170000000000025000000000003a00000000000120000000000025000000000003400000000000240000000000035000000000002c0000000000010000000000001b0000000000046000000000003c0000000000000000000000003700000000000430000000000034000000000001e000000000002500000000000330000000000025000000000000c0000000000037000000000000e00000000000070000000000044000000000003b0000000000017)])
  ]⟩

private def e_247 : A115257H3.CertEntry :=
  ⟨247, 577, 27, 37, 64, [
    (122, 0x1000000000000013d000000000000019000000000000001320000000000000169000000000000014c000000000000004800000000000000d0000000000000012300000000000000e8000000000000019e00000000000000cc000000000000018a000000000000017d00000000000000b500000000000001e3000000000000012e00000000000000010000000000000145000000000000017f0000000000000191000000000000010900000000000001f4000000000000023e00000000000000390000000000000186000000000000015600000000000001fe0000000000000203000000000000022c00000000000001270000000000000135000000000000000500000000000000ff00000000000000ef000000000000008200000000000000fe000000000000000900000000000001fd000000000000020300000000000001d2000000000000016b000000000000019b00000000000001ee00000000000001d1000000000000001400000000000000c6000000000000009c000000000000019e0000000000000105000000000000016f000000000000015a000000000000009a0000000000000232000000000000023c00000000000000bb000000000000008000000000000001d500000000000001c50000000000000077000000000000005100000000000000c8000000000000010e000000000000019300000000000000420000000000000006000000000000013c0000000000000005000000000000005e000000000000012e0000000000000047000000000000013e00000000000001bb00000000000001020000000000000103000000000000018300000000000001a1000000000000018000000000000001fb000000000000022e0000000000000072000000000000003c000000000000006500000000000000800000000000000018000000000000010d0000000000000187000000000000014700000000000001a2000000000000023d00000000000000590000000000000115000000000000009900000000000001290000000000000217000000000000016c0000000000000148000000000000021c000000000000003c000000000000022300000000000000b9000000000000012a00000000000001160000000000000194000000000000005400000000000001d3000000000000017e000000000000010500000000000001f4000000000000019a000000000000004f00000000000000b60000000000000024000000000000006b00000000000001760000000000000158000000000000012c00000000000001d7000000000000020e0000000000000018000000000000002000000000000001800000000000000161, 0x1ff000000000000013300000000000000c3000000000000011600000000000001f8000000000000010f000000000000016d00000000000000d000000000000000df00000000000000ef000000000000009b00000000000000b1000000000000009f000000000000016f000000000000018100000000000001db0000000000000175000000000000019700000000000000c50000000000000171000000000000018000000000000001a500000000000002350000000000000237000000000000016400000000000000e800000000000001ca00000000000001f90000000000000201000000000000004f000000000000017400000000000001f3000000000000011800000000000001f100000000000001aa000000000000001800000000000000fb000000000000005d00000000000000d000000000000000e300000000000001e300000000000001dc00000000000001c2000000000000014e0000000000000075000000000000017a00000000000001d7000000000000006d0000000000000070000000000000020e00000000000001f400000000000001a600000000000002400000000000000182000000000000023a000000000000015500000000000000b9000000000000007100000000000000f8000000000000015700000000000002290000000000000170000000000000005d0000000000000073000000000000004b00000000000000ff0000000000000166000000000000007600000000000000a500000000000001c9000000000000017d00000000000000e100000000000001e6000000000000007400000000000000b00000000000000237000000000000019000000000000001cc00000000000000da0000000000000208000000000000008800000000000001440000000000000183000000000000022100000000000000ad000000000000007c000000000000020d000000000000015f0000000000000169000000000000010300000000000001c60000000000000123000000000000009300000000000000010000000000000062000000000000006600000000000001480000000000000005000000000000019f00000000000001f400000000000001ba000000000000007000000000000000a7000000000000010900000000000000b50000000000000172000000000000014f00000000000000a300000000000001fd000000000000019e0000000000000016000000000000013c000000000000002900000000000000af00000000000001f000000000000000f700000000000001ff000000000000023f000000000000023b000000000000010c00000000000001040000000000000001, [(2, 0x2290000000000000057000000000000018d0000000000000187000000000000002800000000000001ae00000000000001fa000000000000021e00000000000000fc0000000000000049000000000000009a000000000000022f00000000000001ca000000000000016400000000000000aa000000000000000b00000000000001c3000000000000015c000000000000001e000000000000019b000000000000007d00000000000001df000000000000013e00000000000001b200000000000001e8000000000000003600000000000001b900000000000000f100000000000001f500000000000000ea000000000000009000000000000000bf00000000000001da000000000000000f00000000000000bf000000000000005600000000000001040000000000000160000000000000006100000000000000e20000000000000200000000000000023f000000000000011400000000000000b70000000000000097000000000000000d000000000000003400000000000001b30000000000000037000000000000007b00000000000000f20000000000000095000000000000009d00000000000000ba00000000000001e700000000000000db000000000000006c00000000000000ff00000000000001190000000000000108000000000000004d00000000000000e100000000000000a7000000000000015e0000000000000219000000000000000600000000000001e7000000000000014d000000000000008a0000000000000065000000000000021c000000000000001f0000000000000070000000000000022200000000000001ec00000000000001b5000000000000007d000000000000015800000000000000cf00000000000000fb000000000000018d000000000000006000000000000000c300000000000001a300000000000001ef00000000000000e90000000000000203000000000000012900000000000000cc000000000000005b00000000000000490000000000000240000000000000012d00000000000000480000000000000153000000000000020e00000000000000e2000000000000004f000000000000000d00000000000002210000000000000006000000000000015300000000000001e4000000000000020900000000000000bb00000000000000c4000000000000009c000000000000011b000000000000006000000000000000f200000000000000df0000000000000056000000000000008100000000000001ff00000000000000b1000000000000003a000000000000019c000000000000023d000000000000012400000000000001cc000000000000006b, 0x45000000000000006100000000000000780000000000000240000000000000015000000000000000dd00000000000001b500000000000000e900000000000000f400000000000001610000000000000210000000000000018900000000000000d80000000000000182000000000000016e00000000000001fe000000000000013c00000000000001fa000000000000012b00000000000000dd000000000000000200000000000000d40000000000000125000000000000021500000000000000b9000000000000008d000000000000002800000000000001b1000000000000010500000000000001a40000000000000161000000000000004f00000000000000d700000000000001b60000000000000130000000000000022f0000000000000005000000000000001400000000000000f700000000000000af00000000000001fd00000000000001400000000000000195000000000000022b00000000000001ac00000000000001e300000000000001c700000000000001cb0000000000000224000000000000001d0000000000000219000000000000001e000000000000000c000000000000021c0000000000000142000000000000007100000000000001400000000000000215000000000000006c00000000000001310000000000000161000000000000012a000000000000005b00000000000000250000000000000165000000000000012c00000000000001ad00000000000001d000000000000000640000000000000222000000000000015900000000000001a60000000000000202000000000000008900000000000000e700000000000001280000000000000182000000000000001300000000000001cd000000000000007e00000000000001000000000000000178000000000000023100000000000001cd00000000000000bf0000000000000236000000000000009d00000000000001df00000000000000dc00000000000000e500000000000001e90000000000000073000000000000004400000000000001af000000000000016600000000000000fa0000000000000114000000000000020600000000000001cf00000000000001c50000000000000094000000000000013000000000000001e9000000000000016f00000000000000ff00000000000000e500000000000000c800000000000001720000000000000036000000000000002b000000000000016100000000000000ff000000000000010e00000000000001a6000000000000012f000000000000001d0000000000000199000000000000002f00000000000001c000000000000001a8000000000000000e000000000000009e), (61, 0xd20000000000000233000000000000016000000000000000fc0000000000000023000000000000006700000000000001520000000000000216000000000000016200000000000000b500000000000001660000000000000191000000000000000200000000000001a100000000000001ec00000000000000e900000000000001a0000000000000003a000000000000006e000000000000001a000000000000023000000000000000ea00000000000001a3000000000000010300000000000000d90000000000000213000000000000013d00000000000000d700000000000000230000000000000055000000000000005300000000000000f7000000000000005a00000000000001a900000000000000c8000000000000002a0000000000000107000000000000019400000000000000400000000000000144000000000000004600000000000000de000000000000005700000000000001aa0000000000000024000000000000013a0000000000000151000000000000015800000000000001da0000000000000237000000000000023200000000000000be000000000000016400000000000001f9000000000000022a00000000000000d0000000000000012f00000000000001fd00000000000000c900000000000001f800000000000001f800000000000000bc000000000000006b000000000000006c00000000000001bd00000000000000b2000000000000015700000000000000df000000000000001400000000000001d4000000000000016c00000000000001c900000000000001ae000000000000002100000000000001e800000000000000900000000000000040000000000000012600000000000000f2000000000000000b00000000000001db0000000000000125000000000000003d00000000000001a9000000000000023900000000000001b100000000000001720000000000000009000000000000019000000000000001c30000000000000082000000000000004800000000000001730000000000000192000000000000008a0000000000000180000000000000007d000000000000010600000000000000300000000000000145000000000000004f000000000000007a000000000000001d000000000000010700000000000000bc00000000000000890000000000000227000000000000006f00000000000001d0000000000000016d00000000000000b2000000000000021500000000000001cd00000000000001b200000000000000cb000000000000022300000000000001fa00000000000001a8000000000000007600000000000001f80000000000000088, 0x600000000000000c700000000000000880000000000000226000000000000017000000000000001610000000000000042000000000000000c000000000000006100000000000001e8000000000000021b00000000000001ca00000000000000a3000000000000009f00000000000000a4000000000000004400000000000001fa00000000000000de000000000000019b00000000000001bb00000000000000f5000000000000004300000000000000a00000000000000077000000000000008800000000000001e700000000000001a600000000000000170000000000000101000000000000015b00000000000000990000000000000132000000000000013a00000000000000f3000000000000017c0000000000000019000000000000013600000000000001a5000000000000012e000000000000018900000000000000b400000000000001ac0000000000000057000000000000023800000000000000fb000000000000010200000000000000ab000000000000021a000000000000004200000000000000a30000000000000228000000000000015b000000000000021b00000000000000c0000000000000006b00000000000001ed00000000000001b3000000000000008200000000000001dd00000000000001fb00000000000000b900000000000000a700000000000001c000000000000001c70000000000000152000000000000016000000000000001a900000000000001f6000000000000013b0000000000000214000000000000013a000000000000015400000000000001bd000000000000002b00000000000001bf00000000000001e0000000000000013c000000000000012500000000000000d600000000000001ec00000000000001810000000000000057000000000000014600000000000001f50000000000000022000000000000022b00000000000001b20000000000000028000000000000013a000000000000008400000000000000c600000000000000c60000000000000233000000000000020400000000000001ad00000000000000c50000000000000146000000000000016000000000000000fa000000000000010700000000000000e2000000000000000f0000000000000102000000000000005300000000000001f9000000000000001e000000000000002c000000000000017400000000000000aa0000000000000159000000000000009300000000000000170000000000000043000000000000004300000000000001e3000000000000012a000000000000001c00000000000000fa00000000000000f5000000000000006800000000000001630000000000000005)]),
    (125, 0x1000000000000010800000000000000be00000000000001b800000000000000ed00000000000000b70000000000000159000000000000014000000000000001de00000000000001dd000000000000005e000000000000004300000000000000e9000000000000015e000000000000010b000000000000014d0000000000000099000000000000018d0000000000000207000000000000006e000000000000014c000000000000000c000000000000021800000000000000240000000000000098000000000000017d000000000000022a000000000000017d00000000000001770000000000000158000000000000002c00000000000001de00000000000001af00000000000001af00000000000000e100000000000001e300000000000001ff00000000000000f100000000000002040000000000000203000000000000011f000000000000016600000000000002240000000000000236000000000000000c00000000000001d3000000000000014f0000000000000173000000000000000000000000000001cc00000000000001dc0000000000000102000000000000013400000000000000bc00000000000000e700000000000001cd00000000000001bf00000000000000bc000000000000017b00000000000001bb0000000000000224000000000000008f000000000000001d000000000000015c00000000000000e500000000000000d80000000000000118000000000000015000000000000001080000000000000109000000000000017300000000000001d800000000000001530000000000000032000000000000006100000000000000cd000000000000014500000000000001ff00000000000001a800000000000000a000000000000001d5000000000000022900000000000000c400000000000000fd00000000000001a3000000000000008b000000000000008000000000000000c1000000000000001e0000000000000221000000000000020800000000000001b5000000000000006a000000000000012e00000000000000aa000000000000016600000000000000610000000000000219000000000000014600000000000001a7000000000000016300000000000001d30000000000000218000000000000008100000000000001e00000000000000003000000000000020a000000000000010d0000000000000219000000000000004d000000000000004700000000000001de000000000000021b0000000000000133000000000000014300000000000000f3000000000000009f00000000000000e300000000000001f0000000000000017d00000000000000be00000000000001b8000000000000000400000000000000d7000000000000011b00000000000001e7, 0x64000000000000018c000000000000007800000000000001f5000000000000008600000000000001f7000000000000023c000000000000023c000000000000002d00000000000001f7000000000000003f00000000000001c500000000000000f300000000000000c5000000000000019b000000000000023200000000000001ca000000000000007300000000000001dc0000000000000211000000000000012a0000000000000134000000000000004d0000000000000097000000000000005900000000000001ff00000000000000ce0000000000000155000000000000022f00000000000000b400000000000001bb0000000000000036000000000000016a000000000000015900000000000000fc000000000000012b000000000000018f000000000000011d000000000000015f000000000000005a0000000000000146000000000000014200000000000000470000000000000010000000000000017600000000000000f6000000000000017a00000000000001580000000000000174000000000000012200000000000000e1000000000000003e000000000000008900000000000000d100000000000000420000000000000199000000000000007a0000000000000223000000000000014d000000000000023d000000000000017a00000000000001b7000000000000004a000000000000010f00000000000001fa000000000000007e000000000000018c0000000000000019000000000000023100000000000001fc0000000000000038000000000000023200000000000001250000000000000084000000000000007a00000000000001a500000000000000c3000000000000018a0000000000000032000000000000021900000000000000a800000000000001640000000000000232000000000000013e000000000000022a00000000000000850000000000000187000000000000001400000000000001a200000000000001ac00000000000001c20000000000000212000000000000011c00000000000001c700000000000000c100000000000000f0000000000000007200000000000001970000000000000071000000000000013600000000000000b5000000000000001a00000000000000b000000000000001b1000000000000010600000000000001f30000000000000224000000000000017100000000000001b4000000000000014200000000000000d20000000000000096000000000000015100000000000001e1000000000000012600000000000001bc000000000000005c00000000000001fc000000000000001c00000000000001400000000000000191000000000000010c000000000000010a00000000000001390000000000000001, [(5, 0x19e00000000000000390000000000000162000000000000016d0000000000000179000000000000017c00000000000001e600000000000001940000000000000146000000000000016300000000000000ae00000000000000dc00000000000000520000000000000153000000000000018b0000000000000188000000000000022700000000000000f900000000000001b4000000000000008f00000000000000dc00000000000001710000000000000137000000000000015400000000000001aa00000000000000d20000000000000026000000000000010300000000000002040000000000000195000000000000009000000000000001a0000000000000014400000000000000d0000000000000011f000000000000014d000000000000016c00000000000001860000000000000062000000000000002700000000000000a8000000000000021100000000000001bd000000000000015d000000000000021200000000000000f8000000000000009000000000000001680000000000000038000000000000001a000000000000013e000000000000001900000000000000ff000000000000012c00000000000001c5000000000000013700000000000000a1000000000000018c000000000000023900000000000000ee000000000000013400000000000000dd000000000000007d00000000000001c2000000000000014b0000000000000035000000000000007200000000000000a000000000000000f7000000000000015c000000000000022700000000000000b20000000000000103000000000000016f00000000000000fb00000000000000ee000000000000012e000000000000023800000000000001b700000000000000da00000000000000890000000000000193000000000000017500000000000002250000000000000211000000000000014b000000000000002300000000000001a300000000000000dd00000000000000e400000000000000fe0000000000000059000000000000013c00000000000001ce00000000000000cf000000000000000500000000000001fd000000000000007d000000000000008d000000000000018b00000000000002010000000000000150000000000000009300000000000000cf0000000000000107000000000000002800000000000001c3000000000000023200000000000000e400000000000002380000000000000027000000000000008c000000000000004b00000000000000720000000000000166000000000000002100000000000001e3000000000000003100000000000001740000000000000208000000000000019100000000000000fd000000000000008a0000000000000023, 0x11f00000000000000fa000000000000012b0000000000000192000000000000010200000000000000d80000000000000030000000000000015e00000000000000c000000000000001c8000000000000009a00000000000000460000000000000113000000000000003200000000000001ec000000000000023c0000000000000073000000000000020200000000000000e20000000000000191000000000000000b00000000000001000000000000000198000000000000022600000000000001a30000000000000091000000000000001300000000000001c3000000000000012800000000000001ab00000000000001f000000000000001b0000000000000014400000000000000e700000000000000fe000000000000002f00000000000001bd00000000000000a80000000000000048000000000000002b000000000000022e000000000000016f00000000000001c9000000000000000f0000000000000140000000000000003e00000000000000830000000000000199000000000000023f00000000000000f1000000000000013400000000000001cd000000000000023b00000000000000ce00000000000000e100000000000000e800000000000000ab000000000000014700000000000001f8000000000000014800000000000000bd00000000000001a900000000000001f6000000000000018100000000000000cb000000000000004c0000000000000143000000000000022d000000000000012c000000000000014c00000000000000f700000000000001af000000000000016400000000000000d600000000000001dd00000000000000e200000000000000fe00000000000001d900000000000001f9000000000000001c000000000000010a0000000000000168000000000000002b000000000000024000000000000000750000000000000064000000000000015200000000000001d6000000000000015200000000000000be0000000000000215000000000000016400000000000000dc000000000000013300000000000000ed000000000000012700000000000001ad000000000000019500000000000000b300000000000000f1000000000000021e000000000000009c000000000000016a000000000000019e000000000000006c000000000000001c00000000000000590000000000000062000000000000007600000000000000d2000000000000017800000000000000c400000000000000ae000000000000023700000000000000e900000000000000e90000000000000198000000000000005c00000000000000090000000000000166000000000000003900000000000001d10000000000000172000000000000018f0000000000000161)])
  ]⟩

private def e_249 : A115257H3.CertEntry :=
  ⟨249, 199, 24, 32, 56, [
    (249, 0x10000000000000400000000000024000000000000020000000000007c00000000000017000000000000420000000000000d0000000000002e000000000000740000000000005b0000000000008300000000000028000000000000740000000000005100000000000019000000000000500000000000005b00000000000019000000000000510000000000002800000000000048000000000000170000000000003a000000000000c4000000000000a50000000000007a0000000000004f0000000000000800000000000002000000000000820000000000001c000000000000210000000000005a0000000000006f000000000000c400000000000079000000000000190000000000003d000000000000280000000000002f0000000000004f00000000000040000000000000840000000000001400000000000035000000000000b4000000000000800000000000006800000000000001000000000000100000000000007c000000000000bc0000000000001400000000000004000000000000380000000000000d0000000000006a00000000000040000000000000040000000000008b0000000000003a000000000000320000000000003f000000000000080000000000002b000000000000790000000000007900000000000051000000000000480000000000006a000000000000590000000000007a000000000000720000000000005b000000000000070000000000002f000000000000a000000000000020000000000000970000000000009700000000000028000000000000b4000000000000a1000000000000900000000000006f0000000000008000000000000079000000000000240000000000009d000000000000750000000000000d0000000000003a00000000000035000000000000670000000000001400000000000059000000000000ac0000000000001c0000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000100000000000009000000000000008000000000000620000000000005c0000000000004100000000000034000000000000b800000000000042000000000000a50000000000007e000000000000a0000000000000420000000000007d0000000000006400000000000079000000000000a5000000000000640000000000007d000000000000a0000000000000590000000000005c00000000000021000000000000bb0000000000003f0000000000005a0000000000007500000000000020000000000000080000000000007a0000000000007000000000000084000000000000a10000000000002e000000000000bb00000000000056000000000000640000000000002d000000000000a0000000000000bc000000000000750000000000003900000000000082000000000000500000000000000d0000000000007b00000000000072000000000000120000000000000400000000000040, 0x9e0000000000001b000000000000c60000000000006d000000000000be00000000000056000000000000410000000000003c000000000000b200000000000078000000000000260000000000003e00000000000099000000000000880000000000006f0000000000005d000000000000ad0000000000008a00000000000022000000000000240000000000008e0000000000000b0000000000000f0000000000004400000000000065000000000000920000000000004b0000000000003c000000000000750000000000006100000000000084000000000000830000000000000d000000000000c2000000000000af000000000000a00000000000005e000000000000b10000000000003b0000000000000d000000000000bf0000000000005f0000000000002100000000000047000000000000bd000000000000a2000000000000ac0000000000000000000000000027000000000000270000000000003c00000000000065000000000000c5000000000000a30000000000007700000000000057000000000000bf0000000000002e000000000000420000000000009600000000000065000000000000340000000000009200000000000053000000000000740000000000007e000000000000ac000000000000bd00000000000050000000000000680000000000002d000000000000610000000000007c000000000000150000000000000b0000000000009c0000000000009f00000000000061000000000000420000000000007b000000000000980000000000007700000000000065000000000000c200000000000035000000000000790000000000002c00000000000040000000000000ac000000000000b8000000000000940000000000002c000000000000120000000000003800000000000001000000000000290000000000008d000000000000b90000000000003c00000000000053000000000000840000000000007100000000000075000000000000ac000000000000860000000000003000000000000012000000000000780000000000006100000000000022000000000000a300000000000000000000000000b0000000000000a100000000000092000000000000170000000000001f000000000000780000000000006f000000000000930000000000001c000000000000b2000000000000030000000000004d00000000000098000000000000520000000000001e000000000000840000000000000300000000000009000000000000ae0000000000007b000000000000740000000000007e00000000000063000000000000b0000000000000a00000000000000c0000000000007e0000000000005b000000000000410000000000007b00000000000028000000000000010000000000000a0000000000002c00000000000098000000000000000000000000004700000000000059000000000000490000000000009f000000000000ae000000000000240000000000006a0000000000003d000000000000020000000000009b000000000000b5000000000000a2000000000000b8000000000000220000000000000d000000000000c6000000000000660000000000008a000000000000520000000000002f0000000000005a0000000000007600000000000029000000000000910000000000009200000000000081000000000000270000000000001b000000000000b90000000000004b0000000000005c0000000000004b00000000000030000000000000a9000000000000250000000000007a0000000000000900000000000010000000000000480000000000006a00000000000077000000000000870000000000002a000000000000c5000000000000ab0000000000007f0000000000000400000000000067000000000000bf0000000000004b000000000000580000000000003a000000000000310000000000002c0000000000001f000000000000c10000000000006f00000000000011000000000000210000000000001b0000000000005e0000000000004600000000000021000000000000650000000000005a0000000000005900000000000036000000000000210000000000004d000000000000310000000000007300000000000030000000000000120000000000009d000000000000c5000000000000b60000000000008d000000000000390000000000007f0000000000008b0000000000008a00000000000089000000000000420000000000000f00000000000026000000000000750000000000006a000000000000020000000000007d00000000000000000000000000bf000000000000490000000000008c0000000000007d0000000000002f000000000000190000000000007200000000000017000000000000b3000000000000c300000000000001, [(3, 0x310000000000009e0000000000007d00000000000003000000000000000000000000008200000000000013000000000000b200000000000004000000000000340000000000007a0000000000003d00000000000064000000000000310000000000004c00000000000068000000000000b40000000000004d00000000000040000000000000550000000000003c0000000000000a00000000000006000000000000b10000000000003f0000000000008e00000000000046000000000000be0000000000000b000000000000ac000000000000380000000000001d000000000000520000000000009e0000000000006a000000000000300000000000008800000000000043000000000000af00000000000015000000000000500000000000004f0000000000007a0000000000002d000000000000080000000000009a000000000000880000000000009c00000000000082000000000000ab000000000000810000000000008d000000000000570000000000008b0000000000000800000000000048000000000000940000000000001400000000000008000000000000220000000000002c0000000000007b0000000000002f0000000000002f0000000000001a00000000000073000000000000750000000000008000000000000016000000000000470000000000009c000000000000a0000000000000b800000000000057000000000000590000000000001c000000000000ae0000000000001e000000000000b4000000000000ab0000000000008e0000000000009e00000000000058000000000000b5000000000000550000000000007e00000000000059000000000000bc000000000000230000000000004800000000000011000000000000b5000000000000b4000000000000a7000000000000700000000000003b0000000000009d000000000000060000000000004600000000000078000000000000c3000000000000600000000000005400000000000009000000000000be000000000000b30000000000003a000000000000b60000000000006b000000000000860000000000006d000000000000810000000000008500000000000057000000000000aa000000000000b6000000000000ad000000000000bf00000000000014000000000000480000000000004e000000000000630000000000009d0000000000005700000000000006000000000000b1000000000000470000000000003c000000000000830000000000009200000000000002000000000000470000000000002b000000000000b5000000000000a800000000000098000000000000240000000000009900000000000060000000000000580000000000002e0000000000006a000000000000570000000000004c0000000000004400000000000005000000000000500000000000002d00000000000019000000000000240000000000009a0000000000006c00000000000089000000000000c60000000000002d00000000000006000000000000280000000000006600000000000091000000000000c50000000000008000000000000023000000000000500000000000007e000000000000590000000000008b0000000000000d00000000000049000000000000030000000000008f0000000000000e0000000000002f000000000000080000000000001a0000000000009700000000000060000000000000c0000000000000680000000000004d0000000000000e00000000000079000000000000b70000000000006200000000000067000000000000bf00000000000002000000000000b2000000000000ba000000000000030000000000006d0000000000000200000000000043000000000000290000000000004c00000000000057000000000000140000000000008c0000000000000300000000000015000000000000410000000000003500000000000051000000000000b2000000000000c400000000000029000000000000a0000000000000000000000000001b000000000000870000000000001d0000000000004d00000000000065000000000000630000000000001d00000000000045000000000000530000000000009a00000000000092000000000000090000000000007b000000000000b10000000000009c00000000000060000000000000b7000000000000b6000000000000b8000000000000120000000000001600000000000052000000000000760000000000006f0000000000007f00000000000070000000000000a000000000000016000000000000a00000000000005b0000000000004b0000000000008d0000000000006b0000000000008a0000000000007e0000000000006a0000000000002e0000000000005c0000000000008800000000000013000000000000bf, 0x7e00000000000083000000000000ba000000000000a2000000000000500000000000006400000000000053000000000000a80000000000007d000000000000670000000000005d00000000000000000000000000100000000000006500000000000001000000000000b800000000000008000000000000810000000000009d00000000000011000000000000a10000000000008f00000000000036000000000000a50000000000007a0000000000005900000000000066000000000000640000000000005100000000000065000000000000a30000000000004a0000000000002100000000000066000000000000a800000000000002000000000000ab0000000000000b0000000000005200000000000021000000000000bc000000000000250000000000001c000000000000ab0000000000008c0000000000002e0000000000000a000000000000430000000000009b000000000000210000000000008f000000000000bd00000000000060000000000000110000000000002a000000000000ad0000000000008e000000000000860000000000005500000000000036000000000000890000000000008700000000000053000000000000c10000000000008c000000000000670000000000007800000000000066000000000000a70000000000001c0000000000000b00000000000050000000000000b7000000000000440000000000008a000000000000740000000000009a00000000000025000000000000060000000000004d0000000000006b0000000000000c000000000000b80000000000008b0000000000003800000000000010000000000000450000000000008f000000000000300000000000008c0000000000001a000000000000b30000000000006b000000000000b4000000000000200000000000007d0000000000003e000000000000710000000000001000000000000065000000000000260000000000006b000000000000a90000000000005c0000000000000500000000000055000000000000790000000000008d000000000000570000000000001a000000000000490000000000008700000000000048000000000000040000000000005b000000000000330000000000008b000000000000300000000000001a000000000000b20000000000007f000000000000b2000000000000000000000000008d0000000000007a00000000000064000000000000680000000000008b000000000000a20000000000003b000000000000bd0000000000008000000000000039000000000000b80000000000002a0000000000001a0000000000007b000000000000ac00000000000084000000000000a80000000000007700000000000082000000000000040000000000002b000000000000b20000000000009500000000000022000000000000850000000000006f000000000000c10000000000003f0000000000004e000000000000840000000000004400000000000094000000000000740000000000006c00000000000025000000000000c60000000000003c000000000000b4000000000000360000000000002d000000000000810000000000001b0000000000004a0000000000008100000000000001000000000000630000000000001b00000000000081000000000000000000000000009c00000000000005000000000000b8000000000000000000000000001000000000000023000000000000c3000000000000170000000000005b0000000000000e0000000000006d00000000000012000000000000b400000000000016000000000000b5000000000000270000000000004f00000000000032000000000000b20000000000001e0000000000007000000000000021000000000000910000000000004d00000000000015000000000000440000000000002d000000000000a7000000000000ba0000000000004c000000000000c40000000000009b000000000000540000000000004d0000000000006d0000000000009b000000000000230000000000006e000000000000880000000000007a000000000000bb000000000000c50000000000000900000000000028000000000000c2000000000000740000000000000a000000000000a1000000000000aa0000000000007e000000000000c6000000000000210000000000004e000000000000b6000000000000bd000000000000220000000000007b0000000000007900000000000028000000000000310000000000003d000000000000140000000000006c00000000000079000000000000700000000000006f000000000000770000000000006c000000000000be0000000000002c0000000000005d000000000000050000000000001100000000000005000000000000220000000000001400000000000008), (83, 0x31000000000000af0000000000008c000000000000a50000000000001f0000000000008f000000000000690000000000004b000000000000350000000000005a000000000000780000000000003900000000000045000000000000b60000000000000c000000000000480000000000003c0000000000005a00000000000073000000000000950000000000007a000000000000a1000000000000850000000000002b00000000000042000000000000c4000000000000150000000000007f000000000000580000000000000e000000000000c200000000000011000000000000a2000000000000730000000000005000000000000052000000000000c00000000000001a00000000000020000000000000520000000000006a00000000000042000000000000bc000000000000b1000000000000bb000000000000450000000000004400000000000085000000000000c10000000000004f0000000000005d0000000000000c0000000000000f000000000000be0000000000000d0000000000004800000000000075000000000000130000000000003b000000000000bc00000000000099000000000000ad00000000000063000000000000460000000000003c00000000000029000000000000530000000000000d000000000000050000000000002500000000000049000000000000470000000000006d000000000000bf0000000000004d0000000000006e000000000000ba0000000000004e00000000000050000000000000ad000000000000960000000000004000000000000067000000000000630000000000001a0000000000001700000000000065000000000000c40000000000008e000000000000440000000000004f0000000000004d000000000000020000000000007400000000000079000000000000080000000000009a000000000000b20000000000005b0000000000006e000000000000220000000000004b0000000000009b0000000000003d0000000000001c000000000000350000000000001b0000000000003100000000000084000000000000380000000000007f00000000000085000000000000550000000000006a000000000000a80000000000009800000000000032000000000000b10000000000009c00000000000071000000000000b8000000000000190000000000009500000000000002000000000000a800000000000060000000000000ac0000000000004900000000000035000000000000290000000000002f000000000000060000000000008a00000000000095000000000000530000000000006c0000000000003c000000000000b0000000000000a300000000000097000000000000a60000000000007b0000000000008a0000000000007e0000000000006e00000000000037000000000000b8000000000000840000000000003600000000000098000000000000110000000000003c0000000000008a0000000000003c0000000000001b0000000000001d0000000000003c0000000000005c000000000000920000000000003100000000000005000000000000a2000000000000190000000000003000000000000075000000000000140000000000006d000000000000070000000000002c00000000000008000000000000630000000000008c00000000000032000000000000b30000000000001c0000000000005c00000000000051000000000000a4000000000000700000000000003d00000000000026000000000000040000000000002400000000000092000000000000620000000000009200000000000068000000000000a80000000000004c000000000000b1000000000000b2000000000000430000000000007a0000000000004b00000000000044000000000000500000000000008d0000000000007d00000000000071000000000000580000000000007a0000000000000f0000000000007d00000000000078000000000000c00000000000000700000000000062000000000000a4000000000000c100000000000069000000000000730000000000003e0000000000000400000000000098000000000000910000000000002b000000000000180000000000000b0000000000001100000000000051000000000000260000000000009c0000000000008c000000000000340000000000001e000000000000a40000000000005d0000000000008d0000000000009800000000000034000000000000c20000000000004d000000000000a9000000000000640000000000004f0000000000002e00000000000013000000000000aa0000000000008a000000000000b2000000000000800000000000007d0000000000000d0000000000001b000000000000bc00000000000098000000000000ad00000000000057, 0x140000000000000800000000000079000000000000090000000000007e0000000000007200000000000094000000000000490000000000000e00000000000061000000000000970000000000009f0000000000009b0000000000005b00000000000022000000000000b1000000000000600000000000003500000000000020000000000000c3000000000000c100000000000086000000000000a500000000000008000000000000580000000000008c0000000000001e000000000000b00000000000004a000000000000870000000000005f0000000000002b0000000000001f0000000000001d000000000000900000000000005e00000000000028000000000000bd000000000000590000000000002f000000000000180000000000004d00000000000058000000000000ab000000000000ad0000000000003c000000000000bd00000000000012000000000000640000000000000200000000000063000000000000360000000000002f0000000000006400000000000042000000000000b100000000000023000000000000420000000000000c000000000000550000000000006b000000000000a7000000000000b8000000000000c600000000000049000000000000670000000000005c000000000000790000000000001c0000000000007a0000000000004f000000000000ae000000000000a5000000000000750000000000006c000000000000c0000000000000ae0000000000005400000000000075000000000000aa000000000000250000000000001e000000000000260000000000006b0000000000003800000000000017000000000000a00000000000000e000000000000450000000000002b00000000000070000000000000c4000000000000170000000000008800000000000024000000000000580000000000001a00000000000037000000000000360000000000008c0000000000004800000000000007000000000000a90000000000002f000000000000b90000000000002a0000000000007b0000000000008b000000000000030000000000003f000000000000110000000000006b0000000000009d0000000000006c000000000000a8000000000000ad0000000000000f000000000000600000000000008a00000000000025000000000000c40000000000009a00000000000005000000000000c200000000000038000000000000b30000000000007d0000000000004d000000000000b50000000000002f0000000000002000000000000043000000000000860000000000004600000000000065000000000000ba0000000000008f000000000000520000000000002f000000000000070000000000008d000000000000a6000000000000270000000000004a0000000000003c0000000000005100000000000029000000000000790000000000003a00000000000088000000000000030000000000004f00000000000029000000000000170000000000005b00000000000002000000000000ba0000000000001600000000000070000000000000620000000000000f000000000000b4000000000000a1000000000000a800000000000001000000000000550000000000008f000000000000190000000000002f0000000000002e000000000000a0000000000000a00000000000008f0000000000002100000000000017000000000000750000000000004e0000000000002d00000000000040000000000000a30000000000002800000000000082000000000000b7000000000000450000000000002900000000000037000000000000be0000000000009700000000000052000000000000bb000000000000a60000000000003a000000000000ae000000000000c2000000000000be000000000000070000000000000e00000000000054000000000000950000000000008b000000000000ae0000000000000a000000000000c60000000000009f0000000000005a0000000000002d000000000000940000000000006d000000000000aa000000000000b60000000000006100000000000076000000000000790000000000006d0000000000000f000000000000120000000000008700000000000097000000000000580000000000008d000000000000590000000000009a00000000000076000000000000650000000000005e0000000000002a0000000000000a0000000000000c0000000000000e00000000000069000000000000bc000000000000900000000000006f000000000000210000000000009d0000000000001f00000000000013000000000000b700000000000053000000000000bf0000000000009000000000000030000000000000240000000000002d00000000000052000000000000c3000000000000300000000000008f00000000000086)])
  ]⟩

private def e_251 : A115257H3.CertEntry :=
  ⟨251, 569, 27, 37, 64, [
    (1, 0x1000000000000000e, 0, []),
    (250, 0x1000000000000022f00000000000000b000000000000000d400000000000000e10000000000000028000000000000011d000000000000013d000000000000022100000000000001ef0000000000000009000000000000014600000000000000760000000000000060000000000000002c000000000000015400000000000000f200000000000001550000000000000132000000000000011e00000000000001d500000000000000140000000000000005000000000000021c00000000000001ce000000000000012300000000000000d600000000000001ac0000000000000066000000000000006600000000000001fb00000000000000d40000000000000229000000000000000300000000000000cf000000000000016600000000000001ad00000000000001d8000000000000014400000000000000820000000000000140000000000000005800000000000000fe00000000000001f0000000000000003b00000000000000aa000000000000012f000000000000015f00000000000000e8000000000000019a000000000000001400000000000001a400000000000000fe00000000000001eb0000000000000143000000000000010d000000000000002b0000000000000176000000000000000c0000000000000140000000000000003700000000000001e9000000000000019c000000000000014900000000000000c4000000000000005700000000000002030000000000000102000000000000011800000000000000c200000000000000c4000000000000009e000000000000007f0000000000000121000000000000012d0000000000000072000000000000013f000000000000000500000000000001b300000000000001630000000000000230000000000000007000000000000001e3000000000000006d00000000000000cf00000000000000ab0000000000000078000000000000008000000000000001b0000000000000010b000000000000019500000000000000000000000000000084000000000000004900000000000001e300000000000000e100000000000000f7000000000000001800000000000000cf00000000000000ac00000000000000f00000000000000172000000000000000200000000000001f200000000000001650000000000000148000000000000006500000000000000ac000000000000004d0000000000000096000000000000021f000000000000023600000000000001f4000000000000007500000000000000e700000000000001ed00000000000001a800000000000001ae0000000000000199000000000000019500000000000000830000000000000175000000000000022a000000000000020b00000000000000d9000000000000003b000000000000013700000000000002320000000000000010000000000000004d000000000000019500000000000001680000000000000002000000000000021b000000000000005200000000000001280000000000000009000000000000009b000000000000012400000000000001f100000000000001c0000000000000012400000000000000020000000000000063000000000000005c00000000000000a70000000000000116000000000000019b0000000000000184000000000000003a000000000000000a0000000000000055000000000000011e00000000000000ef0000000000000108000000000000000500000000000001eb000000000000020c000000000000020b000000000000014000000000000000490000000000000208000000000000005200000000000001a100000000000001a100000000000000690000000000000088000000000000012300000000000001eb00000000000001050000000000000062000000000000001400000000000000b900000000000001310000000000000000000000000000021f00000000000000f5000000000000000c000000000000017d00000000000000c0000000000000005600000000000000de0000000000000078000000000000002400000000000000ce0000000000000208000000000000007a00000000000001f70000000000000214000000000000005700000000000001d80000000000000100000000000000017f000000000000003400000000000000480000000000000074000000000000023600000000000001df000000000000010a00000000000001170000000000000015000000000000022700000000000001e3000000000000022000000000000001920000000000000195000000000000012c0000000000000020000000000000018500000000000001a0000000000000000800000000000001f4000000000000011300000000000000be000000000000010b000000000000018500000000000000a300000000000001f1000000000000005e000000000000014700000000000000f200000000000000ff0000000000000193000000000000017500000000000001c7000000000000001f0000000000000089000000000000001700000000000001e1000000000000003e00000000000000ca000000000000014a00000000000001dc000000000000009d0000000000000162000000000000015f0000000000000002000000000000011700000000000000bd00000000000000e100000000000001ec000000000000017b00000000000001eb000000000000000a0000000000000153000000000000011300000000000001c9000000000000000e000000000000018900000000000001f9000000000000000e, 0x40000000000000005100000000000000be00000000000000ff000000000000022f00000000000001ec00000000000001ce00000000000001bc00000000000001610000000000000077000000000000002500000000000001e500000000000000cd0000000000000154000000000000010a00000000000001c6000000000000021500000000000001240000000000000112000000000000014200000000000000a40000000000000006000000000000020b0000000000000211000000000000020b0000000000000085000000000000022d0000000000000080000000000000012f00000000000001d000000000000000df000000000000011d00000000000001b700000000000001190000000000000102000000000000004f0000000000000018000000000000000a00000000000000ed00000000000000330000000000000170000000000000003a00000000000000860000000000000167000000000000004e00000000000000a1000000000000017900000000000001fa000000000000022b000000000000005800000000000001a3000000000000016b00000000000001a00000000000000155000000000000020d000000000000012b00000000000000d000000000000001e4000000000000008c00000000000001eb000000000000020c000000000000004000000000000001dc000000000000013900000000000001fe00000000000000b600000000000000c000000000000001da000000000000000200000000000000ec000000000000001800000000000001f5000000000000017b00000000000000720000000000000187000000000000018300000000000000e000000000000001a1000000000000009400000000000000830000000000000145000000000000017d00000000000001a40000000000000205000000000000019a00000000000001ae00000000000000ce00000000000000a30000000000000007000000000000010000000000000000fa00000000000000e500000000000000490000000000000012000000000000019400000000000000c20000000000000098000000000000020f000000000000015500000000000001610000000000000216000000000000006200000000000002090000000000000032000000000000017b000000000000016b00000000000001dc00000000000001ba00000000000000f900000000000000f800000000000001d30000000000000169000000000000015800000000000001a800000000000000b700000000000001800000000000000059000000000000016a0000000000000202000000000000009e00000000000000b30000000000000091000000000000007200000000000001150000000000000140000000000000012900000000000001310000000000000233000000000000022c00000000000001eb0000000000000145000000000000016800000000000000fd0000000000000203000000000000016e00000000000001dc000000000000009f000000000000003700000000000000a10000000000000059000000000000019b00000000000002230000000000000165000000000000005200000000000000380000000000000076000000000000009900000000000001d6000000000000013f000000000000005500000000000000e8000000000000014f00000000000000b20000000000000141000000000000019100000000000001610000000000000070000000000000008b0000000000000195000000000000008400000000000001fa000000000000019b00000000000000d50000000000000141000000000000013700000000000000be00000000000000ef000000000000018300000000000001c30000000000000203000000000000014a0000000000000004000000000000002500000000000001610000000000000212000000000000003c0000000000000036000000000000008f00000000000001e000000000000001460000000000000121000000000000018c00000000000000bc000000000000014900000000000000d90000000000000123000000000000009600000000000001a900000000000000a4000000000000008000000000000000a9000000000000020d00000000000000f30000000000000213000000000000013e00000000000000c8000000000000002c0000000000000227000000000000014000000000000000fa00000000000001a30000000000000188000000000000006100000000000000f700000000000001230000000000000009000000000000001b00000000000002210000000000000236000000000000006c000000000000016e0000000000000227000000000000015000000000000001b800000000000001a70000000000000149000000000000015a00000000000001eb0000000000000216000000000000009500000000000001e2000000000000003600000000000000ac00000000000000f900000000000000ca000000000000005f000000000000023100000000000001b4000000000000004100000000000001c0000000000000010d00000000000001e10000000000000088000000000000017a000000000000007f000000000000002600000000000001e2000000000000002700000000000000470000000000000192000000000000008f000000000000002b00000000000001f800000000000001d4000000000000002500000000000000d4000000000000007100000000000001ed000000000000000a0000000000000001, [(2, 0x7d00000000000001470000000000000019000000000000004f00000000000000ba000000000000000900000000000001bb00000000000000c1000000000000014f000000000000015a000000000000013800000000000000a5000000000000010f0000000000000072000000000000012900000000000000e10000000000000213000000000000017400000000000000ec000000000000020b000000000000014b00000000000000d400000000000000230000000000000072000000000000014d000000000000014b000000000000017600000000000000a8000000000000012a00000000000001ea000000000000022200000000000000af00000000000000d6000000000000001200000000000001250000000000000207000000000000014d00000000000001d2000000000000022500000000000000c000000000000000170000000000000095000000000000011f00000000000000ae00000000000000ef00000000000001c70000000000000165000000000000002300000000000001970000000000000019000000000000006700000000000001e400000000000000c8000000000000009100000000000001490000000000000012000000000000006a00000000000001cb000000000000017d0000000000000173000000000000001a00000000000001ce00000000000001dd00000000000001ba00000000000001b100000000000001fa00000000000000220000000000000147000000000000023800000000000002030000000000000102000000000000019c000000000000016a0000000000000046000000000000002c00000000000000e4000000000000008c000000000000003e0000000000000128000000000000003500000000000000a700000000000001dd000000000000012d00000000000001db000000000000011a000000000000018d000000000000013700000000000001f90000000000000019000000000000003c000000000000003e000000000000021f00000000000001bd000000000000007400000000000000dc00000000000000b600000000000000b800000000000001340000000000000154000000000000014400000000000002100000000000000211000000000000005600000000000000f000000000000002150000000000000008000000000000006b000000000000019e000000000000017c00000000000001d900000000000002050000000000000217000000000000006600000000000000af00000000000000b90000000000000189000000000000006500000000000001ba0000000000000194000000000000020b000000000000022400000000000000dd000000000000009500000000000001f5000000000000000d000000000000013800000000000001da00000000000001d0000000000000021b0000000000000179000000000000008b000000000000022c000000000000014b00000000000000ad00000000000002130000000000000196000000000000012f0000000000000216000000000000002a000000000000011d00000000000000a6000000000000017900000000000000d6000000000000006e0000000000000128000000000000017900000000000001ce000000000000022e00000000000000a800000000000001930000000000000087000000000000013f00000000000001dc000000000000016e0000000000000225000000000000001900000000000000ec000000000000023200000000000001df00000000000001470000000000000085000000000000023800000000000000f10000000000000166000000000000003e00000000000000520000000000000224000000000000001d000000000000009e000000000000020b0000000000000217000000000000007b000000000000015c000000000000004e000000000000009800000000000000a600000000000000d20000000000000079000000000000014300000000000000c100000000000000510000000000000011000000000000000100000000000000f200000000000000340000000000000148000000000000019e00000000000001a9000000000000015e00000000000001d600000000000001a000000000000000df000000000000015c0000000000000081000000000000011100000000000001640000000000000015000000000000020e0000000000000065000000000000019d000000000000013d0000000000000234000000000000003600000000000000d80000000000000071000000000000021000000000000000940000000000000190000000000000003a00000000000001b200000000000000bb00000000000000bd000000000000007d00000000000000a400000000000000c400000000000000d2000000000000020c00000000000001a2000000000000006900000000000001c5000000000000005000000000000002210000000000000097000000000000018c0000000000000024000000000000022a00000000000000b300000000000001cb00000000000001d4000000000000008f0000000000000122000000000000002f00000000000000af00000000000001c100000000000000e100000000000000d600000000000000840000000000000093000000000000007200000000000001de00000000000002230000000000000019000000000000014b0000000000000045000000000000008e000000000000010d00000000000000300000000000000065000000000000001d, 0xea000000000000001d0000000000000233000000000000000e00000000000000c6000000000000010c00000000000000e900000000000001ad000000000000006f000000000000013000000000000001750000000000000227000000000000022b00000000000001120000000000000143000000000000014f000000000000016b000000000000001b0000000000000182000000000000012d000000000000015600000000000001040000000000000112000000000000013100000000000001c8000000000000007b00000000000001080000000000000143000000000000017a00000000000000be00000000000001c000000000000000140000000000000141000000000000016b00000000000000aa0000000000000160000000000000001300000000000000b400000000000000a9000000000000017a00000000000001c700000000000000f400000000000000e700000000000001a800000000000000c0000000000000015800000000000000c5000000000000019c000000000000015400000000000000f7000000000000022200000000000001d4000000000000013d000000000000016600000000000000de000000000000012a000000000000001b00000000000000d000000000000001ac000000000000012200000000000000ea000000000000017100000000000002110000000000000190000000000000002e00000000000000ca00000000000000250000000000000060000000000000010800000000000001a900000000000001a3000000000000021c000000000000014100000000000001e500000000000001f4000000000000006e000000000000006500000000000000a60000000000000110000000000000000d00000000000000c800000000000001e4000000000000019b00000000000001f7000000000000001400000000000000fa00000000000001380000000000000046000000000000013f000000000000000b00000000000001d300000000000000c20000000000000086000000000000015e000000000000004d000000000000001d000000000000006d00000000000001e3000000000000012c000000000000009500000000000000bf00000000000000c6000000000000005e00000000000000f6000000000000014d000000000000021f0000000000000126000000000000010c000000000000010900000000000000f500000000000000c9000000000000018a00000000000001ee00000000000000b800000000000000c800000000000000200000000000000075000000000000023100000000000000d000000000000000d1000000000000020e00000000000000bf00000000000000b0000000000000021c0000000000000173000000000000020c000000000000005d000000000000022100000000000001f60000000000000133000000000000000b0000000000000004000000000000021000000000000001f1000000000000013d00000000000001c80000000000000222000000000000006c000000000000007d000000000000005400000000000000430000000000000126000000000000014f000000000000009f000000000000012c00000000000001f500000000000001c3000000000000018a00000000000000f7000000000000002c000000000000004400000000000002020000000000000132000000000000015700000000000000e3000000000000000800000000000001a100000000000000a300000000000001f700000000000001bf000000000000014e000000000000001e00000000000001f5000000000000013c00000000000001a90000000000000215000000000000010c000000000000009f000000000000000a0000000000000093000000000000007b00000000000001560000000000000186000000000000010300000000000001ff000000000000009c000000000000010700000000000002170000000000000184000000000000017000000000000001d5000000000000008a000000000000023000000000000001ae00000000000001ba00000000000000fb0000000000000054000000000000019400000000000000a1000000000000013300000000000001b600000000000000b50000000000000114000000000000000200000000000000c40000000000000223000000000000022100000000000000af000000000000013a0000000000000096000000000000010a0000000000000080000000000000002c00000000000001eb000000000000015900000000000000bc00000000000000050000000000000104000000000000018f000000000000016d0000000000000196000000000000013e000000000000009f000000000000008e000000000000003d0000000000000145000000000000018900000000000000ae00000000000000b000000000000001eb000000000000001a00000000000001500000000000000065000000000000014e00000000000001e9000000000000002b00000000000000d1000000000000012e00000000000000db000000000000013300000000000001c5000000000000011f000000000000008800000000000001b400000000000000de0000000000000224000000000000003400000000000001340000000000000000000000000000018b00000000000000fa00000000000001fd0000000000000063000000000000014d00000000000001d3000000000000007a0000000000000079000000000000001500000000000000f9000000000000004d), (5, 0x1b000000000000000b0000000000000127000000000000012500000000000000c2000000000000015000000000000000fa00000000000001c2000000000000005000000000000001a000000000000002150000000000000000000000000000021000000000000000b40000000000000078000000000000002500000000000001a500000000000000d700000000000001e7000000000000002f00000000000001be000000000000003e00000000000000a800000000000001f2000000000000006700000000000001ae00000000000001560000000000000216000000000000021700000000000001a7000000000000009a000000000000005f000000000000000b00000000000001b300000000000000770000000000000057000000000000023600000000000001690000000000000005000000000000008f00000000000001a9000000000000010000000000000000c7000000000000009500000000000000e4000000000000007c000000000000011a000000000000023300000000000000c10000000000000219000000000000013f0000000000000137000000000000011100000000000000f8000000000000014600000000000000c5000000000000010e0000000000000162000000000000022200000000000000f90000000000000081000000000000012300000000000000d7000000000000010d00000000000000cf00000000000000cf00000000000000d6000000000000004500000000000000d300000000000002000000000000000051000000000000022b000000000000008600000000000000c400000000000001c80000000000000069000000000000000400000000000001ce00000000000001f600000000000000d8000000000000016c00000000000000ff00000000000001d3000000000000022200000000000001b200000000000000bf000000000000003e000000000000001c000000000000004700000000000001210000000000000119000000000000022700000000000001dd00000000000001bb00000000000000e900000000000002100000000000000166000000000000011e000000000000021d000000000000013e0000000000000019000000000000001b000000000000012c0000000000000160000000000000003900000000000001f6000000000000005000000000000001fb0000000000000186000000000000018d0000000000000177000000000000007400000000000001df00000000000001c60000000000000195000000000000001e000000000000013200000000000000f10000000000000206000000000000018f000000000000014300000000000000f800000000000001a1000000000000007b000000000000015d00000000000000a000000000000000ee0000000000000092000000000000016700000000000001eb00000000000001be000000000000005f00000000000001ab000000000000011f00000000000000b000000000000000f8000000000000013200000000000001b40000000000000045000000000000003a000000000000013e000000000000014200000000000000be00000000000000d100000000000001c1000000000000004300000000000002210000000000000041000000000000005c0000000000000185000000000000004200000000000001ce000000000000020d00000000000000e1000000000000005900000000000000ac00000000000001990000000000000233000000000000001d00000000000001cb00000000000001aa000000000000004900000000000000f80000000000000107000000000000012d000000000000003c0000000000000167000000000000018500000000000000ae000000000000004a00000000000000ae0000000000000013000000000000000100000000000001d40000000000000141000000000000011d000000000000004a000000000000021f000000000000022300000000000001f20000000000000029000000000000011b00000000000001d30000000000000077000000000000017b00000000000001bf000000000000021e000000000000001b000000000000004900000000000002000000000000000032000000000000002500000000000000a7000000000000000d0000000000000137000000000000022e00000000000001d0000000000000014d000000000000020c000000000000009800000000000000300000000000000182000000000000000800000000000000e0000000000000001a000000000000006f0000000000000149000000000000006400000000000001d9000000000000010600000000000001b50000000000000092000000000000009200000000000000b600000000000000a900000000000000530000000000000033000000000000007b0000000000000141000000000000011100000000000001af000000000000011c0000000000000219000000000000018100000000000000f20000000000000087000000000000002a000000000000019c0000000000000115000000000000001700000000000000dc00000000000000e000000000000000ae0000000000000238000000000000008000000000000000cd000000000000007600000000000001840000000000000154000000000000000400000000000002360000000000000166000000000000008d00000000000001f1000000000000019800000000000000b1000000000000021e0000000000000032000000000000007e, 0x171000000000000011000000000000001eb00000000000001a7000000000000021f00000000000001470000000000000047000000000000004100000000000000d400000000000000a000000000000002320000000000000161000000000000012e0000000000000141000000000000002700000000000000bc000000000000001700000000000001db00000000000001d60000000000000103000000000000009900000000000000d3000000000000023100000000000001f4000000000000000e00000000000000d90000000000000093000000000000023600000000000001020000000000000182000000000000011400000000000000fe000000000000021f0000000000000099000000000000001e000000000000023700000000000002220000000000000008000000000000012e00000000000000970000000000000007000000000000016d0000000000000127000000000000020b000000000000011d000000000000016a000000000000017e0000000000000168000000000000003300000000000000e0000000000000004e00000000000000d600000000000000a6000000000000006a00000000000000b5000000000000017d000000000000003e00000000000001fe00000000000001ed0000000000000025000000000000008b000000000000009e000000000000009f000000000000007a0000000000000082000000000000002800000000000000fe000000000000007d000000000000017d00000000000001b4000000000000007100000000000001fb000000000000022e000000000000020200000000000000df000000000000016000000000000000b50000000000000093000000000000014000000000000001cd000000000000008e00000000000001c70000000000000052000000000000015b00000000000000a4000000000000020a000000000000003200000000000000bf0000000000000079000000000000011e0000000000000015000000000000007c000000000000020f000000000000019a000000000000016b000000000000011d00000000000000c2000000000000013100000000000001280000000000000092000000000000005d000000000000010c00000000000001be000000000000020500000000000001a300000000000001370000000000000026000000000000018400000000000001b6000000000000016900000000000000fc00000000000002210000000000000073000000000000000d000000000000020c00000000000001ef0000000000000112000000000000007800000000000001670000000000000088000000000000006400000000000000df00000000000000a6000000000000001e000000000000015400000000000000a000000000000001e20000000000000012000000000000013600000000000000db00000000000000a1000000000000021600000000000000aa000000000000007500000000000000d2000000000000002a000000000000017500000000000001d7000000000000005400000000000001f0000000000000018f0000000000000132000000000000013100000000000000f3000000000000007d000000000000007d00000000000000670000000000000105000000000000011e000000000000015f00000000000000a5000000000000004f0000000000000116000000000000017c00000000000000d1000000000000013c0000000000000122000000000000011a000000000000010e000000000000009e000000000000007000000000000001ce0000000000000050000000000000020300000000000000be000000000000001100000000000001bf0000000000000063000000000000015b00000000000000980000000000000095000000000000014800000000000001e60000000000000093000000000000001600000000000001cf000000000000016500000000000001c700000000000001b2000000000000005a000000000000016f00000000000001f6000000000000018300000000000001cb000000000000013c00000000000001d90000000000000061000000000000021800000000000001cd000000000000006200000000000000aa00000000000001cf000000000000021f000000000000003100000000000001ed000000000000002e000000000000006e000000000000020d00000000000000ab00000000000002370000000000000067000000000000011c000000000000009200000000000001a7000000000000013b00000000000001c800000000000000710000000000000008000000000000009700000000000000fc0000000000000040000000000000006c00000000000001d3000000000000014400000000000001f6000000000000022b0000000000000180000000000000009300000000000001f40000000000000215000000000000003e00000000000001a600000000000001830000000000000045000000000000001e000000000000007b00000000000000cc00000000000001ba00000000000000690000000000000178000000000000002300000000000000c0000000000000012200000000000001fd000000000000021500000000000000c900000000000001bc000000000000022400000000000000ef000000000000010900000000000000af00000000000000fc000000000000006d00000000000000ff000000000000005a00000000000001be000000000000011900000000000001c400000000000001450000000000000086)])
  ]⟩

private def e_253 : A115257H3.CertEntry :=
  ⟨253, 41, 19, 25, 44, [
    (2, 0x10000000002000000000016, 0x900000000001, [(2, 0x18, 0xc0000000001c)]),
    (20, 0x10000000000200000000000000000000090000000000b0000000001e0000000002300000000008000000000070000000000c00000000028000000000050000000002400000000022000000000160000000000600000000009000000000250000000001a000000000000000000000d, 0x1900000000005000000000130000000001f00000000012000000000170000000001c0000000000800000000000000000000100000000000d0000000000b0000000000d00000000011000000000260000000000000000000018000000000040000000002700000000001, [(2, 0x140000000001f0000000001f0000000000c000000000130000000001a00000000011000000000210000000001100000000022000000000070000000000d000000000180000000000c0000000001d00000000025000000000020000000001000000000019, 0x1c0000000000c0000000000c0000000000d0000000000f000000000120000000000f000000000160000000000c000000000070000000001f0000000000700000000014000000000170000000000d0000000000800000000014000000000190000000001900000000008), (5, 0x140000000000c000000000160000000001b00000000028000000000170000000000400000000002000000000150000000001a00000000023000000000000000000001100000000007000000000010000000001e000000000240000000002400000000027, 0x260000000001d000000000070000000001800000000027000000000280000000001a0000000001b00000000006000000000250000000000c000000000000000000000a0000000002500000000003000000000040000000001f000000000030000000001500000000025)]),
    (52, 0x1000000000170000000000300000000028000000000110000000000a0000000000c0000000000b00000000002000000000210000000001c0000000001900000000006000000000040000000000a00000000003000000000280000000000d000000000140000000000f0000000000b0000000000c00000000026000000000110000000000b00000000008000000000160000000000400000000002000000000170000000000e000000000220000000000c0000000002700000000015000000000230000000001f000000000040000000000d000000000210000000001d0000000001d0000000000200000000007000000000080000000001c00000000021000000000030000000000b00000000008000000000270000000000a00000000017, 0x1e0000000001e0000000000b0000000000c00000000009000000000150000000001100000000016000000000140000000000700000000002000000000060000000000c00000000022000000000190000000000900000000021000000000010000000000900000000027000000000170000000000c000000000030000000000900000000021000000000170000000001e000000000050000000001c0000000002500000000009000000000030000000000000000000013000000000070000000001800000000020000000000120000000000c000000000020000000000100000000006000000000230000000001c00000000027000000000060000000000e000000000270000000001a000000000220000000001200000000001, [(2, 0x40000000000200000000011000000000170000000000f0000000000b0000000000000000000017000000000030000000000200000000005000000000090000000000800000000014000000000060000000000b0000000000f0000000002800000000003000000000050000000001000000000028000000000220000000000b0000000002700000000015000000000260000000000300000000024000000000280000000000000000000024000000000270000000000e0000000001a00000000000000000000130000000000100000000006000000000180000000002300000000016000000000160000000001d00000000002000000000180000000000d00000000003000000000010000000000600000000016, 0x25000000000000000000002500000000000000000000160000000001a00000000024000000000280000000000500000000023000000000170000000000e000000000090000000001f00000000017000000000110000000001700000000015000000000110000000000e0000000000a0000000000c000000000280000000001f0000000001b0000000000e0000000000600000000022000000000120000000001c0000000001e00000000001000000000260000000001700000000009000000000230000000002100000000027000000000240000000002400000000004000000000280000000000000000000019000000000060000000001b000000000160000000001b0000000000500000000021000000000260000000000d), (13, 0x280000000000500000000006000000000060000000001900000000009000000000120000000000a0000000001500000000004000000000030000000000700000000022000000000070000000000e000000000060000000001d0000000001e00000000024000000000250000000000500000000016000000000280000000000d000000000030000000001a0000000001c0000000000b000000000210000000000300000000004000000000040000000000f0000000001e000000000140000000001200000000028000000000230000000001500000000020000000000050000000001a0000000002200000000001000000000170000000001a0000000000a00000000013000000000150000000002700000000016, 0x250000000001100000000001000000000210000000000e000000000130000000000f0000000000b0000000001b0000000001100000000021000000000070000000000d00000000024000000000160000000001100000000015000000000200000000000c0000000001700000000019000000000060000000001a0000000001200000000009000000000120000000001300000000011000000000150000000001d0000000001700000000010000000000190000000001d0000000001d0000000000e0000000000f00000000008000000000110000000001300000000014000000000110000000000b00000000004000000000100000000001c0000000002700000000006000000000140000000000e0000000001b0000000000e)]),
    (179, 0x10000000001d0000000000d000000000190000000001c0000000001c00000000027000000000120000000000a0000000000f0000000002700000000000000000000080000000000d0000000000c0000000000d00000000027000000000230000000000d0000000001d000000000160000000000f000000000160000000001a00000000013000000000080000000002600000000008000000000090000000002300000000019000000000200000000000e000000000210000000002100000000016000000000130000000002300000000015000000000060000000000300000000008000000000180000000000b00000000015000000000170000000001e000000000040000000001c0000000001700000000028000000000150000000000d00000000017000000000250000000000a000000000180000000001e0000000000e00000000003000000000120000000002800000000021000000000120000000001a0000000000f0000000000c000000000170000000000d000000000270000000000e0000000001a00000000011000000000160000000002700000000018000000000200000000001f00000000009000000000200000000001e000000000240000000001f000000000050000000000f000000000260000000001a00000000004000000000270000000002700000000009000000000000000000000200000000014000000000260000000000f00000000021000000000030000000001e000000000200000000000a0000000000f000000000250000000002600000000023000000000120000000001b0000000001d0000000001b000000000100000000001a00000000012000000000060000000001b000000000190000000001500000000013000000000060000000001d0000000001c0000000000f0000000000d0000000001e0000000000f0000000001300000000004000000000110000000000a000000000040000000000f0000000000b0000000001b00000000022000000000020000000000c0000000002100000000018000000000030000000000f000000000180000000000a000000000050000000000c00000000014000000000270000000001f000000000010000000001f000000000160000000001c0000000000c00000000003000000000070000000000b0000000000100000000015000000000030000000000000000000013000000000150000000001c000000000020000000000d000000000020000000000900000000006000000000030000000000d0000000000d0000000001000000000023000000000200000000002200000000007000000000070000000001d0000000001d0000000001a0000000002300000000012, 0x70000000000a0000000000f000000000150000000001300000000025000000000260000000000c000000000110000000001e0000000000e000000000000000000001d000000000220000000000900000000008000000000170000000001500000000025000000000020000000000a000000000090000000001c00000000004000000000170000000001800000000028000000000120000000001b00000000013000000000200000000000000000000027000000000280000000001b000000000220000000001d0000000000f00000000002000000000040000000000f0000000000700000000007000000000010000000001d000000000120000000002400000000018000000000170000000001d0000000000800000000014000000000280000000000200000000002000000000130000000001300000000017000000000000000000000c000000000180000000002100000000012000000000170000000001a0000000001b00000000021000000000130000000001f000000000180000000000e0000000001000000000021000000000080000000000f0000000002500000000026000000000220000000000e0000000000e000000000110000000001a00000000024000000000100000000000a0000000000900000000018000000000200000000001d0000000001e00000000021000000000140000000000b0000000000f0000000001b00000000008000000000040000000001d000000000000000000001d000000000210000000000a00000000020000000000060000000001f000000000070000000001b0000000002100000000009000000000020000000001f0000000000200000000022000000000130000000000c00000000023000000000260000000002000000000018000000000070000000000300000000010000000000280000000000a000000000140000000002800000000014000000000270000000002100000000009000000000060000000001a0000000001f0000000000b000000000110000000000c000000000280000000000e000000000120000000001d0000000002200000000022000000000220000000001700000000025000000000280000000001c0000000000e0000000000d00000000003000000000130000000002100000000017000000000250000000000500000000009000000000210000000000400000000018000000000020000000000a0000000000a0000000001c0000000002700000000005000000000060000000001b000000000240000000001d0000000000d00000000026000000000070000000000a000000000090000000001800000000026000000000080000000000c00000000001, [(179, 0x90000000001000000000015000000000040000000000a000000000090000000001000000000026000000000250000000002500000000026000000000280000000000d0000000002200000000010000000000220000000001500000000008000000000270000000002800000000005000000000040000000000a0000000002600000000020000000000010000000001a00000000023000000000190000000000200000000001000000000120000000001c000000000180000000000c00000000005000000000080000000000b000000000090000000001000000000010, 0x200000000000a0000000000d000000000140000000000f000000000170000000002100000000017000000000250000000002600000000005000000000060000000001f00000000020000000000120000000002000000000025000000000090000000000b0000000001800000000006000000000100000000000f0000000000600000000002000000000050000000000e000000000100000000001b0000000000400000000014000000000060000000000f0000000001b000000000260000000001300000000020000000000280000000000c000000000210000000001900000000010000000000240000000000200000000019000000000210000000001e0000000001f000000000070000000000c00000000010000000000090000000000300000000011000000000280000000000c000000000280000000001f000000000040000000000a00000000014000000000190000000000c0000000001d0000000000b0000000000d0000000002000000000012000000000130000000001c0000000001e0000000001e000000000020000000000700000000014000000000250000000000c000000000100000000000a000000000260000000000f0000000000f00000000023000000000010000000001600000000002000000000150000000000a000000000200000000000d0000000001800000000003000000000260000000001f0000000001c000000000280000000001a0000000001b0000000000a000000000180000000000c0000000001200000000001000000000220000000000f00000000021000000000110000000001900000000017000000000000000000001d0000000001d0000000000f0000000000200000000018000000000110000000002400000000006000000000150000000001a0000000001e000000000270000000001c00000000011000000000060000000001800000000004000000000150000000002400000000024000000000080000000000f000000000090000000000200000000016000000000110000000001e0000000000e000000000170000000000700000000021000000000230000000001e0000000002200000000017000000000100000000000c0000000001c000000000110000000000a000000000260000000001b000000000140000000001a0000000000d0000000000c00000000028000000000200000000000a0000000000e0000000000b000000000230000000002700000000022000000000230000000001a0000000000f00000000012000000000020000000000c000000000250000000001f0000000002600000000009000000000110000000000a000000000280000000001f0000000001c)])
  ]⟩

private def e_255 : A115257H3.CertEntry :=
  ⟨255, 47, 20, 26, 48, [
    (2, 0x1000000000014000000000008, 0x1b000000000001, [(2, 0x18, 0xc00000000001a)]),
    (2, 0x1000000000004000000000010, 0x2b000000000001, [(2, 0x4, 0x2000000000004)]),
    (4, 0x100000000000e000000000004000000000024000000000005, 0xb000000000004000000000021000000000001, [(2, 0x14000000000025000000000025, 0x1600000000001400000000000100000000001f)]),
    (4, 0x100000000002b00000000001600000000000d000000000003, 0x10000000000029000000000004000000000001, [(2, 0x17000000000021000000000018, 0xa00000000002e00000000001e000000000014)]),
    (8, 0x100000000002d00000000002200000000001a00000000000400000000002b00000000002400000000002500000000002a, 0x1e00000000000c00000000002700000000002d000000000022000000000011000000000002000000000001, [(2, 0x2c00000000002400000000002800000000001800000000001200000000002e00000000000e, 0x6000000000020000000000008000000000016000000000028000000000029000000000015000000000027)]),
    (12, 0x100000000001100000000000d00000000002300000000002900000000000c00000000002e000000000012000000000006000000000000000000000026000000000011000000000017, 0x1100000000002900000000001b00000000001500000000002300000000002d00000000002000000000000d00000000000600000000002900000000001e000000000001, [(2, 0x2400000000002300000000000300000000002b00000000002600000000001100000000000400000000002900000000001400000000001f000000000029, 0x2400000000001f00000000002800000000002500000000000b00000000000300000000000b00000000002d00000000000700000000000a000000000007000000000019), (3, 0x200000000001e00000000000d00000000001100000000002200000000001200000000001900000000002100000000001d000000000027000000000006, 0x2300000000000f00000000000a00000000001500000000002900000000001700000000000700000000000800000000001f000000000002000000000026000000000010)]),
    (94, 0x100000000002200000000002400000000002000000000001d00000000002100000000000900000000002800000000002000000000001400000000001100000000000900000000002700000000001000000000000f00000000000b00000000000c00000000001500000000000c00000000001c00000000000000000000002000000000002400000000001600000000002a00000000001300000000000c00000000001600000000000d00000000000400000000000800000000000e00000000002200000000001a00000000000100000000002d00000000001800000000001d00000000002800000000000b00000000000d00000000002500000000001600000000001300000000002e00000000002600000000001a00000000001a00000000002500000000000700000000002900000000002b00000000001f00000000001100000000001500000000000a00000000002e00000000000900000000000a00000000001100000000002b00000000000e00000000000d00000000000b00000000000700000000002b00000000001000000000000600000000000000000000000200000000002b00000000002300000000002c00000000000d00000000000d00000000000b00000000000800000000002200000000000700000000002400000000002e00000000001a00000000000c00000000002300000000002d00000000000400000000000000000000002d00000000000e00000000000400000000002500000000001f000000000016000000000011000000000020, 0x800000000000a00000000002d00000000000100000000002c00000000000900000000000d00000000002900000000000a00000000000100000000001900000000000a00000000000a00000000001300000000000200000000002700000000001100000000001f00000000001400000000000e00000000002800000000000700000000002c00000000001000000000002500000000001e00000000000100000000002c00000000001000000000001500000000000f00000000001e00000000000600000000000200000000001c00000000001400000000002200000000002800000000000800000000000700000000002300000000002c00000000001400000000001300000000001600000000000900000000002b00000000001c00000000002400000000001400000000001100000000001800000000001900000000000c00000000001200000000000b00000000000a00000000000f00000000002700000000000d00000000002000000000001b00000000002900000000001d00000000000500000000000000000000001900000000002700000000002900000000001100000000002100000000002800000000001e00000000001c00000000002c00000000001800000000000b00000000002800000000000900000000000a00000000001300000000002900000000002800000000001700000000002c00000000002200000000000e00000000002500000000000500000000001c00000000000700000000002700000000000d000000000001, [(2, 0x2100000000002700000000001700000000002200000000001600000000000b00000000001300000000000f00000000001a00000000000000000000000a00000000002b00000000002000000000002000000000000d00000000002d00000000002000000000000200000000000400000000000800000000001f00000000002400000000000e00000000000d00000000002d00000000002d00000000002000000000000600000000001a00000000002200000000002300000000001d00000000000e00000000002200000000000c00000000001c00000000000100000000001a00000000000200000000001f00000000000e00000000002c00000000002c00000000001400000000000a00000000001b00000000000c00000000002000000000002e00000000001100000000002900000000000400000000000400000000000c00000000000d00000000001800000000001f00000000001200000000002c00000000001100000000001a00000000000500000000002300000000000100000000001e00000000000900000000001700000000002900000000002700000000000000000000002900000000001000000000001f00000000002100000000002800000000002a00000000001800000000000e00000000001400000000001d00000000001700000000001100000000001e00000000001a00000000000200000000002700000000002900000000002000000000002800000000001900000000002000000000000e, 0x400000000002800000000001a00000000002e00000000002000000000002800000000000200000000001b00000000002d00000000000300000000002000000000001400000000002d00000000001300000000000900000000001800000000000400000000000b00000000000e00000000000000000000000c00000000001500000000001100000000000e00000000002d00000000001600000000002900000000002700000000000100000000001000000000001b00000000002400000000000300000000001800000000000f00000000000500000000000900000000001d00000000002b00000000000500000000001100000000000f00000000002200000000001600000000001900000000000200000000000000000000001000000000001700000000000e00000000001f00000000000600000000001e00000000000700000000002700000000002000000000002400000000001200000000001d00000000001700000000000000000000002600000000002c00000000001100000000000600000000000500000000002a00000000002c00000000002100000000000b00000000002600000000000600000000000200000000002600000000002c00000000001200000000000600000000001d00000000002c00000000000200000000001400000000002600000000002400000000001c00000000002000000000002100000000002200000000002900000000002700000000001e00000000002c00000000000b000000000005), (47, 0x400000000000600000000001b00000000000000000000000a00000000002700000000001100000000001f00000000002a00000000002a00000000000500000000000100000000000200000000001b00000000000300000000002b00000000001a00000000002000000000002500000000001600000000000600000000000b00000000000c00000000001100000000002500000000000f00000000002d00000000000700000000001000000000001a00000000002900000000000600000000002000000000000b00000000000900000000001d00000000000600000000002700000000002b00000000002600000000001600000000000800000000002300000000000800000000000b00000000001000000000002400000000000200000000001600000000002b00000000000300000000001800000000001a00000000002500000000001100000000000500000000000200000000000400000000000000000000000100000000000600000000001000000000001d00000000002e00000000001900000000000600000000000200000000001200000000002d00000000000900000000002900000000002600000000000b00000000002600000000000e00000000001a00000000000000000000002d00000000000e00000000000000000000000f00000000002b00000000001f00000000001800000000002300000000001000000000001700000000001100000000002b00000000002b00000000002200000000001f000000000016, 0x2600000000001200000000000b00000000001700000000000e00000000000100000000002000000000000400000000001800000000000800000000001100000000001300000000001b00000000001100000000001c00000000001c00000000000900000000002100000000001200000000002e00000000000c00000000001000000000000400000000001200000000001d00000000000c00000000002700000000000800000000000300000000001d00000000002600000000000400000000002100000000001200000000002d00000000001d00000000000c00000000001b00000000000500000000002300000000001b00000000002500000000001e00000000001a00000000002e00000000002400000000002e00000000001e00000000002d00000000002800000000001c00000000001e00000000002700000000000e00000000000100000000000600000000002100000000001000000000000100000000002d00000000002e00000000002c00000000002600000000001000000000002600000000002c00000000001600000000001200000000000c00000000000b00000000001700000000002100000000000100000000000d00000000001300000000000900000000001800000000000400000000000500000000001100000000000d00000000001d00000000002d00000000000600000000000500000000002a00000000001f00000000001100000000002100000000002400000000002e00000000001f000000000027000000000027)]),
    (129, 0x100000000000f00000000000c00000000000400000000002600000000000300000000000200000000000500000000000b00000000001200000000002800000000002100000000001e00000000001900000000000900000000001800000000001e00000000000400000000001c00000000001400000000002400000000000b00000000001100000000002c00000000000c00000000002800000000002700000000000b00000000000800000000002c00000000000d00000000001900000000002b00000000000e00000000001e00000000000800000000001800000000001f00000000000c00000000000400000000002600000000002100000000001400000000000800000000001900000000002500000000002b00000000002b00000000001500000000001500000000002500000000002000000000000600000000002800000000002900000000000000000000002400000000001c00000000000e00000000000000000000002500000000000e00000000000a00000000000300000000001400000000001900000000000d00000000002e00000000000600000000001300000000001800000000000c00000000000800000000001c00000000000d00000000000500000000001b00000000000000000000001400000000002a00000000001900000000002a00000000001900000000002300000000000800000000001c00000000001b00000000002c00000000000300000000002900000000002c00000000001d00000000001a00000000000100000000001700000000002c00000000002300000000002b00000000001500000000000400000000000600000000002e00000000000000000000002400000000002a00000000000a00000000000600000000001600000000001c00000000000200000000002a00000000000f00000000001800000000001200000000001900000000001000000000000800000000002d00000000001f00000000002300000000001500000000000c00000000001900000000000c00000000000f00000000002b000000000025000000000023000000000012000000000015, 0x2200000000002700000000001700000000000300000000001100000000000900000000001c00000000001800000000001300000000001900000000002200000000002000000000000900000000001f00000000002000000000001a00000000000800000000001d00000000001100000000001500000000002600000000000000000000001400000000000100000000001e00000000001600000000001c00000000002800000000001a00000000000100000000002600000000001400000000001900000000001900000000000000000000001700000000000600000000001e00000000001f00000000001900000000000800000000001a00000000001000000000000600000000001f00000000002b00000000001200000000001f00000000000800000000000600000000001000000000002a00000000001000000000002100000000001a00000000000300000000001b00000000001800000000000800000000000200000000002500000000001800000000001100000000000100000000002100000000000700000000002500000000002000000000000d00000000000500000000000f00000000001e00000000000b00000000002c00000000000c00000000002d00000000002a00000000002d00000000002400000000001f00000000002800000000002600000000002e00000000001800000000000c00000000000a00000000002700000000002b00000000000600000000001d00000000001a00000000000000000000002300000000001900000000002400000000001d00000000002300000000000100000000002500000000000d00000000002400000000000b00000000000c00000000000e00000000000c00000000001100000000000400000000000c00000000001b00000000002c00000000002800000000000c00000000002500000000000b00000000001a00000000002200000000001500000000001100000000001000000000000700000000000000000000000f00000000001100000000002600000000001c000000000024000000000019000000000020000000000001, [(3, 0x100000000002600000000002200000000001b00000000002d00000000001800000000001200000000001a00000000000f00000000000700000000000700000000000500000000002700000000000800000000001e00000000000400000000000e00000000002600000000000100000000000f00000000000500000000001400000000000200000000001900000000002600000000000100000000001300000000001d00000000000e00000000001300000000001700000000002200000000002600000000000300000000001a00000000001400000000000600000000000b00000000002400000000000700000000000d00000000002600000000001500000000000600000000002c00000000002c00000000001c00000000001000000000001800000000000b00000000002600000000000d00000000000100000000002e00000000001d00000000002d00000000000200000000001a00000000000500000000002d00000000001200000000002a00000000000000000000001100000000000c00000000000a00000000002d00000000002400000000001300000000000f00000000002800000000001900000000000a00000000000800000000002b00000000002000000000000200000000002800000000000900000000000700000000002600000000001a00000000001b00000000002d00000000001500000000002c00000000002c00000000002d00000000001700000000002900000000001600000000002500000000000c00000000000700000000001600000000000e00000000001d00000000001d00000000002900000000000b00000000001100000000001400000000001900000000001f00000000000500000000001500000000002300000000001800000000002900000000001800000000001200000000001c00000000000e00000000001400000000002c00000000001d00000000002a00000000001b00000000002200000000002200000000002b00000000001500000000002000000000000300000000001900000000002000000000001500000000001f, 0x100000000000600000000000200000000001e00000000002300000000000200000000002700000000000700000000000000000000001200000000002800000000000000000000002700000000001900000000002500000000001500000000001000000000000200000000002200000000002200000000000700000000002b00000000001100000000000500000000000d00000000002c00000000002b00000000002200000000000f00000000001e00000000000f00000000002600000000002800000000002400000000001600000000001e00000000002800000000001d00000000001f00000000001900000000002300000000000a00000000000600000000000500000000000700000000001600000000001500000000002b00000000002700000000002700000000001700000000001b00000000002c00000000002900000000000800000000002000000000001800000000002b00000000002900000000000b00000000002300000000000600000000000100000000001600000000000000000000000800000000001a00000000000e00000000000000000000000500000000002700000000001b00000000001600000000001900000000001600000000000500000000002c00000000000b00000000000900000000002600000000002600000000000400000000000000000000000000000000002a00000000000b00000000001500000000000900000000002a00000000002900000000002600000000000200000000002a00000000001900000000002600000000001100000000001c00000000002d00000000001100000000001800000000002000000000001700000000001100000000002100000000000900000000001400000000000f00000000002000000000000800000000001c00000000000b00000000001c00000000001200000000002a00000000001f00000000001700000000002600000000002c00000000000e00000000001e00000000002400000000000b00000000002800000000001b00000000002200000000002600000000000500000000001b00000000000f), (43, 0x1100000000002900000000002c00000000002a00000000001400000000000500000000002500000000002800000000001d00000000002400000000002d00000000002600000000002200000000000400000000000600000000002b00000000001d00000000000200000000001100000000001100000000000300000000001b00000000002800000000002a00000000001a00000000001a00000000000500000000000500000000001200000000001c00000000001700000000002700000000000900000000000700000000000c00000000000e00000000002100000000000400000000000c00000000002300000000000b00000000002800000000000600000000001d00000000000f00000000000d00000000002500000000000300000000000600000000001900000000000c00000000001c00000000000000000000002200000000000500000000002e00000000000800000000002c00000000001000000000000300000000002600000000001600000000002000000000000500000000001e00000000000900000000000800000000001e00000000002900000000002b00000000001200000000002600000000000600000000000b00000000000200000000000800000000002900000000001e00000000001f00000000001d00000000000800000000000a00000000002c00000000002200000000002300000000001a00000000000100000000001300000000002300000000002b00000000001e00000000002d00000000000700000000000a00000000001900000000000000000000000300000000002a00000000001e00000000001c00000000002e00000000000200000000000a00000000001e00000000002b00000000001c00000000002400000000001300000000001900000000000600000000000d00000000002000000000000600000000001f00000000001000000000002900000000000700000000001100000000001a00000000002b00000000002300000000001d00000000001f00000000002a00000000002200000000002300000000001e000000000029, 0x300000000000100000000002200000000002800000000002400000000002200000000000100000000002b00000000000b00000000001b00000000002600000000001800000000000c00000000002000000000002300000000001500000000002900000000000500000000000400000000001e00000000000600000000001b00000000002500000000001c00000000002100000000000f00000000001000000000000700000000000800000000002d00000000000700000000000000000000000100000000002d00000000001300000000001b00000000000a00000000002200000000002200000000002000000000002600000000001900000000000500000000001400000000000200000000000400000000001a00000000000900000000000a00000000000b00000000001000000000002b00000000001100000000000b00000000001100000000001600000000000000000000002700000000000c00000000002500000000000900000000002e00000000000e00000000000800000000001100000000002900000000002800000000002d00000000002c00000000002800000000000b00000000000300000000000300000000000c00000000001b00000000001400000000000600000000000900000000001d00000000001d00000000001d00000000001600000000002e00000000001200000000001b00000000002c00000000000d00000000002800000000001500000000002700000000001b00000000002700000000002e00000000000e00000000002e00000000000000000000000a00000000001900000000001400000000000000000000002000000000000d00000000002400000000002500000000001f00000000002e00000000001a00000000002d00000000002300000000000900000000000900000000000700000000001700000000001600000000001800000000001c00000000002000000000001300000000001e00000000002800000000001700000000000e00000000002600000000002c00000000002e00000000001700000000000200000000001a00000000001e)])
  ]⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_193 : A115257H3.checkEntry e_193 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_195 : A115257H3.checkEntry e_195 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_197 : A115257H3.checkEntry e_197 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_199 : A115257H3.checkEntry e_199 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_201 : A115257H3.checkEntry e_201 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_203 : A115257H3.checkEntry e_203 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_205 : A115257H3.checkEntry e_205 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_207 : A115257H3.checkEntry e_207 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_209 : A115257H3.checkEntry e_209 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_211 : A115257H3.checkEntry e_211 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_213 : A115257H3.checkEntry e_213 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_215 : A115257H3.checkEntry e_215 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_217 : A115257H3.checkEntry e_217 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_219 : A115257H3.checkEntry e_219 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_221 : A115257H3.checkEntry e_221 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_223 : A115257H3.checkEntry e_223 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_225 : A115257H3.checkEntry e_225 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_227 : A115257H3.checkEntry e_227 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_229 : A115257H3.checkEntry e_229 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_231 : A115257H3.checkEntry e_231 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_233 : A115257H3.checkEntry e_233 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_235 : A115257H3.checkEntry e_235 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_237 : A115257H3.checkEntry e_237 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_239 : A115257H3.checkEntry e_239 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_241 : A115257H3.checkEntry e_241 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_243 : A115257H3.checkEntry e_243 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_245 : A115257H3.checkEntry e_245 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_247 : A115257H3.checkEntry e_247 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_249 : A115257H3.checkEntry e_249 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_251 : A115257H3.checkEntry e_251 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_253 : A115257H3.checkEntry e_253 = true := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
private theorem ok_255 : A115257H3.checkEntry e_255 = true := rfl

private theorem check_ok : A115257H3.checkRange 193 255 [e_193, e_195, e_197, e_199, e_201, e_203, e_205, e_207, e_209, e_211, e_213, e_215, e_217, e_219, e_221, e_223, e_225, e_227, e_229, e_231, e_233, e_235, e_237, e_239, e_241, e_243, e_245, e_247, e_249, e_251, e_253, e_255] = true := by
  refine checkRange_cons_of rfl ok_193 ?_
  refine checkRange_cons_of rfl ok_195 ?_
  refine checkRange_cons_of rfl ok_197 ?_
  refine checkRange_cons_of rfl ok_199 ?_
  refine checkRange_cons_of rfl ok_201 ?_
  refine checkRange_cons_of rfl ok_203 ?_
  refine checkRange_cons_of rfl ok_205 ?_
  refine checkRange_cons_of rfl ok_207 ?_
  refine checkRange_cons_of rfl ok_209 ?_
  refine checkRange_cons_of rfl ok_211 ?_
  refine checkRange_cons_of rfl ok_213 ?_
  refine checkRange_cons_of rfl ok_215 ?_
  refine checkRange_cons_of rfl ok_217 ?_
  refine checkRange_cons_of rfl ok_219 ?_
  refine checkRange_cons_of rfl ok_221 ?_
  refine checkRange_cons_of rfl ok_223 ?_
  refine checkRange_cons_of rfl ok_225 ?_
  refine checkRange_cons_of rfl ok_227 ?_
  refine checkRange_cons_of rfl ok_229 ?_
  refine checkRange_cons_of rfl ok_231 ?_
  refine checkRange_cons_of rfl ok_233 ?_
  refine checkRange_cons_of rfl ok_235 ?_
  refine checkRange_cons_of rfl ok_237 ?_
  refine checkRange_cons_of rfl ok_239 ?_
  refine checkRange_cons_of rfl ok_241 ?_
  refine checkRange_cons_of rfl ok_243 ?_
  refine checkRange_cons_of rfl ok_245 ?_
  refine checkRange_cons_of rfl ok_247 ?_
  refine checkRange_cons_of rfl ok_249 ?_
  refine checkRange_cons_of rfl ok_251 ?_
  refine checkRange_cons_of rfl ok_253 ?_
  refine checkRange_cons_of rfl ok_255 ?_
  decide

open Polynomial Finset in
theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R2_H3_R1_H1_R1.H4 := by
  intro n d hodd hlo hhi hd hd3 hdle
  exact A115257H3.checkRange_sound [e_193, e_195, e_197, e_199, e_201, e_203, e_205, e_207, e_209, e_211, e_213, e_215, e_217, e_219, e_221, e_223, e_225, e_227, e_229, e_231, e_233, e_235, e_237, e_239, e_241, e_243, e_245, e_247, e_249, e_251, e_253, e_255] 193 255 (by decide) check_ok n d hodd hlo hhi hd hd3 hdle
