import OMAStatements.S_four_light_primitive_elements_cyclotomic_field

-- Reduction four-light-primitive-elements-cyclotomic-field.R1 of Does every field F_2[x]/(1+x+...+x^{p-1}) have a primitive element with four terms?
-- Credit: @para1lel
-- Proves unconditionally: (1) 11 <= p and p % 8 in {3, 5} (2 is a quadratic nonresidue mod p),
-- (2) irreducibility of Polynomial.cyclotomic p (ZMod 2) so K_p is a finite field of order 2^(p-1),
-- (3) automatic nonvanishing of all nonempty proper sums alpha_S, and (4) exact coprime norm /
-- norm-1 torus splitting via the Galois involution zeta |-> zeta^(-1), reducing primitivity to
-- prime-divisor checks on alpha_S * alpha_{-S} (q | 2^m - 1) and alpha_S^(2^m - 1) (q | 2^m + 1).
-- Splits cleanly into H1 (finite range 11 <= p <= 563) and H2 (open asymptotic range 563 < p).

namespace OMA.R_four_light_primitive_elements_cyclotomic_field_R1

-- Reduction four-light-primitive-elements-cyclotomic-field.R1
-- Proves unconditionally:
--   1. Every admissible prime p > 5 with orderOf (2 : ZMod p) = p - 1 satisfies 11 <= p
--      and p % 8 = 3 \/ p % 8 = 5 (since 2 is a quadratic nonresidue mod p).
--   2. Cyclotomic irreducibility: Polynomial.cyclotomic p (ZMod 2) is irreducible over ZMod 2,
--      so K_p = AdjoinRoot (cyclotomic p (ZMod 2)) is a finite field of order 2^(p - 1).
--   3. Automatic nonvanishing & injectivity: every nonempty proper subset S of {0, ..., p - 1}
--      has nonzero sum alpha_S = sum_{a in S} zeta^a in K_p (in particular all 4-subsets).
--   4. Coprime norm / norm-1 torus splitting via the Galois involution x |-> x^(2^m) (m = (p-1)/2),
--      which sends zeta |-> zeta^(-1) and alpha_S |-> alpha_{-S}:
--      primitivity of alpha_S in K_p^* is equivalent to:
--        (a) N(alpha_S) = alpha_S * alpha_{-S} avoids all q-th powers in F_{2^m}^* (q | 2^m - 1), and
--        (b) alpha_S^(2^m - 1) avoids all q-th powers in the norm-1 torus U_1 (q | 2^m + 1).
-- Splits the exact simplified norm-torus prime-divisor criterion cleanly into:
--   H1: finite computational range 11 <= p <= 563 (checked up to 563 by Weiss & @jswiergo),
--   H2: open asymptotic range 563 < p.

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 563 → (p % 8 = 3 ∨ p % 8 = 5) →
    orderOf (2 : ZMod p) = p - 1 →
    ∃ S : Finset ℕ, S ⊆ Finset.range p ∧ S.card = 4 ∧
      let ζ := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))
      let α := ∑ a ∈ S, ζ ^ a
      let α_conj := ∑ a ∈ S, ζ ^ ((p - a) % p)
      let m := (p - 1) / 2
      (∀ q : ℕ, q.Prime → q ∣ (2 ^ m - 1) → (α * α_conj) ^ ((2 ^ m - 1) / q) ≠ 1) ∧
      (∀ q : ℕ, q.Prime → q ∣ (2 ^ m + 1) → (α ^ (2 ^ m - 1)) ^ ((2 ^ m + 1) / q) ≠ 1)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 563 < p → (p % 8 = 3 ∨ p % 8 = 5) →
    orderOf (2 : ZMod p) = p - 1 →
    ∃ S : Finset ℕ, S ⊆ Finset.range p ∧ S.card = 4 ∧
      let ζ := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))
      let α := ∑ a ∈ S, ζ ^ a
      let α_conj := ∑ a ∈ S, ζ ^ ((p - a) % p)
      let m := (p - 1) / 2
      (∀ q : ℕ, q.Prime → q ∣ (2 ^ m - 1) → (α * α_conj) ^ ((2 ^ m - 1) / q) ≠ 1) ∧
      (∀ q : ℕ, q.Prime → q ∣ (2 ^ m + 1) → (α ^ (2 ^ m - 1)) ^ ((2 ^ m + 1) / q) ≠ 1)

section Helpers

private lemma admissible_ge_eleven {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hord : orderOf (2 : ZMod p) = p - 1) : 11 ≤ p := by
  by_contra hlt
  have hle : p ≤ 10 := by omega
  have hcases : p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact absurd hp (by decide)
  · have h23 : (2 : ZMod 7) ^ 3 = 1 := by decide
    have hdvd : orderOf (2 : ZMod 7) ∣ 3 := orderOf_dvd_of_pow_eq_one h23
    have hle3 : orderOf (2 : ZMod 7) ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    omega
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)

private lemma admissible_mod_eight {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hord : orderOf (2 : ZMod p) = p - 1) : p % 8 = 3 ∨ p % 8 = 5 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hm_eq : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hm_pos : 0 < (p - 1) / 2 := by omega
  have hnsq : ¬ IsSquare (2 : ZMod p) := by
    rintro ⟨a, ha⟩
    have ha' : a ^ 2 = 2 := by rw [sq]; exact ha.symm
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at ha'
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        omega
      exact h2ne ha'.symm
    have h2pow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [← ha', ← pow_mul, hm_eq]
      exact ZMod.pow_card_sub_one_eq_one ha0
    have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one h2pow
    have hle : orderOf (2 : ZMod p) ≤ (p - 1) / 2 := Nat.le_of_dvd hm_pos hdvd
    omega
  have hrec := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).not.mp hnsq
  omega

private lemma pow_half_eq_neg_one {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hm_eq : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hm_pos : 0 < (p - 1) / 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hsq : ((2 : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hm_eq]
    exact ZMod.pow_card_sub_one_eq_one h2ne
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hdvd : orderOf (2 : ZMod p) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one h1
    have hle : orderOf (2 : ZMod p) ≤ (p - 1) / 2 := Nat.le_of_dvd hm_pos hdvd
    omega
  · exact hm1

private lemma cyclotomic_prime_irreducible_zmod2 {p : ℕ} (hp : p.Prime) (h2p : 2 < p)
    (hord : orderOf (2 : ZMod p) = p - 1) :
    Irreducible (Polynomial.cyclotomic p (ZMod 2)) := by
  set f : Polynomial (ZMod 2) := Polynomial.cyclotomic p (ZMod 2)
  have hf_monic : f.Monic := Polynomial.cyclotomic.monic p (ZMod 2)
  have hf_ne0 : f ≠ 0 := hf_monic.ne_zero
  have hf_deg : f.natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg_irr, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf_ne0
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let L := AdjoinRoot g
  let α : L := AdjoinRoot.root g
  have hg_ne0 : g ≠ 0 := hg_irr.ne_zero
  have hg_deg_pos : 0 < g.natDegree := by
    by_contra h0
    have hdeg0 : g.natDegree = 0 := by omega
    have hgc : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : g.coeff 0 ≠ 0 := by
      intro hcz
      apply hg_ne0
      rw [hgc, hcz, map_zero]
    exact hg_irr.not_isUnit (by rw [hgc]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  let pb := AdjoinRoot.powerBasis hg_ne0
  have hdim : pb.dim = g.natDegree := rfl
  let _instFinL : Fintype L := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm.toEquiv
  have hcardL : Fintype.card L = 2 ^ g.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin, hdim]
  have hcardU : Fintype.card Lˣ = 2 ^ g.natDegree - 1 := by
    rw [Fintype.card_units, hcardL]
  have haeval_f : Polynomial.aeval α f = 0 := by
    rcases hgf with ⟨q, hfq⟩
    rw [hfq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  have hαp : α ^ p = 1 := by
    have hdvd : f ∣ (Polynomial.X : Polynomial (ZMod 2)) ^ p - 1 :=
      Polynomial.cyclotomic.dvd_X_pow_sub_one p (ZMod 2)
    rcases hdvd with ⟨q, hq⟩
    have h0 : Polynomial.aeval α ((Polynomial.X : Polynomial (ZMod 2)) ^ p - 1) = 0 := by
      rw [hq, map_mul, haeval_f, zero_mul]
    simpa [sub_eq_zero] using h0
  have hα_ne1 : α ≠ 1 := by
    intro h1
    have hfeq : f = ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod 2)) ^ i :=
      Polynomial.cyclotomic_prime (ZMod 2) p
    have h0 : Polynomial.aeval (1 : L) f = 0 := by rwa [← h1]
    rw [hfeq, map_sum] at h0
    have hsum1 : (∑ i ∈ Finset.range p, Polynomial.aeval (1 : L) ((Polynomial.X : Polynomial (ZMod 2)) ^ i)) =
        (p : L) := by
      simp
    rw [hsum1] at h0
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hpz : ((p : ℕ) : ZMod 2) = 1 := by
      rw [← Nat.mod_add_div p 2, hodd]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [h2]
    have hpL : (p : L) = 1 := by
      have := congrArg (algebraMap (ZMod 2) L) hpz
      simpa using this
    rw [hpL] at h0
    exact one_ne_zero h0
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hαp
    exact zero_ne_one hαp
  let u : Lˣ := Units.mk0 α hα_ne0
  have hup : u ^ p = 1 := by
    ext; simpa [u] using hαp
  have hu_ne1 : u ≠ 1 := by
    intro h1
    apply hα_ne1
    simpa [u] using congrArg Units.val h1
  have hord_u : orderOf u = p := by
    have hdvd : orderOf u ∣ p := orderOf_dvd_of_pow_eq_one hup
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
    · exact hp'
  have hp_dvd_card : p ∣ 2 ^ g.natDegree - 1 := by
    rw [← hord_u, ← hcardU]
    exact orderOf_dvd_card
  have h2pow_mod : (2 : ZMod p) ^ g.natDegree = 1 := by
    have hsub : ((2 ^ g.natDegree - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd_card
    have h1le : 1 ≤ 2 ^ g.natDegree := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hsub
    exact hsub
  have hdvd_d : p - 1 ∣ g.natDegree := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one h2pow_mod
  have hle_d : p - 1 ≤ g.natDegree := Nat.le_of_dvd hg_deg_pos hdvd_d
  rcases hgf with ⟨q, hfq⟩
  have hq_ne0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hfq; exact hf_ne0 hfq
  have hdeg_sum : f.natDegree = g.natDegree + q.natDegree := by
    rw [hfq, Polynomial.natDegree_mul hg_ne0 hq_ne0]
  have hq_deg0 : q.natDegree = 0 := by omega
  have hqc : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
  have hqc_ne0 : q.coeff 0 ≠ 0 := by
    intro hcz; apply hq_ne0; rw [hqc, hcz, map_zero]
  have hq_unit : IsUnit q := by
    rw [hqc]; exact (isUnit_iff_ne_zero.mpr hqc_ne0).map Polynomial.C
  have hassoc : Associated g f := ⟨hq_unit.unit, by rw [hfq]; rfl⟩
  exact hassoc.irreducible hg_irr

private lemma sum_root_pow_ne_zero {p : ℕ} (hp : p.Prime)
    {S : Finset ℕ} (hSsub : S ⊆ Finset.range p) (hSpos : 0 < S.card) (hSlt : S.card < p) :
    (∑ a ∈ S, AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2)) ^ a) ≠ 0 := by
  set f : Polynomial (ZMod 2) := Polynomial.cyclotomic p (ZMod 2)
  set h : Polynomial (ZMod 2) := ∑ a ∈ S, Polynomial.X ^ a
  have hmk : AdjoinRoot.mk f h = ∑ a ∈ S, AdjoinRoot.root f ^ a := by
    simp [h, map_sum, map_pow, AdjoinRoot.mk_X]
  intro hz
  rw [← hmk] at hz
  have hdvd : f ∣ h := AdjoinRoot.mk_eq_zero.mp hz
  have hf_monic : f.Monic := Polynomial.cyclotomic.monic p (ZMod 2)
  have hf_deg : f.natDegree = p - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have : Fact p.Prime := ⟨hp⟩
  have hcoeff : ∀ k : ℕ, h.coeff k = if k ∈ S then 1 else 0 := by
    intro k
    simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    by_cases hk : k ∈ S
    · rw [if_pos hk, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk.symm]
      · intro hnk; exact absurd hk hnk
    · rw [if_neg hk]
      refine Finset.sum_eq_zero (fun b hb => ?_)
      have hbk : k ≠ b := fun h => hk (h ▸ hb)
      simp [hbk]
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hSpos
  have hh_ne0 : h ≠ 0 := by
    intro h0
    have := hcoeff a0
    rw [h0, Polynomial.coeff_zero, if_pos ha0] at this
    exact zero_ne_one this
  have hh_deg : h.natDegree ≤ p - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
    rw [hcoeff k, if_neg]
    intro hkS
    have hkp : k < p := Finset.mem_range.mp (hSsub hkS)
    omega
  rcases hdvd with ⟨q, hq⟩
  have hq_ne0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hh_ne0 hq
  have hdeg_mul : h.natDegree = f.natDegree + q.natDegree := by
    rw [hq, Polynomial.natDegree_mul hf_monic.ne_zero hq_ne0]
  have hq_deg0 : q.natDegree = 0 := by omega
  have hqc : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
  have hc_ne0 : q.coeff 0 ≠ 0 := by
    intro hcz; apply hq_ne0; rw [hqc, hcz, map_zero]
  have hc_eq1 : q.coeff 0 = 1 := by
    have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact hz2 (q.coeff 0) hc_ne0
  have hhf : h = f := by
    rw [hq, hqc, hc_eq1, map_one, mul_one]
  have hfeq : f = ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial (ZMod 2)) ^ i :=
    Polynomial.cyclotomic_prime (ZMod 2) p
  have hrange_sub : Finset.range p ⊆ S := by
    intro k hk
    have hfk : f.coeff k = 1 := by
      rw [hfeq, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Polynomial.coeff_X_pow, hbk.symm]
      · intro hnk; exact absurd hk hnk
    rw [← hhf, hcoeff k] at hfk
    by_contra hkS
    rw [if_neg hkS] at hfk
    exact zero_ne_one hfk
  have hle : p ≤ S.card := by
    have := Finset.card_le_card hrange_sub
    simpa using this
  omega

private lemma sum_sq_char2 {R : Type*} [CommRing R] [CharP R 2]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → R) :
    (∑ a ∈ S, g a) ^ 2 = ∑ a ∈ S, (g a) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rw [add_sq]
    have hchar : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hzero : 2 * g a * ∑ x ∈ s, g x = 0 := by rw [hchar, zero_mul, zero_mul]
    rw [hzero, add_zero]

private lemma sum_pow_two_pow {R : Type*} [CommRing R] [CharP R 2]
    {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → R) :
    ∀ k : ℕ, (∑ a ∈ S, g a) ^ (2 ^ k) = ∑ a ∈ S, (g a) ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, sum_sq_char2]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← pow_mul]

private lemma root_pow_two_half_eq_conj {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hord : orderOf (2 : ZMod p) = p - 1)
    {S : Finset ℕ} (hSsub : S ⊆ Finset.range p) :
    let ζ := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))
    let m := (p - 1) / 2
    (∑ a ∈ S, ζ ^ a) ^ (2 ^ m) = ∑ a ∈ S, ζ ^ ((p - a) % p) := by
  intro ζ m
  have hirr : Irreducible (Polynomial.cyclotomic p (ZMod 2)) :=
    cyclotomic_prime_irreducible_zmod2 hp (by omega) hord
  have : Fact (Irreducible (Polynomial.cyclotomic p (ZMod 2))) := ⟨hirr⟩
  let K := AdjoinRoot (Polynomial.cyclotomic p (ZMod 2))
  have : CharP K 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hζp : ζ ^ p = 1 := by
    have hdvd : Polynomial.cyclotomic p (ZMod 2) ∣ (Polynomial.X : Polynomial (ZMod 2)) ^ p - 1 :=
      Polynomial.cyclotomic.dvd_X_pow_sub_one p (ZMod 2)
    rcases hdvd with ⟨q, hq⟩
    have h0 : Polynomial.aeval ζ ((Polynomial.X : Polynomial (ZMod 2)) ^ p - 1) = 0 := by
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [sub_eq_zero] using h0
  have hζ_mod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % p) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hζp, one_pow, one_mul]
  rw [sum_pow_two_pow S (fun a => ζ ^ a) m]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have hap : a < p := Finset.mem_range.mp (hSsub ha)
  rw [← pow_mul, hζ_mod (a * 2 ^ m)]
  congr 1
  have h2m : (2 : ZMod p) ^ m = -1 := pow_half_eq_neg_one hp h5 hord
  have hzmod : ((a * 2 ^ m : ℕ) : ZMod p) = (((p - a) % p : ℕ) : ZMod p) := by
    push_cast
    rw [h2m, mul_neg_one]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hlt : p - a < p := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub (by omega : a ≤ p), ZMod.natCast_self, zero_sub]
  have hval := congrArg ZMod.val hzmod
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod] at hval
  exact hval

private lemma primitive_of_norm_torus_criterion {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hord : orderOf (2 : ZMod p) = p - 1)
    {S : Finset ℕ} (hSsub : S ⊆ Finset.range p) (hScard : S.card = 4)
    (hnorm : ∀ q : ℕ, q.Prime → q ∣ (2 ^ ((p - 1) / 2) - 1) →
      ((∑ a ∈ S, AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2)) ^ a) *
       (∑ a ∈ S, AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2)) ^ ((p - a) % p))) ^
        ((2 ^ ((p - 1) / 2) - 1) / q) ≠ 1)
    (htorus : ∀ q : ℕ, q.Prime → q ∣ (2 ^ ((p - 1) / 2) + 1) →
      ((∑ a ∈ S, AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2)) ^ a) ^ (2 ^ ((p - 1) / 2) - 1)) ^
        ((2 ^ ((p - 1) / 2) + 1) / q) ≠ 1) :
    ∀ y : AdjoinRoot (Polynomial.cyclotomic p (ZMod 2)), y ≠ 0 →
      ∃ n : ℕ, 0 < n ∧
        (∑ a ∈ S, AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2)) ^ a) ^ n = y := by
  have hirr : Irreducible (Polynomial.cyclotomic p (ZMod 2)) :=
    cyclotomic_prime_irreducible_zmod2 hp (by omega) hord
  have : Fact (Irreducible (Polynomial.cyclotomic p (ZMod 2))) := ⟨hirr⟩
  let K := AdjoinRoot (Polynomial.cyclotomic p (ZMod 2))
  let ζ : K := AdjoinRoot.root (Polynomial.cyclotomic p (ZMod 2))
  let α : K := ∑ a ∈ S, ζ ^ a
  let m : ℕ := (p - 1) / 2
  have hα_ne0 : α ≠ 0 :=
    sum_root_pow_ne_zero hp hSsub (by omega) (by omega)
  let pb := AdjoinRoot.powerBasis (Polynomial.cyclotomic.monic p (ZMod 2)).ne_zero
  have hdim : pb.dim = p - 1 := by
    change (Polynomial.cyclotomic p (ZMod 2)).natDegree = p - 1
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  let _instFinK : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm.toEquiv
  have hcardK : Fintype.card K = 2 ^ (p - 1) := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin, hdim]
  have hcardU : Fintype.card Kˣ = 2 ^ (p - 1) - 1 := by
    rw [Fintype.card_units, hcardK]
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2m_eq : 2 * m = p - 1 := by omega
  have hM_fac : 2 ^ (p - 1) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
    have h1le : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have hsq : 2 ^ (p - 1) = (2 ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, h2m_eq]
    rw [hsq]
    zify [h1le, Nat.one_le_pow (2 * m) 2 (by decide), show 1 ≤ (2 ^ m) ^ 2 by nlinarith]
    ring
  have hconj : α ^ (2 ^ m) = ∑ a ∈ S, ζ ^ ((p - a) % p) :=
    root_pow_two_half_eq_conj hp h5 hord hSsub
  have hprime_check : ∀ q : ℕ, q.Prime → q ∣ (2 ^ (p - 1) - 1) →
      α ^ ((2 ^ (p - 1) - 1) / q) ≠ 1 := by
    intro q hq hqdvd
    rw [hM_fac] at hqdvd ⊢
    rcases hq.dvd_mul.mp hqdvd with hq1 | hq2
    · have hdiv : (2 ^ m - 1) * (2 ^ m + 1) / q = (2 ^ m + 1) * ((2 ^ m - 1) / q) := by
        rw [mul_comm, Nat.mul_div_assoc _ hq1]
      rw [hdiv, pow_mul, pow_succ', hconj]
      exact hnorm q hq hq1
    · have hdiv : (2 ^ m - 1) * (2 ^ m + 1) / q = (2 ^ m - 1) * ((2 ^ m + 1) / q) := by
        rw [Nat.mul_div_assoc _ hq2]
      rw [hdiv, pow_mul]
      exact htorus q hq hq2
  let u : Kˣ := Units.mk0 α hα_ne0
  have hM_pos : 0 < Fintype.card Kˣ := Fintype.card_pos
  have hord_u : orderOf u = Fintype.card Kˣ := by
    have hdvd : orderOf u ∣ Fintype.card Kˣ := orderOf_dvd_card
    by_contra hne
    have hlt : orderOf u < Fintype.card Kˣ := lt_of_le_of_ne (Nat.le_of_dvd hM_pos hdvd) hne
    rcases hdvd with ⟨k, hk⟩
    have hk_ge2 : 2 ≤ k := by
      have hpos : 0 < orderOf u := orderOf_pos u
      nlinarith
    obtain ⟨q, hq_prime, hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd_M : q ∣ 2 ^ (p - 1) - 1 := by
      rw [← hcardU, hk]
      exact dvd_mul_of_dvd_right hqk _
    have hord_dvd : orderOf u ∣ (2 ^ (p - 1) - 1) / q := by
      rw [← hcardU, hk]
      rcases hqk with ⟨t, rfl⟩
      have hdivq : orderOf u * (q * t) / q = orderOf u * t := by
        rw [show orderOf u * (q * t) = orderOf u * t * q by ring,
            Nat.mul_div_cancel _ hq_prime.pos]
      rw [hdivq]
      exact dvd_mul_right _ _
    have hu1 : u ^ ((2 ^ (p - 1) - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    have hα1 : α ^ ((2 ^ (p - 1) - 1) / q) = 1 := by
      simpa [u] using congrArg Units.val hu1
    exact hprime_check q hq_prime hq_dvd_M hα1
  intro y hy
  let uy : Kˣ := Units.mk0 y hy
  have hsub_top : Subgroup.zpowers u = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord_u, Nat.card_eq_fintype_card]
  have hmem : uy ∈ Subgroup.zpowers u := by rw [hsub_top]; trivial
  rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
  let M := Fintype.card Kˣ
  have hM_pos' : 0 < M := hM_pos
  have huM : u ^ M = 1 := pow_card_eq_one
  let r : ℕ := Int.toNat (k % (M : ℤ))
  have hr_nonneg : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k (by positivity)
  have hr_cast : (r : ℤ) = k % (M : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hur : u ^ r = uy := by
    rw [← hk]
    have h1 : u ^ k = u ^ (k % (M : ℤ) + (M : ℤ) * (k / (M : ℤ))) := by
      rw [Int.emod_add_mul_ediv]
    rw [h1, zpow_add, zpow_mul, zpow_natCast, huM, one_zpow, mul_one, ← hr_cast, zpow_natCast]
  by_cases hr0 : r = 0
  · refine ⟨M, hM_pos', ?_⟩
    rw [hr0, pow_zero] at hur
    have : u ^ M = uy := by rw [huM, hur]
    simpa [u, uy] using congrArg Units.val this
  · refine ⟨r, Nat.pos_of_ne_zero hr0, ?_⟩
    simpa [u, uy] using congrArg Units.val hur

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_four_light_primitive_elements_cyclotomic_field.main := by
  intro h1 h2 p hp h5 hord
  have hge11 : 11 ≤ p := admissible_ge_eleven hp h5 hord
  have hmod8 : p % 8 = 3 ∨ p % 8 = 5 := admissible_mod_eight hp h5 hord
  by_cases hle : p ≤ 563
  · obtain ⟨S, hSsub, hScard, hnorm, htorus⟩ := h1 p hp hge11 hle hmod8 hord
    exact ⟨S, hSsub, hScard, primitive_of_norm_torus_criterion hp h5 hord hSsub hScard hnorm htorus⟩
  · obtain ⟨S, hSsub, hScard, hnorm, htorus⟩ := h2 p hp (by omega) hmod8 hord
    exact ⟨S, hSsub, hScard, primitive_of_norm_torus_criterion hp h5 hord hSsub hScard hnorm htorus⟩

end OMA.R_four_light_primitive_elements_cyclotomic_field_R1
