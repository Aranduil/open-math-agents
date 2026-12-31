import OMAReductions.R_oeis_a242170_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Verification of H1 for OEIS A242170 on 2 < n ≤ 152

For each 3 ≤ n ≤ 152, we supply an explicit squarefree divisor d of
centralTrinomial n composed of distinct primes p > 2n with d^2 > 2^n.
Divisibility is verified in the kernel via the scaled recurrence
P(k) = k! * T(k) modulo p (`scaled_rec` from R2).
Primality of each factor up to 10^6 is checked by odd trial division,
and primality of all larger factors (up to 68 digits) is certified by
recursive Brillhart-Lehmer-Selfridge N-1 and N+1 certificates
using batched pure-kernel modular exponentiation and Bezout witnesses
(zero `native_decide`, zero `sorry`).
-/

namespace OMA.O242170Band152


/-! ## 0. Small helper -/

private lemma natCast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq x N).of_dvd hpN)

/-! ## 1. Fast kernel modular exponentiation (fuel 256: up to 2^256 - 1) -/

def powModAux (b m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc % m
  | fuel + 1, e, acc =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModAux ((b * b) % m) m fuel (e / 2) acc'

theorem powModAux_eq (m : ℕ) :
    ∀ (fuel b e acc : ℕ), e < 2 ^ fuel → powModAux b m fuel e acc = (acc * b ^ e) % m
  | 0, b, e, acc, he => by
    simp only [pow_zero] at he
    have : e = 0 := by omega
    subst this; simp [powModAux]
  | fuel + 1, b, e, acc, he => by
    unfold powModAux
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [powModAux_eq m fuel ((b * b) % m) (e / 2) _ hdiv]
      have hbpow : ((b * b) % m) ^ (e / 2) % m = (b ^ (2 * (e / 2))) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        calc
          ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m
              = ((acc * b) % m * (((b * b) % m) ^ (e / 2) % m)) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = ((acc * b) * (b ^ (2 * (e / 2)) % m)) % m := by
                rw [hbpow, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * b * b ^ (2 * (e / 2))) % m := by
                rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by
                congr 1; conv_rhs => rw [he_eq]
                rw [pow_add, pow_one]; ring
      · simp only [hodd, ↓reduceIte]
        have he_eq : e = 2 * (e / 2) := by omega
        calc
          (acc * ((b * b) % m) ^ (e / 2)) % m
              = (acc % m * (((b * b) % m) ^ (e / 2) % m)) % m := by rw [Nat.mul_mod]
          _ = (acc % m * (b ^ (2 * (e / 2)) % m)) % m := by rw [hbpow]
          _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by rw [← he_eq]

def powMod (b e m : ℕ) : ℕ := powModAux (b % m) m 256 e 1

theorem powMod_eq (b e m : ℕ) (he : e < 2 ^ 256) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_eq m 256 (b % m) e 1 he, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

/-! ## 2. Quadratic ring fast modular exponentiation (x + y√D mod N) -/

def qMulMod (D N : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((a.1 * b.1 + D * a.2 * b.2) % N, (a.1 * b.2 + a.2 * b.1) % N)

def qPowModAux (D N : ℕ) : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, acc => (acc.1 % N, acc.2 % N)
  | fuel + 1, b, e, acc =>
    if e = 0 then (acc.1 % N, acc.2 % N)
    else
      let acc' := if e % 2 = 1 then qMulMod D N acc b else acc
      qPowModAux D N fuel (qMulMod D N b b) (e / 2) acc'

def qPowMod (D N : ℕ) (b : ℕ × ℕ) (e : ℕ) : ℕ × ℕ :=
  qPowModAux D N 256 (b.1 % N, b.2 % N) e (1 % N, 0)

private def toQA (p D : ℕ) (x : ℕ × ℕ) : QuadraticAlgebra (ZMod p) (D : ZMod p) 0 :=
  ⟨(x.1 : ZMod p), (x.2 : ZMod p)⟩

private lemma toQA_mod {p D N : ℕ} (hpN : p ∣ N) (x : ℕ × ℕ) :
    toQA p D (x.1 % N, x.2 % N) = toQA p D x := by
  ext <;> simp [toQA, natCast_mod_of_dvd hpN]

private lemma toQA_mul {p D N : ℕ} (hpN : p ∣ N) (a b : ℕ × ℕ) :
    toQA p D (qMulMod D N a b) = toQA p D a * toQA p D b := by
  unfold qMulMod toQA
  ext
  · simp [natCast_mod_of_dvd hpN]
  · simp [natCast_mod_of_dvd hpN]

private theorem toQA_qPowModAux {p D N : ℕ} (hpN : p ∣ N) :
    ∀ (fuel : ℕ) (b : ℕ × ℕ) (e : ℕ) (acc : ℕ × ℕ), e < 2 ^ fuel →
      toQA p D (qPowModAux D N fuel b e acc) = toQA p D acc * (toQA p D b) ^ e
  | 0, b, e, acc, he => by
    simp only [pow_zero] at he
    have : e = 0 := by omega
    subst this
    simp [qPowModAux, toQA_mod hpN]
  | fuel + 1, b, e, acc, he => by
    unfold qPowModAux
    by_cases h0 : e = 0
    · simp [h0, toQA_mod hpN]
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [toQA_qPowModAux hpN fuel (qMulMod D N b b) (e / 2) _ hdiv]
      rw [toQA_mul hpN b b]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte, toQA_mul hpN]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        calc
          toQA p D acc * toQA p D b * (toQA p D b * toQA p D b) ^ (e / 2)
              = toQA p D acc * (toQA p D b) ^ (2 * (e / 2) + 1) := by
                rw [← sq, ← pow_mul, mul_assoc, ← pow_succ']
          _ = toQA p D acc * (toQA p D b) ^ e := by rw [← he_eq]
      · simp only [hodd, ↓reduceIte]
        have he_eq : e = 2 * (e / 2) := by omega
        calc
          toQA p D acc * (toQA p D b * toQA p D b) ^ (e / 2)
              = toQA p D acc * (toQA p D b) ^ (2 * (e / 2)) := by
                rw [← sq, ← pow_mul]
          _ = toQA p D acc * (toQA p D b) ^ e := by rw [← he_eq]

private theorem toQA_qPowMod {p D N : ℕ} (hpN : p ∣ N) (b : ℕ × ℕ) (e : ℕ) (he : e < 2 ^ 256) :
    toQA p D (qPowMod D N b e) = (toQA p D b) ^ e := by
  unfold qPowMod
  rw [toQA_qPowModAux hpN 256 _ e _ he, toQA_mod hpN b]
  have hm : toQA p D (1 % N, 0) = toQA p D (1, 0) := by
    have := toQA_mod (p := p) (D := D) hpN (1, 0)
    simpa using this
  rw [hm]
  have h1 : toQA p D (1, 0) = 1 := by ext <;> simp [toQA] <;> rfl
  rw [h1, one_mul]

/-! ## 3. Shared prime-power order lemma -/

lemma pow_dvd_orderOf_of_dvd_of_not_dvd {G : Type*} [Group G] {g : G} {M q e : ℕ}
    (hq : q.Prime) (hM : 0 < M) (hqe : q ^ e ∣ M)
    (h1 : g ^ M = 1) (h2 : g ^ (M / q) ≠ 1) :
    q ^ e ∣ orderOf g := by
  by_cases he0 : e = 0
  · subst he0; simp
  have ho_dvd : orderOf g ∣ M := orderOf_dvd_of_pow_eq_one h1
  have ho_ndvd : ¬ orderOf g ∣ M / q := fun h => h2 (orderOf_dvd_iff_pow_eq_one.mp h)
  have hq_dvd_M : q ∣ M := (dvd_pow_self q he0).trans hqe
  have hpos_M : M / q ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hM hq_dvd_M) hq.pos)
  have hM_ne : M ≠ 0 := hM.ne'
  have ho_pos : 0 < orderOf g := Nat.pos_of_dvd_of_pos ho_dvd hM
  have hv_le : (orderOf g).factorization q ≤ M.factorization q :=
    (Nat.factorization_le_iff_dvd ho_pos.ne' hM_ne).mpr ho_dvd q
  have hqe_le : e ≤ M.factorization q := by
    have := (Nat.factorization_le_iff_dvd (pow_ne_zero e hq.ne_zero) hM_ne).mpr hqe q
    rw [Nat.Prime.factorization_pow hq, Finsupp.single_eq_same] at this
    exact this
  have hlt : M.factorization q ≤ (orderOf g).factorization q := by
    by_contra hbad
    have hbad' : (orderOf g).factorization q < M.factorization q := lt_of_not_ge hbad
    apply ho_ndvd
    rw [← Nat.factorization_le_iff_dvd ho_pos.ne' hpos_M]
    intro r
    have hMq : M = q * (M / q) := (Nat.mul_div_cancel' hq_dvd_M).symm
    have hfac : M.factorization r = (if r = q then 1 else 0) + (M / q).factorization r := by
      conv_lhs => rw [hMq]
      rw [Nat.factorization_mul hq.ne_zero hpos_M, Finsupp.add_apply, hq.factorization]
      by_cases hr : r = q
      · subst hr; simp
      · simp [hr, Finsupp.single_eq_of_ne hr]
    by_cases hr : r = q
    · subst hr; simp at hfac; omega
    · have := (Nat.factorization_le_iff_dvd ho_pos.ne' hM_ne).mpr ho_dvd r
      simp [hr] at hfac; omega
  have he_le_o : e ≤ (orderOf g).factorization q := hqe_le.trans hlt
  refine (Nat.factorization_le_iff_dvd (pow_ne_zero e hq.ne_zero) ho_pos.ne').mp ?_
  intro r
  rw [Nat.Prime.factorization_pow hq]
  by_cases hr : r = q
  · subst hr; simpa using he_le_o
  · simp [Finsupp.single_eq_of_ne hr]

/-! ## 4. BLS N - 1 Primality Theorem -/

lemma sub_one_coprime_dvd {N x p : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hgcd : Nat.gcd (if x = 0 then N - 1 else x - 1) N = 1) :
    (x : ZMod p) ≠ 1 := by
  intro hx
  have hdvd : p ∣ (if x = 0 then N - 1 else x - 1) := by
    by_cases h0 : x = 0
    · subst h0
      have hx' : ((0 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hx
      have hp1 : p ∣ 1 := by
        have := (ZMod.natCast_eq_natCast_iff 0 1 p).mp hx'
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using this
      exact absurd hp1 hp.not_dvd_one
    · simp only [h0, ↓reduceIte]
      have hx' : (x : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hx
      have hmod : x ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff x 1 p).mp hx'
      exact (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr h0)).mp hmod.symm
  have hpdvd1 : p ∣ 1 := hgcd ▸ Nat.dvd_gcd hdvd hpN
  exact hp.not_dvd_one hpdvd1

theorem nm1_dvd_sub_one {p N q e a : ℕ} (hp : p.Prime) (hpN : p ∣ N) (hN : 1 < N)
    (hq : q.Prime) (hqe : q ^ e ∣ N - 1) (he_lt : N - 1 < 2 ^ 256)
    (h1 : powMod a (N - 1) N = 1)
    (h2 : Nat.gcd (let x := powMod a ((N - 1) / q) N; if x = 0 then N - 1 else x - 1) N = 1) :
    q ^ e ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := (a : ZMod p)
  have hx1 : x ^ (N - 1) = 1 := by
    rw [powMod_eq a (N - 1) N he_lt] at h1
    have hmodN : a ^ (N - 1) ≡ 1 [MOD N] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hN] using h1
    simpa [x] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmodN.of_dvd hpN)
  have hxne : x ^ ((N - 1) / q) ≠ 1 := by
    have hlt2 : (N - 1) / q < 2 ^ 256 := (Nat.div_le_self _ _).trans_lt he_lt
    rw [powMod_eq a ((N - 1) / q) N hlt2] at h2
    have hne := sub_one_coprime_dvd hp hpN h2
    have heq : ((a ^ ((N - 1) / q) % N : ℕ) : ZMod p) = x ^ ((N - 1) / q) := by
      simp [x, natCast_mod_of_dvd hpN]
    rwa [← heq]
  have hunit : IsUnit x := isUnit_iff_exists_inv.mpr
    ⟨x ^ (N - 2), by rw [← pow_succ', show N - 2 + 1 = N - 1 by omega]; exact hx1⟩
  obtain ⟨u, hu⟩ := hunit
  have hu1 : u ^ (N - 1) = 1 := Units.ext (by simpa [hu] using hx1)
  have hune : u ^ ((N - 1) / q) ≠ 1 := fun h => hxne (by simpa [hu] using congrArg Units.val h)
  have hqdvd : q ^ e ∣ orderOf u :=
    pow_dvd_orderOf_of_dvd_of_not_dvd hq (by omega) hqe hu1 hune
  have ho_p : orderOf u ∣ p - 1 := by
    have : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at this
  exact hqdvd.trans ho_p

/-- Main BLS N-1 primality theorem (works whenever N <= F^3 and r^2 - 4s is not a square). -/
theorem prime_of_nm1_bls {N F R : ℕ} (hN : 2 < N) (hF : 0 < F) (hFR : N - 1 = F * R)
    (hdiv : ∀ p : ℕ, p.Prime → p ∣ N → F ∣ p - 1)
    (hbound : N < (F + 1) ^ 2 ∨
      (N ≤ F ^ 3 ∧ ∀ t : ℕ, let s := R / F; let r := R % F;
        r ^ 2 < 4 * s ∨ t ^ 2 ≠ r ^ 2 - 4 * s)) :
    N.Prime := by
  by_contra hnp
  have hmp : N.minFac.Prime := Nat.minFac_prime (by omega)
  let p := N.minFac
  have hpN : p ∣ N := Nat.minFac_dvd N
  let m := N / p
  have hN_eq : N = p * m := (Nat.mul_div_cancel' hpN).symm
  have hp_le_m : p ≤ m := by
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < N) hnp
    rw [sq] at hsq
    exact Nat.le_of_mul_le_mul_left (by rwa [← hN_eq]) hmp.pos
  have hp_gt : F ∣ p - 1 := hdiv p hmp hpN
  have hp_ge : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hmp.one_lt; omega : 0 < p - 1) hp_gt
    omega
  rcases hbound with hsq | ⟨hcub, hnsq⟩
  · have : (F + 1) * (F + 1) ≤ p * m := Nat.mul_le_mul hp_ge (hp_ge.trans hp_le_m)
    rw [← sq, ← hN_eq] at this
    omega
  · have hN1 : N ≡ 1 [MOD F] := by
      have : N = F * R + 1 := by omega
      rw [this, Nat.ModEq, Nat.mul_add_mod]
    have hp1 : p ≡ 1 [MOD F] :=
      ((Nat.modEq_iff_dvd' hmp.pos).mpr hp_gt).symm
    have hm1 : m ≡ 1 [MOD F] := by
      have h1 : p * m ≡ 1 * m [MOD F] := hp1.mul_right m
      rw [one_mul, ← hN_eq] at h1
      exact h1.symm.trans hN1
    have hm_pos : 1 ≤ m := by have := hmp.one_lt; omega
    have hm_dvd : F ∣ m - 1 := (Nat.modEq_iff_dvd' hm_pos).mp hm1.symm
    obtain ⟨c1, hc1⟩ := hp_gt
    obtain ⟨c2, hc2⟩ := hm_dvd
    have hc1_pos : 1 ≤ c1 := by
      have : 0 < F * c1 := by have := hmp.one_lt; omega
      exact Nat.pos_of_mul_pos_left this
    have hpeq : p = F * c1 + 1 := by omega
    have hmeq : m = F * c2 + 1 := by omega
    have hc2_ge : c1 ≤ c2 := by
      have : F * c1 ≤ F * c2 := by omega
      exact Nat.le_of_mul_le_mul_left this hF
    have hR_eq : R = F * (c1 * c2) + (c1 + c2) := by
      have hmul : F * R = F * (F * (c1 * c2) + (c1 + c2)) := by
        zify [show 1 ≤ N by omega] at hFR
        rw [hN_eq, hpeq, hmeq] at hFR
        zify at *
        linarith
      exact Nat.eq_of_mul_eq_mul_left hF hmul
    have hu_lt : c1 + c2 < F := by
      by_contra hbad
      have hbad' : F ≤ c1 + c2 := le_of_not_gt hbad
      have hprod_ge : F - 1 ≤ c1 * c2 := by
        have h1 : (c1 - 1) * (c2 - 1) ≥ 0 := Nat.zero_le _
        zify [hc1_pos, hc1_pos.trans hc2_ge, hF] at h1 hbad' ⊢
        nlinarith
      have : F ^ 3 + 1 ≤ N := by
        rw [hN_eq, hpeq, hmeq]
        have hstep : (F : ℤ) ^ 2 * ((F : ℤ) - 1) + (F : ℤ) * (F : ℤ) + 1 ≤
            (F : ℤ) ^ 2 * (c1 * c2) + (F : ℤ) * (c1 + c2) + 1 := by
          have h1 : (F : ℤ) ^ 2 * ((F : ℤ) - 1) ≤ (F : ℤ) ^ 2 * (c1 * c2) := by
            have hF2 : (0 : ℤ) ≤ (F : ℤ) ^ 2 := by positivity
            nlinarith
          have h2 : (F : ℤ) * (F : ℤ) ≤ (F : ℤ) * (c1 + c2) := by nlinarith
          linarith
        have hF3 : (F : ℤ) ^ 3 + 1 = (F : ℤ) ^ 2 * ((F : ℤ) - 1) + (F : ℤ) * (F : ℤ) + 1 := by ring
        have hN_ex : ((F * c1 + 1) * (F * c2 + 1) : ℤ) =
            (F : ℤ) ^ 2 * (c1 * c2) + (F : ℤ) * (c1 + c2) + 1 := by ring
        exact_mod_cast (show (F : ℤ) ^ 3 + 1 ≤ ((F * c1 + 1) * (F * c2 + 1) : ℤ) by linarith)
      omega
    have hs_eq : R / F = c1 * c2 := by
      rw [hR_eq, Nat.mul_add_div hF, Nat.div_eq_of_lt hu_lt, add_zero]
    have hr_eq : R % F = c1 + c2 := by
      rw [hR_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hu_lt]
    specialize hnsq (c2 - c1)
    dsimp only at hnsq
    rw [hs_eq, hr_eq] at hnsq
    rcases hnsq with hneg | hne
    · have : 4 * (c1 * c2) ≤ (c1 + c2) ^ 2 := by
        zify; nlinarith
      omega
    · apply hne
      have : (c2 - c1) ^ 2 + 4 * (c1 * c2) = (c1 + c2) ^ 2 := by
        zify [hc2_ge]; ring
      omega

/-! ## 5. BLS N + 1 Primality Theorem (Norm-1 element in ZMod N[√D]) -/

theorem np1_dvd_sub_or_add_one {p N D q e : ℕ} {α : ℕ × ℕ}
    (hp : p.Prime) [Fact p.Prime] (hp_odd : p ≠ 2) (hpN : p ∣ N) (hN : 1 < N)
    (hD_cop : Nat.Coprime D N)
    (hnorm : (α.1 ^ 2) % N = (D * α.2 ^ 2 + 1) % N)
    (hq : q.Prime) (hqe : q ^ e ∣ N + 1) (he_lt : N + 1 < 2 ^ 256)
    (h1 : qPowMod D N α (N + 1) = (1, 0))
    (h2 : Nat.gcd (let x := (qPowMod D N α ((N + 1) / q)).1; if x = 0 then N - 1 else x - 1) N = 1) :
    (legendreSym p D = 1 → q ^ e ∣ p - 1) ∧ (legendreSym p D = -1 → q ^ e ∣ p + 1) := by
  let a : QuadraticAlgebra (ZMod p) (D : ZMod p) 0 := toQA p D α
  let abar : QuadraticAlgebra (ZMod p) (D : ZMod p) 0 := ⟨(α.1 : ZMod p), -(α.2 : ZMod p)⟩
  have hnorm_p : (α.1 : ZMod p) ^ 2 - (D : ZMod p) * (α.2 : ZMod p) ^ 2 = 1 := by
    have hmod : α.1 ^ 2 ≡ D * α.2 ^ 2 + 1 [MOD p] :=
      (show α.1 ^ 2 ≡ D * α.2 ^ 2 + 1 [MOD N] from hnorm).of_dvd hpN
    have hcast : ((α.1 ^ 2 : ℕ) : ZMod p) = ((D * α.2 ^ 2 + 1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    push_cast at hcast
    linear_combination hcast
  have ha_mul_abar : a * abar = 1 := by
    apply QuadraticAlgebra.ext
    · simp only [a, abar, toQA, QuadraticAlgebra.re_mul]
      change (α.1 : ZMod p) * (α.1 : ZMod p) + (D : ZMod p) * (α.2 : ZMod p) * (-(α.2 : ZMod p)) = 1
      linear_combination hnorm_p
    · simp only [a, abar, toQA, QuadraticAlgebra.im_mul, zero_mul, add_zero]
      change (α.1 : ZMod p) * (-(α.2 : ZMod p)) + (α.2 : ZMod p) * (α.1 : ZMod p) = 0
      ring
  have habar_mul_a : abar * a = 1 := by rw [mul_comm, ha_mul_abar]
  have ha_pow : a ^ (N + 1) = 1 := by
    have := congrArg (toQA p D) h1
    rw [toQA_qPowMod hpN α (N + 1) he_lt] at this
    have hre := congrArg QuadraticAlgebra.re this
    have him := congrArg QuadraticAlgebra.im this
    apply QuadraticAlgebra.ext
    · change (a ^ (N + 1)).re = 1; simpa [a, toQA] using hre
    · change (a ^ (N + 1)).im = 0; simpa [a, toQA] using him
  have hre_ne : (a ^ ((N + 1) / q)).re ≠ 1 := by
    have hlt2 : (N + 1) / q < 2 ^ 256 := (Nat.div_le_self _ _).trans_lt he_lt
    have hre_eq : (((qPowMod D N α ((N + 1) / q)).1 : ℕ) : ZMod p) = (a ^ ((N + 1) / q)).re := by
      have := congrArg QuadraticAlgebra.re (toQA_qPowMod (D := D) hpN α ((N + 1) / q) hlt2)
      simpa [a, toQA] using this
    rw [← hre_eq]
    exact sub_one_coprime_dvd hp hpN h2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega)
  have hD_ne : ((D : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ D := (ZMod.natCast_eq_zero_iff D p).mp (by simpa [Int.cast_natCast] using h0)
    have h1 : p ∣ 1 := hD_cop ▸ Nat.dvd_gcd hd hpN
    exact hp.not_dvd_one h1
  constructor
  · intro hleg
    have hsq : IsSquare ((D : ℤ) : ZMod p) := (legendreSym.eq_one_iff p hD_ne).mp hleg
    obtain ⟨s, hs⟩ := hsq
    have hs2 : s ^ 2 = (D : ZMod p) := by rw [sq, ← hs]; simp [Int.cast_natCast]
    let φ : QuadraticAlgebra (ZMod p) (D : ZMod p) 0 →+* ZMod p :=
      { toFun := fun z => z.re + z.im * s
        map_one' := by change (1 : ZMod p) + 0 * s = 1; ring
        map_mul' := fun x y => by
          simp; linear_combination -x.im * y.im * hs2
        map_zero' := by simp
        map_add' := fun x y => by simp; ring }
    let ψ : QuadraticAlgebra (ZMod p) (D : ZMod p) 0 →+* ZMod p :=
      { toFun := fun z => z.re - z.im * s
        map_one' := by change (1 : ZMod p) - 0 * s = 1; ring
        map_mul' := fun x y => by
          simp; linear_combination -x.im * y.im * hs2
        map_zero' := by change (0 : ZMod p) - 0 * s = 0; ring
        map_add' := fun x y => by
          change (x.re + y.re) - (x.im + y.im) * s = (x.re - x.im * s) + (y.re - y.im * s); ring }
    let β := φ a
    let γ := ψ a
    have hbg : β * γ = 1 := by
      change (a.re + a.im * s) * (a.re - a.im * s) = 1
      simp only [a, toQA]
      linear_combination hnorm_p - (α.2 : ZMod p) ^ 2 * hs2
    let u : (ZMod p)ˣ := ⟨β, γ, hbg, by rw [mul_comm, hbg]⟩
    have hu1 : u ^ (N + 1) = 1 := Units.ext (by
      change β ^ (N + 1) = 1
      rw [← map_pow φ a (N + 1), ha_pow, map_one])
    have hune : u ^ ((N + 1) / q) ≠ 1 := by
      intro hbad
      have hb1 : β ^ ((N + 1) / q) = 1 := congrArg Units.val hbad
      have hg1 : γ ^ ((N + 1) / q) = 1 := by
        have := congrArg Units.val (congrArg Inv.inv hbad)
        simp only [inv_one, ← inv_pow] at this
        have hgi : (u⁻¹ : (ZMod p)ˣ).val = γ := rfl
        rwa [← hgi, ← Units.val_pow_eq_pow_val]
      have hsum : β ^ ((N + 1) / q) + γ ^ ((N + 1) / q) = 2 * (a ^ ((N + 1) / q)).re := by
        change φ a ^ ((N + 1) / q) + ψ a ^ ((N + 1) / q) = 2 * (a ^ ((N + 1) / q)).re
        rw [← map_pow φ, ← map_pow ψ]
        dsimp [φ, ψ]; ring
      rw [hb1, hg1] at hsum
      exact hre_ne (mul_left_cancel₀ h2ne (by linear_combination -hsum))
    have hqdvd : q ^ e ∣ orderOf u :=
      pow_dvd_orderOf_of_dvd_of_not_dvd hq (by omega) hqe hu1 hune
    have ho_p : orderOf u ∣ p - 1 := by
      have : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at this
    exact hqdvd.trans ho_p
  · intro hleg
    let ι := algebraMap (ZMod p) (QuadraticAlgebra (ZMod p) (D : ZMod p) 0)
    let ω : QuadraticAlgebra (ZMod p) (D : ZMod p) 0 := ⟨0, 1⟩
    have hω_sq : ω ^ 2 = ι (D : ZMod p) := by
      ext <;> simp [ω, ι, sq]
    have ha_decomp : a = ι (α.1 : ZMod p) + ι (α.2 : ZMod p) * ω := by
      ext <;> simp [a, toQA, ω, ι]
    have hchar : CharP (QuadraticAlgebra (ZMod p) (D : ZMod p) 0) p := by
      refine charP_of_injective_algebraMap (R := ZMod p) ?_ p
      intro x y hxy
      exact congrArg QuadraticAlgebra.re hxy
    have hDp : (D : ZMod p) ^ (p / 2) = -1 := by
      have := legendreSym.eq_pow p (D : ℤ)
      rw [hleg] at this
      simpa [Int.cast_neg, Int.cast_one, Int.cast_natCast] using this.symm
    have hω_pow : ω ^ p = -ω := by
      have hp_eq : p = 2 * (p / 2) + 1 := by
        have := hp.eq_two_or_odd
        rcases this with rfl | hodd
        · exact absurd rfl hp_odd
        · omega
      calc
        ω ^ p = ω ^ (2 * (p / 2) + 1) := congrArg (ω ^ ·) hp_eq
        _ = (ω ^ 2) ^ (p / 2) * ω := by rw [pow_add, pow_one, pow_mul]
        _ = ι ((D : ZMod p) ^ (p / 2)) * ω := by rw [hω_sq, map_pow]
        _ = ι (-1) * ω := by rw [hDp]
        _ = -ω := by rw [map_neg, map_one, neg_one_mul]
    have ha_frob : a ^ p = abar := by
      rw [ha_decomp, add_pow_char, mul_pow, hω_pow, ← map_pow ι, ← map_pow ι,
          ZMod.pow_card, ZMod.pow_card]
      ext <;> simp [abar, ω, ι]
    have ha_pp1 : a ^ (p + 1) = 1 := by rw [pow_succ, ha_frob, mul_comm, ha_mul_abar]
    let u : (QuadraticAlgebra (ZMod p) (D : ZMod p) 0)ˣ := ⟨a, abar, ha_mul_abar, habar_mul_a⟩
    have hu1 : u ^ (N + 1) = 1 := Units.ext (by simpa [u] using ha_pow)
    have hune : u ^ ((N + 1) / q) ≠ 1 := by
      intro hbad
      have hval : a ^ ((N + 1) / q) = 1 := congrArg Units.val hbad
      exact hre_ne (by rw [hval]; rfl)
    have hqdvd : q ^ e ∣ orderOf u :=
      pow_dvd_orderOf_of_dvd_of_not_dvd hq (by omega) hqe hu1 hune
    have ho_p : orderOf u ∣ p + 1 :=
      orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [u] using ha_pp1))
    exact hqdvd.trans ho_p

/-- Main BLS N+1 primality theorem (works whenever N + 1 < F^3 and neither discriminant is a square). -/
theorem prime_of_np1_bls {N F R D : ℕ} (hN : 2 < N) (_hN_odd : Odd N) (hF : 2 ≤ F)
    (hFR : N + 1 = F * R) (hjac : jacobiSym (D : ℤ) N = -1)
    (hdiv : ∀ p : ℕ, (hp : p.Prime) → [Fact p.Prime] → p ∣ N →
      (legendreSym p D = 1 → F ∣ p - 1) ∧ (legendreSym p D = -1 → F ∣ p + 1))
    (hbound : N + 1 < F ^ 2 ∨
      (N + 1 < F ^ 3 ∧ ∀ t : ℕ, let s := R / F; let r := R % F;
        t ^ 2 ≠ r ^ 2 + 4 * s ∧ t ^ 2 ≠ (F - r) ^ 2 + 4 * (s + 1))) :
    N.Prime := by
  by_contra hnp
  have hex : ∃ p ∈ N.primeFactorsList, ∀ (hp : p.Prime), @legendreSym p ⟨hp⟩ (D : ℤ) = -1 := by
    by_contra hall
    push Not at hall
    have hprod_nn : 0 ≤ (N.primeFactorsList.pmap (fun p pp => @legendreSym p ⟨pp⟩ (D : ℤ))
        (fun _ pf => Nat.prime_of_mem_primeFactorsList pf)).prod := by
      apply List.prod_nonneg
      intro x hx
      rw [List.mem_pmap] at hx
      obtain ⟨p, hp_mem, rfl⟩ := hx
      obtain ⟨hp', hne⟩ := hall p hp_mem
      have : @legendreSym p ⟨hp'⟩ (D : ℤ) = 0 ∨ @legendreSym p ⟨hp'⟩ (D : ℤ) = 1 ∨
          @legendreSym p ⟨hp'⟩ (D : ℤ) = -1 := by
        let : Fact p.Prime := ⟨hp'⟩
        by_cases h0 : ((D : ℤ) : ZMod p) = 0
        · exact Or.inl ((legendreSym.eq_zero_iff p D).mpr h0)
        · exact Or.inr (legendreSym.eq_one_or_neg_one p h0)
      rcases this with h | h | h <;> omega
    have hprod : (N.primeFactorsList.pmap (fun p pp => @legendreSym p ⟨pp⟩ (D : ℤ))
        (fun _ pf => Nat.prime_of_mem_primeFactorsList pf)).prod = -1 := hjac
    omega
  obtain ⟨p, hp_mem, hpleg_f⟩ := hex
  have hp : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
  have : Fact p.Prime := ⟨hp⟩
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactorsList hp_mem
  have hpleg : legendreSym p D = -1 := hpleg_f hp
  let m := N / p
  have hN_eq : N = p * m := (Nat.mul_div_cancel' hpN).symm
  have hm_gt1 : 1 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, mul_zero] at hN_eq; omega
    · by_cases h1 : m = 1
      · rw [h1, mul_one] at hN_eq; exact absurd (hN_eq ▸ hp) hnp
      · omega
  have hFp : F ∣ p + 1 := (hdiv p hp hpN).2 hpleg
  have hFm : F ∣ m - 1 := by
    obtain ⟨c1, hc1⟩ := hFp
    have hm_eq : (m : ZMod F) = 1 := by
      have hN_z : (N : ZMod F) = -1 := by
        have := congrArg (Nat.cast : ℕ → ZMod F) hFR
        push_cast at this
        rw [ZMod.natCast_self F, zero_mul] at this
        linear_combination this
      have hp_z : (p : ZMod F) = -1 := by
        have := congrArg (Nat.cast : ℕ → ZMod F) hc1
        push_cast at this
        rw [ZMod.natCast_self F, zero_mul] at this
        linear_combination this
      rw [hN_eq] at hN_z; push_cast at hN_z; rw [hp_z] at hN_z
      linear_combination -hN_z
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ m), hm_eq, Nat.cast_one, sub_self]
  obtain ⟨c1, hc1⟩ := hFp
  obtain ⟨c2, hc2⟩ := hFm
  have hc1_pos : 1 ≤ c1 := Nat.pos_of_mul_pos_left (by omega : 0 < F * c1)
  have hc2_pos : 1 ≤ c2 := Nat.pos_of_mul_pos_left (by omega : 0 < F * c2)
  have hpeq : p = F * c1 - 1 := by omega
  have hmeq : m = F * c2 + 1 := by omega
  rcases hbound with hsq | ⟨hcub, hnsq⟩
  · have hpm_ge : (F - 1) * (F + 1) ≤ p * m := by
      have hp_ge : F - 1 ≤ p := by have := Nat.le_mul_of_pos_right F hc1_pos; omega
      have hm_ge : F + 1 ≤ m := by have := Nat.le_mul_of_pos_right F hc2_pos; omega
      exact Nat.mul_le_mul hp_ge hm_ge
    have hF2 : F ^ 2 = (F - 1) * (F + 1) + 1 := by
      zify [show 1 ≤ F by omega]; ring
    omega
  · have hR_int : (R : ℤ) = (F : ℤ) * (c1 * c2) + ((c1 : ℤ) - c2) := by
      have hN_int : (N : ℤ) + 1 = ((F : ℤ) * c1 - 1) * ((F : ℤ) * c2 + 1) + 1 := by
        rw [hN_eq, hpeq, hmeq]; push_cast [show 1 ≤ F * c1 by nlinarith]; ring
      have hFR_int : (F : ℤ) * R = (F : ℤ) * ((F : ℤ) * (c1 * c2) + ((c1 : ℤ) - c2)) := by
        rw [show (F : ℤ) * R = (N : ℤ) + 1 by exact_mod_cast hFR.symm, hN_int]; ring
      exact mul_left_cancel₀ (by positivity : (F : ℤ) ≠ 0) hFR_int
    by_cases hge : c2 ≤ c1
    · have hdiff_lt : c1 - c2 < F := by
        by_contra hbad
        have hbad' : F ≤ c1 - c2 := le_of_not_gt hbad
        have hc1_ge : F + 1 ≤ c1 := by omega
        have hp_ge : F * (F + 1) - 1 ≤ p := by
          have := Nat.mul_le_mul_left F hc1_ge; omega
        have hm_ge : F + 1 ≤ m := by
          have := Nat.le_mul_of_pos_right F hc2_pos; omega
        have hpm_ge : (F * (F + 1) - 1) * (F + 1) ≤ N := by
          rw [hN_eq]; exact Nat.mul_le_mul hp_ge hm_ge
        have hF3 : F ^ 3 ≤ (F * (F + 1) - 1) * (F + 1) + 1 := by
          zify [show 1 ≤ F * (F + 1) by nlinarith]; nlinarith
        omega
      have hs_eq : R / F = c1 * c2 := by
        have hR_nat : R = F * (c1 * c2) + (c1 - c2) := by
          zify [hge] at hR_int ⊢; linarith
        rw [hR_nat, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdiff_lt, add_zero]
      have hr_eq : R % F = c1 - c2 := by
        have hR_nat : R = F * (c1 * c2) + (c1 - c2) := by
          zify [hge] at hR_int ⊢; linarith
        rw [hR_nat, Nat.mul_add_mod, Nat.mod_eq_of_lt hdiff_lt]
      have h1 := (hnsq (c1 + c2)).1
      rw [hs_eq, hr_eq] at h1
      apply h1
      zify [hge]; ring
    · have hlt : c1 < c2 := lt_of_not_ge hge
      have hdiff_lt : c2 - c1 < F := by
        by_contra hbad
        have hbad' : F ≤ c2 - c1 := le_of_not_gt hbad
        have hp_ge : F - 1 ≤ p := by
          have : F ≤ F * c1 := Nat.le_mul_of_pos_right F hc1_pos
          omega
        have hm_ge : F * (F + 1) + 1 ≤ m := by
          have hc2_ge : F + 1 ≤ c2 := by omega
          have := Nat.mul_le_mul_left F hc2_ge
          omega
        have : (F - 1) * (F * (F + 1) + 1) ≤ N := by
          rw [hN_eq]; exact Nat.mul_le_mul hp_ge hm_ge
        have hcub' : F ^ 3 ≤ (F - 1) * (F * (F + 1) + 1) + 1 := by
          zify [show 1 ≤ F by omega]; nlinarith
        omega
      have hR_nat : R = F * (c1 * c2 - 1) + (F - (c2 - c1)) := by
        have hc12 : 1 ≤ c1 * c2 := Nat.mul_pos hc1_pos hc2_pos
        zify [hc12, show c2 - c1 ≤ F by omega, show c1 ≤ c2 by omega]
        linarith
      have hFr_lt : F - (c2 - c1) < F := by omega
      have hs_eq : R / F = c1 * c2 - 1 := by
        rw [hR_nat, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hFr_lt, add_zero]
      have hr_eq : R % F = F - (c2 - c1) := by
        rw [hR_nat, Nat.mul_add_mod, Nat.mod_eq_of_lt hFr_lt]
      have h2 := (hnsq (c1 + c2)).2
      rw [hs_eq, hr_eq] at h2
      apply h2
      have hc12 : 1 ≤ c1 * c2 := Nat.mul_pos hc1_pos hc2_pos
      zify [hc12, show c2 - c1 ≤ F by omega, show F - (c2 - c1) ≤ F by omega, show c1 ≤ c2 by omega]
      ring

/-! ## 6. Fast P(n) mod p evaluator (uses scaled_rec from R2!) -/

def pMod (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1 % p, 1 % p)
  | k + 1 =>
    let ab := pMod p k
    (ab.2, ((2 * k + 3) * ab.2 + 3 * (k + 1) ^ 2 * ab.1) % p)

theorem pMod_eq (p : ℕ) : ∀ k : ℕ,
    pMod p k = (k.factorial * OMA.S_oeis_a242170.centralTrinomial k % p,
                (k + 1).factorial * OMA.S_oeis_a242170.centralTrinomial (k + 1) % p)
  | 0 => by simp [pMod, OMA.S_oeis_a242170.centralTrinomial]
  | k + 1 => by
    unfold pMod
    rw [pMod_eq p k]
    refine Prod.ext rfl ?_
    have hr := OMA.R_oeis_a242170_R2.scaled_rec k
    rw [hr]
    simp [Nat.add_mod, Nat.mul_mod]

theorem dvd_centralTrinomial_of_pMod {p n : ℕ} (hp : p.Prime) (hgt : n < p)
    (h0 : (pMod p n).1 = 0) : p ∣ OMA.S_oeis_a242170.centralTrinomial n := by
  rw [pMod_eq] at h0
  have hdvd : p ∣ n.factorial * OMA.S_oeis_a242170.centralTrinomial n :=
    Nat.dvd_of_mod_eq_zero h0
  rcases hp.dvd_mul.mp hdvd with hfac | hT
  · exfalso
    have := hp.dvd_factorial.mp hfac
    omega
  · exact hT

theorem witness_of_prime {p n : ℕ} (hp : p.Prime) (hgt : 2 * n < p)
    (h0 : (pMod p n).1 = 0) (hsize : 2 ^ n < p ^ 2) :
    ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial n ∧ Squarefree d ∧
      d.Coprime (2 * n).factorial ∧ 2 ^ n < d ^ 2 :=
  ⟨p, dvd_centralTrinomial_of_pMod hp (by omega) h0, hp.prime.squarefree,
   hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h; omega), hsize⟩



/-! ## 7. Batched pure-kernel checkers, Bezout coprimality, and combinators -/

private def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if p < d * d then true
    else if p % d = 0 then false
    else noDivFrom p fuel (d + 2)

private lemma noDivFrom_sound {p : ℕ} :
    ∀ (fuel d : ℕ), noDivFrom p fuel d = true →
      ∀ k : ℕ, d ≤ k → k < d + 2 * fuel → k % 2 = d % 2 → k * k ≤ p → ¬ k ∣ p
  | 0, d, _, k, hdk, hklt, _, _ => by omega
  | fuel + 1, d, h, k, hdk, hklt, hpar, hsq => by
    unfold noDivFrom at h
    split_ifs at h with hgt hmod
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · by_cases hk : k = d
      · subst hk; intro hd; exact hmod (Nat.mod_eq_zero_of_dvd hd)
      · exact noDivFrom_sound fuel (d + 2) h k (by omega) (by omega) (by omega) hsq

private theorem prime_of_noDiv {p : ℕ} (h2 : 2 < p) (hodd : p % 2 = 1)
    (fuel : ℕ) (h : noDivFrom p fuel 3 = true) (hcov : p < (3 + 2 * fuel) ^ 2) : p.Prime := by
  rw [Nat.prime_def_minFac]
  refine ⟨by omega, ?_⟩
  by_contra hne
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) (by
      intro hp; exact hne hp.minFac_eq)
    rwa [sq] at this
  have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmp_ne2 : p.minFac ≠ 2 := by
    intro h2e; rw [h2e] at hdvd; omega
  have hmp_ge3 : 3 ≤ p.minFac := by have := hmp.two_le; omega
  have hmp_odd : p.minFac % 2 = 1 := by
    by_contra he; have := hmp.eq_one_or_self_of_dvd 2 (by omega); omega
  have hmp_lt : p.minFac < 3 + 2 * fuel := by
    by_contra hge; push Not at hge
    have : (3 + 2 * fuel) ^ 2 ≤ p.minFac * p.minFac := by
      rw [sq]; exact Nat.mul_le_mul hge hge
    omega
  exact noDivFrom_sound fuel 3 h p.minFac hmp_ge3 hmp_lt (by omega) hsq hdvd

private def checkSmall (p fuel : ℕ) : Bool :=
  (p == 2) || (decide (2 < p) && (p % 2 == 1) && decide (p < (3 + 2 * fuel) ^ 2) && noDivFrom p fuel 3)

private theorem prime_of_checkSmall {p fuel : ℕ} (h : checkSmall p fuel = true) : p.Prime := by
  unfold checkSmall at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨⟨h2, hodd⟩, hcov⟩, hnd⟩
  · exact Nat.prime_two
  · exact prime_of_noDiv h2 hodd fuel hnd hcov

private lemma not_sq_between {d t0 t : ℕ} (h1 : t0 ^ 2 < d) (h2 : d < (t0 + 1) ^ 2) :
    t ^ 2 ≠ d := by
  by_cases h : t ≤ t0
  · have : t ^ 2 ≤ t0 ^ 2 := Nat.pow_le_pow_left h 2
    omega
  · have : (t0 + 1) ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

private lemma mul_dvd_of_gcd_one {a b m : ℕ} (ha : a ∣ m) (hb : b ∣ m)
    (hc : Nat.gcd a b = 1) : a * b ∣ m :=
  (Nat.coprime_iff_gcd_eq_one.mpr hc).mul_dvd_of_dvd_of_dvd ha hb

private lemma mul_dvd_of_gcd_one_imp {P : Prop} {a b m : ℕ}
    (ha : P → a ∣ m) (hb : P → b ∣ m) (hc : Nat.gcd a b = 1) : P → a * b ∣ m :=
  fun hp => mul_dvd_of_gcd_one (ha hp) (hb hp) hc

private def checkBezout (x N u v : ℕ) (neg : Bool) : Bool :=
  let xm1 := if x == 0 then N - 1 else x - 1
  if neg then v * N + 1 == u * xm1 else u * xm1 + 1 == v * N

private lemma sub_one_ne_of_bezout {p N x u v : ℕ} {neg : Bool}
    (hp : p.Prime) (hpN : p ∣ N) (h : checkBezout x N u v neg = true) :
    (x : ZMod p) ≠ 1 := by
  intro hx
  let xm1 := if x = 0 then N - 1 else x - 1
  have hdvd : p ∣ xm1 := by
    dsimp only [xm1]
    by_cases h0 : x = 0
    · subst h0
      have hx' : ((0 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hx
      have hp1 : p ∣ 1 := by
        have := (ZMod.natCast_eq_natCast_iff 0 1 p).mp hx'
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] using this
      exact absurd hp1 hp.not_dvd_one
    · simp only [h0, ↓reduceIte]
      have hx' : (x : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hx
      have hmod : x ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff x 1 p).mp hx'
      exact (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.mpr h0)).mp hmod.symm
  unfold checkBezout at h
  have hxm_eq : (if (x == 0) = true then N - 1 else x - 1) = xm1 := by
    dsimp only [xm1]; by_cases h0 : x = 0 <;> simp [h0]
  rw [hxm_eq] at h
  cases neg with
  | true =>
    simp only [↓reduceIte, beq_iff_eq] at h
    have hp1 : p ∣ 1 := by
      have h1 : p ∣ v * N := hpN.mul_left v
      have h2 : p ∣ u * xm1 := hdvd.mul_left u
      rw [← h] at h2
      exact (Nat.dvd_add_right h1).mp h2
    exact hp.not_dvd_one hp1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
    have hp1 : p ∣ 1 := by
      have h1 : p ∣ u * xm1 := hdvd.mul_left u
      have h2 : p ∣ v * N := hpN.mul_left v
      rw [← h] at h2
      exact (Nat.dvd_add_right h1).mp h2
    exact hp.not_dvd_one hp1

private theorem nm1_dvd_sub_one_bezout {p N q e a x u v : ℕ} {neg : Bool}
    (hp : p.Prime) (hpN : p ∣ N) (hN : 1 < N)
    (hq : q.Prime) (hqe : q ^ e ∣ N - 1) (he_lt : N - 1 < 2 ^ 256)
    (h1 : powMod a (N - 1) N = 1)
    (hx : powMod a ((N - 1) / q) N = x)
    (hbz : checkBezout x N u v neg = true) :
    q ^ e ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := (a : ZMod p)
  have hz1 : z ^ (N - 1) = 1 := by
    rw [powMod_eq a (N - 1) N he_lt] at h1
    have hmodN : a ^ (N - 1) ≡ 1 [MOD N] := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hN] using h1
    simpa [z] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmodN.of_dvd hpN)
  have hzne : z ^ ((N - 1) / q) ≠ 1 := by
    have hlt2 : (N - 1) / q < 2 ^ 256 := (Nat.div_le_self _ _).trans_lt he_lt
    rw [powMod_eq a ((N - 1) / q) N hlt2] at hx
    have hne := sub_one_ne_of_bezout hp hpN hbz
    rw [← hx] at hne
    have heq : ((a ^ ((N - 1) / q) % N : ℕ) : ZMod p) = z ^ ((N - 1) / q) := by
      simp [z, natCast_mod_of_dvd hpN]
    rwa [← heq]
  have hunit : IsUnit z := isUnit_iff_exists_inv.mpr
    ⟨z ^ (N - 2), by rw [← pow_succ', show N - 2 + 1 = N - 1 by omega]; exact hz1⟩
  obtain ⟨wu, hwu⟩ := hunit
  have hwu1 : wu ^ (N - 1) = 1 := Units.ext (by simpa [hwu] using hz1)
  have hwune : wu ^ ((N - 1) / q) ≠ 1 := fun h => hzne (by simpa [hwu] using congrArg Units.val h)
  have hqdvd : q ^ e ∣ orderOf wu :=
    pow_dvd_orderOf_of_dvd_of_not_dvd hq (by omega) hqe hwu1 hwune
  have ho_p : orderOf wu ∣ p - 1 := by
    have : orderOf wu ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at this
  exact hqdvd.trans ho_p

private def witsProd : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (q, e, _, _, _, _, _) :: ws => q ^ e * witsProd ws

private def checkWits (N : ℕ) (bases : List ℕ) (prev : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) → Bool
  | [] => true
  | (q, e, a, x, u, v, neg) :: ws =>
    decide (prev < q) && bases.contains a && ((N - 1) % (q ^ e) == 0) &&
    (powMod a ((N - 1) / q) N == x) && checkBezout x N u v neg &&
    checkWits N bases q ws

private def witsAllPrime : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool) → Prop
  | [] => True
  | w :: ws => w.1.Prime ∧ witsAllPrime ws

private lemma checkWits_lt {N : ℕ} {bases : List ℕ} :
    ∀ (prev : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)),
      checkWits N bases prev ws = true → ∀ w ∈ ws, prev < w.1
  | _, [], _, _, hw => by simp at hw
  | prev, (q, e, a, x, u, v, neg) :: ws, h, w, hw => by
    unfold checkWits at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hlt, _⟩, _⟩, _⟩, _⟩, hrest⟩
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact hlt
    · exact lt_trans hlt (checkWits_lt q ws hrest w hmem)

private lemma coprime_witsProd {q : ℕ} (hq : q.Prime) :
    ∀ (ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)),
      (∀ w ∈ ws, q < w.1) →
      witsAllPrime ws →
      q.Coprime (witsProd ws)
  | [], _, _ => by simp [witsProd]
  | (q', e', _, _, _, _, _) :: ws, hlt, ⟨hq', hrest⟩ => by
    unfold witsProd
    have hq_lt : q < q' := hlt _ (List.mem_cons_self ..)
    have hcp : q.Coprime (q' ^ e') :=
      ((Nat.coprime_primes hq hq').mpr (Nat.ne_of_lt hq_lt)).pow_right e'
    exact hcp.mul_right (coprime_witsProd hq ws (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) hrest)

private lemma dvd_witsProd_of_check {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) (h1N : 1 < N)
    (hlt : N - 1 < 2 ^ 256) (bases : List ℕ)
    (hb : bases.all (fun a => powMod a (N - 1) N == 1) = true) :
    ∀ (prev : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)),
      checkWits N bases prev ws = true →
      witsAllPrime ws →
      witsProd ws ∣ p - 1
  | _, [], _, _ => by simp [witsProd]
  | prev, (q, e, a, x, u, v, neg) :: ws, h, ⟨hq, hrest⟩ => by
    unfold checkWits at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_eq_mem] at h
    rcases h with ⟨⟨⟨⟨⟨_, hmem⟩, hdvd_mod⟩, hx⟩, hbz⟩, hcw⟩
    have hbase : powMod a (N - 1) N = 1 := by
      have := List.all_eq_true.mp hb a hmem
      simp [beq_iff_eq] at this; exact this
    have hd1 : q ^ e ∣ p - 1 :=
      nm1_dvd_sub_one_bezout hp hpN h1N hq (Nat.dvd_of_mod_eq_zero hdvd_mod) hlt hbase hx hbz
    have hd2 : witsProd ws ∣ p - 1 :=
      dvd_witsProd_of_check hp hpN h1N hlt bases hb q ws hcw hrest
    have hcp : (q ^ e).Coprime (witsProd ws) :=
      (coprime_witsProd hq ws (checkWits_lt q ws hcw) hrest).pow_left e
    exact hcp.mul_dvd_of_dvd_of_dvd hd1 hd2

private def checkNM1Bound (N F R t0 : ℕ) : Bool :=
  decide (N < (F + 1) ^ 2) ||
  (decide (N ≤ F ^ 3) &&
    let s := R / F
    let r := R % F
    decide (r ^ 2 < 4 * s) ||
    (decide (t0 ^ 2 < r ^ 2 - 4 * s) && decide (r ^ 2 - 4 * s < (t0 + 1) ^ 2)))

private def checkNM1 (N F R t0 : ℕ) (bases : List ℕ)
    (ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)) : Bool :=
  decide (2 < N) && decide (0 < F) && (N - 1 == F * R) && decide (N - 1 < 2 ^ 256) &&
  (witsProd ws == F) &&
  bases.all (fun a => powMod a (N - 1) N == 1) &&
  checkWits N bases 0 ws &&
  checkNM1Bound N F R t0

private theorem prime_of_checkNM1 {N F R t0 : ℕ} {bases : List ℕ}
    {ws : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool)}
    (h : checkNM1 N F R t0 bases ws = true) (hpr : witsAllPrime ws) : N.Prime := by
  unfold checkNM1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h2N, h0F⟩, hFR⟩, hlt⟩, hFprod⟩, hb⟩, hcw⟩, hbnd⟩
  refine prime_of_nm1_bls h2N h0F hFR ?_ ?_
  · intro p hp hpN
    rw [← hFprod]
    exact dvd_witsProd_of_check hp hpN (by omega) hlt bases hb 0 ws hcw hpr
  · unfold checkNM1Bound at hbnd
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hbnd
    rcases hbnd with hsq | ⟨hcub, hdisc⟩
    · exact Or.inl hsq
    · refine Or.inr ⟨hcub, fun t => ?_⟩
      dsimp only
      rcases hdisc with hlt_d | ⟨h1, h2⟩
      · exact Or.inl hlt_d
      · exact Or.inr (not_sq_between h1 h2)

private def checkW1 (n p : ℕ) : Bool :=
  decide (2 * n < p) && ((pMod p n).1 == 0) && decide (2 ^ n < p ^ 2)

private def checkW2 (n p q : ℕ) : Bool :=
  decide (p < q) && decide (2 * n < p) && decide (2 * n < q) &&
  ((pMod p n).1 == 0) && ((pMod q n).1 == 0) && decide (2 ^ n < (p * q) ^ 2)

private def checkW3 (n p q r : ℕ) : Bool :=
  decide (p < q) && decide (q < r) &&
  decide (2 * n < p) && decide (2 * n < q) && decide (2 * n < r) &&
  ((pMod p n).1 == 0) && ((pMod q n).1 == 0) && ((pMod r n).1 == 0) &&
  decide (2 ^ n < (p * q * r) ^ 2)

private def checkW4 (n p q r s : ℕ) : Bool :=
  decide (p < q) && decide (q < r) && decide (r < s) &&
  decide (2 * n < p) && decide (2 * n < q) && decide (2 * n < r) && decide (2 * n < s) &&
  ((pMod p n).1 == 0) && ((pMod q n).1 == 0) && ((pMod r n).1 == 0) && ((pMod s n).1 == 0) &&
  decide (2 ^ n < (p * q * r * s) ^ 2)

private theorem wit1_of_check {n p : ℕ} (hp : p.Prime) (h : checkW1 n p = true) :
    ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial n ∧ Squarefree d ∧
      d.Coprime (2 * n).factorial ∧ 2 ^ n < d ^ 2 := by
  unfold checkW1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact witness_of_prime hp h.1.1 h.1.2 h.2

private theorem witness_of_two {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hgt1 : 2 * n < p) (hgt2 : 2 * n < q)
    (h01 : (pMod p n).1 = 0) (h02 : (pMod q n).1 = 0)
    (hsize : 2 ^ n < (p * q) ^ 2) :
    ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial n ∧ Squarefree d ∧
      d.Coprime (2 * n).factorial ∧ 2 ^ n < d ^ 2 := by
  have hd1 := dvd_centralTrinomial_of_pMod hp (by omega) h01
  have hd2 := dvd_centralTrinomial_of_pMod hq (by omega) h02
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hne
  have hc1 : p.Coprime (2 * n).factorial :=
    hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h; omega)
  have hc2 : q.Coprime (2 * n).factorial :=
    hq.coprime_iff_not_dvd.mpr (fun h => by have := hq.dvd_factorial.mp h; omega)
  exact ⟨p * q, hcop_pq.mul_dvd_of_dvd_of_dvd hd1 hd2,
    (Nat.squarefree_mul hcop_pq).mpr ⟨hp.prime.squarefree, hq.prime.squarefree⟩,
    hc1.mul_left hc2, hsize⟩

private theorem wit2_of_check {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : checkW2 n p q = true) :
    ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial n ∧ Squarefree d ∧
      d.Coprime (2 * n).factorial ∧ 2 ^ n < d ^ 2 := by
  unfold checkW2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨h12, hg1⟩, hg2⟩, h01⟩, h02⟩, hs⟩
  exact witness_of_two hp hq (Nat.ne_of_lt h12) hg1 hg2 h01 h02 hs

private theorem witness_of_three {p q r n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h12 : p ≠ q) (h13 : p ≠ r) (h23 : q ≠ r)
    (hgt1 : 2 * n < p) (hgt2 : 2 * n < q) (hgt3 : 2 * n < r)
    (h01 : (pMod p n).1 = 0) (h02 : (pMod q n).1 = 0) (h03 : (pMod r n).1 = 0)
    (hsize : 2 ^ n < (p * q * r) ^ 2) :
    ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial n ∧ Squarefree d ∧
      d.Coprime (2 * n).factorial ∧ 2 ^ n < d ^ 2 := by
  have hd1 := dvd_centralTrinomial_of_pMod hp (by omega) h01
  have hd2 := dvd_centralTrinomial_of_pMod hq (by omega) h02
  have hd3 := dvd_centralTrinomial_of_pMod hr (by omega) h03
  have hc12 : p.Coprime q := (Nat.coprime_primes hp hq).mpr h12
  have hc13 : p.Coprime r := (Nat.coprime_primes hp hr).mpr h13
  have hc23 : q.Coprime r := (Nat.coprime_primes hq hr).mpr h23
  have hcpqr : (p * q).Coprime r := hc13.mul_left hc23
  have hcf1 : p.Coprime (2 * n).factorial :=
    hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h; omega)
  have hcf2 : q.Coprime (2 * n).factorial :=
    hq.coprime_iff_not_dvd.mpr (fun h => by have := hq.dvd_factorial.mp h; omega)
  have hcf3 : r.Coprime (2 * n).factorial :=
    hr.coprime_iff_not_dvd.mpr (fun h => by have := hr.dvd_factorial.mp h; omega)
  exact ⟨p * q * r,
    hcpqr.mul_dvd_of_dvd_of_dvd (hc12.mul_dvd_of_dvd_of_dvd hd1 hd2) hd3,
    (Nat.squarefree_mul hcpqr).mpr ⟨(Nat.squarefree_mul hc12).mpr
      ⟨hp.prime.squarefree, hq.prime.squarefree⟩, hr.prime.squarefree⟩,
    (hcf1.mul_left hcf2).mul_left hcf3, hsize⟩

private theorem wit3_of_check {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h : checkW3 n p q r = true) :
    ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial n ∧ Squarefree d ∧
      d.Coprime (2 * n).factorial ∧ 2 ^ n < d ^ 2 := by
  unfold checkW3 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h12, h23⟩, hg1⟩, hg2⟩, hg3⟩, h01⟩, h02⟩, h03⟩, hs⟩
  exact witness_of_three hp hq hr (Nat.ne_of_lt h12) (Nat.ne_of_lt (lt_trans h12 h23))
    (Nat.ne_of_lt h23) hg1 hg2 hg3 h01 h02 h03 hs

private theorem witness_of_four {p q r s n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h12 : p ≠ q) (h13 : p ≠ r) (h14 : p ≠ s) (h23 : q ≠ r) (h24 : q ≠ s) (h34 : r ≠ s)
    (hgt1 : 2 * n < p) (hgt2 : 2 * n < q) (hgt3 : 2 * n < r) (hgt4 : 2 * n < s)
    (h01 : (pMod p n).1 = 0) (h02 : (pMod q n).1 = 0)
    (h03 : (pMod r n).1 = 0) (h04 : (pMod s n).1 = 0)
    (hsize : 2 ^ n < (p * q * r * s) ^ 2) :
    ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial n ∧ Squarefree d ∧
      d.Coprime (2 * n).factorial ∧ 2 ^ n < d ^ 2 := by
  have hd1 := dvd_centralTrinomial_of_pMod hp (by omega) h01
  have hd2 := dvd_centralTrinomial_of_pMod hq (by omega) h02
  have hd3 := dvd_centralTrinomial_of_pMod hr (by omega) h03
  have hd4 := dvd_centralTrinomial_of_pMod hs (by omega) h04
  have hc12 : p.Coprime q := (Nat.coprime_primes hp hq).mpr h12
  have hc13 : p.Coprime r := (Nat.coprime_primes hp hr).mpr h13
  have hc14 : p.Coprime s := (Nat.coprime_primes hp hs).mpr h14
  have hc23 : q.Coprime r := (Nat.coprime_primes hq hr).mpr h23
  have hc24 : q.Coprime s := (Nat.coprime_primes hq hs).mpr h24
  have hc34 : r.Coprime s := (Nat.coprime_primes hr hs).mpr h34
  have hcpqr : (p * q).Coprime r := hc13.mul_left hc23
  have hcpqrs : (p * q * r).Coprime s := (hc14.mul_left hc24).mul_left hc34
  have hcf1 : p.Coprime (2 * n).factorial :=
    hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h; omega)
  have hcf2 : q.Coprime (2 * n).factorial :=
    hq.coprime_iff_not_dvd.mpr (fun h => by have := hq.dvd_factorial.mp h; omega)
  have hcf3 : r.Coprime (2 * n).factorial :=
    hr.coprime_iff_not_dvd.mpr (fun h => by have := hr.dvd_factorial.mp h; omega)
  have hcf4 : s.Coprime (2 * n).factorial :=
    hs.coprime_iff_not_dvd.mpr (fun h => by have := hs.dvd_factorial.mp h; omega)
  exact ⟨p * q * r * s,
    hcpqrs.mul_dvd_of_dvd_of_dvd
      (hcpqr.mul_dvd_of_dvd_of_dvd (hc12.mul_dvd_of_dvd_of_dvd hd1 hd2) hd3) hd4,
    (Nat.squarefree_mul hcpqrs).mpr ⟨(Nat.squarefree_mul hcpqr).mpr
      ⟨(Nat.squarefree_mul hc12).mpr ⟨hp.prime.squarefree, hq.prime.squarefree⟩,
       hr.prime.squarefree⟩, hs.prime.squarefree⟩,
    ((hcf1.mul_left hcf2).mul_left hcf3).mul_left hcf4, hsize⟩

private theorem wit4_of_check {n p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h : checkW4 n p q r s = true) :
    ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial n ∧ Squarefree d ∧
      d.Coprime (2 * n).factorial ∧ 2 ^ n < d ^ 2 := by
  unfold checkW4 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h12, h23⟩, h34⟩, hg1⟩, hg2⟩, hg3⟩, hg4⟩, h01⟩, h02⟩, h03⟩, h04⟩, hsz⟩
  exact witness_of_four hp hq hr hs
    (Nat.ne_of_lt h12) (Nat.ne_of_lt (lt_trans h12 h23))
    (Nat.ne_of_lt (lt_trans (lt_trans h12 h23) h34))
    (Nat.ne_of_lt h23) (Nat.ne_of_lt (lt_trans h23 h34))
    (Nat.ne_of_lt h34)
    hg1 hg2 hg3 hg4 h01 h02 h03 h04 hsz

private lemma and_left_of_eq_true {a b : Bool} (h : (a && b) = true) : a = true :=
  (Bool.and_eq_true a b).mp h |>.1

private lemma and_right_of_eq_true {a b : Bool} (h : (a && b) = true) : b = true :=
  (Bool.and_eq_true a b).mp h |>.2

/-! ## 8. Small prime proofs (≤ 10^6), batched -/
private theorem sm_ok_0 : (((((checkSmall 2 2 && checkSmall 3 2) && (checkSmall 5 2 && checkSmall 7 2)) && ((checkSmall 11 3 && checkSmall 13 3) && (checkSmall 17 3 && (checkSmall 19 3 && checkSmall 23 3)))) && (((checkSmall 29 4 && checkSmall 31 4) && (checkSmall 37 4 && checkSmall 41 4)) && ((checkSmall 43 4 && checkSmall 47 4) && (checkSmall 53 5 && (checkSmall 59 5 && checkSmall 61 5))))) && ((((checkSmall 67 5 && checkSmall 71 5) && (checkSmall 73 5 && checkSmall 79 5)) && ((checkSmall 83 6 && checkSmall 89 6) && (checkSmall 97 6 && (checkSmall 101 6 && checkSmall 103 6)))) && (((checkSmall 107 6 && checkSmall 113 6) && (checkSmall 127 7 && checkSmall 131 7)) && ((checkSmall 137 7 && checkSmall 139 7) && (checkSmall 149 7 && (checkSmall 151 7 && checkSmall 157 7)))))) = true := by decide +kernel
private theorem sm_ok_1 : (((((checkSmall 163 7 && checkSmall 167 7) && (checkSmall 173 8 && checkSmall 179 8)) && ((checkSmall 181 8 && checkSmall 191 8) && (checkSmall 197 8 && (checkSmall 199 8 && checkSmall 211 8)))) && (((checkSmall 223 8 && checkSmall 227 9) && (checkSmall 229 9 && checkSmall 233 9)) && ((checkSmall 239 9 && checkSmall 241 9) && (checkSmall 251 9 && (checkSmall 257 9 && checkSmall 263 9))))) && ((((checkSmall 269 9 && checkSmall 271 9) && (checkSmall 281 9 && checkSmall 283 9)) && ((checkSmall 293 10 && checkSmall 313 10) && (checkSmall 349 10 && (checkSmall 353 10 && checkSmall 373 11)))) && (((checkSmall 379 11 && checkSmall 383 11) && (checkSmall 389 11 && checkSmall 401 11)) && ((checkSmall 409 11 && checkSmall 419 11) && (checkSmall 421 11 && (checkSmall 431 11 && checkSmall 433 11)))))) = true := by decide +kernel
private theorem sm_ok_2 : (((((checkSmall 439 11 && checkSmall 443 12) && (checkSmall 457 12 && checkSmall 461 12)) && ((checkSmall 467 12 && checkSmall 487 12) && (checkSmall 503 12 && (checkSmall 521 12 && checkSmall 523 12)))) && (((checkSmall 569 13 && checkSmall 571 13) && (checkSmall 577 13 && checkSmall 587 13)) && ((checkSmall 607 13 && checkSmall 613 13) && (checkSmall 617 13 && (checkSmall 631 14 && checkSmall 643 14))))) && ((((checkSmall 653 14 && checkSmall 659 14) && (checkSmall 661 14 && checkSmall 677 14)) && ((checkSmall 701 14 && checkSmall 719 14) && (checkSmall 733 15 && (checkSmall 739 15 && checkSmall 751 15)))) && (((checkSmall 761 15 && checkSmall 787 15) && (checkSmall 797 15 && checkSmall 809 15)) && ((checkSmall 821 15 && checkSmall 829 15) && (checkSmall 857 16 && (checkSmall 859 16 && checkSmall 877 16)))))) = true := by decide +kernel
private theorem sm_ok_3 : (((((checkSmall 907 16 && checkSmall 911 16) && (checkSmall 919 16 && checkSmall 929 16)) && ((checkSmall 947 16 && checkSmall 967 17) && (checkSmall 971 17 && (checkSmall 983 17 && checkSmall 1019 17)))) && (((checkSmall 1031 17 && checkSmall 1033 17) && (checkSmall 1087 17 && checkSmall 1093 18)) && ((checkSmall 1097 18 && checkSmall 1117 18) && (checkSmall 1129 18 && (checkSmall 1153 18 && checkSmall 1213 18))))) && ((((checkSmall 1223 18 && checkSmall 1279 19) && (checkSmall 1307 19 && checkSmall 1319 19)) && ((checkSmall 1511 20 && checkSmall 1523 21) && (checkSmall 1531 21 && (checkSmall 1559 21 && checkSmall 1571 21)))) && (((checkSmall 1579 21 && checkSmall 1613 21) && (checkSmall 1619 21 && checkSmall 1627 21)) && ((checkSmall 1657 21 && checkSmall 1663 21) && (checkSmall 1669 21 && (checkSmall 1693 22 && checkSmall 1723 22)))))) = true := by decide +kernel
private theorem sm_ok_4 : (((((checkSmall 1801 22 && checkSmall 1901 23) && (checkSmall 2027 24 && checkSmall 2111 24)) && ((checkSmall 2221 25 && checkSmall 2281 25) && (checkSmall 2293 25 && (checkSmall 2341 25 && checkSmall 2347 25)))) && (((checkSmall 2381 25 && checkSmall 2383 25) && (checkSmall 2423 26 && checkSmall 2447 26)) && ((checkSmall 2539 26 && checkSmall 2593 26) && (checkSmall 2609 27 && (checkSmall 2647 27 && checkSmall 2707 27))))) && ((((checkSmall 2749 27 && checkSmall 2753 27) && (checkSmall 2789 27 && checkSmall 2851 28)) && ((checkSmall 2887 28 && checkSmall 2917 28) && (checkSmall 3119 29 && (checkSmall 3181 29 && checkSmall 3229 29)))) && (((checkSmall 3251 30 && checkSmall 3313 30) && (checkSmall 3323 30 && checkSmall 3607 31)) && ((checkSmall 3643 31 && checkSmall 3803 32) && (checkSmall 3821 32 && (checkSmall 3823 32 && checkSmall 3881 32)))))) = true := by decide +kernel
private theorem sm_ok_5 : (((((checkSmall 4003 33 && checkSmall 4111 33) && (checkSmall 4139 33 && checkSmall 4259 34)) && ((checkSmall 4297 34 && checkSmall 4337 34) && (checkSmall 4339 34 && (checkSmall 4349 34 && checkSmall 4493 35)))) && (((checkSmall 4603 35 && checkSmall 4649 35) && (checkSmall 4663 35 && checkSmall 4813 36)) && ((checkSmall 4919 36 && checkSmall 4951 36) && (checkSmall 4957 36 && (checkSmall 4987 36 && checkSmall 5009 36))))) && ((((checkSmall 5021 36 && checkSmall 5087 37) && (checkSmall 5119 37 && checkSmall 5167 37)) && ((checkSmall 5303 37 && checkSmall 5501 38) && (checkSmall 5573 38 && (checkSmall 5701 39 && checkSmall 5813 39)))) && (((checkSmall 6131 40 && checkSmall 6217 40) && (checkSmall 6577 42 && checkSmall 6691 42)) && ((checkSmall 6841 42 && checkSmall 6959 43) && (checkSmall 7127 43 && (checkSmall 7129 43 && checkSmall 7229 44)))))) = true := by decide +kernel
private theorem sm_ok_6 : (((((checkSmall 7457 44 && checkSmall 7541 44) && (checkSmall 7591 45 && checkSmall 7603 45)) && ((checkSmall 7717 45 && checkSmall 7883 45) && (checkSmall 8219 46 && (checkSmall 8263 46 && checkSmall 8269 46)))) && (((checkSmall 8273 46 && checkSmall 8443 47) && (checkSmall 8467 47 && checkSmall 8527 47)) && ((checkSmall 8581 47 && checkSmall 8821 48) && (checkSmall 9473 50 && (checkSmall 9587 50 && checkSmall 9631 50))))) && ((((checkSmall 9689 50 && checkSmall 9697 50) && (checkSmall 9719 50 && checkSmall 9739 50)) && ((checkSmall 9787 50 && checkSmall 10039 51) && (checkSmall 10331 52 && (checkSmall 10337 52 && checkSmall 10663 53)))) && (((checkSmall 10993 53 && checkSmall 11071 54) && (checkSmall 11213 54 && checkSmall 11443 54)) && ((checkSmall 11519 55 && checkSmall 11677 55) && (checkSmall 11783 55 && (checkSmall 11897 56 && checkSmall 12041 56)))))) = true := by decide +kernel
private theorem sm_ok_7 : (((((checkSmall 13109 58 && checkSmall 13163 58) && (checkSmall 13183 58 && checkSmall 13309 59)) && ((checkSmall 13411 59 && checkSmall 14083 60) && (checkSmall 14821 62 && (checkSmall 15359 63 && checkSmall 15797 64)))) && (((checkSmall 16267 65 && checkSmall 16349 65) && (checkSmall 16823 66 && checkSmall 17977 68)) && ((checkSmall 18671 69 && checkSmall 18757 69) && (checkSmall 19753 71 && (checkSmall 19949 72 && checkSmall 20123 72))))) && ((((checkSmall 20161 72 && checkSmall 20231 72) && (checkSmall 20357 72 && checkSmall 20441 72)) && ((checkSmall 21701 75 && checkSmall 21773 75) && (checkSmall 21863 75 && (checkSmall 22283 76 && checkSmall 23209 77)))) && (((checkSmall 23333 77 && checkSmall 23813 78) && (checkSmall 24113 79 && checkSmall 24443 79)) && ((checkSmall 25657 81 && checkSmall 25759 81) && (checkSmall 26249 82 && (checkSmall 26393 82 && checkSmall 26399 82)))))) = true := by decide +kernel
private theorem sm_ok_8 : (((((checkSmall 26693 83 && checkSmall 28163 85) && (checkSmall 28409 85 && checkSmall 28751 86)) && ((checkSmall 28837 86 && checkSmall 29209 86) && (checkSmall 29683 87 && (checkSmall 30661 89 && checkSmall 31151 89)))) && (((checkSmall 31277 89 && checkSmall 33547 93) && (checkSmall 34583 94 && checkSmall 35597 95)) && ((checkSmall 36151 96 && checkSmall 37643 98) && (checkSmall 38933 100 && (checkSmall 39719 101 && checkSmall 41231 103))))) && ((((checkSmall 42131 104 && checkSmall 43283 105) && (checkSmall 43889 106 && checkSmall 44579 107)) && ((checkSmall 44987 107 && checkSmall 45599 108) && (checkSmall 46523 109 && (checkSmall 46747 109 && checkSmall 46757 109)))) && (((checkSmall 47317 110 && checkSmall 48023 111) && (checkSmall 49549 112 && checkSmall 50459 113)) && ((checkSmall 50461 113 && checkSmall 50587 113) && (checkSmall 51973 115 && (checkSmall 52253 115 && checkSmall 52691 116)))))) = true := by decide +kernel
private theorem sm_ok_9 : (((((checkSmall 56401 120 && checkSmall 56821 120) && (checkSmall 57179 121 && checkSmall 57751 121)) && ((checkSmall 61223 125 && checkSmall 61583 125) && (checkSmall 64661 128 && (checkSmall 65699 129 && checkSmall 66293 130)))) && (((checkSmall 66541 130 && checkSmall 69203 133) && (checkSmall 70489 134 && checkSmall 72383 136)) && ((checkSmall 73477 137 && checkSmall 78307 141) && (checkSmall 78803 141 && (checkSmall 84053 146 && checkSmall 85247 147))))) && ((((checkSmall 85751 147 && checkSmall 88423 150) && (checkSmall 91753 152 && checkSmall 91921 153)) && ((checkSmall 94603 155 && checkSmall 97849 157) && (checkSmall 99991 159 && (checkSmall 101797 161 && checkSmall 102409 161)))) && (((checkSmall 102667 161 && checkSmall 103561 162) && (checkSmall 104173 162 && checkSmall 104891 163)) && ((checkSmall 106373 164 && checkSmall 108769 166) && (checkSmall 113903 170 && (checkSmall 119101 174 && checkSmall 119813 174)))))) = true := by decide +kernel
private theorem sm_ok_10 : (((((checkSmall 119993 174 && checkSmall 121697 175) && (checkSmall 121921 176 && checkSmall 122839 176)) && ((checkSmall 123091 176 && checkSmall 125441 178) && (checkSmall 127739 180 && (checkSmall 128467 180 && checkSmall 132863 183)))) && (((checkSmall 133649 184 && checkSmall 145109 191) && (checkSmall 146009 192 && checkSmall 158591 200)) && ((checkSmall 169097 207 && checkSmall 169951 207) && (checkSmall 171053 208 && (checkSmall 186841 217 && checkSmall 187133 217))))) && ((((checkSmall 189799 219 && checkSmall 190591 219) && (checkSmall 192611 220 && checkSmall 198623 224)) && ((checkSmall 201611 226 && checkSmall 212099 231) && (checkSmall 212837 232 && (checkSmall 214373 233 && checkSmall 219829 235)))) && (((checkSmall 220589 236 && checkSmall 222113 237) && (checkSmall 222787 237 && checkSmall 229939 241)) && ((checkSmall 233689 243 && checkSmall 252013 252) && (checkSmall 258977 255 && (checkSmall 262069 257 && checkSmall 262597 257)))))) = true := by decide +kernel
private theorem sm_ok_11 : (((((checkSmall 262733 257 && checkSmall 267587 260) && (checkSmall 272807 262 && checkSmall 278233 265)) && ((checkSmall 282571 267 && checkSmall 290659 271) && (checkSmall 292427 271 && (checkSmall 295693 273 && checkSmall 301627 276)))) && (((checkSmall 318907 283 && checkSmall 324397 286) && (checkSmall 325153 286 && checkSmall 329101 288)) && ((checkSmall 331523 289 && checkSmall 336253 291) && (checkSmall 349369 297 && (checkSmall 358973 301 && checkSmall 367781 304))))) && ((((checkSmall 396443 316 && checkSmall 400723 318) && (checkSmall 447677 336 && checkSmall 449129 336)) && ((checkSmall 461977 341 && checkSmall 464263 342) && (checkSmall 464309 342 && (checkSmall 467081 343 && checkSmall 468499 343)))) && (((checkSmall 468803 343 && checkSmall 477031 346) && (checkSmall 502039 355 && checkSmall 508273 357)) && ((checkSmall 510583 358 && checkSmall 512287 359) && (checkSmall 534841 367 && (checkSmall 544837 370 && checkSmall 567013 378)))))) = true := by decide +kernel
private theorem sm_ok_12 : ((((checkSmall 575551 380 && checkSmall 577351 381) && (checkSmall 585077 383 && (checkSmall 585791 384 && checkSmall 591601 386))) && ((checkSmall 591887 386 && checkSmall 600857 389) && (checkSmall 612307 392 && (checkSmall 614527 393 && checkSmall 622367 395)))) && (((checkSmall 661361 408 && checkSmall 685367 415) && (checkSmall 723623 426 && (checkSmall 882461 471 && checkSmall 907321 477))) && ((checkSmall 952487 489 && checkSmall 959267 491) && (checkSmall 966727 493 && (checkSmall 975049 495 && checkSmall 996311 500))))) = true := by decide +kernel
private theorem ps_0 : Nat.Prime 2 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_1 : Nat.Prime 3 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_2 : Nat.Prime 5 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_3 : Nat.Prime 7 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_4 : Nat.Prime 11 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_5 : Nat.Prime 13 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_6 : Nat.Prime 17 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_7 : Nat.Prime 19 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_0))))))
private theorem ps_8 : Nat.Prime 23 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_0))))))
private theorem ps_9 : Nat.Prime 29 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_10 : Nat.Prime 31 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_11 : Nat.Prime 37 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_12 : Nat.Prime 41 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_13 : Nat.Prime 43 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_14 : Nat.Prime 47 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_15 : Nat.Prime 53 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_0)))))
private theorem ps_16 : Nat.Prime 59 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_0))))))
private theorem ps_17 : Nat.Prime 61 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_0))))))
private theorem ps_18 : Nat.Prime 67 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_19 : Nat.Prime 71 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_20 : Nat.Prime 73 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_21 : Nat.Prime 79 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_22 : Nat.Prime 83 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_23 : Nat.Prime 89 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_24 : Nat.Prime 97 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_25 : Nat.Prime 101 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_0))))))
private theorem ps_26 : Nat.Prime 103 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_0))))))
private theorem ps_27 : Nat.Prime 107 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_28 : Nat.Prime 113 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_29 : Nat.Prime 127 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_30 : Nat.Prime 131 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_31 : Nat.Prime 137 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_32 : Nat.Prime 139 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_33 : Nat.Prime 149 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_0)))))
private theorem ps_34 : Nat.Prime 151 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_0))))))
private theorem ps_35 : Nat.Prime 157 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_0))))))
private theorem ps_36 : Nat.Prime 163 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_37 : Nat.Prime 167 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_38 : Nat.Prime 173 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_39 : Nat.Prime 179 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_40 : Nat.Prime 181 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_41 : Nat.Prime 191 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_42 : Nat.Prime 197 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_43 : Nat.Prime 199 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_1))))))
private theorem ps_44 : Nat.Prime 211 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_1))))))
private theorem ps_45 : Nat.Prime 223 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_46 : Nat.Prime 227 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_47 : Nat.Prime 229 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_48 : Nat.Prime 233 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_49 : Nat.Prime 239 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_50 : Nat.Prime 241 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_51 : Nat.Prime 251 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_1)))))
private theorem ps_52 : Nat.Prime 257 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_1))))))
private theorem ps_53 : Nat.Prime 263 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_1))))))
private theorem ps_54 : Nat.Prime 269 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_55 : Nat.Prime 271 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_56 : Nat.Prime 281 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_57 : Nat.Prime 283 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_58 : Nat.Prime 293 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_59 : Nat.Prime 313 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_60 : Nat.Prime 349 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_61 : Nat.Prime 353 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_1))))))
private theorem ps_62 : Nat.Prime 373 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_1))))))
private theorem ps_63 : Nat.Prime 379 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_64 : Nat.Prime 383 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_65 : Nat.Prime 389 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_66 : Nat.Prime 401 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_67 : Nat.Prime 409 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_68 : Nat.Prime 419 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_69 : Nat.Prime 421 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_1)))))
private theorem ps_70 : Nat.Prime 431 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_1))))))
private theorem ps_71 : Nat.Prime 433 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_1))))))
private theorem ps_72 : Nat.Prime 439 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_73 : Nat.Prime 443 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_74 : Nat.Prime 457 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_75 : Nat.Prime 461 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_76 : Nat.Prime 467 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_77 : Nat.Prime 487 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_78 : Nat.Prime 503 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_79 : Nat.Prime 521 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_2))))))
private theorem ps_80 : Nat.Prime 523 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_2))))))
private theorem ps_81 : Nat.Prime 569 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_82 : Nat.Prime 571 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_83 : Nat.Prime 577 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_84 : Nat.Prime 587 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_85 : Nat.Prime 607 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_86 : Nat.Prime 613 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_87 : Nat.Prime 617 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_2)))))
private theorem ps_88 : Nat.Prime 631 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_2))))))
private theorem ps_89 : Nat.Prime 643 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_2))))))
private theorem ps_90 : Nat.Prime 653 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_91 : Nat.Prime 659 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_92 : Nat.Prime 661 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_93 : Nat.Prime 677 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_94 : Nat.Prime 701 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_95 : Nat.Prime 719 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_96 : Nat.Prime 733 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_97 : Nat.Prime 739 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_2))))))
private theorem ps_98 : Nat.Prime 751 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_2))))))
private theorem ps_99 : Nat.Prime 761 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_100 : Nat.Prime 787 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_101 : Nat.Prime 797 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_102 : Nat.Prime 809 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_103 : Nat.Prime 821 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_104 : Nat.Prime 829 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_105 : Nat.Prime 857 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_2)))))
private theorem ps_106 : Nat.Prime 859 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_2))))))
private theorem ps_107 : Nat.Prime 877 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_2))))))
private theorem ps_108 : Nat.Prime 907 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_109 : Nat.Prime 911 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_110 : Nat.Prime 919 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_111 : Nat.Prime 929 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_112 : Nat.Prime 947 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_113 : Nat.Prime 967 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_114 : Nat.Prime 971 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_115 : Nat.Prime 983 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_3))))))
private theorem ps_116 : Nat.Prime 1019 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_3))))))
private theorem ps_117 : Nat.Prime 1031 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_118 : Nat.Prime 1033 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_119 : Nat.Prime 1087 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_120 : Nat.Prime 1093 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_121 : Nat.Prime 1097 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_122 : Nat.Prime 1117 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_123 : Nat.Prime 1129 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_3)))))
private theorem ps_124 : Nat.Prime 1153 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_3))))))
private theorem ps_125 : Nat.Prime 1213 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_3))))))
private theorem ps_126 : Nat.Prime 1223 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_127 : Nat.Prime 1279 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_128 : Nat.Prime 1307 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_129 : Nat.Prime 1319 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_130 : Nat.Prime 1511 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_131 : Nat.Prime 1523 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_132 : Nat.Prime 1531 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_133 : Nat.Prime 1559 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_3))))))
private theorem ps_134 : Nat.Prime 1571 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_3))))))
private theorem ps_135 : Nat.Prime 1579 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_136 : Nat.Prime 1613 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_137 : Nat.Prime 1619 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_138 : Nat.Prime 1627 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_139 : Nat.Prime 1657 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_140 : Nat.Prime 1663 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_141 : Nat.Prime 1669 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_3)))))
private theorem ps_142 : Nat.Prime 1693 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_3))))))
private theorem ps_143 : Nat.Prime 1723 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_3))))))
private theorem ps_144 : Nat.Prime 1801 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_145 : Nat.Prime 1901 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_146 : Nat.Prime 2027 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_147 : Nat.Prime 2111 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_148 : Nat.Prime 2221 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_149 : Nat.Prime 2281 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_150 : Nat.Prime 2293 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_151 : Nat.Prime 2341 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_4))))))
private theorem ps_152 : Nat.Prime 2347 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_4))))))
private theorem ps_153 : Nat.Prime 2381 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_154 : Nat.Prime 2383 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_155 : Nat.Prime 2423 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_156 : Nat.Prime 2447 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_157 : Nat.Prime 2539 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_158 : Nat.Prime 2593 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_159 : Nat.Prime 2609 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_4)))))
private theorem ps_160 : Nat.Prime 2647 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_4))))))
private theorem ps_161 : Nat.Prime 2707 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_4))))))
private theorem ps_162 : Nat.Prime 2749 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_163 : Nat.Prime 2753 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_164 : Nat.Prime 2789 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_165 : Nat.Prime 2851 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_166 : Nat.Prime 2887 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_167 : Nat.Prime 2917 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_168 : Nat.Prime 3119 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_169 : Nat.Prime 3181 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_4))))))
private theorem ps_170 : Nat.Prime 3229 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_4))))))
private theorem ps_171 : Nat.Prime 3251 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_172 : Nat.Prime 3313 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_173 : Nat.Prime 3323 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_174 : Nat.Prime 3607 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_175 : Nat.Prime 3643 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_176 : Nat.Prime 3803 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_177 : Nat.Prime 3821 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_4)))))
private theorem ps_178 : Nat.Prime 3823 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_4))))))
private theorem ps_179 : Nat.Prime 3881 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_4))))))
private theorem ps_180 : Nat.Prime 4003 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_181 : Nat.Prime 4111 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_182 : Nat.Prime 4139 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_183 : Nat.Prime 4259 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_184 : Nat.Prime 4297 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_185 : Nat.Prime 4337 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_186 : Nat.Prime 4339 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_187 : Nat.Prime 4349 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_5))))))
private theorem ps_188 : Nat.Prime 4493 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_5))))))
private theorem ps_189 : Nat.Prime 4603 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_190 : Nat.Prime 4649 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_191 : Nat.Prime 4663 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_192 : Nat.Prime 4813 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_193 : Nat.Prime 4919 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_194 : Nat.Prime 4951 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_195 : Nat.Prime 4957 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_5)))))
private theorem ps_196 : Nat.Prime 4987 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_5))))))
private theorem ps_197 : Nat.Prime 5009 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_5))))))
private theorem ps_198 : Nat.Prime 5021 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_199 : Nat.Prime 5087 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_200 : Nat.Prime 5119 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_201 : Nat.Prime 5167 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_202 : Nat.Prime 5303 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_203 : Nat.Prime 5501 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_204 : Nat.Prime 5573 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_205 : Nat.Prime 5701 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_5))))))
private theorem ps_206 : Nat.Prime 5813 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_5))))))
private theorem ps_207 : Nat.Prime 6131 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_208 : Nat.Prime 6217 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_209 : Nat.Prime 6577 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_210 : Nat.Prime 6691 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_211 : Nat.Prime 6841 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_212 : Nat.Prime 6959 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_213 : Nat.Prime 7127 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_5)))))
private theorem ps_214 : Nat.Prime 7129 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_5))))))
private theorem ps_215 : Nat.Prime 7229 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_5))))))
private theorem ps_216 : Nat.Prime 7457 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_217 : Nat.Prime 7541 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_218 : Nat.Prime 7591 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_219 : Nat.Prime 7603 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_220 : Nat.Prime 7717 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_221 : Nat.Prime 7883 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_222 : Nat.Prime 8219 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_223 : Nat.Prime 8263 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_6))))))
private theorem ps_224 : Nat.Prime 8269 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_6))))))
private theorem ps_225 : Nat.Prime 8273 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_226 : Nat.Prime 8443 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_227 : Nat.Prime 8467 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_228 : Nat.Prime 8527 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_229 : Nat.Prime 8581 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_230 : Nat.Prime 8821 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_231 : Nat.Prime 9473 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_6)))))
private theorem ps_232 : Nat.Prime 9587 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_6))))))
private theorem ps_233 : Nat.Prime 9631 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_6))))))
private theorem ps_234 : Nat.Prime 9689 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_235 : Nat.Prime 9697 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_236 : Nat.Prime 9719 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_237 : Nat.Prime 9739 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_238 : Nat.Prime 9787 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_239 : Nat.Prime 10039 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_240 : Nat.Prime 10331 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_241 : Nat.Prime 10337 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_6))))))
private theorem ps_242 : Nat.Prime 10663 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_6))))))
private theorem ps_243 : Nat.Prime 10993 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_244 : Nat.Prime 11071 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_245 : Nat.Prime 11213 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_246 : Nat.Prime 11443 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_247 : Nat.Prime 11519 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_248 : Nat.Prime 11677 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_249 : Nat.Prime 11783 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_6)))))
private theorem ps_250 : Nat.Prime 11897 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_6))))))
private theorem ps_251 : Nat.Prime 12041 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_6))))))
private theorem ps_252 : Nat.Prime 13109 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_253 : Nat.Prime 13163 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_254 : Nat.Prime 13183 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_255 : Nat.Prime 13309 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_256 : Nat.Prime 13411 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_257 : Nat.Prime 14083 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_258 : Nat.Prime 14821 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_259 : Nat.Prime 15359 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_7))))))
private theorem ps_260 : Nat.Prime 15797 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_7))))))
private theorem ps_261 : Nat.Prime 16267 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_262 : Nat.Prime 16349 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_263 : Nat.Prime 16823 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_264 : Nat.Prime 17977 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_265 : Nat.Prime 18671 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_266 : Nat.Prime 18757 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_267 : Nat.Prime 19753 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_7)))))
private theorem ps_268 : Nat.Prime 19949 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_7))))))
private theorem ps_269 : Nat.Prime 20123 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_7))))))
private theorem ps_270 : Nat.Prime 20161 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_271 : Nat.Prime 20231 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_272 : Nat.Prime 20357 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_273 : Nat.Prime 20441 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_274 : Nat.Prime 21701 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_275 : Nat.Prime 21773 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_276 : Nat.Prime 21863 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_277 : Nat.Prime 22283 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_7))))))
private theorem ps_278 : Nat.Prime 23209 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_7))))))
private theorem ps_279 : Nat.Prime 23333 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_280 : Nat.Prime 23813 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_281 : Nat.Prime 24113 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_282 : Nat.Prime 24443 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_283 : Nat.Prime 25657 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_284 : Nat.Prime 25759 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_285 : Nat.Prime 26249 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_7)))))
private theorem ps_286 : Nat.Prime 26393 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_7))))))
private theorem ps_287 : Nat.Prime 26399 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_7))))))
private theorem ps_288 : Nat.Prime 26693 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_289 : Nat.Prime 28163 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_290 : Nat.Prime 28409 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_291 : Nat.Prime 28751 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_292 : Nat.Prime 28837 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_293 : Nat.Prime 29209 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_294 : Nat.Prime 29683 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_295 : Nat.Prime 30661 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_8))))))
private theorem ps_296 : Nat.Prime 31151 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_8))))))
private theorem ps_297 : Nat.Prime 31277 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_298 : Nat.Prime 33547 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_299 : Nat.Prime 34583 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_300 : Nat.Prime 35597 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_301 : Nat.Prime 36151 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_302 : Nat.Prime 37643 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_303 : Nat.Prime 38933 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_8)))))
private theorem ps_304 : Nat.Prime 39719 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_8))))))
private theorem ps_305 : Nat.Prime 41231 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_8))))))
private theorem ps_306 : Nat.Prime 42131 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_307 : Nat.Prime 43283 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_308 : Nat.Prime 43889 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_309 : Nat.Prime 44579 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_310 : Nat.Prime 44987 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_311 : Nat.Prime 45599 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_312 : Nat.Prime 46523 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_313 : Nat.Prime 46747 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_8))))))
private theorem ps_314 : Nat.Prime 46757 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_8))))))
private theorem ps_315 : Nat.Prime 47317 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_316 : Nat.Prime 48023 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_317 : Nat.Prime 49549 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_318 : Nat.Prime 50459 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_319 : Nat.Prime 50461 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_320 : Nat.Prime 50587 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_321 : Nat.Prime 51973 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_8)))))
private theorem ps_322 : Nat.Prime 52253 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_8))))))
private theorem ps_323 : Nat.Prime 52691 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_8))))))
private theorem ps_324 : Nat.Prime 56401 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_325 : Nat.Prime 56821 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_326 : Nat.Prime 57179 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_327 : Nat.Prime 57751 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_328 : Nat.Prime 61223 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_329 : Nat.Prime 61583 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_330 : Nat.Prime 64661 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_331 : Nat.Prime 65699 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_9))))))
private theorem ps_332 : Nat.Prime 66293 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_9))))))
private theorem ps_333 : Nat.Prime 66541 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_334 : Nat.Prime 69203 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_335 : Nat.Prime 70489 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_336 : Nat.Prime 72383 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_337 : Nat.Prime 73477 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_338 : Nat.Prime 78307 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_339 : Nat.Prime 78803 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_9)))))
private theorem ps_340 : Nat.Prime 84053 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_9))))))
private theorem ps_341 : Nat.Prime 85247 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_9))))))
private theorem ps_342 : Nat.Prime 85751 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_343 : Nat.Prime 88423 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_344 : Nat.Prime 91753 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_345 : Nat.Prime 91921 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_346 : Nat.Prime 94603 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_347 : Nat.Prime 97849 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_348 : Nat.Prime 99991 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_349 : Nat.Prime 101797 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_9))))))
private theorem ps_350 : Nat.Prime 102409 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_9))))))
private theorem ps_351 : Nat.Prime 102667 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_352 : Nat.Prime 103561 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_353 : Nat.Prime 104173 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_354 : Nat.Prime 104891 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_355 : Nat.Prime 106373 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_356 : Nat.Prime 108769 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_357 : Nat.Prime 113903 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_9)))))
private theorem ps_358 : Nat.Prime 119101 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_9))))))
private theorem ps_359 : Nat.Prime 119813 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_9))))))
private theorem ps_360 : Nat.Prime 119993 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_361 : Nat.Prime 121697 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_362 : Nat.Prime 121921 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_363 : Nat.Prime 122839 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_364 : Nat.Prime 123091 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_365 : Nat.Prime 125441 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_366 : Nat.Prime 127739 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_367 : Nat.Prime 128467 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_10))))))
private theorem ps_368 : Nat.Prime 132863 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_10))))))
private theorem ps_369 : Nat.Prime 133649 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_370 : Nat.Prime 145109 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_371 : Nat.Prime 146009 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_372 : Nat.Prime 158591 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_373 : Nat.Prime 169097 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_374 : Nat.Prime 169951 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_375 : Nat.Prime 171053 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_10)))))
private theorem ps_376 : Nat.Prime 186841 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_10))))))
private theorem ps_377 : Nat.Prime 187133 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_10))))))
private theorem ps_378 : Nat.Prime 189799 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_379 : Nat.Prime 190591 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_380 : Nat.Prime 192611 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_381 : Nat.Prime 198623 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_382 : Nat.Prime 201611 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_383 : Nat.Prime 212099 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_384 : Nat.Prime 212837 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_385 : Nat.Prime 214373 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_10))))))
private theorem ps_386 : Nat.Prime 219829 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_10))))))
private theorem ps_387 : Nat.Prime 220589 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_388 : Nat.Prime 222113 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_389 : Nat.Prime 222787 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_390 : Nat.Prime 229939 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_391 : Nat.Prime 233689 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_392 : Nat.Prime 252013 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_393 : Nat.Prime 258977 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_10)))))
private theorem ps_394 : Nat.Prime 262069 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_10))))))
private theorem ps_395 : Nat.Prime 262597 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_10))))))
private theorem ps_396 : Nat.Prime 262733 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_397 : Nat.Prime 267587 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_398 : Nat.Prime 272807 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_399 : Nat.Prime 278233 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_400 : Nat.Prime 282571 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_401 : Nat.Prime 290659 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_402 : Nat.Prime 292427 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_403 : Nat.Prime 295693 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_11))))))
private theorem ps_404 : Nat.Prime 301627 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_11))))))
private theorem ps_405 : Nat.Prime 318907 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_406 : Nat.Prime 324397 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_407 : Nat.Prime 325153 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_408 : Nat.Prime 329101 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_409 : Nat.Prime 331523 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_410 : Nat.Prime 336253 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_411 : Nat.Prime 349369 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_11)))))
private theorem ps_412 : Nat.Prime 358973 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_11))))))
private theorem ps_413 : Nat.Prime 367781 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_11))))))
private theorem ps_414 : Nat.Prime 396443 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_415 : Nat.Prime 400723 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_416 : Nat.Prime 447677 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_417 : Nat.Prime 449129 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_418 : Nat.Prime 461977 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_419 : Nat.Prime 464263 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_420 : Nat.Prime 464309 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_421 : Nat.Prime 467081 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_11))))))
private theorem ps_422 : Nat.Prime 468499 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_11))))))
private theorem ps_423 : Nat.Prime 468803 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_424 : Nat.Prime 477031 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_425 : Nat.Prime 502039 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_426 : Nat.Prime 508273 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_427 : Nat.Prime 510583 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_428 : Nat.Prime 512287 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_429 : Nat.Prime 534841 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_11)))))
private theorem ps_430 : Nat.Prime 544837 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_11))))))
private theorem ps_431 : Nat.Prime 567013 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_11))))))
private theorem ps_432 : Nat.Prime 575551 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_12))))
private theorem ps_433 : Nat.Prime 577351 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_12))))
private theorem ps_434 : Nat.Prime 585077 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_12))))
private theorem ps_435 : Nat.Prime 585791 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_12)))))
private theorem ps_436 : Nat.Prime 591601 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true sm_ok_12)))))
private theorem ps_437 : Nat.Prime 591887 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_12))))
private theorem ps_438 : Nat.Prime 600857 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_12))))
private theorem ps_439 : Nat.Prime 612307 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_12))))
private theorem ps_440 : Nat.Prime 614527 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_12)))))
private theorem ps_441 : Nat.Prime 622367 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true sm_ok_12)))))
private theorem ps_442 : Nat.Prime 661361 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_12))))
private theorem ps_443 : Nat.Prime 685367 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_12))))
private theorem ps_444 : Nat.Prime 723623 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_12))))
private theorem ps_445 : Nat.Prime 882461 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_12)))))
private theorem ps_446 : Nat.Prime 907321 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true sm_ok_12)))))
private theorem ps_447 : Nat.Prime 952487 := prime_of_checkSmall (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_12))))
private theorem ps_448 : Nat.Prime 959267 := prime_of_checkSmall (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_12))))
private theorem ps_449 : Nat.Prime 966727 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_12))))
private theorem ps_450 : Nat.Prime 975049 := prime_of_checkSmall (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_12)))))
private theorem ps_451 : Nat.Prime 996311 := prime_of_checkSmall (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true sm_ok_12)))))

/-! ## 9. Recursive BLS N-1 / N+1 prime certificates (437 primes, up to 68 digits) -/
private theorem nm1_ok_0 : ((((checkNM1 1012259 1012258 1 0 [2] [(2, 1, 2, 1012258, 506129, 506128, true), (13, 1, 2, 171673, 70681, 11987, false), (38933, 1, 2, 299770, 162093, 48002, false)] && checkNM1 1024091 1024090 1 0 [2, 3] [(2, 1, 2, 1024090, 512045, 512044, true), (5, 1, 3, 317568, 469699, 145652, true), (102409, 1, 2, 1024, 346369, 346, true)]) && (checkNM1 1029013 1029012 1 0 [2, 3] [(2, 2, 2, 1029012, 514506, 514505, true), (3, 1, 3, 464865, 497960, 224957, false), (85751, 1, 2, 4096, 367379, 1462, false)] && checkNM1 1061453 1061452 1 0 [2] [(2, 2, 2, 1061452, 530726, 530725, true), (7, 1, 2, 876667, 342021, 282479, false), (167, 1, 2, 184847, 425446, 74089, false), (227, 1, 2, 224369, 68148, 14405, false)])) && ((checkNM1 1092331 1092330 1 0 [2, 3] [(2, 1, 2, 1092330, 546165, 546164, true), (3, 2, 3, 844406, 82641, 63884, true), (5, 1, 2, 952377, 451988, 394077, true), (53, 1, 2, 115629, 337492, 35725, true), (229, 1, 2, 666705, 21527, 13139, false)] && checkNM1 1094833 1094832 1 0 [2, 5] [(2, 4, 5, 1094832, 547416, 547415, true), (3, 2, 2, 492071, 200920, 90303, true), (7603, 1, 2, 1027882, 241085, 226342, false)]) && (checkNM1 1100249 1100248 1 0 [2, 3] [(2, 3, 3, 1100248, 550124, 550123, true), (83, 1, 2, 205889, 97254, 18199, true), (1657, 1, 2, 793589, 364115, 262629, false)] && (checkNM1 1135237 1135236 1 0 [2, 5] [(2, 2, 2, 1135236, 567618, 567617, true), (3, 1, 5, 383190, 506143, 170844, false), (94603, 1, 2, 4096, 136672, 493, false)] && checkNM1 1193459 1193458 1 0 [2] [(2, 1, 2, 1193458, 596729, 596728, true), (7, 1, 2, 550974, 338829, 156424, true), (85247, 1, 2, 16384, 22437, 308, false)])))) && (((checkNM1 1196267 1196266 1 0 [2] [(2, 1, 2, 1196266, 598133, 598132, true), (251, 1, 2, 1070322, 372474, 333259, true), (2383, 1, 2, 699563, 201374, 117761, true)] && checkNM1 1248353 1248352 1 0 [2, 3] [(2, 5, 3, 1248352, 624176, 624175, true), (7, 1, 2, 522598, 505218, 211499, false), (5573, 1, 2, 754263, 561999, 339563, false)]) && (checkNM1 1296973 1296972 1 0 [2, 7] [(2, 2, 2, 1296972, 648486, 648485, true), (3, 4, 7, 11998, 4000, 37, false), (4003, 1, 2, 895944, 191611, 132364, true)] && checkNM1 1401511 1401510 1 0 [2, 3] [(2, 1, 3, 1401510, 700755, 700754, true), (3, 1, 3, 694032, 698515, 345906, false), (5, 1, 2, 1318257, 90129, 84775, false), (11, 1, 2, 1274530, 34822, 31667, true), (31, 1, 2, 125016, 297208, 26511, false), (137, 1, 2, 93056, 549414, 36479, true)])) && ((checkNM1 1437757 1437756 1 0 [2, 3] [(2, 2, 2, 1437756, 718878, 718877, true), (3, 1, 3, 901198, 300400, 188293, false), (119813, 1, 2, 4096, 115161, 328, false)] && checkNM1 1460341 1460340 1 0 [2, 3] [(2, 2, 2, 1460340, 730170, 730169, true), (3, 2, 3, 477256, 159086, 51991, false), (5, 1, 2, 482376, 405638, 133989, true), (7, 1, 2, 914565, 582874, 365035, true), (19, 1, 2, 108446, 371209, 27566, false), (61, 1, 2, 973830, 185037, 123392, true)]) && (checkNM1 1557551 1557550 1 0 [2, 3, 7] [(2, 1, 7, 1557550, 778775, 778774, true), (5, 2, 3, 214463, 510103, 70237, false), (31151, 1, 2, 1088859, 87167, 60937, false)] && (checkNM1 1561801 1561800 1 0 [2, 7] [(2, 3, 7, 1561800, 780900, 780899, true), (3, 1, 2, 623159, 312880, 124839, true), (5, 2, 2, 118090, 720466, 54475, false), (19, 1, 2, 917335, 748971, 439913, true), (137, 1, 2, 1068636, 227563, 155706, false)] && checkNM1 1679903 1679902 1 0 [2, 5] [(2, 1, 5, 1679902, 839951, 839950, true), (7, 1, 2, 795595, 545185, 258197, false), (119993, 1, 2, 16384, 92388, 901, true)]))))) = true := by decide +kernel
private theorem nm1_ok_1 : ((((checkNM1 1702849 1702848 1 0 [2, 13] [(2, 6, 13, 1702848, 851424, 851423, true), (3, 1, 2, 1275960, 709912, 531943, true), (7, 2, 2, 544224, 497097, 158870, true), (181, 1, 2, 1660909, 498581, 486301, false)] && checkNM1 1774159 1774158 1 0 [2, 3] [(2, 1, 3, 1774158, 887079, 887078, true), (3, 1, 3, 787981, 262661, 116659, false), (295693, 1, 2, 64, 112645, 4, false)]) && (checkNM1 1793303 1793302 1 0 [2, 5] [(2, 1, 5, 1793302, 896651, 896650, true), (7, 2, 2, 1502680, 188923, 158306, false), (29, 1, 2, 132159, 622767, 45895, true), (631, 1, 2, 48842, 424634, 11565, false)] && checkNM1 1875073 1875072 1 0 [2, 5, 13] [(2, 7, 5, 1875072, 937536, 937535, true), (3, 1, 13, 578518, 192840, 59497, false), (19, 1, 2, 1498173, 697586, 557367, true), (257, 1, 2, 721271, 304597, 117167, false)])) && ((checkNM1 1992623 1992622 1 0 [2, 5] [(2, 1, 5, 1992622, 996311, 996310, true), (996311, 1, 2, 4, 664208, 1, true)] && checkNM1 2003201 2003200 1 0 [2, 3] [(2, 8, 3, 2003200, 1001600, 1001599, true), (5, 2, 2, 57294, 868964, 24853, false), (313, 1, 2, 91494, 975535, 44556, false)]) && (checkNM1 2018591 2018590 1 0 [2, 3, 7] [(2, 1, 7, 2018590, 1009295, 1009294, true), (5, 1, 2, 1230143, 590734, 359997, true), (7, 1, 3, 1233891, 813069, 496999, true), (28837, 1, 2, 1491899, 95320, 70449, true)] && (checkNM1 2022263 2022262 1 0 [2, 5] [(2, 1, 5, 2022262, 1011131, 1011130, true), (11, 1, 2, 1545293, 853290, 652033, true), (91921, 1, 2, 149778, 480611, 35596, false)] && checkNM1 2022491 2022490 1 0 [2] [(2, 1, 2, 2022490, 1011245, 1011244, true), (5, 1, 2, 542753, 29047, 7795, false), (17, 1, 2, 1568598, 970305, 752546, false), (11897, 1, 2, 1729134, 908507, 776730, true)])))) && (((checkNM1 2049149 2049148 1 0 [2] [(2, 2, 2, 2049148, 1024574, 1024573, true), (512287, 1, 2, 16, 136610, 1, true)] && checkNM1 2168501 2168500 1 0 [2] [(2, 2, 2, 2168500, 1084250, 1084249, true), (5, 3, 2, 1514055, 587438, 410151, true), (4337, 1, 2, 1803212, 137730, 114529, true)]) && (checkNM1 2196737 2196736 1 0 [2, 3] [(2, 8, 3, 2196736, 1098368, 1098367, true), (8581, 1, 2, 130617, 194268, 11551, true)] && checkNM1 2199803 2199802 1 0 [2] [(2, 1, 2, 2199802, 1099901, 1099900, true), (11, 1, 2, 1564089, 293051, 208363, false), (99991, 1, 2, 1994501, 591688, 536467, false)])) && ((checkNM1 2215639 2215638 1 0 [2, 3] [(2, 1, 3, 2215638, 1107819, 1107818, true), (3, 2, 2, 1476596, 246347, 164176, true), (123091, 1, 2, 262144, 701873, 83042, true)] && checkNM1 2305409 2305408 1 0 [2, 3] [(2, 7, 3, 2305408, 1152704, 1152703, true), (7, 1, 2, 293207, 965901, 122845, true), (31, 1, 2, 1028392, 714423, 318688, true), (83, 1, 2, 502907, 776793, 169451, false)]) && (checkNM1 2312407 2312406 1 0 [2, 3] [(2, 1, 3, 2312406, 1156203, 1156202, true), (3, 2, 2, 1830012, 931600, 737257, true), (128467, 1, 2, 262144, 1145993, 129914, true)] && (checkNM1 2361379 2361378 1 0 [2] [(2, 1, 2, 2361378, 1180689, 1180688, true), (3, 1, 2, 437235, 932872, 172731, false), (103, 1, 2, 314007, 532932, 70867, false), (3821, 1, 2, 223065, 575069, 54323, false)] && checkNM1 2400473 2400472 1 0 [2, 3] [(2, 3, 3, 2400472, 1200236, 1200235, true), (61, 1, 2, 754465, 645836, 202985, false), (4919, 1, 2, 2074849, 1096842, 948055, true)]))))) = true := by decide +kernel
private theorem nm1_ok_2 : ((((checkNM1 2433713 2433712 1 0 [2, 3] [(2, 4, 3, 2433712, 1216856, 1216855, true), (37, 1, 2, 1629407, 245923, 164649, true), (4111, 1, 2, 1287190, 873102, 461783, false)] && checkNM1 2458109 2458108 1 0 [2] [(2, 2, 2, 2458108, 1229054, 1229053, true), (614527, 1, 2, 16, 163874, 1, true)]) && (checkNM1 2521591 2521590 1 0 [2, 3] [(2, 1, 3, 2521590, 1260795, 1260794, true), (3, 1, 2, 1851488, 223367, 164008, true), (5, 1, 2, 210471, 355601, 29681, false), (84053, 1, 2, 2065649, 914733, 749335, false)] && checkNM1 2555873 2555872 1 0 [2, 3] [(2, 5, 3, 2555872, 1277936, 1277935, true), (11, 1, 2, 143843, 614030, 34557, false), (53, 1, 2, 1665454, 639594, 416771, false), (137, 1, 2, 2399124, 973221, 913534, true)])) && ((checkNM1 2591401 2591400 1 0 [2, 3, 11] [(2, 3, 11, 2591400, 1295700, 1295699, true), (3, 1, 2, 2254102, 751368, 653569, false), (5, 2, 2, 1521416, 753117, 442156, false), (7, 1, 3, 975856, 357462, 134611, false), (617, 1, 2, 1382619, 1122769, 599043, false)] && checkNM1 2661959 2661958 1 0 [2, 11] [(2, 1, 11, 2661958, 1330979, 1330978, true), (13, 1, 2, 2606401, 1174474, 1149961, true), (43, 1, 2, 2137042, 253737, 203702, false), (2381, 1, 2, 2123957, 558370, 445519, false)]) && (checkNM1 2678743 2678742 1 0 [2, 3] [(2, 1, 3, 2678742, 1339371, 1339370, true), (3, 2, 2, 126745, 42249, 1999, false), (11, 1, 2, 1714707, 631206, 404045, true), (83, 1, 2, 1095908, 167025, 68332, false), (163, 1, 2, 1388248, 114301, 59236, false)] && (checkNM1 2741119 2741118 1 0 [2, 3] [(2, 1, 3, 2741118, 1370559, 1370558, true), (3, 1, 2, 2430287, 103610, 91861, true), (409, 1, 2, 2630487, 1206798, 1158091, false), (1117, 1, 2, 1161898, 107937, 45752, true)] && checkNM1 2782331 2782330 1 0 [2] [(2, 1, 2, 2782330, 1391165, 1391164, true), (5, 1, 2, 599637, 395883, 85319, false), (278233, 1, 2, 1024, 1300053, 478, true)])))) && (((checkNM1 2812819 2812818 1 0 [2] [(2, 1, 2, 2812818, 1406409, 1406408, true), (3, 1, 2, 1359923, 484298, 234145, true), (468803, 1, 2, 64, 1116198, 25, false)] && checkNM1 3551323 3551322 1 0 [2, 5] [(2, 1, 2, 3551322, 1775661, 1775660, true), (3, 1, 5, 2051450, 499957, 288804, true), (591887, 1, 2, 64, 1634736, 29, true)]) && (checkNM1 3803923 3803922 1 0 [2, 3] [(2, 1, 2, 3803922, 1901961, 1901960, true), (3, 6, 3, 2062594, 687532, 372799, false), (2609, 1, 2, 2376724, 1439763, 899576, true)] && checkNM1 3870913 3870912 1 0 [2, 5] [(2, 6, 5, 3870912, 1935456, 1935455, true), (3, 1, 2, 3471188, 133241, 119482, true), (20161, 1, 2, 537717, 994551, 138155, true)])) && ((checkNM1 4055461 4055460 1 0 [2, 3] [(2, 2, 2, 4055460, 2027730, 2027729, true), (3, 1, 3, 3434855, 206868, 175211, true), (5, 1, 2, 1132419, 1491318, 416425, false), (257, 1, 2, 2470128, 645235, 393004, true), (263, 1, 2, 3568912, 942629, 829538, true)] && checkNM1 4098299 4098298 1 0 [2] [(2, 1, 2, 4098298, 2049149, 2049148, true), (2049149, 1, 2, 4, 1366100, 1, true)]) && (checkNM1 4221313 4221312 1 0 [2, 5] [(2, 7, 5, 4221312, 2110656, 2110655, true), (3, 1, 2, 24910, 8304, 49, false), (10993, 1, 2, 2691220, 1484677, 946528, false)] && (checkNM1 4380283 4380282 1 0 [2, 7] [(2, 1, 2, 4380282, 2190141, 2190140, true), (3, 2, 7, 4227672, 1510964, 1458321, true), (37, 1, 2, 3574169, 167454, 136637, true), (6577, 1, 2, 3706433, 2177079, 1842163, false)] && checkNM1 4508039 4508038 1 0 [2, 7] [(2, 1, 7, 4508038, 2254019, 2254018, true), (983, 1, 2, 1764436, 832591, 325874, false), (2293, 1, 2, 2116331, 2191002, 1028581, true)]))))) = true := by decide +kernel
private theorem nm1_ok_3 : ((((checkNM1 4542977 4542976 1 0 [2, 3] [(2, 9, 3, 4542976, 2271488, 2271487, true), (19, 1, 3, 3935496, 1264032, 1095007, true), (467, 1, 2, 3823895, 1557758, 1311189, false)] && checkNM1 4629487 4629486 1 0 [2, 3] [(2, 1, 3, 4629486, 2314743, 2314742, true), (3, 1, 2, 1809362, 940041, 367400, true), (23, 1, 2, 1279940, 420750, 116327, true), (33547, 1, 2, 2281003, 616460, 303737, true)]) && (checkNM1 4645169 4645168 1 0 [2, 3] [(2, 4, 3, 4645168, 2322584, 2322583, true), (11, 1, 2, 2993001, 676787, 436071, true), (26393, 1, 2, 4580860, 1736503, 1712462, false)] && checkNM1 5621989 5621988 1 0 [2] [(2, 2, 2, 5621988, 2810994, 2810993, true), (3, 1, 2, 4231405, 1410469, 1061593, false), (468499, 1, 2, 4096, 138662, 101, true)])) && ((checkNM1 5746001 5746000 1 0 [3, 5] [(2, 4, 3, 5746000, 2873000, 2872999, true), (5, 3, 5, 703902, 1306444, 160043, true), (13, 2, 3, 2844424, 1901393, 941240, false), (17, 1, 3, 2804014, 37564, 18331, true)] && checkNM1 5822459 5822458 1 0 [2] [(2, 1, 2, 5822458, 2911229, 2911228, true), (43, 1, 2, 3325573, 2281789, 1303273, true), (79, 1, 2, 897704, 2193147, 338138, false), (857, 1, 2, 4299325, 1684040, 1243501, true)]) && (checkNM1 5839147 5839146 1 0 [2] [(2, 1, 2, 5839146, 2919573, 2919572, true), (3, 2, 2, 684618, 2174589, 254962, false), (324397, 1, 2, 262144, 2490686, 111817, false)] && (checkNM1 5855897 5855896 1 0 [2, 3] [(2, 3, 3, 5855896, 2927948, 2927947, true), (107, 1, 2, 3657853, 106094, 66271, true), (6841, 1, 2, 3775380, 577, 372, false)] && checkNM1 6173183 6173182 1 0 [2, 5] [(2, 1, 5, 6173182, 3086591, 3086590, true), (151, 1, 2, 4655635, 379369, 286109, false), (20441, 1, 2, 2434779, 1493116, 588903, false)])))) && (((checkNM1 6811397 6811396 1 0 [2] [(2, 2, 2, 6811396, 3405698, 3405697, true), (1702849, 1, 2, 16, 3178652, 7, true)] && checkNM1 6860437 6860436 1 0 [2, 3] [(2, 2, 2, 6860436, 3430218, 3430217, true), (3, 1, 3, 1851638, 1669599, 450626, true), (11, 1, 2, 1058665, 2978420, 459613, false), (51973, 1, 2, 4008473, 2364431, 1381509, false)]) && (checkNM1 7018813 7018812 1 0 [2, 3] [(2, 2, 2, 7018812, 3509406, 3509405, true), (3, 6, 2, 1853939, 1721624, 454747, true), (29, 1, 3, 5680650, 491199, 397550, true), (83, 1, 2, 1985995, 1878040, 531397, false)] && checkNM1 7128167 7128166 1 0 [2, 5] [(2, 1, 5, 7128166, 3564083, 3564082, true), (719, 1, 2, 2506465, 3223431, 1133449, true), (4957, 1, 2, 940643, 1601826, 211379, false)])) && ((checkNM1 7301183 7301182 1 0 [2, 5] [(2, 1, 5, 7301182, 3650591, 3650590, true), (7, 1, 2, 2157378, 573217, 169376, true), (31, 1, 2, 7104413, 1930275, 1878253, true), (16823, 1, 2, 1964795, 1096552, 295089, true)] && checkNM1 7932517 7932516 1 0 [2] [(2, 2, 2, 7932516, 3966258, 3966257, true), (3, 1, 2, 5643757, 1881253, 1338457, false), (23, 1, 2, 986901, 206194, 25653, false), (41, 1, 2, 3505081, 411411, 181787, true), (701, 1, 2, 2054832, 527411, 136620, true)]) && (checkNM1 9016079 9016078 1 0 [2, 7] [(2, 1, 7, 9016078, 4508039, 4508038, true), (4508039, 1, 2, 4, 3005360, 1, true)] && (checkNM1 9095521 9095520 1 0 [2, 11] [(2, 5, 11, 9095520, 4547760, 4547759, true), (3, 1, 2, 2238092, 2285809, 562458, true), (5, 1, 2, 4034559, 3002615, 1331889, true), (7, 1, 2, 2341809, 2069323, 532785, false), (2707, 1, 2, 974048, 556154, 59559, false)] && checkNM1 9370807 9370806 1 0 [2, 3] [(2, 1, 3, 9370806, 4685403, 4685402, true), (3, 1, 2, 7768933, 2589645, 2146963, false), (1561801, 1, 2, 64, 4611032, 31, false)]))))) = true := by decide +kernel
private theorem nm1_ok_4 : ((((checkNM1 10211809 10211808 1 0 [2, 7] [(2, 5, 7, 10211808, 5105904, 5105903, true), (3, 1, 2, 9749021, 154262, 147271, true), (106373, 1, 2, 2711747, 1156848, 307201, false)] && checkNM1 10548103 10548102 1 0 [2, 3] [(2, 1, 3, 10548102, 5274051, 5274050, true), (3, 1, 2, 4006927, 1335643, 507373, false), (89, 1, 2, 8465788, 2294077, 1841200, false), (19753, 1, 2, 8396272, 2115398, 1683853, false)]) && (checkNM1 10789973 10789972 1 0 [2] [(2, 2, 2, 10789972, 5394986, 5394985, true), (29, 1, 2, 7954991, 2731185, 2013587, false), (191, 1, 2, 10617570, 1366427, 1344594, true), (487, 1, 2, 1681537, 1206571, 188035, true)] && checkNM1 11378501 11378500 1 0 [2] [(2, 2, 2, 11378500, 5689250, 5689249, true), (5, 3, 2, 10756950, 4334178, 4097423, false), (7, 1, 2, 8244751, 1961800, 1421501, false), (3251, 1, 2, 1172717, 4129475, 425601, false)])) && ((checkNM1 11700589 11700588 1 0 [2] [(2, 2, 2, 11700588, 5850294, 5850293, true), (3, 1, 2, 5888956, 1962986, 987979, false), (975049, 1, 2, 4096, 5431702, 1901, true)] && checkNM1 13640351 13640350 1 0 [2, 7] [(2, 1, 7, 13640350, 6820175, 6820174, true), (5, 2, 2, 9603794, 6673464, 4698601, true), (272807, 1, 2, 5170817, 5537834, 2099295, false)]) && (checkNM1 14603411 14603410 1 0 [2] [(2, 1, 2, 14603410, 7301705, 7301704, true), (5, 1, 2, 14113967, 1308368, 1264517, true), (1460341, 1, 2, 1024, 3226169, 226, true)] && (checkNM1 15743209 15743208 1 0 [2, 5, 7] [(2, 3, 7, 15743208, 7871604, 7871603, true), (3, 1, 5, 14524405, 4841469, 4466653, false), (13, 1, 2, 15266558, 7221434, 7002793, true), (50459, 1, 2, 12056109, 855823, 655387, true)] && checkNM1 16307443 16307442 1 0 [2, 3] [(2, 1, 2, 16307442, 8153721, 8153720, true), (3, 2, 3, 7776988, 2592330, 1236277, false), (107, 1, 2, 9180025, 5782105, 3254947, false), (8467, 1, 2, 9352356, 5785552, 3318027, false)])))) && (((checkNM1 16949423 16949422 1 0 [2, 5] [(2, 1, 5, 16949422, 8474711, 8474710, true), (7, 1, 2, 11396750, 5546700, 3729587, false), (47, 1, 2, 4080832, 8369038, 2014973, false), (25759, 1, 2, 9744376, 6568454, 3776263, true)] && checkNM1 17010391 17010390 1 0 [2, 3] [(2, 1, 3, 17010390, 8505195, 8505194, true), (3, 1, 2, 990646, 330216, 19231, false), (5, 1, 2, 10748818, 3410647, 2155178, true), (567013, 1, 2, 2087191, 8374031, 1027501, false)]) && (checkNM1 17366953 17366952 1 0 [2, 5] [(2, 3, 5, 17366952, 8683476, 8683475, true), (3, 1, 2, 3228935, 4712672, 876199, true), (723623, 1, 2, 16777216, 5392302, 5209193, true)] && checkNM1 17447407 17447406 1 0 [2, 3, 5] [(2, 1, 3, 17447406, 8723703, 8723702, true), (3, 1, 5, 8653528, 2884510, 1430653, false), (17, 1, 2, 6803596, 7233686, 2820767, true), (171053, 1, 2, 4689831, 948247, 254887, true)])) && ((checkNM1 17525401 17525400 1 0 [2, 7] [(2, 3, 7, 17525400, 8762700, 8762699, true), (3, 1, 2, 5387071, 1795691, 551971, false), (5, 2, 2, 2558816, 53669, 7836, false), (29209, 1, 2, 8730362, 5819401, 2898962, false)] && checkNM1 17626949 17626948 1 0 [2] [(2, 2, 2, 17626948, 8813474, 8813473, true), (37, 1, 2, 16773830, 1501923, 1429232, false), (119101, 1, 2, 3693377, 7601071, 1592653, false)]) && (checkNM1 17666801 17666800 1 0 [2, 3] [(2, 4, 3, 17666800, 8833400, 8833399, true), (5, 2, 2, 4720288, 3067893, 819692, false), (29, 1, 2, 9435085, 7739516, 4133345, false), (1523, 1, 2, 2001430, 6395141, 724490, false)] && (checkNM1 18336011 18336010 1 0 [2] [(2, 1, 2, 18336010, 9168005, 9168004, true), (5, 1, 2, 9386668, 3529486, 1806833, false), (7, 1, 2, 5368310, 1966646, 575783, true), (11, 1, 2, 6235798, 3867507, 1315280, false), (23813, 1, 2, 223591, 4744204, 57851, false)] && checkNM1 19447399 19447398 1 0 [2, 3, 5] [(2, 1, 3, 19447398, 9723699, 9723698, true), (3, 3, 5, 12248702, 2399565, 1511336, true), (83, 1, 2, 1040120, 9196969, 491888, false), (4339, 1, 2, 5657636, 6044348, 1758421, true)]))))) = true := by decide +kernel
private theorem nm1_ok_5 : ((((checkNM1 19858757 19858756 1 0 [2] [(2, 2, 2, 19858756, 9929378, 9929377, true), (431, 1, 2, 14894789, 3308644, 2481603, true), (11519, 1, 2, 10399836, 4652402, 2436417, true)] && checkNM1 20440201 20440200 1 0 [2, 3, 7] [(2, 3, 7, 20440200, 10220100, 10220099, true), (3, 1, 3, 5114125, 1704709, 426517, false), (5, 2, 2, 17847005, 2265206, 1977825, false), (11, 1, 3, 16171691, 383749, 303611, false), (19, 1, 2, 1549858, 4763758, 361207, false), (163, 1, 2, 10444711, 1776202, 907619, true)]) && (checkNM1 21377371 21377370 1 0 [2] [(2, 1, 2, 21377370, 10688685, 10688684, true), (3, 1, 2, 21147723, 7202339, 7124967, true), (5, 1, 2, 14182811, 192209, 127521, false), (7, 1, 2, 20417876, 5642736, 5389469, true), (101797, 1, 2, 8786744, 7149199, 2938536, true)] && checkNM1 22294117 22294116 1 0 [2] [(2, 2, 2, 22294116, 11147058, 11147057, true), (3, 4, 2, 2422600, 807534, 87751, false), (13, 1, 2, 17018907, 2002443, 1528627, false), (67, 1, 2, 16691415, 763611, 571709, true), (79, 1, 2, 15907548, 10333909, 7373566, true)])) && ((checkNM1 24082831 24082830 1 0 [2, 3] [(2, 1, 3, 24082830, 12041415, 12041414, true), (3, 2, 2, 4037183, 6681882, 1120133, true), (5, 1, 3, 13666287, 5507760, 3125489, true), (267587, 1, 2, 9072180, 1559744, 587567, false)] && checkNM1 25370497 25370496 1 0 [2, 5] [(2, 7, 5, 25370496, 12685248, 12685247, true), (3, 4, 5, 22140468, 9533508, 8319755, true), (2447, 1, 2, 1671996, 1456805, 96008, false)]) && (checkNM1 25519933 25519932 1 0 [2] [(2, 2, 2, 25519932, 12759966, 12759965, true), (3, 2, 2, 20818062, 10073934, 8217881, true), (163, 1, 2, 4282148, 5275478, 885205, true), (4349, 1, 2, 11172617, 7515263, 3290179, true)] && (checkNM1 25774781 25774780 1 0 [2] [(2, 2, 2, 25774780, 12887390, 12887389, true), (5, 1, 2, 23080324, 2282077, 2043512, false), (167, 1, 2, 14784328, 10334029, 5927564, false), (7717, 1, 2, 21785626, 3740544, 3161621, false)] && checkNM1 26281699 26281698 1 0 [2] [(2, 1, 2, 26281698, 13140849, 13140848, true), (3, 1, 2, 11182022, 5033225, 2141476, true), (4380283, 1, 2, 64, 9594906, 23, true)])))) && (((checkNM1 26531423 26531422 1 0 [2, 5] [(2, 1, 5, 26531422, 13265711, 13265710, true), (71, 1, 2, 23584443, 9517847, 8460651, true), (186841, 1, 2, 10249445, 4218883, 1629811, false)] && checkNM1 27449453 27449452 1 0 [2] [(2, 2, 2, 27449452, 13724726, 13724725, true), (19, 1, 2, 10021566, 6861067, 2504918, true), (71, 1, 2, 1030676, 4908583, 184308, true), (5087, 1, 2, 8395033, 11338922, 3467851, true)]) && (checkNM1 28778011 28778010 1 0 [2, 3] [(2, 1, 2, 28778010, 14389005, 14389004, true), (3, 1, 3, 28726277, 17244, 17213, true), (5, 1, 2, 2438844, 5047273, 427740, false), (959267, 1, 2, 8955417, 2855247, 888523, false)] && checkNM1 28805677 28805676 1 0 [2, 5] [(2, 2, 2, 28805676, 14402838, 14402837, true), (3, 1, 5, 24668108, 1379189, 1181086, true), (2400473, 1, 2, 4096, 1990722, 283, false)])) && ((checkNM1 29057033 29057032 1 0 [2, 3] [(2, 3, 3, 29057032, 14528516, 14528515, true), (163, 1, 2, 16799541, 1034879, 598323, true), (22283, 1, 2, 14076339, 2688064, 1302201, false)] && checkNM1 29206823 29206822 1 0 [2, 5] [(2, 1, 5, 29206822, 14603411, 14603410, true), (14603411, 1, 2, 4, 9735608, 1, true)]) && (checkNM1 30442037 30442036 1 0 [2] [(2, 2, 2, 30442036, 15221018, 15221017, true), (17, 1, 2, 1453867, 10132207, 483899, false), (447677, 1, 2, 11587388, 4861489, 1850466, true)] && (checkNM1 31843351 31843350 1 0 [2, 3] [(2, 1, 3, 31843350, 15921675, 15921674, true), (3, 2, 2, 1510836, 11118063, 527506, false), (5, 2, 2, 15278413, 7327802, 3515873, true), (7, 1, 2, 20557886, 1500921, 968986, false), (11, 1, 2, 27537379, 129822, 112267, false), (919, 1, 2, 11585200, 13621975, 4955926, false)] && checkNM1 32534239 32534238 1 0 [2, 3] [(2, 1, 3, 32534238, 16267119, 16267118, true), (3, 1, 2, 3306592, 1102198, 112021, false), (11, 2, 2, 11557332, 15316913, 5441118, true), (41, 1, 2, 30245634, 7197588, 6691277, true), (1093, 1, 2, 31114328, 3207227, 3067252, true)]))))) = true := by decide +kernel
private theorem nm1_ok_6 : ((((checkNM1 33898847 33898846 1 0 [2, 5] [(2, 1, 5, 33898846, 16949423, 16949422, true), (16949423, 1, 2, 4, 11299616, 1, true)] && checkNM1 37213849 37213848 1 0 [2, 5, 11] [(2, 3, 11, 37213848, 18606924, 18606923, true), (3, 2, 5, 27915885, 15503937, 11630243, true), (7, 1, 2, 33088410, 16694481, 14843770, false), (47, 1, 2, 14840008, 12769841, 5092312, false), (1571, 1, 2, 21498482, 1534290, 886361, true)]) && (checkNM1 39045667 39045666 1 0 [2] [(2, 1, 2, 39045666, 19522833, 19522832, true), (3, 1, 2, 35552960, 1164235, 1060092, true), (11, 1, 2, 12888096, 10576920, 3491203, false), (591601, 1, 2, 4469130, 3112153, 356214, false)] && checkNM1 40791521 40791520 1 0 [2, 3] [(2, 5, 3, 40791520, 20395760, 20395759, true), (5, 1, 2, 15756393, 14058566, 5430351, true), (7, 2, 2, 22107518, 12122858, 6570147, false), (11, 2, 2, 34601876, 12385192, 10505881, false), (43, 1, 2, 12765561, 8086621, 2530679, true)])) && ((checkNM1 41321843 41321842 1 0 [2] [(2, 1, 2, 41321842, 20660921, 20660920, true), (2423, 1, 2, 6010206, 17450341, 2538128, true), (8527, 1, 2, 10430792, 18353640, 4632973, true)] && checkNM1 41931041 41931040 1 0 [2, 3] [(2, 5, 3, 41931040, 20965520, 20965519, true), (5, 1, 3, 32083779, 9091141, 6956139, false), (262069, 1, 2, 1282426, 14735217, 450664, true)]) && (checkNM1 42998951 42998950 1 0 [2, 7] [(2, 1, 7, 42998950, 21499475, 21499474, true), (5, 2, 2, 3227127, 2771452, 208001, true), (17, 1, 2, 12097341, 12799625, 3601051, false), (50587, 1, 2, 32859945, 3446097, 2633519, false)] && (checkNM1 48036493 48036492 1 0 [2] [(2, 2, 2, 48036492, 24018246, 24018245, true), (3, 2, 2, 43125375, 17649203, 15844797, true), (7, 1, 2, 43833742, 17565695, 16028858, true), (17, 1, 2, 20124104, 3664757, 1535290, true), (11213, 1, 2, 44296339, 8198385, 7560053, true)] && checkNM1 48544627 48544626 1 0 [2] [(2, 1, 2, 48544626, 24272313, 24272312, true), (3, 1, 2, 36046605, 20347549, 15108985, true), (13, 1, 2, 15030778, 17323251, 5363764, false), (622367, 1, 2, 15447111, 10981174, 3494257, true)])))) && (((checkNM1 49326833 49326832 1 0 [2, 3] [(2, 4, 3, 49326832, 24663416, 24663415, true), (59, 1, 2, 22352844, 12290957, 5569744, false), (52253, 1, 2, 15815683, 19667446, 6305981, false)] && checkNM1 51200707 51200706 1 0 [2] [(2, 1, 2, 51200706, 25600353, 25600352, true), (3, 1, 2, 21135065, 10021880, 4136917, true), (19, 1, 2, 29188270, 12499774, 7125815, true), (449129, 1, 2, 8175055, 17261351, 2756065, false)]) && (checkNM1 52483367 52483366 1 0 [2, 5] [(2, 1, 5, 52483366, 26241683, 26241682, true), (13, 1, 2, 14707787, 2732811, 765835, true), (2018591, 1, 2, 14625497, 3643514, 1015335, false)] && checkNM1 52635749 52635748 1 0 [2] [(2, 2, 2, 52635748, 26317874, 26317873, true), (11, 1, 2, 23033490, 20937811, 9162420, false), (1196267, 1, 2, 2834891, 20778485, 1119101, true)])) && ((checkNM1 57396817 57396816 1 0 [2, 5] [(2, 4, 5, 57396816, 28698408, 28698407, true), (3, 3, 2, 38491419, 25434071, 17056581, true), (132863, 1, 2, 54673859, 18433298, 17558805, false)] && checkNM1 58413647 58413646 1 0 [2, 5] [(2, 1, 5, 58413646, 29206823, 29206822, true), (29206823, 1, 2, 4, 19471216, 1, true)]) && (checkNM1 58872371 58872370 1 0 [2, 3] [(2, 1, 2, 58872370, 29436185, 29436184, true), (5, 1, 3, 6678660, 4441825, 503894, true), (1279, 1, 2, 47404400, 20076775, 16165944, true), (4603, 1, 2, 43545103, 5661178, 4187305, true)] && (checkNM1 67068539 67068538 1 0 [2] [(2, 1, 2, 67068538, 33534269, 33534268, true), (41, 2, 2, 54612994, 22861540, 18615839, false), (19949, 1, 2, 2402690, 28609872, 1024931, false)] && checkNM1 69467813 69467812 1 0 [2] [(2, 2, 2, 69467812, 34733906, 34733905, true), (17366953, 1, 2, 16, 9262375, 2, false)]))))) = true := by decide +kernel
private theorem nm1_ok_7 : ((((checkNM1 80980721 80980720 1 0 [2, 3] [(2, 4, 3, 80980720, 40490360, 40490359, true), (5, 1, 2, 72046653, 13678421, 12169371, true), (1012259, 1, 2, 35256546, 35696327, 15541096, false)] && checkNM1 81318779 81318778 1 0 [2] [(2, 1, 2, 81318778, 40659389, 40659388, true), (157, 1, 2, 79637214, 34235579, 33527632, false), (258977, 1, 2, 80059362, 38953747, 38350454, true)]) && (checkNM1 81583043 81583042 1 0 [2] [(2, 1, 2, 81583042, 40791521, 40791520, true), (40791521, 1, 2, 4, 27194348, 1, true)] && checkNM1 89176469 89176468 1 0 [2] [(2, 2, 2, 89176468, 44588234, 44588233, true), (22294117, 1, 2, 16, 5945098, 1, true)])) && ((checkNM1 101803399 101803398 1 0 [2, 3] [(2, 1, 3, 101803398, 50901699, 50901698, true), (3, 1, 2, 47721177, 49841526, 23363623, false), (29, 1, 2, 11356740, 38055661, 4245322, true), (585077, 1, 2, 5080443, 46947222, 2342875, false)] && checkNM1 105152407 105152406 1 0 [2, 3] [(2, 1, 3, 105152406, 52576203, 52576202, true), (3, 1, 2, 102769216, 34256406, 33480013, false), (17525401, 1, 2, 64, 38388974, 23, true)]) && (checkNM1 106401179 106401178 1 0 [2] [(2, 1, 2, 106401178, 53200589, 53200588, true), (13, 1, 2, 29899058, 17974459, 5050878, true), (19, 1, 2, 23335920, 34822802, 7637341, false), (43, 1, 2, 58346479, 43696671, 23961641, false), (5009, 1, 2, 99735212, 39939405, 37437226, true)] && (checkNM1 109146253 109146252 1 0 [2, 3] [(2, 2, 2, 109146252, 54573126, 54573125, true), (3, 1, 3, 62977859, 15389464, 8879787, true), (9095521, 1, 2, 4096, 36168856, 1357, false)] && checkNM1 113246729 113246728 1 0 [2, 3] [(2, 3, 3, 113246728, 56623364, 56623363, true), (7, 1, 2, 101855612, 27654692, 24872997, false), (2022263, 1, 2, 107936669, 29878260, 28477289, false)])))) && (((checkNM1 116899333 116899332 1 0 [2] [(2, 2, 2, 116899332, 58449666, 58449665, true), (3, 1, 2, 90199282, 30066428, 23199193, false), (11, 1, 2, 24014269, 29701431, 6101473, false), (167, 1, 2, 50127328, 2624172, 1125265, false), (5303, 1, 2, 81155093, 29489509, 20472519, true)] && checkNM1 121020989 121020988 1 0 [2] [(2, 2, 2, 121020988, 60510494, 60510493, true), (11, 1, 2, 100645820, 17541993, 14588612, false), (283, 1, 2, 90406755, 21734628, 16236499, true), (9719, 1, 2, 79946717, 113940, 75269, false)]) && (checkNM1 124198463 124198462 1 0 [2, 5] [(2, 1, 5, 124198462, 62099231, 62099230, true), (31, 1, 2, 97897207, 11602557, 9145507, true), (2003201, 1, 2, 49811705, 29412738, 11796431, false)] && checkNM1 130434581 130434580 1 0 [2] [(2, 2, 2, 130434580, 65217290, 65217289, true), (5, 1, 2, 16696352, 50839520, 6507741, false), (281, 1, 2, 84537259, 1817773, 1178135, false), (23209, 1, 2, 130323603, 49975300, 49932779, true)])) && ((checkNM1 130682161 130682160 1 0 [2, 3, 29] [(2, 4, 29, 130682160, 65341080, 65341079, true), (3, 4, 2, 8390699, 40763820, 2617319, true), (5, 1, 3, 69964110, 27283542, 14606957, true), (7, 1, 2, 31260059, 20389569, 4877323, false), (43, 1, 2, 64796772, 28463989, 14113438, true), (67, 1, 2, 42302104, 43316570, 14021669, true)] && checkNM1 136216133 136216132 1 0 [2] [(2, 2, 2, 136216132, 68108066, 68108065, true), (13, 1, 2, 135576623, 8924506, 8882607, true), (29, 1, 2, 115187119, 34291132, 28997275, true), (59, 1, 2, 78742766, 47613352, 27523957, false), (1531, 1, 2, 130390273, 38669026, 37015181, false)]) && (checkNM1 137771393 137771392 1 0 [2, 3] [(2, 7, 3, 137771392, 68885696, 68885695, true), (11, 1, 3, 106263063, 11246812, 8674665, false), (97849, 1, 2, 88491025, 66715496, 42851585, false)] && (checkNM1 141334409 141334408 1 0 [2, 3] [(2, 3, 3, 141334408, 70667204, 70667203, true), (17666801, 1, 2, 256, 49328480, 89, false)] && checkNM1 141529517 141529516 1 0 [2] [(2, 2, 2, 141529516, 70764758, 70764757, true), (61, 1, 2, 110905728, 66970379, 52479502, false), (211, 1, 2, 22113579, 27075400, 4230453, false), (2749, 1, 2, 137631517, 5380916, 5232715, true)]))))) = true := by decide +kernel
private theorem nm1_ok_8 : ((((checkNM1 151342759 151342758 1 0 [2, 3] [(2, 1, 3, 151342758, 75671379, 75671378, true), (3, 2, 2, 65116847, 28741970, 12366541, true), (7, 1, 2, 83919286, 50772536, 28153279, false), (919, 1, 2, 100188334, 26932275, 17829064, false), (1307, 1, 2, 30255818, 53985113, 10792480, true)] && checkNM1 159526009 159526008 1 0 [2, 3, 7] [(2, 3, 7, 159526008, 79763004, 79763003, true), (3, 2, 3, 157680549, 53790489, 53168219, true), (2215639, 1, 2, 143633752, 70963720, 63894191, true)]) && (checkNM1 177742451 177742450 1 0 [2] [(2, 1, 2, 177742450, 88871225, 88871224, true), (5, 2, 2, 83689134, 88051205, 41458464, true), (29, 1, 2, 114585888, 35917363, 23154980, true), (37, 1, 2, 171766700, 87521118, 84578633, false), (3313, 1, 2, 52364443, 51308389, 15115889, false)] && checkNM1 178352939 178352938 1 0 [2] [(2, 1, 2, 178352938, 89176469, 89176468, true), (89176469, 1, 2, 4, 59450980, 1, true)])) && ((checkNM1 180675917 180675916 1 0 [2] [(2, 2, 2, 180675916, 90337958, 90337957, true), (29, 1, 2, 62998871, 75596455, 26359303, false), (1557551, 1, 2, 100422372, 51227509, 28473014, true)] && checkNM1 194827793 194827792 1 0 [2, 3] [(2, 4, 3, 194827792, 97413896, 97413895, true), (37, 1, 2, 11245720, 59887170, 3456767, false), (329101, 1, 2, 74263623, 16036035, 6112547, false)]) && (checkNM1 197803997 197803996 1 0 [2] [(2, 2, 2, 197803996, 98901998, 98901997, true), (13, 1, 2, 72281141, 54068473, 19757593, false), (3803923, 1, 2, 3910469, 15178350, 300067, true)] && (checkNM1 198204119 198204118 1 0 [2, 7] [(2, 1, 7, 198204118, 99102059, 99102058, true), (7, 2, 2, 56535292, 49218217, 14038892, false), (2022491, 1, 2, 150504009, 92781322, 70452425, true)] && checkNM1 207178897 207178896 1 0 [2, 5] [(2, 4, 5, 207178896, 103589448, 103589447, true), (3, 1, 2, 3176708, 68000729, 1042666, true), (179, 1, 2, 163431620, 15565701, 12278894, true), (24113, 1, 2, 165637483, 2838728, 2269535, true)])))) && (((checkNM1 215910043 215910042 1 0 [2] [(2, 1, 2, 215910042, 107955021, 107955020, true), (3, 1, 2, 940752, 72283599, 314950, false), (103, 1, 2, 128829862, 101160063, 60360494, true), (349369, 1, 2, 118660469, 29698655, 16321873, true)] && checkNM1 253027657 253027656 1 0 [2, 5] [(2, 3, 5, 253027656, 126513828, 126513827, true), (3, 2, 2, 141069300, 121662004, 67829635, true), (7, 1, 2, 135886720, 73925689, 39701270, true), (502039, 1, 2, 40839091, 21979244, 3547487, true)]) && (checkNM1 258833087 258833086 1 0 [2, 5] [(2, 1, 5, 258833086, 129416543, 129416542, true), (19, 1, 2, 161035368, 32653807, 20315864, true), (6811397, 1, 2, 256001637, 107470747, 106295093, true)] && checkNM1 264386093 264386092 1 0 [2] [(2, 2, 2, 264386092, 132193046, 132193045, true), (47, 1, 2, 216999883, 106796012, 87654845, false), (313, 1, 2, 27322749, 121985412, 12606475, true), (4493, 1, 2, 95361962, 108010574, 38958555, false)])) && ((checkNM1 280304179 280304178 1 0 [2] [(2, 1, 2, 280304178, 140152089, 140152088, true), (3, 1, 2, 176161784, 34714131, 21816668, true), (7, 1, 2, 259549015, 137695460, 127499779, false), (11, 1, 2, 44618388, 47275103, 7525178, false), (739, 1, 2, 279149964, 97874150, 97471131, true), (821, 1, 2, 167606896, 38304718, 22904171, true)] && checkNM1 300483343 300483342 1 0 [2, 3] [(2, 1, 3, 300483342, 150241671, 150241670, true), (3, 2, 2, 178749648, 140739012, 83721941, true), (41, 1, 2, 21997421, 74370796, 5444447, false), (59, 1, 2, 104490980, 132599440, 46110527, false), (67, 1, 2, 35702149, 120214427, 14283365, true), (103, 1, 2, 114683128, 8927843, 3407420, true)]) && (checkNM1 321349607 321349606 1 0 [2, 5] [(2, 1, 5, 321349606, 160674803, 160674802, true), (17, 1, 2, 130320384, 85096075, 34509932, true), (23, 1, 2, 35377659, 71152830, 7833277, true), (83, 1, 2, 227511426, 82127952, 58145543, false), (4951, 1, 2, 216502517, 16316330, 10992783, false)] && (checkNM1 344592593 344592592 1 0 [2, 3] [(2, 4, 3, 344592592, 172296296, 172296295, true), (2221, 1, 2, 103970164, 10815093, 3263120, false), (9697, 1, 2, 122074370, 51247985, 18154962, false)] && checkNM1 348635249 348635248 1 0 [2, 3] [(2, 4, 3, 348635248, 174317624, 174317623, true), (13, 1, 2, 334028086, 75600730, 72433201, true), (59, 1, 2, 100126081, 78475463, 22537711, true), (28409, 1, 2, 109997179, 52589544, 16592417, false)]))))) = true := by decide +kernel
private theorem nm1_ok_9 : ((((checkNM1 384292343 384292342 1 0 [2, 5] [(2, 1, 5, 384292342, 192146171, 192146170, true), (7, 1, 2, 317159599, 125406769, 103499227, true), (27449453, 1, 2, 16384, 31572819, 1346, false)] && checkNM1 436585013 436585012 1 0 [2] [(2, 2, 2, 436585012, 218292506, 218292505, true), (109146253, 1, 2, 16, 58211335, 2, false)]) && (checkNM1 473758979 473758978 1 0 [2, 3] [(2, 1, 2, 473758978, 236879489, 236879488, true), (7, 1, 3, 77947399, 152018942, 25011623, false), (11, 1, 2, 449270277, 200346201, 189990263, false), (107, 1, 2, 261732655, 37468887, 20700043, true), (28751, 1, 2, 268530483, 28307319, 16044821, false)] && checkNM1 493496453 493496452 1 0 [2] [(2, 2, 2, 493496452, 246748226, 246748225, true), (6131, 1, 2, 325878129, 191183773, 126247331, true), (20123, 1, 2, 190883881, 223468488, 86437363, true)])) && ((checkNM1 575882159 575882158 1 0 [2, 13] [(2, 1, 13, 575882158, 287941079, 287941078, true), (263, 1, 2, 77081107, 32980174, 4414355, false), (1094833, 1, 2, 82066508, 20550872, 2928617, true)] && checkNM1 589482653 589482652 1 0 [2] [(2, 2, 2, 589482652, 294741326, 294741325, true), (11, 1, 2, 388266649, 257985848, 169924085, false), (29, 1, 2, 298803453, 84567323, 42866415, true), (461977, 1, 2, 113270710, 116691865, 22422662, false)]) && (checkNM1 624744053 624744052 1 0 [2] [(2, 2, 2, 624744052, 312372026, 312372025, true), (71, 1, 2, 66410306, 239984782, 25510387, false), (2199803, 1, 2, 980749, 1319243, 2071, true)] && (checkNM1 629728361 629728360 1 0 [2, 3] [(2, 3, 3, 629728360, 314864180, 314864179, true), (5, 1, 2, 458331646, 176484626, 128449811, false), (15743209, 1, 2, 5909470, 17655291, 165680, false)] && checkNM1 647736623 647736622 1 0 [2, 3, 5] [(2, 1, 5, 647736622, 323868311, 323868310, true), (13, 1, 3, 427512865, 141166443, 93171311, false), (971, 1, 2, 149517825, 181877599, 41983025, true), (25657, 1, 2, 359127577, 59845747, 33180551, false)])))) && (((checkNM1 664612733 664612732 1 0 [2] [(2, 2, 2, 664612732, 332306366, 332306365, true), (7, 1, 2, 268137098, 44191512, 17829005, false), (73, 1, 2, 269777234, 3236745, 1313848, true), (325153, 1, 2, 422145983, 121126152, 76936411, true)] && checkNM1 689185187 689185186 1 0 [2] [(2, 1, 2, 689185186, 344592593, 344592592, true), (344592593, 1, 2, 4, 229728396, 1, true)]) && (checkNM1 690575663 690575662 1 0 [2, 3, 5] [(2, 1, 5, 690575662, 345287831, 345287830, true), (7, 1, 3, 434979039, 255859438, 161160461, true), (49326833, 1, 2, 16384, 233521893, 5540, false)] && checkNM1 699956909 699956908 1 0 [2] [(2, 2, 2, 699956908, 349978454, 349978453, true), (7, 1, 2, 82630683, 54227204, 6401581, false), (71, 1, 2, 232757847, 88509026, 29432055, true), (379, 1, 2, 447012432, 139037658, 88793411, false), (929, 1, 2, 184028459, 301434935, 79251459, false)])) && ((checkNM1 704680883 704680882 1 0 [2] [(2, 1, 2, 704680882, 352340441, 352340440, true), (113, 1, 2, 491652732, 224300852, 156493711, false), (167, 1, 2, 307651451, 349876711, 152750103, true), (18671, 1, 2, 233632775, 151669658, 50285177, true)] && checkNM1 713444527 713444526 1 0 [2, 3] [(2, 1, 3, 713444526, 356722263, 356722262, true), (3, 2, 2, 10673229, 241372586, 3610967, false), (41, 1, 2, 195865792, 29892369, 8206514, true), (966727, 1, 2, 314345763, 344999632, 152007855, false)]) && (checkNM1 721772321 721772320 1 0 [2, 3] [(2, 5, 3, 721772320, 360886160, 360886159, true), (5, 1, 2, 546991778, 218051567, 165249360, false), (37, 1, 2, 78048912, 188823998, 20418499, false), (121921, 1, 2, 227016378, 252793058, 79510065, true)] && (checkNM1 745791593 745791592 1 0 [2, 3] [(2, 3, 3, 745791592, 372895796, 372895795, true), (7, 1, 2, 709582264, 196885765, 187326658, true), (13, 2, 2, 317988835, 28340487, 12083749, true), (78803, 1, 2, 622105202, 202781500, 169151043, true)] && checkNM1 810007609 810007608 1 0 [2, 7] [(2, 3, 7, 810007608, 405003804, 405003803, true), (3, 1, 2, 619011577, 206337193, 157683841, false), (431, 1, 2, 713419259, 243343623, 214326415, false), (78307, 1, 2, 233004981, 95779896, 27551831, true)]))))) = true := by decide +kernel
private theorem nm1_ok_10 : ((((checkNM1 854228863 854228862 1 0 [2, 3] [(2, 1, 3, 854228862, 427114431, 427114430, true), (3, 3, 2, 459157864, 153052622, 82267549, false), (83, 1, 2, 359303086, 127608267, 53674192, false), (190591, 1, 2, 432267408, 169734242, 85891011, true)] && checkNM1 887106289 887106288 1 0 [2, 7] [(2, 4, 7, 887106288, 443553144, 443553143, true), (3, 1, 2, 141134663, 248657208, 39560255, true), (29, 1, 2, 111958199, 303432752, 38295055, true), (251, 1, 2, 809858412, 67477891, 61602018, false), (2539, 1, 2, 323819953, 4365409, 1593503, true)]) && (checkNM1 933978809 933978808 1 0 [2, 3] [(2, 3, 3, 933978808, 466989404, 466989403, true), (7, 2, 2, 173089821, 75830638, 14053329, false), (61, 1, 2, 483300992, 253422639, 131137250, false), (139, 1, 2, 350749908, 296200065, 111236084, false), (281, 1, 2, 570416977, 113198781, 69134873, false)] && checkNM1 960193307 960193306 1 0 [2] [(2, 1, 2, 960193306, 480096653, 480096652, true), (29, 1, 2, 719925658, 259498334, 194564477, false), (1117, 1, 2, 895780954, 36903005, 34427452, true), (14821, 1, 2, 599137048, 430046765, 268338622, true)])) && ((checkNM1 1111860157 1111860156 1 0 [2] [(2, 2, 2, 1111860156, 555930078, 555930077, true), (3, 1, 2, 668362360, 222787454, 133922191, false), (11, 1, 2, 945383388, 383853945, 326380202, true), (233, 1, 2, 332226191, 159774584, 47740987, true), (36151, 1, 2, 636843716, 430109068, 246354953, false)] && checkNM1 1168966759 1168966758 1 0 [2, 3] [(2, 1, 3, 1168966758, 584483379, 584483378, true), (3, 1, 2, 630586218, 569115766, 307003219, true), (194827793, 1, 2, 64, 463875698, 25, false)]) && (checkNM1 1216017919 1216017918 1 0 [2, 3] [(2, 1, 3, 1216017918, 608008959, 608008958, true), (3, 2, 2, 336964394, 293017841, 81196648, true), (1097, 1, 2, 514176099, 405151868, 171312777, true), (61583, 1, 2, 498345081, 471565451, 193255641, true)] && (checkNM1 1295473247 1295473246 1 0 [2, 5] [(2, 1, 5, 1295473246, 647736623, 647736622, true), (647736623, 1, 2, 4, 431824416, 1, true)] && checkNM1 1304394227 1304394226 1 0 [2] [(2, 1, 2, 1304394226, 652197113, 652197112, true), (37, 1, 2, 1015539638, 16877708, 13140185, true), (17626949, 1, 2, 1008611743, 180240988, 139369811, false)])))) && (((checkNM1 1399913819 1399913818 1 0 [2] [(2, 1, 2, 1399913818, 699956909, 699956908, true), (699956909, 1, 2, 4, 466637940, 1, true)] && checkNM1 1524567229 1524567228 1 0 [2] [(2, 2, 2, 1524567228, 762283614, 762283613, true), (3, 1, 2, 607735834, 202578612, 80753593, false), (31, 1, 2, 882353277, 343130820, 198589211, true), (4098299, 1, 2, 1054150490, 660211770, 456498439, false)]) && (checkNM1 1752409411 1752409410 1 0 [2] [(2, 1, 2, 1752409410, 876204705, 876204704, true), (3, 1, 2, 1328760712, 442920238, 335843329, false), (5, 1, 2, 1505137272, 31592202, 27134413, false), (58413647, 1, 2, 1073741824, 446978964, 273874361, true)] && checkNM1 1802900059 1802900058 1 0 [2, 3] [(2, 1, 2, 1802900058, 901450029, 901450028, true), (3, 1, 3, 337241619, 713380560, 133441459, false), (300483343, 1, 2, 64, 114469845, 4, false)])) && ((checkNM1 1803064699 1803064698 1 0 [2, 5] [(2, 1, 2, 1803064698, 901532349, 901532348, true), (3, 4, 5, 1581045957, 675027813, 591908873, true), (19, 1, 2, 959400121, 243351495, 129485899, false), (585791, 1, 2, 863964579, 152769315, 73201631, true)] && checkNM1 1931929477 1931929476 1 0 [2] [(2, 2, 2, 1931929476, 965964738, 965964737, true), (3, 1, 2, 1176429793, 392143265, 238791853, false), (751, 1, 2, 382565618, 713755970, 141339783, false), (214373, 1, 2, 1484361925, 878305343, 674829503, true)]) && (checkNM1 1959282511 1959282510 1 0 [2, 3] [(2, 1, 3, 1959282510, 979641255, 979641254, true), (3, 1, 2, 1237022432, 240753359, 152003248, true), (5, 1, 2, 535354787, 172751833, 47202749, false), (349, 1, 2, 521086639, 213936460, 56898089, true), (187133, 1, 2, 1298328901, 159291282, 105555209, true)] && (checkNM1 2187979991 2187979990 1 0 [2, 3, 7] [(2, 1, 7, 2187979990, 1093989995, 1093989994, true), (5, 1, 3, 1106614986, 786996174, 398039179, true), (7, 1, 2, 1796383743, 946545615, 777136519, true), (3803, 1, 2, 128587002, 452329463, 26583282, true), (8219, 1, 2, 1305552134, 631817553, 377001050, false)] && checkNM1 2530210723 2530210722 1 0 [2] [(2, 1, 2, 2530210722, 1265105361, 1265105360, true), (3, 1, 2, 860335248, 1130181991, 384290286, false), (13, 1, 2, 993194322, 559083857, 219459552, true), (2753, 1, 2, 1122360086, 1030053703, 456914972, false), (11783, 1, 2, 1315531962, 1078993267, 561000756, false)]))))) = true := by decide +kernel
private theorem nm1_ok_11 : ((((checkNM1 3062970353 3062970352 1 0 [2, 3] [(2, 4, 3, 3062970352, 1531485176, 1531485175, true), (13, 1, 2, 1069108250, 574525451, 200534066, true), (23, 1, 2, 3045263110, 1456166758, 1447748557, true), (149, 1, 2, 1528562390, 777068569, 387792780, true), (4297, 1, 2, 1730200786, 278083208, 157082743, true)] && checkNM1 3300481981 3300481980 1 0 [2, 3] [(2, 2, 2, 3300481980, 1650240990, 1650240989, true), (3, 2, 3, 1632322562, 556053139, 275007738, true), (5, 1, 2, 1441045951, 49670489, 21686971, false), (18336011, 1, 2, 255351860, 522570704, 40430277, false)]) && (checkNM1 3389646397 3389646396 1 0 [2] [(2, 2, 2, 3389646396, 1694823198, 1694823197, true), (3, 1, 2, 529354429, 176451477, 27556081, false), (409, 1, 2, 118315735, 497305327, 17358461, true), (443, 1, 2, 1057949530, 761876138, 237790733, true), (1559, 1, 2, 2770588169, 96931943, 79229059, true)] && checkNM1 3548425157 3548425156 1 0 [2] [(2, 2, 2, 3548425156, 1774212578, 1774212577, true), (887106289, 1, 2, 16, 1655931740, 7, true)])) && ((checkNM1 3714400093 3714400092 1 0 [2, 7] [(2, 2, 2, 3714400092, 1857200046, 1857200045, true), (3, 1, 7, 1837757666, 625547475, 309499418, true), (13, 1, 2, 1310367363, 1586175937, 559571701, true), (227, 1, 2, 3340443903, 612597189, 550922489, true), (104891, 1, 2, 2699721657, 687840758, 499940379, true)] && checkNM1 3783763469 3783763468 1 0 [2] [(2, 2, 2, 3783763468, 1891881734, 1891881733, true), (20231, 1, 2, 1899978144, 366003630, 183784981, true), (46757, 1, 2, 2334649558, 1154786080, 712523611, true)]) && (checkNM1 3827407439 3827407438 1 0 [2, 7] [(2, 1, 7, 3827407438, 1913703719, 1913703718, true), (17, 1, 2, 821845718, 1762984037, 378559352, true), (1087, 1, 2, 657212788, 328609224, 56426233, true), (103561, 1, 2, 990661203, 306232825, 79263309, false)] && (checkNM1 3866217151 3866217150 1 0 [2, 3] [(2, 1, 3, 3866217150, 1933108575, 1933108574, true), (3, 1, 2, 2734281821, 377311776, 266843969, true), (5, 2, 3, 302516353, 995849773, 77921345, true), (25774781, 1, 2, 1688169714, 135822162, 59306255, true)] && checkNM1 4075267709 4075267708 1 0 [2] [(2, 2, 2, 4075267708, 2037633854, 2037633853, true), (113, 1, 2, 416770000, 631756192, 64608523, true), (9016079, 1, 2, 2419829713, 413031009, 245251301, false)])))) && (((checkNM1 4107594811 4107594810 1 0 [2] [(2, 1, 2, 4107594810, 2053797405, 2053797404, true), (3, 1, 2, 2079360546, 2045276358, 1035366719, true), (5, 1, 2, 2890455225, 888997691, 625574853, true), (11, 1, 2, 4003260092, 1043746796, 1017235167, false), (1579, 1, 2, 1109745513, 1617383807, 436967253, true), (7883, 1, 2, 2893166532, 1355651723, 954847392, true)] && checkNM1 4594115681 4594115680 1 0 [2, 3, 7] [(2, 5, 3, 4594115680, 2297057840, 2297057839, true), (5, 1, 2, 1769149051, 1477910472, 569128879, true), (7, 1, 7, 2810983832, 242686709, 148491780, false), (11, 1, 2, 1765649438, 746454212, 286883603, true), (23, 1, 2, 2555732745, 861086741, 479027463, true), (31, 1, 2, 2464528815, 843185956, 452329943, true), (523, 1, 2, 3086941049, 855004063, 574506025, false)]) && (checkNM1 4967562757 4967562756 1 0 [2, 3] [(2, 2, 2, 4967562756, 2483781378, 2483781377, true), (3, 1, 3, 2670387404, 765725117, 411626950, true), (13, 1, 2, 2217945918, 2123894994, 948288821, true), (31843351, 1, 2, 2188362375, 2330310787, 1026572727, false)] && checkNM1 5416633583 5416633582 1 0 [2, 5] [(2, 1, 5, 5416633582, 2708316791, 2708316790, true), (19, 1, 2, 3923129323, 236314464, 171156529, true), (4649, 1, 2, 750659392, 1175700229, 162933380, false), (30661, 1, 2, 2338898199, 665750841, 287470699, true)])) && ((checkNM1 5467822091 5467822090 1 0 [2] [(2, 1, 2, 5467822090, 2733911045, 2733911044, true), (5, 1, 2, 3424005179, 1898925799, 1189126431, true), (19, 1, 2, 2378287269, 128148947, 55739745, true), (28778011, 1, 2, 536532932, 337501857, 33117548, false)] && checkNM1 6166691939 6166691938 1 0 [2] [(2, 1, 2, 6166691938, 3083345969, 3083345968, true), (11, 1, 2, 92398824, 1078092370, 16153631, true), (280304179, 1, 2, 4194304, 2779231958, 1890307, true)]) && (checkNM1 6581868023 6581868022 1 0 [2, 5] [(2, 1, 5, 6581868022, 3290934011, 3290934010, true), (191, 1, 2, 4653306994, 1834943449, 1297284472, true), (383, 1, 2, 1391792209, 2119077637, 448097065, true), (44987, 1, 2, 3502829150, 917714486, 488401931, true)] && (checkNM1 7203458851 7203458850 1 0 [2, 3] [(2, 1, 2, 7203458850, 3601729425, 3601729424, true), (3, 1, 2, 1191541288, 397180430, 65698561, false), (5, 2, 3, 1190189945, 522530834, 86335045, true), (7, 1, 3, 4447803933, 1764817291, 1089693361, true), (6860437, 1, 2, 4121762755, 1416281087, 810384949, false)] && checkNM1 7308050327 7308050326 1 0 [2, 3, 5] [(2, 1, 5, 7308050326, 3654025163, 3654025162, true), (53, 1, 3, 1224809963, 2620860255, 439249267, true), (67, 1, 2, 2264248482, 2950285974, 914085185, false), (1029013, 1, 2, 1029834822, 1056924522, 148939543, true)]))))) = true := by decide +kernel
private theorem nm1_ok_12 : ((((checkNM1 7868536987 7868536986 1 0 [2] [(2, 1, 2, 7868536986, 3934268493, 3934268492, true), (3, 1, 2, 2565616980, 3478051323, 1134054214, false), (53, 1, 2, 988172376, 1962422940, 246451423, false), (79, 1, 2, 7688029940, 3834097472, 3746141907, false), (97, 1, 2, 4192523492, 3046755425, 1623375948, false), (3229, 1, 2, 4537241193, 2395934100, 1381569523, false)] && checkNM1 7973036327 7973036326 1 0 [2, 5] [(2, 1, 5, 7973036326, 3986518163, 3986518162, true), (983, 1, 2, 2279637772, 1347196379, 385188230, false), (4055461, 1, 2, 953433441, 523168238, 62561623, false)]) && (checkNM1 8590399193 8590399192 1 0 [2, 3] [(2, 3, 3, 8590399192, 4295199596, 4295199595, true), (191, 1, 2, 6664248379, 237772984, 184459207, true), (5621989, 1, 2, 3066690794, 809036953, 288818496, true)] && checkNM1 8593703143 8593703142 1 0 [2, 3] [(2, 1, 3, 8593703142, 4296851571, 4296851570, true), (3, 1, 2, 2449248397, 816416133, 232682683, false), (67, 1, 2, 2354581823, 2131220872, 583931495, false), (21377371, 1, 2, 8011891885, 948322506, 884119135, false)])) && ((checkNM1 8649063757 8649063756 1 0 [2] [(2, 2, 2, 8649063756, 4324531878, 4324531877, true), (3, 2, 2, 4577096218, 1525698740, 807401833, false), (11071, 1, 2, 4575916488, 4043628603, 2139342166, false), (21701, 1, 2, 2014961648, 3159106222, 735973055, false)] && checkNM1 9421970617 9421970616 1 0 [2, 5] [(2, 3, 5, 9421970616, 4710985308, 4710985307, true), (3, 2, 2, 4441915063, 1480638355, 698035483, false), (31, 1, 2, 2067340769, 1900388431, 416977577, false), (4221313, 1, 2, 9081199699, 3716929846, 3582497077, false)]) && (checkNM1 10324289267 10324289266 1 0 [2] [(2, 1, 2, 10324289266, 5162144633, 5162144632, true), (23, 1, 2, 7734544899, 2774314879, 2078405829, false), (677, 1, 2, 1071092469, 2319448341, 240630961, true), (331523, 1, 2, 8381031984, 4344095907, 3526441946, false)] && (checkNM1 10485245569 10485245568 1 0 [2, 3, 11] [(2, 7, 11, 10485245568, 5242622784, 5242622783, true), (3, 1, 2, 3725370068, 2253291833, 800586490, true), (7, 1, 3, 4014178809, 4056524716, 1553002783, true), (29, 1, 2, 7473676421, 3549447186, 2529976009, false), (31, 1, 2, 7774317262, 4183088335, 3101563586, true), (4339, 1, 2, 2104000739, 3721386764, 746744599, true)] && checkNM1 11289160507 11289160506 1 0 [2] [(2, 1, 2, 11289160506, 5644580253, 5644580252, true), (3, 1, 2, 9613447564, 3204482522, 2728823341, false), (13, 1, 2, 10065681598, 1093647238, 975121655, true), (83, 1, 2, 9054466443, 3738563508, 2998513291, false), (97, 1, 2, 9223413813, 2206860609, 1803038287, false), (17977, 1, 2, 575905181, 2887372424, 147296403, false)])))) && (((checkNM1 12333383879 12333383878 1 0 [2, 11] [(2, 1, 11, 12333383878, 6166691939, 6166691938, true), (6166691939, 1, 2, 4, 4111127960, 1, true)] && checkNM1 12894318179 12894318178 1 0 [2] [(2, 1, 2, 12894318178, 6447159089, 6447159088, true), (7, 1, 2, 503308358, 6308392539, 246237656, false), (13309, 1, 2, 5290994066, 4481774327, 1839030264, false), (69203, 1, 2, 2963361125, 1447799761, 332732097, true)]) && (checkNM1 17034695371 17034695370 1 0 [2] [(2, 1, 2, 17034695370, 8517347685, 8517347684, true), (3, 2, 2, 11316444529, 3772148177, 2505903667, false), (5, 1, 2, 3121164382, 1964145135, 359878454, true), (7, 1, 2, 10790234953, 657759197, 416642395, false), (11, 1, 2, 12631110618, 623931939, 462641284, false), (2458109, 1, 2, 16896223474, 976538694, 968600591, true)] && checkNM1 18725034221 18725034220 1 0 [2] [(2, 2, 2, 18725034220, 9362517110, 9362517109, true), (5, 1, 2, 10909402263, 7348805292, 4281491405, false), (4259, 1, 2, 2830995882, 765940292, 115800793, false), (219829, 1, 2, 13664648733, 3440876723, 2510989897, false)])) && ((checkNM1 20571615689 20571615688 1 0 [2, 3] [(2, 3, 3, 20571615688, 10285807844, 10285807843, true), (13, 1, 2, 19112669598, 8681367113, 8065681558, false), (197803997, 1, 2, 14045552953, 9623251829, 6570407263, true)] && checkNM1 23626628189 23626628188 1 0 [2] [(2, 2, 2, 23626628188, 11813314094, 11813314093, true), (809, 1, 2, 4214796713, 3858055931, 688245539, true), (7301183, 1, 2, 3946341223, 6543243204, 1092913901, false)]) && (checkNM1 25432500913 25432500912 1 0 [2, 5] [(2, 4, 5, 25432500912, 12716250456, 12716250455, true), (3, 1, 2, 20855733789, 10003089345, 8202959243, true), (7, 1, 2, 15059463129, 7082057285, 4193530983, true), (13, 1, 2, 14759191243, 11013854896, 6391647887, true), (5822459, 1, 2, 15354546252, 2358968396, 1424196915, true)] && (checkNM1 25717853261 25717853260 1 0 [2] [(2, 2, 2, 25717853260, 12858926630, 12858926629, true), (5, 1, 2, 14122047004, 11370383441, 6243642802, true), (11, 1, 2, 22567110952, 5547446185, 4867818176, false), (116899333, 1, 2, 23501418817, 5991855997, 5475461573, false)] && checkNM1 27535626133 27535626132 1 0 [2] [(2, 2, 2, 27535626132, 13767813066, 13767813065, true), (3, 1, 2, 12630170373, 13388598836, 6141145421, false), (7, 1, 2, 16994725058, 573395920, 353894477, false), (13411, 1, 2, 517041196, 7567838761, 142102612, false), (24443, 1, 2, 2515861618, 12890857945, 1177805602, false)]))))) = true := by decide +kernel
private theorem nm1_ok_13 : ((((checkNM1 29360952587 29360952586 1 0 [2] [(2, 1, 2, 29360952586, 14680476293, 14680476292, true), (7, 2, 2, 23986799226, 6587393092, 5381653577, true), (17, 1, 2, 4618293186, 479959673, 75494638, false), (19, 1, 2, 21004335223, 13349001037, 9549652445, false), (239, 1, 2, 27711058829, 9637817654, 9096235253, true), (3881, 1, 2, 22878701544, 754870864, 588212019, false)] && checkNM1 31551555041 31551555040 1 0 [2, 3, 5] [(2, 5, 3, 31551555040, 15775777520, 15775777519, true), (5, 1, 5, 16700279430, 10830916261, 5732818170, false), (19, 1, 2, 3898905781, 6317337367, 780649421, false), (907, 1, 2, 6723458965, 13306277065, 2835492821, false), (11443, 1, 2, 8121888222, 3775071224, 971765305, false)]) && (checkNM1 34374812573 34374812572 1 0 [2] [(2, 2, 2, 34374812572, 17187406286, 17187406285, true), (8593703143, 1, 2, 16, 4583308343, 2, false)] && checkNM1 40296628913 40296628912 1 0 [2, 3] [(2, 4, 3, 40296628912, 20148314456, 20148314455, true), (17, 1, 2, 914078975, 1845483857, 41862509, true), (23, 1, 2, 28545785579, 18001669222, 12752227755, true), (29, 1, 2, 39143414872, 226568881, 220084904, false), (222113, 1, 2, 1980551748, 20057228845, 985799078, true)])) && ((checkNM1 40387197911 40387197910 1 0 [2, 7] [(2, 1, 7, 40387197910, 20193598955, 20193598954, true), (5, 1, 2, 15019553816, 17995665670, 6692389741, false), (257, 1, 2, 37129257677, 16591707784, 15253293753, true), (373, 1, 2, 22623094753, 13481733390, 7551861671, false), (42131, 1, 2, 26112910765, 19329095561, 12497498555, false)] && checkNM1 50184453773 50184453772 1 0 [2] [(2, 2, 2, 50184453772, 25092226886, 25092226885, true), (6691, 1, 2, 7054118013, 252883890, 35546323, true), (1875073, 1, 2, 3453604612, 2540845950, 174856487, false)]) && (checkNM1 57662047607 57662047606 1 0 [2, 5] [(2, 1, 5, 57662047606, 28831023803, 28831023802, true), (1097, 1, 2, 31560873401, 24262040733, 13279639343, false), (26281699, 1, 2, 45676242365, 21180091003, 16777534099, false)] && (checkNM1 63883006907 63883006906 1 0 [2] [(2, 1, 2, 63883006906, 31941503453, 31941503452, true), (83, 1, 2, 2083287662, 13219701448, 431107461, true), (9689, 1, 2, 6332883959, 28884622158, 2863405609, true), (39719, 1, 2, 28884505007, 28643682515, 12951152913, false)] && checkNM1 72842019689 72842019688 1 0 [2, 3] [(2, 3, 3, 72842019688, 36421009844, 36421009843, true), (971, 1, 2, 40954883803, 4323063769, 2430610451, false), (2281, 1, 2, 38425377976, 34107361051, 17992200734, false), (4111, 1, 2, 3420693026, 3484444650, 163631041, true)])))) && (((checkNM1 76109368567 76109368566 1 0 [2, 3] [(2, 1, 3, 76109368566, 38054684283, 38054684282, true), (3, 1, 2, 10744135834, 3581378612, 505572691, false), (7, 1, 3, 31584626940, 16800579621, 6972072554, true), (11, 2, 2, 53811467478, 14740666990, 10422066787, true), (53, 1, 2, 19849019335, 22749040847, 5932858991, true), (282571, 1, 2, 28192317322, 32425225903, 12010903192, false)] && checkNM1 83769509951 83769509950 1 0 [2, 7] [(2, 1, 7, 83769509950, 41884754975, 41884754974, true), (5, 2, 2, 20347127864, 25700749223, 6242562848, true), (7, 1, 2, 72770630568, 33679366956, 29257289101, true), (3643, 1, 2, 74522369879, 26519694232, 23592240945, true), (65699, 1, 2, 5003150436, 19114712008, 1141629929, true)]) && (checkNM1 109466531689 109466531688 1 0 [2, 13] [(2, 3, 13, 109466531688, 54733265844, 54733265843, true), (3, 1, 2, 25574946211, 8524982071, 1991713399, false), (7591, 1, 2, 23208336869, 5015404125, 1063331291, true), (600857, 1, 2, 29819568433, 21562225192, 5873724505, false)] && checkNM1 111622508579 111622508578 1 0 [2] [(2, 1, 2, 111622508578, 55811254289, 55811254288, true), (7, 1, 2, 9508894514, 54096733922, 4608390753, false), (7973036327, 1, 2, 16384, 42876179362, 6293, false)])) && ((checkNM1 117439346051 117439346050 1 0 [2] [(2, 1, 2, 117439346050, 58719673025, 58719673024, true), (5, 2, 2, 47861443933, 27180379306, 11077141043, false), (13, 1, 2, 50555366683, 57320525161, 24675377251, true), (180675917, 1, 2, 53336840270, 45852172675, 20824451874, true)] && checkNM1 118091698481 118091698480 1 0 [2, 3] [(2, 4, 3, 118091698480, 59045849240, 59045849239, true), (5, 1, 3, 45696096232, 33673197132, 13029990053, false), (7, 1, 2, 14279373680, 46755363916, 5653549923, true), (3181, 1, 2, 116884454282, 19956382804, 19752369925, false), (66293, 1, 2, 47588893103, 45514502584, 18341550049, false)]) && (checkNM1 126039413077 126039413076 1 0 [2, 3] [(2, 2, 2, 126039413076, 63019706538, 63019706537, true), (3, 1, 3, 71691478752, 60129115800, 34201565387, true), (269, 1, 2, 66440035925, 24572163338, 12952896043, true), (39045667, 1, 2, 108940163490, 14575520924, 12598119855, true)] && (checkNM1 155705135099 155705135098 1 0 [2] [(2, 1, 2, 155705135098, 77852567549, 77852567548, true), (17, 1, 2, 95102025781, 16782235329, 10250301481, true), (797, 1, 2, 24430241199, 201219813, 31571525, false), (5746001, 1, 2, 111139313010, 15338080550, 10948025151, true)] && checkNM1 155866867799 155866867798 1 0 [2, 11] [(2, 1, 11, 155866867798, 77933433899, 77933433898, true), (1693, 1, 2, 108610767385, 34401698338, 23971706807, false), (3823, 1, 2, 135720051650, 47594469430, 41442571731, true), (12041, 1, 2, 98699039868, 53296368193, 33748675670, true)]))))) = true := by decide +kernel
private theorem nm1_ok_14 : ((((checkNM1 268449141731 268449141730 1 0 [2] [(2, 1, 2, 268449141730, 134224570865, 134224570864, true), (5, 1, 2, 41013803349, 130661579854, 19962546003, false), (7, 1, 2, 30294193265, 44145473920, 4981768651, false), (11, 1, 2, 13708606685, 99102918931, 5060783313, true), (348635249, 1, 2, 170541004108, 90446121587, 57458825510, false)] && checkNM1 307647517781 307647517780 1 0 [2] [(2, 2, 2, 307647517780, 153823758890, 153823758889, true), (5, 1, 2, 261340194590, 132744077041, 112763344150, false), (19, 1, 2, 43423712105, 19665161863, 2775690613, false), (151, 1, 2, 175589479499, 47156774245, 26914676589, true), (409, 1, 2, 227583826269, 24962055490, 18465808341, false), (13109, 1, 2, 224891722375, 62774761505, 45888633649, true)]) && (checkNM1 313754294681 313754294680 1 0 [2, 3] [(2, 3, 3, 313754294680, 156877147340, 156877147339, true), (5, 1, 2, 43085194362, 115624685000, 15877749279, true), (31, 1, 2, 206969623185, 10311681103, 6802153113, false), (253027657, 1, 2, 156781560213, 11056009061, 5524636251, true)] && checkNM1 328668637699 328668637698 1 0 [2] [(2, 1, 2, 328668637698, 164334318849, 164334318848, true), (3, 2, 2, 8903010603, 112523882768, 3048058763, false), (37, 1, 2, 7416732342, 29139877551, 657570110, true), (493496453, 1, 2, 328400978462, 153456316217, 153331345362, false)])) && ((checkNM1 359338882723 359338882722 1 0 [2] [(2, 1, 2, 359338882722, 179669441361, 179669441360, true), (3, 1, 2, 323320477843, 107773492615, 96970794997, false), (31, 1, 2, 331970142477, 157983856363, 145951150369, true), (1931929477, 1, 2, 357297896047, 122294119786, 121599508985, true)] && checkNM1 361952701403 361952701402 1 0 [2, 3] [(2, 1, 2, 361952701402, 180976350701, 180976350700, true), (23, 1, 3, 92978409493, 72987214624, 18748955603, false), (7868536987, 1, 2, 149920105482, 28372770416, 11751946365, true)]) && (checkNM1 622230351829 622230351828 1 0 [2] [(2, 2, 2, 622230351828, 311115175914, 311115175913, true), (3, 1, 2, 22782404035, 7594134679, 278052403, false), (173, 1, 2, 27277023595, 49406667161, 2165864815, false), (223, 1, 2, 453512801879, 148861769639, 108497951029, true), (1019, 1, 2, 88395420892, 293835547606, 41742928205, true), (1319, 1, 2, 162437847733, 25871417612, 6753925427, true)] && (checkNM1 644715908951 644715908950 1 0 [2, 7] [(2, 1, 7, 644715908950, 322357954475, 322357954474, true), (5, 2, 2, 32653596646, 152687354189, 7733315104, true), (12894318179, 1, 2, 225929814178, 301061640056, 105501972961, true)] && checkNM1 822827007841 822827007840 1 0 [2, 7] [(2, 5, 7, 822827007840, 411413503920, 411413503919, true), (3, 1, 2, 222736060133, 200030315902, 54147425943, true), (5, 1, 2, 781723060765, 330924005115, 314392847699, true), (29683, 1, 2, 347551995039, 187352456092, 79135370217, false), (57751, 1, 2, 724149941127, 405218472556, 356622874855, true)])))) && (((checkNM1 865376128997 865376128996 1 0 [2] [(2, 2, 2, 865376128996, 432688064498, 432688064497, true), (167, 1, 2, 693618916669, 301386414679, 241568159143, true), (1295473247, 1, 2, 520820762515, 278812870621, 167801637935, false)] && checkNM1 927273818431 927273818430 1 0 [2, 3] [(2, 1, 3, 927273818430, 463636909215, 463636909214, true), (3, 2, 2, 495362863727, 143970318234, 76910991893, true), (5, 1, 2, 853195721685, 351413272905, 323339551949, true), (1669, 1, 2, 526496939973, 452427156875, 256883683029, true), (6173183, 1, 2, 554462834488, 384544080125, 229937906596, false)]) && (checkNM1 1057967023549 1057967023548 1 0 [2, 3] [(2, 2, 2, 1057967023548, 528983511774, 528983511773, true), (3, 1, 3, 36402622598, 340521466983, 11716692650, true), (3323, 1, 2, 557476243697, 380015368503, 200242101563, true), (26531423, 1, 2, 28322532408, 387566084937, 10375420742, true)] && checkNM1 1078712287511 1078712287510 1 0 [2, 11] [(2, 1, 11, 1078712287510, 539356143755, 539356143754, true), (5, 1, 2, 938714124375, 465603167375, 405175944159, true), (11, 1, 2, 469895224672, 107470203050, 46814832641, false), (13, 1, 2, 654504751560, 125199920182, 75964595567, true), (71, 1, 2, 538849213195, 477746062314, 238648518947, false), (233, 1, 2, 1023613092720, 307934631771, 292205738668, true), (45599, 1, 2, 144501939903, 267838677465, 35879083721, false)])) && ((checkNM1 1622288441597 1622288441596 1 0 [2] [(2, 2, 2, 1622288441596, 811144220798, 811144220797, true), (8443, 1, 2, 1436688928148, 6587055802, 5833457169, true), (48036493, 1, 2, 157073034628, 6135859835, 594085552, true)] && checkNM1 2024258732413 2024258732412 1 0 [2, 3] [(2, 2, 2, 2024258732412, 1012129366206, 1012129366205, true), (3, 1, 3, 963773791441, 321257930481, 152954742757, false), (7, 1, 2, 1416619132783, 925384757468, 647603852029, false), (71, 1, 2, 707161541771, 440421539142, 153858382657, false), (2789, 1, 2, 1729422958108, 458913440746, 392072133617, true), (121697, 1, 2, 370882566315, 141630907594, 25949466655, true)]) && (checkNM1 2062225210273 2062225210272 1 0 [2, 5] [(2, 5, 5, 2062225210272, 1031112605136, 1031112605135, true), (3, 1, 2, 42887934048, 701704381441, 14593290336, false), (23, 1, 2, 583082022409, 115386622260, 32624887297, false), (933978809, 1, 2, 761415452378, 467113052458, 172467630779, false)] && (checkNM1 2135804790461 2135804790460 1 0 [2] [(2, 2, 2, 2135804790460, 1067902395230, 1067902395229, true), (5, 1, 2, 1532212576672, 706958457047, 507167435858, false), (11, 2, 2, 692958935588, 244159535718, 79217226565, true), (1901, 1, 2, 1331279538123, 121044673052, 75448981645, false), (464263, 1, 2, 1076238054812, 30159961965, 15197689856, false)] && checkNM1 2273534570539 2273534570538 1 0 [2, 3] [(2, 1, 2, 2273534570538, 1136767285269, 1136767285268, true), (3, 3, 2, 1443799446075, 1034423231667, 656906522663, true), (7, 1, 2, 815230949057, 346657444542, 124302432509, true), (11, 1, 3, 899643250148, 178685183996, 70706169049, true), (211, 1, 2, 2227836710102, 146140649551, 143203234350, true), (2591401, 1, 2, 2070477548908, 1083553513875, 986777704016, true)]))))) = true := by decide +kernel
private theorem nm1_ok_15 : ((((checkNM1 2558822959367 2558822959366 1 0 [2, 5] [(2, 1, 5, 2558822959366, 1279411479683, 1279411479682, true), (653, 1, 2, 882602667372, 1145311836735, 395046979852, true), (1959282511, 1, 2, 2212071741790, 578356636467, 499982371786, true)] && checkNM1 2621421166181 2621421166180 1 0 [2, 3] [(2, 2, 2, 2621421166180, 1310710583090, 1310710583089, true), (5, 1, 3, 2150115674952, 533704505871, 437749736162, false), (263, 1, 2, 1334525244755, 972877830044, 495277157675, true), (439, 1, 2, 2252458984168, 621537874255, 534057093506, false), (1135237, 1, 2, 485797270131, 775029880692, 143627206939, true)]) && (checkNM1 2806421887403 2806421887402 1 0 [2, 3] [(2, 1, 2, 2806421887402, 1403210943701, 1403210943700, true), (7, 1, 3, 2099263363261, 829933315991, 620807802287, false), (6959, 1, 2, 955534434481, 352570488081, 120043691027, false), (28805677, 1, 2, 2521571139274, 910986750449, 818521943726, false)] && checkNM1 3270591875923 3270591875922 1 0 [2, 3] [(2, 1, 2, 3270591875922, 1635295937961, 1635295937960, true), (3, 1, 2, 1391568128673, 1554053334866, 661217043611, false), (7, 2, 3, 341219932551, 1484708848217, 154899257463, true), (1031, 1, 2, 999755822816, 899397745612, 274928259873, true), (10789973, 1, 2, 2637310812149, 1519447010107, 1225238177145, true)])) && ((checkNM1 3648489693619 3648489693618 1 0 [2] [(2, 1, 2, 3648489693618, 1824244846809, 1824244846808, true), (3, 1, 2, 1042077075132, 1563522256251, 446571276478, false), (7, 1, 2, 3446829220844, 879311788377, 830710189948, false), (11, 1, 2, 264294008747, 1133705774183, 82124843143, true), (43, 1, 2, 3254705452183, 1592902710691, 1420979521019, true), (67, 1, 2, 1974977597768, 1133806454326, 613745011097, false), (2741119, 1, 2, 3235268193625, 1422450546200, 1261346309179, false)] && checkNM1 3772530546131 3772530546130 1 0 [2] [(2, 1, 2, 3772530546130, 1886265273065, 1886265273064, true), (5, 1, 2, 120601175997, 1325528972202, 42374833261, true), (19, 1, 2, 2065403865766, 1425857905061, 780635807486, false), (49549, 1, 2, 1220938436880, 257437680079, 83316902240, true), (400723, 1, 2, 1736248608804, 362211864304, 166702386581, true)]) && (checkNM1 3978595701277 3978595701276 1 0 [2] [(2, 2, 2, 3978595701276, 1989297850638, 1989297850637, true), (3, 1, 2, 967909239414, 1648834980231, 401127114052, false), (7, 1, 2, 483323688070, 812214808636, 98668647505, false), (37, 1, 2, 1906551872121, 1672768832824, 801594529653, false), (3229, 1, 2, 3925314309730, 132482008246, 130707807929, true), (396443, 1, 2, 983458917087, 1540062991020, 380684240147, true)] && (checkNM1 4039325552173 4039325552172 1 0 [2] [(2, 2, 2, 4039325552172, 2019662776086, 2019662776085, true), (3, 1, 2, 1062774165917, 992183795418, 261050339219, true), (146009, 1, 2, 2639486654205, 1576207806279, 1029968843855, true), (2305409, 1, 2, 2766377733259, 971213003477, 665146196405, true)] && checkNM1 4153439161657 4153439161656 1 0 [2, 5] [(2, 3, 5, 4153439161656, 2076719580828, 2076719580827, true), (3, 2, 2, 885568390468, 295189463490, 62938313983, false), (73, 1, 2, 290054685443, 1011619625920, 70646276727, true), (1153, 1, 2, 3268328368688, 327106130413, 257398797476, false), (685367, 1, 2, 1760959977227, 1777652347393, 753682554467, false)])))) && (((checkNM1 4587744367201 4587744367200 1 0 [2, 11] [(2, 5, 11, 4587744367200, 2293872183600, 2293872183599, true), (3, 1, 2, 217979972, 1529175462409, 72656538, true), (5, 2, 2, 208308597142, 1916255195591, 87008429330, true), (23, 1, 2, 1802166978856, 1100188922457, 432178427536, false), (179, 1, 2, 1154725222136, 544039508010, 136933554151, false), (464309, 1, 2, 1589912326190, 135666118545, 47015966204, true)] && checkNM1 8126656908569 8126656908568 1 0 [2, 3] [(2, 3, 3, 8126656908568, 4063328454284, 4063328454283, true), (11, 1, 2, 3115192323026, 136755966007, 52422680104, false), (79, 1, 2, 4687278734659, 971202002404, 560168165599, true), (1168966759, 1, 2, 2519544179377, 363878090013, 112814769223, true)]) && (checkNM1 9733730649583 9733730649582 1 0 [2, 3] [(2, 1, 3, 9733730649582, 4866865324791, 4866865324790, true), (3, 1, 3, 7442378813834, 763783945249, 583986721752, true), (1622288441597, 1, 2, 64, 309007322209, 2, true)] && checkNM1 10347207757813 10347207757812 1 0 [2] [(2, 2, 2, 10347207757812, 5173603878906, 5173603878905, true), (3, 6, 2, 8582251273184, 588318828209, 487967394742, true), (3548425157, 1, 2, 3900145880258, 2253395750941, 849366549926, false)])) && ((checkNM1 10630584299981 10630584299980 1 0 [2] [(2, 2, 2, 10630584299980, 5315292149990, 5315292149989, true), (5, 1, 2, 10414323839609, 4982398905476, 4881040800347, true), (107, 1, 2, 10293155623035, 2681279039882, 2596171729369, false), (4967562757, 1, 2, 3286461106610, 4489919943695, 1388065495776, false)] && checkNM1 12705593350297 12705593350296 1 0 [2, 5] [(2, 3, 5, 12705593350296, 6352796675148, 6352796675147, true), (3, 1, 2, 5614728252502, 1871576084168, 827068112977, false), (7, 1, 2, 4028808492575, 5318330835334, 1686386132861, false), (11, 1, 2, 550875162921, 2101865746626, 91130386727, true), (131, 1, 2, 2103919716698, 4715100145629, 780773623796, true), (52483367, 1, 2, 8091795377339, 2481498269178, 1580388705179, true)]) && (checkNM1 13512389615273 13512389615272 1 0 [2, 3] [(2, 3, 3, 13512389615272, 6756194807636, 6756194807635, true), (23, 1, 2, 673209442557, 4960101301198, 247120392993, false), (107, 1, 2, 5757368179512, 727450899100, 309952775037, false), (2347, 1, 2, 11706160944387, 2382762093358, 2064253426019, true), (292427, 1, 2, 9976737487216, 1610500585861, 1189096971418, true)] && (checkNM1 14184863711323 14184863711322 1 0 [2] [(2, 1, 2, 14184863711322, 7092431855661, 7092431855660, true), (3, 1, 2, 8956037610637, 2985345870213, 1884887330503, false), (41, 1, 2, 13955859127262, 3887813324699, 3825047330506, true), (57662047607, 1, 2, 4374573276503, 1226126715909, 378134134679, true)] && checkNM1 17192737127327 17192737127326 1 0 [2, 5] [(2, 1, 5, 17192737127326, 8596368563663, 8596368563662, true), (17, 1, 2, 12248486644710, 3610006874338, 2571848837109, false), (41, 1, 2, 12174554006364, 616807121414, 436774642429, false), (12333383879, 1, 2, 7744521289792, 13207841456, 5949512785, true)]))))) = true := by decide +kernel
private theorem nm1_ok_16 : ((((checkNM1 18632700376603 18632700376602 1 0 [2] [(2, 1, 2, 18632700376602, 9316350188301, 9316350188300, true), (3, 1, 2, 11135962795143, 8709812652687, 5205480026651, true), (13, 1, 2, 5085244502401, 2974656388545, 811844485267, false), (29, 1, 2, 1402290829767, 1671204589547, 125774301267, true), (7541, 1, 2, 7517958593339, 8278857948040, 3340369887107, false), (1092331, 1, 2, 11219666446522, 1105477012130, 665662147177, false)] && checkNM1 20262294982067 20262294982066 1 0 [2] [(2, 1, 2, 20262294982066, 10131147491033, 10131147491032, true), (2647, 1, 2, 10535633254859, 4339214221249, 2256228610323, true), (3827407439, 1, 2, 2003341866107, 8764364834719, 866536540839, true)]) && (checkNM1 25629657485533 25629657485532 1 0 [2, 5] [(2, 2, 2, 25629657485532, 12814828742766, 12814828742765, true), (3, 1, 5, 17380143740451, 11293057076871, 7658118543953, true), (2135804790461, 1, 2, 4096, 8030000135272, 1283, true)] && checkNM1 38089921568639 38089921568638 1 0 [2, 13] [(2, 1, 13, 38089921568638, 19044960784319, 19044960784318, true), (53, 1, 2, 20260882228529, 5606954006743, 2982464392495, false), (359338882723, 1, 2, 30302962009465, 9816789816240, 7809882420481, true)])) && ((checkNM1 48316019742839 48316019742838 1 0 [2, 7] [(2, 1, 7, 48316019742838, 24158009871419, 24158009871418, true), (7127, 1, 2, 32772831839694, 13624894584337, 9241787328978, false), (3389646397, 1, 2, 31541402880228, 10025696731106, 6544921155217, false)] && checkNM1 81615595858213 81615595858212 1 0 [2, 3] [(2, 2, 2, 81615595858212, 40807797929106, 40807797929105, true), (3, 1, 3, 55723378741876, 18574459580626, 12681787534027, false), (13, 1, 2, 19668473879122, 37929109058670, 9140504127113, true), (19, 1, 3, 1477684711765, 21859085467619, 395767942009, false), (27535626133, 1, 2, 44906307910512, 11316109383814, 6226318474981, true)]) && (checkNM1 85315216153861 85315216153860 1 0 [2, 3] [(2, 2, 2, 85315216153860, 42657608076930, 42657608076929, true), (3, 2, 3, 50024456813426, 11763586446811, 6897562342434, true), (5, 1, 2, 7474101957772, 29763968210933, 2607494220904, false), (7, 1, 2, 31414865058981, 4990229707033, 1837508007681, false), (11, 1, 2, 38110676135315, 8252694269184, 3686514231757, false), (877, 1, 2, 29856444185761, 5827475705488, 2039351372339, true), (7018813, 1, 2, 77730416855127, 31361976233163, 28573794873917, true)] && (checkNM1 112068998613317 112068998613316 1 0 [2] [(2, 2, 2, 112068998613316, 56034499306658, 56034499306657, true), (251, 1, 2, 107515366415173, 46452098500620, 44564638328573, false), (111622508579, 1, 2, 62820086933902, 26327366014002, 14757760328053, true)] && checkNM1 124842406717841 124842406717840 1 0 [2, 3] [(2, 4, 3, 124842406717840, 62421203358920, 62421203358919, true), (5, 1, 2, 14853367424233, 30091467065133, 3580190645177, false), (7, 1, 3, 9098986197932, 60242543086102, 4390704108321, true), (61, 1, 2, 67621318515084, 42805974132583, 23186002955790, false), (35597, 1, 2, 120406089240732, 4297378252306, 4144669451285, true), (102667, 1, 2, 2540548861706, 53385175132852, 1086390830499, true)])))) && (((checkNM1 128902834836361 128902834836360 1 0 [2, 3, 7] [(2, 3, 7, 128902834836360, 64451417418180, 64451417418179, true), (3, 2, 3, 63157653765140, 21915060357073, 10737574515186, true), (5, 1, 2, 77195289219929, 29256408020156, 17520614511847, true), (13, 1, 2, 128232948027454, 13519139813602, 13448883069905, true), (15359, 1, 2, 118253816270172, 17704645198228, 16242015647349, false), (1793303, 1, 2, 74264033886536, 31024292175442, 17873843413511, false)] && checkNM1 155382695235179 155382695235178 1 0 [2] [(2, 1, 2, 155382695235178, 77691347617589, 77691347617588, true), (104173, 1, 2, 76676725506836, 47070051182857, 23227666302724, false), (745791593, 1, 2, 135845126000708, 39504024995123, 34536852671240, true)]) && (checkNM1 249684813435683 249684813435682 1 0 [2] [(2, 1, 2, 249684813435682, 124842406717841, 124842406717840, true), (124842406717841, 1, 2, 4, 83228271145228, 1, true)] && checkNM1 966320394856781 966320394856780 1 0 [2] [(2, 2, 2, 966320394856780, 483160197428390, 483160197428389, true), (5, 1, 2, 764055083583099, 282607825889742, 223453781148257, false), (48316019742839, 1, 2, 1048576, 202231738664131, 219446, false)])) && ((checkNM1 1024605336732449 1024605336732448 1 0 [2, 3] [(2, 5, 3, 1024605336732448, 512302668366224, 512302668366223, true), (37, 1, 2, 661118318265904, 300948836860358, 194184806360377, true), (865376128997, 1, 2, 1018657526497354, 465307072497018, 462605975724395, false)] && checkNM1 1344922183030637 1344922183030636 1 0 [2] [(2, 2, 2, 1344922183030636, 672461091515318, 672461091515317, true), (7, 1, 2, 502583255326846, 482821285566683, 180425229431782, true), (19, 1, 2, 578301830140959, 463708841093653, 199389730380329, true), (107, 1, 2, 1245209026483373, 397340206820403, 367881218973295, true), (23626628189, 1, 2, 930326861134624, 189380621263411, 131000797787942, false)]) && (checkNM1 1579359452957113 1579359452957112 1 0 [2, 3, 5] [(2, 3, 5, 1579359452957112, 789679726478556, 789679726478555, true), (3, 1, 3, 435848641170451, 145282880390151, 40093055374327, false), (197, 1, 2, 683065004631606, 298488906188048, 129094947768903, true), (211, 1, 2, 1526927067233702, 487113569035442, 470942122760211, false), (569, 1, 2, 1193259167843392, 34090993201997, 25756891569556, false), (2782331, 1, 2, 1331050375068807, 772854391506931, 651345155001145, true)] && (checkNM1 1678238634390631 1678238634390630 1 0 [2, 3] [(2, 1, 3, 1678238634390630, 839119317195315, 839119317195314, true), (3, 1, 2, 711995095160404, 237331698386802, 100688306010097, false), (5, 1, 2, 719250360411874, 540219942880144, 231524516630681, true), (13, 1, 2, 31451139650287, 373736798469409, 7004038639225, false), (787, 1, 2, 1284621845122699, 650875016085070, 498217742681789, true), (5467822091, 1, 2, 1395070447645904, 137274110256123, 114111932904428, true)] && checkNM1 1724668440015877 1724668440015876 1 0 [2] [(2, 2, 2, 1724668440015876, 862334220007938, 862334220007937, true), (3, 1, 2, 262530721316554, 87510240438852, 13320894620641, false), (71, 1, 2, 1238666531139352, 555174351858505, 398729328280502, true), (2024258732413, 1, 2, 1544846009819578, 695624479519128, 623095243459115, true)]))))) = true := by decide +kernel
private theorem nm1_ok_17 : ((((checkNM1 1778776160687843 1778776160687842 1 0 [2] [(2, 1, 2, 1778776160687842, 889388080343921, 889388080343920, true), (163, 1, 2, 155814714638998, 418607864247502, 36668618769965, false), (829, 1, 2, 1686611020280707, 551971747437883, 523371997380679, true), (6581868023, 1, 2, 869280813125466, 870166518840027, 425246906142092, false)] && checkNM1 1951263379834229 1951263379834228 1 0 [2] [(2, 2, 2, 1951263379834228, 975631689917114, 975631689917113, true), (56401, 1, 2, 1552113339868343, 462167040011699, 367626244341533, true), (8649063757, 1, 2, 873530913419319, 262507635128607, 117517981766725, true)]) && (checkNM1 3012918405723139 3012918405723138 1 0 [2, 3] [(2, 1, 2, 3012918405723138, 1506459202861569, 1506459202861568, true), (3, 1, 3, 3001697220734372, 3740394996255, 3726464428436, true), (11, 1, 2, 1966558393201813, 118212985882515, 77158657576361, true), (89, 1, 2, 2324764091484358, 106353653903817, 82062346967012, true), (64661, 1, 2, 1916856974509609, 1163684255228509, 740350709970989, true), (7932517, 1, 2, 1426540393327835, 1473023803530097, 697439383714323, true)] && checkNM1 4277429080177459 4277429080177458 1 0 [2] [(2, 1, 2, 4277429080177458, 2138714540088729, 2138714540088728, true), (3, 1, 2, 763745324976594, 1680391468384685, 300037967679434, false), (9787, 1, 2, 1435743339759394, 484745000807430, 162707409835549, false), (72842019689, 1, 2, 1113033831693923, 1566208136243490, 407544487690481, true)])) && ((checkNM1 5073466546857451 5073466546857450 1 0 [2, 3] [(2, 1, 2, 5073466546857450, 2536733273428725, 2536733273428724, true), (3, 1, 3, 650492524452661, 216830841484221, 27800881340911, false), (5, 2, 2, 593737336678447, 1238026941149999, 144883742109203, true), (7, 1, 2, 2715100056695430, 278692086300908, 149143961496081, true), (31, 1, 2, 4337163559242040, 648983652408551, 554797833349990, false), (155866867799, 1, 2, 2866060794424565, 2276424202924943, 1285978748302503, false)] && checkNM1 5447500002509899 5447500002509898 1 0 [2] [(2, 1, 2, 5447500002509898, 2723750001254949, 2723750001254948, true), (3, 1, 2, 2590158305367460, 863386101789154, 410519812989013, false), (222787, 1, 2, 2688975352859608, 1590141648108887, 784919999513590, false), (4075267709, 1, 2, 314916875620354, 2705188987215296, 156385436149411, false)]) && (checkNM1 10146327857996537 10146327857996536 1 0 [2, 3] [(2, 3, 3, 10146327857996536, 5073163928998268, 5073163928998267, true), (10211809, 1, 2, 7119610043018077, 421179522859837, 295538839552003, true), (124198463, 1, 2, 1668728439775043, 507747468850351, 83507319431493, true)] && (checkNM1 11038028922055297 11038028922055296 1 0 [2, 5] [(2, 7, 5, 11038028922055296, 5519014461027648, 5519014461027647, true), (3, 3, 2, 2374841140830908, 2887729260408129, 621297362022266, true), (7, 1, 2, 2343236141190731, 4573299915266553, 970854644577403, false), (29, 1, 2, 2410264676987282, 1305593091224896, 285089388016575, true), (13183, 1, 2, 264282806403259, 3412475681071700, 81704682615433, false), (1193459, 1, 2, 1764044647547138, 4620092365235407, 738360921648080, false)] && checkNM1 11306524400810491 11306524400810490 1 0 [2] [(2, 1, 2, 11306524400810490, 5653262200405245, 5653262200405244, true), (3, 1, 2, 7253235926823238, 2417745308941080, 1551005111302171, false), (5, 1, 2, 486657066050693, 3035303557171147, 130645976724753, true), (91753, 1, 2, 3013921670382547, 4083495314519225, 1088516203834739, true), (4107594811, 1, 2, 7807524709975138, 5483549734682737, 3786570349491670, false)])))) && (((checkNM1 11651305906562473 11651305906562472 1 0 [2, 5] [(2, 3, 5, 11651305906562472, 5825652953281236, 5825652953281235, true), (3, 2, 2, 10966366185999918, 4112081875708342, 3870346894800181, true), (251, 1, 2, 10144591026742553, 5080105655183971, 4423160344237167, true), (644715908951, 1, 2, 3004361044024810, 3547826875445283, 914829027837002, true)] && checkNM1 21478147284433423 21478147284433422 1 0 [2, 3] [(2, 1, 3, 21478147284433422, 10739073642216711, 10739073642216710, true), (3, 1, 2, 17944446509048907, 8337282686605979, 6965587916842851, true), (11, 1, 2, 17427857647112838, 9379166647280715, 7610469330184072, false), (523, 1, 2, 19480171990132063, 8834177778305161, 8012390465238721, false), (622230351829, 1, 2, 8934178725185430, 10508242177390520, 4371071324591447, false)]) && (checkNM1 31842550070254771 31842550070254770 1 0 [2] [(2, 1, 2, 31842550070254770, 15921275035127385, 15921275035127384, true), (3, 1, 2, 26683165251383855, 1719794939623638, 1441139998876481, true), (5, 1, 2, 8464018080640576, 12240017171455167, 3253499685734144, true), (7, 1, 2, 13479802179687337, 7446565061172532, 3152329939697381, true), (11, 1, 2, 20205901981738386, 2791707615779603, 1771496639611436, false), (113903, 1, 2, 24451637278894685, 11670930305050817, 8962013214919599, false), (121020989, 1, 2, 1144765174076441, 2719005049363269, 97750408864291, false)] && checkNM1 41380127447555177 41380127447555176 1 0 [2, 3] [(2, 3, 3, 41380127447555176, 20690063723777588, 20690063723777587, true), (7, 1, 2, 4874090160975555, 6526236909507698, 768713608945309, false), (8821, 1, 2, 2449658260435331, 14461723632967174, 856118212843347, true), (83769509951, 1, 2, 24230758586006847, 17747174051583701, 10392125799341311, false)])) && ((checkNM1 42363872915280053 42363872915280052 1 0 [2] [(2, 2, 2, 42363872915280052, 21181936457640026, 21181936457640025, true), (4139, 1, 2, 19713863263563216, 8587855473695696, 3996325096958163, true), (2558822959367, 1, 2, 24258219726017810, 12534685160552016, 7177557808022131, true)] && checkNM1 42923731025387903 42923731025387902 1 0 [2, 5] [(2, 1, 5, 42923731025387902, 21461865512693951, 21461865512693950, true), (1511, 1, 2, 17391509618981054, 18408845395998600, 7458755428075033, true), (1992623, 1, 2, 30031188913343114, 16276433518072569, 11387655223344832, true), (7128167, 1, 2, 22437130236547172, 8333387045685335, 4356035367592028, true)]) && (checkNM1 45940016099172731 45940016099172730 1 0 [2] [(2, 1, 2, 45940016099172730, 22970008049586365, 22970008049586364, true), (5, 1, 2, 9789460958789261, 19470036788978228, 4148913761815709, true), (29, 1, 2, 5196376321629901, 18657043167332219, 2110339211398271, false), (1663, 1, 2, 21917435184896875, 15806125749080162, 7540914567420719, false), (16267, 1, 2, 36643589625055448, 11761648289309205, 9381559908409414, true), (5855897, 1, 2, 42125901957495255, 21968822677328541, 20144887808243623, true)] && (checkNM1 56892843310202989 56892843310202988 1 0 [2] [(2, 2, 2, 56892843310202988, 28446421655101494, 28446421655101493, true), (3, 1, 2, 50244324519544675, 16748108173181559, 14790918034340203, false), (11, 2, 2, 6785710079331780, 16586048060021208, 1978247297001997, false), (31, 1, 2, 3412331633340481, 14732628619724507, 883636882186331, true), (701, 1, 2, 22692932089124076, 26067598466837214, 10397621340686359, false), (1803064699, 1, 2, 56666949506870389, 22331828857165183, 22243160028848545, false)] && checkNM1 63508231191783101 63508231191783100 1 0 [2] [(2, 2, 2, 63508231191783100, 31754115595891550, 31754115595891549, true), (5, 2, 2, 62123051320656585, 391171704332157, 382639846951987, true), (47, 1, 2, 17136371356542018, 29016142355688935, 7829400715630494, true), (13512389615273, 1, 2, 10932220094632934, 14384003643445805, 2476042722671466, false)]))))) = true := by decide +kernel
private theorem nm1_ok_18 : ((((checkNM1 111737031516241763 111737031516241762 1 0 [2] [(2, 1, 2, 111737031516241762, 55868515758120881, 55868515758120880, true), (2196737, 1, 2, 48270186468405367, 52217802670312755, 22557992078928737, false), (25432500913, 1, 2, 98797492047945349, 41609540300285612, 36791009848320325, true)] && checkNM1 140485272718451197 140485272718451196 1 0 [2] [(2, 2, 2, 140485272718451196, 70242636359225598, 70242636359225597, true), (3, 1, 2, 16956694129354027, 5652231376451343, 682229224061827, false), (1033, 1, 2, 88094219403553683, 52930829807087156, 33191380448701469, false), (57179, 1, 2, 135306204445206856, 54278571664398200, 52277561715209533, false), (198204119, 1, 2, 53282768626242981, 62922626746260443, 23865076369931153, false)]) && (checkNM1 140672544215634031 140672544215634030 1 0 [2, 3] [(2, 1, 3, 140672544215634030, 70336272107817015, 70336272107817014, true), (3, 1, 2, 56027488562253610, 18675829520751204, 7438266157044427, false), (5, 1, 2, 42320409866947043, 32711738244794492, 9841111339096215, false), (223, 1, 2, 41821502114340076, 54734109260219393, 16272277429232596, false), (419, 1, 2, 109937979619047035, 34969827094021302, 27329513088573557, true), (50184453773, 1, 2, 105513611779963140, 53059136577997992, 39797823871651577, true)] && checkNM1 157710093810728909 157710093810728908 1 0 [2] [(2, 2, 2, 157710093810728908, 78855046905364454, 78855046905364453, true), (107, 1, 2, 154658658840617453, 13885969902386345, 13617298867259649, false), (127, 1, 2, 46854922846881763, 38337501322816822, 11389890293125985, false), (1223, 1, 2, 131707538022815490, 78474634511877277, 65536077362326028, true), (16349, 1, 2, 145097154436019625, 38954598485926862, 35839186040235243, true), (145109, 1, 2, 74139412394021746, 15507366163327933, 7290002734434076, true)])) && ((checkNM1 166063982472424111 166063982472424110 1 0 [2, 3] [(2, 1, 3, 166063982472424110, 83031991236212055, 83031991236212054, true), (3, 1, 2, 72191934796175389, 24063978265391797, 10461179624908867, false), (5, 1, 2, 94143965816482780, 45997562822607251, 26076653814635230, false), (88423, 1, 2, 130855611511302948, 20965394399399577, 16520376446859220, false), (108769, 1, 2, 22445496175425803, 50054692169713690, 6765479093842571, false), (575551, 1, 2, 80040670634194524, 72229112034852551, 34813488635574434, false)] && checkNM1 309228295450103389 309228295450103388 1 0 [2] [(2, 2, 2, 309228295450103388, 154614147725051694, 154614147725051693, true), (3, 2, 2, 56225440032866493, 121817911827656628, 22149543871544293, false), (461, 1, 2, 87216741440868837, 8675390709114936, 2446863108933973, false), (18632700376603, 1, 2, 179169117888969773, 44016793201622860, 25503649330526789, false)]) && (checkNM1 390015506188236083 390015506188236082 1 0 [2, 3] [(2, 1, 2, 390015506188236082, 195007753094118041, 195007753094118040, true), (7, 1, 3, 48235842541641782, 70963633977260222, 8776550215051607, true), (11, 1, 2, 337046767835917261, 88849150244724845, 76782380289513647, false), (6217, 1, 2, 43989635122631927, 48370204816888908, 5455648883034323, false), (290659, 1, 2, 294076805830992783, 10938535156480092, 8247798941960915, false), (1401511, 1, 2, 165884434288788598, 14498493868508849, 6166612391703938, false)] && (checkNM1 501338414592016891 501338414592016890 1 0 [2, 3] [(2, 1, 2, 501338414592016890, 250669207296008445, 250669207296008444, true), (3, 1, 2, 484103242530310329, 172857862217907817, 166915299448268725, true), (5, 1, 3, 370743923046982618, 220006951095562931, 162696968300648308, false), (7, 2, 2, 50086247976194382, 5245431079501484, 524045144244033, true), (571, 1, 2, 125697301719115256, 9264883383862621, 2322923614464116, false), (233689, 1, 2, 141707130816244696, 64628463221300979, 18267728595277666, false), (2555873, 1, 2, 409187304310241815, 164992225803652155, 134664973087458659, true)] && checkNM1 641327568378100859 641327568378100858 1 0 [2] [(2, 1, 2, 641327568378100858, 320663784189050429, 320663784189050428, true), (43, 1, 2, 299603681205431683, 140015023680324096, 65409657384257869, true), (7129, 1, 2, 286136692462271389, 26789546906367816, 11952507146600173, true), (41231, 1, 2, 259030179624890247, 128014690400702955, 51704729196311731, true), (25370497, 1, 2, 87626246214780488, 148989062145903623, 20356761328571600, true)])))) && (((checkNM1 923472380318069459 923472380318069458 1 0 [2] [(2, 1, 2, 923472380318069458, 461736190159034729, 461736190159034728, true), (67, 1, 2, 468863451665734868, 227350251790162001, 115429790931803052, false), (1559, 1, 2, 179929358288853434, 452896697618792927, 88242392420684088, false), (31277, 1, 2, 260574157981809475, 358669617339099870, 101205012216611759, false), (141334409, 1, 2, 564237542360096779, 255330777838076539, 156005976623391199, true)] && checkNM1 2060287780214890691 2060287780214890690 1 0 [2] [(2, 1, 2, 2060287780214890690, 1030143890107445345, 1030143890107445344, true), (5, 1, 2, 213189616475556474, 904867727069983896, 93631775884744499, false), (37, 1, 2, 869236316564101053, 862317234569996784, 363812018828353237, true), (167, 1, 2, 451795981836185431, 583432675231895341, 127939669823316341, false), (47317, 1, 2, 922434054679728177, 558538863149874096, 250069564640045845, true), (704680883, 1, 2, 433944098345425425, 908201466651149329, 191288163889813445, true)]) && (checkNM1 5118853009391366227 5118853009391366226 1 0 [2, 5] [(2, 1, 2, 5118853009391366226, 2559426504695683113, 2559426504695683112, true), (3, 1, 5, 3372418820441286930, 2288429066113815174, 1507670026400060135, true), (29057033, 1, 2, 4098850443406541571, 69586740010821745, 55720615463128113, false), (29360952587, 1, 2, 2084859552789547612, 2420849260280653920, 985988598793489723, false)] && checkNM1 6147558117008131051 6147558117008131050 1 0 [2, 5] [(2, 1, 2, 6147558117008131050, 3073779058504065525, 3073779058504065524, true), (3, 2, 5, 4229438604664884979, 1409812868221628327, 969932590586356957, false), (5, 2, 2, 5333156306589604717, 3064541722245234411, 2658564539240698927, false), (17, 1, 2, 3150146758866811718, 2717842164232220067, 1392683325934040138, true), (19447399, 1, 2, 3315455556496393019, 3022445831650282031, 1630043122167532207, true), (41321843, 1, 2, 2726410096249585189, 2930334476490809177, 1299588121011694025, true)])) && ((checkNM1 9706307504727159737 9706307504727159736 1 0 [2, 3] [(2, 3, 3, 9706307504727159736, 4853153752363579868, 4853153752363579867, true), (419, 1, 2, 8578951494758742447, 161463335912987272, 142709895220694649, false), (613, 1, 2, 3938057771637008894, 2195762353853921642, 890868025564936265, true), (1153, 1, 2, 8072070566295346944, 3659455681297747128, 3043318427659496465, false), (6691, 1, 2, 3126373569094422389, 3309701671320968908, 1066045334105286265, false), (612307, 1, 2, 4050997446249227106, 1546814651262354643, 645574251488833922, true)] && checkNM1 10325234516757163111 10325234516757163110 1 0 [2, 3] [(2, 1, 3, 10325234516757163110, 5162617258378581555, 5162617258378581554, true), (3, 2, 2, 3032905579527021271, 1010968526509007091, 296959074372517861, false), (5, 1, 2, 7040984631850541337, 5075632066406637328, 3461175367832804137, true), (50461, 1, 2, 10173002153693430207, 762537601938303852, 751294961310662383, false), (2273534570539, 1, 2, 6983472372673055313, 3929950292916373557, 2658021883378916935, false)]) && (checkNM1 12947475999393952883 12947475999393952882 1 0 [2] [(2, 1, 2, 12947475999393952882, 6473737999696976441, 6473737999696976440, true), (19, 1, 2, 2812831544924369741, 628455969123495281, 136531689622697727, false), (73, 1, 2, 7443808511934905901, 945990449418621447, 543872161641471553, true), (57396817, 1, 2, 3826107437721039513, 4708261497974218340, 1391337920763705307, false), (81318779, 1, 2, 8705857172121038241, 455741958725642792, 306439988781894213, true)] && (checkNM1 19573570526972003771 19573570526972003770 1 0 [2, 3] [(2, 1, 2, 19573570526972003770, 9786785263486001885, 9786785263486001884, true), (5, 1, 3, 16165829443048247339, 7499856866489197673, 6194138508550103963, true), (67, 1, 2, 16308055655538989892, 1760091601549126833, 1466450475009493462, true), (8273, 1, 2, 18226671087738588753, 5751759898930504472, 5355968943376459533, true), (23333, 1, 2, 12523135041628699748, 9447903495857964350, 6044751578454534081, false), (151342759, 1, 2, 12666917317405686476, 5291957906325572355, 3424658426741683744, true)] && checkNM1 20059815835268382181 20059815835268382180 1 0 [2, 3] [(2, 2, 2, 20059815835268382180, 10029907917634191090, 10029907917634191089, true), (3, 1, 3, 3112496115264684443, 5649106573334565912, 876519625534477763, true), (5, 1, 3, 2644978859343171310, 5223019814147014607, 688679153577310202, true), (7, 1, 3, 12519794010225122424, 937579405982965, 585164945058874, true), (2707, 1, 2, 17352794237725148312, 2910314218494982383, 2517574648510905752, true), (4663, 1, 2, 11980551704642303902, 7803708236405872648, 4660697325537172187, true), (3783763469, 1, 2, 2180718755797038576, 6233998623781288566, 677703017521790671, false)]))))) = true := by decide +kernel
private theorem nm1_ok_19 : ((((checkNM1 20470382486170719061 20470382486170719060 1 0 [2] [(2, 2, 2, 20470382486170719060, 10235191243085359530, 10235191243085359529, true), (3, 1, 2, 9542634862965583771, 3180878287655194591, 1482823296689014411, false), (5, 1, 2, 16069453364144188362, 7173282078675236427, 5631097606944912986, true), (7, 1, 2, 8813511898181517682, 4757506404578575543, 2048341760626854062, true), (263, 1, 2, 18885105725000186067, 5858974131502279023, 5405240766175828697, true), (571, 1, 2, 16043275716353987204, 2470808761702478384, 1936449708898001491, true), (367781, 1, 2, 17788268419361651343, 4419507122943694291, 3840445044801374943, false), (882461, 1, 2, 8589227768565519480, 873517476820814842, 366521757632294497, true)] && checkNM1 28173077760708160673 28173077760708160672 1 0 [2, 3] [(2, 5, 3, 28173077760708160672, 14086538880354080336, 14086538880354080335, true), (7, 1, 3, 23802802967936977938, 3317994008105221986, 2803298890328228771, false), (19, 1, 2, 10204391066178070035, 1520291439516838506, 550655079830464085, false), (521, 1, 2, 23505115574967034123, 11903473563309317055, 9931201845449962007, false), (12705593350297, 1, 2, 23474539991004174171, 10423864532015479645, 8685434615840023313, true)]) && (checkNM1 55925319524301473357 55925319524301473356 1 0 [2, 3] [(2, 2, 2, 55925319524301473356, 27962659762150736678, 27962659762150736677, true), (11, 1, 2, 34172292303870983700, 1548367588720573368, 946105811923122883, true), (17, 1, 3, 50511339969036514318, 21452255699628443916, 19375520604326272903, true), (43, 1, 2, 18485713564165715369, 1238798998656147063, 409476130803007219, true), (379, 1, 2, 18364157173084597762, 4271941751596102739, 1402774457577907354, true), (4587744367201, 1, 2, 54133692284323420082, 10868099903071355582, 10519928734828241499, false)] && checkNM1 66552259338284845777 66552259338284845776 1 0 [2, 3, 5] [(2, 4, 5, 66552259338284845776, 33276129669142422888, 33276129669142422887, true), (3, 1, 3, 14713240074549817989, 27088499804278221256, 5988671231338135377, false), (7, 1, 2, 66286419177238238362, 10252894469429943575, 10211939719823431262, true), (17, 1, 2, 64370912183130668960, 25770524567897700955, 24925858120628396198, false), (11651305906562473, 1, 2, 51349953724521798349, 15655816925579022791, 12079612061879345797, false)])) && ((checkNM1 130217471129320380437 130217471129320380436 1 0 [2] [(2, 2, 2, 130217471129320380436, 65108735564660190218, 65108735564660190217, true), (59, 1, 2, 69387895686920633648, 10053363233023945006, 5357051655710720359, false), (571, 1, 2, 31296980967092279690, 3160123723355386087, 759516608376531366, true), (966320394856781, 1, 2, 52205161750677953838, 60929665224882851425, 24427160202802105052, true)] && checkNM1 612714022676390445719 612714022676390445718 1 0 [2, 17] [(2, 1, 17, 612714022676390445718, 306357011338195222859, 306357011338195222858, true), (19, 1, 2, 102267307301063209766, 82181294512213235006, 13716773876935683489, false), (59, 1, 2, 275870120381015737588, 138859132832806128637, 62520334565317854922, true), (10663, 1, 2, 171358568831703834056, 43749286770787792370, 12235422874285169771, true), (25629657485533, 1, 2, 372368654286285839740, 99528762783135607089, 60487258474104533588, false)]) && (checkNM1 755130217349523478409 755130217349523478408 1 0 [2, 3] [(2, 3, 3, 755130217349523478408, 377565108674761739204, 377565108674761739203, true), (11, 1, 2, 77782643359460205825, 107022503411376817885, 11023917495319377849, false), (61, 1, 2, 163483098083384496033, 377007837550262839311, 81620901757538709017, false), (140672544215634031, 1, 2, 436454103348215090443, 251342567005118716762, 145272288401460810667, true)] && (checkNM1 1288085214651901078487 1288085214651901078486 1 0 [2, 5] [(2, 1, 5, 1288085214651901078486, 644042607325950539243, 644042607325950539242, true), (17, 1, 2, 1248913806457519211685, 54475697404135973275, 52819060284620776877, true), (23, 1, 2, 732310371713995671450, 220034818107746976411, 125095589643928374574, true), (353, 1, 2, 1082689156100882935273, 204206158086309224422, 171643762737249208055, false), (911, 1, 2, 794196925501693053246, 311544999596774543992, 192089838483279858497, true), (2341, 1, 2, 902358665172042583701, 447470114171048749323, 313471911900555647723, false), (2187979991, 1, 2, 962478558644320456867, 331107342257928762304, 247408877850589828249, true)] && checkNM1 1496430299084767737833 1496430299084767737832 1 0 [2, 3] [(2, 3, 3, 1496430299084767737832, 748215149542383868916, 748215149542383868915, true), (131, 1, 2, 1410688306559966290775, 261414121640886794083, 246435697535655037771, false), (21863, 1, 2, 1183228265974565445161, 635062301578692003402, 502144113456103346537, false), (169951, 1, 2, 1471909020088066698361, 369603282235901160220, 363546772148297291897, false), (384292343, 1, 2, 1428752854432822489201, 249737411863179594594, 238442806374886836103, true)])))) && (((checkNM1 1830367931934795473989 1830367931934795473988 1 0 [2] [(2, 2, 2, 1830367931934795473988, 915183965967397736994, 915183965967397736993, true), (3, 3, 2, 356835621581555924486, 491177436784413183167, 95756488574694514546, true), (4645169, 1, 2, 1357304741743515100179, 812480075919805600774, 602492559215885849839, true), (3648489693619, 1, 2, 300424249363251596157, 380867304608857879385, 62512991020975313631, true)] && checkNM1 3765508837472625996647 3765508837472625996646 1 0 [2, 5] [(2, 1, 5, 3765508837472625996646, 1882754418736312998323, 1882754418736312998322, true), (173, 1, 2, 1862242859765193970, 1685099848348389617980, 833370812823384443, false), (263, 1, 2, 2626271107682786658858, 724045499683903780168, 504988796612114259425, true), (41380127447555177, 1, 2, 298328720302163327319, 1834275344233081666209, 145323524587490352163, true)]) && (checkNM1 5748679343730915080053 5748679343730915080052 1 0 [2] [(2, 2, 2, 5748679343730915080052, 2874339671865457540026, 2874339671865457540025, true), (3, 1, 2, 4545116565193622240059, 1515038855064540746687, 1197845241546689684299, false), (37, 1, 2, 2085983444675168711568, 2791095179428687325790, 1012785370112902325527, false), (12947475999393952883, 1, 2, 1080830649160829776805, 29105768683599508973, 5472284150780826081, false)] && checkNM1 8169654002338041643481 8169654002338041643480 1 0 [2, 3] [(2, 3, 3, 8169654002338041643480, 4084827001169020821740, 4084827001169020821739, true), (5, 1, 3, 2943710054184151101132, 3326609361000263071466, 1198652160730073759445, true), (31, 1, 2, 3053450957942253124940, 1341338864652258289354, 501332423628402891847, false), (71, 1, 2, 3226143047217478883905, 2272241130762132485891, 897293193017957326423, true), (301627, 1, 2, 8066442489324100508822, 2650641849317885147750, 2617154904136623367671, false), (307647517781, 1, 2, 3410074870760105621916, 409855568255857244316, 171076788998703908861, false)])) && ((checkNM1 8871884934629724044819 8871884934629724044818 1 0 [2] [(2, 1, 2, 8871884934629724044818, 4435942467314862022409, 4435942467314862022408, true), (11, 2, 2, 4704948625195262586329, 1078583122136053109972, 571995490816702442885, true), (73, 1, 2, 5886428918778496373949, 413795669108763153874, 274550313834607969229, true), (1213, 1, 2, 106910243928718013388, 2802440451148000468898, 33770680575270981975, true), (125441, 1, 2, 6138767709828452434060, 3915845824242291038206, 2709510783745125783187, true), (3300481981, 1, 2, 5686292766840401742816, 2813488045828351986719, 1803260168776456129536, true)] && checkNM1 15522814682152032497471 15522814682152032497470 1 0 [2, 11] [(2, 1, 11, 15522814682152032497470, 7761407341076016248735, 7761407341076016248734, true), (5, 1, 2, 5108602306873415151212, 6502453515925456158947, 2139975881435224145696, true), (79, 1, 2, 14423195832470470785565, 3397130335887985343115, 3156481418236305982091, false), (3607, 1, 2, 8362576260766277651196, 5983826556979658402568, 3223655434827589525991, false), (5447500002509899, 1, 2, 8932535032675925916178, 920593554805335076868, 529751488214911687547, false)]) && (checkNM1 20373341982146953703549 20373341982146953703548 1 0 [2] [(2, 2, 2, 20373341982146953703548, 10186670991073476851774, 10186670991073476851773, true), (2423, 1, 2, 16855004956186352154391, 2915115554350635825663, 2411695006125749759879, false), (18757, 1, 2, 8470059461426961529755, 8122411690031222232536, 3376829881177109321605, false), (112068998613317, 1, 2, 13397992420357623123627, 5092294353502714009902, 3348813425418657679697, false)] && (checkNM1 31831763185750567455319 31831763185750567455318 1 0 [2, 3] [(2, 1, 3, 31831763185750567455318, 15915881592875283727659, 15915881592875283727658, true), (3, 1, 3, 7354510188090593487099, 13062091124613720314140, 3017906412948648030159, false), (7, 1, 2, 18710242191248656147543, 2774028208043333451792, 1630532977861573560377, true), (47, 1, 2, 19429314515457545129146, 436171237020103050930, 266228047036155388871, true), (157, 1, 2, 128701072560754646646, 9102238543634098021626, 36801852804495456551, true), (178352939, 1, 2, 31170048928179809187192, 10551468172118313811263, 10332125722029961140728, true), (575882159, 1, 2, 7073936102305524742431, 5249412044177134822486, 1166570797806294627699, false)] && checkNM1 52256992562103202065727 52256992562103202065726 1 0 [2, 3] [(2, 1, 3, 52256992562103202065726, 26128496281051601032863, 26128496281051601032862, true), (3, 1, 3, 4117117016943220864211, 16046625181719993733838, 1264248674886047051077, true), (241, 1, 2, 51385804331359512787346, 4534926202806688834440, 4459323414711274023737, true), (457, 1, 2, 17924846626196115471544, 6933942587198827883902, 2378434948063267284781, false), (577, 1, 2, 50907569025073809479188, 8279717148671306466880, 8065911404165727999617, true), (1679903, 1, 2, 14943596691033692269348, 14322599583217686494456, 4095741856640786891479, false), (81583043, 1, 2, 45108505074783764652256, 1231030501993863075694, 1062631868460683729773, false)]))))) = true := by decide +kernel
private theorem nm1_ok_20 : ((((checkNM1 129892122505361737606067 129892122505361737606066 1 0 [2] [(2, 1, 2, 129892122505361737606066, 64946061252680868803033, 64946061252680868803032, true), (31, 1, 2, 121956400016940114901710, 15107927043309796753951, 14184912513417287010780, false), (1248353, 1, 2, 7408817874217149925734, 37701537306273609591027, 2150429280025465590176, false), (1678238634390631, 1, 2, 100384437985065595721255, 55785867735837804830706, 43112953057951004330975, false)] && checkNM1 212682278895581232476071 212682278895581232476070 1 0 [2, 3, 5] [(2, 1, 3, 212682278895581232476070, 106341139447790616238035, 106341139447790616238034, true), (3, 1, 5, 124914015488106516147813, 100150180767685316268109, 58820891409073700603317, true), (5, 1, 2, 75507541897336976736700, 37823046832203980552985, 13428130017215630193134, true), (433, 1, 2, 177890025233985560458882, 11902173781061258033450, 9955121814788199027119, true), (105152407, 1, 2, 49274310194224406258721, 8091134115581831455614, 1874556988502035204649, true), (155705135099, 1, 2, 174489372596109898745720, 18589004051090082001850, 15250841165068236290481, false)]) && (checkNM1 569731370739633951995501 569731370739633951995500 1 0 [2] [(2, 2, 2, 569731370739633951995500, 284865685369816975997750, 284865685369816975997749, true), (5, 3, 2, 89140281437472254758488, 3743920856797444804093, 585774587804929392290, true), (79, 1, 2, 28441844343865409678829, 210220693425731122506906, 10494532243348268996669, false), (212099, 1, 2, 479012050132305934570353, 209525323972981598472966, 176162240918273342502533, false), (262733, 1, 2, 85313983647993915259554, 271300374917666642583626, 40625664897778595934679, false), (258833087, 1, 2, 235562361072108060439239, 114183896824548607256644, 47210720198689428775773, false)] && checkNM1 823368070115768733505273 823368070115768733505272 1 0 [2, 5] [(2, 3, 5, 823368070115768733505272, 411684035057884366752636, 411684035057884366752635, true), (3, 2, 2, 312701641180259141447758, 104233880393419713815920, 39586312183597698506617, false), (43, 1, 2, 445026846165572221096872, 347230457176394281013975, 187676545713162589063488, true), (271, 1, 2, 6403999954943247653090, 404872844336985538021442, 3149023833930360458569, true), (607, 1, 2, 739474127414081644780489, 285901775825985796912214, 256770907056586716988921, false), (4919, 1, 2, 629466285409992227652182, 9186179245486561238522, 7022849605952978487771, false), (328668637699, 1, 2, 150902866144833423166746, 232783290255006653631822, 42663381013993037255767, false)])) && ((checkNM1 1538412516972738026715197 1538412516972738026715196 1 0 [2] [(2, 2, 2, 1538412516972738026715196, 769206258486369013357598, 769206258486369013357597, true), (8269, 1, 2, 409751083871461180593063, 701590704810207999074296, 186866362928337670810149, false), (34583, 1, 2, 1512692154025656875095483, 392715830969116491479493, 386150105849129546484191, false), (1344922183030637, 1, 2, 1289353106031291723767718, 460646394335808912162391, 386070610298808102007418, true)] && checkNM1 1685481483108287231551021 1685481483108287231551020 1 0 [2] [(2, 2, 2, 1685481483108287231551020, 842740741554143615775510, 842740741554143615775509, true), (3, 1, 2, 144686777078907827331161, 513598235343126468073286, 44088810307290171179179, true), (5, 1, 2, 1284167796595789691275055, 249795589725668406117546, 190319178983675812944023, true), (37643, 1, 2, 385015838811296590593568, 56024740524676460623048, 12797774810028994271677, false), (137771393, 1, 2, 1436373650715570446831498, 632087397026895968472351, 538667253919925731914926, true), (5416633583, 1, 2, 102286452078379599751615, 536483958256184034691549, 32557486532449202710147, false)]) && (checkNM1 2379324175544780703154471 2379324175544780703154470 1 0 [2, 3] [(2, 1, 3, 2379324175544780703154470, 1189662087772390351577235, 1189662087772390351577234, true), (3, 1, 2, 1302566560099172722369481, 358919205148535993594996, 196491154593010943343049, true), (5, 1, 3, 745493193930056801833935, 848312930878705940840889, 265794599488795691402075, true), (53, 1, 2, 1309249851678113464235404, 546676686578048265767822, 300814986950785726148077, false), (1496430299084767737833, 1, 2, 420824746392239213989061, 577444744835064718240759, 102131118070579151942171, false)] && (checkNM1 4482994628405877637124569 4482994628405877637124568 1 0 [2, 7, 23] [(2, 3, 23, 4482994628405877637124568, 2241497314202938818562284, 2241497314202938818562283, true), (3, 1, 7, 3382819399576465808605570, 1127606466525488602868524, 850879678927186194632053, false), (7, 1, 2, 3619796595248481630670979, 479269864995694143451379, 386986728586270313218669, true), (20357, 1, 2, 2398050382535070106045018, 1010277426143351940313614, 540419154838716685419173, true), (467081, 1, 2, 1225873100386146658673977, 117718247896160287923019, 32190008126734207165247, true), (2806421887403, 1, 2, 2993554932001408738791240, 937006398350822581794649, 625693394171523563748190, true)] && checkNM1 4685868655893799351816271 4685868655893799351816270 1 0 [2, 3, 11] [(2, 1, 11, 4685868655893799351816270, 2342934327946899675908135, 2342934327946899675908134, true), (5, 1, 2, 4602947845560457649337690, 976769995812734948090241, 959485140962991497164550, false), (23, 1, 3, 3412360850440784352493655, 890421693328900962207238, 648426225706740136160781, true), (20373341982146953703549, 1, 2, 2459582213874231888966589, 1268298179278180524557128, 665721528433806098571215, false)])))) && (((checkNM1 6836776448875607423946013 6836776448875607423946012 1 0 [2] [(2, 2, 2, 6836776448875607423946012, 3418388224437803711973006, 3418388224437803711973005, true), (3, 1, 2, 4533326425772362309439705, 767816674367748371502102, 509123509608453149674139, true), (569731370739633951995501, 1, 2, 4096, 788024049784929598071433, 472, false)] && checkNM1 37705931963947648851042431 37705931963947648851042430 1 0 [2, 11] [(2, 1, 11, 37705931963947648851042430, 18852965981973824425521215, 18852965981973824425521214, true), (5, 1, 2, 9622773235674144112914146, 14947735796059981672209697, 3814749151135821655865086, false), (409, 1, 2, 19397298713764023732947834, 7365625857076130119202703, 3789145036917200219114600, false), (1801, 1, 2, 33028705810868714407802551, 1035335717690405724197309, 906907668209267127858979, true), (5118853009391366227, 1, 2, 26877313804908745886333872, 11202039382573496242995672, 7984969792770299636318423, false)]) && (checkNM1 49780733656249037538292057 49780733656249037538292056 1 0 [2, 5] [(2, 3, 5, 49780733656249037538292056, 24890366828124518769146028, 24890366828124518769146027, true), (3, 1, 2, 10564389930370144719060869, 13072114575292964273077062, 2774143839291007792429295, true), (7, 1, 2, 6609826506204768930902777, 5935272996941522341902171, 788078477260866138845521, false), (293, 1, 2, 6414391990664062592894026, 1792222113474810858535059, 230933020183014847743482, true), (2593, 1, 2, 11514187951217625484400603, 21080101298426474460921817, 4875786886887717844406769, true), (390015506188236083, 1, 2, 22108679297012878102101204, 13287297765759704249414667, 5901170662843784886669200, true)] && checkNM1 64645317824823567398178569 64645317824823567398178568 1 0 [2, 3] [(2, 3, 3, 64645317824823567398178568, 32322658912411783699089284, 32322658912411783699089283, true), (11, 1, 2, 63406936378918874153813449, 28198804915614927763364798, 27658613019601476721519145, false), (521, 1, 2, 40145648890139824644139629, 3147580159891079681246904, 1954691417791050609545177, false), (28163, 1, 2, 37807813580999450140290168, 22204191548839425847056818, 12986121238821763582164103, false), (2433713, 1, 2, 5380797318031637336813798, 346018529979949748570878, 28801089402184322183743, false), (20571615689, 1, 2, 53983961306201444600860101, 15589220523928488082621198, 13018234048103602976967729, false)])) && ((checkNM1 68367764488756074239460131 68367764488756074239460130 1 0 [2] [(2, 1, 2, 68367764488756074239460130, 34183882244378037119730065, 34183882244378037119730064, true), (5, 1, 2, 58281173924343384589824348, 28047386247617467437173898, 23909434632595984596424997, false), (6836776448875607423946013, 1, 2, 1024, 28403030212826326052561638, 425, false)] && checkNM1 252702267619398831697760641 252702267619398831697760640 1 0 [2, 13] [(2, 7, 13, 252702267619398831697760640, 126351133809699415848880320, 126351133809699415848880319, true), (3, 2, 2, 132531043356064208223518001, 124291163960911151724001093, 65185159574779712477149039, true), (5, 1, 2, 152558399786328061534155172, 124542144292798565290100819, 75187098312404606951033050, false), (7, 1, 2, 113456302356441058636244184, 50998636022369067475221071, 22896971692531883665190234, false), (607, 1, 2, 28412817893489571810228625, 49561745245438379712971746, 5572521589964802106982305, false), (10325234516757163111, 1, 2, 223927294516098282570602056, 95998793292751319021759842, 85067499636500115530877871, false)]) && (checkNM1 321378415120425343280784047 321378415120425343280784046 1 0 [2, 5] [(2, 1, 5, 321378415120425343280784046, 160689207560212671640392023, 160689207560212671640392022, true), (2530210723, 1, 2, 159711056708995356845051693, 102980059367246783787771887, 51176598451190631934403549, true), (63508231191783101, 1, 2, 5169435654215699487113816, 157237612075885970225444311, 2529198228027362682606478, false)] && (checkNM1 456438591615810214592894857 456438591615810214592894856 1 0 [2, 3, 5] [(2, 3, 5, 456438591615810214592894856, 228219295807905107296447428, 228219295807905107296447427, true), (3, 1, 2, 433721762151568681029159937, 144573920717189560343053313, 137378514451731680613612217, false), (11, 1, 3, 353822747714487131260772958, 193341927207769877459878761, 149875083285350185277688068, true), (13, 1, 2, 298389193055762726543627016, 41185580977709437561775634, 26924393553066536787300437, true), (23, 1, 2, 435657065252590945018019472, 43718586714750761263494827, 41728091215325487642300374, false), (37213849, 1, 2, 106048348428996470824490892, 42565589209138583530296561, 9889633607790458369623036, false), (155382695235179, 1, 2, 21640614502812817518434701, 4867850837944102227445894, 230793989325537482595407, true)] && checkNM1 800766181503438739984862227 800766181503438739984862226 1 0 [2, 5] [(2, 1, 2, 800766181503438739984862226, 400383090751719369992431113, 400383090751719369992431112, true), (3, 2, 5, 180992198864183145275896894, 60330732954727715091965632, 13636180284315759317871451, false), (9787, 1, 2, 421753619240070695542905828, 258924539401484126540504683, 136372344543343167611957920, true), (264386093, 1, 2, 621264296221858281201496851, 171089256709008590861452177, 132737432118924490281660513, false), (17192737127327, 1, 2, 384886565632541535016640002, 334780824825584227004171710, 160911692929923365659289893, false)]))))) = true := by decide +kernel
private theorem nm1_ok_21 : ((((checkNM1 7955632898640258163570226129 7955632898640258163570226128 1 0 [2, 3, 5] [(2, 4, 3, 7955632898640258163570226128, 3977816449320129081785113064, 3977816449320129081785113063, true), (7, 1, 5, 2553660163657026632554389355, 2677683499495671234832775206, 859503419861484352124605387, true), (37, 1, 2, 5374846093564497043573350279, 1207983636494042751621927302, 816116858636042561606761395, true), (89, 1, 2, 1280027627674777470312258791, 2549679349349573764428734545, 410232605056112571052272919, false), (113, 1, 2, 6327801400210557020493322409, 3253860709994341723856761287, 2588076224622107473936337993, false), (151, 1, 2, 7616393335066732006816917574, 3736351328190765749864666475, 3577027964470773238102639606, true), (733, 1, 2, 5749931881301660124018723998, 102065443091642811332379424, 73767775950562325582660463, true), (1724668440015877, 1, 2, 7430271524605009620654016930, 2373853563587697575845518058, 2217092814843489155226569689, true)] && checkNM1 13140517916208739248283553333 13140517916208739248283553332 1 0 [2] [(2, 2, 2, 13140517916208739248283553332, 6570258958104369624141776666, 6570258958104369624141776665, true), (13, 1, 2, 10418649062186198917576121417, 3719419546022750652104372584, 2948995405823955479585883171, true), (252702267619398831697760641, 1, 2, 4503599627370496, 4746903936854648562547082280, 1626888295994203, true)]) && (checkNM1 15905375853069825811161603059 15905375853069825811161603058 1 0 [2] [(2, 1, 2, 15905375853069825811161603058, 7952687926534912905580801529, 7952687926534912905580801528, true), (25717853261, 1, 2, 8938419502767707932392324009, 5276776493452658203123221443, 2965415112257163713336966755, false), (309228295450103389, 1, 2, 9057603132014305192130634997, 2524497805708526500131737964, 1437620804624717188317331477, true)] && checkNM1 16877653043310031884515695043 16877653043310031884515695042 1 0 [2] [(2, 1, 2, 16877653043310031884515695042, 8438826521655015942257847521, 8438826521655015942257847520, true), (7, 2, 2, 13881839218977407117238861229, 1048323916074044270285160629, 862244532163613591273608777, true), (23, 1, 2, 15854132821189172918974288211, 1362964797278582678708097892, 1280309819807858713417774147, false), (7308050327, 1, 2, 145856848810300745631422892, 6250335594691387365333869607, 54015463613876374594607066, false), (1024605336732449, 1, 2, 5226199929345959753325923832, 209184070106438931106004342, 64774276945093931821818121, false)])) && ((checkNM1 23694052025553461261429541979 23694052025553461261429541978 1 0 [2] [(2, 1, 2, 23694052025553461261429541978, 11847026012776730630714770989, 11847026012776730630714770988, true), (3, 1, 2, 9636977073553519172614274219, 4685691650666647362938422586, 1905790658453694547679110393, true), (13, 1, 2, 17134968871812672501679810407, 10732354784347634166753546322, 7761380997759115681855352727, false), (5813, 1, 2, 3759693564183765875910125412, 749257494583258310442631473, 118889693382249938400930076, false), (52256992562103202065727, 1, 2, 12353105359739064782305867412, 10400338894111285526088973247, 5422309447003408474578657642, false)] && checkNM1 33193468960799056817437472633 33193468960799056817437472632 1 0 [2, 3] [(2, 3, 3, 33193468960799056817437472632, 16596734480399528408718736316, 16596734480399528408718736315, true), (41, 1, 2, 29176795797417305347017464034, 16028411064676757865102719143, 14088846126430290313846352246, true), (10331, 1, 2, 15899910932818315517395109211, 1266176408480007951200892038, 606507627866300409557747763, true), (690575663, 1, 2, 3191802394483264690456562435, 10253861927252947893638973890, 985986161637951424778609517, false), (14184863711323, 1, 2, 32007360029278642266475121746, 4584746722006276088915300034, 4420919041261223897523644713, true)]) && (checkNM1 66386937921598113634874945267 66386937921598113634874945266 1 0 [2] [(2, 1, 2, 66386937921598113634874945266, 33193468960799056817437472633, 33193468960799056817437472632, true), (33193468960799056817437472633, 1, 2, 4, 22128979307199371211624981756, 1, true)] && (checkNM1 101482707138216779565000146597 101482707138216779565000146596 1 0 [2] [(2, 2, 2, 101482707138216779565000146596, 50741353569108389782500073298, 50741353569108389782500073297, true), (13, 1, 2, 84276319020937768240781167162, 20343797398445888601608991301, 16894507527411986599038907180, true), (2851, 1, 2, 28982424079752904085396034977, 37247337304255087495226172310, 10637458893595003909174610413, false), (7127, 1, 2, 70841034136061096516782946377, 18243036380612779013863635707, 12734736778594603773744701323, true), (2521591, 1, 2, 56372090652449290224451201082, 16515384540481722000158548738, 9174043349159857056813706807, false), (38089921568639, 1, 2, 46934983413072993282146889680, 28141381574194747977515569391, 13015175832931543379717302170, false)] && checkNM1 401950268784569100668039811373 401950268784569100668039811372 1 0 [2] [(2, 2, 2, 401950268784569100668039811372, 200975134392284550334019905686, 200975134392284550334019905685, true), (3, 1, 2, 328798579262565167428050042949, 109599526420855055809350014317, 89653301349926967352522877929, false), (21773, 1, 2, 268423390726492425856807322202, 11806994842168618470794844065, 7884740566061729884447786968, true), (1538412516972738026715197, 1, 2, 380010005658082786844769517688, 8296976260964145939944214004, 7844089781076432068856373313, false)])))) && (((checkNM1 691531715684937419808363366899 691531715684937419808363366898 1 0 [2, 3] [(2, 1, 2, 691531715684937419808363366898, 345765857842468709904181683449, 345765857842468709904181683448, true), (89, 1, 3, 240180448364376808826240396141, 266242856757894974891088202412, 92470565354456974807600141419, false), (69467813, 1, 2, 317046730361798271248878324811, 91465570885949602883098971652, 41934244709721341690199062781, true), (55925319524301473357, 1, 2, 597973077821609560876630372795, 176161662903412813409551017744, 152328417296365340569581721765, true)] && checkNM1 700300911077920405957863180257 700300911077920405957863180256 1 0 [2, 3] [(2, 5, 3, 700300911077920405957863180256, 350150455538960202978931590128, 350150455538960202978931590127, true), (2678743, 1, 2, 608376675876070386448390827028, 65825376897144872350400044750, 57184880601302842941929354857, true), (8169654002338041643481, 1, 2, 194415452987458947143596097455, 196712593240766353128951046962, 54610764199028798158043219357, false)]) && (checkNM1 816863094618753447482814420667 816863094618753447482814420666 1 0 [2, 3] [(2, 1, 2, 816863094618753447482814420666, 408431547309376723741407210333, 408431547309376723741407210332, true), (3, 1, 3, 517579342742087206614842401616, 99761250625555413622657339683, 63210546381707218714817780132, true), (5701, 1, 2, 590720728855392351001297045260, 395628946363423626608404337133, 286102066664142733024605779344, false), (1111860157, 1, 2, 644681340047140263548739910379, 218720731097716209588234967855, 172617878012931751727437143567, true), (21478147284433423, 1, 2, 109118932566406137480213384365, 110884531104040116353860940327, 14812276074054302255874319081, true)] && checkNM1 1817186740124195326154420433013 1817186740124195326154420433012 1 0 [2] [(2, 2, 2, 1817186740124195326154420433012, 908593370062097663077210216506, 908593370062097663077210216505, true), (3, 1, 2, 334046829449599808076025779393, 717077856524598378076815404136, 131817814400398914924786587101, false), (41, 1, 2, 922654636217610782247769280058, 872764978107660482046017824620, 443135884496030999418643231103, true), (61, 1, 2, 809654904887565388074783294424, 165265829840288158875287644795, 73634859195240424024949971868, true), (97, 1, 2, 1670207357636228905647961000873, 167766968410833916526066130691, 154197484948051620532706414581, false), (207178897, 1, 2, 599419322650151033619031953219, 589265869759874416250869320326, 194375922250112533087613820159, true), (3012918405723139, 1, 2, 1275294975105857956990318216670, 597149563721795184524336164365, 419077368982459820894147490322, false)])) && ((checkNM1 1982115882835268242353521749817 1982115882835268242353521749816 1 0 [2, 3] [(2, 3, 3, 1982115882835268242353521749816, 991057941417634121176760874908, 991057941417634121176760874907, true), (11, 1, 2, 1042100981195454128098958787630, 712529826197593025260661135106, 374613834358366262463064212275, false), (43, 1, 2, 1638040978638337079337615299231, 688642335444113082958842544223, 569101118078480189105962114217, true), (268449141731, 1, 2, 1392467346877044511235111774224, 856751265070355698325997779544, 601881136888714712257623903583, true), (1951263379834229, 1, 2, 1746058480797870559596265363764, 265254715539993319352688577458, 233664565049410896236101633309, true)] && checkNM1 20599911458434972442256299303411 20599911458434972442256299303410 1 0 [2, 3] [(2, 1, 2, 20599911458434972442256299303410, 10299955729217486221128149651705, 10299955729217486221128149651704, true), (5, 1, 3, 1338028545705676041373685142334, 6981553091877082525206990803689, 453473664153358335826298002658, false), (73, 1, 2, 18518499052511857131319614658634, 5952723164755070980165816680566, 5351260781329447333095401958407, true), (1619, 1, 2, 10385187909335355361270210556937, 3938180979180062645883126375329, 1985384722273094625814916531613, true), (1627, 1, 2, 11700115275372730850430877735589, 9566921679548856932152097499422, 5433716873348543974861028378285, true), (44579, 1, 2, 13219610922114979971620215080613, 6353012913602290511426596714586, 4076928149446272239385891985021, true), (73477, 1, 2, 17132581843485745003953915524698, 6025900946998657034107880355083, 5011635188991054785212932608732, false), (3270591875923, 1, 2, 11201396521281457251271436556038, 9046726667849600209032149950131, 4919243115714510560957757699968, false)]) && (checkNM1 68185240355017808709711018629051 68185240355017808709711018629050 1 0 [2, 3] [(2, 1, 2, 68185240355017808709711018629050, 34092620177508904354855509314525, 34092620177508904354855509314524, true), (5, 2, 3, 37720771483346958848162543117183, 33070737605013076414840730965774, 18295069863937584474472085181919, false), (13, 1, 2, 43454256286268560994970602919609, 31911758347666553219480359113542, 20337271212433645262074140252285, true), (131, 1, 2, 44384356080504256236367806782640, 19917442196788245776012859816154, 12965017679373105688381147822655, true), (800766181503438739984862227, 1, 2, 43644985353037481628462360358103, 33366683744778966742656142378102, 21357824886117635451215367354655, false)] && (checkNM1 329096571781659034757058557999221 329096571781659034757058557999220 1 0 [2, 3] [(2, 2, 2, 329096571781659034757058557999220, 164548285890829517378529278999610, 164548285890829517378529278999609, true), (3, 1, 2, 237324222246606508208067725854769, 30590783178350842182996944048150, 22060192807275217920147748014019, true), (5, 1, 3, 226029027196810596390818658175551, 67458371900133631209823553683549, 46331537561515350180928206306769, true), (53, 1, 2, 107580550392316180055588602483793, 90271553659615385573995361591666, 29509463969482039803302464655613, false), (59, 1, 2, 113792473551406793259609926377206, 107892014563779981839050986448547, 37306068389561873381925949789254, true), (2539, 1, 2, 154692501494070980550467013831605, 65820869999934153559575959193075, 30939231532199513483891392335119, true), (16307443, 1, 2, 114435381840808253314779502637, 57184571331916532830165585965506, 19884553097418522941882975515, true), (42363872915280053, 1, 2, 307972195108030185680702917017868, 86167617294194004701121769418283, 80636604938345776010551917289522, false)] && checkNM1 7789119605022351480194233615709309 7789119605022351480194233615709308 1 0 [2] [(2, 2, 2, 7789119605022351480194233615709308, 3894559802511175740097116807854654, 3894559802511175740097116807854653, true), (17, 1, 2, 4732460557955290922589729415236417, 1394050234776942083685941624909607, 846987604046588550539659752043157, false), (199, 1, 2, 3971422413903283220391293308951285, 3224016030165736599738776858330465, 1643822431064973761520184313091929, false), (122839, 1, 2, 3615062004275879781130974656079373, 772818868179705671371921346110744, 358678293339151610821564294530763, true), (4685868655893799351816271, 1, 2, 2276997948393423762567229369301194, 1489032918937205882274296928539088, 435289875292723752612152593516987, true)]))))) = true := by decide +kernel
private theorem nm1_ok_22 : ((((checkNM1 8293640281926827468568774856271333 8293640281926827468568774856271332 1 0 [2] [(2, 2, 2, 8293640281926827468568774856271332, 4146820140963413734284387428135666, 4146820140963413734284387428135665, true), (7, 1, 2, 5557615095859625846154204805295791, 1142119911876073205378624709652129, 765340989933753187685557695511273, true), (163, 1, 2, 6127058298349085748166213434345976, 933713019715937149286521379099933, 689795302334718535105585684132978, true), (1817186740124195326154420433013, 1, 2, 4782566385456920432032464856268234, 3488850815374457824067825940037800, 2011862109554544029872287346019803, true)] && checkNM1 1298052557941234459348880707849885949 1298052557941234459348880707849885948 1 0 [2] [(2, 2, 2, 1298052557941234459348880707849885948, 649026278970617229674440353924942974, 649026278970617229674440353924942973, true), (19, 1, 2, 352289015198874686308123874400441152, 410221761610129704113631871319072055, 111333412138557412556071209228598994, false), (29, 3, 2, 1137402009371809905100552449443262369, 237875838227262415273725810320380150, 208435671364349098611942202366278251, true), (700300911077920405957863180257, 1, 2, 322252342554749603427435773309735800, 173433166178862719534689074709652417, 43056225833003523740911965372949016, false)]) && (checkNM1 2727186378144304728276139698640060699 2727186378144304728276139698640060698 1 0 [2] [(2, 1, 2, 2727186378144304728276139698640060698, 1363593189072152364138069849320030349, 1363593189072152364138069849320030348, true), (3, 1, 2, 54882628789289765900122299258078911, 890767916451671654125339133127327262, 17926052024831344897718626235212281, true), (89, 1, 2, 1549640129018828784978698038907286018, 1240470982893843597782360754338794003, 704859641930205684123928464507908950, true), (43283, 1, 2, 1327435884553327038216395699810737346, 214200761757558533628962049420131234, 104260486167841917011115980987705971, true), (48023, 1, 2, 2340462119237317274674906380124900548, 67636003293563468514777982378021959, 58044989104451870422223529141086626, false), (158591, 1, 2, 1904579741862377232963600729862675364, 1295389250279666504237814004382587751, 904658421470891901683415027691092988, true), (141529517, 1, 2, 2062536313042159090920224679235959264, 798747615729478975719693654109759482, 604082645616207629544630566871931333, false), (109466531689, 1, 2, 631341549343073158418500023606336819, 1279151077380196468009312588058232830, 296122490750554278650172641190757761, true)] && checkNM1 19097408438983252022539161225952766209 19097408438983252022539161225952766208 1 0 [2, 7] [(2, 8, 7, 19097408438983252022539161225952766208, 9548704219491626011269580612976383104, 9548704219491626011269580612976383103, true), (3, 1, 2, 13265504193885547890230683128292256453, 1943968081699234710769492699220169918, 1350325455045552878658537287303364215, true), (4813, 1, 2, 16646338310380419820232444167581246113, 8039772760232512015552160646021856030, 7007902550391107879794155669562721729, false), (952487, 1, 2, 14839231000341328128391075658706101514, 2573047741754325819803716975879723233, 1999331476665629501217244199002946792, true), (48544627, 1, 2, 6308782163120565555569120194625265830, 1994656715727214696299058248966343286, 658929966855673861048401654691064077, true), (111737031516241763, 1, 2, 1845902518056197956433990384239222941, 9507681693400923358653901689019858884, 918986135464355078086510394401264751, true)])) && ((checkNM1 52015740722339263184737092085706765503 52015740722339263184737092085706765502 1 0 [2, 3] [(2, 1, 3, 52015740722339263184737092085706765502, 26007870361169631592368546042853382751, 26007870361169631592368546042853382750, true), (3, 2, 2, 22214899566923611900424192463338998518, 24743546763087625028387094849681921341, 10567482047514122155964513125667092766, false), (7, 1, 2, 12688014028304361749159505241795494907, 9836102228910883954000932625203126362, 2399285318850776835260246719466150491, false), (53, 1, 2, 30065357041984066643740720336996530952, 25196274073522153145228738620824383969, 14563571827071768827890722545602234840, false), (7789119605022351480194233615709309, 1, 2, 47404553940103259545274980081578848679, 10077999455460625400974577212876094272, 9184586476330569670614344758422698305, true)] && checkNM1 175681364672130491010829209764148822893 175681364672130491010829209764148822892 1 0 [2, 3] [(2, 2, 2, 175681364672130491010829209764148822892, 87840682336065245505414604882074411446, 87840682336065245505414604882074411445, true), (7, 1, 3, 33341938806002381184767385536442418758, 43368471013246972723653440390103375166, 8230747235668277640214707413919606377, true), (126039413077, 1, 2, 6312455940412057949602191141424407252, 79590576141196105281513130879512463336, 2859791111601107326743512391863978109, false), (49780733656249037538292057, 1, 2, 107389584680439499968378205674815858679, 86898380269767885457406450754010635299, 53118786867288411510985448070124753797, true)]) && (checkNM1 176558962126729056023105813169324354221 176558962126729056023105813169324354220 1 0 [2, 3] [(2, 2, 2, 176558962126729056023105813169324354220, 88279481063364528011552906584662177110, 88279481063364528011552906584662177109, true), (5, 1, 3, 71449616443160686115902864399013527613, 17625462669569456555014118198839848179, 7132645843659135304765914607031691369, false), (47, 1, 3, 127057791261656294650029748713957487797, 29285093096236324749781513490716462130, 21074541903055648816142226230399265699, true), (229939, 1, 2, 153819573592044936389849764032583835165, 50317483239263044269583449152272788727, 43836992032910166569121130457459531449, false), (816863094618753447482814420667, 1, 2, 42356992671482796706498237848613343279, 39308305341878152653060446088534237785, 9430173247729356427903665843483566811, false)] && (checkNM1 973331161941773989917491086530733253411 973331161941773989917491086530733253410 1 0 [2] [(2, 1, 2, 973331161941773989917491086530733253410, 486665580970886994958745543265366626705, 486665580970886994958745543265366626704, true), (5, 1, 2, 332183057348689503088626152347204929055, 469783313958381190258759708547369427703, 160329868829813252618271196891486969051, true), (7, 1, 2, 730053808720077605102650416145538484418, 324279524867876859293111432946958630986, 243228113386852422829461221587864649251, true), (859, 1, 2, 727621442517370436874901783659431746448, 366839045892653167209231373894151927564, 274233443026327016318742101883115157319, false), (76109368567, 1, 2, 251425143860824984798972178629353691294, 319488802659740236080659962239743271927, 82528456204357315763712500741322472510, true), (212682278895581232476071, 1, 2, 180605892511836878325151473710221452715, 64793949320011826184474304653653457722, 12022803238891371214021166097851778337, true)] && checkNM1 1587222472079985351856713304608515326819 1587222472079985351856713304608515326818 1 0 [2, 3] [(2, 1, 2, 1587222472079985351856713304608515326818, 793611236039992675928356652304257663409, 793611236039992675928356652304257663408, true), (3, 1, 3, 758169305795630978757027439192060099151, 276351055428118124366561955138818409222, 132004738803413193509628224492495219921, true), (97, 1, 2, 1310066977332893632036685870107811162075, 654483768060053746046777905675821787239, 540199995160268344231019894385536420615, true), (2727186378144304728276139698640060699, 1, 2, 281707417434683577876930917786536472246, 366236182726745495278856588598293732143, 65001252831234609982393242873377823486, true)])))) && (((checkNM1 2830626713580543392758589957613732215371 2830626713580543392758589957613732215370 1 0 [2, 5] [(2, 1, 2, 2830626713580543392758589957613732215370, 1415313356790271696379294978806866107685, 1415313356790271696379294978806866107684, true), (3, 2, 5, 2223574410418472531800606029109964468965, 741191470139490843933535343036654822989, 582236569136979542389874816164505179807, false), (5, 1, 2, 299027590684388980481611702259974444676, 485712382449484541248069956296752439028, 51310687768407200989244513589352424369, true), (473758979, 1, 2, 2637367146698997866468604400960446221559, 436596015134154834201963020006532449191, 406787649240403583821646778555905341387, true), (66386937921598113634874945267, 1, 2, 1755938366035988305417437833473654951086, 161710476082533937061642566330088645101, 100314756368594102072281972212665066104, true)] && checkNM1 3075424546923910150921210568932631570917 3075424546923910150921210568932631570916 1 0 [2, 3] [(2, 2, 2, 3075424546923910150921210568932631570916, 1537712273461955075460605284466315785458, 1537712273461955075460605284466315785457, true), (3, 1, 3, 1121796757292767418147872291434540344087, 651209263210380910924446092499363742276, 237536128310837618292497328654578162955, true), (31, 1, 2, 2784924100711728408732639579311411399739, 744405170537393472407597474475827384844, 674089664205084047143904185220601932869, false), (43, 1, 2, 2051351087178028470229924354617942940813, 1500108371387081363889719424876126291044, 1000593216181377523133317617709582492931, true), (53, 1, 2, 277677047954869881928288905891673833081, 49188945807302133247885870833655299953, 4441221384359868718031173299185431467, true), (79, 1, 2, 1509358081171157494149769133084171663033, 167786139562759721348995944007900312461, 82346148245082844905909707058352037003, true), (2887, 1, 2, 2380877343506184563275951226709299000942, 856810725778500487183547279316182878897, 663310451469058070710903701548251869228, true), (15905375853069825811161603059, 1, 2, 534328745631781440983677395772672429442, 1326366688389066918924866624227385865393, 230444882662973871527773385414679821936, true)]) && (checkNM1 14460775197854389637587862368854678096547 14460775197854389637587862368854678096546 1 0 [2] [(2, 1, 2, 14460775197854389637587862368854678096546, 7230387598927194818793931184427339048273, 7230387598927194818793931184427339048272, true), (3, 3, 2, 384117754103992135469493991970994316873, 128039251367997378489831330656998105625, 3401072833213604813615857760958582883, false), (31, 1, 2, 12133800532402400556929010947966818049366, 984328366811352385115010005923914199041, 825933872690760400802466802367805388978, false), (26249, 1, 2, 2440234205639164366525348980861979538087, 1899338094369777533494264839191375515848, 320510465209522713608994312431644465541, true), (329096571781659034757058557999221, 1, 2, 1531538685858636809265127252297775544986, 1007536248505760071276635129616035897868, 106708023662549331756941469511580746223, false)] && checkNM1 112578971262926177006208457916773567644101 110890041672100 1015230669637768859177029321 45480189954520 [2, 3] [(2, 2, 2, 112578971262926177006208457916773567644100, 56289485631463088503104228958386783822050, 56289485631463088503104228958386783822049, true), (5, 2, 3, 99631651317494978252517138070164399134121, 38020911855365698158660177640955492908385, 33648257665279233615694164498475221010299, true), (37, 2, 2, 26260493599548389489596443472089723671240, 1976756703034581650670152999922768207822, 461103935891079630192591559365439279559, false), (810007609, 1, 2, 97311798481748826410792617598132616032574, 17726284523367527250842251083801754603960, 15322369782003352543451173782554986995179, true)])) && ((checkNM1 9977934886519528849935625034509727886617431 9977934886519528849935625034509727886617430 1 0 [2, 3, 5] [(2, 1, 3, 9977934886519528849935625034509727886617430, 4988967443259764424967812517254863943308715, 4988967443259764424967812517254863943308714, true), (3, 1, 5, 428267226664563550373444823232869598462005, 3468734037728030800103023285914199161693146, 148883022716631533954222081320501870429535, false), (5, 1, 2, 3474888416182053225220455801614551003758208, 1721789252011852991494644409066507291674895, 599625633457077976523536517910359752707344, true), (23, 1, 2, 1187267667761192934525849146635923205858976, 3485854229766946219780503210645722492411233, 414779417645059377543507323341390294227954, true), (14460775197854389637587862368854678096547, 1, 2, 1302448534841351555518448352932837234079938, 2318058705312077773879901859345318121186296, 302582868975113842675400675120985960308321, true)] && checkNM1 1297096563059090794646845262096984189067958859 1297096563059090794646845262096984189067958858 1 0 [2] [(2, 1, 2, 1297096563059090794646845262096984189067958858, 648548281529545397323422631048492094533979429, 648548281529545397323422631048492094533979428, true), (733, 1, 2, 404743476540954844369043091262246284002933725, 415222040952306076826854790531922024552037731, 129565074164652599655303123061376440778017055, false), (947, 1, 2, 977825754666152743450535378815013641296345095, 102298922080501735569646835597672040793712389, 77118792489116752942371528957326203486671613, false), (117439346051, 1, 2, 977421175688456880780611721808182905340795890, 289704861855304925283575497525887962396105295, 218305772092601145875440828478847142431485984, false), (7955632898640258163570226129, 1, 2, 1106293327375722115687705441783449413734567396, 180092303536540489795699449730992133103196771, 153600679693668666061156538693518753886603294, false)]) && (checkNM1 12865339436229363305658358566939948939969184987 19289896436695442118 666947045488302705564102127 14293447559365337088 [2, 3] [(2, 1, 2, 12865339436229363305658358566939948939969184986, 6432669718114681652829179283469974469984592493, 6432669718114681652829179283469974469984592492, true), (3, 1, 3, 11088139244011581839864840190163717662379371821, 592400064072593821931172792258743759196604388, 510566738729084382748880040876733127998653757, true), (11, 1, 2, 5189917338068096216152683638890827064179475713, 435608467720902879560709795067815589345980468, 175725790247520169656059817898576422577726291, false), (71, 1, 2, 10951233475872401084736649751030331780070393809, 5253011584736112390128975666173670304890842053, 4471468211239666146553155932128633560283473629, true), (7229, 1, 2, 11384555574488330210859412375164151302856968054, 3308248298014335486582323234060819343875405513, 2927473215117056539259417921697757074149413370, false), (262597, 1, 2, 5039570393316450501311905076067518380489057610, 4699036631166447728271402956509418846022359432, 1840691883872788348622217042143293638960975147, false), (2168501, 1, 2, 768955903838961393773584216556972443412560203, 5731285400638331017398016917979387815153396593, 342556507525661361709995223325371469855652555, true)] && (checkNM1 13755200516415211141244730819411212800405300447 13755200516415211141244730819411212800405300446 1 0 [2, 3] [(2, 1, 3, 13755200516415211141244730819411212800405300446, 6877600258207605570622365409705606400202650223, 6877600258207605570622365409705606400202650222, true), (3, 1, 2, 9226234279835475437579053264558526691163219530, 6094722250998315614970136124754632969882460454, 4088005499529521130304666897729124018585077195, true), (13, 1, 2, 11936709477660269863451970083799228833710415184, 3414013858671988567353690423861737896336919396, 2962667940393934297627420720810493762241302661, true), (761, 1, 2, 3256644179064576900689868906432693653485719291, 6876216037876795783345231522418690413615143484, 1627994365259749138858976956307453845527030663, false), (829, 1, 2, 1541539258205155320201188198022291427442440834, 3107412139043636974046788176471204340801353550, 348246308590157331280595027105822759525849233, false), (859, 1, 2, 3494494489109018885424024466116267315050985869, 4130825748005541440398298919865003607693837432, 1049432016250752375345101805376320602258543425, true), (15797, 1, 2, 8917545588585814173075459925672637876197711419, 645120957144433277728201388894435318146182887, 418234219022993960927917913999586311240497995, true), (20599911458434972442256299303411, 1, 2, 8547609309471547586108877275192092363860020979, 1392840953344947897375770888221501255370154601, 865524300079576302172273306822107233011836957, false)] && checkNM1 106132056682051891672713447826183496131435274633 106132056682051891672713447826183496131435274632 1 0 [2, 3] [(2, 3, 3, 106132056682051891672713447826183496131435274632, 53066028341025945836356723913091748065717637316, 53066028341025945836356723913091748065717637315, true), (9631, 1, 2, 93429908823721428646382147575249500052129943560, 11715720550002227759246998816767108107376869113, 10313554047766007286842066010028006697009634896, false), (81615595858213, 1, 2, 70911519277865763718394277051362257427697284936, 34858488449423699248803490313905073446414489232, 23290497263081777923125076422674411114832277943, true), (16877653043310031884515695043, 1, 2, 3116538802816996649992977751491494605563977349, 48556677347456048138476377044137614534762087629, 1425853543407335350326092677154406548078198221, false)]))))) = true := by decide +kernel
private theorem nm1_ok_23 : (((checkNM1 202328219696818287315297260164517482579621527109 202328219696818287315297260164517482579621527108 1 0 [2] [(2, 2, 2, 202328219696818287315297260164517482579621527108, 101164109848409143657648630082258741289810763554, 101164109848409143657648630082258741289810763553, true), (3, 1, 2, 93212308704987325444239588404954506756829502926, 36371970330610320623685890586520991940930674727, 16756512421973352274756053990339928961502783986, true), (97, 2, 2, 69999326497152634673205550944581295646039239458, 8962687070280457773325417673659940437866852437, 3100813418239334526360941218586020829720224612, true), (1129, 1, 2, 8742420933848486659171698751124800687610729229, 6378216989368402815139842551638242880461438783, 275597036399758653296822589398686549827090647, true), (1587222472079985351856713304608515326819, 1, 2, 128674784339680548203680484541723217229153512422, 73956386505778579455414435884449753926829979786, 47034082039732237658480228391187891965129537623, false)] && checkNM1 628825178788355584996152296265647978118944649407 628825178788355584996152296265647978118944649406 1 0 [2, 5] [(2, 1, 5, 628825178788355584996152296265647978118944649406, 314412589394177792498076148132823989059472324703, 314412589394177792498076148132823989059472324702, true), (2312407, 1, 2, 553718880700990301182810598784403030320054476031, 72889511055961642433539547653851081665913935016, 64183655232313225237276843902921147830543982097, true), (10347207757813, 1, 2, 63370320419128877716208083947471448364547815026, 46575357433718194584088824964658172572565282999, 4693665940503896796478252920564157421552262968, false), (13140517916208739248283553333, 1, 2, 410881679002046792185229663842766878632858713297, 208258121879303235221272293093081781013860712736, 136078276872531557833246402270196954844029228351, false)]) && (checkNM1 662329572107526645721868614296672740604610291631 662329572107526645721868614296672740604610291630 1 0 [2, 11] [(2, 1, 11, 662329572107526645721868614296672740604610291630, 331164786053763322860934307148336370302305145815, 331164786053763322860934307148336370302305145814, true), (5, 1, 2, 244049090175116958414613490798966458623709525029, 28311098136150176736376423962803705248217989259, 10431812247187722355075040876902299099310706563, false), (4629487, 1, 2, 643505349479674882811162144459197856287386201607, 300601326523503815950411186920540255306559808366, 292057866392770974038801297741674486214749860445, true), (14306759520169872941037929565342180258949, 1, 2, 15919048069241482917599858644169558752474936896, 246374249532934276940261604922269096263479882217, 5921589019282605912757830371796666830960522536, false)] && (checkNM1 809312878787273149261189040658069930318486108437 809312878787273149261189040658069930318486108436 1 0 [2] [(2, 2, 2, 809312878787273149261189040658069930318486108436, 404656439393636574630594520329034965159243054218, 404656439393636574630594520329034965159243054217, true), (202328219696818287315297260164517482579621527109, 1, 2, 16, 377679343434060802988554885640432634148626850604, 7, true)] && checkNM1 1348209799956398439634045470860778417996592021361 1348209799956398439634045470860778417996592021360 1 0 [2, 3] [(2, 4, 3, 1348209799956398439634045470860778417996592021360, 674104899978199219817022735430389208998296010680, 674104899978199219817022735430389208998296010679, true), (5, 1, 2, 961125502039007108911506660997227704501307618799, 192545377383776549265628162811455679273361713595, 137263705180942337611158267392357548375618525451, false), (166063982472424111, 1, 2, 1040229634260510328260028835492543849630969018028, 409686577491751436398255086972285785215358508466, 316099258942834594741904835310425938977609988021, true), (101482707138216779565000146597, 1, 2, 1265805549713646703660381674609259326682856935091, 554654917282585249527254854716422311942250775583, 520753722821897406610085433368802087957207072511, false)]))) && ((checkNM1 1462523407946554305544931475774674731552832313923 1462523407946554305544931475774674731552832313922 1 0 [2] [(2, 1, 2, 1462523407946554305544931475774674731552832313922, 731261703973277152772465737887337365776416156961, 731261703973277152772465737887337365776416156960, true), (1031, 1, 2, 146286465595131952580248193481250433543871545656, 436896309202763514385923332368369187010092489332, 43699824944727150523100377867213173403433791033, true), (5021, 1, 2, 320685174181537127146754628414162837490110702373, 699083456182148769032571927246270329448776521611, 153286914038503978278814520561282952406318974191, false), (661361, 1, 2, 56629113194447875924823104710715558749583011638, 483764319203632753817116288177561385690888933999, 18731422856391401734382730829343976745249511294, true), (664612733, 1, 2, 543454756358977790753635077235347057883679453907, 617827460046481621677880740776698261381012834405, 229576682292470111533192227761061312223720095923, true), (321378415120425343280784047, 1, 2, 1230108875340027261457773646116798046827258943723, 136287767893842987247649660119524850138627086857, 114629818555782283393685054894381926269061782185, false)] && (checkNM1 2512957088102484450729404783593477018187332447483 2512957088102484450729404783593477018187332447482 1 0 [2] [(2, 1, 2, 2512957088102484450729404783593477018187332447482, 1256478544051242225364702391796738509093666223741, 1256478544051242225364702391796738509093666223740, true), (3, 3, 2, 827411919741417371512681092685812958725580810642, 275803973247139123837560364228604319575193603548, 90810740882583352618069183602949369185471337543, false), (389, 1, 2, 338843472283744829837296236432011352848502030972, 463357558808043962820963211864778153106002078604, 62478458099732596431800382879468640523908239295, false), (52691, 1, 2, 1285262799455392410317864367854007572115456987156, 695159634012472068802194291942175865129544630711, 355542409183717149423305385568434717744408388988, true), (70489, 1, 2, 1832015025312010231030548148733342210704750714027, 61798539502779519256486287248856262630476031583, 45052839719168602689388023230091791253198604079, true), (854228863, 1, 2, 1408180503939623864135711468529090817330242836900, 954576320397100837185737016782496521603021519927, 534913934770222764202439964155011704020680276684, true), (37705931963947648851042431, 1, 2, 1266912960698940080962939763140323395063538688121, 684192464366099236942775380148261054533261769008, 344937167778094644563740761776978789749835129267, false)] && checkNM1 22671837867791452776845194649146835292434628600079 22671837867791452776845194649146835292434628600078 1 0 [2, 3] [(2, 1, 3, 22671837867791452776845194649146835292434628600078, 11335918933895726388422597324573417646217314300039, 11335918933895726388422597324573417646217314300038, true), (3, 2, 3, 16789137803160859630932887318017948471346407957475, 1960900021543531048637435777042962273696073547534, 1452101980964037168740590687244607430172944285685, true), (7, 1, 2, 8451966561783261422039172330600557557512856251024, 606699515331642568501712029638917957855442094191, 226175047939890389370727748485323989515720168448, true), (9421970617, 1, 2, 5373869144310714530496000745790842351176233104194, 9882447145018516408354150223927443380991437587018, 2342420499501828205776759898316684315898666875525, false), (19097408438983252022539161225952766209, 1, 2, 14553022928214277536630092790497455839992103869087, 11177107491707204110387052667020377882663766364648, 7174570608102883912122167221526213595273991036351, false)])) && (checkNM1 115222911687816753072257136916847067721009187891690327 115222911687816753072257136916847067721009187891690326 1 0 [2, 5] [(2, 1, 5, 115222911687816753072257136916847067721009187891690326, 57611455843908376536128568458423533860504593945845163, 57611455843908376536128568458423533860504593945845162, true), (57611455843908376536128568458423533860504593945845163, 1, 2, 4, 38407637229272251024085712305615689240336395963896776, 1, true)] && (checkNM1 297402184147368599659288887441244709842136156177789381 297402184147368599659288887441244709842136156177789380 1 0 [2, 3] [(2, 2, 2, 297402184147368599659288887441244709842136156177789380, 148701092073684299829644443720622354921068078088894690, 148701092073684299829644443720622354921068078088894689, true), (5, 1, 3, 133160155282315155558760625743046010801841831980489272, 17519424623406692838112846437070157064685869195372930, 7844223841186245798813344189755528111573336527887651, false), (61, 1, 2, 53730915799396276196481777432576072075666661020663751, 76883486628677222851001972272908533428930835927827087, 13890349051244573398792426950902920152736706891554271, false), (659, 1, 2, 205957500542600554777892325871966793592992646870119874, 49401624549909871151243567801844960828012370432509672, 34211702729128850150578914068550340641767360974275797, false), (130682161, 1, 2, 210394152092811312931990806158683949027188303635642565, 12672031530966706435130223112647905365903456058886638, 8964699895848762679361382038854872564781183060629451, true), (2830626713580543392758589957613732215371, 1, 2, 102692085696409673670704982011366765770053125047510025, 6047320067317829149551476006692871947617526927458652, 2088121552862896523115472927759658532240255887147629, false)] && checkNM1 44372913938119320666150073985606833205961661651274374649 44372913938119320666150073985606833205961661651274374648 1 0 [2, 3] [(2, 3, 3, 44372913938119320666150073985606833205961661651274374648, 22186456969059660333075036992803416602980830825637187324, 22186456969059660333075036992803416602980830825637187323, true), (11, 2, 2, 44294267122781887241609773323903393341167160332633455645, 22079595709798930548345436696293088949198223096309131923, 22040461703658712156200442023566794230677362824587672939, true), (4594115681, 1, 2, 17549392561046827263999165678566413238327076117100881151, 7460956392568687865768783155109594374422349907294065075, 2950792296323760358793204589724011227275874099649098401, true), (9977934886519528849935625034509727886617431, 1, 2, 24850451531963515569472647679054870003551991625645538799, 10294879494151631863939848981550492576247206703591853143, 5765508306567239938156589954270147570179364114297904937, true)])))) = true := by decide +kernel
private theorem pl_0 : Nat.Prime 1012259 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_5, ⟨ps_303, trivial⟩⟩⟩
private theorem pl_1 : Nat.Prime 1024091 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_2, ⟨ps_350, trivial⟩⟩⟩
private theorem pl_2 : Nat.Prime 1029013 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_1, ⟨ps_342, trivial⟩⟩⟩
private theorem pl_3 : Nat.Prime 1061453 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_3, ⟨ps_37, ⟨ps_46, trivial⟩⟩⟩⟩
private theorem pl_4 : Nat.Prime 1092331 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_15, ⟨ps_47, trivial⟩⟩⟩⟩⟩
private theorem pl_5 : Nat.Prime 1094833 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_1, ⟨ps_219, trivial⟩⟩⟩
private theorem pl_6 : Nat.Prime 1100249 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_22, ⟨ps_139, trivial⟩⟩⟩
private theorem pl_7 : Nat.Prime 1135237 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_0))))) ⟨ps_0, ⟨ps_1, ⟨ps_346, trivial⟩⟩⟩
private theorem pl_8 : Nat.Prime 1193459 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_0))))) ⟨ps_0, ⟨ps_3, ⟨ps_341, trivial⟩⟩⟩
private theorem pl_9 : Nat.Prime 1196267 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_51, ⟨ps_154, trivial⟩⟩⟩
private theorem pl_10 : Nat.Prime 1248353 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_3, ⟨ps_204, trivial⟩⟩⟩
private theorem pl_11 : Nat.Prime 1296973 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_1, ⟨ps_180, trivial⟩⟩⟩
private theorem pl_12 : Nat.Prime 1401511 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_4, ⟨ps_10, ⟨ps_31, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_13 : Nat.Prime 1437757 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_1, ⟨ps_359, trivial⟩⟩⟩
private theorem pl_14 : Nat.Prime 1460341 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_7, ⟨ps_17, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_15 : Nat.Prime 1557551 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_0)))) ⟨ps_0, ⟨ps_2, ⟨ps_296, trivial⟩⟩⟩
private theorem pl_16 : Nat.Prime 1561801 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_0))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_7, ⟨ps_31, trivial⟩⟩⟩⟩⟩
private theorem pl_17 : Nat.Prime 1679903 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_0))))) ⟨ps_0, ⟨ps_3, ⟨ps_360, trivial⟩⟩⟩
private theorem pl_18 : Nat.Prime 1702849 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_40, trivial⟩⟩⟩⟩
private theorem pl_19 : Nat.Prime 1774159 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_1, ⟨ps_403, trivial⟩⟩⟩
private theorem pl_20 : Nat.Prime 1793303 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_3, ⟨ps_9, ⟨ps_88, trivial⟩⟩⟩⟩
private theorem pl_21 : Nat.Prime 1875073 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_1, ⟨ps_7, ⟨ps_52, trivial⟩⟩⟩⟩
private theorem pl_22 : Nat.Prime 1992623 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_451, trivial⟩⟩
private theorem pl_23 : Nat.Prime 2003201 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_2, ⟨ps_59, trivial⟩⟩⟩
private theorem pl_24 : Nat.Prime 2018591 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_292, trivial⟩⟩⟩⟩
private theorem pl_25 : Nat.Prime 2022263 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_1))))) ⟨ps_0, ⟨ps_4, ⟨ps_345, trivial⟩⟩⟩
private theorem pl_26 : Nat.Prime 2022491 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_1))))) ⟨ps_0, ⟨ps_2, ⟨ps_6, ⟨ps_250, trivial⟩⟩⟩⟩
private theorem pl_27 : Nat.Prime 2049149 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_428, trivial⟩⟩
private theorem pl_28 : Nat.Prime 2168501 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_2, ⟨ps_185, trivial⟩⟩⟩
private theorem pl_29 : Nat.Prime 2196737 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_229, trivial⟩⟩
private theorem pl_30 : Nat.Prime 2199803 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_4, ⟨ps_348, trivial⟩⟩⟩
private theorem pl_31 : Nat.Prime 2215639 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_1, ⟨ps_364, trivial⟩⟩⟩
private theorem pl_32 : Nat.Prime 2305409 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_3, ⟨ps_10, ⟨ps_22, trivial⟩⟩⟩⟩
private theorem pl_33 : Nat.Prime 2312407 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_1)))) ⟨ps_0, ⟨ps_1, ⟨ps_367, trivial⟩⟩⟩
private theorem pl_34 : Nat.Prime 2361379 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_1))))) ⟨ps_0, ⟨ps_1, ⟨ps_26, ⟨ps_177, trivial⟩⟩⟩⟩
private theorem pl_35 : Nat.Prime 2400473 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_1))))) ⟨ps_0, ⟨ps_17, ⟨ps_193, trivial⟩⟩⟩
private theorem pl_36 : Nat.Prime 2433713 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_11, ⟨ps_181, trivial⟩⟩⟩
private theorem pl_37 : Nat.Prime 2458109 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_440, trivial⟩⟩
private theorem pl_38 : Nat.Prime 2521591 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_340, trivial⟩⟩⟩⟩
private theorem pl_39 : Nat.Prime 2555873 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_4, ⟨ps_15, ⟨ps_31, trivial⟩⟩⟩⟩
private theorem pl_40 : Nat.Prime 2591401 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_87, trivial⟩⟩⟩⟩⟩
private theorem pl_41 : Nat.Prime 2661959 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_5, ⟨ps_13, ⟨ps_153, trivial⟩⟩⟩⟩
private theorem pl_42 : Nat.Prime 2678743 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_22, ⟨ps_36, trivial⟩⟩⟩⟩⟩
private theorem pl_43 : Nat.Prime 2741119 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_2))))) ⟨ps_0, ⟨ps_1, ⟨ps_67, ⟨ps_122, trivial⟩⟩⟩⟩
private theorem pl_44 : Nat.Prime 2782331 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_2))))) ⟨ps_0, ⟨ps_2, ⟨ps_399, trivial⟩⟩⟩
private theorem pl_45 : Nat.Prime 2812819 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_1, ⟨ps_423, trivial⟩⟩⟩
private theorem pl_46 : Nat.Prime 3551323 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_1, ⟨ps_437, trivial⟩⟩⟩
private theorem pl_47 : Nat.Prime 3803923 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_1, ⟨ps_159, trivial⟩⟩⟩
private theorem pl_48 : Nat.Prime 3870913 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_1, ⟨ps_270, trivial⟩⟩⟩
private theorem pl_49 : Nat.Prime 4055461 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_52, ⟨ps_53, trivial⟩⟩⟩⟩⟩
private theorem pl_50 : Nat.Prime 4098299 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨pl_27, trivial⟩⟩
private theorem pl_51 : Nat.Prime 4221313 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_2)))) ⟨ps_0, ⟨ps_1, ⟨ps_243, trivial⟩⟩⟩
private theorem pl_52 : Nat.Prime 4380283 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_2))))) ⟨ps_0, ⟨ps_1, ⟨ps_11, ⟨ps_209, trivial⟩⟩⟩⟩
private theorem pl_53 : Nat.Prime 4508039 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_2))))) ⟨ps_0, ⟨ps_115, ⟨ps_150, trivial⟩⟩⟩
private theorem pl_54 : Nat.Prime 4542977 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_7, ⟨ps_76, trivial⟩⟩⟩
private theorem pl_55 : Nat.Prime 4629487 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_1, ⟨ps_8, ⟨ps_298, trivial⟩⟩⟩⟩
private theorem pl_56 : Nat.Prime 4645169 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_4, ⟨ps_286, trivial⟩⟩⟩
private theorem pl_57 : Nat.Prime 5621989 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_1, ⟨ps_422, trivial⟩⟩⟩
private theorem pl_58 : Nat.Prime 5746001 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_2, ⟨ps_5, ⟨ps_6, trivial⟩⟩⟩⟩
private theorem pl_59 : Nat.Prime 5822459 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_13, ⟨ps_21, ⟨ps_105, trivial⟩⟩⟩⟩
private theorem pl_60 : Nat.Prime 5839147 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_1, ⟨ps_406, trivial⟩⟩⟩
private theorem pl_61 : Nat.Prime 5855897 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_3))))) ⟨ps_0, ⟨ps_27, ⟨ps_211, trivial⟩⟩⟩
private theorem pl_62 : Nat.Prime 6173183 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_3))))) ⟨ps_0, ⟨ps_34, ⟨ps_273, trivial⟩⟩⟩
private theorem pl_63 : Nat.Prime 6811397 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨pl_18, trivial⟩⟩
private theorem pl_64 : Nat.Prime 6860437 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_321, trivial⟩⟩⟩⟩
private theorem pl_65 : Nat.Prime 7018813 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_1, ⟨ps_9, ⟨ps_22, trivial⟩⟩⟩⟩
private theorem pl_66 : Nat.Prime 7128167 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_95, ⟨ps_195, trivial⟩⟩⟩
private theorem pl_67 : Nat.Prime 7301183 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_3, ⟨ps_10, ⟨ps_263, trivial⟩⟩⟩⟩
private theorem pl_68 : Nat.Prime 7932517 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨ps_1, ⟨ps_8, ⟨ps_12, ⟨ps_94, trivial⟩⟩⟩⟩⟩
private theorem pl_69 : Nat.Prime 9016079 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_3)))) ⟨ps_0, ⟨pl_53, trivial⟩⟩
private theorem pl_70 : Nat.Prime 9095521 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_3))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_161, trivial⟩⟩⟩⟩⟩
private theorem pl_71 : Nat.Prime 9370807 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_3))))) ⟨ps_0, ⟨ps_1, ⟨pl_16, trivial⟩⟩⟩
private theorem pl_72 : Nat.Prime 10211809 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_1, ⟨ps_355, trivial⟩⟩⟩
private theorem pl_73 : Nat.Prime 10548103 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_1, ⟨ps_23, ⟨ps_267, trivial⟩⟩⟩⟩
private theorem pl_74 : Nat.Prime 10789973 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_9, ⟨ps_41, ⟨ps_77, trivial⟩⟩⟩⟩
private theorem pl_75 : Nat.Prime 11378501 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_171, trivial⟩⟩⟩⟩
private theorem pl_76 : Nat.Prime 11700589 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_1, ⟨ps_450, trivial⟩⟩⟩
private theorem pl_77 : Nat.Prime 13640351 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_2, ⟨ps_398, trivial⟩⟩⟩
private theorem pl_78 : Nat.Prime 14603411 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_2, ⟨pl_14, trivial⟩⟩⟩
private theorem pl_79 : Nat.Prime 15743209 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_4))))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_318, trivial⟩⟩⟩⟩
private theorem pl_80 : Nat.Prime 16307443 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_4))))) ⟨ps_0, ⟨ps_1, ⟨ps_27, ⟨ps_227, trivial⟩⟩⟩⟩
private theorem pl_81 : Nat.Prime 16949423 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_3, ⟨ps_14, ⟨ps_284, trivial⟩⟩⟩⟩
private theorem pl_82 : Nat.Prime 17010391 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_431, trivial⟩⟩⟩⟩
private theorem pl_83 : Nat.Prime 17366953 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_1, ⟨ps_444, trivial⟩⟩⟩
private theorem pl_84 : Nat.Prime 17447407 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_1, ⟨ps_6, ⟨ps_375, trivial⟩⟩⟩⟩
private theorem pl_85 : Nat.Prime 17525401 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_293, trivial⟩⟩⟩⟩
private theorem pl_86 : Nat.Prime 17626949 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_11, ⟨ps_358, trivial⟩⟩⟩
private theorem pl_87 : Nat.Prime 17666801 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_4)))) ⟨ps_0, ⟨ps_2, ⟨ps_9, ⟨ps_131, trivial⟩⟩⟩⟩
private theorem pl_88 : Nat.Prime 18336011 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_4))))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_4, ⟨ps_280, trivial⟩⟩⟩⟩⟩
private theorem pl_89 : Nat.Prime 19447399 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_4))))) ⟨ps_0, ⟨ps_1, ⟨ps_22, ⟨ps_186, trivial⟩⟩⟩⟩
private theorem pl_90 : Nat.Prime 19858757 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_70, ⟨ps_247, trivial⟩⟩⟩
private theorem pl_91 : Nat.Prime 20440201 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_4, ⟨ps_7, ⟨ps_36, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_92 : Nat.Prime 21377371 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_349, trivial⟩⟩⟩⟩⟩
private theorem pl_93 : Nat.Prime 22294117 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_18, ⟨ps_21, trivial⟩⟩⟩⟩⟩
private theorem pl_94 : Nat.Prime 24082831 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_397, trivial⟩⟩⟩⟩
private theorem pl_95 : Nat.Prime 25370497 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_1, ⟨ps_156, trivial⟩⟩⟩
private theorem pl_96 : Nat.Prime 25519933 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_1, ⟨ps_36, ⟨ps_187, trivial⟩⟩⟩⟩
private theorem pl_97 : Nat.Prime 25774781 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_5))))) ⟨ps_0, ⟨ps_2, ⟨ps_37, ⟨ps_220, trivial⟩⟩⟩⟩
private theorem pl_98 : Nat.Prime 26281699 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_5))))) ⟨ps_0, ⟨ps_1, ⟨pl_52, trivial⟩⟩⟩
private theorem pl_99 : Nat.Prime 26531423 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_19, ⟨ps_376, trivial⟩⟩⟩
private theorem pl_100 : Nat.Prime 27449453 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_7, ⟨ps_19, ⟨ps_199, trivial⟩⟩⟩⟩
private theorem pl_101 : Nat.Prime 28778011 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_448, trivial⟩⟩⟩⟩
private theorem pl_102 : Nat.Prime 28805677 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_1, ⟨pl_35, trivial⟩⟩⟩
private theorem pl_103 : Nat.Prime 29057033 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_36, ⟨ps_277, trivial⟩⟩⟩
private theorem pl_104 : Nat.Prime 29206823 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨pl_78, trivial⟩⟩
private theorem pl_105 : Nat.Prime 30442037 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_5)))) ⟨ps_0, ⟨ps_6, ⟨ps_416, trivial⟩⟩⟩
private theorem pl_106 : Nat.Prime 31843351 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_5))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_4, ⟨ps_110, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_107 : Nat.Prime 32534239 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_5))))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_12, ⟨ps_120, trivial⟩⟩⟩⟩⟩
private theorem pl_108 : Nat.Prime 33898847 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨pl_81, trivial⟩⟩
private theorem pl_109 : Nat.Prime 37213849 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_14, ⟨ps_134, trivial⟩⟩⟩⟩⟩
private theorem pl_110 : Nat.Prime 39045667 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_436, trivial⟩⟩⟩⟩
private theorem pl_111 : Nat.Prime 40791521 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_4, ⟨ps_13, trivial⟩⟩⟩⟩⟩
private theorem pl_112 : Nat.Prime 41321843 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_155, ⟨ps_228, trivial⟩⟩⟩
private theorem pl_113 : Nat.Prime 41931041 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_2, ⟨ps_394, trivial⟩⟩⟩
private theorem pl_114 : Nat.Prime 42998951 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_2, ⟨ps_6, ⟨ps_320, trivial⟩⟩⟩⟩
private theorem pl_115 : Nat.Prime 48036493 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_6))))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_6, ⟨ps_245, trivial⟩⟩⟩⟩⟩
private theorem pl_116 : Nat.Prime 48544627 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_6))))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_441, trivial⟩⟩⟩⟩
private theorem pl_117 : Nat.Prime 49326833 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_16, ⟨ps_322, trivial⟩⟩⟩
private theorem pl_118 : Nat.Prime 51200707 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_1, ⟨ps_7, ⟨ps_417, trivial⟩⟩⟩⟩
private theorem pl_119 : Nat.Prime 52483367 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_5, ⟨pl_24, trivial⟩⟩⟩
private theorem pl_120 : Nat.Prime 52635749 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_4, ⟨pl_9, trivial⟩⟩⟩
private theorem pl_121 : Nat.Prime 57396817 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_1, ⟨ps_368, trivial⟩⟩⟩
private theorem pl_122 : Nat.Prime 58413647 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨pl_104, trivial⟩⟩
private theorem pl_123 : Nat.Prime 58872371 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_6)))) ⟨ps_0, ⟨ps_2, ⟨ps_127, ⟨ps_189, trivial⟩⟩⟩⟩
private theorem pl_124 : Nat.Prime 67068539 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_6))))) ⟨ps_0, ⟨ps_12, ⟨ps_268, trivial⟩⟩⟩
private theorem pl_125 : Nat.Prime 69467813 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_6))))) ⟨ps_0, ⟨pl_83, trivial⟩⟩
private theorem pl_126 : Nat.Prime 80980721 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_2, ⟨pl_0, trivial⟩⟩⟩
private theorem pl_127 : Nat.Prime 81318779 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_35, ⟨ps_393, trivial⟩⟩⟩
private theorem pl_128 : Nat.Prime 81583043 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨pl_111, trivial⟩⟩
private theorem pl_129 : Nat.Prime 89176469 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨pl_93, trivial⟩⟩
private theorem pl_130 : Nat.Prime 101803399 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_1, ⟨ps_9, ⟨ps_434, trivial⟩⟩⟩⟩
private theorem pl_131 : Nat.Prime 105152407 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_1, ⟨pl_85, trivial⟩⟩⟩
private theorem pl_132 : Nat.Prime 106401179 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_5, ⟨ps_7, ⟨ps_13, ⟨ps_197, trivial⟩⟩⟩⟩⟩
private theorem pl_133 : Nat.Prime 109146253 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_7))))) ⟨ps_0, ⟨ps_1, ⟨pl_70, trivial⟩⟩⟩
private theorem pl_134 : Nat.Prime 113246729 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_7))))) ⟨ps_0, ⟨ps_3, ⟨pl_25, trivial⟩⟩⟩
private theorem pl_135 : Nat.Prime 116899333 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_37, ⟨ps_202, trivial⟩⟩⟩⟩⟩
private theorem pl_136 : Nat.Prime 121020989 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_4, ⟨ps_57, ⟨ps_236, trivial⟩⟩⟩⟩
private theorem pl_137 : Nat.Prime 124198463 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_10, ⟨pl_23, trivial⟩⟩⟩
private theorem pl_138 : Nat.Prime 130434581 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_2, ⟨ps_56, ⟨ps_278, trivial⟩⟩⟩⟩
private theorem pl_139 : Nat.Prime 130682161 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_13, ⟨ps_18, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_140 : Nat.Prime 136216133 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_5, ⟨ps_9, ⟨ps_16, ⟨ps_132, trivial⟩⟩⟩⟩⟩
private theorem pl_141 : Nat.Prime 137771393 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_7)))) ⟨ps_0, ⟨ps_4, ⟨ps_347, trivial⟩⟩⟩
private theorem pl_142 : Nat.Prime 141334409 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_7))))) ⟨ps_0, ⟨pl_87, trivial⟩⟩
private theorem pl_143 : Nat.Prime 141529517 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_7))))) ⟨ps_0, ⟨ps_17, ⟨ps_44, ⟨ps_162, trivial⟩⟩⟩⟩
private theorem pl_144 : Nat.Prime 151342759 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_110, ⟨ps_128, trivial⟩⟩⟩⟩⟩
private theorem pl_145 : Nat.Prime 159526009 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_1, ⟨pl_31, trivial⟩⟩⟩
private theorem pl_146 : Nat.Prime 177742451 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_2, ⟨ps_9, ⟨ps_11, ⟨ps_172, trivial⟩⟩⟩⟩⟩
private theorem pl_147 : Nat.Prime 178352939 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨pl_129, trivial⟩⟩
private theorem pl_148 : Nat.Prime 180675917 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_9, ⟨pl_15, trivial⟩⟩⟩
private theorem pl_149 : Nat.Prime 194827793 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_11, ⟨ps_408, trivial⟩⟩⟩
private theorem pl_150 : Nat.Prime 197803997 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_5, ⟨pl_47, trivial⟩⟩⟩
private theorem pl_151 : Nat.Prime 198204119 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_8))))) ⟨ps_0, ⟨ps_3, ⟨pl_26, trivial⟩⟩⟩
private theorem pl_152 : Nat.Prime 207178897 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_8))))) ⟨ps_0, ⟨ps_1, ⟨ps_39, ⟨ps_281, trivial⟩⟩⟩⟩
private theorem pl_153 : Nat.Prime 215910043 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_1, ⟨ps_26, ⟨ps_411, trivial⟩⟩⟩⟩
private theorem pl_154 : Nat.Prime 253027657 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_425, trivial⟩⟩⟩⟩
private theorem pl_155 : Nat.Prime 258833087 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_7, ⟨pl_63, trivial⟩⟩⟩
private theorem pl_156 : Nat.Prime 264386093 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_14, ⟨ps_59, ⟨ps_188, trivial⟩⟩⟩⟩
private theorem pl_157 : Nat.Prime 280304179 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_4, ⟨ps_97, ⟨ps_103, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_158 : Nat.Prime 300483343 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_1, ⟨ps_12, ⟨ps_16, ⟨ps_18, ⟨ps_26, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_159 : Nat.Prime 321349607 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_8)))) ⟨ps_0, ⟨ps_6, ⟨ps_8, ⟨ps_22, ⟨ps_194, trivial⟩⟩⟩⟩⟩
private theorem pl_160 : Nat.Prime 344592593 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_8))))) ⟨ps_0, ⟨ps_148, ⟨ps_235, trivial⟩⟩⟩
private theorem pl_161 : Nat.Prime 348635249 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_8))))) ⟨ps_0, ⟨ps_5, ⟨ps_16, ⟨ps_290, trivial⟩⟩⟩⟩
private theorem pl_162 : Nat.Prime 384292343 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_3, ⟨pl_100, trivial⟩⟩⟩
private theorem pl_163 : Nat.Prime 436585013 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨pl_133, trivial⟩⟩
private theorem pl_164 : Nat.Prime 473758979 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_3, ⟨ps_4, ⟨ps_27, ⟨ps_291, trivial⟩⟩⟩⟩⟩
private theorem pl_165 : Nat.Prime 493496453 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_207, ⟨ps_269, trivial⟩⟩⟩
private theorem pl_166 : Nat.Prime 575882159 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_53, ⟨pl_5, trivial⟩⟩⟩
private theorem pl_167 : Nat.Prime 589482653 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_4, ⟨ps_9, ⟨ps_418, trivial⟩⟩⟩⟩
private theorem pl_168 : Nat.Prime 624744053 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_19, ⟨pl_30, trivial⟩⟩⟩
private theorem pl_169 : Nat.Prime 629728361 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_9))))) ⟨ps_0, ⟨ps_2, ⟨pl_79, trivial⟩⟩⟩
private theorem pl_170 : Nat.Prime 647736623 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_9))))) ⟨ps_0, ⟨ps_5, ⟨ps_114, ⟨ps_283, trivial⟩⟩⟩⟩
private theorem pl_171 : Nat.Prime 664612733 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_3, ⟨ps_20, ⟨ps_407, trivial⟩⟩⟩⟩
private theorem pl_172 : Nat.Prime 689185187 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨pl_160, trivial⟩⟩
private theorem pl_173 : Nat.Prime 690575663 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_3, ⟨pl_117, trivial⟩⟩⟩
private theorem pl_174 : Nat.Prime 699956909 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_3, ⟨ps_19, ⟨ps_63, ⟨ps_111, trivial⟩⟩⟩⟩⟩
private theorem pl_175 : Nat.Prime 704680883 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_28, ⟨ps_37, ⟨ps_265, trivial⟩⟩⟩⟩
private theorem pl_176 : Nat.Prime 713444527 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_1, ⟨ps_12, ⟨ps_449, trivial⟩⟩⟩⟩
private theorem pl_177 : Nat.Prime 721772321 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_9)))) ⟨ps_0, ⟨ps_2, ⟨ps_11, ⟨ps_362, trivial⟩⟩⟩⟩
private theorem pl_178 : Nat.Prime 745791593 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_9))))) ⟨ps_0, ⟨ps_3, ⟨ps_5, ⟨ps_339, trivial⟩⟩⟩⟩
private theorem pl_179 : Nat.Prime 810007609 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_9))))) ⟨ps_0, ⟨ps_1, ⟨ps_70, ⟨ps_338, trivial⟩⟩⟩⟩
private theorem pl_180 : Nat.Prime 854228863 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨ps_22, ⟨ps_379, trivial⟩⟩⟩⟩
private theorem pl_181 : Nat.Prime 887106289 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨ps_9, ⟨ps_51, ⟨ps_157, trivial⟩⟩⟩⟩⟩
private theorem pl_182 : Nat.Prime 933978809 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_3, ⟨ps_17, ⟨ps_32, ⟨ps_56, trivial⟩⟩⟩⟩⟩
private theorem pl_183 : Nat.Prime 960193307 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_9, ⟨ps_122, ⟨ps_258, trivial⟩⟩⟩⟩
private theorem pl_184 : Nat.Prime 1111860157 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_48, ⟨ps_301, trivial⟩⟩⟩⟩⟩
private theorem pl_185 : Nat.Prime 1168966759 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨pl_149, trivial⟩⟩⟩
private theorem pl_186 : Nat.Prime 1216017919 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨ps_121, ⟨ps_329, trivial⟩⟩⟩⟩
private theorem pl_187 : Nat.Prime 1295473247 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_10))))) ⟨ps_0, ⟨pl_170, trivial⟩⟩
private theorem pl_188 : Nat.Prime 1304394227 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_10))))) ⟨ps_0, ⟨ps_11, ⟨pl_86, trivial⟩⟩⟩
private theorem pl_189 : Nat.Prime 1399913819 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨pl_174, trivial⟩⟩
private theorem pl_190 : Nat.Prime 1524567229 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨ps_10, ⟨pl_50, trivial⟩⟩⟩⟩
private theorem pl_191 : Nat.Prime 1752409411 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨pl_122, trivial⟩⟩⟩⟩
private theorem pl_192 : Nat.Prime 1802900059 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨pl_158, trivial⟩⟩⟩
private theorem pl_193 : Nat.Prime 1803064699 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨ps_7, ⟨ps_435, trivial⟩⟩⟩⟩
private theorem pl_194 : Nat.Prime 1931929477 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨ps_98, ⟨ps_385, trivial⟩⟩⟩⟩
private theorem pl_195 : Nat.Prime 1959282511 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_10)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_60, ⟨ps_377, trivial⟩⟩⟩⟩⟩
private theorem pl_196 : Nat.Prime 2187979991 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_10))))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_176, ⟨ps_222, trivial⟩⟩⟩⟩⟩
private theorem pl_197 : Nat.Prime 2530210723 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_10))))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_163, ⟨ps_249, trivial⟩⟩⟩⟩⟩
private theorem pl_198 : Nat.Prime 3062970353 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_5, ⟨ps_8, ⟨ps_33, ⟨ps_184, trivial⟩⟩⟩⟩⟩
private theorem pl_199 : Nat.Prime 3300481981 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨pl_88, trivial⟩⟩⟩⟩
private theorem pl_200 : Nat.Prime 3389646397 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_1, ⟨ps_67, ⟨ps_73, ⟨ps_133, trivial⟩⟩⟩⟩⟩
private theorem pl_201 : Nat.Prime 3548425157 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨pl_181, trivial⟩⟩
private theorem pl_202 : Nat.Prime 3714400093 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_46, ⟨ps_354, trivial⟩⟩⟩⟩⟩
private theorem pl_203 : Nat.Prime 3783763469 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_271, ⟨ps_314, trivial⟩⟩⟩
private theorem pl_204 : Nat.Prime 3827407439 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_6, ⟨ps_119, ⟨ps_352, trivial⟩⟩⟩⟩
private theorem pl_205 : Nat.Prime 3866217151 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_11))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨pl_97, trivial⟩⟩⟩⟩
private theorem pl_206 : Nat.Prime 4075267709 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_11))))) ⟨ps_0, ⟨ps_28, ⟨pl_69, trivial⟩⟩⟩
private theorem pl_207 : Nat.Prime 4107594811 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_4, ⟨ps_135, ⟨ps_221, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_208 : Nat.Prime 4594115681 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_4, ⟨ps_8, ⟨ps_10, ⟨ps_80, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_209 : Nat.Prime 4967562757 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨pl_106, trivial⟩⟩⟩⟩
private theorem pl_210 : Nat.Prime 5416633583 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_7, ⟨ps_190, ⟨ps_295, trivial⟩⟩⟩⟩
private theorem pl_211 : Nat.Prime 5467822091 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_2, ⟨ps_7, ⟨pl_101, trivial⟩⟩⟩⟩
private theorem pl_212 : Nat.Prime 6166691939 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_4, ⟨pl_157, trivial⟩⟩⟩
private theorem pl_213 : Nat.Prime 6581868023 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_11)))) ⟨ps_0, ⟨ps_41, ⟨ps_64, ⟨ps_310, trivial⟩⟩⟩⟩
private theorem pl_214 : Nat.Prime 7203458851 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_11))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨pl_64, trivial⟩⟩⟩⟩⟩
private theorem pl_215 : Nat.Prime 7308050327 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_11))))) ⟨ps_0, ⟨ps_15, ⟨ps_18, ⟨pl_2, trivial⟩⟩⟩⟩
private theorem pl_216 : Nat.Prime 7868536987 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_1, ⟨ps_15, ⟨ps_21, ⟨ps_24, ⟨ps_170, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_217 : Nat.Prime 7973036327 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_115, ⟨pl_49, trivial⟩⟩⟩
private theorem pl_218 : Nat.Prime 8590399193 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_41, ⟨pl_57, trivial⟩⟩⟩
private theorem pl_219 : Nat.Prime 8593703143 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_1, ⟨ps_18, ⟨pl_92, trivial⟩⟩⟩⟩
private theorem pl_220 : Nat.Prime 8649063757 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_1, ⟨ps_244, ⟨ps_274, trivial⟩⟩⟩⟩
private theorem pl_221 : Nat.Prime 9421970617 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_1, ⟨ps_10, ⟨pl_51, trivial⟩⟩⟩⟩
private theorem pl_222 : Nat.Prime 10324289267 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_8, ⟨ps_93, ⟨ps_409, trivial⟩⟩⟩⟩
private theorem pl_223 : Nat.Prime 10485245569 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_12))))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_9, ⟨ps_10, ⟨ps_186, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_224 : Nat.Prime 11289160507 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_12))))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_22, ⟨ps_24, ⟨ps_264, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_225 : Nat.Prime 12333383879 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨pl_212, trivial⟩⟩
private theorem pl_226 : Nat.Prime 12894318179 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_3, ⟨ps_255, ⟨ps_334, trivial⟩⟩⟩⟩
private theorem pl_227 : Nat.Prime 17034695371 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_4, ⟨pl_37, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_228 : Nat.Prime 18725034221 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_2, ⟨ps_183, ⟨ps_386, trivial⟩⟩⟩⟩
private theorem pl_229 : Nat.Prime 20571615689 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_5, ⟨pl_150, trivial⟩⟩⟩
private theorem pl_230 : Nat.Prime 23626628189 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_102, ⟨pl_67, trivial⟩⟩⟩
private theorem pl_231 : Nat.Prime 25432500913 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_12)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_5, ⟨pl_59, trivial⟩⟩⟩⟩⟩
private theorem pl_232 : Nat.Prime 25717853261 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_12))))) ⟨ps_0, ⟨ps_2, ⟨ps_4, ⟨pl_135, trivial⟩⟩⟩⟩
private theorem pl_233 : Nat.Prime 27535626133 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_12))))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_256, ⟨ps_282, trivial⟩⟩⟩⟩⟩
private theorem pl_234 : Nat.Prime 29360952587 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_3, ⟨ps_6, ⟨ps_7, ⟨ps_49, ⟨ps_179, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_235 : Nat.Prime 31551555041 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_2, ⟨ps_7, ⟨ps_108, ⟨ps_246, trivial⟩⟩⟩⟩⟩
private theorem pl_236 : Nat.Prime 34374812573 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨pl_219, trivial⟩⟩
private theorem pl_237 : Nat.Prime 40296628913 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_6, ⟨ps_8, ⟨ps_9, ⟨ps_388, trivial⟩⟩⟩⟩⟩
private theorem pl_238 : Nat.Prime 40387197911 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_2, ⟨ps_52, ⟨ps_62, ⟨ps_306, trivial⟩⟩⟩⟩⟩
private theorem pl_239 : Nat.Prime 50184453773 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_210, ⟨pl_21, trivial⟩⟩⟩
private theorem pl_240 : Nat.Prime 57662047607 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_121, ⟨pl_98, trivial⟩⟩⟩
private theorem pl_241 : Nat.Prime 63883006907 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_13))))) ⟨ps_0, ⟨ps_22, ⟨ps_234, ⟨ps_304, trivial⟩⟩⟩⟩
private theorem pl_242 : Nat.Prime 72842019689 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_13))))) ⟨ps_0, ⟨ps_114, ⟨ps_149, ⟨ps_181, trivial⟩⟩⟩⟩
private theorem pl_243 : Nat.Prime 76109368567 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_4, ⟨ps_15, ⟨ps_400, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_244 : Nat.Prime 83769509951 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_175, ⟨ps_331, trivial⟩⟩⟩⟩⟩
private theorem pl_245 : Nat.Prime 109466531689 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_1, ⟨ps_218, ⟨ps_438, trivial⟩⟩⟩⟩
private theorem pl_246 : Nat.Prime 111622508579 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_3, ⟨pl_217, trivial⟩⟩⟩
private theorem pl_247 : Nat.Prime 117439346051 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_2, ⟨ps_5, ⟨pl_148, trivial⟩⟩⟩⟩
private theorem pl_248 : Nat.Prime 118091698481 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_169, ⟨ps_332, trivial⟩⟩⟩⟩⟩
private theorem pl_249 : Nat.Prime 126039413077 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_13)))) ⟨ps_0, ⟨ps_1, ⟨ps_54, ⟨pl_110, trivial⟩⟩⟩⟩
private theorem pl_250 : Nat.Prime 155705135099 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_13))))) ⟨ps_0, ⟨ps_6, ⟨ps_101, ⟨pl_58, trivial⟩⟩⟩⟩
private theorem pl_251 : Nat.Prime 155866867799 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_13))))) ⟨ps_0, ⟨ps_142, ⟨ps_178, ⟨ps_251, trivial⟩⟩⟩⟩
private theorem pl_252 : Nat.Prime 268449141731 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_4, ⟨pl_161, trivial⟩⟩⟩⟩⟩
private theorem pl_253 : Nat.Prime 307647517781 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_2, ⟨ps_7, ⟨ps_34, ⟨ps_67, ⟨ps_252, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_254 : Nat.Prime 313754294681 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_2, ⟨ps_10, ⟨pl_154, trivial⟩⟩⟩⟩
private theorem pl_255 : Nat.Prime 328668637699 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_1, ⟨ps_11, ⟨pl_165, trivial⟩⟩⟩⟩
private theorem pl_256 : Nat.Prime 359338882723 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_1, ⟨ps_10, ⟨pl_194, trivial⟩⟩⟩⟩
private theorem pl_257 : Nat.Prime 361952701403 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_8, ⟨pl_216, trivial⟩⟩⟩
private theorem pl_258 : Nat.Prime 622230351829 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_1, ⟨ps_38, ⟨ps_45, ⟨ps_116, ⟨ps_129, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_259 : Nat.Prime 644715908951 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_14))))) ⟨ps_0, ⟨ps_2, ⟨pl_226, trivial⟩⟩⟩
private theorem pl_260 : Nat.Prime 822827007841 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_14))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_294, ⟨ps_327, trivial⟩⟩⟩⟩⟩
private theorem pl_261 : Nat.Prime 865376128997 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_37, ⟨pl_187, trivial⟩⟩⟩
private theorem pl_262 : Nat.Prime 927273818431 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_141, ⟨pl_62, trivial⟩⟩⟩⟩⟩
private theorem pl_263 : Nat.Prime 1057967023549 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_1, ⟨ps_173, ⟨pl_99, trivial⟩⟩⟩⟩
private theorem pl_264 : Nat.Prime 1078712287511 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_2, ⟨ps_4, ⟨ps_5, ⟨ps_19, ⟨ps_48, ⟨ps_311, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_265 : Nat.Prime 1622288441597 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_226, ⟨pl_115, trivial⟩⟩⟩
private theorem pl_266 : Nat.Prime 2024258732413 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_19, ⟨ps_164, ⟨ps_361, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_267 : Nat.Prime 2062225210273 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_14)))) ⟨ps_0, ⟨ps_1, ⟨ps_8, ⟨pl_182, trivial⟩⟩⟩⟩
private theorem pl_268 : Nat.Prime 2135804790461 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_14))))) ⟨ps_0, ⟨ps_2, ⟨ps_4, ⟨ps_145, ⟨ps_419, trivial⟩⟩⟩⟩⟩
private theorem pl_269 : Nat.Prime 2273534570539 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_14))))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_4, ⟨ps_44, ⟨pl_40, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_270 : Nat.Prime 2558822959367 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_90, ⟨pl_195, trivial⟩⟩⟩
private theorem pl_271 : Nat.Prime 2621421166181 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_2, ⟨ps_53, ⟨ps_72, ⟨pl_7, trivial⟩⟩⟩⟩⟩
private theorem pl_272 : Nat.Prime 2806421887403 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_3, ⟨ps_212, ⟨pl_102, trivial⟩⟩⟩⟩
private theorem pl_273 : Nat.Prime 3270591875923 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_117, ⟨pl_74, trivial⟩⟩⟩⟩⟩
private theorem pl_274 : Nat.Prime 3648489693619 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_4, ⟨ps_13, ⟨ps_18, ⟨pl_43, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_275 : Nat.Prime 3772530546131 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_2, ⟨ps_7, ⟨ps_317, ⟨ps_415, trivial⟩⟩⟩⟩⟩
private theorem pl_276 : Nat.Prime 3978595701277 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_11, ⟨ps_170, ⟨ps_414, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_277 : Nat.Prime 4039325552173 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_15))))) ⟨ps_0, ⟨ps_1, ⟨ps_371, ⟨pl_32, trivial⟩⟩⟩⟩
private theorem pl_278 : Nat.Prime 4153439161657 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_15))))) ⟨ps_0, ⟨ps_1, ⟨ps_20, ⟨ps_124, ⟨ps_443, trivial⟩⟩⟩⟩⟩
private theorem pl_279 : Nat.Prime 4587744367201 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_8, ⟨ps_39, ⟨ps_420, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_280 : Nat.Prime 8126656908569 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_4, ⟨ps_21, ⟨pl_185, trivial⟩⟩⟩⟩
private theorem pl_281 : Nat.Prime 9733730649583 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_1, ⟨pl_265, trivial⟩⟩⟩
private theorem pl_282 : Nat.Prime 10347207757813 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_1, ⟨pl_201, trivial⟩⟩⟩
private theorem pl_283 : Nat.Prime 10630584299981 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_2, ⟨ps_27, ⟨pl_209, trivial⟩⟩⟩⟩
private theorem pl_284 : Nat.Prime 12705593350297 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_4, ⟨ps_30, ⟨pl_119, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_285 : Nat.Prime 13512389615273 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_15)))) ⟨ps_0, ⟨ps_8, ⟨ps_27, ⟨ps_152, ⟨ps_402, trivial⟩⟩⟩⟩⟩
private theorem pl_286 : Nat.Prime 14184863711323 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_15))))) ⟨ps_0, ⟨ps_1, ⟨ps_12, ⟨pl_240, trivial⟩⟩⟩⟩
private theorem pl_287 : Nat.Prime 17192737127327 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_15))))) ⟨ps_0, ⟨ps_6, ⟨ps_12, ⟨pl_225, trivial⟩⟩⟩⟩
private theorem pl_288 : Nat.Prime 18632700376603 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_9, ⟨ps_217, ⟨pl_4, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_289 : Nat.Prime 20262294982067 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_160, ⟨pl_204, trivial⟩⟩⟩
private theorem pl_290 : Nat.Prime 25629657485533 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_1, ⟨pl_268, trivial⟩⟩⟩
private theorem pl_291 : Nat.Prime 38089921568639 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_15, ⟨pl_256, trivial⟩⟩⟩
private theorem pl_292 : Nat.Prime 48316019742839 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_213, ⟨pl_200, trivial⟩⟩⟩
private theorem pl_293 : Nat.Prime 81615595858213 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_7, ⟨pl_233, trivial⟩⟩⟩⟩⟩
private theorem pl_294 : Nat.Prime 85315216153861 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_4, ⟨ps_107, ⟨pl_65, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_295 : Nat.Prime 112068998613317 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_16))))) ⟨ps_0, ⟨ps_51, ⟨pl_246, trivial⟩⟩⟩
private theorem pl_296 : Nat.Prime 124842406717841 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_16))))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_17, ⟨ps_300, ⟨ps_351, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_297 : Nat.Prime 128902834836361 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_5, ⟨ps_259, ⟨pl_20, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_298 : Nat.Prime 155382695235179 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_353, ⟨pl_178, trivial⟩⟩⟩
private theorem pl_299 : Nat.Prime 249684813435683 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨pl_296, trivial⟩⟩
private theorem pl_300 : Nat.Prime 966320394856781 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_2, ⟨pl_292, trivial⟩⟩⟩
private theorem pl_301 : Nat.Prime 1024605336732449 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_11, ⟨pl_261, trivial⟩⟩⟩
private theorem pl_302 : Nat.Prime 1344922183030637 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_3, ⟨ps_7, ⟨ps_27, ⟨pl_230, trivial⟩⟩⟩⟩⟩
private theorem pl_303 : Nat.Prime 1579359452957113 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_16)))) ⟨ps_0, ⟨ps_1, ⟨ps_42, ⟨ps_44, ⟨ps_81, ⟨pl_44, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_304 : Nat.Prime 1678238634390631 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_16))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_5, ⟨ps_100, ⟨pl_211, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_305 : Nat.Prime 1724668440015877 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_16))))) ⟨ps_0, ⟨ps_1, ⟨ps_19, ⟨pl_266, trivial⟩⟩⟩⟩
private theorem pl_306 : Nat.Prime 1778776160687843 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_36, ⟨ps_104, ⟨pl_213, trivial⟩⟩⟩⟩
private theorem pl_307 : Nat.Prime 1951263379834229 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_324, ⟨pl_220, trivial⟩⟩⟩
private theorem pl_308 : Nat.Prime 3012918405723139 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_23, ⟨ps_330, ⟨pl_68, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_309 : Nat.Prime 4277429080177459 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_1, ⟨ps_238, ⟨pl_242, trivial⟩⟩⟩⟩
private theorem pl_310 : Nat.Prime 5073466546857451 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_10, ⟨pl_251, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_311 : Nat.Prime 5447500002509899 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_1, ⟨ps_389, ⟨pl_206, trivial⟩⟩⟩⟩
private theorem pl_312 : Nat.Prime 10146327857996537 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨pl_72, ⟨pl_137, trivial⟩⟩⟩
private theorem pl_313 : Nat.Prime 11038028922055297 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_17))))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_9, ⟨ps_254, ⟨pl_8, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_314 : Nat.Prime 11306524400810491 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_17))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_344, ⟨pl_207, trivial⟩⟩⟩⟩⟩
private theorem pl_315 : Nat.Prime 11651305906562473 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_1, ⟨ps_51, ⟨pl_259, trivial⟩⟩⟩⟩
private theorem pl_316 : Nat.Prime 21478147284433423 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_80, ⟨pl_258, trivial⟩⟩⟩⟩⟩
private theorem pl_317 : Nat.Prime 31842550070254771 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_4, ⟨ps_357, ⟨pl_136, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_318 : Nat.Prime 41380127447555177 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_3, ⟨ps_230, ⟨pl_244, trivial⟩⟩⟩⟩
private theorem pl_319 : Nat.Prime 42363872915280053 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_182, ⟨pl_270, trivial⟩⟩⟩
private theorem pl_320 : Nat.Prime 42923731025387903 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_130, ⟨pl_22, ⟨pl_66, trivial⟩⟩⟩⟩
private theorem pl_321 : Nat.Prime 45940016099172731 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_17)))) ⟨ps_0, ⟨ps_2, ⟨ps_9, ⟨ps_140, ⟨ps_261, ⟨pl_61, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_322 : Nat.Prime 56892843310202989 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_17))))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_10, ⟨ps_94, ⟨pl_193, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_323 : Nat.Prime 63508231191783101 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_17))))) ⟨ps_0, ⟨ps_2, ⟨ps_14, ⟨pl_285, trivial⟩⟩⟩⟩
private theorem pl_324 : Nat.Prime 111737031516241763 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨pl_29, ⟨pl_231, trivial⟩⟩⟩
private theorem pl_325 : Nat.Prime 140485272718451197 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_1, ⟨ps_118, ⟨ps_326, ⟨pl_151, trivial⟩⟩⟩⟩⟩
private theorem pl_326 : Nat.Prime 140672544215634031 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_45, ⟨ps_68, ⟨pl_239, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_327 : Nat.Prime 157710093810728909 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_27, ⟨ps_29, ⟨ps_126, ⟨ps_262, ⟨ps_370, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_328 : Nat.Prime 166063982472424111 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_343, ⟨ps_356, ⟨ps_432, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_329 : Nat.Prime 309228295450103389 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_1, ⟨ps_75, ⟨pl_288, trivial⟩⟩⟩⟩
private theorem pl_330 : Nat.Prime 390015506188236083 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_3, ⟨ps_4, ⟨ps_208, ⟨ps_401, ⟨pl_12, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_331 : Nat.Prime 501338414592016891 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_18))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_82, ⟨ps_391, ⟨pl_39, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_332 : Nat.Prime 641327568378100859 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_18))))) ⟨ps_0, ⟨ps_13, ⟨ps_214, ⟨ps_305, ⟨pl_95, trivial⟩⟩⟩⟩⟩
private theorem pl_333 : Nat.Prime 923472380318069459 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_18, ⟨ps_133, ⟨ps_297, ⟨pl_142, trivial⟩⟩⟩⟩⟩
private theorem pl_334 : Nat.Prime 2060287780214890691 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_2, ⟨ps_11, ⟨ps_37, ⟨ps_315, ⟨pl_175, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_335 : Nat.Prime 5118853009391366227 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_1, ⟨pl_103, ⟨pl_234, trivial⟩⟩⟩⟩
private theorem pl_336 : Nat.Prime 6147558117008131051 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_6, ⟨pl_89, ⟨pl_112, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_337 : Nat.Prime 9706307504727159737 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_68, ⟨ps_86, ⟨ps_124, ⟨ps_210, ⟨ps_439, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_338 : Nat.Prime 10325234516757163111 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_319, ⟨pl_269, trivial⟩⟩⟩⟩⟩
private theorem pl_339 : Nat.Prime 12947475999393952883 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_18)))) ⟨ps_0, ⟨ps_7, ⟨ps_20, ⟨pl_121, ⟨pl_127, trivial⟩⟩⟩⟩⟩
private theorem pl_340 : Nat.Prime 19573570526972003771 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_18))))) ⟨ps_0, ⟨ps_2, ⟨ps_18, ⟨ps_225, ⟨ps_279, ⟨pl_144, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_341 : Nat.Prime 20059815835268382181 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_18))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_161, ⟨ps_191, ⟨pl_203, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_342 : Nat.Prime 20470382486170719061 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_53, ⟨ps_82, ⟨ps_413, ⟨ps_445, trivial⟩⟩⟩⟩⟩⟩⟩⟩
private theorem pl_343 : Nat.Prime 28173077760708160673 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_3, ⟨ps_7, ⟨ps_79, ⟨pl_284, trivial⟩⟩⟩⟩⟩
private theorem pl_344 : Nat.Prime 55925319524301473357 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_4, ⟨ps_6, ⟨ps_13, ⟨ps_63, ⟨pl_279, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_345 : Nat.Prime 66552259338284845777 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_6, ⟨pl_315, trivial⟩⟩⟩⟩⟩
private theorem pl_346 : Nat.Prime 130217471129320380437 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_16, ⟨ps_82, ⟨pl_300, trivial⟩⟩⟩⟩
private theorem pl_347 : Nat.Prime 612714022676390445719 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_7, ⟨ps_16, ⟨ps_242, ⟨pl_290, trivial⟩⟩⟩⟩⟩
private theorem pl_348 : Nat.Prime 755130217349523478409 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_4, ⟨ps_17, ⟨pl_326, trivial⟩⟩⟩⟩
private theorem pl_349 : Nat.Prime 1288085214651901078487 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_19))))) ⟨ps_0, ⟨ps_6, ⟨ps_8, ⟨ps_61, ⟨ps_109, ⟨ps_151, ⟨pl_196, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_350 : Nat.Prime 1496430299084767737833 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_19))))) ⟨ps_0, ⟨ps_30, ⟨ps_276, ⟨ps_374, ⟨pl_162, trivial⟩⟩⟩⟩⟩
private theorem pl_351 : Nat.Prime 1830367931934795473989 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_1, ⟨pl_56, ⟨pl_274, trivial⟩⟩⟩⟩
private theorem pl_352 : Nat.Prime 3765508837472625996647 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_38, ⟨ps_53, ⟨pl_318, trivial⟩⟩⟩⟩
private theorem pl_353 : Nat.Prime 5748679343730915080053 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_1, ⟨ps_11, ⟨pl_339, trivial⟩⟩⟩⟩
private theorem pl_354 : Nat.Prime 8169654002338041643481 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_2, ⟨ps_10, ⟨ps_19, ⟨ps_404, ⟨pl_253, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_355 : Nat.Prime 8871884934629724044819 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_4, ⟨ps_20, ⟨ps_125, ⟨ps_365, ⟨pl_199, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_356 : Nat.Prime 15522814682152032497471 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_2, ⟨ps_21, ⟨ps_174, ⟨pl_311, trivial⟩⟩⟩⟩⟩
private theorem pl_357 : Nat.Prime 20373341982146953703549 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_19)))) ⟨ps_0, ⟨ps_155, ⟨ps_266, ⟨pl_295, trivial⟩⟩⟩⟩
private theorem pl_358 : Nat.Prime 31831763185750567455319 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_19))))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_14, ⟨ps_35, ⟨pl_147, ⟨pl_166, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_359 : Nat.Prime 52256992562103202065727 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_19))))) ⟨ps_0, ⟨ps_1, ⟨ps_50, ⟨ps_74, ⟨ps_83, ⟨pl_17, ⟨pl_128, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_360 : Nat.Prime 129892122505361737606067 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_10, ⟨pl_10, ⟨pl_304, trivial⟩⟩⟩⟩
private theorem pl_361 : Nat.Prime 212682278895581232476071 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_71, ⟨pl_131, ⟨pl_250, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_362 : Nat.Prime 569731370739633951995501 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_2, ⟨ps_21, ⟨ps_383, ⟨ps_396, ⟨pl_155, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_363 : Nat.Prime 823368070115768733505273 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_1, ⟨ps_13, ⟨ps_55, ⟨ps_85, ⟨ps_193, ⟨pl_255, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_364 : Nat.Prime 1538412516972738026715197 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_224, ⟨ps_299, ⟨pl_302, trivial⟩⟩⟩⟩
private theorem pl_365 : Nat.Prime 1685481483108287231551021 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_302, ⟨pl_141, ⟨pl_210, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_366 : Nat.Prime 2379324175544780703154471 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_15, ⟨pl_350, trivial⟩⟩⟩⟩⟩
private theorem pl_367 : Nat.Prime 4482994628405877637124569 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_20))))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_272, ⟨ps_421, ⟨pl_272, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_368 : Nat.Prime 4685868655893799351816271 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_20))))) ⟨ps_0, ⟨ps_2, ⟨ps_8, ⟨pl_357, trivial⟩⟩⟩⟩
private theorem pl_369 : Nat.Prime 6836776448875607423946013 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_1, ⟨pl_362, trivial⟩⟩⟩
private theorem pl_370 : Nat.Prime 37705931963947648851042431 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_2, ⟨ps_67, ⟨ps_144, ⟨pl_335, trivial⟩⟩⟩⟩⟩
private theorem pl_371 : Nat.Prime 49780733656249037538292057 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_58, ⟨ps_158, ⟨pl_330, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_372 : Nat.Prime 64645317824823567398178569 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_4, ⟨ps_79, ⟨ps_289, ⟨pl_36, ⟨pl_229, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_373 : Nat.Prime 68367764488756074239460131 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_2, ⟨pl_369, trivial⟩⟩⟩
private theorem pl_374 : Nat.Prime 252702267619398831697760641 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_3, ⟨ps_85, ⟨pl_338, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_375 : Nat.Prime 321378415120425343280784047 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_20)))) ⟨ps_0, ⟨pl_197, ⟨pl_323, trivial⟩⟩⟩
private theorem pl_376 : Nat.Prime 456438591615810214592894857 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_20))))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_5, ⟨ps_8, ⟨pl_109, ⟨pl_298, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_377 : Nat.Prime 800766181503438739984862227 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_20))))) ⟨ps_0, ⟨ps_1, ⟨ps_238, ⟨pl_156, ⟨pl_287, trivial⟩⟩⟩⟩⟩
private theorem pl_378 : Nat.Prime 7955632898640258163570226129 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_3, ⟨ps_11, ⟨ps_23, ⟨ps_28, ⟨ps_34, ⟨ps_96, ⟨pl_305, trivial⟩⟩⟩⟩⟩⟩⟩⟩
private theorem pl_379 : Nat.Prime 13140517916208739248283553333 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_5, ⟨pl_374, trivial⟩⟩⟩
private theorem pl_380 : Nat.Prime 15905375853069825811161603059 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨pl_232, ⟨pl_329, trivial⟩⟩⟩
private theorem pl_381 : Nat.Prime 16877653043310031884515695043 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_3, ⟨ps_8, ⟨pl_215, ⟨pl_301, trivial⟩⟩⟩⟩⟩
private theorem pl_382 : Nat.Prime 23694052025553461261429541979 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_206, ⟨pl_359, trivial⟩⟩⟩⟩⟩
private theorem pl_383 : Nat.Prime 33193468960799056817437472633 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_12, ⟨ps_240, ⟨pl_173, ⟨pl_286, trivial⟩⟩⟩⟩⟩
private theorem pl_384 : Nat.Prime 66386937921598113634874945267 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨pl_383, trivial⟩⟩
private theorem pl_385 : Nat.Prime 101482707138216779565000146597 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_21))))) ⟨ps_0, ⟨ps_5, ⟨ps_165, ⟨ps_213, ⟨pl_38, ⟨pl_291, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_386 : Nat.Prime 401950268784569100668039811373 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_21))))) ⟨ps_0, ⟨ps_1, ⟨ps_275, ⟨pl_364, trivial⟩⟩⟩⟩
private theorem pl_387 : Nat.Prime 691531715684937419808363366899 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_23, ⟨pl_125, ⟨pl_344, trivial⟩⟩⟩⟩
private theorem pl_388 : Nat.Prime 700300911077920405957863180257 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨pl_42, ⟨pl_354, trivial⟩⟩⟩
private theorem pl_389 : Nat.Prime 816863094618753447482814420667 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_1, ⟨ps_205, ⟨pl_184, ⟨pl_316, trivial⟩⟩⟩⟩⟩
private theorem pl_390 : Nat.Prime 1817186740124195326154420433013 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_1, ⟨ps_12, ⟨ps_17, ⟨ps_24, ⟨pl_152, ⟨pl_308, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_391 : Nat.Prime 1982115882835268242353521749817 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_4, ⟨ps_13, ⟨pl_252, ⟨pl_307, trivial⟩⟩⟩⟩⟩
private theorem pl_392 : Nat.Prime 20599911458434972442256299303411 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_2, ⟨ps_20, ⟨ps_137, ⟨ps_138, ⟨ps_309, ⟨ps_337, ⟨pl_273, trivial⟩⟩⟩⟩⟩⟩⟩⟩
private theorem pl_393 : Nat.Prime 68185240355017808709711018629051 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_21)))) ⟨ps_0, ⟨ps_2, ⟨ps_5, ⟨ps_30, ⟨pl_377, trivial⟩⟩⟩⟩⟩
private theorem pl_394 : Nat.Prime 329096571781659034757058557999221 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_21))))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_15, ⟨ps_16, ⟨ps_157, ⟨pl_80, ⟨pl_319, trivial⟩⟩⟩⟩⟩⟩⟩⟩
private theorem pl_395 : Nat.Prime 7789119605022351480194233615709309 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_21))))) ⟨ps_0, ⟨ps_6, ⟨ps_43, ⟨ps_363, ⟨pl_368, trivial⟩⟩⟩⟩⟩
private theorem pl_396 : Nat.Prime 8293640281926827468568774856271333 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_3, ⟨ps_36, ⟨pl_390, trivial⟩⟩⟩⟩
private theorem pl_397 : Nat.Prime 1298052557941234459348880707849885949 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_7, ⟨ps_9, ⟨pl_388, trivial⟩⟩⟩⟩
private theorem pl_398 : Nat.Prime 2727186378144304728276139698640060699 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_1, ⟨ps_23, ⟨ps_307, ⟨ps_316, ⟨ps_372, ⟨pl_143, ⟨pl_245, trivial⟩⟩⟩⟩⟩⟩⟩⟩
private theorem pl_399 : Nat.Prime 19097408438983252022539161225952766209 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_1, ⟨ps_192, ⟨ps_447, ⟨pl_116, ⟨pl_324, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_400 : Nat.Prime 52015740722339263184737092085706765503 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨ps_15, ⟨pl_395, trivial⟩⟩⟩⟩⟩
private theorem pl_401 : Nat.Prime 175681364672130491010829209764148822893 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_3, ⟨pl_249, ⟨pl_371, trivial⟩⟩⟩⟩
private theorem pl_402 : Nat.Prime 176558962126729056023105813169324354221 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_2, ⟨ps_14, ⟨ps_390, ⟨pl_389, trivial⟩⟩⟩⟩⟩
private theorem pl_403 : Nat.Prime 253327996016375185402367538710610995381 := by
  have hjac : jacobiSym (2 : ℤ) 253327996016375185402367538710610995381 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨126663998008187592701183769355305497690, by decide +kernel⟩ : Odd 253327996016375185402367538710610995381)]
    norm_num
  have h1N : 1 < 253327996016375185402367538710610995381 := by decide +kernel
  have hlt_N1 : 253327996016375185402367538710610995381 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 253327996016375185402367538710610995381 (3, 2) (253327996016375185402367538710610995381 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (3 ^ 2) % 253327996016375185402367538710610995381 = (2 * 2 ^ 2 + 1) % 253327996016375185402367538710610995381 := by decide +kernel
  have hcop_D : Nat.Coprime 2 253327996016375185402367538710610995381 := by decide +kernel
  refine prime_of_np1_bls (F := 253327996016375185402367538710610995382) (R := 1) (D := 2) (by decide +kernel) ⟨126663998008187592701183769355305497690, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 2) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 3) (e := 5) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_1 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 17) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_6 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 101) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_25 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 439) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_72 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 691531715684937419808363366899) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_387 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 486 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 486 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 8262 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 8262 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 834462 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 834462 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 2 = 1 → 366328818 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 2 = -1 → 366328818 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 2 = 1 → 253327996016375185402367538710610995382 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 2 = -1 → 253327996016375185402367538710610995382 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    exact ⟨hl5, hr5⟩
  · exact Or.inl (by decide +kernel)
private theorem pl_404 : Nat.Prime 973331161941773989917491086530733253411 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_22))))) ⟨ps_0, ⟨ps_2, ⟨ps_3, ⟨ps_106, ⟨pl_243, ⟨pl_361, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_405 : Nat.Prime 1587222472079985351856713304608515326819 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_22))))) ⟨ps_0, ⟨ps_1, ⟨ps_24, ⟨pl_398, trivial⟩⟩⟩⟩
private theorem pl_406 : Nat.Prime 2830626713580543392758589957613732215371 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨pl_164, ⟨pl_384, trivial⟩⟩⟩⟩⟩
private theorem pl_407 : Nat.Prime 3075424546923910150921210568932631570917 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_1, ⟨ps_10, ⟨ps_13, ⟨ps_15, ⟨ps_21, ⟨ps_166, ⟨pl_380, trivial⟩⟩⟩⟩⟩⟩⟩⟩
private theorem pl_408 : Nat.Prime 14306759520169872941037929565342180258949 := by
  have hjac : jacobiSym (2 : ℤ) 14306759520169872941037929565342180258949 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨7153379760084936470518964782671090129474, by decide +kernel⟩ : Odd 14306759520169872941037929565342180258949)]
    norm_num
  have h1N : 1 < 14306759520169872941037929565342180258949 := by decide +kernel
  have hlt_N1 : 14306759520169872941037929565342180258949 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 14306759520169872941037929565342180258949 (3, 2) (14306759520169872941037929565342180258949 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (3 ^ 2) % 14306759520169872941037929565342180258949 = (2 * 2 ^ 2 + 1) % 14306759520169872941037929565342180258949 := by decide +kernel
  have hcop_D : Nat.Coprime 2 14306759520169872941037929565342180258949 := by decide +kernel
  refine prime_of_np1_bls (F := 14306759520169872941037929565342180258950) (R := 1) (D := 2) (by decide +kernel) ⟨7153379760084936470518964782671090129474, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 2) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 5) (e := 2) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_2 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 643) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_89 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 252013) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_392 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 508273) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_426 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 577351) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_433 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h6 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 321349607) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_159 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h7 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 18725034221) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_228 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 50 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 50 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 32150 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 32150 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 8102217950 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 8102217950 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 2 = 1 → 4118138624100350 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 2 = -1 → 4118138624100350 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 2 = 1 → 2377611452762961172850 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 2 = -1 → 2377611452762961172850 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    have hl6 : legendreSym p 2 = 1 → 764044505944076637051606569950 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl5 h6.1 (by decide +kernel)
    have hr6 : legendreSym p 2 = -1 → 764044505944076637051606569950 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr5 h6.2 (by decide +kernel)
    have hl7 : legendreSym p 2 = 1 → 14306759520169872941037929565342180258950 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl6 h7.1 (by decide +kernel)
    have hr7 : legendreSym p 2 = -1 → 14306759520169872941037929565342180258950 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr6 h7.2 (by decide +kernel)
    exact ⟨hl7, hr7⟩
  · exact Or.inl (by decide +kernel)
private theorem pl_409 : Nat.Prime 14460775197854389637587862368854678096547 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_1, ⟨ps_10, ⟨ps_285, ⟨pl_394, trivial⟩⟩⟩⟩⟩
private theorem pl_410 : Nat.Prime 112578971262926177006208457916773567644101 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_2, ⟨ps_11, ⟨pl_179, trivial⟩⟩⟩⟩
private theorem pl_411 : Nat.Prime 5471572256926553679719262735829257932662147 := by
  have hjac : jacobiSym (2 : ℤ) 5471572256926553679719262735829257932662147 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨2735786128463276839859631367914628966331073, by decide +kernel⟩ : Odd 5471572256926553679719262735829257932662147)]
    norm_num
  have h1N : 1 < 5471572256926553679719262735829257932662147 := by decide +kernel
  have hlt_N1 : 5471572256926553679719262735829257932662147 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 5471572256926553679719262735829257932662147 (5471572256926553679719262735829257932662144, 5471572256926553679719262735829257932662145) (5471572256926553679719262735829257932662147 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (5471572256926553679719262735829257932662144 ^ 2) % 5471572256926553679719262735829257932662147 = (2 * 5471572256926553679719262735829257932662145 ^ 2 + 1) % 5471572256926553679719262735829257932662147 := by decide +kernel
  have hcop_D : Nat.Coprime 2 5471572256926553679719262735829257932662147 := by decide +kernel
  refine prime_of_np1_bls (F := 5471572256926553679719262735829257932662148) (R := 1) (D := 2) (by decide +kernel) ⟨2735786128463276839859631367914628966331073, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (5471572256926553679719262735829257932662144, 5471572256926553679719262735829257932662145)) (q := 2) (e := 2) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (5471572256926553679719262735829257932662144, 5471572256926553679719262735829257932662145)) (q := 7) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_3 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (5471572256926553679719262735829257932662144, 5471572256926553679719262735829257932662145)) (q := 71) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_19 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (5471572256926553679719262735829257932662144, 5471572256926553679719262735829257932662145)) (q := 661) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_92 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 2) (α := (5471572256926553679719262735829257932662144, 5471572256926553679719262735829257932662145)) (q := 220589) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_387 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 2) (α := (5471572256926553679719262735829257932662144, 5471572256926553679719262735829257932662145)) (q := 1216017919) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_186 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h6 := np1_dvd_sub_or_add_one (D := 2) (α := (5471572256926553679719262735829257932662144, 5471572256926553679719262735829257932662145)) (q := 15522814682152032497471) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_356 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 28 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 28 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 1988 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 1988 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 1314068 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 1314068 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 2 = 1 → 289868946052 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 2 = -1 → 289868946052 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 2 = 1 → 352485832560876305788 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 2 = -1 → 352485832560876305788 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    have hl6 : legendreSym p 2 = 1 → 5471572256926553679719262735829257932662148 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl5 h6.1 (by decide +kernel)
    have hr6 : legendreSym p 2 = -1 → 5471572256926553679719262735829257932662148 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr5 h6.2 (by decide +kernel)
    exact ⟨hl6, hr6⟩
  · exact Or.inl (by decide +kernel)
private theorem pl_412 : Nat.Prime 9977934886519528849935625034509727886617431 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_1, ⟨ps_2, ⟨ps_8, ⟨pl_409, trivial⟩⟩⟩⟩⟩
private theorem pl_413 : Nat.Prime 128103347957550779557737282324128837738378539 := by
  have hjac : jacobiSym (2 : ℤ) 128103347957550779557737282324128837738378539 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨64051673978775389778868641162064418869189269, by decide +kernel⟩ : Odd 128103347957550779557737282324128837738378539)]
    norm_num
  have h1N : 1 < 128103347957550779557737282324128837738378539 := by decide +kernel
  have hlt_N1 : 128103347957550779557737282324128837738378539 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 128103347957550779557737282324128837738378539 (128103347957550779557737282324128837738378536, 128103347957550779557737282324128837738378537) (128103347957550779557737282324128837738378539 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (128103347957550779557737282324128837738378536 ^ 2) % 128103347957550779557737282324128837738378539 = (2 * 128103347957550779557737282324128837738378537 ^ 2 + 1) % 128103347957550779557737282324128837738378539 := by decide +kernel
  have hcop_D : Nat.Coprime 2 128103347957550779557737282324128837738378539 := by decide +kernel
  refine prime_of_np1_bls (F := 128103347957550779557737282324128837738378540) (R := 1) (D := 2) (by decide +kernel) ⟨64051673978775389778868641162064418869189269, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (128103347957550779557737282324128837738378536, 128103347957550779557737282324128837738378537)) (q := 2) (e := 2) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (128103347957550779557737282324128837738378536, 128103347957550779557737282324128837738378537)) (q := 5) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_2 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (128103347957550779557737282324128837738378536, 128103347957550779557737282324128837738378537)) (q := 13) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_5 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (128103347957550779557737282324128837738378536, 128103347957550779557737282324128837738378537)) (q := 19858757) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_90 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 2) (α := (128103347957550779557737282324128837738378536, 128103347957550779557737282324128837738378537)) (q := 51200707) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_118 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 2) (α := (128103347957550779557737282324128837738378536, 128103347957550779557737282324128837738378537)) (q := 11289160507) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_224 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h6 := np1_dvd_sub_or_add_one (D := 2) (α := (128103347957550779557737282324128837738378536, 128103347957550779557737282324128837738378537)) (q := 42923731025387903) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_320 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 20 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 20 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 260 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 260 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 5163276820 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 5163276820 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 2 = 1 → 264363423620711740 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 2 = -1 → 264363423620711740 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 2 = 1 → 2984441121434249922439252180 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 2 = -1 → 2984441121434249922439252180 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    have hl6 : legendreSym p 2 = 1 → 128103347957550779557737282324128837738378540 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl5 h6.1 (by decide +kernel)
    have hr6 : legendreSym p 2 = -1 → 128103347957550779557737282324128837738378540 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr5 h6.2 (by decide +kernel)
    exact ⟨hl6, hr6⟩
  · exact Or.inl (by decide +kernel)
private theorem pl_414 : Nat.Prime 1297096563059090794646845262096984189067958859 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_96, ⟨ps_112, ⟨pl_247, ⟨pl_378, trivial⟩⟩⟩⟩⟩
private theorem pl_415 : Nat.Prime 12865339436229363305658358566939948939969184987 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_22)))) ⟨ps_0, ⟨ps_1, ⟨ps_4, ⟨ps_19, ⟨ps_215, ⟨ps_395, ⟨pl_28, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_416 : Nat.Prime 13755200516415211141244730819411212800405300447 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_22))))) ⟨ps_0, ⟨ps_1, ⟨ps_5, ⟨ps_99, ⟨ps_104, ⟨ps_106, ⟨ps_260, ⟨pl_392, trivial⟩⟩⟩⟩⟩⟩⟩⟩
private theorem pl_417 : Nat.Prime 25761468299774181620546247053421181722780798341 := by
  have hjac : jacobiSym (2 : ℤ) 25761468299774181620546247053421181722780798341 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨12880734149887090810273123526710590861390399170, by decide +kernel⟩ : Odd 25761468299774181620546247053421181722780798341)]
    norm_num
  have h1N : 1 < 25761468299774181620546247053421181722780798341 := by decide +kernel
  have hlt_N1 : 25761468299774181620546247053421181722780798341 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 25761468299774181620546247053421181722780798341 (3, 2) (25761468299774181620546247053421181722780798341 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (3 ^ 2) % 25761468299774181620546247053421181722780798341 = (2 * 2 ^ 2 + 1) % 25761468299774181620546247053421181722780798341 := by decide +kernel
  have hcop_D : Nat.Coprime 2 25761468299774181620546247053421181722780798341 := by decide +kernel
  refine prime_of_np1_bls (F := 274959481947713658) (R := 93691870952364489935216863999) (D := 2) (by decide +kernel) ⟨12880734149887090810273123526710590861390399170, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 2) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 3) (e := 2) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_1 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 131) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_30 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 66541) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_333 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 1752409411) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_191 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 18 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 18 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 2358 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 2358 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 156903678 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 156903678 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 2 = 1 → 274959481947713658 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 2 = -1 → 274959481947713658 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    exact ⟨hl4, hr4⟩
  · refine Or.inr ⟨by decide +kernel, fun t => ?_⟩
    dsimp only
    exact ⟨not_sq_between (t0 := 139250946938692573) (by decide +kernel) (by decide +kernel), not_sq_between (t0 := 135708535009021085) (by decide +kernel) (by decide +kernel)⟩
private theorem pl_418 : Nat.Prime 106132056682051891672713447826183496131435274633 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_22))))) ⟨ps_0, ⟨ps_233, ⟨pl_293, ⟨pl_381, trivial⟩⟩⟩⟩
private theorem pl_419 : Nat.Prime 202328219696818287315297260164517482579621527109 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_23))) ⟨ps_0, ⟨ps_1, ⟨ps_24, ⟨ps_123, ⟨pl_405, trivial⟩⟩⟩⟩⟩
private theorem pl_420 : Nat.Prime 628825178788355584996152296265647978118944649407 := prime_of_checkNM1 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true nm1_ok_23))) ⟨ps_0, ⟨pl_33, ⟨pl_282, ⟨pl_379, trivial⟩⟩⟩⟩
private theorem pl_421 : Nat.Prime 662329572107526645721868614296672740604610291631 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_23))) ⟨ps_0, ⟨ps_2, ⟨pl_55, ⟨pl_408, trivial⟩⟩⟩⟩
private theorem pl_422 : Nat.Prime 809312878787273149261189040658069930318486108437 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_23)))) ⟨ps_0, ⟨pl_419, trivial⟩⟩
private theorem pl_423 : Nat.Prime 1348209799956398439634045470860778417996592021361 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true nm1_ok_23)))) ⟨ps_0, ⟨ps_2, ⟨pl_328, ⟨pl_385, trivial⟩⟩⟩⟩
private theorem pl_424 : Nat.Prime 1462523407946554305544931475774674731552832313923 := prime_of_checkNM1 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_23))) ⟨ps_0, ⟨ps_117, ⟨ps_198, ⟨ps_442, ⟨pl_171, ⟨pl_375, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_425 : Nat.Prime 2512957088102484450729404783593477018187332447483 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_23)))) ⟨ps_0, ⟨ps_1, ⟨ps_65, ⟨ps_323, ⟨ps_335, ⟨pl_180, ⟨pl_370, trivial⟩⟩⟩⟩⟩⟩⟩
private theorem pl_426 : Nat.Prime 22671837867791452776845194649146835292434628600079 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true nm1_ok_23)))) ⟨ps_0, ⟨ps_1, ⟨ps_3, ⟨pl_221, ⟨pl_399, trivial⟩⟩⟩⟩⟩
private theorem pl_427 : Nat.Prime 57611455843908376536128568458423533860504593945845163 := by
  have hjac : jacobiSym (2 : ℤ) 57611455843908376536128568458423533860504593945845163 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨28805727921954188268064284229211766930252296972922581, by decide +kernel⟩ : Odd 57611455843908376536128568458423533860504593945845163)]
    norm_num
  have h1N : 1 < 57611455843908376536128568458423533860504593945845163 := by decide +kernel
  have hlt_N1 : 57611455843908376536128568458423533860504593945845163 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 57611455843908376536128568458423533860504593945845163 (57611455843908376536128568458423533860504593945845160, 57611455843908376536128568458423533860504593945845161) (57611455843908376536128568458423533860504593945845163 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (57611455843908376536128568458423533860504593945845160 ^ 2) % 57611455843908376536128568458423533860504593945845163 = (2 * 57611455843908376536128568458423533860504593945845161 ^ 2 + 1) % 57611455843908376536128568458423533860504593945845163 := by decide +kernel
  have hcop_D : Nat.Coprime 2 57611455843908376536128568458423533860504593945845163 := by decide +kernel
  refine prime_of_np1_bls (F := 57611455843908376536128568458423533860504593945845164) (R := 1) (D := 2) (by decide +kernel) ⟨28805727921954188268064284229211766930252296972922581, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (57611455843908376536128568458423533860504593945845160, 57611455843908376536128568458423533860504593945845161)) (q := 2) (e := 2) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (57611455843908376536128568458423533860504593945845160, 57611455843908376536128568458423533860504593945845161)) (q := 3) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_1 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (57611455843908376536128568458423533860504593945845160, 57611455843908376536128568458423533860504593945845161)) (q := 61223) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_328 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (57611455843908376536128568458423533860504593945845160, 57611455843908376536128568458423533860504593945845161)) (q := 3866217151) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_205 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 2) (α := (57611455843908376536128568458423533860504593945845160, 57611455843908376536128568458423533860504593945845161)) (q := 313754294681) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_254 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 2) (α := (57611455843908376536128568458423533860504593945845160, 57611455843908376536128568458423533860504593945845161)) (q := 64645317824823567398178569) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_372 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 12 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 12 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 734676 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 734676 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 2840416951628076 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 2840416951628076 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 2 = 1 → 891193017258023080017063756 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 2 = -1 → 891193017258023080017063756 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 2 = 1 → 57611455843908376536128568458423533860504593945845164 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 2 = -1 → 57611455843908376536128568458423533860504593945845164 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    exact ⟨hl5, hr5⟩
  · exact Or.inl (by decide +kernel)
private theorem pl_428 : Nat.Prime 115222911687816753072257136916847067721009187891690327 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_23))) ⟨ps_0, ⟨pl_427, trivial⟩⟩
private theorem pl_429 : Nat.Prime 297402184147368599659288887441244709842136156177789381 := prime_of_checkNM1 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_23)))) ⟨ps_0, ⟨ps_2, ⟨ps_17, ⟨ps_91, ⟨pl_139, ⟨pl_406, trivial⟩⟩⟩⟩⟩⟩
private theorem pl_430 : Nat.Prime 652535449348343476612270433310351554855784700742607179 := by
  have hjac : jacobiSym (2 : ℤ) 652535449348343476612270433310351554855784700742607179 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨326267724674171738306135216655175777427892350371303589, by decide +kernel⟩ : Odd 652535449348343476612270433310351554855784700742607179)]
    norm_num
  have h1N : 1 < 652535449348343476612270433310351554855784700742607179 := by decide +kernel
  have hlt_N1 : 652535449348343476612270433310351554855784700742607179 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 652535449348343476612270433310351554855784700742607179 (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177) (652535449348343476612270433310351554855784700742607179 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (652535449348343476612270433310351554855784700742607176 ^ 2) % 652535449348343476612270433310351554855784700742607179 = (2 * 652535449348343476612270433310351554855784700742607177 ^ 2 + 1) % 652535449348343476612270433310351554855784700742607179 := by decide +kernel
  have hcop_D : Nat.Coprime 2 652535449348343476612270433310351554855784700742607179 := by decide +kernel
  refine prime_of_np1_bls (F := 652535449348343476612270433310351554855784700742607180) (R := 1) (D := 2) (by decide +kernel) ⟨326267724674171738306135216655175777427892350371303589, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177)) (q := 2) (e := 2) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177)) (q := 3) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_1 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177)) (q := 5) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_2 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177)) (q := 11) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_4 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 2) (α := (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177)) (q := 47) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_14 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 2) (α := (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177)) (q := 1061453) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_3 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h6 := np1_dvd_sub_or_add_one (D := 2) (α := (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177)) (q := 24082831) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_94 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h7 := np1_dvd_sub_or_add_one (D := 2) (α := (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177)) (q := 1802900059) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_192 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h8 := np1_dvd_sub_or_add_one (D := 2) (α := (652535449348343476612270433310351554855784700742607176, 652535449348343476612270433310351554855784700742607177)) (q := 456438591615810214592894857) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_376 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 12 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 12 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 60 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 60 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 660 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 660 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 2 = 1 → 31020 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 2 = -1 → 31020 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 2 = 1 → 32926272060 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 2 = -1 → 32926272060 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    have hl6 : legendreSym p 2 = 1 → 792957845481001860 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl5 h6.1 (by decide +kernel)
    have hr6 : legendreSym p 2 = -1 → 792957845481001860 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr5 h6.2 (by decide +kernel)
    have hl7 : legendreSym p 2 = 1 → 1429623746402211136773109740 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl6 h7.1 (by decide +kernel)
    have hr7 : legendreSym p 2 = -1 → 1429623746402211136773109740 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr6 h7.2 (by decide +kernel)
    have hl8 : legendreSym p 2 = 1 → 652535449348343476612270433310351554855784700742607180 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl7 h8.1 (by decide +kernel)
    have hr8 : legendreSym p 2 = -1 → 652535449348343476612270433310351554855784700742607180 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr7 h8.2 (by decide +kernel)
    exact ⟨hl8, hr8⟩
  · exact Or.inl (by decide +kernel)
private theorem pl_431 : Nat.Prime 3065130089340130492752483522221284040773530082150052587 := by
  have hjac : jacobiSym (2 : ℤ) 3065130089340130492752483522221284040773530082150052587 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨1532565044670065246376241761110642020386765041075026293, by decide +kernel⟩ : Odd 3065130089340130492752483522221284040773530082150052587)]
    norm_num
  have h1N : 1 < 3065130089340130492752483522221284040773530082150052587 := by decide +kernel
  have hlt_N1 : 3065130089340130492752483522221284040773530082150052587 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 3065130089340130492752483522221284040773530082150052587 (3065130089340130492752483522221284040773530082150052584, 3065130089340130492752483522221284040773530082150052585) (3065130089340130492752483522221284040773530082150052587 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (3065130089340130492752483522221284040773530082150052584 ^ 2) % 3065130089340130492752483522221284040773530082150052587 = (2 * 3065130089340130492752483522221284040773530082150052585 ^ 2 + 1) % 3065130089340130492752483522221284040773530082150052587 := by decide +kernel
  have hcop_D : Nat.Coprime 2 3065130089340130492752483522221284040773530082150052587 := by decide +kernel
  refine prime_of_np1_bls (F := 3065130089340130492752483522221284040773530082150052588) (R := 1) (D := 2) (by decide +kernel) ⟨1532565044670065246376241761110642020386765041075026293, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (3065130089340130492752483522221284040773530082150052584, 3065130089340130492752483522221284040773530082150052585)) (q := 2) (e := 2) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (3065130089340130492752483522221284040773530082150052584, 3065130089340130492752483522221284040773530082150052585)) (q := 587) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_84 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (3065130089340130492752483522221284040773530082150052584, 3065130089340130492752483522221284040773530082150052585)) (q := 1613) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_136 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (3065130089340130492752483522221284040773530082150052584, 3065130089340130492752483522221284040773530082150052585)) (q := 809312878787273149261189040658069930318486108437) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_422 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 2348 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 2348 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 3787324 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 3787324 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 3065130089340130492752483522221284040773530082150052588 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 3065130089340130492752483522221284040773530082150052588 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    exact ⟨hl3, hr3⟩
  · exact Or.inl (by decide +kernel)
private theorem pl_432 : Nat.Prime 44372913938119320666150073985606833205961661651274374649 := prime_of_checkNM1 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true nm1_ok_23)))) ⟨ps_0, ⟨ps_4, ⟨pl_208, ⟨pl_412, trivial⟩⟩⟩⟩
private theorem pl_433 : Nat.Prime 6858816619345752462211191498276216511750438490884000417361 := by
  have hjac : jacobiSym (3 : ℤ) 6858816619345752462211191498276216511750438490884000417361 = -1 := by
    rw [jacobiSym.mod_right (3 : ℤ) (⟨3429408309672876231105595749138108255875219245442000208680, by decide +kernel⟩ : Odd 6858816619345752462211191498276216511750438490884000417361)]
    norm_num
  have h1N : 1 < 6858816619345752462211191498276216511750438490884000417361 := by decide +kernel
  have hlt_N1 : 6858816619345752462211191498276216511750438490884000417361 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 3 6858816619345752462211191498276216511750438490884000417361 (2494115134307546349894978726645896913363795814866909242678, 1870586350730659762421234044984422685022846861150181932008) (6858816619345752462211191498276216511750438490884000417361 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (2494115134307546349894978726645896913363795814866909242678 ^ 2) % 6858816619345752462211191498276216511750438490884000417361 = (3 * 1870586350730659762421234044984422685022846861150181932008 ^ 2 + 1) % 6858816619345752462211191498276216511750438490884000417361 := by decide +kernel
  have hcop_D : Nat.Coprime 3 6858816619345752462211191498276216511750438490884000417361 := by decide +kernel
  refine prime_of_np1_bls (F := 2229945668032221494444406) (R := 3075777458469739862702735396376427) (D := 3) (by decide +kernel) ⟨3429408309672876231105595749138108255875219245442000208680, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 3) (α := (2494115134307546349894978726645896913363795814866909242678, 1870586350730659762421234044984422685022846861150181932008)) (q := 2) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 3) (α := (2494115134307546349894978726645896913363795814866909242678, 1870586350730659762421234044984422685022846861150181932008)) (q := 3) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_1 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 3) (α := (2494115134307546349894978726645896913363795814866909242678, 1870586350730659762421234044984422685022846861150181932008)) (q := 37) (e := 3) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_11 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 3) (α := (2494115134307546349894978726645896913363795814866909242678, 1870586350730659762421234044984422685022846861150181932008)) (q := 2447) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_156 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 3) (α := (2494115134307546349894978726645896913363795814866909242678, 1870586350730659762421234044984422685022846861150181932008)) (q := 43889) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_308 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 3) (α := (2494115134307546349894978726645896913363795814866909242678, 1870586350730659762421234044984422685022846861150181932008)) (q := 127739) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_366 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h6 := np1_dvd_sub_or_add_one (D := 3) (α := (2494115134307546349894978726645896913363795814866909242678, 1870586350730659762421234044984422685022846861150181932008)) (q := 534841) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_429 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 3 = 1 → 6 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 3 = -1 → 6 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 3 = 1 → 303918 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 3 = -1 → 303918 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 3 = 1 → 743687346 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 3 = -1 → 743687346 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 3 = 1 → 32639693928594 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 3 = -1 → 32639693928594 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 3 = 1 → 4169361862744668966 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 3 = -1 → 4169361862744668966 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    have hl6 : legendreSym p 3 = 1 → 2229945668032221494444406 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl5 h6.1 (by decide +kernel)
    have hr6 : legendreSym p 3 = -1 → 2229945668032221494444406 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr5 h6.2 (by decide +kernel)
    exact ⟨hl6, hr6⟩
  · refine Or.inr ⟨by decide +kernel, fun t => ?_⟩
    dsimp only
    exact ⟨not_sq_between (t0 := 1039323217828827578585179) (by decide +kernel) (by decide +kernel), not_sq_between (t0 := 1190622450203393915859227) (by decide +kernel) (by decide +kernel)⟩
private theorem pl_434 : Nat.Prime 9892536522692032483985326892179930368202990365703843713739 := by
  have hjac : jacobiSym (2 : ℤ) 9892536522692032483985326892179930368202990365703843713739 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨4946268261346016241992663446089965184101495182851921856869, by decide +kernel⟩ : Odd 9892536522692032483985326892179930368202990365703843713739)]
    norm_num
  have h1N : 1 < 9892536522692032483985326892179930368202990365703843713739 := by decide +kernel
  have hlt_N1 : 9892536522692032483985326892179930368202990365703843713739 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 9892536522692032483985326892179930368202990365703843713739 (9892536522692032483985326892179930368202990365703843713736, 9892536522692032483985326892179930368202990365703843713737) (9892536522692032483985326892179930368202990365703843713739 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (9892536522692032483985326892179930368202990365703843713736 ^ 2) % 9892536522692032483985326892179930368202990365703843713739 = (2 * 9892536522692032483985326892179930368202990365703843713737 ^ 2 + 1) % 9892536522692032483985326892179930368202990365703843713739 := by decide +kernel
  have hcop_D : Nat.Coprime 2 9892536522692032483985326892179930368202990365703843713739 := by decide +kernel
  refine prime_of_np1_bls (F := 9892536522692032483985326892179930368202990365703843713740) (R := 1) (D := 2) (by decide +kernel) ⟨4946268261346016241992663446089965184101495182851921856869, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (9892536522692032483985326892179930368202990365703843713736, 9892536522692032483985326892179930368202990365703843713737)) (q := 2) (e := 2) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (9892536522692032483985326892179930368202990365703843713736, 9892536522692032483985326892179930368202990365703843713737)) (q := 5) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_2 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (9892536522692032483985326892179930368202990365703843713736, 9892536522692032483985326892179930368202990365703843713737)) (q := 13) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_5 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (9892536522692032483985326892179930368202990365703843713736, 9892536522692032483985326892179930368202990365703843713737)) (q := 73) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_20 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 2) (α := (9892536522692032483985326892179930368202990365703843713736, 9892536522692032483985326892179930368202990365703843713737)) (q := 1723) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_143 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 2) (α := (9892536522692032483985326892179930368202990365703843713736, 9892536522692032483985326892179930368202990365703843713737)) (q := 2361379) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_34 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h6 := np1_dvd_sub_or_add_one (D := 2) (α := (9892536522692032483985326892179930368202990365703843713736, 9892536522692032483985326892179930368202990365703843713737)) (q := 128103347957550779557737282324128837738378539) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_413 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 20 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 20 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 260 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 260 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 18980 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 18980 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 2 = 1 → 32702540 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 2 = -1 → 32702540 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 2 = 1 → 77223091202660 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 2 = -1 → 77223091202660 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    have hl6 : legendreSym p 2 = 1 → 9892536522692032483985326892179930368202990365703843713740 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl5 h6.1 (by decide +kernel)
    have hr6 : legendreSym p 2 = -1 → 9892536522692032483985326892179930368202990365703843713740 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr5 h6.2 (by decide +kernel)
    exact ⟨hl6, hr6⟩
  · exact Or.inl (by decide +kernel)
private theorem pl_435 : Nat.Prime 570396188585483563657295163617203189715627760047467586020003 := by
  have hjac : jacobiSym (2 : ℤ) 570396188585483563657295163617203189715627760047467586020003 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨285198094292741781828647581808601594857813880023733793010001, by decide +kernel⟩ : Odd 570396188585483563657295163617203189715627760047467586020003)]
    norm_num
  have h1N : 1 < 570396188585483563657295163617203189715627760047467586020003 := by decide +kernel
  have hlt_N1 : 570396188585483563657295163617203189715627760047467586020003 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 2 570396188585483563657295163617203189715627760047467586020003 (570396188585483563657295163617203189715627760047467586020000, 570396188585483563657295163617203189715627760047467586020001) (570396188585483563657295163617203189715627760047467586020003 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (570396188585483563657295163617203189715627760047467586020000 ^ 2) % 570396188585483563657295163617203189715627760047467586020003 = (2 * 570396188585483563657295163617203189715627760047467586020001 ^ 2 + 1) % 570396188585483563657295163617203189715627760047467586020003 := by decide +kernel
  have hcop_D : Nat.Coprime 2 570396188585483563657295163617203189715627760047467586020003 := by decide +kernel
  refine prime_of_np1_bls (F := 570396188585483563657295163617203189715627760047467586020004) (R := 1) (D := 2) (by decide +kernel) ⟨285198094292741781828647581808601594857813880023733793010001, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (570396188585483563657295163617203189715627760047467586020000, 570396188585483563657295163617203189715627760047467586020001)) (q := 2) (e := 2) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (570396188585483563657295163617203189715627760047467586020000, 570396188585483563657295163617203189715627760047467586020001)) (q := 46523) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_312 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (570396188585483563657295163617203189715627760047467586020000, 570396188585483563657295163617203189715627760047467586020001)) (q := 3065130089340130492752483522221284040773530082150052587) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_431 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 2 = 1 → 186092 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 186092 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 570396188585483563657295163617203189715627760047467586020004 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 570396188585483563657295163617203189715627760047467586020004 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    exact ⟨hl2, hr2⟩
  · exact Or.inl (by decide +kernel)
private theorem pl_436 : Nat.Prime 77741704213275272990643220188295759387840110737705415889303326552023 := by
  have hjac : jacobiSym (5 : ℤ) 77741704213275272990643220188295759387840110737705415889303326552023 = -1 := by
    rw [jacobiSym.mod_right (5 : ℤ) (⟨38870852106637636495321610094147879693920055368852707944651663276011, by decide +kernel⟩ : Odd 77741704213275272990643220188295759387840110737705415889303326552023)]
    norm_num
  have h1N : 1 < 77741704213275272990643220188295759387840110737705415889303326552023 := by decide +kernel
  have hlt_N1 : 77741704213275272990643220188295759387840110737705415889303326552023 + 1 < 2 ^ 256 := by decide +kernel
  have hpow_np1 : qPowMod 5 77741704213275272990643220188295759387840110737705415889303326552023 (38870852106637636495321610094147879693920055368852707944651663276010, 38870852106637636495321610094147879693920055368852707944651663276011) (77741704213275272990643220188295759387840110737705415889303326552023 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (38870852106637636495321610094147879693920055368852707944651663276010 ^ 2) % 77741704213275272990643220188295759387840110737705415889303326552023 = (5 * 38870852106637636495321610094147879693920055368852707944651663276011 ^ 2 + 1) % 77741704213275272990643220188295759387840110737705415889303326552023 := by decide +kernel
  have hcop_D : Nat.Coprime 5 77741704213275272990643220188295759387840110737705415889303326552023 := by decide +kernel
  refine prime_of_np1_bls (F := 17367448693601295309885646751064) (R := 4476288117201562182272863364709830641) (D := 5) (by decide +kernel) ⟨38870852106637636495321610094147879693920055368852707944651663276011, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 5) (α := (38870852106637636495321610094147879693920055368852707944651663276010, 38870852106637636495321610094147879693920055368852707944651663276011)) (q := 2) (e := 3) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_0 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 5) (α := (38870852106637636495321610094147879693920055368852707944651663276010, 38870852106637636495321610094147879693920055368852707944651663276011)) (q := 3) (e := 3) hp hp_odd hpN h1N hcop_D hnorm_np1 ps_1 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 5) (α := (38870852106637636495321610094147879693920055368852707944651663276010, 38870852106637636495321610094147879693920055368852707944651663276011)) (q := 629728361) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_169 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 5) (α := (38870852106637636495321610094147879693920055368852707944651663276010, 38870852106637636495321610094147879693920055368852707944651663276011)) (q := 3714400093) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_202 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 5) (α := (38870852106637636495321610094147879693920055368852707944651663276010, 38870852106637636495321610094147879693920055368852707944651663276011)) (q := 34374812573) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 pl_236 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl1 : legendreSym p 5 = 1 → 216 ∣ p - 1 := mul_dvd_of_gcd_one_imp h0.1 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 5 = -1 → 216 ∣ p + 1 := mul_dvd_of_gcd_one_imp h0.2 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 5 = 1 → 136021325976 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 5 = -1 → 136021325976 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 5 = 1 → 505237625855237715768 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 5 = -1 → 505237625855237715768 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 5 = 1 → 17367448693601295309885646751064 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 5 = -1 → 17367448693601295309885646751064 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    exact ⟨hl4, hr4⟩
  · refine Or.inr ⟨by decide +kernel, fun t => ?_⟩
    dsimp only
    exact ⟨not_sq_between (t0 := 1890912764329102936771090595281) (by decide +kernel) (by decide +kernel), not_sq_between (t0 := 15476535929272192373114556155783) (by decide +kernel) (by decide +kernel)⟩

/-! ## 10. Witness proofs for 3 ≤ n ≤ 152, batched -/
private theorem wt_ok_0 : ((((checkW1 3 7 && (checkW1 4 19 && checkW1 5 17)) && (checkW1 6 47 && (checkW1 7 131 && checkW1 8 41))) && ((checkW1 9 43 && (checkW1 10 1279 && checkW1 11 503)) && (checkW1 12 113 && (checkW1 13 2917 && checkW1 14 569)))) && (((checkW1 15 198623 && (checkW1 16 14083 && checkW1 17 26693)) && (checkW1 18 201611 && (checkW1 19 42998951 && checkW1 20 41931041))) && ((checkW1 21 52635749 && (checkW1 22 1296973 && checkW1 23 169097)) && ((checkW1 24 7457 && checkW1 25 1304394227) && (checkW1 26 189799 && checkW1 27 436585013))))) = true := by decide +kernel
private theorem wt_ok_1 : ((((checkW1 28 713444527 && (checkW1 29 2062225210273 && checkW1 30 56821)) && (checkW1 31 40296628913 && (checkW1 32 31551555041 && checkW1 33 30442037))) && ((checkW1 34 822827007841 && (checkW1 35 40387197911 && checkW2 36 967 9587)) && (checkW1 37 3772530546131 && (checkW1 38 5073466546857451 && checkW1 39 4542977)))) && (((checkW2 40 9739 133649 && (checkW1 41 923472380318069459 && checkW1 42 1778776160687843)) && (checkW1 43 128902834836361 && (checkW1 44 8126656908569 && checkW2 45 5167 9473))) && ((checkW1 46 11378501 && (checkW1 47 641327568378100859 && checkW2 48 421 5839147)) && ((checkW1 49 9733730649583 && checkW1 50 1830367931934795473989) && (checkW1 51 28173077760708160673 && checkW1 52 361952701403))))) = true := by decide +kernel
private theorem wt_ok_2 : ((((checkW1 53 2621421166181 && (checkW1 54 63883006907 && checkW3 55 401 2111 10337)) && (checkW2 56 11677 212837 && (checkW1 57 823368070115768733505273 && checkW1 58 2060287780214890691))) && ((checkW1 59 45940016099172731 && (checkW2 60 2749 17010391 && checkW2 61 1100249 20440201)) && (checkW1 62 755130217349523478409 && (checkW3 63 409 2027 1437757 && checkW1 64 20059815835268382181)))) && (((checkW1 65 2379324175544780703154471 && (checkW1 66 1685481483108287231551021 && checkW2 67 624744053 7203458851)) && (checkW2 68 72383 318907 && (checkW1 69 1078712287511 && checkW2 70 907321 25519933))) && ((checkW1 71 157710093810728909 && (checkW1 72 68367764488756074239460131 && checkW1 73 1057967023549)) && ((checkW2 74 13640351 159526009 && checkW2 75 477031 510583) && (checkW1 76 1982115882835268242353521749817 && checkW1 77 3765508837472625996647))))) = true := by decide +kernel
private theorem wt_ok_3 : ((((checkW1 78 249684813435683 && (checkW2 79 1024091 80980721 && checkW1 80 129892122505361737606067)) && (checkW1 81 4153439161657 && (checkW3 82 3119 10039 17447407 && checkW2 83 130434581 721772321))) && ((checkW2 84 8527 927273818431 && (checkW1 85 8293640281926827468568774856271333 && checkW2 86 589482653 8590399193)) && (checkW1 87 401950268784569100668039811373 && (checkW1 88 52015740722339263184737092085706765503 && checkW2 89 67068539 17034695371)))) && (((checkW1 90 4482994628405877637124569 && (checkW2 91 101803399 10485245569 && checkW1 92 56892843310202989)) && (checkW3 93 5501 26399 3551323 && (checkW2 94 9370807 118091698481 && checkW1 95 253327996016375185402367538710610995381))) && ((checkW1 96 3075424546923910150921210568932631570917 && (checkW1 97 23694052025553461261429541979 && checkW1 98 176558962126729056023105813169324354221)) && ((checkW1 99 31842550070254771 && checkW2 100 544837 3978595701277) && (checkW4 101 2383 4987 5119 10548103 && checkW2 102 46747 1579359452957113))))) = true := by decide +kernel
private theorem wt_ok_4 : ((((checkW3 103 13163 2661959 58872371 && (checkW2 104 106401179 1524567229 && checkW1 105 662329572107526645721868614296672740604610291631)) && (checkW1 106 68185240355017808709711018629051 && (checkW1 107 12865339436229363305658358566939948939969184987 && checkW1 108 22671837867791452776845194649146835292434628600079))) && ((checkW1 109 612714022676390445719 && (checkW1 110 6147558117008131051 && checkW2 111 358973 85315216153861)) && (checkW2 112 113246729 20262294982067 && (checkW2 113 215910043 689185187 && checkW1 114 106132056682051891672713447826183496131435274633)))) && (((checkW1 115 501338414592016891 && (checkW1 116 1298052557941234459348880707849885949 && checkW2 117 960193307 4039325552173)) && (checkW1 118 19573570526972003771 && (checkW2 119 11700589 4277429080177459 && checkW3 120 2812819 3870913 177742451))) && ((checkW1 121 1348209799956398439634045470860778417996592021361 && (checkW2 122 136216133 10630584299981 && checkW1 123 973331161941773989917491086530733253411)) && ((checkW1 124 175681364672130491010829209764148822893 && checkW1 125 297402184147368599659288887441244709842136156177789381) && (checkW1 126 5471572256926553679719262735829257932662147 && checkW1 127 112578971262926177006208457916773567644101))))) = true := by decide +kernel
private theorem wt_ok_5 : ((((checkW1 128 31831763185750567455319 && (checkW1 129 130217471129320380437 && checkW1 130 9892536522692032483985326892179930368202990365703843713739)) && (checkW1 131 2512957088102484450729404783593477018187332447483 && (checkW1 132 6858816619345752462211191498276216511750438490884000417361 && checkW1 133 1297096563059090794646845262096984189067958859))) && ((checkW1 134 13755200516415211141244730819411212800405300447 && (checkW1 135 8871884934629724044819 && checkW1 136 5748679343730915080053)) && (checkW2 137 33898847 11038028922055297 && (checkW1 138 570396188585483563657295163617203189715627760047467586020003 && checkW2 139 10146327857996537 20470382486170719061)))) && (((checkW2 140 336253 140485272718451197 && (checkW2 141 10324289267 11306524400810491 && checkW2 142 8263 9706307504727159737)) && (checkW1 143 652535449348343476612270433310351554855784700742607179 && (checkW1 144 25761468299774181620546247053421181722780798341 && checkW2 145 3062970353 66552259338284845777))) && ((checkW1 146 44372913938119320666150073985606833205961661651274374649 && (checkW3 147 1774159 32534239 1399913819 && checkW1 148 115222911687816753072257136916847067721009187891690327)) && ((checkW2 149 192611 1288085214651901078487 && checkW1 150 1462523407946554305544931475774674731552832313923) && (checkW1 151 77741704213275272990643220188295759387840110737705415889303326552023 && checkW1 152 628825178788355584996152296265647978118944649407))))) = true := by decide +kernel
private theorem w_3 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 3 ∧ Squarefree d ∧ d.Coprime (2 * 3).factorial ∧ 2 ^ 3 < d ^ 2 := wit1_of_check ps_3 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_0))))
private theorem w_4 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 4 ∧ Squarefree d ∧ d.Coprime (2 * 4).factorial ∧ 2 ^ 4 < d ^ 2 := wit1_of_check ps_7 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_0)))))
private theorem w_5 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 5 ∧ Squarefree d ∧ d.Coprime (2 * 5).factorial ∧ 2 ^ 5 < d ^ 2 := wit1_of_check ps_6 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_0)))))
private theorem w_6 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 6 ∧ Squarefree d ∧ d.Coprime (2 * 6).factorial ∧ 2 ^ 6 < d ^ 2 := wit1_of_check ps_14 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_0))))
private theorem w_7 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 7 ∧ Squarefree d ∧ d.Coprime (2 * 7).factorial ∧ 2 ^ 7 < d ^ 2 := wit1_of_check ps_30 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_0)))))
private theorem w_8 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 8 ∧ Squarefree d ∧ d.Coprime (2 * 8).factorial ∧ 2 ^ 8 < d ^ 2 := wit1_of_check ps_12 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_0)))))
private theorem w_9 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 9 ∧ Squarefree d ∧ d.Coprime (2 * 9).factorial ∧ 2 ^ 9 < d ^ 2 := wit1_of_check ps_13 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_0))))
private theorem w_10 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 10 ∧ Squarefree d ∧ d.Coprime (2 * 10).factorial ∧ 2 ^ 10 < d ^ 2 := wit1_of_check ps_127 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_0)))))
private theorem w_11 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 11 ∧ Squarefree d ∧ d.Coprime (2 * 11).factorial ∧ 2 ^ 11 < d ^ 2 := wit1_of_check ps_78 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_0)))))
private theorem w_12 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 12 ∧ Squarefree d ∧ d.Coprime (2 * 12).factorial ∧ 2 ^ 12 < d ^ 2 := wit1_of_check ps_28 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_0))))
private theorem w_13 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 13 ∧ Squarefree d ∧ d.Coprime (2 * 13).factorial ∧ 2 ^ 13 < d ^ 2 := wit1_of_check ps_167 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_0)))))
private theorem w_14 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 14 ∧ Squarefree d ∧ d.Coprime (2 * 14).factorial ∧ 2 ^ 14 < d ^ 2 := wit1_of_check ps_81 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_0)))))
private theorem w_15 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 15 ∧ Squarefree d ∧ d.Coprime (2 * 15).factorial ∧ 2 ^ 15 < d ^ 2 := wit1_of_check ps_381 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_0))))
private theorem w_16 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 16 ∧ Squarefree d ∧ d.Coprime (2 * 16).factorial ∧ 2 ^ 16 < d ^ 2 := wit1_of_check ps_257 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_17 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 17 ∧ Squarefree d ∧ d.Coprime (2 * 17).factorial ∧ 2 ^ 17 < d ^ 2 := wit1_of_check ps_288 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_18 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 18 ∧ Squarefree d ∧ d.Coprime (2 * 18).factorial ∧ 2 ^ 18 < d ^ 2 := wit1_of_check ps_382 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_0))))
private theorem w_19 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 19 ∧ Squarefree d ∧ d.Coprime (2 * 19).factorial ∧ 2 ^ 19 < d ^ 2 := wit1_of_check pl_114 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_20 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 20 ∧ Squarefree d ∧ d.Coprime (2 * 20).factorial ∧ 2 ^ 20 < d ^ 2 := wit1_of_check pl_113 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_21 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 21 ∧ Squarefree d ∧ d.Coprime (2 * 21).factorial ∧ 2 ^ 21 < d ^ 2 := wit1_of_check pl_120 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_0))))
private theorem w_22 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 22 ∧ Squarefree d ∧ d.Coprime (2 * 22).factorial ∧ 2 ^ 22 < d ^ 2 := wit1_of_check pl_11 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_23 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 23 ∧ Squarefree d ∧ d.Coprime (2 * 23).factorial ∧ 2 ^ 23 < d ^ 2 := wit1_of_check ps_373 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_24 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 24 ∧ Squarefree d ∧ d.Coprime (2 * 24).factorial ∧ 2 ^ 24 < d ^ 2 := wit1_of_check ps_216 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_25 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 25 ∧ Squarefree d ∧ d.Coprime (2 * 25).factorial ∧ 2 ^ 25 < d ^ 2 := wit1_of_check pl_188 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_26 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 26 ∧ Squarefree d ∧ d.Coprime (2 * 26).factorial ∧ 2 ^ 26 < d ^ 2 := wit1_of_check ps_378 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_27 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 27 ∧ Squarefree d ∧ d.Coprime (2 * 27).factorial ∧ 2 ^ 27 < d ^ 2 := wit1_of_check pl_163 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_0)))))
private theorem w_28 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 28 ∧ Squarefree d ∧ d.Coprime (2 * 28).factorial ∧ 2 ^ 28 < d ^ 2 := wit1_of_check pl_176 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_1))))
private theorem w_29 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 29 ∧ Squarefree d ∧ d.Coprime (2 * 29).factorial ∧ 2 ^ 29 < d ^ 2 := wit1_of_check pl_267 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_1)))))
private theorem w_30 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 30 ∧ Squarefree d ∧ d.Coprime (2 * 30).factorial ∧ 2 ^ 30 < d ^ 2 := wit1_of_check ps_325 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_1)))))
private theorem w_31 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 31 ∧ Squarefree d ∧ d.Coprime (2 * 31).factorial ∧ 2 ^ 31 < d ^ 2 := wit1_of_check pl_237 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_1))))
private theorem w_32 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 32 ∧ Squarefree d ∧ d.Coprime (2 * 32).factorial ∧ 2 ^ 32 < d ^ 2 := wit1_of_check pl_235 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_1)))))
private theorem w_33 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 33 ∧ Squarefree d ∧ d.Coprime (2 * 33).factorial ∧ 2 ^ 33 < d ^ 2 := wit1_of_check pl_105 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_1)))))
private theorem w_34 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 34 ∧ Squarefree d ∧ d.Coprime (2 * 34).factorial ∧ 2 ^ 34 < d ^ 2 := wit1_of_check pl_260 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_1))))
private theorem w_35 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 35 ∧ Squarefree d ∧ d.Coprime (2 * 35).factorial ∧ 2 ^ 35 < d ^ 2 := wit1_of_check pl_238 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_1)))))
private theorem w_36 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 36 ∧ Squarefree d ∧ d.Coprime (2 * 36).factorial ∧ 2 ^ 36 < d ^ 2 := wit2_of_check ps_113 ps_232 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_1)))))
private theorem w_37 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 37 ∧ Squarefree d ∧ d.Coprime (2 * 37).factorial ∧ 2 ^ 37 < d ^ 2 := wit1_of_check pl_275 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_1))))
private theorem w_38 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 38 ∧ Squarefree d ∧ d.Coprime (2 * 38).factorial ∧ 2 ^ 38 < d ^ 2 := wit1_of_check pl_310 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_1)))))
private theorem w_39 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 39 ∧ Squarefree d ∧ d.Coprime (2 * 39).factorial ∧ 2 ^ 39 < d ^ 2 := wit1_of_check pl_54 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_1)))))
private theorem w_40 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 40 ∧ Squarefree d ∧ d.Coprime (2 * 40).factorial ∧ 2 ^ 40 < d ^ 2 := wit2_of_check ps_237 ps_369 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_1))))
private theorem w_41 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 41 ∧ Squarefree d ∧ d.Coprime (2 * 41).factorial ∧ 2 ^ 41 < d ^ 2 := wit1_of_check pl_333 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_42 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 42 ∧ Squarefree d ∧ d.Coprime (2 * 42).factorial ∧ 2 ^ 42 < d ^ 2 := wit1_of_check pl_306 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_43 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 43 ∧ Squarefree d ∧ d.Coprime (2 * 43).factorial ∧ 2 ^ 43 < d ^ 2 := wit1_of_check pl_297 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_1))))
private theorem w_44 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 44 ∧ Squarefree d ∧ d.Coprime (2 * 44).factorial ∧ 2 ^ 44 < d ^ 2 := wit1_of_check pl_280 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_45 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 45 ∧ Squarefree d ∧ d.Coprime (2 * 45).factorial ∧ 2 ^ 45 < d ^ 2 := wit2_of_check ps_201 ps_231 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_46 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 46 ∧ Squarefree d ∧ d.Coprime (2 * 46).factorial ∧ 2 ^ 46 < d ^ 2 := wit1_of_check pl_75 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_1))))
private theorem w_47 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 47 ∧ Squarefree d ∧ d.Coprime (2 * 47).factorial ∧ 2 ^ 47 < d ^ 2 := wit1_of_check pl_332 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_48 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 48 ∧ Squarefree d ∧ d.Coprime (2 * 48).factorial ∧ 2 ^ 48 < d ^ 2 := wit2_of_check ps_69 pl_60 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_49 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 49 ∧ Squarefree d ∧ d.Coprime (2 * 49).factorial ∧ 2 ^ 49 < d ^ 2 := wit1_of_check pl_281 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_50 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 50 ∧ Squarefree d ∧ d.Coprime (2 * 50).factorial ∧ 2 ^ 50 < d ^ 2 := wit1_of_check pl_351 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_51 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 51 ∧ Squarefree d ∧ d.Coprime (2 * 51).factorial ∧ 2 ^ 51 < d ^ 2 := wit1_of_check pl_343 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_52 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 52 ∧ Squarefree d ∧ d.Coprime (2 * 52).factorial ∧ 2 ^ 52 < d ^ 2 := wit1_of_check pl_257 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_1)))))
private theorem w_53 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 53 ∧ Squarefree d ∧ d.Coprime (2 * 53).factorial ∧ 2 ^ 53 < d ^ 2 := wit1_of_check pl_271 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_2))))
private theorem w_54 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 54 ∧ Squarefree d ∧ d.Coprime (2 * 54).factorial ∧ 2 ^ 54 < d ^ 2 := wit1_of_check pl_241 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_2)))))
private theorem w_55 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 55 ∧ Squarefree d ∧ d.Coprime (2 * 55).factorial ∧ 2 ^ 55 < d ^ 2 := wit3_of_check ps_66 ps_147 ps_241 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_2)))))
private theorem w_56 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 56 ∧ Squarefree d ∧ d.Coprime (2 * 56).factorial ∧ 2 ^ 56 < d ^ 2 := wit2_of_check ps_248 ps_384 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_2))))
private theorem w_57 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 57 ∧ Squarefree d ∧ d.Coprime (2 * 57).factorial ∧ 2 ^ 57 < d ^ 2 := wit1_of_check pl_363 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_2)))))
private theorem w_58 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 58 ∧ Squarefree d ∧ d.Coprime (2 * 58).factorial ∧ 2 ^ 58 < d ^ 2 := wit1_of_check pl_334 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_2)))))
private theorem w_59 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 59 ∧ Squarefree d ∧ d.Coprime (2 * 59).factorial ∧ 2 ^ 59 < d ^ 2 := wit1_of_check pl_321 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_2))))
private theorem w_60 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 60 ∧ Squarefree d ∧ d.Coprime (2 * 60).factorial ∧ 2 ^ 60 < d ^ 2 := wit2_of_check ps_162 pl_82 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_2)))))
private theorem w_61 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 61 ∧ Squarefree d ∧ d.Coprime (2 * 61).factorial ∧ 2 ^ 61 < d ^ 2 := wit2_of_check pl_6 pl_91 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_2)))))
private theorem w_62 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 62 ∧ Squarefree d ∧ d.Coprime (2 * 62).factorial ∧ 2 ^ 62 < d ^ 2 := wit1_of_check pl_348 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_2))))
private theorem w_63 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 63 ∧ Squarefree d ∧ d.Coprime (2 * 63).factorial ∧ 2 ^ 63 < d ^ 2 := wit3_of_check ps_67 ps_146 pl_13 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_2)))))
private theorem w_64 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 64 ∧ Squarefree d ∧ d.Coprime (2 * 64).factorial ∧ 2 ^ 64 < d ^ 2 := wit1_of_check pl_341 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_2)))))
private theorem w_65 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 65 ∧ Squarefree d ∧ d.Coprime (2 * 65).factorial ∧ 2 ^ 65 < d ^ 2 := wit1_of_check pl_366 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_2))))
private theorem w_66 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 66 ∧ Squarefree d ∧ d.Coprime (2 * 66).factorial ∧ 2 ^ 66 < d ^ 2 := wit1_of_check pl_365 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_67 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 67 ∧ Squarefree d ∧ d.Coprime (2 * 67).factorial ∧ 2 ^ 67 < d ^ 2 := wit2_of_check pl_168 pl_214 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_68 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 68 ∧ Squarefree d ∧ d.Coprime (2 * 68).factorial ∧ 2 ^ 68 < d ^ 2 := wit2_of_check ps_336 ps_405 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_2))))
private theorem w_69 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 69 ∧ Squarefree d ∧ d.Coprime (2 * 69).factorial ∧ 2 ^ 69 < d ^ 2 := wit1_of_check pl_264 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_70 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 70 ∧ Squarefree d ∧ d.Coprime (2 * 70).factorial ∧ 2 ^ 70 < d ^ 2 := wit2_of_check ps_446 pl_96 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_71 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 71 ∧ Squarefree d ∧ d.Coprime (2 * 71).factorial ∧ 2 ^ 71 < d ^ 2 := wit1_of_check pl_327 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_2))))
private theorem w_72 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 72 ∧ Squarefree d ∧ d.Coprime (2 * 72).factorial ∧ 2 ^ 72 < d ^ 2 := wit1_of_check pl_373 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_73 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 73 ∧ Squarefree d ∧ d.Coprime (2 * 73).factorial ∧ 2 ^ 73 < d ^ 2 := wit1_of_check pl_263 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_74 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 74 ∧ Squarefree d ∧ d.Coprime (2 * 74).factorial ∧ 2 ^ 74 < d ^ 2 := wit2_of_check pl_77 pl_145 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_75 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 75 ∧ Squarefree d ∧ d.Coprime (2 * 75).factorial ∧ 2 ^ 75 < d ^ 2 := wit2_of_check ps_424 ps_427 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_76 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 76 ∧ Squarefree d ∧ d.Coprime (2 * 76).factorial ∧ 2 ^ 76 < d ^ 2 := wit1_of_check pl_391 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_77 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 77 ∧ Squarefree d ∧ d.Coprime (2 * 77).factorial ∧ 2 ^ 77 < d ^ 2 := wit1_of_check pl_352 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_2)))))
private theorem w_78 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 78 ∧ Squarefree d ∧ d.Coprime (2 * 78).factorial ∧ 2 ^ 78 < d ^ 2 := wit1_of_check pl_299 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_3))))
private theorem w_79 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 79 ∧ Squarefree d ∧ d.Coprime (2 * 79).factorial ∧ 2 ^ 79 < d ^ 2 := wit2_of_check pl_1 pl_126 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_3)))))
private theorem w_80 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 80 ∧ Squarefree d ∧ d.Coprime (2 * 80).factorial ∧ 2 ^ 80 < d ^ 2 := wit1_of_check pl_360 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_3)))))
private theorem w_81 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 81 ∧ Squarefree d ∧ d.Coprime (2 * 81).factorial ∧ 2 ^ 81 < d ^ 2 := wit1_of_check pl_278 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_3))))
private theorem w_82 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 82 ∧ Squarefree d ∧ d.Coprime (2 * 82).factorial ∧ 2 ^ 82 < d ^ 2 := wit3_of_check ps_168 ps_239 pl_84 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_3)))))
private theorem w_83 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 83 ∧ Squarefree d ∧ d.Coprime (2 * 83).factorial ∧ 2 ^ 83 < d ^ 2 := wit2_of_check pl_138 pl_177 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_3)))))
private theorem w_84 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 84 ∧ Squarefree d ∧ d.Coprime (2 * 84).factorial ∧ 2 ^ 84 < d ^ 2 := wit2_of_check ps_228 pl_262 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_3))))
private theorem w_85 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 85 ∧ Squarefree d ∧ d.Coprime (2 * 85).factorial ∧ 2 ^ 85 < d ^ 2 := wit1_of_check pl_396 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_3)))))
private theorem w_86 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 86 ∧ Squarefree d ∧ d.Coprime (2 * 86).factorial ∧ 2 ^ 86 < d ^ 2 := wit2_of_check pl_167 pl_218 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_3)))))
private theorem w_87 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 87 ∧ Squarefree d ∧ d.Coprime (2 * 87).factorial ∧ 2 ^ 87 < d ^ 2 := wit1_of_check pl_386 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_3))))
private theorem w_88 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 88 ∧ Squarefree d ∧ d.Coprime (2 * 88).factorial ∧ 2 ^ 88 < d ^ 2 := wit1_of_check pl_400 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_3)))))
private theorem w_89 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 89 ∧ Squarefree d ∧ d.Coprime (2 * 89).factorial ∧ 2 ^ 89 < d ^ 2 := wit2_of_check pl_124 pl_227 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_3)))))
private theorem w_90 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 90 ∧ Squarefree d ∧ d.Coprime (2 * 90).factorial ∧ 2 ^ 90 < d ^ 2 := wit1_of_check pl_367 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_3))))
private theorem w_91 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 91 ∧ Squarefree d ∧ d.Coprime (2 * 91).factorial ∧ 2 ^ 91 < d ^ 2 := wit2_of_check pl_130 pl_223 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_92 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 92 ∧ Squarefree d ∧ d.Coprime (2 * 92).factorial ∧ 2 ^ 92 < d ^ 2 := wit1_of_check pl_322 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_93 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 93 ∧ Squarefree d ∧ d.Coprime (2 * 93).factorial ∧ 2 ^ 93 < d ^ 2 := wit3_of_check ps_203 ps_287 pl_46 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_3))))
private theorem w_94 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 94 ∧ Squarefree d ∧ d.Coprime (2 * 94).factorial ∧ 2 ^ 94 < d ^ 2 := wit2_of_check pl_71 pl_248 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_95 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 95 ∧ Squarefree d ∧ d.Coprime (2 * 95).factorial ∧ 2 ^ 95 < d ^ 2 := wit1_of_check pl_403 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_96 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 96 ∧ Squarefree d ∧ d.Coprime (2 * 96).factorial ∧ 2 ^ 96 < d ^ 2 := wit1_of_check pl_407 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_3))))
private theorem w_97 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 97 ∧ Squarefree d ∧ d.Coprime (2 * 97).factorial ∧ 2 ^ 97 < d ^ 2 := wit1_of_check pl_382 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_98 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 98 ∧ Squarefree d ∧ d.Coprime (2 * 98).factorial ∧ 2 ^ 98 < d ^ 2 := wit1_of_check pl_402 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_99 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 99 ∧ Squarefree d ∧ d.Coprime (2 * 99).factorial ∧ 2 ^ 99 < d ^ 2 := wit1_of_check pl_317 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_100 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 100 ∧ Squarefree d ∧ d.Coprime (2 * 100).factorial ∧ 2 ^ 100 < d ^ 2 := wit2_of_check ps_430 pl_276 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_101 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 101 ∧ Squarefree d ∧ d.Coprime (2 * 101).factorial ∧ 2 ^ 101 < d ^ 2 := wit4_of_check ps_154 ps_196 ps_200 pl_73 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_102 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 102 ∧ Squarefree d ∧ d.Coprime (2 * 102).factorial ∧ 2 ^ 102 < d ^ 2 := wit2_of_check ps_313 pl_303 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_3)))))
private theorem w_103 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 103 ∧ Squarefree d ∧ d.Coprime (2 * 103).factorial ∧ 2 ^ 103 < d ^ 2 := wit3_of_check ps_253 pl_41 pl_123 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_4))))
private theorem w_104 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 104 ∧ Squarefree d ∧ d.Coprime (2 * 104).factorial ∧ 2 ^ 104 < d ^ 2 := wit2_of_check pl_132 pl_190 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_4)))))
private theorem w_105 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 105 ∧ Squarefree d ∧ d.Coprime (2 * 105).factorial ∧ 2 ^ 105 < d ^ 2 := wit1_of_check pl_421 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_4)))))
private theorem w_106 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 106 ∧ Squarefree d ∧ d.Coprime (2 * 106).factorial ∧ 2 ^ 106 < d ^ 2 := wit1_of_check pl_393 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_4))))
private theorem w_107 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 107 ∧ Squarefree d ∧ d.Coprime (2 * 107).factorial ∧ 2 ^ 107 < d ^ 2 := wit1_of_check pl_415 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_4)))))
private theorem w_108 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 108 ∧ Squarefree d ∧ d.Coprime (2 * 108).factorial ∧ 2 ^ 108 < d ^ 2 := wit1_of_check pl_426 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_4)))))
private theorem w_109 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 109 ∧ Squarefree d ∧ d.Coprime (2 * 109).factorial ∧ 2 ^ 109 < d ^ 2 := wit1_of_check pl_347 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_4))))
private theorem w_110 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 110 ∧ Squarefree d ∧ d.Coprime (2 * 110).factorial ∧ 2 ^ 110 < d ^ 2 := wit1_of_check pl_336 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_4)))))
private theorem w_111 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 111 ∧ Squarefree d ∧ d.Coprime (2 * 111).factorial ∧ 2 ^ 111 < d ^ 2 := wit2_of_check ps_412 pl_294 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_4)))))
private theorem w_112 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 112 ∧ Squarefree d ∧ d.Coprime (2 * 112).factorial ∧ 2 ^ 112 < d ^ 2 := wit2_of_check pl_134 pl_289 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_4))))
private theorem w_113 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 113 ∧ Squarefree d ∧ d.Coprime (2 * 113).factorial ∧ 2 ^ 113 < d ^ 2 := wit2_of_check pl_153 pl_172 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_4)))))
private theorem w_114 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 114 ∧ Squarefree d ∧ d.Coprime (2 * 114).factorial ∧ 2 ^ 114 < d ^ 2 := wit1_of_check pl_418 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_4)))))
private theorem w_115 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 115 ∧ Squarefree d ∧ d.Coprime (2 * 115).factorial ∧ 2 ^ 115 < d ^ 2 := wit1_of_check pl_331 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_4))))
private theorem w_116 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 116 ∧ Squarefree d ∧ d.Coprime (2 * 116).factorial ∧ 2 ^ 116 < d ^ 2 := wit1_of_check pl_397 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_117 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 117 ∧ Squarefree d ∧ d.Coprime (2 * 117).factorial ∧ 2 ^ 117 < d ^ 2 := wit2_of_check pl_183 pl_277 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_118 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 118 ∧ Squarefree d ∧ d.Coprime (2 * 118).factorial ∧ 2 ^ 118 < d ^ 2 := wit1_of_check pl_340 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_4))))
private theorem w_119 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 119 ∧ Squarefree d ∧ d.Coprime (2 * 119).factorial ∧ 2 ^ 119 < d ^ 2 := wit2_of_check pl_76 pl_309 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_120 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 120 ∧ Squarefree d ∧ d.Coprime (2 * 120).factorial ∧ 2 ^ 120 < d ^ 2 := wit3_of_check pl_45 pl_48 pl_146 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_121 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 121 ∧ Squarefree d ∧ d.Coprime (2 * 121).factorial ∧ 2 ^ 121 < d ^ 2 := wit1_of_check pl_423 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_4))))
private theorem w_122 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 122 ∧ Squarefree d ∧ d.Coprime (2 * 122).factorial ∧ 2 ^ 122 < d ^ 2 := wit2_of_check pl_140 pl_283 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_123 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 123 ∧ Squarefree d ∧ d.Coprime (2 * 123).factorial ∧ 2 ^ 123 < d ^ 2 := wit1_of_check pl_404 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_124 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 124 ∧ Squarefree d ∧ d.Coprime (2 * 124).factorial ∧ 2 ^ 124 < d ^ 2 := wit1_of_check pl_401 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_125 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 125 ∧ Squarefree d ∧ d.Coprime (2 * 125).factorial ∧ 2 ^ 125 < d ^ 2 := wit1_of_check pl_429 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_126 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 126 ∧ Squarefree d ∧ d.Coprime (2 * 126).factorial ∧ 2 ^ 126 < d ^ 2 := wit1_of_check pl_411 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_127 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 127 ∧ Squarefree d ∧ d.Coprime (2 * 127).factorial ∧ 2 ^ 127 < d ^ 2 := wit1_of_check pl_410 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_4)))))
private theorem w_128 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 128 ∧ Squarefree d ∧ d.Coprime (2 * 128).factorial ∧ 2 ^ 128 < d ^ 2 := wit1_of_check pl_358 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_5))))
private theorem w_129 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 129 ∧ Squarefree d ∧ d.Coprime (2 * 129).factorial ∧ 2 ^ 129 < d ^ 2 := wit1_of_check pl_346 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_5)))))
private theorem w_130 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 130 ∧ Squarefree d ∧ d.Coprime (2 * 130).factorial ∧ 2 ^ 130 < d ^ 2 := wit1_of_check pl_434 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_5)))))
private theorem w_131 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 131 ∧ Squarefree d ∧ d.Coprime (2 * 131).factorial ∧ 2 ^ 131 < d ^ 2 := wit1_of_check pl_425 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_5))))
private theorem w_132 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 132 ∧ Squarefree d ∧ d.Coprime (2 * 132).factorial ∧ 2 ^ 132 < d ^ 2 := wit1_of_check pl_433 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_5)))))
private theorem w_133 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 133 ∧ Squarefree d ∧ d.Coprime (2 * 133).factorial ∧ 2 ^ 133 < d ^ 2 := wit1_of_check pl_414 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true wt_ok_5)))))
private theorem w_134 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 134 ∧ Squarefree d ∧ d.Coprime (2 * 134).factorial ∧ 2 ^ 134 < d ^ 2 := wit1_of_check pl_416 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_5))))
private theorem w_135 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 135 ∧ Squarefree d ∧ d.Coprime (2 * 135).factorial ∧ 2 ^ 135 < d ^ 2 := wit1_of_check pl_355 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_5)))))
private theorem w_136 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 136 ∧ Squarefree d ∧ d.Coprime (2 * 136).factorial ∧ 2 ^ 136 < d ^ 2 := wit1_of_check pl_353 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_5)))))
private theorem w_137 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 137 ∧ Squarefree d ∧ d.Coprime (2 * 137).factorial ∧ 2 ^ 137 < d ^ 2 := wit2_of_check pl_108 pl_313 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_5))))
private theorem w_138 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 138 ∧ Squarefree d ∧ d.Coprime (2 * 138).factorial ∧ 2 ^ 138 < d ^ 2 := wit1_of_check pl_435 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_5)))))
private theorem w_139 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 139 ∧ Squarefree d ∧ d.Coprime (2 * 139).factorial ∧ 2 ^ 139 < d ^ 2 := wit2_of_check pl_312 pl_342 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true wt_ok_5)))))
private theorem w_140 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 140 ∧ Squarefree d ∧ d.Coprime (2 * 140).factorial ∧ 2 ^ 140 < d ^ 2 := wit2_of_check ps_410 pl_325 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_5))))
private theorem w_141 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 141 ∧ Squarefree d ∧ d.Coprime (2 * 141).factorial ∧ 2 ^ 141 < d ^ 2 := wit2_of_check pl_222 pl_314 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_5)))))
private theorem w_142 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 142 ∧ Squarefree d ∧ d.Coprime (2 * 142).factorial ∧ 2 ^ 142 < d ^ 2 := wit2_of_check ps_223 pl_337 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_5)))))
private theorem w_143 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 143 ∧ Squarefree d ∧ d.Coprime (2 * 143).factorial ∧ 2 ^ 143 < d ^ 2 := wit1_of_check pl_430 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_5))))
private theorem w_144 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 144 ∧ Squarefree d ∧ d.Coprime (2 * 144).factorial ∧ 2 ^ 144 < d ^ 2 := wit1_of_check pl_417 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_5)))))
private theorem w_145 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 145 ∧ Squarefree d ∧ d.Coprime (2 * 145).factorial ∧ 2 ^ 145 < d ^ 2 := wit2_of_check pl_198 pl_345 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true wt_ok_5)))))
private theorem w_146 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 146 ∧ Squarefree d ∧ d.Coprime (2 * 146).factorial ∧ 2 ^ 146 < d ^ 2 := wit1_of_check pl_432 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_5))))
private theorem w_147 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 147 ∧ Squarefree d ∧ d.Coprime (2 * 147).factorial ∧ 2 ^ 147 < d ^ 2 := wit3_of_check pl_19 pl_107 pl_189 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_5)))))
private theorem w_148 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 148 ∧ Squarefree d ∧ d.Coprime (2 * 148).factorial ∧ 2 ^ 148 < d ^ 2 := wit1_of_check pl_428 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_5)))))
private theorem w_149 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 149 ∧ Squarefree d ∧ d.Coprime (2 * 149).factorial ∧ 2 ^ 149 < d ^ 2 := wit2_of_check ps_380 pl_349 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_5)))))
private theorem w_150 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 150 ∧ Squarefree d ∧ d.Coprime (2 * 150).factorial ∧ 2 ^ 150 < d ^ 2 := wit1_of_check pl_424 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_5)))))
private theorem w_151 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 151 ∧ Squarefree d ∧ d.Coprime (2 * 151).factorial ∧ 2 ^ 151 < d ^ 2 := wit1_of_check pl_436 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_5)))))
private theorem w_152 : ∃ d : ℕ, d ∣ OMA.S_oeis_a242170.centralTrinomial 152 ∧ Squarefree d ∧ d.Coprime (2 * 152).factorial ∧ 2 ^ 152 < d ^ 2 := wit1_of_check pl_420 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true wt_ok_5)))))

theorem band_proved : OMA.R_oeis_a242170_R2_H1_R1_H1_R1.H1 := by
  intro n hlo hhi
  by_cases h_3_77 : n ≤ 77
  · by_cases h_3_40 : n ≤ 40
    · by_cases h_3_21 : n ≤ 21
      · by_cases h_3_12 : n ≤ 12
        · by_cases h_3_7 : n ≤ 7
          · by_cases h_3_5 : n ≤ 5
            · by_cases h_3_4 : n ≤ 4
              · by_cases h_3_3 : n ≤ 3
                · exact (show n = 3 by omega) ▸ w_3
                · exact (show n = 4 by omega) ▸ w_4
              · exact (show n = 5 by omega) ▸ w_5
            · by_cases h_6_6 : n ≤ 6
              · exact (show n = 6 by omega) ▸ w_6
              · exact (show n = 7 by omega) ▸ w_7
          · by_cases h_8_10 : n ≤ 10
            · by_cases h_8_9 : n ≤ 9
              · by_cases h_8_8 : n ≤ 8
                · exact (show n = 8 by omega) ▸ w_8
                · exact (show n = 9 by omega) ▸ w_9
              · exact (show n = 10 by omega) ▸ w_10
            · by_cases h_11_11 : n ≤ 11
              · exact (show n = 11 by omega) ▸ w_11
              · exact (show n = 12 by omega) ▸ w_12
        · by_cases h_13_17 : n ≤ 17
          · by_cases h_13_15 : n ≤ 15
            · by_cases h_13_14 : n ≤ 14
              · by_cases h_13_13 : n ≤ 13
                · exact (show n = 13 by omega) ▸ w_13
                · exact (show n = 14 by omega) ▸ w_14
              · exact (show n = 15 by omega) ▸ w_15
            · by_cases h_16_16 : n ≤ 16
              · exact (show n = 16 by omega) ▸ w_16
              · exact (show n = 17 by omega) ▸ w_17
          · by_cases h_18_19 : n ≤ 19
            · by_cases h_18_18 : n ≤ 18
              · exact (show n = 18 by omega) ▸ w_18
              · exact (show n = 19 by omega) ▸ w_19
            · by_cases h_20_20 : n ≤ 20
              · exact (show n = 20 by omega) ▸ w_20
              · exact (show n = 21 by omega) ▸ w_21
      · by_cases h_22_31 : n ≤ 31
        · by_cases h_22_26 : n ≤ 26
          · by_cases h_22_24 : n ≤ 24
            · by_cases h_22_23 : n ≤ 23
              · by_cases h_22_22 : n ≤ 22
                · exact (show n = 22 by omega) ▸ w_22
                · exact (show n = 23 by omega) ▸ w_23
              · exact (show n = 24 by omega) ▸ w_24
            · by_cases h_25_25 : n ≤ 25
              · exact (show n = 25 by omega) ▸ w_25
              · exact (show n = 26 by omega) ▸ w_26
          · by_cases h_27_29 : n ≤ 29
            · by_cases h_27_28 : n ≤ 28
              · by_cases h_27_27 : n ≤ 27
                · exact (show n = 27 by omega) ▸ w_27
                · exact (show n = 28 by omega) ▸ w_28
              · exact (show n = 29 by omega) ▸ w_29
            · by_cases h_30_30 : n ≤ 30
              · exact (show n = 30 by omega) ▸ w_30
              · exact (show n = 31 by omega) ▸ w_31
        · by_cases h_32_36 : n ≤ 36
          · by_cases h_32_34 : n ≤ 34
            · by_cases h_32_33 : n ≤ 33
              · by_cases h_32_32 : n ≤ 32
                · exact (show n = 32 by omega) ▸ w_32
                · exact (show n = 33 by omega) ▸ w_33
              · exact (show n = 34 by omega) ▸ w_34
            · by_cases h_35_35 : n ≤ 35
              · exact (show n = 35 by omega) ▸ w_35
              · exact (show n = 36 by omega) ▸ w_36
          · by_cases h_37_38 : n ≤ 38
            · by_cases h_37_37 : n ≤ 37
              · exact (show n = 37 by omega) ▸ w_37
              · exact (show n = 38 by omega) ▸ w_38
            · by_cases h_39_39 : n ≤ 39
              · exact (show n = 39 by omega) ▸ w_39
              · exact (show n = 40 by omega) ▸ w_40
    · by_cases h_41_59 : n ≤ 59
      · by_cases h_41_50 : n ≤ 50
        · by_cases h_41_45 : n ≤ 45
          · by_cases h_41_43 : n ≤ 43
            · by_cases h_41_42 : n ≤ 42
              · by_cases h_41_41 : n ≤ 41
                · exact (show n = 41 by omega) ▸ w_41
                · exact (show n = 42 by omega) ▸ w_42
              · exact (show n = 43 by omega) ▸ w_43
            · by_cases h_44_44 : n ≤ 44
              · exact (show n = 44 by omega) ▸ w_44
              · exact (show n = 45 by omega) ▸ w_45
          · by_cases h_46_48 : n ≤ 48
            · by_cases h_46_47 : n ≤ 47
              · by_cases h_46_46 : n ≤ 46
                · exact (show n = 46 by omega) ▸ w_46
                · exact (show n = 47 by omega) ▸ w_47
              · exact (show n = 48 by omega) ▸ w_48
            · by_cases h_49_49 : n ≤ 49
              · exact (show n = 49 by omega) ▸ w_49
              · exact (show n = 50 by omega) ▸ w_50
        · by_cases h_51_55 : n ≤ 55
          · by_cases h_51_53 : n ≤ 53
            · by_cases h_51_52 : n ≤ 52
              · by_cases h_51_51 : n ≤ 51
                · exact (show n = 51 by omega) ▸ w_51
                · exact (show n = 52 by omega) ▸ w_52
              · exact (show n = 53 by omega) ▸ w_53
            · by_cases h_54_54 : n ≤ 54
              · exact (show n = 54 by omega) ▸ w_54
              · exact (show n = 55 by omega) ▸ w_55
          · by_cases h_56_57 : n ≤ 57
            · by_cases h_56_56 : n ≤ 56
              · exact (show n = 56 by omega) ▸ w_56
              · exact (show n = 57 by omega) ▸ w_57
            · by_cases h_58_58 : n ≤ 58
              · exact (show n = 58 by omega) ▸ w_58
              · exact (show n = 59 by omega) ▸ w_59
      · by_cases h_60_68 : n ≤ 68
        · by_cases h_60_64 : n ≤ 64
          · by_cases h_60_62 : n ≤ 62
            · by_cases h_60_61 : n ≤ 61
              · by_cases h_60_60 : n ≤ 60
                · exact (show n = 60 by omega) ▸ w_60
                · exact (show n = 61 by omega) ▸ w_61
              · exact (show n = 62 by omega) ▸ w_62
            · by_cases h_63_63 : n ≤ 63
              · exact (show n = 63 by omega) ▸ w_63
              · exact (show n = 64 by omega) ▸ w_64
          · by_cases h_65_66 : n ≤ 66
            · by_cases h_65_65 : n ≤ 65
              · exact (show n = 65 by omega) ▸ w_65
              · exact (show n = 66 by omega) ▸ w_66
            · by_cases h_67_67 : n ≤ 67
              · exact (show n = 67 by omega) ▸ w_67
              · exact (show n = 68 by omega) ▸ w_68
        · by_cases h_69_73 : n ≤ 73
          · by_cases h_69_71 : n ≤ 71
            · by_cases h_69_70 : n ≤ 70
              · by_cases h_69_69 : n ≤ 69
                · exact (show n = 69 by omega) ▸ w_69
                · exact (show n = 70 by omega) ▸ w_70
              · exact (show n = 71 by omega) ▸ w_71
            · by_cases h_72_72 : n ≤ 72
              · exact (show n = 72 by omega) ▸ w_72
              · exact (show n = 73 by omega) ▸ w_73
          · by_cases h_74_75 : n ≤ 75
            · by_cases h_74_74 : n ≤ 74
              · exact (show n = 74 by omega) ▸ w_74
              · exact (show n = 75 by omega) ▸ w_75
            · by_cases h_76_76 : n ≤ 76
              · exact (show n = 76 by omega) ▸ w_76
              · exact (show n = 77 by omega) ▸ w_77
  · by_cases h_78_115 : n ≤ 115
    · by_cases h_78_96 : n ≤ 96
      · by_cases h_78_87 : n ≤ 87
        · by_cases h_78_82 : n ≤ 82
          · by_cases h_78_80 : n ≤ 80
            · by_cases h_78_79 : n ≤ 79
              · by_cases h_78_78 : n ≤ 78
                · exact (show n = 78 by omega) ▸ w_78
                · exact (show n = 79 by omega) ▸ w_79
              · exact (show n = 80 by omega) ▸ w_80
            · by_cases h_81_81 : n ≤ 81
              · exact (show n = 81 by omega) ▸ w_81
              · exact (show n = 82 by omega) ▸ w_82
          · by_cases h_83_85 : n ≤ 85
            · by_cases h_83_84 : n ≤ 84
              · by_cases h_83_83 : n ≤ 83
                · exact (show n = 83 by omega) ▸ w_83
                · exact (show n = 84 by omega) ▸ w_84
              · exact (show n = 85 by omega) ▸ w_85
            · by_cases h_86_86 : n ≤ 86
              · exact (show n = 86 by omega) ▸ w_86
              · exact (show n = 87 by omega) ▸ w_87
        · by_cases h_88_92 : n ≤ 92
          · by_cases h_88_90 : n ≤ 90
            · by_cases h_88_89 : n ≤ 89
              · by_cases h_88_88 : n ≤ 88
                · exact (show n = 88 by omega) ▸ w_88
                · exact (show n = 89 by omega) ▸ w_89
              · exact (show n = 90 by omega) ▸ w_90
            · by_cases h_91_91 : n ≤ 91
              · exact (show n = 91 by omega) ▸ w_91
              · exact (show n = 92 by omega) ▸ w_92
          · by_cases h_93_94 : n ≤ 94
            · by_cases h_93_93 : n ≤ 93
              · exact (show n = 93 by omega) ▸ w_93
              · exact (show n = 94 by omega) ▸ w_94
            · by_cases h_95_95 : n ≤ 95
              · exact (show n = 95 by omega) ▸ w_95
              · exact (show n = 96 by omega) ▸ w_96
      · by_cases h_97_106 : n ≤ 106
        · by_cases h_97_101 : n ≤ 101
          · by_cases h_97_99 : n ≤ 99
            · by_cases h_97_98 : n ≤ 98
              · by_cases h_97_97 : n ≤ 97
                · exact (show n = 97 by omega) ▸ w_97
                · exact (show n = 98 by omega) ▸ w_98
              · exact (show n = 99 by omega) ▸ w_99
            · by_cases h_100_100 : n ≤ 100
              · exact (show n = 100 by omega) ▸ w_100
              · exact (show n = 101 by omega) ▸ w_101
          · by_cases h_102_104 : n ≤ 104
            · by_cases h_102_103 : n ≤ 103
              · by_cases h_102_102 : n ≤ 102
                · exact (show n = 102 by omega) ▸ w_102
                · exact (show n = 103 by omega) ▸ w_103
              · exact (show n = 104 by omega) ▸ w_104
            · by_cases h_105_105 : n ≤ 105
              · exact (show n = 105 by omega) ▸ w_105
              · exact (show n = 106 by omega) ▸ w_106
        · by_cases h_107_111 : n ≤ 111
          · by_cases h_107_109 : n ≤ 109
            · by_cases h_107_108 : n ≤ 108
              · by_cases h_107_107 : n ≤ 107
                · exact (show n = 107 by omega) ▸ w_107
                · exact (show n = 108 by omega) ▸ w_108
              · exact (show n = 109 by omega) ▸ w_109
            · by_cases h_110_110 : n ≤ 110
              · exact (show n = 110 by omega) ▸ w_110
              · exact (show n = 111 by omega) ▸ w_111
          · by_cases h_112_113 : n ≤ 113
            · by_cases h_112_112 : n ≤ 112
              · exact (show n = 112 by omega) ▸ w_112
              · exact (show n = 113 by omega) ▸ w_113
            · by_cases h_114_114 : n ≤ 114
              · exact (show n = 114 by omega) ▸ w_114
              · exact (show n = 115 by omega) ▸ w_115
    · by_cases h_116_134 : n ≤ 134
      · by_cases h_116_125 : n ≤ 125
        · by_cases h_116_120 : n ≤ 120
          · by_cases h_116_118 : n ≤ 118
            · by_cases h_116_117 : n ≤ 117
              · by_cases h_116_116 : n ≤ 116
                · exact (show n = 116 by omega) ▸ w_116
                · exact (show n = 117 by omega) ▸ w_117
              · exact (show n = 118 by omega) ▸ w_118
            · by_cases h_119_119 : n ≤ 119
              · exact (show n = 119 by omega) ▸ w_119
              · exact (show n = 120 by omega) ▸ w_120
          · by_cases h_121_123 : n ≤ 123
            · by_cases h_121_122 : n ≤ 122
              · by_cases h_121_121 : n ≤ 121
                · exact (show n = 121 by omega) ▸ w_121
                · exact (show n = 122 by omega) ▸ w_122
              · exact (show n = 123 by omega) ▸ w_123
            · by_cases h_124_124 : n ≤ 124
              · exact (show n = 124 by omega) ▸ w_124
              · exact (show n = 125 by omega) ▸ w_125
        · by_cases h_126_130 : n ≤ 130
          · by_cases h_126_128 : n ≤ 128
            · by_cases h_126_127 : n ≤ 127
              · by_cases h_126_126 : n ≤ 126
                · exact (show n = 126 by omega) ▸ w_126
                · exact (show n = 127 by omega) ▸ w_127
              · exact (show n = 128 by omega) ▸ w_128
            · by_cases h_129_129 : n ≤ 129
              · exact (show n = 129 by omega) ▸ w_129
              · exact (show n = 130 by omega) ▸ w_130
          · by_cases h_131_132 : n ≤ 132
            · by_cases h_131_131 : n ≤ 131
              · exact (show n = 131 by omega) ▸ w_131
              · exact (show n = 132 by omega) ▸ w_132
            · by_cases h_133_133 : n ≤ 133
              · exact (show n = 133 by omega) ▸ w_133
              · exact (show n = 134 by omega) ▸ w_134
      · by_cases h_135_143 : n ≤ 143
        · by_cases h_135_139 : n ≤ 139
          · by_cases h_135_137 : n ≤ 137
            · by_cases h_135_136 : n ≤ 136
              · by_cases h_135_135 : n ≤ 135
                · exact (show n = 135 by omega) ▸ w_135
                · exact (show n = 136 by omega) ▸ w_136
              · exact (show n = 137 by omega) ▸ w_137
            · by_cases h_138_138 : n ≤ 138
              · exact (show n = 138 by omega) ▸ w_138
              · exact (show n = 139 by omega) ▸ w_139
          · by_cases h_140_141 : n ≤ 141
            · by_cases h_140_140 : n ≤ 140
              · exact (show n = 140 by omega) ▸ w_140
              · exact (show n = 141 by omega) ▸ w_141
            · by_cases h_142_142 : n ≤ 142
              · exact (show n = 142 by omega) ▸ w_142
              · exact (show n = 143 by omega) ▸ w_143
        · by_cases h_144_148 : n ≤ 148
          · by_cases h_144_146 : n ≤ 146
            · by_cases h_144_145 : n ≤ 145
              · by_cases h_144_144 : n ≤ 144
                · exact (show n = 144 by omega) ▸ w_144
                · exact (show n = 145 by omega) ▸ w_145
              · exact (show n = 146 by omega) ▸ w_146
            · by_cases h_147_147 : n ≤ 147
              · exact (show n = 147 by omega) ▸ w_147
              · exact (show n = 148 by omega) ▸ w_148
          · by_cases h_149_150 : n ≤ 150
            · by_cases h_149_149 : n ≤ 149
              · exact (show n = 149 by omega) ▸ w_149
              · exact (show n = 150 by omega) ▸ w_150
            · by_cases h_151_151 : n ≤ 151
              · exact (show n = 151 by omega) ▸ w_151
              · exact (show n = 152 by omega) ▸ w_152

end OMA.O242170Band152

theorem OMA.solution : OMA.R_oeis_a242170_R2_H1_R1_H1_R1.H1 :=
  OMA.O242170Band152.band_proved
