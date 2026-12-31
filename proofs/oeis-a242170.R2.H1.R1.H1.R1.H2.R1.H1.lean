import OMAReductions.R_oeis_a242170_R2_H1_R1_H1_R1_H2_R1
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

/-! ## 1. Fast kernel modular exponentiation (fuel 1024: up to 2^256 - 1) -/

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

def powMod (b e m : ℕ) : ℕ := powModAux (b % m) m 1024 e 1

theorem powMod_eq (b e m : ℕ) (he : e < 2 ^ 1024) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_eq m 1024 (b % m) e 1 he, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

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
  qPowModAux D N 1024 (b.1 % N, b.2 % N) e (1 % N, 0)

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

private theorem toQA_qPowMod {p D N : ℕ} (hpN : p ∣ N) (b : ℕ × ℕ) (e : ℕ) (he : e < 2 ^ 1024) :
    toQA p D (qPowMod D N b e) = (toQA p D b) ^ e := by
  unfold qPowMod
  rw [toQA_qPowModAux hpN 1024 _ e _ he, toQA_mod hpN b]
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
    (hq : q.Prime) (hqe : q ^ e ∣ N - 1) (he_lt : N - 1 < 2 ^ 1024)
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
    have hlt2 : (N - 1) / q < 2 ^ 1024 := (Nat.div_le_self _ _).trans_lt he_lt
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
    (hq : q.Prime) (hqe : q ^ e ∣ N + 1) (he_lt : N + 1 < 2 ^ 1024)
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
    have hlt2 : (N + 1) / q < 2 ^ 1024 := (Nat.div_le_self _ _).trans_lt he_lt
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
    (hq : q.Prime) (hqe : q ^ e ∣ N - 1) (he_lt : N - 1 < 2 ^ 1024)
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
    have hlt2 : (N - 1) / q < 2 ^ 1024 := (Nat.div_le_self _ _).trans_lt he_lt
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
    (hlt : N - 1 < 2 ^ 1024) (bases : List ℕ)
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
  decide (2 < N) && decide (0 < F) && (N - 1 == F * R) && decide (N - 1 < 2 ^ 1024) &&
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

private abbrev P := Nat.Prime
private abbrev sm := @prime_of_checkSmall
private abbrev nm1 := @prime_of_checkNM1
lemma p0:P 809:=sm (p:=809) (fuel:=14) (by decide +kernel)
lemma p1:P 907:=sm (p:=907) (fuel:=15) (by decide +kernel)
lemma p2:P 154183:=sm (p:=154183) (fuel:=196) (by decide +kernel)
lemma p3:P 2:=Nat.prime_two
lemma p4:P 3:=sm (p:=3) (fuel:=1) (by decide +kernel)
lemma p5:P 11:=sm (p:=11) (fuel:=2) (by decide +kernel)
lemma p6:P 67:=sm (p:=67) (fuel:=4) (by decide +kernel)
lemma p7:P 7:=sm (p:=7) (fuel:=1) (by decide +kernel)
lemma p8:P 125407:=sm (p:=125407) (fuel:=177) (by decide +kernel)
lemma p9:P 3511397:=nm1 (N:=3511397) (F:=3511396) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,3511396,1755698,1755697,true),(7,1,3,1584008,2563007,1156184,true),(125407,1,2,1569284,46573,20814,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p8,trivial⟩⟩⟩
lemma p10:P 293:=sm (p:=293) (fuel:=9) (by decide +kernel)
lemma p11:P 947:=sm (p:=947) (fuel:=15) (by decide +kernel)
lemma p12:P 6104363:=nm1 (N:=6104363) (F:=6104362) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,6104362,3052181,3052180,true),(11,1,2,3646858,458811,274102,true),(293,1,2,1295532,334071,70900,true),(947,1,2,5026759,440389,362647,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p10,⟨p11,trivial⟩⟩⟩⟩
lemma p13:P 94784870992840843:=nm1 (N:=94784870992840843) (F:=94784870992840842) (R:=1) (t0:=0) (bases:=[2,11]) (ws:=[(2,1,2,94784870992840842,47392435496420421,47392435496420420,true),(3,1,11,61849905707189182,74168235757111115,48396947107649498,true),(11,1,2,83765902640232662,87693501106001240,77498921493296773,true),(67,1,2,93111427305371165,67702750481419601,66507446428877041,true),(3511397,1,2,3337289233635393,33853984137206800,1191968038710493,true),(6104363,1,2,25350500462833630,21306368508413077,5698452707443424,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p6,⟨p9,⟨p12,trivial⟩⟩⟩⟩⟩⟩
lemma p14:P 5:=sm (p:=5) (fuel:=1) (by decide +kernel)
lemma p15:P 83:=sm (p:=83) (fuel:=5) (by decide +kernel)
lemma p16:P 360233:=sm (p:=360233) (fuel:=300) (by decide +kernel)
lemma p17:P 317:=sm (p:=317) (fuel:=9) (by decide +kernel)
lemma p18:P 12787147:=nm1 (N:=12787147) (F:=12787146) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,12787146,6393573,6393572,true),(3,5,2,6294652,10688929,5261774,true),(83,1,2,9760826,6519868,4976817,true),(317,1,2,11569114,11465037,10372940,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p15,⟨p17,trivial⟩⟩⟩⟩
lemma p19:P 27638113951507:=nm1 (N:=27638113951507) (F:=27638113951506) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,27638113951506,13819056975753,13819056975752,true),(3,1,2,24957829685609,893428088632,806785372965,true),(360233,1,2,23108167325237,26067270953436,21794788890485,true),(12787147,1,2,14092319853642,612931285149,312525801644,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p16,⟨p18,trivial⟩⟩⟩⟩
lemma p20:P 344094518696262151:=nm1 (N:=344094518696262151) (F:=344094518696262150) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,344094518696262150,172047259348131075,172047259348131074,true),(3,1,2,92388597828991142,83901973622423669,22527489619511128,true),(5,2,2,23942297081122023,49888772390827340,3471289848264129,true),(83,1,2,137348044770416171,181900378497997928,72606972713076409,true),(27638113951507,1,2,30423096375026395,308388980800825975,27266193368751299,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p15,⟨p19,trivial⟩⟩⟩⟩⟩
lemma p21:P 17:=sm (p:=17) (fuel:=2) (by decide +kernel)
lemma p22:P 16127:=sm (p:=16127) (fuel:=63) (by decide +kernel)
lemma p23:P 277:=sm (p:=277) (fuel:=8) (by decide +kernel)
lemma p24:P 10559:=sm (p:=10559) (fuel:=51) (by decide +kernel)
lemma p25:P 25643:=sm (p:=25643) (fuel:=80) (by decide +kernel)
lemma p26:P 14621279599:=nm1 (N:=14621279599) (F:=14621279598) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,14621279598,7310639799,7310639798,true),(3,3,2,13067532406,10265435463,9174567086,true),(10559,1,2,6961383400,1668933261,794601062,true),(25643,1,2,6894455117,4504884014,2124213577,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p24,⟨p25,trivial⟩⟩⟩⟩
lemma p27:P 145803400161229:=nm1 (N:=145803400161229) (F:=145803400161228) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,2,2,145803400161228,72901700080614,72901700080613,true),(3,2,5,106244459849617,110388580211356,80438282407355,true),(277,1,2,35899455417374,82010703538861,20192530436088,true),(14621279599,1,2,61130269356170,141332997071005,59255985596436,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p23,⟨p26,trivial⟩⟩⟩⟩
lemma p28:P 1203902174412871722497:=nm1 (N:=1203902174412871722497) (F:=1203902174412871722496) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,9,3,1203902174412871722496,601951087206435861248,601951087206435861247,true),(16127,1,2,780647330386829872846,1077753180271481841027,698848428781318361062,true),(145803400161229,1,2,47711954939995876536,869775382066725908041,34470146095818559022,true)]) (by decide +kernel) ⟨p3,⟨p22,⟨p27,trivial⟩⟩⟩
lemma p29:P 613990108950564578473471:=nm1 (N:=613990108950564578473471) (F:=613990108950564578473470) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,613990108950564578473470,306995054475282289236735,306995054475282289236734,true),(3,1,2,113153723478166171202696,166945461824132802423591,30766783288203815383664,true),(5,1,2,257272987089080925650377,591761016666293966208314,247958594415837385535153,true),(17,1,2,335042727362804967584156,336745844305724883877738,183755803977234098344659,true),(1203902174412871722497,1,2,305877964791338622023289,548692713893408718642282,273348068926408690755665,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p21,⟨p28,trivial⟩⟩⟩⟩⟩
lemma p30:P 3457:=sm (p:=3457) (fuel:=29) (by decide +kernel)
lemma p31:P 563417:=sm (p:=563417) (fuel:=375) (by decide +kernel)
lemma p32:P 193:=sm (p:=193) (fuel:=7) (by decide +kernel)
lemma p33:P 9767:=sm (p:=9767) (fuel:=49) (by decide +kernel)
lemma p34:P 67861117:=nm1 (N:=67861117) (F:=67861116) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,2,2,67861116,33930558,33930557,true),(3,2,5,66449135,470660,460867,true),(193,1,2,59227550,48062514,41947805,true),(9767,1,2,38313651,65698300,37092547,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p32,⟨p33,trivial⟩⟩⟩⟩
lemma p35:P 15599515638369913:=nm1 (N:=15599515638369913) (F:=15599515638369912) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,3,5,15599515638369912,7799757819184956,7799757819184955,true),(3,1,3,8436943952456957,2387523895304318,1291284021683839,true),(17,1,2,8651846412960668,11571802620976454,6417985104071209,true),(563417,1,2,11394285189113136,7822730053156440,5713922101777823,true),(67861117,1,2,4081115726851815,418241706815765,109419602946693,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p31,⟨p34,trivial⟩⟩⟩⟩⟩
lemma p36:P 1871941876604389561:=nm1 (N:=1871941876604389561) (F:=1871941876604389560) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,3,7,1871941876604389560,935970938302194780,935970938302194779,true),(3,1,2,1082911452556841750,263010141349182603,152150394072206486,true),(5,1,2,332552939790243208,1329622442906114178,236209178140502645,true),(15599515638369913,1,2,639254858405324374,948139304973536389,323782840014680936,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p35,trivial⟩⟩⟩⟩
lemma p37:P 1423686674832702436722941:=nm1 (N:=1423686674832702436722941) (F:=1423686674832702436722940) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1423686674832702436722940,711843337416351218361470,711843337416351218361469,true),(5,1,2,25545089423517538050740,153425010472843521370893,2752891968166699787086,true),(11,1,2,531695205963069267984730,555836670343354663497210,207584785433750738868829,true),(3457,1,2,1305691575630943321324762,259871121509487734430454,238333012525088006584873,true),(1871941876604389561,1,2,779229618775971935254168,1225944470710775928191070,670998934976142208567429,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p5,⟨p30,⟨p36,trivial⟩⟩⟩⟩⟩
lemma p38:P 37:=sm (p:=37) (fuel:=3) (by decide +kernel)
lemma p39:P 15959:=sm (p:=15959) (fuel:=63) (by decide +kernel)
lemma p40:P 13:=sm (p:=13) (fuel:=2) (by decide +kernel)
lemma p41:P 61:=sm (p:=61) (fuel:=4) (by decide +kernel)
lemma p42:P 19:=sm (p:=19) (fuel:=2) (by decide +kernel)
lemma p43:P 8009:=sm (p:=8009) (fuel:=45) (by decide +kernel)
lemma p44:P 23:=sm (p:=23) (fuel:=2) (by decide +kernel)
lemma p45:P 479:=sm (p:=479) (fuel:=11) (by decide +kernel)
lemma p46:P 2379673:=nm1 (N:=2379673) (F:=2379672) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,2379672,1189836,1189835,true),(3,3,5,1930728,942872,764991,true),(23,1,2,2110969,2283248,2025431,true),(479,1,2,1064545,271732,121559,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p44,⟨p45,trivial⟩⟩⟩⟩
lemma p47:P 9518693:=nm1 (N:=9518693) (F:=9518692) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,9518692,4759346,4759345,true),(2379673,1,2,16,8249534,13,true)]) (by decide +kernel) ⟨p3,⟨p46,trivial⟩⟩
lemma p48:P 17381628390037:=nm1 (N:=17381628390037) (F:=17381628390036) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,17381628390036,8690814195018,8690814195017,true),(3,1,2,1633483728065,5249381553990,493324282307,true),(19,1,2,7850363081015,16507897715867,7455745104301,true),(8009,1,2,3126956707985,16648737293288,2995109525443,true),(9518693,1,2,6319448835597,3972269118112,1444200214723,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p42,⟨p43,⟨p47,trivial⟩⟩⟩⟩⟩
lemma p49:P 1874573858608710377:=nm1 (N:=1874573858608710377) (F:=1874573858608710376) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,1874573858608710376,937286929304355188,937286929304355187,true),(13,1,2,1768510605135950553,411337748610523671,388064288515346383,true),(17,1,2,48153664021901917,1126698603997985978,28942399778866111,true),(61,1,2,481474553032353469,1267440975435813974,325535627385609103,true),(17381628390037,1,2,1736933024869541663,1719312453757242790,1593071709224018427,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p21,⟨p41,⟨p48,trivial⟩⟩⟩⟩⟩
lemma p50:P 33207119872585413886262731:=nm1 (N:=33207119872585413886262731) (F:=33207119872585413886262730) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,33207119872585413886262730,16603559936292706943131365,16603559936292706943131364,true),(3,1,2,23218929060083458727084446,25467476852557594310567915,17807251596879101141593754,true),(5,1,2,24752817690181062271676810,9096360949119085227159603,6780490602062464140665246,true),(37,1,2,13237471148583798262166650,21763641142336238625985120,8675716918998701979509309,true),(15959,1,2,6127646001634645257893447,19404229311140290758771093,3580625137302917549948567,true),(1874573858608710377,1,2,31701968845976835122826416,18419561594324214850477346,17584673710347708126461719,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p38,⟨p39,⟨p49,trivial⟩⟩⟩⟩⟩⟩
lemma p51:P 53:=sm (p:=53) (fuel:=4) (by decide +kernel)
lemma p52:P 457:=sm (p:=457) (fuel:=11) (by decide +kernel)
lemma p53:P 20177:=sm (p:=20177) (fuel:=71) (by decide +kernel)
lemma p54:P 22480527383:=nm1 (N:=22480527383) (F:=22480527382) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,22480527382,11240263691,11240263690,true),(23,1,2,1433777974,14636150033,933474076,true),(53,1,2,6494347884,16662809195,4813680648,true),(457,1,2,2010965874,2452182283,219356726,true),(20177,1,2,20854945862,8474309228,7861526429,true)]) (by decide +kernel) ⟨p3,⟨p44,⟨p51,⟨p52,⟨p53,trivial⟩⟩⟩⟩⟩
lemma p55:P 41:=sm (p:=41) (fuel:=3) (by decide +kernel)
lemma p56:P 811:=sm (p:=811) (fuel:=14) (by decide +kernel)
lemma p57:P 83719:=sm (p:=83719) (fuel:=145) (by decide +kernel)
lemma p58:P 5023141:=nm1 (N:=5023141) (F:=5023140) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,5023140,2511570,2511569,true),(3,1,2,4611576,1811568,1663139,true),(5,1,2,4294108,109560,93659,true),(83719,1,2,3304401,4454517,2930339,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p57,trivial⟩⟩⟩⟩
lemma p59:P 90416539:=nm1 (N:=90416539) (F:=90416538) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,90416538,45208269,45208268,true),(3,2,2,21987864,52948404,12876209,true),(5023141,1,2,262144,20549574,59579,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p58,trivial⟩⟩⟩
lemma p60:P 1052254118401151:=nm1 (N:=1052254118401151) (F:=1052254118401150) (R:=1) (t0:=0) (bases:=[7,2,3]) (ws:=[(2,1,7,1052254118401150,526127059200575,526127059200574,true),(5,2,2,307571770190036,524815817901745,153402611890974,true),(7,1,3,237604480695143,907109405139538,204830045682645,true),(41,1,2,1030471599945911,494454369252187,484218760538319,true),(811,1,2,68089067937194,742393776875925,48038681365924,true),(90416539,1,2,583286684599470,702250130779588,389272081124621,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p55,⟨p56,⟨p59,trivial⟩⟩⟩⟩⟩⟩
lemma p61:P 141931365135549595405306999:=nm1 (N:=141931365135549595405306999) (F:=141931365135549595405306998) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,141931365135549595405306998,70965682567774797702653499,70965682567774797702653498,true),(3,1,2,132635511254857864795739411,3098617960230576869855862,2895672686204068685445581,true),(22480527383,1,2,7840542701201608421253319,78319770659712820625062407,4326524342377293501708575,true),(1052254118401151,1,2,140569372944906919373958337,18662010697502078717654815,18482927569488666987639161,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p54,⟨p60,trivial⟩⟩⟩⟩
lemma p62:P 257:=sm (p:=257) (fuel:=8) (by decide +kernel)
lemma p63:P 181399:=sm (p:=181399) (fuel:=213) (by decide +kernel)
lemma p64:P 25733987737:=nm1 (N:=25733987737) (F:=25733987736) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,3,5,25733987736,12866993868,12866993867,true),(3,1,3,8205375184,22998862675,7333270652,true),(23,1,2,7036466966,15825121471,4327076922,true),(257,1,2,4963411755,5819728504,1122473095,true),(181399,1,2,6284176178,16795590507,4101441674,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p44,⟨p62,⟨p63,trivial⟩⟩⟩⟩⟩
lemma p65:P 21799:=sm (p:=21799) (fuel:=74) (by decide +kernel)
lemma p66:P 71:=sm (p:=71) (fuel:=4) (by decide +kernel)
lemma p67:P 389:=sm (p:=389) (fuel:=10) (by decide +kernel)
lemma p68:P 8263:=sm (p:=8263) (fuel:=45) (by decide +kernel)
lemma p69:P 22821579701:=nm1 (N:=22821579701) (F:=22821579700) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,22821579700,11410789850,11410789849,true),(5,2,3,14044888957,4972312484,3060067603,true),(71,1,2,20791913974,16050371606,14622911737,true),(389,1,2,19719056120,11919499555,10299080244,true),(8263,1,2,20655546951,1370205060,1240156699,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p66,⟨p67,⟨p68,trivial⟩⟩⟩⟩⟩
lemma p70:P 994975231804199:=nm1 (N:=994975231804199) (F:=994975231804198) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,994975231804198,497487615902099,497487615902098,true),(21799,1,2,612611157392160,490320031905735,301892461879336,true),(22821579701,1,2,649077561356503,265714929742885,173340594921931,true)]) (by decide +kernel) ⟨p3,⟨p65,⟨p69,trivial⟩⟩⟩
lemma p71:P 153628082483207936706645979:=nm1 (N:=153628082483207936706645979) (F:=153628082483207936706645978) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,153628082483207936706645978,76814041241603968353322989,76814041241603968353322988,true),(3,1,2,95343266130671406004835710,121846993772984134705034075,75619575319438727341537706,true),(25733987737,1,2,61162519105772553080598049,25735811595632713865709830,10245959221631887989327341,true),(994975231804199,1,2,153326887055600850820463762,40355871413188546291991766,40276751738254892933526575,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p64,⟨p70,trivial⟩⟩⟩⟩
lemma p72:P 13711:=sm (p:=13711) (fuel:=59) (by decide +kernel)
lemma p73:P 29:=sm (p:=29) (fuel:=3) (by decide +kernel)
lemma p74:P 84827:=sm (p:=84827) (fuel:=146) (by decide +kernel)
lemma p75:P 29519797:=nm1 (N:=29519797) (F:=29519796) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,29519796,14759898,14759897,true),(3,1,2,5779934,7913287,1549410,true),(29,1,2,28290216,22795326,21845837,true),(84827,1,2,19038807,4281391,2761285,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p73,⟨p74,trivial⟩⟩⟩⟩
lemma p76:P 271:=sm (p:=271) (fuel:=8) (by decide +kernel)
lemma p77:P 4457:=sm (p:=4457) (fuel:=33) (by decide +kernel)
lemma p78:P 21750161:=nm1 (N:=21750161) (F:=21750160) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,21750160,10875080,10875079,true),(5,1,2,9614749,5113969,2260651,true),(61,1,2,11162993,1004290,515439,true),(4457,1,2,18087678,5731479,4766362,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p41,⟨p77,trivial⟩⟩⟩⟩
lemma p79:P 261001933:=nm1 (N:=261001933) (F:=261001932) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,261001932,130500966,130500965,true),(3,1,2,118729067,47424288,21573179,true),(21750161,1,2,4096,81774232,1283,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p78,trivial⟩⟩⟩
lemma p80:P 1566011599:=nm1 (N:=1566011599) (F:=1566011598) (R:=1) (t0:=0) (bases:=[3,5,2]) (ws:=[(2,1,3,1566011598,783005799,783005798,true),(3,1,5,127314847,1523573316,123864665,true),(261001933,1,2,64,795434463,32,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p79,trivial⟩⟩⟩
lemma p81:P 9336561153239:=nm1 (N:=9336561153239) (F:=9336561153238) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,9336561153238,4668280576619,4668280576618,true),(11,1,2,4857122765198,41759736281,21724504604,true),(271,1,2,1014576157888,2473704491573,268810063750,true),(1566011599,1,2,5817638560118,5688766237881,3544686880084,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p76,⟨p80,trivial⟩⟩⟩⟩
lemma p82:P 204062500217688017899378303:=nm1 (N:=204062500217688017899378303) (F:=204062500217688017899378302) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,204062500217688017899378302,102031250108844008949689151,102031250108844008949689150,true),(3,3,2,182995379620921791037156792,143064040344047420886992705,128294313482064041815393418,true),(13711,1,2,25088711775947345752098909,153232586041811731212886285,18839366281335191710478293,true),(29519797,1,2,165913371207167960201503610,153503896590896369039429122,124806610473081580320173199,true),(9336561153239,1,2,137491979494523762652034289,202873876357025204517268130,136691115801769754553124513,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p72,⟨p75,⟨p81,trivial⟩⟩⟩⟩⟩
lemma p83:P 94819:=sm (p:=94819) (fuel:=154) (by decide +kernel)
lemma p84:P 31:=sm (p:=31) (fuel:=3) (by decide +kernel)
lemma p85:P 43:=sm (p:=43) (fuel:=3) (by decide +kernel)
lemma p86:P 237767:=sm (p:=237767) (fuel:=244) (by decide +kernel)
lemma p87:P 151:=sm (p:=151) (fuel:=6) (by decide +kernel)
lemma p88:P 9907:=sm (p:=9907) (fuel:=50) (by decide +kernel)
lemma p89:P 98733163:=nm1 (N:=98733163) (F:=98733162) (R:=1) (t0:=0) (bases:=[2,11]) (ws:=[(2,1,2,98733162,49366581,49366580,true),(3,1,11,75387901,73603862,56200373,true),(11,1,2,9257404,8689004,814697,true),(151,1,2,54411616,4864352,2680733,true),(9907,1,2,18791423,81885805,15584943,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p87,⟨p88,trivial⟩⟩⟩⟩⟩
lemma p90:P 1455480253955303:=nm1 (N:=1455480253955303) (F:=1455480253955302) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,1455480253955302,727740126977651,727740126977650,true),(31,1,2,706747859297240,1065995851464102,517623158400559,true),(237767,1,2,381707747208517,801746647524027,210262492965277,true),(98733163,1,2,794080357715975,410140943212542,223764538210069,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p86,⟨p89,trivial⟩⟩⟩⟩
lemma p91:P 318185449277676699437:=nm1 (N:=318185449277676699437) (F:=318185449277676699436) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,318185449277676699436,159092724638838349718,159092724638838349717,true),(31,1,2,6389729966995284488,99564169349340138144,1999425674476013371,true),(41,1,2,140757630448776454610,32812129039355471288,14515300885203593843,true),(43,1,2,16687570266846481873,193354461543777763143,10140677930888748235,true),(1455480253955303,1,2,91806045607371493129,178702112537828373068,51560919366442300219,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p55,⟨p85,⟨p90,trivial⟩⟩⟩⟩⟩
lemma p92:P 724080626761440647134005673:=nm1 (N:=724080626761440647134005673) (F:=724080626761440647134005672) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,724080626761440647134005672,362040313380720323567002836,362040313380720323567002835,true),(3,1,2,111329289468106281958934795,204250445764444788391690292,31404040047588987624968239,true),(94819,1,2,622044617881310297988863725,108322770493717435326760400,93058140059600332019911463,true),(318185449277676699437,1,2,353517082069376508490740869,26871749816056027246096513,13119564636826316483498571,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p83,⟨p91,trivial⟩⟩⟩⟩
lemma p93:P 181:=sm (p:=181) (fuel:=7) (by decide +kernel)
lemma p94:P 12809:=sm (p:=12809) (fuel:=57) (by decide +kernel)
lemma p95:P 6686299:=nm1 (N:=6686299) (F:=6686298) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,6686298,3343149,3343148,true),(3,2,3,67379,2206306,22233,true),(29,1,2,4342699,4056547,2634695,true),(12809,1,2,3623248,1899346,1029239,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p73,⟨p94,trivial⟩⟩⟩⟩
lemma p96:P 587:=sm (p:=587) (fuel:=12) (by decide +kernel)
lemma p97:P 2749:=sm (p:=2749) (fuel:=26) (by decide +kernel)
lemma p98:P 80683151:=nm1 (N:=80683151) (F:=80683150) (R:=1) (t0:=0) (bases:=[17,2]) (ws:=[(2,1,17,80683150,40341575,40341574,true),(5,2,2,57373160,67386532,47918037,true),(587,1,2,16251923,46569876,9380521,true),(2749,1,2,27936381,33683166,11662729,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p96,⟨p97,trivial⟩⟩⟩⟩
lemma p99:P 102913:=sm (p:=102913) (fuel:=160) (by decide +kernel)
lemma p100:P 3499043:=nm1 (N:=3499043) (F:=3499042) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3499042,1749521,1749520,true),(17,1,2,1721666,2409694,1185663,true),(102913,1,2,3067097,2632956,2307925,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p99,trivial⟩⟩⟩
lemma p101:P 6998087:=nm1 (N:=6998087) (F:=6998086) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,6998086,3499043,3499042,true),(3499043,1,2,4,2332696,1,true)]) (by decide +kernel) ⟨p3,⟨p100,trivial⟩⟩
lemma p102:P 3904932547:=nm1 (N:=3904932547) (F:=3904932546) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3904932546,1952466273,1952466272,true),(3,2,2,2035831621,3226322006,1682038877,true),(31,1,2,2570738,3550964552,2337709,true),(6998087,1,2,146337876,2902767836,108781617,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p84,⟨p101,trivial⟩⟩⟩⟩
lemma p103:P 9151072526754375878323105033:=nm1 (N:=9151072526754375878323105033) (F:=9151072526754375878323105032) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,9151072526754375878323105032,4575536263377187939161552516,4575536263377187939161552515,true),(3,1,2,2081543966425367881681566214,8457224537945919917762582961,1923718193490218735907002324,true),(181,1,2,2632180606419727015291929961,2029137998226501674516217056,583653737970697166921454023,true),(6686299,1,2,3226110227473839739309059534,6745262273911894021853783318,2377968215773566917623365621,true),(80683151,1,2,7037587739660756940554956836,416839118131451701804346140,320568092821503400540804603,true),(3904932547,1,2,7322224431371431021645562841,2240593866099793990802469807,1792809651455758548406895663,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p93,⟨p95,⟨p98,⟨p102,trivial⟩⟩⟩⟩⟩⟩
lemma p104:P 14347:=sm (p:=14347) (fuel:=60) (by decide +kernel)
lemma p105:P 79:=sm (p:=79) (fuel:=4) (by decide +kernel)
lemma p106:P 719:=sm (p:=719) (fuel:=13) (by decide +kernel)
lemma p107:P 523:=sm (p:=523) (fuel:=11) (by decide +kernel)
lemma p108:P 2939:=sm (p:=2939) (fuel:=27) (by decide +kernel)
lemma p109:P 178303253:=nm1 (N:=178303253) (F:=178303252) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,178303252,89151626,89151625,true),(29,1,2,24177116,114173814,15481453,true),(523,1,2,167968803,154630604,145668219,true),(2939,1,2,43898456,88671127,21830928,true)]) (by decide +kernel) ⟨p3,⟨p73,⟨p107,⟨p108,trivial⟩⟩⟩⟩
lemma p110:P 33918653493858433:=nm1 (N:=33918653493858433) (F:=33918653493858432) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,7,5,33918653493858432,16959326746929216,16959326746929215,true),(3,1,2,30430122956271521,1162843512528970,1043245159232703,true),(13,1,2,6442002531924046,5015551590675188,952578971095523,true),(53,1,2,9445533254370543,17129001041171844,4770016857474359,true),(719,1,2,11346976433207503,27826147299220619,9308819929670489,true),(178303253,1,2,2454403882431015,30753199876012064,2225346981610815,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p51,⟨p106,⟨p109,trivial⟩⟩⟩⟩⟩⟩
lemma p111:P 203511920963150599:=nm1 (N:=203511920963150599) (F:=203511920963150598) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,203511920963150598,101755960481575299,101755960481575298,true),(3,1,2,77106819773667927,109972340717544423,41666441040235103,true),(33918653493858433,1,2,64,190590529155966434,59,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p110,trivial⟩⟩⟩
lemma p112:P 3086868817169068285633:=nm1 (N:=3086868817169068285633) (F:=3086868817169068285632) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,6,5,3086868817169068285632,1543434408584534142816,1543434408584534142815,true),(3,1,2,2320442410151664988566,1284431741395490527566,965525282157078599333,true),(79,1,2,1336122128242941806778,642992935295496000089,278313443180290584144,true),(203511920963150599,1,2,1774518978959545669411,253554863878583361381,145758678068050588073,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p105,⟨p111,trivial⟩⟩⟩⟩
lemma p113:P 11071826729981155673494162751:=nm1 (N:=11071826729981155673494162751) (F:=11071826729981155673494162750) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,11071826729981155673494162750,5535913364990577836747081375,5535913364990577836747081374,true),(5,3,2,5193044742932088416566583560,10492115402835063245033422916,4921141385584359836271752293,true),(14347,1,2,5644072248075148182619181456,2906182730816290537229777065,1481481394070135676442786074,true),(3086868817169068285633,1,2,8847175702435457769622174739,4605388489295376871428563266,3680032404448524574210822557,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p104,⟨p112,trivial⟩⟩⟩⟩
lemma p114:P 59:=sm (p:=59) (fuel:=4) (by decide +kernel)
lemma p115:P 2693:=sm (p:=2693) (fuel:=26) (by decide +kernel)
lemma p116:P 7308803:=nm1 (N:=7308803) (F:=7308802) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,7308802,3654401,3654400,true),(23,1,2,4008136,2719890,1491583,true),(59,1,2,3294247,2089405,941743,true),(2693,1,2,4594443,4157795,2613663,true)]) (by decide +kernel) ⟨p3,⟨p44,⟨p114,⟨p115,trivial⟩⟩⟩⟩
lemma p117:P 453145787:=nm1 (N:=453145787) (F:=453145786) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,453145786,226572893,226572892,true),(31,1,2,319434117,338889465,238891897,true),(7308803,1,2,55528630,396165039,48546190,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p116,trivial⟩⟩⟩
lemma p118:P 449:=sm (p:=449) (fuel:=11) (by decide +kernel)
lemma p119:P 653:=sm (p:=653) (fuel:=13) (by decide +kernel)
lemma p120:P 857:=sm (p:=857) (fuel:=15) (by decide +kernel)
lemma p121:P 1470613:=nm1 (N:=1470613) (F:=1470612) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1470612,735306,735305,true),(3,1,2,1256488,1051783,898640,true),(11,1,2,81853,426656,23747,true),(13,1,2,152775,104722,10879,true),(857,1,2,50073,887766,30227,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p40,⟨p120,trivial⟩⟩⟩⟩⟩
lemma p122:P 13444344047:=nm1 (N:=13444344047) (F:=13444344046) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,13444344046,6722172023,6722172022,true),(7,1,2,2318815654,10668001878,1839965539,true),(653,1,2,5817156406,1493330941,646140832,true),(1470613,1,2,4855891299,1793542990,647800277,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p119,⟨p121,trivial⟩⟩⟩⟩
lemma p123:P 24146041908413:=nm1 (N:=24146041908413) (F:=24146041908412) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,24146041908412,12073020954206,12073020954205,true),(449,1,2,14371851565839,20233294761495,12042963815893,true),(13444344047,1,2,23410037000867,15395988808387,14926697677257,true)]) (by decide +kernel) ⟨p3,⟨p118,⟨p122,trivial⟩⟩⟩
lemma p124:P 83883349589826763:=nm1 (N:=83883349589826763) (F:=83883349589826762) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,83883349589826762,41941674794913381,41941674794913380,true),(3,2,2,66595588065728551,61684820234583912,48972017669035373,true),(193,1,2,28526986548341238,36142801324674348,12291416738243825,true),(24146041908413,1,2,53452366670441425,60959520931804571,38844784821235181,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p32,⟨p123,trivial⟩⟩⟩⟩
lemma p125:P 40368092426975022607521924823:=nm1 (N:=40368092426975022607521924823) (F:=40368092426975022607521924822) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,40368092426975022607521924822,20184046213487511303760962411,20184046213487511303760962410,true),(3,2,2,28237438659578967046581686988,17499582064790359389487387552,12240939450301753666479507001,true),(59,1,2,39956272538077329386945236743,8898358942124027977164376674,8807581276631254219013204909,true),(453145787,1,2,17019386699872336053738914509,9993660350808548326273492622,4213376452337306542052747825,true),(83883349589826763,1,2,31066516852188454786249072961,37987868750875310505990615882,29234741940374254457065433753,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p114,⟨p117,⟨p124,trivial⟩⟩⟩⟩⟩
lemma p126:P 6287:=sm (p:=6287) (fuel:=40) (by decide +kernel)
lemma p127:P 54877:=sm (p:=54877) (fuel:=117) (by decide +kernel)
lemma p128:P 68753524841:=nm1 (N:=68753524841) (F:=68753524840) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,68753524840,34376762420,34376762419,true),(5,1,2,4640523485,2605864243,175882971,true),(7,2,2,18685639474,197789586,53754697,true),(11,1,2,18698614139,15356147681,4176348497,true),(13,1,2,33455371060,11728165879,5706909460,true),(31,1,2,51414223657,47889327942,35811874711,true),(41,1,2,48169271958,13158182173,9218728160,true),(193,1,2,64771140389,17909433436,16872072087,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p5,⟨p40,⟨p84,⟨p55,⟨p32,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p129:P 137507049683:=nm1 (N:=137507049683) (F:=137507049682) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,137507049682,68753524841,68753524840,true),(68753524841,1,2,4,45835683228,1,true)]) (by decide +kernel) ⟨p3,⟨p128,trivial⟩⟩
lemma p130:P 169408685209457:=nm1 (N:=169408685209457) (F:=169408685209456) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,169408685209456,84704342604728,84704342604727,true),(7,1,2,20671985826937,104505248415690,12752185706527,true),(11,1,2,158952809516042,7863734541311,7378386161750,true),(137507049683,1,2,38171281087290,166175650528263,37442811496558,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p5,⟨p129,trivial⟩⟩⟩⟩
lemma p131:P 14354012805761590042217:=nm1 (N:=14354012805761590042217) (F:=14354012805761590042216) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,14354012805761590042216,7177006402880795021108,7177006402880795021107,true),(193,1,2,5711463429844673896874,13708792710376571728746,5454730275927378159121,true),(54877,1,2,8982034581416829526936,4946849106222360197592,3095494642676172285007,true),(169408685209457,1,2,3753115611048709330469,14148372122626793803377,3699347144447499880555,true)]) (by decide +kernel) ⟨p3,⟨p32,⟨p127,⟨p130,trivial⟩⟩⟩⟩
lemma p132:P 53604745034834931257678457727:=nm1 (N:=53604745034834931257678457727) (F:=53604745034834931257678457726) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,53604745034834931257678457726,26802372517417465628839228863,26802372517417465628839228862,true),(3,3,2,44452614868068774081136932439,38787206745478673230632813580,32164927976888233699267668857,true),(11,1,2,30820540810882131543707764366,45576027202440376257693094294,26204355705411169657170992867,true),(6287,1,2,23790828671216462948983906663,6014813745484946279557840195,2669491352213663050168525007,true),(14354012805761590042217,1,2,15580225610321502395475169695,19556914630363957931841934168,5684219596322273653218134833,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p126,⟨p131,trivial⟩⟩⟩⟩⟩
lemma p133:P 997:=sm (p:=997) (fuel:=16) (by decide +kernel)
lemma p134:P 4003:=sm (p:=4003) (fuel:=32) (by decide +kernel)
lemma p135:P 127321:=sm (p:=127321) (fuel:=178) (by decide +kernel)
lemma p136:P 59357:=sm (p:=59357) (fuel:=122) (by decide +kernel)
lemma p137:P 44873893:=nm1 (N:=44873893) (F:=44873892) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,44873892,22436946,22436945,true),(3,3,2,24849841,36590612,20262803,true),(7,1,2,23935645,18616334,9929915,true),(59357,1,2,39618324,18456812,16295175,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p136,trivial⟩⟩⟩⟩
lemma p138:P 8077300741:=nm1 (N:=8077300741) (F:=8077300740) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,8077300740,4038650370,4038650369,true),(3,2,2,2299695007,7310735738,2081445647,true),(5,1,2,5557855695,204181192,140493667,true),(44873893,1,2,738755845,5652436491,516975983,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p137,trivial⟩⟩⟩⟩
lemma p139:P 2025399315407233:=nm1 (N:=2025399315407233) (F:=2025399315407232) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,7,5,2025399315407232,1012699657703616,1012699657703615,true),(3,1,2,1130801451999025,1648465498074224,920355390965375,true),(653,1,2,245077244216373,93287727224377,11287995869971,true),(8077300741,1,2,988601949520558,77073907862566,37619947331117,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p119,⟨p138,trivial⟩⟩⟩⟩
lemma p140:P 1031503464947857251173:=nm1 (N:=1031503464947857251173) (F:=1031503464947857251172) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1031503464947857251172,515751732473928625586,515751732473928625585,true),(127321,1,2,452095544414997907039,123729753852375457788,54229260811112282491,true),(2025399315407233,1,2,488949654596067667119,895250109251045844708,424363316818832187691,true)]) (by decide +kernel) ⟨p3,⟨p135,⟨p139,trivial⟩⟩⟩
lemma p141:P 24700326270454282552297094659:=nm1 (N:=24700326270454282552297094659) (F:=24700326270454282552297094658) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,24700326270454282552297094658,12350163135227141276148547329,12350163135227141276148547328,true),(3,1,2,17092647892535732505409016121,10769334882790944199728391065,7452389380319011135965870461,true),(997,1,2,22798150322714991932875965676,3455335726203163412831489998,3189239787316318513423698611,true),(4003,1,2,424468354113415300257982668,2900292274574760159448865990,49840729825062356960905131,true),(1031503464947857251173,1,2,1497460027548212939034195354,24247161316526880610185917393,1469986851811108338628447992,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p133,⟨p134,⟨p140,trivial⟩⟩⟩⟩⟩
lemma p142:P 98801305081817130209188378637:=nm1 (N:=98801305081817130209188378637) (F:=98801305081817130209188378636) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,98801305081817130209188378636,49400652540908565104594189318,49400652540908565104594189317,true),(24700326270454282552297094659,1,2,16,46107275704847994097621243364,7,true)]) (by decide +kernel) ⟨p3,⟨p141,trivial⟩⟩
lemma p143:P 95071:=sm (p:=95071) (fuel:=154) (by decide +kernel)
lemma p144:P 593851:=sm (p:=593851) (fuel:=385) (by decide +kernel)
lemma p145:P 659:=sm (p:=659) (fuel:=13) (by decide +kernel)
lemma p146:P 2213:=sm (p:=2213) (fuel:=24) (by decide +kernel)
lemma p147:P 1123:=sm (p:=1123) (fuel:=17) (by decide +kernel)
lemma p148:P 3678949:=nm1 (N:=3678949) (F:=3678948) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,2,2,3678948,1839474,1839473,true),(3,2,2,1105705,3310380,994931,true),(7,1,5,2276336,3095262,1915181,true),(13,1,2,557946,1907611,289306,true),(1123,1,2,1428594,49125,19076,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p40,⟨p147,trivial⟩⟩⟩⟩⟩
lemma p149:P 816726679:=nm1 (N:=816726679) (F:=816726678) (R:=1) (t0:=0) (bases:=[3,5,2]) (ws:=[(2,1,3,816726678,408363339,408363338,true),(3,1,5,363398421,423351645,188368181,true),(37,1,2,344288917,403174510,169957121,true),(3678949,1,2,707815437,476943312,413342489,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p38,⟨p148,trivial⟩⟩⟩⟩
lemma p150:P 278714413381527163:=nm1 (N:=278714413381527163) (F:=278714413381527162) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,278714413381527162,139357206690763581,139357206690763580,true),(3,2,2,185260986226350559,216960751306076976,144213434359967789,true),(13,1,2,122826040967574986,132010079472864683,58175231172101158,true),(659,1,2,93376396392084390,44966062760967384,15064771317771125,true),(2213,1,2,126857397834863381,184806744719685951,84115142999006033,true),(816726679,1,2,92748517522872579,202557389240566655,67405547267657703,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p145,⟨p146,⟨p149,trivial⟩⟩⟩⟩⟩⟩
lemma p151:P 849725677678410125342688939643:=nm1 (N:=849725677678410125342688939643) (F:=849725677678410125342688939642) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,849725677678410125342688939642,424862838839205062671344469821,424862838839205062671344469820,true),(3,3,3,578143185565171679936944332044,90527497371079481801914869199,61593826203245027879661974892,true),(95071,1,2,306653249958220421157425857961,381861512771266034570374777848,137808091483365658396338183053,true),(593851,1,2,57718558169205230193497554365,75307680398471259628068284803,5115357633469241972833594537,true),(278714413381527163,1,2,115335461171189137215031783728,240888263327109287366412474751,32696386223688798736531758832,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p143,⟨p144,⟨p150,trivial⟩⟩⟩⟩⟩
lemma p152:P 511859:=sm (p:=511859) (fuel:=358) (by decide +kernel)
lemma p153:P 45053:=sm (p:=45053) (fuel:=106) (by decide +kernel)
lemma p154:P 1621909:=nm1 (N:=1621909) (F:=1621908) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1621908,810954,810953,true),(3,2,2,1100924,173661,117878,true),(45053,1,2,814315,596961,299717,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p153,trivial⟩⟩⟩
lemma p155:P 509:=sm (p:=509) (fuel:=11) (by decide +kernel)
lemma p156:P 45491:=sm (p:=45491) (fuel:=107) (by decide +kernel)
lemma p157:P 990761:=sm (p:=990761) (fuel:=498) (by decide +kernel)
lemma p158:P 3074092754250107:=nm1 (N:=3074092754250107) (F:=3074092754250106) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3074092754250106,1537046377125053,1537046377125052,true),(67,1,2,258441139499332,2456040410312852,206481044340673,true),(509,1,2,1673870574533039,1955049046849313,1064541421778999,true),(45491,1,2,2884785284997646,1584589503785370,1487007988604707,true),(990761,1,2,2414963417377292,1651825851030229,1297650826118034,true)]) (by decide +kernel) ⟨p3,⟨p6,⟨p155,⟨p156,⟨p157,trivial⟩⟩⟩⟩⟩
lemma p159:P 1618016897388564795940937557379:=nm1 (N:=1618016897388564795940937557379) (F:=1618016897388564795940937557378) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1618016897388564795940937557378,809008448694282397970468778689,809008448694282397970468778688,true),(317,1,2,703063345076408833878336810626,784573469875069660124506391251,340914145630275402402040574406,true),(511859,1,2,595332844706268776322650261508,1560330869682908362746383358423,574107858101221105507035197740,true),(1621909,1,2,1139847805773980642926158362786,852301700918915916851932782572,600422792381107407834237255161,true),(3074092754250107,1,2,929711463537243216842229545070,893347138094439529643215114182,513316688191008615465815135983,true)]) (by decide +kernel) ⟨p3,⟨p17,⟨p152,⟨p154,⟨p158,trivial⟩⟩⟩⟩⟩
lemma p160:P 241:=sm (p:=241) (fuel:=8) (by decide +kernel)
lemma p161:P 541:=sm (p:=541) (fuel:=12) (by decide +kernel)
lemma p162:P 1601:=sm (p:=1601) (fuel:=20) (by decide +kernel)
lemma p163:P 103:=sm (p:=103) (fuel:=5) (by decide +kernel)
lemma p164:P 359:=sm (p:=359) (fuel:=9) (by decide +kernel)
lemma p165:P 2514437:=nm1 (N:=2514437) (F:=2514436) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,2514436,1257218,1257217,true),(17,1,2,1517323,2433195,1468297,true),(103,1,2,1286727,1159926,593575,true),(359,1,2,203342,419924,33959,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p163,⟨p164,trivial⟩⟩⟩⟩
lemma p166:P 12547:=sm (p:=12547) (fuel:=56) (by decide +kernel)
lemma p167:P 204133:=sm (p:=204133) (fuel:=226) (by decide +kernel)
lemma p168:P 92205243037:=nm1 (N:=92205243037) (F:=92205243036) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,92205243036,46102621518,46102621517,true),(3,2,2,19374302595,55012061159,11559215985,true),(12547,1,2,7364986605,16443561896,1313446059,true),(204133,1,2,65092249376,66619793306,47030212777,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p166,⟨p167,trivial⟩⟩⟩⟩
lemma p169:P 82072873238923709827:=nm1 (N:=82072873238923709827) (F:=82072873238923709826) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,1,2,82072873238923709826,41036436619461854913,41036436619461854912,true),(3,1,5,48122454326839512487,66032055129977205664,38717111168378874389,true),(59,1,2,76676744868480883899,53511038864749957784,49992794363800735653,true),(2514437,1,2,22104158248300501520,37699774959923012131,10153437533660579844,true),(92205243037,1,2,13128426919651296059,22341606065617987523,3573776948764104079,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p114,⟨p165,⟨p168,trivial⟩⟩⟩⟩⟩
lemma p170:P 3494905560103702104546448630549:=nm1 (N:=3494905560103702104546448630549) (F:=3494905560103702104546448630548) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,3494905560103702104546448630548,1747452780051851052273224315274,1747452780051851052273224315273,true),(3,1,3,205206533618113804849989832385,1096566342161862766565486266054,64385882275643930612457640515,true),(17,1,2,1087932636468880873393144145075,3122078827040856579324925248651,971875030999534287615277412177,true),(241,1,2,2359465509129815150971195291090,3184221338449423489514117308088,2149717722639595499170218382619,true),(541,1,2,2389187229569212259618646180041,1275654472172457713669021786388,872062870324557572505337826531,true),(1601,1,2,1330568242927401248104430403605,1407795194632562094734197366377,535970871404120486615888635943,true),(82072873238923709827,1,2,3341856155979716246027147467476,1983830082348454628907032886860,1896953911657976933865650254551,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p160,⟨p161,⟨p162,⟨p169,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p171:P 12979:=sm (p:=12979) (fuel:=57) (by decide +kernel)
lemma p172:P 14561:=sm (p:=14561) (fuel:=60) (by decide +kernel)
lemma p173:P 536929:=sm (p:=536929) (fuel:=366) (by decide +kernel)
lemma p174:P 32215741:=nm1 (N:=32215741) (F:=32215740) (R:=1) (t0:=0) (bases:=[2,5,3]) (ws:=[(2,2,2,32215740,16107870,16107869,true),(3,1,5,1241282,10324819,397818,true),(5,1,3,16552368,5771519,2965392,true),(536929,1,2,2634148,22424708,1833575,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p173,trivial⟩⟩⟩⟩
lemma p175:P 1675218533:=nm1 (N:=1675218533) (F:=1675218532) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1675218532,837609266,837609265,true),(13,1,2,1529166722,1649234937,1505448472,true),(32215741,1,2,755901951,1529270571,690046453,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p174,trivial⟩⟩⟩
lemma p176:P 10051311199:=nm1 (N:=10051311199) (F:=10051311198) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,10051311198,5025655599,5025655598,true),(3,1,2,488240510,3187690229,154841440,true),(1675218533,1,2,64,4626794044,29,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p175,trivial⟩⟩⟩
lemma p177:P 251:=sm (p:=251) (fuel:=8) (by decide +kernel)
lemma p178:P 911:=sm (p:=911) (fuel:=15) (by decide +kernel)
lemma p179:P 24935024729:=nm1 (N:=24935024729) (F:=24935024728) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,24935024728,12467512364,12467512363,true),(43,1,2,8064068544,24563768508,7944003067,true),(251,1,2,4181594020,21794922496,3655000087,true),(317,1,2,23552275829,7194946829,6795957659,true),(911,1,2,4946453229,3239128616,642557943,true)]) (by decide +kernel) ⟨p3,⟨p85,⟨p177,⟨p17,⟨p178,trivial⟩⟩⟩⟩⟩
lemma p180:P 49870049459:=nm1 (N:=49870049459) (F:=49870049458) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,49870049458,24935024729,24935024728,true),(24935024729,1,2,4,16623349820,1,true)]) (by decide +kernel) ⟨p3,⟨p179,trivial⟩⟩
lemma p181:P 3978727933963627608479564968519:=nm1 (N:=3978727933963627608479564968519) (F:=3978727933963627608479564968518) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,3978727933963627608479564968518,1989363966981813804239782484259,1989363966981813804239782484258,true),(3,1,3,3494379307629622084942806179036,161449542111335174512252929827,141795555902235853844935090576,true),(7,1,2,3913761317515835915599317067012,3929338827211803687799396421981,3865178660264530699190436804410,true),(12979,1,2,1611251657716675133316486444019,3280455807292035978556922557344,1328474815391563428899127030089,true),(14561,1,2,1690218965927129065927456218834,3532188336571558710633306011664,1500522734097159729509341483769,true),(10051311199,1,2,1284678798042975374253860746341,2893630177108799360155639290725,934315037270150170911498050421,true),(49870049459,1,2,2512058684957027189278097421961,1289873368508942856819449025709,814390340741324798471569648481,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p171,⟨p172,⟨p176,⟨p180,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p182:P 102679:=sm (p:=102679) (fuel:=160) (by decide +kernel)
lemma p183:P 993107:=sm (p:=993107) (fuel:=498) (by decide +kernel)
lemma p184:P 2131:=sm (p:=2131) (fuel:=23) (by decide +kernel)
lemma p185:P 89387:=sm (p:=89387) (fuel:=149) (by decide +kernel)
lemma p186:P 401:=sm (p:=401) (fuel:=10) (by decide +kernel)
lemma p187:P 619811:=sm (p:=619811) (fuel:=394) (by decide +kernel)
lemma p188:P 1491265267:=nm1 (N:=1491265267) (F:=1491265266) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1491265266,745632633,745632632,true),(3,1,2,345989880,878846884,203902105,true),(401,1,2,632046770,40487534,17159935,true),(619811,1,2,1196477878,36369322,29179979,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p186,⟨p187,trivial⟩⟩⟩⟩
lemma p189:P 2272493770126816793:=nm1 (N:=2272493770126816793) (F:=2272493770126816792) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,2272493770126816792,1136246885063408396,1136246885063408395,true),(2131,1,2,1357379250272615076,962512406420609691,574916589774584368,true),(89387,1,2,871334798975641452,1289675533236375600,494496040547389543,true),(1491265267,1,2,867891660120236792,2121504425792765943,810227082801183184,true)]) (by decide +kernel) ⟨p3,⟨p184,⟨p185,⟨p188,trivial⟩⟩⟩⟩
lemma p190:P 6488411809840478185923559775213:=nm1 (N:=6488411809840478185923559775213) (F:=6488411809840478185923559775212) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,6488411809840478185923559775212,3244205904920239092961779887606,3244205904920239092961779887605,true),(7,1,2,4973092373468517153729675612411,6034024230207426820072527785869,4624823571626313686563048596053,true),(102679,1,2,4131230858812669043429068463890,5572041503299327050689703176897,3547769543558157877526936187664,true),(993107,1,2,5745577898520305386179936197183,5470896671237136952145652025771,4844554248495089814041468839917,true),(2272493770126816793,1,2,4403230473741731661156162856148,6027595501282278971828331594288,4090506733000848912227925538795,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p182,⟨p183,⟨p189,trivial⟩⟩⟩⟩⟩
lemma p191:P 277373:=sm (p:=277373) (fuel:=263) (by decide +kernel)
lemma p192:P 3883223:=nm1 (N:=3883223) (F:=3883222) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,3883222,1941611,1941610,true),(7,1,2,871361,1038870,233113,true),(277373,1,2,16384,3393524,14317,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p191,trivial⟩⟩⟩
lemma p193:P 101:=sm (p:=101) (fuel:=5) (by decide +kernel)
lemma p194:P 1277:=sm (p:=1277) (fuel:=18) (by decide +kernel)
lemma p195:P 75580523:=nm1 (N:=75580523) (F:=75580522) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,75580522,37790261,37790260,true),(101,1,2,26083895,48461548,16724757,true),(293,1,2,71805238,71026676,67478857,true),(1277,1,2,63494106,67736873,56904768,true)]) (by decide +kernel) ⟨p3,⟨p193,⟨p10,⟨p194,trivial⟩⟩⟩⟩
lemma p196:P 11887:=sm (p:=11887) (fuel:=55) (by decide +kernel)
lemma p197:P 2968706929:=nm1 (N:=2968706929) (F:=2968706928) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,4,7,2968706928,1484353464,1484353463,true),(3,1,2,1511650422,1475254478,751192053,true),(11,2,2,2310007621,1214542437,945058691,true),(43,1,2,2788242443,265117921,249001689,true),(11887,1,2,95742352,1576877468,50855123,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p85,⟨p196,trivial⟩⟩⟩⟩⟩
lemma p198:P 71446902074882613983153963:=nm1 (N:=71446902074882613983153963) (F:=71446902074882613983153962) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,71446902074882613983153962,35723451037441306991576981,35723451037441306991576980,true),(41,1,2,63110684890911114264290354,14464597670835439062091465,12776910393135503483286888,true),(3883223,1,2,419777750096865135671294,53380759909910860776182849,313632286952871839167412,true),(75580523,1,2,46617787941140238558525267,24930673037322981006805120,16266805069668723547730813,true),(2968706929,1,2,13348806529518845304630079,23251770843622735433975532,4344252605031329280485365,true)]) (by decide +kernel) ⟨p3,⟨p55,⟨p192,⟨p195,⟨p197,trivial⟩⟩⟩⟩⟩
lemma p199:P 21852463681015296782431538507329:=nm1 (N:=21852463681015296782431538507329) (F:=21852463681015296782431538507328) (R:=1) (t0:=0) (bases:=[11,3,2]) (ws:=[(2,6,11,21852463681015296782431538507328,10926231840507648391215769253664,10926231840507648391215769253663,true),(3,4,3,20931864499771633059942797308782,7591020954086320168306759901958,7271226912684638016551604220493,true),(59,1,2,18638180639876888472473700858770,18687871722479838408755424406275,15939069114711536223420607923506,true),(71446902074882613983153963,1,2,18525634596794271193444974539836,21240816638145466388342160382061,18007104980005095628569705593246,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p114,⟨p198,trivial⟩⟩⟩⟩
lemma p200:P 374681:=sm (p:=374681) (fuel:=306) (by decide +kernel)
lemma p201:P 131:=sm (p:=131) (fuel:=6) (by decide +kernel)
lemma p202:P 733:=sm (p:=733) (fuel:=14) (by decide +kernel)
lemma p203:P 55339:=sm (p:=55339) (fuel:=118) (by decide +kernel)
lemma p204:P 3229:=sm (p:=3229) (fuel:=28) (by decide +kernel)
lemma p205:P 30300937:=nm1 (N:=30300937) (F:=30300936) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,30300936,15150468,15150467,true),(3,1,2,12266275,26212178,10611083,true),(17,1,2,4463233,8525309,1255751,true),(23,1,2,7435291,18761262,4603667,true),(3229,1,2,1083950,2991939,107030,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p44,⟨p204,trivial⟩⟩⟩⟩⟩
lemma p206:P 1234142134745249:=nm1 (N:=1234142134745249) (F:=1234142134745248) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,5,3,1234142134745248,617071067372624,617071067372623,true),(23,1,2,80266712271153,886770730792525,57674208743951,true),(55339,1,2,845075290245704,522579987798933,357835149155602,true),(30300937,1,2,109654189083157,711784426896607,63242427218059,true)]) (by decide +kernel) ⟨p3,⟨p44,⟨p203,⟨p205,trivial⟩⟩⟩⟩
lemma p207:P 474024120818572178909:=nm1 (N:=474024120818572178909) (F:=474024120818572178908) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,474024120818572178908,237012060409286089454,237012060409286089453,true),(131,1,2,363400517576334421286,55298965847900097459,42393776873338365046,true),(733,1,2,164327317182553955899,251906387561768251363,87326992511880217297,true),(1234142134745249,1,2,239793537816748697688,327953177069403179219,165900951267865673028,true)]) (by decide +kernel) ⟨p3,⟨p201,⟨p202,⟨p206,trivial⟩⟩⟩⟩
lemma p208:P 41205016934082238675266302729:=nm1 (N:=41205016934082238675266302729) (F:=41205016934082238675266302728) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,41205016934082238675266302728,20602508467041119337633151364,20602508467041119337633151363,true),(29,1,2,36793991107474129070371271705,15621575662854952183454102124,13949275083258050096349754855,true),(374681,1,2,37598212547514685047927244154,4844336408741238387537577882,4420296446883958409860800705,true),(474024120818572178909,1,2,36847033371499073969760120771,6478304758666459172261361097,5793137083651607362607263241,true)]) (by decide +kernel) ⟨p3,⟨p73,⟨p200,⟨p207,trivial⟩⟩⟩⟩
lemma p209:P 1602875158735799084467859176158101:=nm1 (N:=1602875158735799084467859176158101) (F:=1602875158735799084467859176158100) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1602875158735799084467859176158100,801437579367899542233929588079050,801437579367899542233929588079049,true),(5,2,2,1580678992992332518286888597800698,1438705477806183985701199538510147,1418782687770180353016063875942658,true),(389,1,2,448129716792697426167715002540154,849795136831823135859274829174037,237584600350666815905316299161660,true),(41205016934082238675266302729,1,2,956629226105444592426303483446281,490375260628781250084283898521196,292666152769224721381613031570979,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p67,⟨p208,trivial⟩⟩⟩⟩
lemma p210:P 113:=sm (p:=113) (fuel:=5) (by decide +kernel)
lemma p211:P 281:=sm (p:=281) (fuel:=8) (by decide +kernel)
lemma p212:P 95813:=sm (p:=95813) (fuel:=155) (by decide +kernel)
lemma p213:P 89:=sm (p:=89) (fuel:=5) (by decide +kernel)
lemma p214:P 331:=sm (p:=331) (fuel:=9) (by decide +kernel)
lemma p215:P 13963567:=nm1 (N:=13963567) (F:=13963566) (R:=1) (t0:=0) (bases:=[3,5,2]) (ws:=[(2,1,3,13963566,6981783,6981782,true),(3,1,5,2899449,8342561,1732281,true),(79,1,2,2778081,6587402,1310577,true),(89,1,2,13246036,13333882,12648707,true),(331,1,2,5766963,9426080,3892977,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p105,⟨p213,⟨p214,trivial⟩⟩⟩⟩⟩
lemma p216:P 12689:=sm (p:=12689) (fuel:=56) (by decide +kernel)
lemma p217:P 8609:=sm (p:=8609) (fuel:=46) (by decide +kernel)
lemma p218:P 19800701:=nm1 (N:=19800701) (F:=19800700) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,19800700,9900350,9900349,true),(5,2,2,12605388,15770976,10040011,true),(23,1,2,10114366,17548015,8963674,true),(8609,1,2,539757,11867559,323503,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p44,⟨p217,trivial⟩⟩⟩⟩
lemma p219:P 39601403:=nm1 (N:=39601403) (F:=39601402) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,39601402,19800701,19800700,true),(19800701,1,2,4,13200468,1,true)]) (by decide +kernel) ⟨p3,⟨p218,trivial⟩⟩
lemma p220:P 79202807:=nm1 (N:=79202807) (F:=79202806) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,79202806,39601403,39601402,true),(39601403,1,2,4,26400936,1,true)]) (by decide +kernel) ⟨p3,⟨p219,trivial⟩⟩
lemma p221:P 446221961602213:=nm1 (N:=446221961602213) (F:=446221961602212) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,446221961602212,223110980801106,223110980801105,true),(3,1,2,252293061395725,362124274470304,204744386591315,true),(37,1,2,161769597079291,2928861982349,1061805252893,true),(12689,1,2,419248609497789,235576533840069,221336336490767,true),(79202807,1,2,362099199573477,293850315766341,238452997139255,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p38,⟨p216,⟨p220,trivial⟩⟩⟩⟩⟩
lemma p222:P 37912856918312491604909404585439:=nm1 (N:=37912856918312491604909404585439) (F:=37912856918312491604909404585438) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,37912856918312491604909404585438,18956428459156245802454702292719,18956428459156245802454702292718,true),(113,1,2,23637409016264277108590634990683,17612848004537737938125771971693,10981026650710214609049092775375,true),(281,1,2,5111865042009772573304895791835,33900992359495408924668481859914,4570937455474101288170506341725,true),(95813,1,2,30816299399426195635422214191432,31542252171180907723393534770303,25638149315247552022452473366728,true),(13963567,1,2,23206543266498442110121431285282,30176584336565361433504206931,18471153771146969353011182990,true),(446221961602213,1,2,16486224530166961194403610392160,25013746585338323320466054608649,10877108085922107831768147119210,true)]) (by decide +kernel) ⟨p3,⟨p210,⟨p211,⟨p212,⟨p215,⟨p221,trivial⟩⟩⟩⟩⟩⟩
lemma p223:P 9402388515741497918017532337188873:=nm1 (N:=9402388515741497918017532337188873) (F:=9402388515741497918017532337188872) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,9402388515741497918017532337188872,4701194257870748959008766168594436,4701194257870748959008766168594435,true),(31,1,2,6148864136278564473511502344115263,5778210185461655452631590341463291,3778766355142764328646134454106817,true),(37912856918312491604909404585439,1,2,4125898729737942119015335270874383,3689482914863608744296072145510092,1618996369522507540141877931330991,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p222,trivial⟩⟩⟩
lemma p224:P 163:=sm (p:=163) (fuel:=6) (by decide +kernel)
lemma p225:P 2473:=sm (p:=2473) (fuel:=25) (by decide +kernel)
lemma p226:P 701:=sm (p:=701) (fuel:=13) (by decide +kernel)
lemma p227:P 16339:=sm (p:=16339) (fuel:=64) (by decide +kernel)
lemma p228:P 838909:=sm (p:=838909) (fuel:=458) (by decide +kernel)
lemma p229:P 521:=sm (p:=521) (fuel:=11) (by decide +kernel)
lemma p230:P 5923:=sm (p:=5923) (fuel:=38) (by decide +kernel)
lemma p231:P 37030597:=nm1 (N:=37030597) (F:=37030596) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,37030596,18515298,18515297,true),(3,1,3,9623174,9135807,2374130,true),(521,1,2,14274866,35234050,13582317,true),(5923,1,2,4852927,30877892,4046603,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p229,⟨p230,trivial⟩⟩⟩⟩
lemma p232:P 20303038186048725881:=nm1 (N:=20303038186048725881) (F:=20303038186048725880) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,20303038186048725880,10151519093024362940,10151519093024362939,true),(5,1,2,11813433798492781990,10564292220918967625,6146891201018154604,true),(16339,1,2,16028454739969473499,15258743814874898929,12046181580526752961,true),(838909,1,2,15328795149266705441,14399107944399758672,10871327433327272759,true),(37030597,1,2,5502328316785557104,8339821488439088441,2260175817642277862,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p227,⟨p228,⟨p231,trivial⟩⟩⟩⟩⟩
lemma p233:P 939340364715730351610347:=nm1 (N:=939340364715730351610347) (F:=939340364715730351610346) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,939340364715730351610346,469670182357865175805173,469670182357865175805172,true),(3,1,2,541693855583533548210097,758775746187885835540314,437566802103916291304669,true),(11,1,3,161945633792593856350218,663673916517333596172695,114419753562425347993962,true),(701,1,2,910270046365466957507064,291699308044865269624377,282671918116847011504250,true),(20303038186048725881,1,2,926679223983493709972713,781108894159303529331301,770580517004824943955413,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p226,⟨p232,trivial⟩⟩⟩⟩⟩
lemma p234:P 4559558130330155126716624339:=nm1 (N:=4559558130330155126716624339) (F:=4559558130330155126716624338) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,4559558130330155126716624338,2279779065165077563358312169,2279779065165077563358312168,true),(3,1,2,889925982019694345083749099,2743063426213538636116499859,535385961432765049582609679,true),(809,1,2,2709905131050627579212043316,3957283433834164302420209687,2351952179539893146810055836,true),(939340364715730351610347,1,2,2887676561166032402165996720,1031142861822243653568706844,653047288396376024032305265,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p0,⟨p233,trivial⟩⟩⟩⟩
lemma p235:P 22055439873335462417092134653118733:=nm1 (N:=22055439873335462417092134653118733) (F:=22055439873335462417092134653118732) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,22055439873335462417092134653118732,11027719936667731208546067326559366,11027719936667731208546067326559365,true),(3,1,2,11926575605712101687087719731333020,3376288089207786910001471640595237,1825742555753081876905716636231294,true),(163,1,2,19568784840273964416184653231407778,8601342258410638399520872118725474,7631578284497804593840407006151909,true),(2473,1,2,256347022183977719617192488257215,16708767480479491249511023313436125,194203462392230370986533364571353,true),(4559558130330155126716624339,1,2,15812649199866125168920240970239017,9853271333909015153554379113467045,7064303589907839692437872097713443,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p224,⟨p225,⟨p234,trivial⟩⟩⟩⟩⟩
lemma p236:P 311:=sm (p:=311) (fuel:=9) (by decide +kernel)
lemma p237:P 322783:=sm (p:=322783) (fuel:=284) (by decide +kernel)
lemma p238:P 63265469:=nm1 (N:=63265469) (F:=63265468) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,63265468,31632734,31632733,true),(7,2,2,9942457,55852454,8777467,true),(322783,1,2,60605370,2604941,2495412,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p237,trivial⟩⟩⟩
lemma p239:P 78702243437:=nm1 (N:=78702243437) (F:=78702243436) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,78702243436,39351121718,39351121717,true),(311,1,2,20561903086,62630137883,16362873142,true),(63265469,1,2,41133671868,24610040969,12862420506,true)]) (by decide +kernel) ⟨p3,⟨p236,⟨p238,trivial⟩⟩⟩
lemma p240:P 227:=sm (p:=227) (fuel:=8) (by decide +kernel)
lemma p241:P 263:=sm (p:=263) (fuel:=8) (by decide +kernel)
lemma p242:P 12059603:=nm1 (N:=12059603) (F:=12059602) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,12059602,6029801,6029800,true),(101,1,2,9290335,5523711,4255291,true),(227,1,2,3163529,5992325,1571933,true),(263,1,2,9323521,1464783,1132453,true)]) (by decide +kernel) ⟨p3,⟨p193,⟨p240,⟨p241,trivial⟩⟩⟩⟩
lemma p243:P 4799:=sm (p:=4799) (fuel:=35) (by decide +kernel)
lemma p244:P 318737:=sm (p:=318737) (fuel:=282) (by decide +kernel)
lemma p245:P 9177713179:=nm1 (N:=9177713179) (F:=9177713178) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,9177713178,4588856589,4588856588,true),(3,1,2,2042174629,8496988302,1890703445,true),(4799,1,2,3639329385,5947931016,2358591917,true),(318737,1,2,2075210555,6000134902,1356715233,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p243,⟨p244,trivial⟩⟩⟩⟩
lemma p246:P 110132558149:=nm1 (N:=110132558149) (F:=110132558148) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,110132558148,55066279074,55066279073,true),(3,1,2,63700848711,52188089195,30185674701,true),(9177713179,1,2,4096,17239308858,641,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p245,trivial⟩⟩⟩
lemma p247:P 1341436477937868395471:=nm1 (N:=1341436477937868395471) (F:=1341436477937868395470) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,1341436477937868395470,670718238968934197735,670718238968934197734,true),(5,1,2,1191249490816430339220,938096436487988498663,833067327959441320476,true),(101,1,2,622414633935893184519,412860558091258164496,191563638947681255537,true),(12059603,1,2,30097782513696938215,953423038457459452487,21391932996449975527,true),(110132558149,1,2,1109318516596456075081,454136377416406996224,375554042858964731089,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p193,⟨p242,⟨p246,trivial⟩⟩⟩⟩⟩
lemma p248:P 49408660193226983167534343768151037:=nm1 (N:=49408660193226983167534343768151037) (F:=49408660193226983167534343768151036) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,49408660193226983167534343768151036,24704330096613491583767171884075518,24704330096613491583767171884075517,true),(3,2,2,49000491219631862228292878324881486,33075163120016362424770050993190541,32801926498553817428011064564394632,true),(13,1,2,49348383454931225911700243920313796,15929227610039607100653326332128801,15909794541420686551312190379871562,true),(78702243437,1,2,20309499203547062357238849654706699,44902604815826041527544536542746907,18457278808568440742276324387546705,true),(1341436477937868395471,1,2,10300200766797198636875222847860728,24396154600417308962848588743351951,5085855178816768515104365815477848,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p239,⟨p247,trivial⟩⟩⟩⟩⟩
lemma p249:P 17497:=sm (p:=17497) (fuel:=66) (by decide +kernel)
lemma p250:P 88747:=sm (p:=88747) (fuel:=149) (by decide +kernel)
lemma p251:P 439867:=sm (p:=439867) (fuel:=332) (by decide +kernel)
lemma p252:P 1759469:=nm1 (N:=1759469) (F:=1759468) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1759468,879734,879733,true),(439867,1,2,16,117298,1,true)]) (by decide +kernel) ⟨p3,⟨p251,trivial⟩⟩
lemma p253:P 3518939:=nm1 (N:=3518939) (F:=3518938) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3518938,1759469,1759468,true),(1759469,1,2,4,1172980,1,true)]) (by decide +kernel) ⟨p3,⟨p252,trivial⟩⟩
lemma p254:P 7037879:=nm1 (N:=7037879) (F:=7037878) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,7037878,3518939,3518938,true),(3518939,1,2,4,2345960,1,true)]) (by decide +kernel) ⟨p3,⟨p253,trivial⟩⟩
lemma p255:P 1621:=sm (p:=1621) (fuel:=20) (by decide +kernel)
lemma p256:P 24577603:=nm1 (N:=24577603) (F:=24577602) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,24577602,12288801,12288800,true),(3,1,3,11030442,12708254,5703471,true),(7,1,2,10274619,14096192,5892885,true),(19,2,2,18071693,24239866,17823357,true),(1621,1,2,20648994,11685480,9817613,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p42,⟨p255,trivial⟩⟩⟩⟩⟩
lemma p257:P 8941:=sm (p:=8941) (fuel:=47) (by decide +kernel)
lemma p258:P 500167:=sm (p:=500167) (fuel:=354) (by decide +kernel)
lemma p259:P 3001003:=nm1 (N:=3001003) (F:=3001002) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3001002,1500501,1500500,true),(3,1,2,1547951,484350,249833,true),(500167,1,2,64,1524319,32,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p258,trivial⟩⟩⟩
lemma p260:P 18006019:=nm1 (N:=18006019) (F:=18006018) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,18006018,9003009,9003008,true),(3,1,2,15891131,704962,622161,true),(3001003,1,2,64,6573626,23,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p259,trivial⟩⟩⟩
lemma p261:P 643967263517:=nm1 (N:=643967263517) (F:=643967263516) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,643967263516,321983631758,321983631757,true),(8941,1,2,563295986150,450177302893,393782544768,true),(18006019,1,2,317925807094,265725596124,131188383943,true)]) (by decide +kernel) ⟨p3,⟨p257,⟨p260,trivial⟩⟩⟩
lemma p262:P 9015541689239:=nm1 (N:=9015541689239) (F:=9015541689238) (R:=1) (t0:=0) (bases:=[7,3,2]) (ws:=[(2,1,7,9015541689238,4507770844619,4507770844618,true),(7,1,3,7294619388608,2330591804746,1885719211539,true),(643967263517,1,2,16384,7639244932553,13882,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p261,trivial⟩⟩⟩
lemma p263:P 9686132618174265562556541883804237349:=nm1 (N:=9686132618174265562556541883804237349) (F:=9686132618174265562556541883804237348) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,9686132618174265562556541883804237348,4843066309087132781278270941902118674,4843066309087132781278270941902118673,true),(17497,1,2,6254560451237631646976439734809177314,3514492850518278793417984918633554385,2269389534040092333830802753775418096,true),(88747,1,2,6973407660318648391713112401646989880,1246367480242263600766932515441339718,897306373648608559904045847215819029,true),(7037879,1,2,1395148936828195165325963486210529131,9282606613844021979544649254326402967,1337026784456717039880637424832412641,true),(24577603,1,2,7953611680882931530676441621889493577,2379777690148539547661139236974461797,1954116093636318897187096634453159579,true),(9015541689239,1,2,8919760596053016273238808117931994377,856306827084412716466397339403526637,788555370388726001813604509949098139,true)]) (by decide +kernel) ⟨p3,⟨p249,⟨p250,⟨p254,⟨p256,⟨p262,trivial⟩⟩⟩⟩⟩⟩
lemma p264:P 73:=sm (p:=73) (fuel:=4) (by decide +kernel)
lemma p265:P 12101:=sm (p:=12101) (fuel:=55) (by decide +kernel)
lemma p266:P 12107:=sm (p:=12107) (fuel:=55) (by decide +kernel)
lemma p267:P 74718471571:=nm1 (N:=74718471571) (F:=74718471570) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,74718471570,37359235785,37359235784,true),(3,1,3,33045540873,38797134089,17158705917,true),(5,1,2,47834235003,53221474041,34072009811,true),(17,1,2,49564367239,7467005714,4953225161,true),(12101,1,2,32686977408,67293711205,29438878654,true),(12107,1,2,56730567440,42706944007,32425571832,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p21,⟨p265,⟨p266,trivial⟩⟩⟩⟩⟩⟩
lemma p268:P 1567:=sm (p:=1567) (fuel:=20) (by decide +kernel)
lemma p269:P 617:=sm (p:=617) (fuel:=12) (by decide +kernel)
lemma p270:P 5059:=sm (p:=5059) (fuel:=36) (by decide +kernel)
lemma p271:P 187111:=sm (p:=187111) (fuel:=216) (by decide +kernel)
lemma p272:P 26977944646501:=nm1 (N:=26977944646501) (F:=26977944646500) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,26977944646500,13488972323250,13488972323249,true),(3,1,2,6942565855160,6678459597113,1718650036966,true),(5,3,3,22349644596112,24891696618319,20621310485408,true),(19,1,2,5422600288682,3582170686831,720020744910,true),(5059,1,2,14316989597170,2735164581811,1451530996058,true),(187111,1,2,18786800388487,3057518304966,2129183183975,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p42,⟨p270,⟨p271,trivial⟩⟩⟩⟩⟩⟩
lemma p273:P 99872351081346703:=nm1 (N:=99872351081346703) (F:=99872351081346702) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,99872351081346702,49936175540673351,49936175540673350,true),(3,1,2,50115070264965662,16585760272127013,8322589109357264,true),(617,1,2,42091023415062602,26058780309581174,10982426270161291,true),(26977944646501,1,2,28711270391130064,17750660082017630,5102953877802863,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p269,⟨p272,trivial⟩⟩⟩⟩
lemma p274:P 15023997517869147225697:=nm1 (N:=15023997517869147225697) (F:=15023997517869147225696) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,5,5,15023997517869147225696,7511998758934573612848,7511998758934573612847,true),(3,1,2,11405151570944116478032,11222280327554441733019,8519157964127237592404,true),(1567,1,2,940578686654803076513,11110198576566556931875,695554959536705243967,true),(99872351081346703,1,2,14096378986531268229717,9081748103332283717423,8521018655156197153611,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p268,⟨p273,trivial⟩⟩⟩⟩
lemma p275:P 17209000114694361167907636316402600711:=nm1 (N:=17209000114694361167907636316402600711) (F:=17209000114694361167907636316402600710) (R:=1) (t0:=0) (bases:=[3,2,5]) (ws:=[(2,1,3,17209000114694361167907636316402600710,8604500057347180583953818158201300355,8604500057347180583953818158201300354,true),(3,1,2,5477143168681738780444687992078520299,9646952353568994518456861546908893707,3070354978778327469710076764419061835,true),(5,1,5,11244122231148576676360619546374048949,13668306798071337252282826906364591799,8930682277067478886397657854777185341,true),(7,1,2,477649842457957532138937146948645907,11833858606865289175279314519795760056,328458403252171738154383754863687385,true),(73,1,2,1341299133690427242400883798604487954,3975262251780661902552560773578507053,309838792432384014603341910209326628,true),(74718471571,1,2,9472046987138295996746130319525851583,11873518841068643094229503867829983210,6535331955122802556270661773333581629,true),(15023997517869147225697,1,2,8559607952725107331630109472043677995,1356064519214537699689676386098593367,674494773997115393028187205333420627,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p7,⟨p264,⟨p267,⟨p274,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p276:P 115963:=sm (p:=115963) (fuel:=170) (by decide +kernel)
lemma p277:P 1391557:=nm1 (N:=1391557) (F:=1391556) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,1391556,695778,695777,true),(3,1,3,1361045,10170,9947,true),(115963,1,2,4096,245349,722,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p276,trivial⟩⟩⟩
lemma p278:P 249749:=sm (p:=249749) (fuel:=250) (by decide +kernel)
lemma p279:P 267637:=sm (p:=267637) (fuel:=259) (by decide +kernel)
lemma p280:P 133684146227:=nm1 (N:=133684146227) (F:=133684146226) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,133684146226,66842073113,66842073112,true),(249749,1,2,54855574823,51515425618,21138694185,true),(267637,1,2,72592543794,89741882042,48731219715,true)]) (by decide +kernel) ⟨p3,⟨p278,⟨p279,trivial⟩⟩⟩
lemma p281:P 372058218942410879:=nm1 (N:=372058218942410879) (F:=372058218942410878) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,372058218942410878,186029109471205439,186029109471205438,true),(1391557,1,2,250402787285591383,132199943795862275,88973264720719231,true),(133684146227,1,2,368556833958257322,130812411822310244,129581355522042237,true)]) (by decide +kernel) ⟨p3,⟨p277,⟨p280,trivial⟩⟩⟩
lemma p282:P 10867:=sm (p:=10867) (fuel:=52) (by decide +kernel)
lemma p283:P 1630051:=nm1 (N:=1630051) (F:=1630050) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1630050,815025,815024,true),(3,1,2,32575,1619192,32357,true),(5,2,2,65794,835106,33707,true),(10867,1,2,553881,294853,100189,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p282,trivial⟩⟩⟩⟩
lemma p284:P 443203:=sm (p:=443203) (fuel:=333) (by decide +kernel)
lemma p285:P 44320301:=nm1 (N:=44320301) (F:=44320300) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,44320300,22160150,22160149,true),(5,2,2,8489184,40900183,7834088,true),(443203,1,2,14934766,7216515,2431774,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p284,trivial⟩⟩⟩
lemma p286:P 88640603:=nm1 (N:=88640603) (F:=88640602) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,88640602,44320301,44320300,true),(44320301,1,2,4,29546868,1,true)]) (by decide +kernel) ⟨p3,⟨p285,trivial⟩⟩
lemma p287:P 16132589747:=nm1 (N:=16132589747) (F:=16132589746) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,16132589746,8066294873,8066294872,true),(7,1,2,12707449407,12479330911,9829820795,true),(13,1,3,5194796657,163551066,52664485,true),(88640603,1,2,4292341717,4192154030,1115391757,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p40,⟨p286,trivial⟩⟩⟩⟩
lemma p288:P 12517345367651058173:=nm1 (N:=12517345367651058173) (F:=12517345367651058172) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,12517345367651058172,6258672683825529086,6258672683825529085,true),(7,1,2,6829849888972729485,5326591161766748954,2906352504166992195,true),(17,1,2,10052851091219056279,2115331095363603236,1698851304787965859,true),(1630051,1,2,11173335986036017506,3507959041214654293,3131303310847238468,true),(16132589747,1,2,6257878384541757168,6019786610168199870,3009511314170493493,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p21,⟨p283,⟨p287,trivial⟩⟩⟩⟩⟩
lemma p289:P 130401074254508120009389173138717793877:=nm1 (N:=130401074254508120009389173138717793877) (F:=130401074254508120009389173138717793876) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,130401074254508120009389173138717793876,65200537127254060004694586569358896938,65200537127254060004694586569358896937,true),(7,1,2,40842476676250698958697197142656621752,90892098928080926972605742669389775084,28468004974255641402604085396754805479,true),(372058218942410879,1,2,126176965195286189111247476711510399184,48418629021483127025270739395845298235,46850194323732298638484880986984705252,true),(12517345367651058173,1,2,123022508601726784161135688415495584605,64280846906067100474207815984750621057,60643603487450056541569044386465703151,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p281,⟨p288,trivial⟩⟩⟩⟩
lemma p290:P 4651:=sm (p:=4651) (fuel:=34) (by decide +kernel)
lemma p291:P 634343:=sm (p:=634343) (fuel:=398) (by decide +kernel)
lemma p292:P 83733277:=nm1 (N:=83733277) (F:=83733276) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,83733276,41866638,41866637,true),(3,1,2,9760264,80479855,9381032,true),(11,1,2,70159204,58925310,49372877,true),(634343,1,2,8790258,53600895,5626982,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p291,trivial⟩⟩⟩⟩
lemma p293:P 137:=sm (p:=137) (fuel:=6) (by decide +kernel)
lemma p294:P 173:=sm (p:=173) (fuel:=7) (by decide +kernel)
lemma p295:P 15359:=sm (p:=15359) (fuel:=62) (by decide +kernel)
lemma p296:P 628997:=sm (p:=628997) (fuel:=397) (by decide +kernel)
lemma p297:P 1559:=sm (p:=1559) (fuel:=20) (by decide +kernel)
lemma p298:P 596119:=sm (p:=596119) (fuel:=386) (by decide +kernel)
lemma p299:P 10730143:=nm1 (N:=10730143) (F:=10730142) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,10730142,5365071,5365070,true),(3,2,2,6545330,1394937,850904,true),(596119,1,2,262144,4500968,109961,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p298,trivial⟩⟩⟩
lemma p300:P 334565858741:=nm1 (N:=334565858741) (F:=334565858740) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,334565858740,167282929370,167282929369,true),(5,1,3,275513838192,276093913309,227362391498,true),(1559,1,2,135446171946,282129746850,114217853389,true),(10730143,1,2,180834687592,233566291740,126243865879,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p297,⟨p299,trivial⟩⟩⟩⟩
lemma p301:P 1532109484594944970195820861:=nm1 (N:=1532109484594944970195820861) (F:=1532109484594944970195820860) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1532109484594944970195820860,766054742297472485097910430,766054742297472485097910429,true),(5,1,2,171539518550772051571840583,391295957488698797466418100,43810655069615005769219459,true),(137,1,2,157424427243334412381484782,1118259753055969586287915972,114901319327482623263881071,true),(173,1,2,1485202467920943754100649363,123266050128526208967657238,119492140543829858308586855,true),(15359,1,2,1082713960623572927071911720,1435742999625226095513603968,1014613515020939795392436331,true),(628997,1,2,853613033758781019680422056,1234525758271969553110048282,687814603569599497353094169,true),(334565858741,1,2,1174734236011453307277017950,1045397909262500649552484380,801551538328950929855052679,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p293,⟨p294,⟨p295,⟨p296,⟨p300,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p302:P 8353380505871466795934386434785147335659:=nm1 (N:=8353380505871466795934386434785147335659) (F:=8353380505871466795934386434785147335658) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,8353380505871466795934386434785147335658,4176690252935733397967193217392573667829,4176690252935733397967193217392573667828,true),(7,1,2,6930213536613027720067845771359885249973,8048379171000757404617000347402791497918,6677175335118395946933026260981400320005,true),(4651,1,2,2060363763615161913381238239657186942899,446184255754246282260118739013618461365,110051478177665345649336157391148201291,true),(83733277,1,2,7306513983586689992991743026710210700684,6842157870807391996811554825658059857058,5984681546090601726525694549383239919007,true),(1532109484594944970195820861,1,2,7117979180279318187380519056498982499479,3168819590232779582304561254499054847843,2700175318661011028736567819997627395267,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p290,⟨p292,⟨p301,trivial⟩⟩⟩⟩⟩
lemma p303:P 97:=sm (p:=97) (fuel:=5) (by decide +kernel)
lemma p304:P 47:=sm (p:=47) (fuel:=3) (by decide +kernel)
lemma p305:P 379:=sm (p:=379) (fuel:=10) (by decide +kernel)
lemma p306:P 10117801:=nm1 (N:=10117801) (F:=10117800) (R:=1) (t0:=0) (bases:=[13,2]) (ws:=[(2,3,13,10117800,5058900,5058899,true),(3,2,2,3122636,2331721,719634,true),(5,2,2,7743563,3204868,2452815,true),(7,1,2,7973949,4520211,3562427,true),(11,1,2,314301,7571418,235199,true),(73,1,2,2502842,2047382,506461,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p7,⟨p5,⟨p264,trivial⟩⟩⟩⟩⟩⟩
lemma p307:P 593:=sm (p:=593) (fuel:=12) (by decide +kernel)
lemma p308:P 178933:=sm (p:=178933) (fuel:=212) (by decide +kernel)
lemma p309:P 1073599:=nm1 (N:=1073599) (F:=1073598) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1073598,536799,536798,true),(3,1,2,68393,335068,21345,true),(178933,1,2,64,1005434,59,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p308,trivial⟩⟩⟩
lemma p310:P 87539:=sm (p:=87539) (fuel:=148) (by decide +kernel)
lemma p311:P 422089:=sm (p:=422089) (fuel:=325) (by decide +kernel)
lemma p312:P 221695493827:=nm1 (N:=221695493827) (F:=221695493826) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,221695493826,110847746913,110847746912,true),(3,1,2,127690206439,179132091680,103174915157,true),(87539,1,2,168534454316,115349942174,87689827267,true),(422089,1,2,114100841779,217502408824,111942771173,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p310,⟨p311,trivial⟩⟩⟩⟩
lemma p313:P 49117120848311405945773:=nm1 (N:=49117120848311405945773) (F:=49117120848311405945772) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,49117120848311405945772,24558560424155702972886,24558560424155702972885,true),(3,1,2,6083930750525531791019,14344396699261958051584,1776779963261568607707,true),(29,1,2,44592674903145082979456,11668364578669352293417,10593527864039368757358,true),(593,1,2,41864532382506961649012,1798010594552830138332,1532518019372777493887,true),(1073599,1,2,4321587767889185442803,33296828896705028066759,2929633618263000718129,true),(221695493827,1,2,48226078205571842573280,5675957370903379834542,5572988793582530544629,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p73,⟨p307,⟨p309,⟨p312,trivial⟩⟩⟩⟩⟩⟩
lemma p314:P 22325499523790533357256730949921848779:=nm1 (N:=22325499523790533357256730949921848779) (F:=22325499523790533357256730949921848778) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,22325499523790533357256730949921848778,11162749761895266678628365474960924389,11162749761895266678628365474960924388,true),(13,1,2,16320202968823706820155356591655332875,8670804602322683865211021461059601980,6338460237457243726396280492339585061,true),(47,1,2,16725235509360862819142295903334011961,2834448539854055757693815050776359455,2123438237863630952448917407396843381,true),(97,1,2,17690142068813962316926507351115273335,5806005159707006178362573416077474350,4600526676593948305685714514085844281,true),(379,1,2,9598470052619876705358236978651711609,8915273232552997624084233363821174156,3832970592321803803867731410187581693,true),(10117801,1,2,17036962747069317913081193210360962638,11727258155524751021886620228178819119,8949267186968523813913329644172620838,true),(49117120848311405945773,1,2,6584807315908036962041186592092457936,1149060960742489810466330799395041874,338910446893186164427329608646334791,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p304,⟨p303,⟨p305,⟨p306,⟨p313,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p315:P 7172379279011041908485726411895692826136657:=nm1 (N:=7172379279011041908485726411895692826136657) (F:=7172379279011041908485726411895692826136656) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,4,5,7172379279011041908485726411895692826136656,3586189639505520954242863205947846413068328,3586189639505520954242863205947846413068327,true),(3,2,2,5840272845542612546381709793675383407516066,444035477822809787368005539406769806206863,361565980089060285403117405077013148998542,true),(23,1,2,5026947567536425283562111293567162604247056,5706590894004036673659492490634185279825073,3999611857879126993558326688046773903503102,true),(97,1,2,2565511795451987085792632389651683536029576,1370838655823221860293532583458330427426553,490339760958785765832184677429305598886382,true),(22325499523790533357256730949921848779,1,2,3299080563684573369326626343644894454076054,4498166591180560970140061069074457526346300,2069022481369007789506812236437538498358907,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p44,⟨p303,⟨p314,trivial⟩⟩⟩⟩⟩
lemma p316:P 5711:=sm (p:=5711) (fuel:=38) (by decide +kernel)
lemma p317:P 958901:=sm (p:=958901) (fuel:=490) (by decide +kernel)
lemma p318:P 11506813:=nm1 (N:=11506813) (F:=11506812) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,11506812,5753406,5753405,true),(3,1,2,773243,3577856,240427,true),(958901,1,2,4096,5375466,1913,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p317,trivial⟩⟩⟩
lemma p319:P 11574631:=nm1 (N:=11574631) (F:=11574630) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,11574630,5787315,5787314,true),(3,3,2,7696550,1292693,859576,true),(5,1,2,11063933,9052322,8652913,true),(163,1,2,3317247,3774470,1081749,true),(263,1,2,11314694,5153765,5038024,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p224,⟨p241,trivial⟩⟩⟩⟩⟩
lemma p320:P 269719:=sm (p:=269719) (fuel:=260) (by decide +kernel)
lemma p321:P 8017:=sm (p:=8017) (fuel:=45) (by decide +kernel)
lemma p322:P 1186517:=nm1 (N:=1186517) (F:=1186516) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1186516,593258,593257,true),(37,1,2,556929,1002451,470531,true),(8017,1,2,830596,623728,436627,true)]) (by decide +kernel) ⟨p3,⟨p38,⟨p321,trivial⟩⟩⟩
lemma p323:P 7119103:=nm1 (N:=7119103) (F:=7119102) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,7119102,3559551,3559550,true),(3,1,3,2839254,3799650,1515383,true),(1186517,1,2,64,1243018,11,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p322,trivial⟩⟩⟩
lemma p324:P 327511:=sm (p:=327511) (fuel:=286) (by decide +kernel)
lemma p325:P 34716167:=nm1 (N:=34716167) (F:=34716166) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,34716166,17358083,17358082,true),(53,1,2,17756202,27102403,13862006,true),(327511,1,2,29555185,2528248,2152393,true)]) (by decide +kernel) ⟨p3,⟨p51,⟨p324,trivial⟩⟩⟩
lemma p326:P 11332285502031579038231:=nm1 (N:=11332285502031579038231) (F:=11332285502031579038230) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,11332285502031579038230,5666142751015789519115,5666142751015789519114,true),(5,1,2,2079633746607845387249,6722213649914258651164,1233620733943156553241,true),(17,1,2,6468110849128173234536,1496798280587813147297,854325210557993848874,true),(269719,1,2,5818639928030270512327,1747154966564005133902,897088733520101117221,true),(7119103,1,2,6032739512485384632620,11145539319594502190842,5933325226338782546187,true),(34716167,1,2,10101751035836474628625,7045323867754019084073,6280296032616605211721,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p21,⟨p320,⟨p323,⟨p325,trivial⟩⟩⟩⟩⟩⟩
lemma p327:P 484444074457660685608612982427878788343258047:=nm1 (N:=484444074457660685608612982427878788343258047) (F:=484444074457660685608612982427878788343258046) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,484444074457660685608612982427878788343258046,242222037228830342804306491213939394171629023,242222037228830342804306491213939394171629022,true),(3,1,3,38001764228670292127269361723406519506790032,148814103409663464493781206901490756278822671,11673583742367030084507165979419809007242400,true),(17,1,2,276763119637078870150223468061883070910018567,252406034307296107713518795733617314773480863,144199681972198716723292507653465128423249031,true),(19,1,2,95750598019409738765498949724908490756903439,440180162316433904766616344362864969219515721,87001815070736283244799372955311732490557251,true),(29,1,2,7729319278982275482357085375245502932322954,346066649532981592729537853115691332724150596,5521503445041835839141891027548975381213021,true),(5711,1,2,387148743167104655965717674466660844937868197,415212001859477890342669803529700339124228697,331821180489727443014678013315554514854478013,true),(11506813,1,2,169896367337499126993935909314889501304860876,230786233927249697840796845750215824389729948,80937604241805750706408212035404243112719117,true),(11574631,1,2,78011714758524333226440033827207413971551276,299312032290450352881937438508073633979832169,48199257908102581434282821981980593071832542,true),(11332285502031579038231,1,2,369270049776370312977927644427447366350653289,97872346048233640161889732993989045963607208,74603711764710720198005200848495897645694849,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p42,⟨p73,⟨p316,⟨p318,⟨p319,⟨p326,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma p328:P 36269:=sm (p:=36269) (fuel:=95) (by decide +kernel)
lemma p329:P 761:=sm (p:=761) (fuel:=14) (by decide +kernel)
lemma p330:P 13049:=sm (p:=13049) (fuel:=57) (by decide +kernel)
lemma p331:P 7150853:=nm1 (N:=7150853) (F:=7150852) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,7150852,3575426,3575425,true),(137,1,2,5568871,3081992,2400163,true),(13049,1,2,4164229,3316734,1931467,true)]) (by decide +kernel) ⟨p3,⟨p293,⟨p330,trivial⟩⟩⟩
lemma p332:P 357542651:=nm1 (N:=357542651) (F:=357542650) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,357542650,178771325,178771324,true),(5,2,2,261279714,264619933,193375028,true),(7150853,1,2,244099530,102594680,70042869,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p331,trivial⟩⟩⟩
lemma p333:P 15319:=sm (p:=15319) (fuel:=62) (by decide +kernel)
lemma p334:P 1194883:=nm1 (N:=1194883) (F:=1194882) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1194882,597441,597440,true),(3,1,2,328545,687073,188917,true),(13,1,2,876174,627367,460030,true),(15319,1,2,397455,100956,33581,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p333,trivial⟩⟩⟩⟩
lemma p335:P 2537931493:=nm1 (N:=2537931493) (F:=2537931492) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,2,2,2537931492,1268965746,1268965745,true),(3,2,5,2138792492,133046333,112122214,true),(59,1,2,2194036909,1549807893,1339805951,true),(1194883,1,2,428416797,2248423812,379546307,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p114,⟨p334,trivial⟩⟩⟩⟩
lemma p336:P 3331:=sm (p:=3331) (fuel:=29) (by decide +kernel)
lemma p337:P 829:=sm (p:=829) (fuel:=14) (by decide +kernel)
lemma p338:P 13997:=sm (p:=13997) (fuel:=59) (by decide +kernel)
lemma p339:P 93089:=sm (p:=93089) (fuel:=153) (by decide +kernel)
lemma p340:P 19442869589827:=nm1 (N:=19442869589827) (F:=19442869589826) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,19442869589826,9721434794913,9721434794912,true),(3,2,2,3341486366539,18329040800980,3150061757357,true),(829,1,2,17056603329678,825518994782,724201228119,true),(13997,1,2,7631021304065,6451758560507,2532214023061,true),(93089,1,2,7220398174774,7575775005932,2813376480905,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p337,⟨p338,⟨p339,trivial⟩⟩⟩⟩⟩
lemma p341:P 388585191622282423:=nm1 (N:=388585191622282423) (F:=388585191622282422) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,388585191622282422,194292595811141211,194292595811141210,true),(3,1,3,194531205454079272,323741456470922665,162069520765383218,true),(3331,1,2,379732461718986061,386071926028993929,377276453226462893,true),(19442869589827,1,2,263347039391106578,368349404907287053,249633098057171460,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p336,⟨p340,trivial⟩⟩⟩⟩
lemma p342:P 1073343288867275812726246546711509446117:=nm1 (N:=1073343288867275812726246546711509446117) (F:=1073343288867275812726246546711509446116) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1073343288867275812726246546711509446116,536671644433637906363123273355754723058,536671644433637906363123273355754723057,true),(761,1,2,208399610264064054637816015607693600260,67527789479094661704160397156762980029,13111150137518826270906045077396332030,true),(357542651,1,2,261387366959684860246311191199899736529,561805670438267722383413271025634203816,136814480941928964412663050004438572691,true),(2537931493,1,2,634454563112975955858549400565749219975,172278995109919508106206177562073086653,101834329901439744596313763378863697513,true),(388585191622282423,1,2,263822622761162728308013858070658963223,592575549543884012416311800860070910862,145652222626545326181956832127260816439,true)]) (by decide +kernel) ⟨p3,⟨p329,⟨p332,⟨p335,⟨p341,trivial⟩⟩⟩⟩⟩
lemma p343:P 622865403902835623228291776042875777619479569:=nm1 (N:=622865403902835623228291776042875777619479569) (F:=622865403902835623228291776042875777619479568) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,622865403902835623228291776042875777619479568,311432701951417811614145888021437888809739784,311432701951417811614145888021437888809739783,true),(36269,1,2,198136492116382440944740377295145418032620329,466803878685923727305467106254951816641113127,148492567494691774095808794414183550035811495,true),(1073343288867275812726246546711509446117,1,2,29796890551410069318738130738827017324427120,539244420804464139620218702320070930894760334,25796595679402420422055647117994418330047105,true)]) (by decide +kernel) ⟨p3,⟨p328,⟨p342,trivial⟩⟩⟩
lemma p344:P 1291:=sm (p:=1291) (fuel:=18) (by decide +kernel)
lemma p345:P 1005101:=nm1 (N:=1005101) (F:=1005100) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,1005100,502550,502549,true),(5,2,3,211989,497776,104987,true),(19,1,2,369163,52000,19099,true),(23,2,2,313214,838618,261333,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p42,⟨p44,trivial⟩⟩⟩⟩
lemma p346:P 12061213:=nm1 (N:=12061213) (F:=12061212) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,12061212,6030606,6030605,true),(3,1,2,222565,11987024,221195,true),(1005101,1,2,4096,7490028,2543,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p345,trivial⟩⟩⟩
lemma p347:P 434203669:=nm1 (N:=434203669) (F:=434203668) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,2,2,434203668,217101834,217101833,true),(3,2,5,353789554,316273817,257700200,true),(12061213,1,2,115297034,182336570,48417061,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p346,trivial⟩⟩⟩
lemma p348:P 18236554099:=nm1 (N:=18236554099) (F:=18236554098) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,18236554098,9118277049,9118277048,true),(3,1,2,13590193202,1548786965,1154182636,true),(7,1,2,4824671668,786377977,208044542,true),(434203669,1,2,3036973245,7373710635,1227960161,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p347,trivial⟩⟩⟩⟩
lemma p349:P 366882995363683:=nm1 (N:=366882995363683) (F:=366882995363682) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,366882995363682,183441497681841,183441497681840,true),(3,1,3,313347320949719,17845224804654,15241244361137,true),(7,1,2,38745644340418,311576514259079,32904857839874,true),(479,1,2,284845543642061,69773424861955,54171627978753,true),(18236554099,1,2,78713326283593,49278254624626,10572458751077,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p45,⟨p348,trivial⟩⟩⟩⟩⟩
lemma p350:P 386279:=sm (p:=386279) (fuel:=311) (by decide +kernel)
lemma p351:P 461:=sm (p:=461) (fuel:=11) (by decide +kernel)
lemma p352:P 417702881:=nm1 (N:=417702881) (F:=417702880) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,5,3,417702880,208851440,208851439,true),(5,1,2,116874487,127125746,35570155,true),(7,1,2,394933490,177934383,168235006,true),(461,1,2,279613149,272387086,182337767,true),(809,1,2,65654469,252136568,39630783,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p351,⟨p0,trivial⟩⟩⟩⟩⟩
lemma p353:P 650327:=sm (p:=650327) (fuel:=403) (by decide +kernel)
lemma p354:P 13006541:=nm1 (N:=13006541) (F:=13006540) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,13006540,6503270,6503269,true),(5,1,2,189506,3359923,48954,true),(650327,1,2,1048576,5563995,448564,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p353,trivial⟩⟩⟩
lemma p355:P 78689573051:=nm1 (N:=78689573051) (F:=78689573050) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,78689573050,39344786525,39344786524,true),(5,2,2,70292091123,25719927041,22975184451,true),(11,2,2,25876625419,52740427227,17343394135,true),(13006541,1,2,20371860484,38068695217,9855564310,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p5,⟨p354,trivial⟩⟩⟩⟩
lemma p356:P 2513917078277987490666376303:=nm1 (N:=2513917078277987490666376303) (F:=2513917078277987490666376302) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,2513917078277987490666376302,1256958539138993745333188151,1256958539138993745333188150,true),(3,2,3,398958716933750608086956569,2380930839300070621304057446,377853796755230724438186209,true),(11,1,2,2291953599404970556340376631,1521787452047422461900410058,1387422941825340000026264213,true),(386279,1,2,166155455724992795527043235,1561894761297051137824525270,103232257778191160758609093,true),(417702881,1,2,1010786266299630560356680870,822843065540430259464812129,330845626196180667096416700,true),(78689573051,1,2,207144230515929825753277163,785104672506577120489994504,64691832784013762995599649,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p350,⟨p352,⟨p355,trivial⟩⟩⟩⟩⟩⟩
lemma p357:P 11907066352569393997245161188569061984430981591:=nm1 (N:=11907066352569393997245161188569061984430981591) (F:=11907066352569393997245161188569061984430981590) (R:=1) (t0:=0) (bases:=[17,2]) (ws:=[(2,1,17,11907066352569393997245161188569061984430981590,5953533176284696998622580594284530992215490795,5953533176284696998622580594284530992215490794,true),(5,1,2,3528592615192633263813849449932718837339564690,2961493891704181031158672602414651545588112390,877622175503415082230193348562135257610411299,true),(1291,1,2,212607199469326624515642166281421489654861169,6414344462085719428083856673587779990171846932,114531637948028419051999617487826769726164825,true),(366882995363683,1,2,3523135022611382401816717215559164927169969467,8432944939626834735889968342737485852153460105,2495190904360888412194970393020752549182290719,true),(2513917078277987490666376303,1,2,1561637860330254838445759956347058629038980846,8970608749425876282744568330720010290639339031,1176515007014331285171706012148608817721608134,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p344,⟨p349,⟨p356,trivial⟩⟩⟩⟩⟩
lemma p358:P 431:=sm (p:=431) (fuel:=10) (by decide +kernel)
lemma p359:P 132893:=sm (p:=132893) (fuel:=182) (by decide +kernel)
lemma p360:P 98047:=sm (p:=98047) (fuel:=157) (by decide +kernel)
lemma p361:P 3921881:=nm1 (N:=3921881) (F:=3921880) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,3921880,1960940,1960939,true),(5,1,2,1312169,1341802,448935,true),(98047,1,2,523783,1234207,164833,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p360,trivial⟩⟩⟩
lemma p362:P 1289:=sm (p:=1289) (fuel:=18) (by decide +kernel)
lemma p363:P 30931:=sm (p:=30931) (fuel:=88) (by decide +kernel)
lemma p364:P 797401181:=nm1 (N:=797401181) (F:=797401180) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,797401180,398700590,398700589,true),(5,1,2,583443057,325875167,238436571,true),(1289,1,2,589276421,621694992,459430219,true),(30931,1,2,632089667,31699824,25128043,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p362,⟨p363,trivial⟩⟩⟩⟩
lemma p365:P 87714129911:=nm1 (N:=87714129911) (F:=87714129910) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,87714129910,43857064955,43857064954,true),(5,1,2,80640464301,68777251045,63230741309,true),(11,1,2,75455883182,75454696747,64909733346,true),(797401181,1,2,45793216300,8281668811,4323639208,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p5,⟨p364,trivial⟩⟩⟩⟩
lemma p366:P 2269:=sm (p:=2269) (fuel:=24) (by decide +kernel)
lemma p367:P 42641:=sm (p:=42641) (fuel:=103) (by decide +kernel)
lemma p368:P 5805145741:=nm1 (N:=5805145741) (F:=5805145740) (R:=1) (t0:=0) (bases:=[2,7,3]) (ws:=[(2,2,2,5805145740,2902572870,2902572869,true),(3,1,7,5500300893,2036663529,1929712487,true),(5,1,3,1698284976,2674174962,782325089,true),(2269,1,2,5189879016,4096274508,3662124959,true),(42641,1,2,3987882237,1046282850,718750739,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p366,⟨p367,trivial⟩⟩⟩⟩⟩
lemma p369:P 58051457411:=nm1 (N:=58051457411) (F:=58051457410) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,58051457410,29025728705,29025728704,true),(5,1,2,19268621493,3282340132,1089484613,true),(5805145741,1,2,1024,32742610876,577,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p368,trivial⟩⟩⟩
lemma p370:P 1044926233399:=nm1 (N:=1044926233399) (F:=1044926233398) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1044926233398,522463116699,522463116698,true),(3,2,3,418203784627,905524971856,362412157145,true),(58051457411,1,2,262144,118311210040,29681,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p369,trivial⟩⟩⟩
lemma p371:P 5098604703837213409:=nm1 (N:=5098604703837213409) (F:=5098604703837213408) (R:=1) (t0:=0) (bases:=[19,3,2]) (ws:=[(2,5,19,5098604703837213408,2549302351918606704,2549302351918606703,true),(3,1,3,1240388059185395965,4685142017442081420,1139800896831494831,true),(7,1,2,878388055794727341,3316340275033455868,571339387097030191,true),(53,1,2,3364744091480863237,4235565885446130194,2795195178870606887,true),(137,1,2,421955956083111893,839191729723019559,69450755495090603,true),(1044926233399,1,2,1512637471466807664,4049905094507400742,1201512679974142105,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p51,⟨p293,⟨p370,trivial⟩⟩⟩⟩⟩⟩
lemma p372:P 35562964124004702618071344164720007214694406459:=nm1 (N:=35562964124004702618071344164720007214694406459) (F:=35562964124004702618071344164720007214694406458) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,35562964124004702618071344164720007214694406458,17781482062002351309035672082360003607347203229,17781482062002351309035672082360003607347203228,true),(3,1,3,21924436296719901087154927006784279515067170592,4546175942428267176972139052645242566542411955,2802700711220275004418019011622341807834924356,true),(59,1,2,7558598368153612784234448659773275119890534462,3674004509533438885245738561637930561549074276,780877667944549353841502786167121716353870665,true),(431,1,2,33883878833997235920784166402319053651333122473,8321925609386164189238380469819173234242923874,7929010586146441512916118968404707913396793853,true),(132893,1,2,28836050866876848317238235423897687796822621182,5449581812881592626470041057418634136933926944,4418766045808577322321455248334387099558405357,true),(3921881,1,2,9796700112704880517078768756091146095216500757,1941133365806855103046214393547803482893900088,534733308429122402656276358880144610244823853,true),(87714129911,1,2,4553001259994855995806479557616465391254970484,11358607998283740285721157178849886078545485559,1454202645978708410531339383447416447946681244,true),(5098604703837213409,1,2,4181612177944598134445055609683205485074499604,12259377206572089832769379388989680312614222092,1441498544448254700680855569817095806580252025,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p114,⟨p358,⟨p359,⟨p361,⟨p365,⟨p371,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p373:P 3637:=sm (p:=3637) (fuel:=30) (by decide +kernel)
lemma p374:P 50107472729:=nm1 (N:=50107472729) (F:=50107472728) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,50107472728,25053736364,25053736363,true),(31,1,2,41074384311,17645990769,14464872541,true),(73,1,2,23997697837,5127247957,2455564819,true),(761,1,2,44539259942,20270675134,18018088317,true),(3637,1,2,32393440461,38019219296,24578635671,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p264,⟨p329,⟨p373,trivial⟩⟩⟩⟩⟩
lemma p375:P 100214945459:=nm1 (N:=100214945459) (F:=100214945458) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,100214945458,50107472729,50107472728,true),(50107472729,1,2,4,33404981820,1,true)]) (by decide +kernel) ⟨p3,⟨p374,trivial⟩⟩
lemma p376:P 39451:=sm (p:=39451) (fuel:=99) (by decide +kernel)
lemma p377:P 6217:=sm (p:=6217) (fuel:=39) (by decide +kernel)
lemma p378:P 30886057:=nm1 (N:=30886057) (F:=30886056) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,30886056,15443028,15443027,true),(3,3,2,24919495,22579558,18217643,true),(23,1,2,2074521,2782428,186887,true),(6217,1,2,17790816,9681002,5576397,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p44,⟨p377,trivial⟩⟩⟩⟩
lemma p379:P 12184858347071:=nm1 (N:=12184858347071) (F:=12184858347070) (R:=1) (t0:=0) (bases:=[7,3,2]) (ws:=[(2,1,7,12184858347070,6092429173535,6092429173534,true),(5,1,3,11846314135976,8808534122882,8563797733619,true),(39451,1,2,664255274525,1175382835485,64075775509,true),(30886057,1,2,8316748785655,6274318142251,4282522316143,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p376,⟨p378,trivial⟩⟩⟩⟩
lemma p380:P 9511:=sm (p:=9511) (fuel:=49) (by decide +kernel)
lemma p381:P 2953:=sm (p:=2953) (fuel:=27) (by decide +kernel)
lemma p382:P 1009927:=nm1 (N:=1009927) (F:=1009926) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1009926,504963,504962,true),(3,2,2,910193,33244,29961,true),(19,1,2,823056,372767,303792,true),(2953,1,2,414348,288139,118216,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p42,⟨p381,trivial⟩⟩⟩⟩
lemma p383:P 3753751:=nm1 (N:=3753751) (F:=3753750) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,3753750,1876875,1876874,true),(3,1,3,3558355,2567632,2433977,true),(5,4,2,2725808,1029106,747291,true),(7,1,2,1159257,671786,207465,true),(11,1,2,1958784,995707,519580,true),(13,1,3,2702349,686641,494317,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p7,⟨p5,⟨p40,trivial⟩⟩⟩⟩⟩⟩
lemma p384:P 43916620631639866447:=nm1 (N:=43916620631639866447) (F:=43916620631639866446) (R:=1) (t0:=0) (bases:=[3,2,5]) (ws:=[(2,1,3,43916620631639866446,21958310315819933223,21958310315819933222,true),(3,1,2,10208798141051075287,40513687917956174684,9417757012159032809,true),(7,1,5,29636404774161467011,16260483516460847534,10973118249682128437,true),(29,1,2,36848173827965451227,38563663999519025494,32356783697372336469,true),(9511,1,2,25504314709667502545,8444911228228469006,4904331675847826929,true),(1009927,1,2,23067130971118470645,8974505972859232322,4713844136902544361,true),(3753751,1,2,28985008674035291452,9187870628781870097,6064002786209200118,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p73,⟨p380,⟨p382,⟨p383,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p385:P 29391777250648662832766413818267739008778362066641:=nm1 (N:=29391777250648662832766413818267739008778362066641) (F:=29391777250648662832766413818267739008778362066640) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,29391777250648662832766413818267739008778362066640,14695888625324331416383206909133869504389181033320,14695888625324331416383206909133869504389181033319,true),(5,1,2,6528865360155716066185386118362790829768171597248,25225546185585056647429228085883846524149085252071,5603410548385253101323320444818186755653265211096,true),(13,1,2,23535618993532133801148512589203206633157268869859,28548098909610950457310496475847398485755716086107,22860039159811100788525461488329606250774927745605,true),(17,1,2,3212339844981460957553448860765076572906690861651,24189724252076435603250000833808150771555340895007,2643787559744947952117465580297864464967204330589,true),(31,1,2,16953131428404984461290698698880974073636659310166,24647274276053313875984687414366042739206801800445,14216509488028847423744021949364911853114225022464,true),(100214945459,1,2,9782841282996480074712927171608201897217735422354,9968394544008129350847550710118364981967486602043,3317908299273307683385584280147003161768403722058,true),(12184858347071,1,2,18188670235954113387427428066310096712639777052128,3245641146804447206160903642217737259050367881023,2008517416964541446228137509686388688029544529120,true),(43916620631639866447,1,2,27057924072553899759453280805068728721516168380542,28499389406804253013641101783950619311633655407617,26236396258291520225381636273199161885888187392956,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p40,⟨p21,⟨p84,⟨p375,⟨p379,⟨p384,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p386:P 3217:=sm (p:=3217) (fuel:=28) (by decide +kernel)
lemma p387:P 139459:=sm (p:=139459) (fuel:=187) (by decide +kernel)
lemma p388:P 558209:=sm (p:=558209) (fuel:=374) (by decide +kernel)
lemma p389:P 3251:=sm (p:=3251) (fuel:=29) (by decide +kernel)
lemma p390:P 19333:=sm (p:=19333) (fuel:=70) (by decide +kernel)
lemma p391:P 125703167:=nm1 (N:=125703167) (F:=125703166) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,125703166,62851583,62851582,true),(3251,1,2,145619,35535242,41165,true),(19333,1,2,38903302,12745407,3944518,true)]) (by decide +kernel) ⟨p3,⟨p389,⟨p390,trivial⟩⟩⟩
lemma p392:P 7039377353:=nm1 (N:=7039377353) (F:=7039377352) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,7039377352,3519688676,3519688675,true),(7,1,2,2579735492,4429979184,1623463831,true),(125703167,1,2,316150209,4182689753,187851591,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p391,trivial⟩⟩⟩
lemma p393:P 1196694150011:=nm1 (N:=1196694150011) (F:=1196694150010) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1196694150010,598347075005,598347075004,true),(5,1,2,575856140439,99447190087,47854562555,true),(17,1,2,210678825872,652969633030,114955751739,true),(7039377353,1,2,7763350498,461321372508,2992744225,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p21,⟨p392,trivial⟩⟩⟩⟩
lemma p394:P 804178468807393:=nm1 (N:=804178468807393) (F:=804178468807392) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,5,5,804178468807392,402089234403696,402089234403695,true),(3,1,2,2305877942180,267290863621737,766422044954,true),(7,1,2,128028505946664,210876657426855,33572427560048,true),(1196694150011,1,2,261430550424752,358616003306134,116582553216681,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p393,trivial⟩⟩⟩⟩
lemma p395:P 12227:=sm (p:=12227) (fuel:=55) (by decide +kernel)
lemma p396:P 773:=sm (p:=773) (fuel:=14) (by decide +kernel)
lemma p397:P 1789:=sm (p:=1789) (fuel:=21) (by decide +kernel)
lemma p398:P 42468766871:=nm1 (N:=42468766871) (F:=42468766870) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,42468766870,21234383435,21234383434,true),(5,1,2,5961542389,15110587569,2121144901,true),(37,1,2,19399486478,4724910288,2158311625,true),(83,1,2,17523657164,37955855472,15661518985,true),(773,1,2,34569756984,19201048258,15629735003,true),(1789,1,2,6337124247,24464551503,3650562847,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p38,⟨p15,⟨p396,⟨p397,trivial⟩⟩⟩⟩⟩⟩
lemma p399:P 55042154928362003:=nm1 (N:=55042154928362003) (F:=55042154928362002) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,55042154928362002,27521077464181001,27521077464181000,true),(53,1,2,14202096721391390,12718932438399930,3281766655358923,true),(12227,1,2,47268651542782426,6578389825173861,5649335800232308,true),(42468766871,1,2,14969633536619167,21459148807868084,5836174002991981,true)]) (by decide +kernel) ⟨p3,⟨p51,⟨p395,⟨p398,trivial⟩⟩⟩⟩
lemma p400:P 4434067527206945135533576897607159095684643933201:=nm1 (N:=4434067527206945135533576897607159095684643933201) (F:=4434067527206945135533576897607159095684643933200) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,4434067527206945135533576897607159095684643933200,2217033763603472567766788448803579547842321966600,2217033763603472567766788448803579547842321966599,true),(5,2,2,2685172850895234352661402298575075765548721897444,54213791970560335875083821936847416370426807705,32830668782152833221378225544130236935434933514,true),(3217,1,2,3953582648998228176843131299108665002786892983523,4097291042603714492258470679243419551319504468235,3653299972212595729938433614488391360551659072869,true),(139459,1,2,3857117356016064564721116315387090219108446139228,2734856430435105688215081835500590218738249875360,2379003508475675917765978802966814805447200135919,true),(558209,1,2,1551915801953039499160356211470137662797169464081,3999908623055269364660806872837201070200041641377,1399960952421007463175614456745025067519460419359,true),(804178468807393,1,2,699497881281423376899879875544532503500278749095,2327001047987706733274333966549293332143301182150,367096868241060451445170508873459826225431445299,true),(55042154928362003,1,2,1650143252095323287777023622791708065250211552810,3555845835657954888677289682938588166871586566848,1323312054947055199186676833858596968034916986831,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p386,⟨p387,⟨p388,⟨p394,⟨p399,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p401:P 115285755707380573523872999337786136487800742263227:=nm1 (N:=115285755707380573523872999337786136487800742263227) (F:=115285755707380573523872999337786136487800742263226) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,115285755707380573523872999337786136487800742263226,57642877853690286761936499668893068243900371131613,57642877853690286761936499668893068243900371131612,true),(13,1,2,30962504604549551335424058333586930066685820167492,30880743181090730210000207488585701971379580704687,8293697231454428947473323905018692658409420793508,true),(4434067527206945135533576897607159095684643933201,1,2,67108864,69889946491580468267094989779007032397248248388738,40683559,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p400,trivial⟩⟩⟩
lemma p402:P 2243:=sm (p:=2243) (fuel:=24) (by decide +kernel)
lemma p403:P 109:=sm (p:=109) (fuel:=5) (by decide +kernel)
lemma p404:P 123017:=sm (p:=123017) (fuel:=175) (by decide +kernel)
lemma p405:P 8365157:=nm1 (N:=8365157) (F:=8365156) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,8365156,4182578,4182577,true),(17,1,2,4996063,46053,27505,true),(123017,1,2,4037728,5128998,2475685,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p404,trivial⟩⟩⟩
lemma p406:P 11543916661:=nm1 (N:=11543916661) (F:=11543916660) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,11543916660,5771958330,5771958329,true),(3,1,2,9290031444,4599267292,3701286055,true),(5,1,2,11095747250,930097061,893987908,true),(23,1,2,10101830842,5894806720,5158417379,true),(8365157,1,2,356684266,11412532032,352624739,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p44,⟨p405,trivial⟩⟩⟩⟩⟩
lemma p407:P 22649164488883:=nm1 (N:=22649164488883) (F:=22649164488882) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,22649164488882,11324582244441,11324582244440,true),(3,2,3,11646320462157,11217336171869,5768013731961,true),(109,1,2,8224002648238,4096880029181,1487593603112,true),(11543916661,1,2,17630343114726,20951973299165,16309231997328,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p403,⟨p406,trivial⟩⟩⟩⟩
lemma p408:P 283:=sm (p:=283) (fuel:=8) (by decide +kernel)
lemma p409:P 124097:=sm (p:=124097) (fuel:=176) (by decide +kernel)
lemma p410:P 9949:=sm (p:=9949) (fuel:=50) (by decide +kernel)
lemma p411:P 5519:=sm (p:=5519) (fuel:=37) (by decide +kernel)
lemma p412:P 160812623:=nm1 (N:=160812623) (F:=160812622) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,160812622,80406311,80406310,true),(17,1,2,136602532,2461367,2090812,true),(857,1,2,38588100,145922445,35015098,true),(5519,1,2,74183729,26422135,12188673,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p120,⟨p411,trivial⟩⟩⟩⟩
lemma p413:P 3859502953:=nm1 (N:=3859502953) (F:=3859502952) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,3859502952,1929751476,1929751475,true),(3,1,2,1694943393,2008020837,881844551,true),(160812623,1,2,16777216,2443255364,10620803,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p412,trivial⟩⟩⟩
lemma p414:P 162099124027:=nm1 (N:=162099124027) (F:=162099124026) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,162099124026,81049562013,81049562012,true),(3,1,2,130514044995,64561401019,51981586255,true),(7,1,2,75176897292,70977816122,32917463463,true),(3859502953,1,2,21370162375,64058627387,8445099731,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p413,trivial⟩⟩⟩⟩
lemma p415:P 103214347836455873:=nm1 (N:=103214347836455873) (F:=103214347836455872) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,6,3,103214347836455872,51607173918227936,51607173918227935,true),(9949,1,2,59974256329684565,27643251303455562,16062528846147079,true),(162099124027,1,2,3512638884473839,27992943842888010,952668936970123,true)]) (by decide +kernel) ⟨p3,⟨p410,⟨p414,trivial⟩⟩⟩
lemma p416:P 619286087018735239:=nm1 (N:=619286087018735239) (F:=619286087018735238) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,619286087018735238,309643043509367619,309643043509367618,true),(3,1,2,277942978767936540,320209731756511312,143713945041678553,true),(103214347836455873,1,2,64,108129316781049010,11,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p415,trivial⟩⟩⟩
lemma p417:P 215184481217230244999686308367:=nm1 (N:=215184481217230244999686308367) (F:=215184481217230244999686308366) (R:=1) (t0:=0) (bases:=[3,7,2]) (ws:=[(2,1,3,215184481217230244999686308366,107592240608615122499843154183,107592240608615122499843154182,true),(3,1,7,86136715925437566796580370183,114744082169674307734264082183,45931185901815377331794585415,true),(17,1,2,188561637956652776897295419927,3578436997425170823578615774,3135709126152112355703086269,true),(97,1,2,128745372787768190294042505348,90761990956452450987405928738,54303109102241616910140935755,true),(283,1,2,205468164630309643600914376291,139073003912143526910136901805,132793381296884809065869070647,true),(124097,1,2,123245130842769678592606371436,201560652921382481649826757541,115442195931277841103567493802,true),(619286087018735239,1,2,53759375660917105931765668887,65027979281571388866073449421,16245890720805428032565018515,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p303,⟨p408,⟨p409,⟨p416,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p418:P 4472972117440648057411303005295475993003458124906911:=nm1 (N:=4472972117440648057411303005295475993003458124906911) (F:=4472972117440648057411303005295475993003458124906910) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,4472972117440648057411303005295475993003458124906910,2236486058720324028705651502647737996501729062453455,2236486058720324028705651502647737996501729062453454,true),(3,1,2,1219842702728557335254774449006765253429978552850844,4066357883197795612326378188959887575193465273956629,1108953255299918107236199286460278942075290325934986,true),(5,1,3,864354041013977423224787258185858210595426038085102,1270859453892321265390033950803633590647046946570989,245580002667481428868002927372311255244225619603608,true),(23,1,2,3796110755917409379800882250444016682448109781483355,382398600948668994804205741469808267319024184278108,324533085383864637179054325649941384446020261698121,true),(593,1,2,3105303253435281936266989267249639506275753417189882,4191790102088658312571723155364302188145363661837197,2910096262612449233717489250909959028865756445359196,true),(2243,1,2,1279470339342595141686514427362314613381837734883163,3799813100045986307530865121279925723795691253710763,1086916714190491964831196336838776738078408155567555,true),(22649164488883,1,2,1484311324735873730946904805644207506347911283669715,601067144498308649897135496404491300104593270617600,199458155803568247722962281114570105961543716002209,true),(215184481217230244999686308367,1,2,382796174631486111790090012062014244301849074198482,3734845157344024646570896373123361515525258788720170,319627397966044663141614521672239778065857443417879,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p44,⟨p307,⟨p402,⟨p407,⟨p417,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p419:P 2017:=sm (p:=2017) (fuel:=22) (by decide +kernel)
lemma p420:P 10717127:=nm1 (N:=10717127) (F:=10717126) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,10717126,5358563,5358562,true),(7,1,2,1148241,129708,13897,true),(23,1,2,5981801,7887684,4402537,true),(83,1,2,1838986,1717505,294712,true),(401,1,2,10196919,1479214,1407413,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p44,⟨p15,⟨p186,trivial⟩⟩⟩⟩⟩
lemma p421:P 394819:=sm (p:=394819) (fuel:=314) (by decide +kernel)
lemma p422:P 82122353:=nm1 (N:=82122353) (F:=82122352) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,82122352,41061176,41061175,true),(13,1,2,79411136,70595525,68264858,true),(394819,1,2,16611980,3987858,806677,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p421,trivial⟩⟩⟩
lemma p423:P 127:=sm (p:=127) (fuel:=6) (by decide +kernel)
lemma p424:P 429827:=sm (p:=429827) (fuel:=328) (by decide +kernel)
lemma p425:P 217492463:=nm1 (N:=217492463) (F:=217492462) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,217492462,108746231,108746230,true),(11,1,2,148135856,51397610,35007323,true),(23,1,2,25099651,137068287,15818323,true),(429827,1,2,140694733,121572267,78644461,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p44,⟨p424,trivial⟩⟩⟩⟩
lemma p426:P 25357:=sm (p:=25357) (fuel:=80) (by decide +kernel)
lemma p427:P 643:=sm (p:=643) (fuel:=13) (by decide +kernel)
lemma p428:P 544879:=sm (p:=544879) (fuel:=369) (by decide +kernel)
lemma p429:P 3503571971:=nm1 (N:=3503571971) (F:=3503571970) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3503571970,1751785985,1751785984,true),(5,1,2,2841882879,3491678125,2832235319,true),(643,1,2,2181638112,1536419973,956712862,true),(544879,1,2,867823773,1729535558,428400525,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p427,⟨p428,trivial⟩⟩⟩⟩
lemma p430:P 103054486383630521:=nm1 (N:=103054486383630521) (F:=103054486383630520) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,103054486383630520,51527243191815260,51527243191815259,true),(5,1,3,51791029918939962,55637447360234728,27961137859836767,true),(29,1,2,13093060766455182,97913895337436641,12439949259084620,true),(25357,1,2,36109522489269307,85552577583510998,29976984337844947,true),(3503571971,1,2,36402260424962073,95540023816928984,33747903172737207,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p73,⟨p426,⟨p429,trivial⟩⟩⟩⟩⟩
lemma p431:P 318810677525818479856000083953:=nm1 (N:=318810677525818479856000083953) (F:=318810677525818479856000083952) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,318810677525818479856000083952,159405338762909239928000041976,159405338762909239928000041975,true),(7,1,2,144422153327666992008714229744,273575420520899360169506906636,123930451877511556513850694499,true),(127,1,2,98448299377495511560520563603,181377191643453039853441150379,56009027682951346734050150869,true),(217492463,1,2,21266937297263053276427232762,239459827169858022896383654592,15973671801573842550503098287,true),(103054486383630521,1,2,120187555592560280625891491547,285099397034196351198619006200,107478833194593833713609450783,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p423,⟨p425,⟨p430,trivial⟩⟩⟩⟩⟩
lemma p432:P 4714368426775081454733615029217633930246819350828231:=nm1 (N:=4714368426775081454733615029217633930246819350828231) (F:=4714368426775081454733615029217633930246819350828230) (R:=1) (t0:=0) (bases:=[7,3,2]) (ws:=[(2,1,7,4714368426775081454733615029217633930246819350828230,2357184213387540727366807514608816965123409675414115,2357184213387540727366807514608816965123409675414114,true),(5,1,3,295760154280739309094405681809938943141083611955694,1383524608064850942981512760688420895351279432886286,86796663834856850662979282674134196180034422937187,true),(7,2,2,2323356372390834441814183815269155638424250352852214,1942131428468258624531073689239934158049622462026637,957129995340416998343814274541009105620786459803280,true),(17,1,2,1551006831350757836861982094466433316951243710904006,3974907168651090348551187393363155189158943448173813,1307727274251294348941659598803892924726008153541944,true),(2017,1,2,3895137311027725553674511315542963616651821884351701,60875691505311878218832622728031250370588520717798,50297124842904565792162372997838366261717699230929,true),(10717127,1,2,3379352529711701455939313650592260319157985269098994,4206162160811930873137677700145809307295007750779104,3015060226898888906758395084736916363389616456300841,true),(82122353,1,2,1448152096057924381859112631299127589579734916263105,3392984658392891161378172601834080323112802841068473,1042251559517002418278057247191656771244602486425161,true),(318810677525818479856000083953,1,2,369497816457470652759093221516694895269618114563575,4660449522464535742095394666480783940378575369865634,365271817213250691300978431150426220115651166483965,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p21,⟨p419,⟨p420,⟨p422,⟨p431,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p433:P 576883:=sm (p:=576883) (fuel:=380) (by decide +kernel)
lemma p434:P 313:=sm (p:=313) (fuel:=9) (by decide +kernel)
lemma p435:P 30983:=sm (p:=30983) (fuel:=88) (by decide +kernel)
lemma p436:P 278103409:=nm1 (N:=278103409) (F:=278103408) (R:=1) (t0:=0) (bases:=[7,2,3]) (ws:=[(2,4,7,278103408,139051704,139051703,true),(3,1,2,259685672,6139245,5732666,true),(11,1,2,259279989,114230426,106498743,true),(17,1,3,140032863,22894072,11527807,true),(30983,1,2,240844338,224946634,194809273,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p21,⟨p435,trivial⟩⟩⟩⟩⟩
lemma p437:P 1607:=sm (p:=1607) (fuel:=20) (by decide +kernel)
lemma p438:P 170689:=sm (p:=170689) (fuel:=207) (by decide +kernel)
lemma p439:P 548594447:=nm1 (N:=548594447) (F:=548594446) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,548594446,274297223,274297222,true),(1607,1,2,412028665,68020991,51088009,true),(170689,1,2,278056447,313596348,158947081,true)]) (by decide +kernel) ⟨p3,⟨p437,⟨p438,trivial⟩⟩⟩
lemma p440:P 199:=sm (p:=199) (fuel:=7) (by decide +kernel)
lemma p441:P 748499:=sm (p:=748499) (fuel:=433) (by decide +kernel)
lemma p442:P 15193032703:=nm1 (N:=15193032703) (F:=15193032702) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,15193032702,7596516351,7596516350,true),(3,1,2,9530553818,1887492961,1184019912,true),(17,1,3,8055998513,10231986095,5425438513,true),(199,1,2,4456754633,4421914187,1297133161,true),(748499,1,2,79279506,8615338491,44956118,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p440,⟨p441,trivial⟩⟩⟩⟩⟩
lemma p443:P 709:=sm (p:=709) (fuel:=13) (by decide +kernel)
lemma p444:P 70909755841:=nm1 (N:=70909755841) (F:=70909755840) (R:=1) (t0:=0) (bases:=[13,2]) (ws:=[(2,6,13,70909755840,35454877920,35454877919,true),(3,2,2,26156413517,14917780774,5502707463,true),(5,1,2,39638112646,31863590717,17811549104,true),(7,1,2,27217049343,9703214150,3724351539,true),(11,2,2,68901556913,70509887139,68513012687,true),(41,1,2,37494498128,17262701886,9127888481,true),(709,1,2,59573789895,66812932328,56131903791,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p7,⟨p5,⟨p55,⟨p443,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p445:P 3926778484899349197156077931881615210330337257:=nm1 (N:=3926778484899349197156077931881615210330337257) (F:=3926778484899349197156077931881615210330337256) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,3926778484899349197156077931881615210330337256,1963389242449674598578038965940807605165168628,1963389242449674598578038965940807605165168627,true),(7,1,2,359915874345872703492276183693160343932065143,3169243094015296399432622790642881190393472305,290482619170806513867789276041356256809823437,true),(29,1,2,1702213975237879918333513467097412939960102600,1725308446834614983981978227934673834266023659,747901660633938019170636274850321670227727820,true),(47,1,2,1628364958331712706342078592669487961332689285,1390464382192283136726737948248931311257970148,576600764335781754951788931288879683595968183,true),(313,1,2,969557057876807829588340069787165117478833712,2667072464582164009061021583537920949555648450,658524269155664044727585963859462537654199957,true),(278103409,1,2,137128440926799903972149566176127907601487399,1629558724346452270475795085124237260752947758,56906405117481834218644591895344464312899419,true),(548594447,1,2,992314383646628151640317582649065322703312349,373880193627158363797132329356754216937763134,94481187396626283012705222426260993373015983,true),(15193032703,1,2,2847719662610590101822936102448521366185805956,2779217192093419017465685072517846238183943560,2015502395927150120217194838272268611944827007,true),(70909755841,1,2,3376036510864402720668938238139601523900226962,2684130729398598583870872740837750798955415591,2307673676330392310206938730399626615990237350,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p73,⟨p304,⟨p434,⟨p436,⟨p439,⟨p442,⟨p444,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma p446:P 58897585570308972835477732345019207511905894643578207:=nm1 (N:=58897585570308972835477732345019207511905894643578207) (F:=58897585570308972835477732345019207511905894643578206) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,58897585570308972835477732345019207511905894643578206,29448792785154486417738866172509603755952947321789103,29448792785154486417738866172509603755952947321789102,true),(13,1,2,34579393374884396788648329812269932335738422980538902,41451850676258822426922506796050907283296940662040770,24336818509142873361063369296174564496787016343587767,true),(576883,1,2,7207965684127143602533523718062093726909179480352225,12092704531248256542290170653615412508291205005787349,1479921433884152907533539770792351081898471174337025,true),(3926778484899349197156077931881615210330337257,1,2,30883553399532365434728282631210662398299006280795857,7289593761890237209293979533992305941460639770285438,3822373294699627706095982221797327868537690168584961,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p433,⟨p445,trivial⟩⟩⟩⟩
lemma p447:P 233:=sm (p:=233) (fuel:=8) (by decide +kernel)
lemma p448:P 7253:=sm (p:=7253) (fuel:=43) (by decide +kernel)
lemma p449:P 197720653103:=nm1 (N:=197720653103) (F:=197720653102) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,197720653102,98860326551,98860326550,true),(7,1,2,12403153382,112555086371,7060658450,true),(61,1,2,189717754191,29573672232,28376654593,true),(137,1,2,24391170374,135484241528,16713576281,true),(233,1,2,86798837672,188425277343,82718192584,true),(7253,1,2,184324080128,18083099653,16857878310,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p41,⟨p293,⟨p447,⟨p448,trivial⟩⟩⟩⟩⟩⟩
lemma p450:P 568679:=sm (p:=568679) (fuel:=377) (by decide +kernel)
lemma p451:P 199037651:=nm1 (N:=199037651) (F:=199037650) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,199037650,99518825,99518824,true),(5,2,2,105641313,98668342,52369253,true),(7,1,3,136054430,156557551,107016678,true),(568679,1,2,94644705,145232467,69059717,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p450,trivial⟩⟩⟩⟩
lemma p452:P 28669:=sm (p:=28669) (fuel:=85) (by decide +kernel)
lemma p453:P 16685359:=nm1 (N:=16685359) (F:=16685358) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,16685358,8342679,8342678,true),(3,1,2,4804165,15083970,4343081,true),(97,1,2,10223488,6977394,4275203,true),(28669,1,2,700805,4860464,204145,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p303,⟨p452,trivial⟩⟩⟩⟩
lemma p454:P 867638669:=nm1 (N:=867638669) (F:=867638668) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,867638668,433819334,433819333,true),(13,1,2,125063785,46916804,6762715,true),(16685359,1,2,514151005,48916350,28987171,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p453,trivial⟩⟩⟩
lemma p455:P 1889:=sm (p:=1889) (fuel:=22) (by decide +kernel)
lemma p456:P 1699:=sm (p:=1699) (fuel:=21) (by decide +kernel)
lemma p457:P 1026197:=nm1 (N:=1026197) (F:=1026196) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1026196,513098,513097,true),(151,1,2,288180,846165,237622,true),(1699,1,2,981585,178014,170275,true)]) (by decide +kernel) ⟨p3,⟨p87,⟨p456,trivial⟩⟩⟩
lemma p458:P 15761:=sm (p:=15761) (fuel:=63) (by decide +kernel)
lemma p459:P 17211013:=nm1 (N:=17211013) (F:=17211012) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,17211012,8605506,8605505,true),(3,1,2,4407382,15741885,4031168,true),(7,1,2,14927180,15110009,13104970,true),(13,1,2,8209373,10378106,4950187,true),(15761,1,2,16674226,2757062,2671073,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p40,⟨p458,trivial⟩⟩⟩⟩⟩
lemma p460:P 23751197941:=nm1 (N:=23751197941) (F:=23751197940) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,23751197940,11875598970,11875598969,true),(3,1,3,21850820350,16467591157,15149988512,true),(5,1,2,16666164819,2131257984,1495499171,true),(23,1,2,17091456900,10983454915,7903738024,true),(17211013,1,2,23655895279,19034384451,18958008197,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p44,⟨p459,trivial⟩⟩⟩⟩⟩
lemma p461:P 10498029489923:=nm1 (N:=10498029489923) (F:=10498029489922) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,10498029489922,5249014744961,5249014744960,true),(13,1,2,2958440006715,1176313137595,331495720223,true),(17,1,2,1266542032215,5450505827946,657580047241,true),(23751197941,1,2,9992619659941,10194913056431,9704096253193,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p21,⟨p460,trivial⟩⟩⟩⟩
lemma p462:P 40700569180081597475519:=nm1 (N:=40700569180081597475519) (F:=40700569180081597475518) (R:=1) (t0:=0) (bases:=[17,2]) (ws:=[(2,1,17,40700569180081597475518,20350284590040798737759,20350284590040798737758,true),(1889,1,2,28711872603412694084444,27582431935217561874398,19457793533851527952727,true),(1026197,1,2,6281628302947457502940,27259158170992048992768,4207113141926872052929,true),(10498029489923,1,2,8228600769816543236203,33387650728977454899448,6750118094792672473105,true)]) (by decide +kernel) ⟨p3,⟨p455,⟨p457,⟨p461,trivial⟩⟩⟩⟩
lemma p463:P 42172162385267605016233198659344992730167:=nm1 (N:=42172162385267605016233198659344992730167) (F:=42172162385267605016233198659344992730166) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,42172162385267605016233198659344992730166,21086081192633802508116599329672496365083,21086081192633802508116599329672496365082,true),(3,1,2,11004713610800632786578411956688815813373,24446537053244859081962661787333723215653,6379258824555021043738628264705463163245,true),(199037651,1,2,22262430270993924549002335293286234277975,32071198507763806622387316437894194101398,16930192337865948053591835534968398726453,true),(867638669,1,2,13941746224080256934185770262155143919513,3907147992147454254754519311481800000114,1291668785413619256612085833931056982601,true),(40700569180081597475519,1,2,2461849731223177698324313745030145280900,11929904735983910965421368918055712368100,696422263091258364453821433502858737197,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p451,⟨p454,⟨p462,trivial⟩⟩⟩⟩⟩
lemma p464:P 66706459916647049353906135647011487814411250322065609:=nm1 (N:=66706459916647049353906135647011487814411250322065609) (F:=66706459916647049353906135647011487814411250322065608) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,66706459916647049353906135647011487814411250322065608,33353229958323524676953067823505743907205625161032804,33353229958323524676953067823505743907205625161032803,true),(197720653103,1,2,10893460139657882683173431327089179538536093611499044,34097964416708028841893968126162100963932646425959189,5568348502993863503803806941812332333257179342866414,true),(42172162385267605016233198659344992730167,1,2,75853297704215580795162981260265853709694695314203,30175751865826782730881319604491546697815457586126401,34313472676967521911720495589752794769787591454289,true)]) (by decide +kernel) ⟨p3,⟨p449,⟨p463,trivial⟩⟩⟩
lemma p465:P 147353:=sm (p:=147353) (fuel:=192) (by decide +kernel)
lemma p466:P 4194271:=nm1 (N:=4194271) (F:=4194270) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,4194270,2097135,2097134,true),(3,2,2,2089404,2099712,1045985,true),(5,1,2,3399934,3518589,2852216,true),(29,1,2,1336052,737611,234960,true),(1607,1,2,2187118,125854,65627,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p73,⟨p437,trivial⟩⟩⟩⟩⟩
lemma p467:P 444592727:=nm1 (N:=444592727) (F:=444592726) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,444592726,222296363,222296362,true),(53,1,2,184652462,180304738,74885871,true),(4194271,1,2,162178267,336765340,122845057,true)]) (by decide +kernel) ⟨p3,⟨p51,⟨p466,trivial⟩⟩⟩
lemma p468:P 92240997519096449:=nm1 (N:=92240997519096449) (F:=92240997519096448) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,7,3,92240997519096448,46120498759548224,46120498759548223,true),(11,1,2,35568866720814987,15787579651532666,6087817039851075,true),(147353,1,2,1758163592885108,85049433427775228,1621088469010355,true),(444592727,1,2,49355251584237938,12712189173403687,6801891910480182,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p465,⟨p467,trivial⟩⟩⟩⟩
lemma p469:P 184481995038192899:=nm1 (N:=184481995038192899) (F:=184481995038192898) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,184481995038192898,92240997519096449,92240997519096448,true),(92240997519096449,1,2,4,61493998346064300,1,true)]) (by decide +kernel) ⟨p3,⟨p468,trivial⟩⟩
lemma p470:P 37441:=sm (p:=37441) (fuel:=97) (by decide +kernel)
lemma p471:P 260589361:=nm1 (N:=260589361) (F:=260589360) (R:=1) (t0:=0) (bases:=[11,2,3]) (ws:=[(2,4,11,260589360,130294680,130294679,true),(3,1,2,128080955,44169468,21709511,true),(5,1,3,173359798,29341729,19519892,true),(29,1,2,218370079,205088779,171861401,true),(37441,1,2,61969927,167008868,39715847,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p73,⟨p470,trivial⟩⟩⟩⟩⟩
lemma p472:P 179:=sm (p:=179) (fuel:=7) (by decide +kernel)
lemma p473:P 6899:=sm (p:=6899) (fuel:=42) (by decide +kernel)
lemma p474:P 1069:=sm (p:=1069) (fuel:=16) (by decide +kernel)
lemma p475:P 2405251:=nm1 (N:=2405251) (F:=2405250) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,2405250,1202625,1202624,true),(3,2,2,709101,1367133,403049,true),(5,3,2,853743,469901,166791,true),(1069,1,2,1853955,643719,496175,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p474,trivial⟩⟩⟩⟩
lemma p476:P 3187:=sm (p:=3187) (fuel:=28) (by decide +kernel)
lemma p477:P 33348769:=nm1 (N:=33348769) (F:=33348768) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,5,7,33348768,16674384,16674383,true),(3,1,2,3967457,9793770,1165151,true),(109,1,2,20181707,29049863,17580133,true),(3187,1,2,1919150,26635865,1532836,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p403,⟨p476,trivial⟩⟩⟩⟩
lemma p478:P 2334413831:=nm1 (N:=2334413831) (F:=2334413830) (R:=1) (t0:=0) (bases:=[7,2,3]) (ws:=[(2,1,7,2334413830,1167206915,1167206914,true),(5,1,2,1194337339,1947170809,996215311,true),(7,1,3,2200872590,2289573242,2158597127,true),(33348769,1,2,1374330281,1915813936,1127889609,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p477,trivial⟩⟩⟩⟩
lemma p479:P 13867795321033829670203:=nm1 (N:=13867795321033829670203) (F:=13867795321033829670202) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,13867795321033829670202,6933897660516914835101,6933897660516914835100,true),(179,1,2,5964685910026406167423,8101217831233591100429,3484419746138233626079,true),(6899,1,2,1262692421550691623227,13250291697240439267196,1206467396015351063765,true),(2405251,1,2,4743617150343540088690,9369156256411044057888,3204812969423511514477,true),(2334413831,1,2,10046807830749262122878,9377584029358473375330,6793782463515932164603,true)]) (by decide +kernel) ⟨p3,⟨p472,⟨p473,⟨p475,⟨p478,trivial⟩⟩⟩⟩⟩
lemma p480:P 30486016135133494317577817744747389:=nm1 (N:=30486016135133494317577817744747389) (F:=30486016135133494317577817744747388) (R:=1) (t0:=0) (bases:=[2,7]) (ws:=[(2,2,2,30486016135133494317577817744747388,15243008067566747158788908872373694,15243008067566747158788908872373693,true),(3,1,7,19509285237544845864079961533196129,3658910299196216151165952070517086,2341490746747482791700217406867563,true),(19,1,2,27715798841823310774647861148746269,14980461844972586733607794367069420,13619210368860858359580677651049531,true),(37,1,2,29913386091468530138080417362798313,2118892608390335021921944176117012,2079092669904255941338884705898187,true),(260589361,1,2,3020864230547666204371754275091748,19488160725684588181626875631363405,1931084973334336682239628976807806,true),(13867795321033829670203,1,2,11391929877858728997769443258973205,17260098480359084281073618033199820,6449705684783981956663628611618011,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p42,⟨p38,⟨p471,⟨p479,trivial⟩⟩⟩⟩⟩⟩
lemma p481:P 67489452928511591498273319423428671338319197703088533:=nm1 (N:=67489452928511591498273319423428671338319197703088533) (F:=67489452928511591498273319423428671338319197703088532) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,67489452928511591498273319423428671338319197703088532,33744726464255795749136659711714335669159598851544266,33744726464255795749136659711714335669159598851544265,true),(3,1,2,28888366354867436999521196362679028076352301698283223,57859997476889112498432920635868995312868430470327458,24766548429050082299022880131010949189066607200030975,true),(184481995038192899,1,2,1363615048299349666315615954420275676042023208788955,48525197394416638751125444867366091283626325518175201,980444892016140157254108022291670709704944930980341,true),(30486016135133494317577817744747389,1,2,2885727325142448322629015131113769578841913649069270,65354005259342571185873189179821225463647784878100184,2794419432976538357525335300215239001610624342047515,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p469,⟨p480,trivial⟩⟩⟩⟩
lemma p482:P 1987:=sm (p:=1987) (fuel:=22) (by decide +kernel)
lemma p483:P 1259759:=nm1 (N:=1259759) (F:=1259758) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,1259758,629879,629878,true),(317,1,2,18495,481929,7075,true),(1987,1,2,406615,901496,290977,true)]) (by decide +kernel) ⟨p3,⟨p17,⟨p482,trivial⟩⟩⟩
lemma p484:P 20341:=sm (p:=20341) (fuel:=71) (by decide +kernel)
lemma p485:P 62639:=sm (p:=62639) (fuel:=125) (by decide +kernel)
lemma p486:P 109147:=sm (p:=109147) (fuel:=165) (by decide +kernel)
lemma p487:P 10259819:=nm1 (N:=10259819) (F:=10259818) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,10259818,5129909,5129908,true),(47,1,2,1323199,8581097,1106695,true),(109147,1,2,9807404,4457262,4260715,true)]) (by decide +kernel) ⟨p3,⟨p304,⟨p486,trivial⟩⟩⟩
lemma p488:P 1231178281:=nm1 (N:=1231178281) (F:=1231178280) (R:=1) (t0:=0) (bases:=[13,2,3]) (ws:=[(2,3,13,1231178280,615589140,615589139,true),(3,1,2,1142066046,440096838,408242789,true),(5,1,3,464153136,1156522442,436007949,true),(10259819,1,2,300097008,163784952,39922223,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p487,trivial⟩⟩⟩⟩
lemma p489:P 332418135871:=nm1 (N:=332418135871) (F:=332418135870) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,332418135870,166209067935,166209067934,true),(3,3,2,12448847923,328268519896,12293447441,true),(5,1,2,67160948809,220959625091,44642143337,true),(1231178281,1,2,191890836243,212668378859,122764400187,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p488,trivial⟩⟩⟩⟩
lemma p490:P 3388377680515553736233:=nm1 (N:=3388377680515553736233) (F:=3388377680515553736232) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,3388377680515553736232,1694188840257776868116,1694188840257776868115,true),(20341,1,2,3192489302544148028723,3317770175320821206225,3125963747760297467753,true),(62639,1,2,135439316485093156030,1513160673389331133217,60483649303460092924,true),(332418135871,1,2,2578438135792422191151,2659451272454741225834,2023750368977650678803,true)]) (by decide +kernel) ⟨p3,⟨p484,⟨p485,⟨p489,trivial⟩⟩⟩⟩
lemma p491:P 223:=sm (p:=223) (fuel:=7) (by decide +kernel)
lemma p492:P 364349:=sm (p:=364349) (fuel:=302) (by decide +kernel)
lemma p493:P 671831:=sm (p:=671831) (fuel:=410) (by decide +kernel)
lemma p494:P 229:=sm (p:=229) (fuel:=8) (by decide +kernel)
lemma p495:P 152777:=sm (p:=152777) (fuel:=195) (by decide +kernel)
lemma p496:P 139034097743:=nm1 (N:=139034097743) (F:=139034097742) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,139034097742,69517048871,69517048870,true),(229,1,2,70400492346,5543819715,2807136118,true),(1987,1,2,136297582792,50733318564,49734768661,true),(152777,1,2,73073867242,108179328208,56857145089,true)]) (by decide +kernel) ⟨p3,⟨p494,⟨p482,⟨p495,trivial⟩⟩⟩⟩
lemma p497:P 15178672930660078273508183:=nm1 (N:=15178672930660078273508183) (F:=15178672930660078273508182) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,15178672930660078273508182,7589336465330039136754091,7589336465330039136754090,true),(223,1,2,14372592908969445049773566,12083838591763280415810079,11442113131398474539965998,true),(364349,1,2,12458062016538934445432267,12232633840602477844185272,10040068173813090039032297,true),(671831,1,2,14576589406976360494789132,6920163189401477532628021,6645665131727076727518250,true),(139034097743,1,2,4084085551981348426273571,8025045641618985314507397,2159277896602104045430783,true)]) (by decide +kernel) ⟨p3,⟨p491,⟨p492,⟨p493,⟨p496,trivial⟩⟩⟩⟩⟩
lemma p498:P 23454255698817508814244978475589749525294057467826184363:=nm1 (N:=23454255698817508814244978475589749525294057467826184363) (F:=23454255698817508814244978475589749525294057467826184362) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,23454255698817508814244978475589749525294057467826184362,11727127849408754407122489237794874762647028733913092181,11727127849408754407122489237794874762647028733913092180,true),(181,1,2,22595292001717976857954204748083880597981993131222406760,10987158450573715272627989043173684114133060455233269257,10584776453698027728176249578013533084641322731140640474,true),(1259759,1,2,8828226287088290173030662657628880952372788987682192365,7778859725383400781136720836354700630919633758569287652,2927977540326058798538088706361445059122768568630975629,true),(3388377680515553736233,1,2,1424267977763192808141131430398106215633064795801357651,10248995383627695128701932385723818843531152582668935281,622373871786503438146499584401322289106711267712671123,true),(15178672930660078273508183,1,2,22138408385998087121287417500499894343339472925109741213,13366862288339926512363215663499643830384152166221156096,12616945085730673443993868235373852333836881682453434877,true)]) (by decide +kernel) ⟨p3,⟨p93,⟨p483,⟨p490,⟨p497,trivial⟩⟩⟩⟩⟩
lemma p499:P 1103:=sm (p:=1103) (fuel:=17) (by decide +kernel)
lemma p500:P 7757:=sm (p:=7757) (fuel:=44) (by decide +kernel)
lemma p501:P 48407:=sm (p:=48407) (fuel:=110) (by decide +kernel)
lemma p502:P 433:=sm (p:=433) (fuel:=10) (by decide +kernel)
lemma p503:P 482017:=sm (p:=482017) (fuel:=347) (by decide +kernel)
lemma p504:P 15862215437:=nm1 (N:=15862215437) (F:=15862215436) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,15862215436,7931107718,7931107717,true),(19,1,2,6492746407,3045393051,1246544965,true),(433,1,2,11960682971,6506076574,4905816567,true),(482017,1,2,5482653036,2474795499,855394072,true)]) (by decide +kernel) ⟨p3,⟨p42,⟨p502,⟨p503,trivial⟩⟩⟩⟩
lemma p505:P 741941:=sm (p:=741941) (fuel:=431) (by decide +kernel)
lemma p506:P 1483883:=nm1 (N:=1483883) (F:=1483882) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1483882,741941,741940,true),(741941,1,2,4,494628,1,true)]) (by decide +kernel) ⟨p3,⟨p505,trivial⟩⟩
lemma p507:P 795361289:=nm1 (N:=795361289) (F:=795361288) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,795361288,397680644,397680643,true),(67,1,2,117451979,625691954,92396699,true),(1483883,1,2,65105151,669985017,54842341,true)]) (by decide +kernel) ⟨p3,⟨p6,⟨p506,trivial⟩⟩⟩
lemma p508:P 345186799427:=nm1 (N:=345186799427) (F:=345186799426) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,345186799426,172593399713,172593399712,true),(7,1,2,51287864448,249971592999,37140786376,true),(31,1,2,273029237418,332489400665,262986092352,true),(795361289,1,2,185413216182,48568162539,26087843554,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p84,⟨p507,trivial⟩⟩⟩⟩
lemma p509:P 69037359885401:=nm1 (N:=69037359885401) (F:=69037359885400) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,69037359885400,34518679942700,34518679942699,true),(5,2,2,210733522202,53172407539505,162306448904,true),(345186799427,1,2,36363637743798,18826256548415,9916242080154,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p508,trivial⟩⟩⟩
lemma p510:P 107:=sm (p:=107) (fuel:=5) (by decide +kernel)
lemma p511:P 93481:=sm (p:=93481) (fuel:=153) (by decide +kernel)
lemma p512:P 2687:=sm (p:=2687) (fuel:=26) (by decide +kernel)
lemma p513:P 1101671:=nm1 (N:=1101671) (F:=1101670) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,1101670,550835,550834,true),(5,1,2,1046318,96745,91884,true),(41,1,2,402899,443878,162333,true),(2687,1,2,1002897,910737,829081,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p55,⟨p512,trivial⟩⟩⟩⟩
lemma p514:P 205970613503:=nm1 (N:=205970613503) (F:=205970613502) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,205970613502,102985306751,102985306750,true),(93481,1,2,200760942857,44802647783,43669442249,true),(1101671,1,2,64143882883,1533344446,477517957,true)]) (by decide +kernel) ⟨p3,⟨p511,⟨p513,trivial⟩⟩⟩
lemma p515:P 1235823681019:=nm1 (N:=1235823681019) (F:=1235823681018) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1235823681018,617911840509,617911840508,true),(3,1,2,965851835389,913873069222,714232940165,true),(205970613503,1,2,64,921963698538,47,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p514,trivial⟩⟩⟩
lemma p516:P 598487163891243359:=nm1 (N:=598487163891243359) (F:=598487163891243358) (R:=1) (t0:=0) (bases:=[13,2]) (ws:=[(2,1,13,598487163891243358,299243581945621679,299243581945621678,true),(31,1,2,469685141408754668,531477375959692239,417096709075859068,true),(73,1,2,397384093632456438,76722158886469371,50942054249579914,true),(107,1,2,581329194957000788,237612428024563509,230800340975063698,true),(1235823681019,1,2,555772392709139684,308653279312698673,286624311949843662,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p264,⟨p510,⟨p515,trivial⟩⟩⟩⟩⟩
lemma p517:P 35287726896427927249876030624623567201305644709604655631:=nm1 (N:=35287726896427927249876030624623567201305644709604655631) (F:=35287726896427927249876030624623567201305644709604655630) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,35287726896427927249876030624623567201305644709604655630,17643863448213963624938015312311783600652822354802327815,17643863448213963624938015312311783600652822354802327814,true),(5,1,2,32985615807107278790724369618190899860011936852525213250,9639983292638955095764331181398503935553453649538990417,9011087231864454518065815226078192288029264175846767472,true),(13,1,2,5642922862313826669762389234654110194282169524395209008,32102612988194518989934540062236076122365126050865852240,5133585660045254569311051253554906365389922416487975009,true),(1103,1,2,30076423568455725058043868896932867910100402164800764040,3084801476651861924369884940704286656692372421678254183,2629236961300868284272592357111396313833385312358855856,true),(7757,1,2,20375937092912617275360304158206097046224229407537418242,12093382678067090261912617720469512051777738075690115795,6982994552526927254050754583440820321179282060999272974,true),(48407,1,2,30335102855773918494524280766900156833820285555165327467,33019219432802229568027790277927208767427831210406903126,28384979872784545737618407652335136598491096752196771765,true),(15862215437,1,2,25678691113771334050071783041904124039625457891057191520,31112114241854688790826079450212167119287202550720140712,22640120001433833316463650697105930677140785098023541817,true),(69037359885401,1,2,11432609298455037026268654963226663206452985601279218114,12456014995907879170386312656070412176392568523927262426,4035532050049021815739194225677813536902838515789647127,true),(598487163891243359,1,2,20371992052889944795375858141353092194126341397114139047,20662864744336172174665977198892020432278463571906400488,11928898611039953785253977850663152714895321770525343137,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p40,⟨p499,⟨p500,⟨p501,⟨p504,⟨p509,⟨p516,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma p518:P 295663:=sm (p:=295663) (fuel:=272) (by decide +kernel)
lemma p519:P 40210169:=nm1 (N:=40210169) (F:=40210168) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,40210168,20105084,20105083,true),(17,1,3,2678202,14531462,967869,true),(295663,1,2,14133741,5218061,1834131,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p518,trivial⟩⟩⟩
lemma p520:P 80420339:=nm1 (N:=80420339) (F:=80420338) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,80420338,40210169,40210168,true),(40210169,1,2,4,26806780,1,true)]) (by decide +kernel) ⟨p3,⟨p519,trivial⟩⟩
lemma p521:P 1283:=sm (p:=1283) (fuel:=18) (by decide +kernel)
lemma p522:P 5134567:=nm1 (N:=5134567) (F:=5134566) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,5134566,2567283,2567282,true),(3,1,3,3622510,3927063,2770598,true),(23,1,2,1963772,2234707,854688,true),(29,1,2,4705100,3850184,3528145,true),(1283,1,2,2019072,3767508,1481501,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p44,⟨p73,⟨p521,trivial⟩⟩⟩⟩⟩
lemma p523:P 92422207:=nm1 (N:=92422207) (F:=92422206) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,92422206,46211103,46211102,true),(3,2,2,19940008,85775537,18505994,true),(5134567,1,2,262144,12009743,34064,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p522,trivial⟩⟩⟩
lemma p524:P 369688829:=nm1 (N:=369688829) (F:=369688828) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,369688828,184844414,184844413,true),(92422207,1,2,16,24645922,1,true)]) (by decide +kernel) ⟨p3,⟨p523,trivial⟩⟩
lemma p525:P 1669:=sm (p:=1669) (fuel:=20) (by decide +kernel)
lemma p526:P 8731:=sm (p:=8731) (fuel:=47) (by decide +kernel)
lemma p527:P 262296703:=nm1 (N:=262296703) (F:=262296702) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,262296702,131148351,131148350,true),(3,2,2,126284087,45337538,21827989,true),(1669,1,2,7094653,146614486,3965657,true),(8731,1,2,149547389,113452009,64684197,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p525,⟨p526,trivial⟩⟩⟩⟩
lemma p528:P 1049186813:=nm1 (N:=1049186813) (F:=1049186812) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1049186812,524593406,524593405,true),(262296703,1,2,16,909295238,13,true)]) (by decide +kernel) ⟨p3,⟨p527,trivial⟩⟩
lemma p529:P 2333:=sm (p:=2333) (fuel:=24) (by decide +kernel)
lemma p530:P 3905443:=nm1 (N:=3905443) (F:=3905442) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3905442,1952721,1952720,true),(3,3,2,1493199,2105895,805163,true),(31,1,2,743413,512107,97481,true),(2333,1,2,1002767,2937559,754251,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p84,⟨p529,trivial⟩⟩⟩⟩
lemma p531:P 11388271789:=nm1 (N:=11388271789) (F:=11388271788) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,11388271788,5694135894,5694135893,true),(3,6,2,3678063894,6366159894,2056075169,true),(3905443,1,2,8535138932,1817015175,1361793716,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p530,trivial⟩⟩⟩
lemma p532:P 4481:=sm (p:=4481) (fuel:=33) (by decide +kernel)
lemma p533:P 51673:=sm (p:=51673) (fuel:=114) (by decide +kernel)
lemma p534:P 409:=sm (p:=409) (fuel:=10) (by decide +kernel)
lemma p535:P 65563:=sm (p:=65563) (fuel:=128) (by decide +kernel)
lemma p536:P 2520635099:=nm1 (N:=2520635099) (F:=2520635098) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,2520635098,1260317549,1260317548,true),(47,1,2,1276275884,1063925157,538698370,true),(409,1,2,1946661582,2268535415,1751967486,true),(65563,1,2,1199182013,1650575215,785254521,true)]) (by decide +kernel) ⟨p3,⟨p304,⟨p534,⟨p535,trivial⟩⟩⟩⟩
lemma p537:P 5836447718458795871:=nm1 (N:=5836447718458795871) (F:=5836447718458795870) (R:=1) (t0:=0) (bases:=[11,3,2]) (ws:=[(2,1,11,5836447718458795870,2918223859229397935,2918223859229397934,true),(5,1,3,3940256895944477812,52232068290121187,35262505071139336,true),(4481,1,2,262284337971257472,942494727507147840,42354805109243809,true),(51673,1,2,1070970990619236521,5590114056138766537,1025769488081420409,true),(2520635099,1,2,2350756104364433485,4314417141086250601,1737725226100584373,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p532,⟨p533,⟨p536,trivial⟩⟩⟩⟩⟩
lemma p538:P 37319342052766402587063292540298258220907277813557082227:=nm1 (N:=37319342052766402587063292540298258220907277813557082227) (F:=37319342052766402587063292540298258220907277813557082226) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,37319342052766402587063292540298258220907277813557082226,18659671026383201293531646270149129110453638906778541113,18659671026383201293531646270149129110453638906778541112,true),(3,2,3,6668270579199432439953024188702910646640041005085890035,10217023824522323382370089450531782524755745602823730730,1825591653778675132238308553765734995246412736336514497,true),(80420339,1,2,26113799867564717361168211582834039206769809090423384337,2079661575114282046388980676217013660426541187781610945,1455220354314179144449643608331293559896069003262084597,true),(369688829,1,2,10177291850715157340360778145959290084237401956188752098,21332667031326190559562052155102548481340352243040368409,5817593944313445910611134344344095226679350878132490536,true),(1049186813,1,2,10465027019025176034274658046592168097832998454825632144,15905348348552293061948850634463955197991413352009935539,4460150984957373780907681350083362473038319225575738388,true),(11388271789,1,2,30291654670519004598240717324386689295931337952199529117,28175968025318150286547734824172556039573011052672152806,22870089516148230365825742766260348544341139875988162685,true),(5836447718458795871,1,2,10552372696982171736428188032930563214815460879481631384,23907850418611031144287607239439705983761476597757190135,6760155300813603682977534642241440710423423386564036752,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p520,⟨p524,⟨p528,⟨p531,⟨p537,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p539:P 347:=sm (p:=347) (fuel:=9) (by decide +kernel)
lemma p540:P 1197799:=nm1 (N:=1197799) (F:=1197798) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1197798,598899,598898,true),(3,1,2,712369,960342,571145,true),(7,1,2,1028529,192268,165097,true),(19,2,2,332478,193430,53691,true),(79,1,2,352503,585192,172217,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p42,⟨p105,trivial⟩⟩⟩⟩⟩
lemma p541:P 237164203:=nm1 (N:=237164203) (F:=237164202) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,237164202,118582101,118582100,true),(3,2,2,96463461,125954981,51230553,true),(11,1,3,191043309,4600634,3705957,true),(1197799,1,2,167386626,31619827,22316758,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p540,trivial⟩⟩⟩⟩
lemma p542:P 4373:=sm (p:=4373) (fuel:=33) (by decide +kernel)
lemma p543:P 44741:=sm (p:=44741) (fuel:=106) (by decide +kernel)
lemma p544:P 3221353:=nm1 (N:=3221353) (F:=3221352) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,3221352,1610676,1610675,true),(3,2,2,1165538,685271,247942,true),(44741,1,2,393329,2881755,351863,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p543,trivial⟩⟩⟩
lemma p545:P 76326737983:=nm1 (N:=76326737983) (F:=76326737982) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,76326737982,38163368991,38163368990,true),(3,1,2,10899436679,21809100434,3114333397,true),(11,1,2,67576430102,18226202669,16136700496,true),(359,1,2,60663597776,30775071016,24459666153,true),(3221353,1,2,16205901853,8388937450,1781162153,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p164,⟨p544,trivial⟩⟩⟩⟩⟩
lemma p546:P 667553650399319:=nm1 (N:=667553650399319) (F:=667553650399318) (R:=1) (t0:=0) (bases:=[13,2]) (ws:=[(2,1,13,667553650399318,333776825199659,333776825199658,true),(4373,1,2,260442639927602,34428450133141,13432083602460,true),(76326737983,1,2,256694804657113,325302475788333,125088755678305,true)]) (by decide +kernel) ⟨p3,⟨p542,⟨p545,trivial⟩⟩⟩
lemma p547:P 569:=sm (p:=569) (fuel:=12) (by decide +kernel)
lemma p548:P 1896401417:=nm1 (N:=1896401417) (F:=1896401416) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,1896401416,948200708,948200707,true),(7,1,2,9422367,981961461,4878925,true),(13,1,2,199099077,1019716700,107057847,true),(1607,1,2,768398413,566504960,229540807,true),(1621,1,2,1722176672,1134944355,1030675612,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p40,⟨p437,⟨p255,trivial⟩⟩⟩⟩⟩
lemma p549:P 499:=sm (p:=499) (fuel:=11) (by decide +kernel)
lemma p550:P 9923:=sm (p:=9923) (fuel:=50) (by decide +kernel)
lemma p551:P 128741003:=nm1 (N:=128741003) (F:=128741002) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,128741002,64370501,64370500,true),(13,1,3,122022556,97056406,91991443,true),(499,1,2,24900442,56263775,10882258,true),(9923,1,2,41894308,36166369,11769094,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p549,⟨p550,trivial⟩⟩⟩⟩
lemma p552:P 7724460181:=nm1 (N:=7724460181) (F:=7724460180) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,7724460180,3862230090,3862230089,true),(3,1,2,7474813953,2658035469,2572130627,true),(5,1,2,1013735490,5910393419,775662690,true),(128741003,1,2,1094803284,737736024,104560811,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p551,trivial⟩⟩⟩⟩
lemma p553:P 448018690499:=nm1 (N:=448018690499) (F:=448018690498) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,448018690498,224009345249,224009345248,true),(29,1,2,184933770385,378769021218,156348796789,true),(7724460181,1,2,239731323088,247929973180,132665403841,true)]) (by decide +kernel) ⟨p3,⟨p73,⟨p552,trivial⟩⟩⟩
lemma p554:P 3867485168305795144801817:=nm1 (N:=3867485168305795144801817) (F:=3867485168305795144801816) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,3867485168305795144801816,1933742584152897572400908,1933742584152897572400907,true),(569,1,2,490611890633218410446503,1811619986227477500142458,229814018121067510022995,true),(1896401417,1,2,2714097119747194067568678,2294345056499090921143698,1610109680725227331344385,true),(448018690499,1,2,3053705573689020251458923,1468808469376489080231484,1159748108764299204039791,true)]) (by decide +kernel) ⟨p3,⟨p547,⟨p548,⟨p553,trivial⟩⟩⟩⟩
lemma p555:P 43551682137131876345147082097778204371641383461750100141:=nm1 (N:=43551682137131876345147082097778204371641383461750100141) (F:=43551682137131876345147082097778204371641383461750100140) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,43551682137131876345147082097778204371641383461750100140,21775841068565938172573541048889102185820691730875050070,21775841068565938172573541048889102185820691730875050069,true),(5,1,2,25779591978342006915558983281848646554747700837162846593,5700179133164395928929433688859959598473899011056660221,3374112894049394546157009277014206255544084210916544091,true),(37,1,2,34747058015173259830153392685374133422818399865855033557,2391427238530445048904245832191965942984782627504536065,1907964444051557217069179587765366508978724702410846079,true),(277,1,2,4780837329536372869530498870839661720012869952566743710,38468978528325808847953464889650060381763095691094800624,4222889210071393023139578481830154057653893951205530315,true),(347,1,2,24489938550659071768535378441493425848309004441885125479,1017532004199968592205243898815667388861496024264973283,572177583812317826938809263049929338564244332081824853,true),(237164203,1,2,41386133725855105619494784536218310911094325044150142226,36188501560746148018714832579471433220910212836948888899,34389077331514258932133820471487341669370448140421576314,true),(667553650399319,1,2,20535343693255529650038591512272302300321713458289110983,15713399966057655744612236142972324379280660785312389271,7409129867281724131309505463241482598486465121274304781,true),(3867485168305795144801817,1,2,27325510581190733356019020379124738726917376769809153097,40128152120382034929181770517391158982496226522453351064,25177494681295973161917203459911138964139940324817504923,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p38,⟨p23,⟨p539,⟨p541,⟨p546,⟨p554,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p556:P 19267:=sm (p:=19267) (fuel:=69) (by decide +kernel)
lemma p557:P 4657:=sm (p:=4657) (fuel:=34) (by decide +kernel)
lemma p558:P 40013:=sm (p:=40013) (fuel:=100) (by decide +kernel)
lemma p559:P 1490724329:=nm1 (N:=1490724329) (F:=1490724328) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,1490724328,745362164,745362163,true),(4657,1,2,1103739067,267814298,198290923,true),(40013,1,2,1354232614,79467277,72191200,true)]) (by decide +kernel) ⟨p3,⟨p557,⟨p558,trivial⟩⟩⟩
lemma p560:P 1381:=sm (p:=1381) (fuel:=19) (by decide +kernel)
lemma p561:P 1489:=sm (p:=1489) (fuel:=19) (by decide +kernel)
lemma p562:P 35084744159:=nm1 (N:=35084744159) (F:=35084744158) (R:=1) (t0:=0) (bases:=[11,3,2]) (ws:=[(2,1,11,35084744158,17542372079,17542372078,true),(19,1,3,5146239687,24358240251,3572873215,true),(449,1,2,14224446197,7094800724,2876452817,true),(1381,1,2,4089730379,29014363735,3382123131,true),(1489,1,2,33688489275,33698557338,32357468029,true)]) (by decide +kernel) ⟨p3,⟨p42,⟨p118,⟨p560,⟨p561,trivial⟩⟩⟩⟩⟩
lemma p563:P 842033859817:=nm1 (N:=842033859817) (F:=842033859816) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,842033859816,421016929908,421016929907,true),(3,1,5,786048018069,299339900521,279437142331,true),(35084744159,1,2,16777216,722466132295,14394872,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p562,trivial⟩⟩⟩
lemma p564:P 815431:=sm (p:=815431) (fuel:=452) (by decide +kernel)
lemma p565:P 1181616599171:=nm1 (N:=1181616599171) (F:=1181616599170) (R:=1) (t0:=0) (bases:=[2,7]) (ws:=[(2,1,2,1181616599170,590808299585,590808299584,true),(5,1,7,368105376372,564305048372,175796212041,true),(7,1,2,885384167010,978225316950,732983277319,true),(127,1,2,266368122,232184317963,52340582,true),(163,1,2,643043044135,1097126957166,597063259633,true),(815431,1,2,165761254812,264127668813,37052741002,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p423,⟨p224,⟨p564,trivial⟩⟩⟩⟩⟩⟩
lemma p566:P 2363233198343:=nm1 (N:=2363233198343) (F:=2363233198342) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,2363233198342,1181616599171,1181616599170,true),(1181616599171,1,2,4,787744399448,1,true)]) (by decide +kernel) ⟨p3,⟨p565,trivial⟩⟩
lemma p567:P 7685432872600096813:=nm1 (N:=7685432872600096813) (F:=7685432872600096812) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,7685432872600096812,3842716436300048406,3842716436300048405,true),(3,1,2,4459874570386863123,3636997058271110167,2110557851670819121,true),(11,1,2,6329117657811763067,111084210402037138,91480213179163839,true),(71,1,2,5235295801085050932,4259555145494897767,2901597286367973652,true),(347,1,2,4218840071320600688,4229058962480586250,2321498829102972873,true),(2363233198343,1,2,2034928955667668041,1411132353578027498,373635959636441963,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p66,⟨p539,⟨p566,trivial⟩⟩⟩⟩⟩⟩
lemma p568:P 943767288387004540413203637466013509729:=nm1 (N:=943767288387004540413203637466013509729) (F:=943767288387004540413203637466013509728) (R:=1) (t0:=0) (bases:=[19,3,2]) (ws:=[(2,5,19,943767288387004540413203637466013509728,471883644193502270206601818733006754864,471883644193502270206601818733006754863,true),(3,1,3,134566113133046152793057999844793637663,269733725084652795873381879207073290688,38459712910345408768845649448589596895,true),(7,1,3,384528674582985286111002683924543665709,915189041691403495755429923516685615451,372884749794548672168626371249377969283,true),(11,1,3,372758787515352882076733054190363423534,783116380396542947379306038547850683196,309306664928954528449180314511370921323,true),(109,1,2,515415003224690635812703189120000452132,935883317751057973407266467886784066250,511109368985454886717549619268244168381,true),(181,1,2,915674750913065315890051024337815212087,372360246242913427668870291585973606620,361276428971324761212583873736082848711,true),(842033859817,1,2,762067453008532348282022365545177093320,512874780705550265079092131568247872899,414132999367442484016468212549614996820,true),(7685432872600096813,1,2,259865920124322800811328325152894090946,386455446172487368103045674446684923191,106410342191779639730732402472974687286,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p5,⟨p403,⟨p93,⟨p563,⟨p567,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p569:P 54376003605652933483729370085855418597738407814902907283:=nm1 (N:=54376003605652933483729370085855418597738407814902907283) (F:=54376003605652933483729370085855418597738407814902907282) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,54376003605652933483729370085855418597738407814902907282,27188001802826466741864685042927709298869203907451453641,27188001802826466741864685042927709298869203907451453640,true),(17,1,2,1432523621466452814630817180258831723313063355984118626,43037567829830920310218812807838138660090466184416500242,1133815073535270165314279062535671774871259087241073803,true),(59,1,2,54114109540101405099190318841761885394156353017141953328,50311671097157509192526490827724789916765766707051702066,50069352294476024659191539874281186684509266944249702207,true),(19267,1,2,47133060080258637151359978771677678374552289738814417331,38649067141613303298836351763020239357834390156421155517,33500968861974825757925153609382184152223445159246968723,true),(1490724329,1,2,18273645246789662964897301391607349412657138115415763636,32463453607515045358869576770402768898741835041551384301,10909695368779772981967275616130438272738276171555438898,true),(943767288387004540413203637466013509729,1,2,25407755832091556986718453055154805857992830430850539283,2457249754814998462801623536466956277780487017218907395,1148175622496754528607372455416284075967031284064047383,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p114,⟨p556,⟨p559,⟨p568,trivial⟩⟩⟩⟩⟩⟩
lemma p570:P 18803:=sm (p:=18803) (fuel:=69) (by decide +kernel)
lemma p571:P 36787:=sm (p:=36787) (fuel:=96) (by decide +kernel)
lemma p572:P 29061731:=nm1 (N:=29061731) (F:=29061730) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,29061730,14530865,14530864,true),(5,1,2,6160438,20581242,4362763,true),(79,1,2,10027753,12979650,4478629,true),(36787,1,2,7147723,14901665,3665059,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p105,⟨p571,trivial⟩⟩⟩⟩
lemma p573:P 547:=sm (p:=547) (fuel:=12) (by decide +kernel)
lemma p574:P 50767:=sm (p:=50767) (fuel:=113) (by decide +kernel)
lemma p575:P 114591272401:=nm1 (N:=114591272401) (F:=114591272400) (R:=1) (t0:=0) (bases:=[13,3,2]) (ws:=[(2,4,13,114591272400,57295636200,57295636199,true),(3,3,3,87355590885,47275651305,36039328019,true),(5,2,2,72999621271,19126652892,12184509239,true),(11,1,2,47344866633,43640575441,18030668311,true),(19,1,2,102055456785,36968203812,32924033807,true),(50767,1,2,82521743226,13822555011,9954172874,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p5,⟨p42,⟨p574,trivial⟩⟩⟩⟩⟩⟩
lemma p576:P 13273920221876787497:=nm1 (N:=13273920221876787497) (F:=13273920221876787496) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,13273920221876787496,6636960110938393748,6636960110938393747,true),(103,1,2,2282705888543350933,11668951361927690487,2006700623610659539,true),(257,1,2,5041966643474967645,5146945956757460018,1955016257139318303,true),(547,1,2,3773353045108106046,7558001772271576800,2148499352537252167,true),(114591272401,1,2,10962486465012938060,11581896686948285950,9565100855480138817,true)]) (by decide +kernel) ⟨p3,⟨p163,⟨p62,⟨p573,⟨p575,trivial⟩⟩⟩⟩⟩
lemma p577:P 14753:=sm (p:=14753) (fuel:=61) (by decide +kernel)
lemma p578:P 9377:=sm (p:=9377) (fuel:=48) (by decide +kernel)
lemma p579:P 15415789:=nm1 (N:=15415789) (F:=15415788) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,15415788,7707894,7707893,true),(3,1,2,14792422,10484981,10061000,true),(137,1,2,9685497,1374211,863395,true),(9377,1,2,3148313,13717062,2801387,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p293,⟨p578,trivial⟩⟩⟩⟩
lemma p580:P 157:=sm (p:=157) (fuel:=6) (by decide +kernel)
lemma p581:P 397:=sm (p:=397) (fuel:=10) (by decide +kernel)
lemma p582:P 4229:=sm (p:=4229) (fuel:=33) (by decide +kernel)
lemma p583:P 527178683:=nm1 (N:=527178683) (F:=527178682) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,527178682,263589341,263589340,true),(157,1,2,451588633,99551040,85276813,true),(397,1,2,57774794,196821459,21570142,true),(4229,1,2,231909426,212767689,93597928,true)]) (by decide +kernel) ⟨p3,⟨p580,⟨p581,⟨p582,trivial⟩⟩⟩⟩
lemma p584:P 3596873757804273327331:=nm1 (N:=3596873757804273327331) (F:=3596873757804273327330) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,1,2,3596873757804273327330,1798436878902136663665,1798436878902136663664,true),(3,1,5,877456167243056847391,3304388368723254378200,806104453016007083429,true),(5,1,2,817330630195830007283,2061171043067474863215,468367349261693906159,true),(14753,1,2,588554889945301197509,73372363984424302309,12005888034347103441,true),(15415789,1,2,1378107117060433910415,85067955918685398254,32592958046125265505,true),(527178683,1,2,232472522102767679847,2297630522272088168351,148500058200251432595,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p577,⟨p579,⟨p583,trivial⟩⟩⟩⟩⟩⟩
lemma p585:P 143874950312170933093241:=nm1 (N:=143874950312170933093241) (F:=143874950312170933093240) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,143874950312170933093240,71937475156085466546620,71937475156085466546619,true),(5,1,2,88719479817618722887266,101370888947478953110994,62509648250485804658649,true),(3596873757804273327331,1,2,1099511627776,17295440897670445201797,132174074314,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p584,trivial⟩⟩⟩
lemma p586:P 187847543229428143792525902995636601034146243889068280981:=nm1 (N:=187847543229428143792525902995636601034146243889068280981) (F:=187847543229428143792525902995636601034146243889068280980) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,187847543229428143792525902995636601034146243889068280980,93923771614714071896262951497818300517073121944534140490,93923771614714071896262951497818300517073121944534140489,true),(3,2,2,156628010404735739216682508537986253698257468009196673497,73022358684706849456123099151095649456678339922979962821,60886326002558217267548558646141344437187570877562927515,true),(5,1,2,165536073527408633195307363380529828158366324951762651828,58437393989673659598059040024634080273595066712801857812,51496530547700657642761060756506694989086886673614863183,true),(18803,1,2,125779758711284347675453829093635652081571299358771751109,101097855951690250395508106958070233386115005098532198107,67693533326123835486745374171716706378123616486456910655,true),(29061731,1,2,1641013759925114643350948696540118206827126591247976840,106825785119043659222856562795282546242462977534751638625,933217332957332720354460906741930880378924700486461454,true),(13273920221876787497,1,2,100106965017838724081920655257163814370489069055687455429,102595760472064934746155229456784769381656752556630512551,54674924292257572786177434843164574482744906893939413167,true),(143874950312170933093241,1,2,137977969035854109754178641307914478576274611876646472477,146260100940981420576093999162606739552448525185465235270,107431118511717285990380452881298484199967063599372199499,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p570,⟨p572,⟨p576,⟨p585,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p587:P 4275811:=nm1 (N:=4275811) (F:=4275810) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,4275810,2137905,2137904,true),(3,2,3,831727,3998568,777797,true),(5,1,3,472709,2610281,288577,true),(7,1,2,727223,832435,141579,true),(11,1,2,3701871,1305657,1130399,true),(617,1,2,3393881,2836282,2251269,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p7,⟨p5,⟨p269,trivial⟩⟩⟩⟩⟩⟩
lemma p588:P 1553:=sm (p:=1553) (fuel:=20) (by decide +kernel)
lemma p589:P 6662371:=nm1 (N:=6662371) (F:=6662370) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,6662370,3331185,3331184,true),(3,1,2,2499795,3608315,1353879,true),(5,1,3,5565296,3534729,2952674,true),(11,1,2,117765,2385213,42161,true),(13,1,2,4340263,4411413,2873855,true),(1553,1,2,4614401,2674635,1852469,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p5,⟨p40,⟨p588,trivial⟩⟩⟩⟩⟩⟩
lemma p590:P 152120789370084541:=nm1 (N:=152120789370084541) (F:=152120789370084540) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,152120789370084540,76060394685042270,76060394685042269,true),(3,1,2,106789822766586316,116524181781222435,81800763537750464,true),(5,1,2,87827791541294430,146593013542719894,84636299141977025,true),(89,1,2,36933255250703654,132425347126179091,32151418404590742,true),(4275811,1,2,129303192623538993,142669837950970824,121269851507694827,true),(6662371,1,2,123053048757382663,112679236175674320,91148117232927179,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p213,⟨p587,⟨p589,trivial⟩⟩⟩⟩⟩⟩
lemma p591:P 1303:=sm (p:=1303) (fuel:=18) (by decide +kernel)
lemma p592:P 373:=sm (p:=373) (fuel:=10) (by decide +kernel)
lemma p593:P 10017289:=nm1 (N:=10017289) (F:=10017288) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,3,11,10017288,5008644,5008643,true),(3,2,2,6035141,1327382,799711,true),(373,2,2,6469906,1539025,994016,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p592,trivial⟩⟩⟩
lemma p594:P 78315165403:=nm1 (N:=78315165403) (F:=78315165402) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,78315165402,39157582701,39157582700,true),(3,1,2,14101970320,73614508629,13255537550,true),(1303,1,2,40392892124,24631263613,12704154666,true),(10017289,1,2,65645758351,25280438816,21190705133,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p591,⟨p593,trivial⟩⟩⟩⟩
lemma p595:P 211:=sm (p:=211) (fuel:=7) (by decide +kernel)
lemma p596:P 1009:=sm (p:=1009) (fuel:=16) (by decide +kernel)
lemma p597:P 821:=sm (p:=821) (fuel:=14) (by decide +kernel)
lemma p598:P 5011:=sm (p:=5011) (fuel:=35) (by decide +kernel)
lemma p599:P 744641:=sm (p:=744641) (fuel:=431) (by decide +kernel)
lemma p600:P 183808569472261:=nm1 (N:=183808569472261) (F:=183808569472260) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,183808569472260,91904284736130,91904284736129,true),(3,1,2,130523084621262,79031351441086,56120428995745,true),(5,1,2,166756828130311,8435449846730,7652901408959,true),(821,1,2,123882033729399,174820161117611,117824088171357,true),(5011,1,2,14028531129948,166895401295094,12737694108797,true),(744641,1,2,130519145938097,84145094322000,59749911972659,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p597,⟨p598,⟨p599,trivial⟩⟩⟩⟩⟩⟩
lemma p601:P 827186180440799122879183:=nm1 (N:=827186180440799122879183) (F:=827186180440799122879182) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,827186180440799122879182,413593090220399561439591,413593090220399561439590,true),(3,1,2,183760764311302366837238,214475138709832252013981,47646003217908029874112,true),(13,1,2,257296105017766503543346,218890668926767279726831,68085901180769808846818,true),(211,1,2,207260313056893905988750,571850451163332630928982,143283224904312619386899,true),(271,1,2,27366236925489086564945,551420839255105836972032,18242946617732158565329,true),(1009,1,2,293456131019282542130957,717730970187276554969332,254625329344399321422177,true),(183808569472261,1,2,646649555260214048906090,163989347538183509634171,128198029851598179505646,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p595,⟨p76,⟨p596,⟨p600,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p602:P 178277924430897307557412041210351821249:=nm1 (N:=178277924430897307557412041210351821249) (F:=178277924430897307557412041210351821248) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,6,3,178277924430897307557412041210351821248,89138962215448653778706020605175910624,89138962215448653778706020605175910623,true),(43,1,2,160334893611898958268628618483054872830,118411873564417463846726598489879273849,106494145088028197842600749606182476180,true),(78315165403,1,2,142892367371919403578378331642294612202,1616395173340976421122334227391556685,1295564404087299862392743822400151316,true),(827186180440799122879183,1,2,42169770507104842935411053769987451920,15465547462804259939019956403887450066,3658212812130789465918386878552659597,true)]) (by decide +kernel) ⟨p3,⟨p85,⟨p594,⟨p601,trivial⟩⟩⟩⟩
lemma p603:P 1193270258034288642430221946871755619148403281763809315197:=nm1 (N:=1193270258034288642430221946871755619148403281763809315197) (F:=1193270258034288642430221946871755619148403281763809315196) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1193270258034288642430221946871755619148403281763809315196,596635129017144321215110973435877809574201640881904657598,596635129017144321215110973435877809574201640881904657597,true),(11,1,2,603242012750779626368377487061578194190562155071567598162,851384955045014994053446238624628800984213302844066777693,430406415017115780960935986458176509548424638172077830876,true),(152120789370084541,1,2,891934066600472295136309003678572001704620854778007229540,334801909104970866963572470160102725589780246667213855485,250254480309872493752155345778252752147010291573738363662,true),(178277924430897307557412041210351821249,1,2,689362890829815087205528106843099084433324552967242632258,509536180948157320243582299450736733229601105570096190451,294363604821123558495208594094379739334255417047742223898,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p590,⟨p602,trivial⟩⟩⟩⟩
lemma p604:P 38149:=sm (p:=38149) (fuel:=98) (by decide +kernel)
lemma p605:P 4730477:=nm1 (N:=4730477) (F:=4730476) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,4730476,2365238,2365237,true),(31,1,2,759328,872637,140074,true),(38149,1,2,2219460,3721913,1746258,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p604,trivial⟩⟩⟩
lemma p606:P 1163697343:=nm1 (N:=1163697343) (F:=1163697342) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1163697342,581848671,581848670,true),(3,1,2,644737029,560885885,310754253,true),(41,1,2,316496064,298299637,81129910,true),(4730477,1,2,783010370,627467694,422200595,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p55,⟨p605,trivial⟩⟩⟩⟩
lemma p607:P 8513:=sm (p:=8513) (fuel:=46) (by decide +kernel)
lemma p608:P 647401:=sm (p:=647401) (fuel:=402) (by decide +kernel)
lemma p609:P 6203:=sm (p:=6203) (fuel:=39) (by decide +kernel)
lemma p610:P 13286827:=nm1 (N:=13286827) (F:=13286826) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,13286826,6643413,6643412,true),(3,2,3,1035384,8512756,663361,true),(7,1,2,9408527,1760851,1246875,true),(17,1,2,2420809,11616171,2116421,true),(6203,1,2,7446264,2048665,1148122,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p21,⟨p609,trivial⟩⟩⟩⟩⟩
lemma p611:P 42288301660202108984689:=nm1 (N:=42288301660202108984689) (F:=42288301660202108984688) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,4,7,42288301660202108984688,21144150830101054492344,21144150830101054492343,true),(3,1,2,12583270504388441355077,9901677051937889209870,2946334468401880424871,true),(53,1,2,41773685044905749497116,34132706008140198477828,33717336817436906639771,true),(227,1,2,28097085514279854455278,16602253387666303308669,11030826844531478929208,true),(8513,1,2,20194347731770672590782,21998729255991451744772,10505269088889792508579,true),(647401,1,2,20290727878637085666627,31394031041055786539075,15063450549186804088341,true),(13286827,1,2,14656323189942507062454,1331113156863401788787,461338570324637932590,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p51,⟨p240,⟨p607,⟨p608,⟨p610,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p612:P 1697:=sm (p:=1697) (fuel:=21) (by decide +kernel)
lemma p613:P 19979:=sm (p:=19979) (fuel:=71) (by decide +kernel)
lemma p614:P 971:=sm (p:=971) (fuel:=16) (by decide +kernel)
lemma p615:P 15411713:=nm1 (N:=15411713) (F:=15411712) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,9,3,15411712,7705856,7705855,true),(31,1,2,3218364,14473711,3022484,true),(971,1,2,7561955,2342454,1149355,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p614,trivial⟩⟩⟩
lemma p616:P 825588412966034021:=nm1 (N:=825588412966034021) (F:=825588412966034020) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,825588412966034020,412794206483017010,412794206483017009,true),(5,1,2,718784261054609045,125564396313484476,109320468167313283,true),(79,1,2,801940495752583030,723026745168879424,702316574889917395,true),(1697,1,2,636231143778607401,809581971411680165,623895945684722619,true),(19979,1,2,152779270907014925,500371059444288137,92596170736245647,true),(15411713,1,2,549564335997372593,406752425525366157,270760373012121283,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p105,⟨p612,⟨p613,⟨p615,trivial⟩⟩⟩⟩⟩⟩
lemma p617:P 6604707303728272169:=nm1 (N:=6604707303728272169) (F:=6604707303728272168) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,6604707303728272168,3302353651864136084,3302353651864136083,true),(825588412966034021,1,2,256,1191437395966668705,46,true)]) (by decide +kernel) ⟨p3,⟨p616,trivial⟩⟩
lemma p618:P 1603913540466588526608637:=nm1 (N:=1603913540466588526608637) (F:=1603913540466588526608636) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,1603913540466588526608636,801956770233294263304318,801956770233294263304317,true),(3,1,3,1094966394601870517259510,704286895443768845319254,480805519258269857596305,true),(7,3,2,1131077295516060126251766,1331251755822841413859915,938796635627300818087102,true),(59,1,2,639043807886061165023607,294237934560104444723316,117232584788279449749635,true),(6604707303728272169,1,2,482992160088285489833129,511326822152831204450127,153977655348448723222115,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p114,⟨p617,trivial⟩⟩⟩⟩⟩
lemma p619:P 2210035610910834020692483939949029031224133541549045796373:=nm1 (N:=2210035610910834020692483939949029031224133541549045796373) (F:=2210035610910834020692483939949029031224133541549045796372) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,2210035610910834020692483939949029031224133541549045796372,1105017805455417010346241969974514515612066770774522898186,1105017805455417010346241969974514515612066770774522898185,true),(7,1,2,399689788756029674789940189498053436817697323649992161160,1568608241892524467072394955850970693064816955935943141758,283686241863134106571461413565454110033290959169892221677,true),(1163697343,1,2,1160415819191339914500941711806822713382220588955288777147,47004992406011286134699806600572326883834443060489359062,24680750165118032394384581880748733196034336797476606287,true),(42288301660202108984689,1,2,899536778712292470560533405866571307861299563532495830169,1276196789122197351647961697593059891828471287059149116167,519442285464724485792010591139114660920481172267179561035,true),(1603913540466588526608637,1,2,397053410923792192670328363315777186459212134950633132373,2033602884505280838049560659027036940814965321872398911555,365355633986597187167680918868251127181931974083348901583,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p606,⟨p611,⟨p618,trivial⟩⟩⟩⟩⟩
lemma p620:P 757:=sm (p:=757) (fuel:=14) (by decide +kernel)
lemma p621:P 488303:=sm (p:=488303) (fuel:=349) (by decide +kernel)
lemma p622:P 56643149:=nm1 (N:=56643149) (F:=56643148) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,56643148,28321574,28321573,true),(29,1,2,1300804,39165242,899425,true),(488303,1,2,29089345,29328196,15061627,true)]) (by decide +kernel) ⟨p3,⟨p73,⟨p621,trivial⟩⟩⟩
lemma p623:P 21313:=sm (p:=21313) (fuel:=73) (by decide +kernel)
lemma p624:P 528349271:=nm1 (N:=528349271) (F:=528349270) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,528349270,264174635,264174634,true),(5,1,2,64505429,428438796,52307497,true),(37,1,2,263516880,231409071,115416448,true),(67,1,2,247743567,108891919,51059543,true),(21313,1,2,59102242,171228967,19154026,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p38,⟨p6,⟨p623,trivial⟩⟩⟩⟩⟩
lemma p625:P 4999:=sm (p:=4999) (fuel:=35) (by decide +kernel)
lemma p626:P 1907:=sm (p:=1907) (fuel:=22) (by decide +kernel)
lemma p627:P 1617137:=nm1 (N:=1617137) (F:=1617136) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,1617136,808568,808567,true),(53,1,2,1271722,312181,245500,true),(1907,1,2,1488036,269122,247637,true)]) (by decide +kernel) ⟨p3,⟨p51,⟨p626,trivial⟩⟩⟩
lemma p628:P 66215291603:=nm1 (N:=66215291603) (F:=66215291602) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,66215291602,33107645801,33107645800,true),(59,1,2,51546486920,7314376876,5694008481,true),(347,1,2,22105048646,17427089443,5817789978,true),(1617137,1,2,46540985605,43402061451,30506166601,true)]) (by decide +kernel) ⟨p3,⟨p114,⟨p539,⟨p627,trivial⟩⟩⟩⟩
lemma p629:P 124139:=sm (p:=124139) (fuel:=176) (by decide +kernel)
lemma p630:P 73242011:=nm1 (N:=73242011) (F:=73242010) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,73242010,36621005,36621004,true),(5,1,2,40425650,42980697,23723032,true),(59,1,2,35624117,63014728,30649677,true),(124139,1,2,18087756,68165491,16834064,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p114,⟨p629,trivial⟩⟩⟩⟩
lemma p631:P 604751667657857:=nm1 (N:=604751667657857) (F:=604751667657856) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,7,3,604751667657856,302375833828928,302375833828927,true),(251,1,2,9754618606793,432326078523853,6973401207975,true),(257,1,2,108661464980990,597468743435886,107352872946229,true),(73242011,1,2,72768864084125,138235476151557,16633668187531,true)]) (by decide +kernel) ⟨p3,⟨p177,⟨p62,⟨p630,trivial⟩⟩⟩⟩
lemma p632:P 3372095298860210633:=nm1 (N:=3372095298860210633) (F:=3372095298860210632) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,3372095298860210632,1686047649430105316,1686047649430105315,true),(17,1,2,1922082122130811860,108520890570516550,61856515061661353,true),(41,1,2,2401158415234964096,2076138039417231754,1478349774462516813,true),(604751667657857,1,2,2301501911744549012,1020758067262940494,696681568883417601,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p55,⟨p631,trivial⟩⟩⟩⟩
lemma p633:P 332100183346572059980714062464253395929:=nm1 (N:=332100183346572059980714062464253395929) (F:=332100183346572059980714062464253395928) (R:=1) (t0:=0) (bases:=[13,7,2]) (ws:=[(2,3,13,332100183346572059980714062464253395928,166050091673286029990357031232126697964,166050091673286029990357031232126697963,true),(3,1,7,239385018812719384517341991756668608195,141605115960141578481362044390612727887,102072040450277271932894429938282671013,true),(7,2,2,329539721563264568488453600900328174955,233506169465029154420830586924025123554,231705858435216224859247356694938121035,true),(11,1,2,155837699147925267594767166048253363465,120836082754665746912621960733223301864,56702218351032937462045867643760215255,true),(23,1,2,287244059463469572767394312231252911322,183359190749578095490853178330566800481,158593222563450049779616164847830372600,true),(4999,1,2,145493068764153848530485874762109319407,63065493908191028006536738752389849829,27628988786959889495406576037290041837,true),(66215291603,1,2,305277865663229576442271661506442011567,272877430229265550670439837178555972766,250838282137060701758384283124304912795,true),(3372095298860210633,1,2,131375300598265575188217524290316958005,266049897307045512365857131434779702603,105246509895404939905296232472962257459,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p5,⟨p44,⟨p625,⟨p628,⟨p632,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p634:P 75237351089070642242514323254435066750266766660609115998871:=nm1 (N:=75237351089070642242514323254435066750266766660609115998871) (F:=75237351089070642242514323254435066750266766660609115998870) (R:=1) (t0:=0) (bases:=[13,3,2]) (ws:=[(2,1,13,75237351089070642242514323254435066750266766660609115998870,37618675544535321121257161627217533375133383330304557999435,37618675544535321121257161627217533375133383330304557999434,true),(5,1,3,68541892567772420114771430374826420510743344755026487412674,39883822876563174294608862610922250995219502482252295154363,36334515546156302425728041088957499712089079023609136041238,true),(757,1,2,28301107745520023330337900811304383316267879806377993965646,7548031445322264392009276321656375663435722951906862414031,2839250028190716201016954190995964975202868112145003404814,true),(56643149,1,2,2303344079734374598473740630670130487437240163622279701803,45274425631359856323798582985338664217907841780591013785455,1386048003177447915516077636698120784821756064574893852179,true),(528349271,1,2,56127980712414575933225362788812173313301535796321574007745,19898563901071807075017483095684748250141064107972871116229,14844571142887418296013911789125066731579753410183549273625,true),(332100183346572059980714062464253395929,1,2,28398561899893911228496856884678766120761968466023564033048,12818532296767202325109231010826329214590611485468417981717,4838393133545782053768836767510607643266041251459468182638,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p620,⟨p622,⟨p624,⟨p633,trivial⟩⟩⟩⟩⟩⟩
lemma p635:P 739:=sm (p:=739) (fuel:=14) (by decide +kernel)
lemma p636:P 3911:=sm (p:=3911) (fuel:=31) (by decide +kernel)
lemma p637:P 2706413:=nm1 (N:=2706413) (F:=2706412) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,2706412,1353206,1353205,true),(173,1,2,391099,2582399,373177,true),(3911,1,2,1641913,1270340,770683,true)]) (by decide +kernel) ⟨p3,⟨p294,⟨p636,trivial⟩⟩⟩
lemma p638:P 1259:=sm (p:=1259) (fuel:=18) (by decide +kernel)
lemma p639:P 620549:=sm (p:=620549) (fuel:=394) (by decide +kernel)
lemma p640:P 1483:=sm (p:=1483) (fuel:=19) (by decide +kernel)
lemma p641:P 3227009:=nm1 (N:=3227009) (F:=3227008) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,7,3,3227008,1613504,1613503,true),(17,1,2,1175258,518839,188958,true),(1483,1,2,809226,2308269,578836,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p640,trivial⟩⟩⟩
lemma p642:P 4130571521:=nm1 (N:=4130571521) (F:=4130571520) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,8,3,4130571520,2065285760,2065285759,true),(5,1,2,3287846294,2259958219,1798878246,true),(3227009,1,2,3091165750,2851536037,2133983272,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p641,trivial⟩⟩⟩
lemma p643:P 613:=sm (p:=613) (fuel:=12) (by decide +kernel)
lemma p644:P 42139:=sm (p:=42139) (fuel:=103) (by decide +kernel)
lemma p645:P 6302814509:=nm1 (N:=6302814509) (F:=6302814508) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,6302814508,3151407254,3151407253,true),(61,1,2,4008894835,3869707567,2461321153,true),(613,1,2,5919057313,713564866,670118299,true),(42139,1,2,4220273278,302830416,202770859,true)]) (by decide +kernel) ⟨p3,⟨p41,⟨p643,⟨p644,trivial⟩⟩⟩⟩
lemma p646:P 2347:=sm (p:=2347) (fuel:=24) (by decide +kernel)
lemma p647:P 4019:=sm (p:=4019) (fuel:=32) (by decide +kernel)
lemma p648:P 360509:=sm (p:=360509) (fuel:=300) (by decide +kernel)
lemma p649:P 2884073:=nm1 (N:=2884073) (F:=2884072) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,2884072,1442036,1442035,true),(360509,1,2,256,1504242,133,true)]) (by decide +kernel) ⟨p3,⟨p648,trivial⟩⟩
lemma p650:P 594119039:=nm1 (N:=594119039) (F:=594119038) (R:=1) (t0:=0) (bases:=[13,2]) (ws:=[(2,1,13,594119038,297059519,297059518,true),(103,1,2,361436091,398189188,242240921,true),(2884073,1,2,485885929,274467910,224466961,true)]) (by decide +kernel) ⟨p3,⟨p163,⟨p649,trivial⟩⟩⟩
lemma p651:P 4752952313:=nm1 (N:=4752952313) (F:=4752952312) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,4752952312,2376476156,2376476155,true),(594119039,1,2,256,521892803,28,true)]) (by decide +kernel) ⟨p3,⟨p650,trivial⟩⟩
lemma p652:P 1344979941508128271:=nm1 (N:=1344979941508128271) (F:=1344979941508128270) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1344979941508128270,672489970754064135,672489970754064134,true),(3,1,2,1238277775930032396,483894035695408048,445504956479008129,true),(5,1,2,689166751443196297,290698424130620380,148953662746163249,true),(2347,1,2,503702896734928683,540975850985932132,202598637195817513,true),(4019,1,2,402429944442122567,799391765935072669,239185116465023043,true),(4752952313,1,2,835679522338796853,861596249166886188,535337605961115425,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p646,⟨p647,⟨p651,trivial⟩⟩⟩⟩⟩⟩
lemma p653:P 328279328364871760901248571968891449163679381949:=nm1 (N:=328279328364871760901248571968891449163679381949) (F:=328279328364871760901248571968891449163679381948) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,328279328364871760901248571968891449163679381948,164139664182435880450624285984445724581839690974,164139664182435880450624285984445724581839690973,true),(3,1,3,263046498153268869289841169760103745979453606473,131170719525491550837551991392559717449301719141,105105608090787531212845160273934614316406112499,true),(1259,1,2,285530586180928701239877406410171596196201455685,115293395662212777871658085156407391818727373116,100279816612857461407665173383545802635436417307,true),(620549,1,2,176092313039733651773384863233923720161262155692,202669012456122926118775448940816118240272779731,108713684052657509108875532484124787187186216880,true),(4130571521,1,2,146892944957589537909546677403157062946525081555,206205169581410763927251085721420678224881213913,92269241490667810861557655090406474057462169749,true),(6302814509,1,2,314712501985171684116382238917322734874396371159,12726129734423985784278948317038040745189191893,12200195940625765040887780365490082564020199057,true),(1344979941508128271,1,2,147208187548233937682079664217454026959296001351,17710486805916649899051087242248184318735367026,7941799674934641003374054583350995644143129351,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p638,⟨p639,⟨p642,⟨p645,⟨p652,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p654:P 190405742997437509765591771765257783969777776039903141588471:=nm1 (N:=190405742997437509765591771765257783969777776039903141588471) (F:=190405742997437509765591771765257783969777776039903141588470) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,190405742997437509765591771765257783969777776039903141588470,95202871498718754882795885882628891984888888019951570794235,95202871498718754882795885882628891984888888019951570794234,true),(5,1,2,112776931754714274999068627271548809732040162409505127894338,15611994450891493720362982170839727201460691968347722322665,9246952350417619358142726286670133446180449460514922988824,true),(29,1,2,107550460147534464966991942153620867494800826281503115903884,32310632913915500195917022218114510476943552603650139080908,18250623026619798070785859499696645481904930668284875400853,true),(739,1,2,178058258832916000488047289026602309820145867631094869386793,74298760200239424478246701257935417023369813707218146568261,69480613695969415622089233483332419707934824574025922283441,true),(2706413,1,2,45354232892424342550683990207644770166967032595766452159237,66604659821745361438322513069357119775861353837822532959350,15865084769616385177104636813772891286704088858748421755169,true),(328279328364871760901248571968891449163679381949,1,2,129998802534469199710524315872189034251394365249689622624441,21490645761298373292946593618186673227575044547446923312697,14672657298466324489884236023797300725436531673540453307649,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p73,⟨p635,⟨p637,⟨p653,trivial⟩⟩⟩⟩⟩⟩
lemma p655:P 9547:=sm (p:=9547) (fuel:=49) (by decide +kernel)
lemma p656:P 122693:=sm (p:=122693) (fuel:=175) (by decide +kernel)
lemma p657:P 14723161:=nm1 (N:=14723161) (F:=14723160) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,3,7,14723160,7361580,7361579,true),(3,1,2,14653351,9838710,9792059,true),(5,1,2,10356942,8907303,6265802,true),(122693,1,2,11685903,11120400,8826359,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p656,trivial⟩⟩⟩⟩
lemma p658:P 10376207:=nm1 (N:=10376207) (F:=10376206) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,10376206,5188103,5188102,true),(37,1,2,2168431,9298152,1943137,true),(281,1,2,8331252,4058950,3259007,true),(499,1,2,1533082,2068438,305611,true)]) (by decide +kernel) ⟨p3,⟨p38,⟨p211,⟨p549,trivial⟩⟩⟩⟩
lemma p659:P 34801798279:=nm1 (N:=34801798279) (F:=34801798278) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,34801798278,17400899139,17400899138,true),(3,1,2,5737427302,32889322511,5422136390,true),(13,1,2,284843969,24582151519,201198729,true),(43,1,2,19569438393,10170949192,5719237897,true),(10376207,1,2,4310682466,15772329447,1953620426,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p85,⟨p658,trivial⟩⟩⟩⟩⟩
lemma p660:P 139:=sm (p:=139) (fuel:=6) (by decide +kernel)
lemma p661:P 1429:=sm (p:=1429) (fuel:=19) (by decide +kernel)
lemma p662:P 3872591:=nm1 (N:=3872591) (F:=3872590) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,3872590,1936295,1936294,true),(5,1,2,3380732,562402,490971,true),(271,1,2,2016496,1272579,662644,true),(1429,1,2,3195130,1849476,1525933,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p76,⟨p661,trivial⟩⟩⟩⟩
lemma p663:P 797746000819:=nm1 (N:=797746000819) (F:=797746000818) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,797746000818,398873000409,398873000408,true),(3,1,2,648418111174,581606630427,472737277730,true),(13,1,2,152757059268,794323637994,152101725263,true),(19,1,2,650124238031,393046015495,320313409371,true),(139,1,2,585935963144,233415438531,171441160028,true),(3872591,1,2,303129187437,237513592218,90250909613,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p42,⟨p660,⟨p662,trivial⟩⟩⟩⟩⟩⟩
lemma p664:P 10883:=sm (p:=10883) (fuel:=52) (by decide +kernel)
lemma p665:P 16447:=sm (p:=16447) (fuel:=64) (by decide +kernel)
lemma p666:P 2244324727:=nm1 (N:=2244324727) (F:=2244324726) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,2244324726,1122162363,1122162362,true),(3,3,2,431134123,2100613352,403527209,true),(7,1,2,1068215578,1233543030,587120867,true),(19,2,2,774998306,1351191148,466586157,true),(16447,1,2,144031843,333812396,21422753,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p42,⟨p665,trivial⟩⟩⟩⟩⟩
lemma p667:P 8977298909:=nm1 (N:=8977298909) (F:=8977298908) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,8977298908,4488649454,4488649453,true),(2244324727,1,2,16,598486594,1,true)]) (by decide +kernel) ⟨p3,⟨p666,trivial⟩⟩
lemma p668:P 73079558131931957:=nm1 (N:=73079558131931957) (F:=73079558131931956) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,73079558131931956,36539779065965978,36539779065965977,true),(11,1,2,4969608514455187,51762805050160011,3520011386015185,true),(17,1,2,60469111526999379,45058872683948920,37283613465309587,true),(10883,1,2,13228419291218546,29693888394472624,5375007951739347,true),(8977298909,1,2,58730977910456880,18668199800311505,15002849745215142,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p21,⟨p664,⟨p667,trivial⟩⟩⟩⟩⟩
lemma p669:P 4663914019309467926317941822641:=nm1 (N:=4663914019309467926317941822641) (F:=4663914019309467926317941822640) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,4663914019309467926317941822640,2331957009654733963158970911320,2331957009654733963158970911319,true),(5,1,2,1488640240883292482961335028816,4415888841508089024316531924984,1409474917745102999165116572599,true),(797746000819,1,2,2720746133046575760364353017290,300566833343839903784587903225,175339006284550720341822888064,true),(73079558131931957,1,2,3039692688878030887696232822487,1010351266947712457235299990209,658493562836805507799595655653,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p663,⟨p668,trivial⟩⟩⟩⟩
lemma p670:P 1269933742424118663570508981650795713120580337:=nm1 (N:=1269933742424118663570508981650795713120580337) (F:=1269933742424118663570508981650795713120580336) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,4,5,1269933742424118663570508981650795713120580336,634966871212059331785254490825397856560290168,634966871212059331785254490825397856560290167,true),(3,1,2,694768737254884231089803526744468192471115751,191721668389744810826901818302109173549821528,104889111141561609409404293783126770457353727,true),(163,1,2,1012031827547199006254302430603353962793694051,612304788464695564524756419200267462106563113,487956114074867737434230775952444454708234177,true),(34801798279,1,2,755644944306945272257462451777211454565743231,441927598654334834958925800754773352295271780,262958880858944166618525864077585413340021927,true),(4663914019309467926317941822641,1,2,874380510943804897290003906689157373527669891,789682468082763934533233393495930513962523223,543715736387585518999767705092645988909559037,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p224,⟨p659,⟨p669,trivial⟩⟩⟩⟩⟩
lemma p671:P 301672519902605097421441125170142512286262164251373023098511:=nm1 (N:=301672519902605097421441125170142512286262164251373023098511) (F:=301672519902605097421441125170142512286262164251373023098510) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,301672519902605097421441125170142512286262164251373023098510,150836259951302548710720562585071256143131082125686511549255,150836259951302548710720562585071256143131082125686511549254,true),(5,1,2,16927812494263305195656976555212413163693979507708673112476,122745780510148977469607240831343605304645007901103368465033,6887659365223667270836908735123407935152131522635142244334,true),(13,2,2,176461182187743730488011494880860676768072474923970515365870,27517521285122055155221538821567218159362280674221771899215,16096177200418270040418726206550378898266685407526194984894,true),(9547,1,2,268629004248762349093569771566623768503472373869586704016842,46583894602361510026181372893056382711551280483242687336671,41481356091372658579659759914584035740131091753694601699210,true),(14723161,1,2,191288449276870118840945982183457516900123329706204602181399,268623091357543478964292462575826182712579655950269031145801,170332036217064039648349469314668646899377783729334330850027,true),(1269933742424118663570508981650795713120580337,1,2,291532785754871619653052805270163838783433858985193142330114,196232683208557611396730561954195394065122475655068800795794,189636963984700009528638667793020968187779252986454831910111,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p40,⟨p655,⟨p657,⟨p670,trivial⟩⟩⟩⟩⟩⟩
lemma p672:P 29671:=sm (p:=29671) (fuel:=86) (by decide +kernel)
lemma p673:P 19813:=sm (p:=19813) (fuel:=70) (by decide +kernel)
lemma p674:P 27449:=sm (p:=27449) (fuel:=83) (by decide +kernel)
lemma p675:P 3577425809387:=nm1 (N:=3577425809387) (F:=3577425809386) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3577425809386,1788712904693,1788712904692,true),(11,1,2,2022936356762,3411142814529,1928907875464,true),(13,1,2,3018628002842,1241458885417,1047541655808,true),(23,1,2,1279700422661,2861072259114,1023449702197,true),(19813,1,2,1282852989436,817779789012,293253110737,true),(27449,1,2,579115378452,403645517776,65342326925,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p40,⟨p44,⟨p673,⟨p674,trivial⟩⟩⟩⟩⟩⟩
lemma p676:P 1511:=sm (p:=1511) (fuel:=19) (by decide +kernel)
lemma p677:P 14153:=sm (p:=14153) (fuel:=59) (by decide +kernel)
lemma p678:P 2138518301:=nm1 (N:=2138518301) (F:=2138518300) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,2138518300,1069259150,1069259149,true),(5,2,2,1034517325,1051631475,508731199,true),(1511,1,2,1056318705,185792984,91772235,true),(14153,1,2,735588082,1304498369,448709488,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p676,⟨p677,trivial⟩⟩⟩⟩
lemma p679:P 35875783017577:=nm1 (N:=35875783017577) (F:=35875783017576) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,35875783017576,17937891508788,17937891508787,true),(3,2,2,28778949748289,2365611089762,1897653429415,true),(233,1,2,25338301946177,17619726783483,12444437999591,true),(2138518301,1,2,11265801516167,826763992224,259622459879,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p447,⟨p678,trivial⟩⟩⟩⟩
lemma p680:P 8707:=sm (p:=8707) (fuel:=47) (by decide +kernel)
lemma p681:P 600973:=sm (p:=600973) (fuel:=388) (by decide +kernel)
lemma p682:P 9615569:=nm1 (N:=9615569) (F:=9615568) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,9615568,4807784,4807783,true),(600973,1,2,65536,3922084,26731,true)]) (by decide +kernel) ⟨p3,⟨p681,trivial⟩⟩
lemma p683:P 2442354527:=nm1 (N:=2442354527) (F:=2442354526) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,2442354526,1221177263,1221177262,true),(127,1,2,2050631721,1330837401,1117387897,true),(9615569,1,2,2397780077,1153835857,1132777653,true)]) (by decide +kernel) ⟨p3,⟨p423,⟨p682,trivial⟩⟩⟩
lemma p684:P 5443:=sm (p:=5443) (fuel:=37) (by decide +kernel)
lemma p685:P 1179802909:=nm1 (N:=1179802909) (F:=1179802908) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1179802908,589901454,589901453,true),(3,5,2,257818653,700595721,153098999,true),(223,1,2,848198563,95626522,68749007,true),(5443,1,2,985159183,489164784,408462443,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p491,⟨p684,trivial⟩⟩⟩⟩
lemma p686:P 13709309802581:=nm1 (N:=13709309802581) (F:=13709309802580) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,13709309802580,6854654901290,6854654901289,true),(5,1,2,4540253732394,10374281067861,3435757818412,true),(7,1,2,3231075735623,8667524845914,2042803731247,true),(83,1,2,9684891970029,7039938393031,4973338832807,true),(1179802909,1,2,4770321171323,12123224365980,4218423442939,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p15,⟨p685,trivial⟩⟩⟩⟩⟩
lemma p687:P 1251857457179810953095191501447:=nm1 (N:=1251857457179810953095191501447) (F:=1251857457179810953095191501446) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,1251857457179810953095191501446,625928728589905476547595750723,625928728589905476547595750722,true),(19,1,2,200951478071988507254429700403,9356770788031790203100324085,1501973654469928679521447327,true),(113,1,2,209846301936978252463404401670,258035073121310766216618581396,43253890891482956675979392709,true),(8707,1,2,264355352208267532506574304742,792561482012351667602138629203,167365596236559024052349305426,true),(2442354527,1,2,139295101536064052971212302079,877868158877324567243780274079,97681036786387425818778035063,true),(13709309802581,1,2,186145967254194512282923485488,1114481113065436384696988384057,165718679541562965164777671514,true)]) (by decide +kernel) ⟨p3,⟨p42,⟨p210,⟨p680,⟨p683,⟨p686,trivial⟩⟩⟩⟩⟩⟩
lemma p688:P 734141558917418931896858707922970454688702078835991626078373103:=nm1 (N:=734141558917418931896858707922970454688702078835991626078373103) (F:=734141558917418931896858707922970454688702078835991626078373102) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,1,5,734141558917418931896858707922970454688702078835991626078373102,367070779458709465948429353961485227344351039417995813039186551,367070779458709465948429353961485227344351039417995813039186550,true),(7,1,3,142963097549985027786674387563348389092095394215185212110274884,339853324186313783857994136644260324840905386082013517821478842,66181356099743687954548931823699080352559438909773774669896995,true),(11,1,2,117950306875333944043800570472861753681896042631029657653436117,337591484187042329569426893552295325545233802674150332823431487,54238884414988137654829850334756581706134392956005925868414597,true),(29671,1,2,173695502344420660107993874400800210829121375223846089025538482,513169691568700577243346958783611109729092616797344959740580571,121414278053401113795414554463108938638590804931185583760682550,true),(3577425809387,1,2,158142102998567935086843255215869582610097386630436485592839199,450200306998701928620582230458410056883083777591763559782674207,96978058869684799961988547483706196633712034261359102094160495,true),(35875783017577,1,2,439247685149543480846438587497383466249996692312586603195028177,382919011055389440534587484260119575759204647117248385506402586,229106072477163882364874329069758443851930030184283434612174545,true),(1251857457179810953095191501447,1,2,251627681840718151058566796177505451344679663601736071877916354,713057081119760036678074621208204200109416509969469587657324698,244400958048006412214347059191031541382538585571280047869293431,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p5,⟨p672,⟨p675,⟨p679,⟨p687,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p689:P 1468283117834837863793717415845940909377404157671983252156746207:=nm1 (N:=1468283117834837863793717415845940909377404157671983252156746207) (F:=1468283117834837863793717415845940909377404157671983252156746206) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,1468283117834837863793717415845940909377404157671983252156746206,734141558917418931896858707922970454688702078835991626078373103,734141558917418931896858707922970454688702078835991626078373102,true),(734141558917418931896858707922970454688702078835991626078373103,1,2,4,489427705944945954597905805281980303125801385890661084052248736,1,true)]) (by decide +kernel) ⟨p3,⟨p688,trivial⟩⟩
lemma p690:P 2657:=sm (p:=2657) (fuel:=26) (by decide +kernel)
lemma p691:P 5647:=sm (p:=5647) (fuel:=38) (by decide +kernel)
lemma p692:P 1049:=sm (p:=1049) (fuel:=16) (by decide +kernel)
lemma p693:P 2171431:=nm1 (N:=2171431) (F:=2171430) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,2171430,1085715,1085714,true),(3,2,3,1025007,1105951,522055,true),(5,1,2,581931,1093753,293119,true),(23,1,2,1601596,613461,452474,true),(1049,1,2,631534,1214645,353264,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p44,⟨p692,trivial⟩⟩⟩⟩⟩
lemma p694:P 50593:=sm (p:=50593) (fuel:=112) (by decide +kernel)
lemma p695:P 31827109806157:=nm1 (N:=31827109806157) (F:=31827109806156) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,31827109806156,15913554903078,15913554903077,true),(3,1,2,27969496126893,11894907828473,10453182223095,true),(7,1,2,30811913177796,7271947652871,7039992669092,true),(109,1,2,17909950457291,907333107855,510580166057,true),(127,1,2,14450613759356,15706908913624,7131482420067,true),(541,1,2,15938327588455,30340619594766,15193925470559,true),(50593,1,2,30741317000123,7505933122399,7249865630361,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p403,⟨p423,⟨p161,⟨p694,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p696:P 2677:=sm (p:=2677) (fuel:=26) (by decide +kernel)
lemma p697:P 71011:=sm (p:=71011) (fuel:=133) (by decide +kernel)
lemma p698:P 1129:=sm (p:=1129) (fuel:=17) (by decide +kernel)
lemma p699:P 182867:=sm (p:=182867) (fuel:=214) (by decide +kernel)
lemma p700:P 1861:=sm (p:=1861) (fuel:=22) (by decide +kernel)
lemma p701:P 1655671:=nm1 (N:=1655671) (F:=1655670) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1655670,827835,827834,true),(3,1,2,298046,452541,81464,true),(5,1,2,473174,329610,94199,true),(229,1,2,1295619,65325,51119,true),(241,1,2,564218,1517191,517026,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p494,⟨p160,trivial⟩⟩⟩⟩⟩
lemma p702:P 67786482083:=nm1 (N:=67786482083) (F:=67786482082) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,67786482082,33893241041,33893241040,true),(11,1,2,18478489627,33186500481,9046588435,true),(1861,1,2,64264731372,55316317616,52442436645,true),(1655671,1,2,42982107549,42552820032,26981926645,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p700,⟨p701,trivial⟩⟩⟩⟩
lemma p703:P 26366548139548347637597:=nm1 (N:=26366548139548347637597) (F:=26366548139548347637596) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,26366548139548347637596,13183274069774173818798,13183274069774173818797,true),(3,1,3,8702201786422182833606,5888115451042054934663,1943355213793107020362,true),(157,1,2,14168307232022087062062,4351957185844543084447,2338564234624455009178,true),(1129,1,2,5340757252536599334777,9248684118532990774035,1873395657294457635347,true),(182867,1,2,20862779746684503942470,4344113797976157603290,3437320990295628201397,true),(67786482083,1,2,11013613494114046588260,15804308998196265126506,6601643488803843196449,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p580,⟨p698,⟨p699,⟨p702,trivial⟩⟩⟩⟩⟩⟩
lemma p704:P 4230285930109315303610060120272997:=nm1 (N:=4230285930109315303610060120272997) (F:=4230285930109315303610060120272996) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,4230285930109315303610060120272996,2115142965054657651805030060136498,2115142965054657651805030060136497,true),(211,1,2,279975510300213857194501287530463,3093961787669806276916768206517765,204769498956736356192638027767857,true),(2677,1,2,3828228378599201381036987382526164,1480610375900813048231796070036569,1339889253898601886217493114286418,true),(71011,1,2,2782703769375496164572274929847377,2110340993856949868745294906376410,1388193123418873589705219546576947,true),(26366548139548347637597,1,2,3339935769029188150180008370352450,2162203967325402616876637977494943,1707123936707586908932512532296198,true)]) (by decide +kernel) ⟨p3,⟨p595,⟨p696,⟨p697,⟨p703,trivial⟩⟩⟩⟩⟩
lemma p705:P 3737333862892281663608859051507908823612325984598611411785736693:=nm1 (N:=3737333862892281663608859051507908823612325984598611411785736693) (F:=3737333862892281663608859051507908823612325984598611411785736692) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,3737333862892281663608859051507908823612325984598611411785736692,1868666931446140831804429525753954411806162992299305705892868346,1868666931446140831804429525753954411806162992299305705892868345,true),(3,1,2,1095435826246876622862205697140343383374735685987817302322996618,880632678881801680248884451455855146745863432870264703154246691,258118921563066933990400643680123835185965113569813361693464722,true),(71,1,2,1418480339926883114423039034478012012940953306491547943217092733,435274646673645036426716313698428694242402035755514969572837902,165205612189370951974276685151626893916139817912051105485884491,true),(2657,1,2,2127027621411916889833637135264448329134668043750912325264842133,2196673406126720875915857939988840539388411411581467748065049933,1250192030325229044793641693098270837482715847668261578844445335,true),(5647,1,2,3245621368290727053607928534443968814054685943876381914814363287,1133478119979863026137315926808737856212958352136062725519769686,984348988251648835082407814882656170090675465315929993115674615,true),(2171431,1,2,1162780698932916116351293849882528128384894757000224636077057817,2385894379219255284949455873281295559947064094862652172935442578,742313112937066604040302703930915590554725677910738105876831379,true),(31827109806157,1,2,2379465538790047223884454441281158973827950382157924870661938140,3735036796910450186180477393843753044642541555147158732859361164,2378003055227001290687103618692208817266543739095662735843353815,true),(4230285930109315303610060120272997,1,2,415070353477374394337799151895574574292842157444069050898733928,2886156687273292352202680601708277367825850396540342117605569490,320538148403612717526161646219616704358211948410058008693672553,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p66,⟨p690,⟨p691,⟨p693,⟨p695,⟨p704,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p706:P 1181:=sm (p:=1181) (fuel:=17) (by decide +kernel)
lemma p707:P 661:=sm (p:=661) (fuel:=13) (by decide +kernel)
lemma p708:P 1193767:=nm1 (N:=1193767) (F:=1193766) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1193766,596883,596882,true),(3,1,3,679699,967200,550697,true),(7,1,2,590821,391491,193757,true),(43,1,2,536745,891720,400937,true),(661,1,2,549479,846683,389719,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p85,⟨p707,trivial⟩⟩⟩⟩⟩
lemma p709:P 3691:=sm (p:=3691) (fuel:=30) (by decide +kernel)
lemma p710:P 13280219:=nm1 (N:=13280219) (F:=13280218) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,13280218,6640109,6640108,true),(7,1,2,11242847,4321871,3658835,true),(257,1,2,7275973,4920769,2695993,true),(3691,1,2,12178223,6434609,5900663,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p62,⟨p709,trivial⟩⟩⟩⟩
lemma p711:P 2663:=sm (p:=2663) (fuel:=26) (by decide +kernel)
lemma p712:P 3738853:=nm1 (N:=3738853) (F:=3738852) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,3738852,1869426,1869425,true),(3,3,2,2417378,440491,284802,true),(13,1,2,1618179,983194,425527,true),(2663,1,2,274679,3675463,270021,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p711,trivial⟩⟩⟩⟩
lemma p713:P 1039:=sm (p:=1039) (fuel:=16) (by decide +kernel)
lemma p714:P 53161:=sm (p:=53161) (fuel:=115) (by decide +kernel)
lemma p715:P 99111506489137:=nm1 (N:=99111506489137) (F:=99111506489136) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,4,5,99111506489136,49555753244568,49555753244567,true),(3,2,2,56934555230059,80133321412450,46032546324227,true),(17,1,2,62586749675339,57113535504578,36065949114499,true),(733,1,2,4463878327593,3447070807962,155252454719,true),(1039,1,2,54119434250575,31127743766258,16997177641643,true),(53161,1,2,97410132249345,70608263654427,69396183592751,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p202,⟨p713,⟨p714,trivial⟩⟩⟩⟩⟩⟩
lemma p716:P 35353:=sm (p:=35353) (fuel:=94) (by decide +kernel)
lemma p717:P 72623:=sm (p:=72623) (fuel:=135) (by decide +kernel)
lemma p718:P 13807:=sm (p:=13807) (fuel:=59) (by decide +kernel)
lemma p719:P 2457647:=nm1 (N:=2457647) (F:=2457646) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,2457646,1228823,1228822,true),(89,1,2,2017247,1981186,1626165,true),(13807,1,2,1025334,2188664,913113,true)]) (by decide +kernel) ⟨p3,⟨p213,⟨p718,trivial⟩⟩⟩
lemma p720:P 2711:=sm (p:=2711) (fuel:=26) (by decide +kernel)
lemma p721:P 4115299:=nm1 (N:=4115299) (F:=4115298) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,4115298,2057649,2057648,true),(3,1,2,755352,2491748,457353,true),(11,1,2,1905766,700607,324446,true),(23,1,2,1274556,856365,265226,true),(2711,1,2,2532411,840885,517451,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p44,⟨p720,trivial⟩⟩⟩⟩⟩
lemma p722:P 12723817670383918105500431:=nm1 (N:=12723817670383918105500431) (F:=12723817670383918105500430) (R:=1) (t0:=0) (bases:=[7,3,2]) (ws:=[(2,1,7,12723817670383918105500430,6361908835191959052750215,6361908835191959052750214,true),(5,1,3,816227274857803698062629,3143710819960019000276049,201667658401736119756141,true),(7,2,2,5791653209874740356006019,9407562507145438328231433,4282153438777006749137503,true),(35353,1,2,10428229582609685275596515,8822083772927315104018191,7230433299530737336138483,true),(72623,1,2,2289261483606631068722672,3469061271963183640617283,624151379712211911486132,true),(2457647,1,2,6995940448086239579715994,11412109197583984214571466,6274723388970553727571127,true),(4115299,1,2,5603202185198141725846226,11799041107395730979416983,5195957269183946093188954,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p716,⟨p717,⟨p719,⟨p721,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p723:P 37719844348992901506192584373294830715047840729:=nm1 (N:=37719844348992901506192584373294830715047840729) (F:=37719844348992901506192584373294830715047840728) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,37719844348992901506192584373294830715047840728,18859922174496450753096292186647415357523920364,18859922174496450753096292186647415357523920363,true),(3738853,1,2,34583060845589836459958892648913854718120930076,757132018409391930951825267958628343600737438,694168894721203741800191750735870545186707281,true),(99111506489137,1,2,18972398575977546524159010993916628211756599394,5433345940919100369007906209796664082083876533,2732874606759590098111808037516428985306240692,true),(12723817670383918105500431,1,2,16128155944165009259600238568717532981045878662,17358027244713588351104263561303210456112111790,7421901524715072786691651789886903397896677741,true)]) (by decide +kernel) ⟨p3,⟨p712,⟨p715,⟨p722,trivial⟩⟩⟩⟩
lemma p724:P 55085741329435504592121047702593981601754339938799984729356891407:=nm1 (N:=55085741329435504592121047702593981601754339938799984729356891407) (F:=55085741329435504592121047702593981601754339938799984729356891406) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,55085741329435504592121047702593981601754339938799984729356891406,27542870664717752296060523851296990800877169969399992364678445703,27542870664717752296060523851296990800877169969399992364678445702,true),(3,1,3,43042208404098276201301324517724214166661009565451151129818315149,40738338528069412525020606196685910212867336750316267686084119690,31831614037385936851603235166567740072389912981726363037453838617,true),(13,1,2,6667703423643716694726842282726670880451968159039733806162287341,47773899931420961965591094567506723130330525666712050231443543617,5782661509963782785269864535445935315354246255899345347891568997,true),(1181,1,2,13687512626624930155520655325890388219213320252335398675095090084,6446765901437753245714045716463557636885428313137848406358913264,1601869876800086729642411186447181329830487769701740899946692673,true),(1193767,1,2,21652836637397188119038268270938032037554123523421015535127571330,43188172057463586720469393964190287270828667730633942277759248606,16976197681274702276806706948039924789592645267723017502743507539,true),(13280219,1,2,23589808470850832498050677245982223699045034737075194914188507819,52264989565308099128958588883759337235541170094941907975616157230,22381855337178046854507106969032391719795618539754809703491489477,true),(37719844348992901506192584373294830715047840729,1,2,47580578199493261100924395842752205210835938610468732920883864138,37446309540782135166934376354455319717299974316903131959414826532,32344432813061558440055461623215089014688919152145773315939459469,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p706,⟨p708,⟨p710,⟨p723,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p725:P 191:=sm (p:=191) (fuel:=7) (by decide +kernel)
lemma p726:P 1429063:=nm1 (N:=1429063) (F:=1429062) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1429062,714531,714530,true),(3,1,2,193929,888065,120513,true),(29,1,2,81868,129069,7394,true),(43,1,2,1263112,908725,803198,true),(191,1,2,1394234,973921,950184,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p73,⟨p85,⟨p725,trivial⟩⟩⟩⟩⟩
lemma p727:P 5716253:=nm1 (N:=5716253) (F:=5716252) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,5716252,2858126,2858125,true),(1429063,1,2,16,4954086,13,true)]) (by decide +kernel) ⟨p3,⟨p726,trivial⟩⟩
lemma p728:P 11432507:=nm1 (N:=11432507) (F:=11432506) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,11432506,5716253,5716252,true),(5716253,1,2,4,3810836,1,true)]) (by decide +kernel) ⟨p3,⟨p727,trivial⟩⟩
lemma p729:P 205785127:=nm1 (N:=205785127) (F:=205785126) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,205785126,102892563,102892562,true),(3,2,2,145167202,157396059,111032054,true),(11432507,1,2,262144,150111365,191222,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p728,trivial⟩⟩⟩
lemma p730:P 19221977142817:=nm1 (N:=19221977142817) (F:=19221977142816) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,5,5,19221977142816,9610988571408,9610988571407,true),(3,1,3,660640812682,19001763538589,653072283524,true),(7,1,5,10473262376658,10240106127435,5579411391482,true),(139,1,2,18941537881337,1574988556214,1552010242159,true),(205785127,1,2,447456179402,16309332571944,379654579079,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p660,⟨p729,trivial⟩⟩⟩⟩⟩
lemma p731:P 620393:=sm (p:=620393) (fuel:=394) (by decide +kernel)
lemma p732:P 28643:=sm (p:=28643) (fuel:=85) (by decide +kernel)
lemma p733:P 1775867:=nm1 (N:=1775867) (F:=1775866) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1775866,887933,887932,true),(31,1,2,330110,514826,95699,true),(28643,1,2,1267964,1763514,1259143,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p732,trivial⟩⟩⟩
lemma p734:P 99448553:=nm1 (N:=99448553) (F:=99448552) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,99448552,49724276,49724275,true),(7,1,2,58746057,6322771,3734975,true),(1775867,1,2,55386832,96516030,53753593,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p733,trivial⟩⟩⟩
lemma p735:P 5009:=sm (p:=5009) (fuel:=35) (by decide +kernel)
lemma p736:P 43963:=sm (p:=43963) (fuel:=105) (by decide +kernel)
lemma p737:P 3082949339:=nm1 (N:=3082949339) (F:=3082949338) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3082949338,1541474669,1541474668,true),(7,1,2,2441738407,1867600085,1479165031,true),(5009,1,2,203496435,2585149936,170638157,true),(43963,1,2,1469876114,1239889092,591149305,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p735,⟨p736,trivial⟩⟩⟩⟩
lemma p738:P 6165898679:=nm1 (N:=6165898679) (F:=6165898678) (R:=1) (t0:=0) (bases:=[13,2]) (ws:=[(2,1,13,6165898678,3082949339,3082949338,true),(3082949339,1,2,4,2055299560,1,true)]) (by decide +kernel) ⟨p3,⟨p737,trivial⟩⟩
lemma p739:P 574163:=sm (p:=574163) (fuel:=379) (by decide +kernel)
lemma p740:P 1148327:=nm1 (N:=1148327) (F:=1148326) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,1148326,574163,574162,true),(574163,1,2,4,382776,1,true)]) (by decide +kernel) ⟨p3,⟨p739,trivial⟩⟩
lemma p741:P 137799241:=nm1 (N:=137799241) (F:=137799240) (R:=1) (t0:=0) (bases:=[7,2,3]) (ws:=[(2,3,7,137799240,68899620,68899619,true),(3,1,2,72548473,113616416,59816711,true),(5,1,3,135706316,38466573,37882334,true),(1148327,1,2,91374426,73016811,48417314,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p740,trivial⟩⟩⟩⟩
lemma p742:P 6338765087:=nm1 (N:=6338765087) (F:=6338765086) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,6338765086,3169382543,3169382542,true),(23,1,2,3213922800,104637767,53054136,true),(137799241,1,2,2112946877,4497577076,1499210225,true)]) (by decide +kernel) ⟨p3,⟨p44,⟨p741,trivial⟩⟩⟩
lemma p743:P 50710120697:=nm1 (N:=50710120697) (F:=50710120696) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,50710120696,25355060348,25355060347,true),(6338765087,1,2,256,22272680463,112,true)]) (by decide +kernel) ⟨p3,⟨p742,trivial⟩⟩
lemma p744:P 10267:=sm (p:=10267) (fuel:=51) (by decide +kernel)
lemma p745:P 421717:=sm (p:=421717) (fuel:=325) (by decide +kernel)
lemma p746:P 233807495707:=nm1 (N:=233807495707) (F:=233807495706) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,233807495706,116903747853,116903747852,true),(3,3,2,214220814533,6528893724,5981950781,true),(10267,1,2,50163660324,155941053331,33457327816,true),(421717,1,2,16924946428,9614601019,695985416,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p744,⟨p745,trivial⟩⟩⟩⟩
lemma p747:P 1402844974243:=nm1 (N:=1402844974243) (F:=1402844974242) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1402844974242,701422487121,701422487120,true),(3,1,2,144248507818,1354762138303,139304356850,true),(233807495707,1,2,64,1113369027177,50,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p746,trivial⟩⟩⟩
lemma p748:P 1136620164594136465945264123823912120601184574563:=nm1 (N:=1136620164594136465945264123823912120601184574563) (F:=1136620164594136465945264123823912120601184574562) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1136620164594136465945264123823912120601184574562,568310082297068232972632061911956060300592287281,568310082297068232972632061911956060300592287280,true),(3,1,2,230422386896650673022373666814602805037973323324,680939314097207419622718193611073812054798608600,138044059901113679296508105257808419836648656973,true),(7,1,2,86644511454683977616261385577021472578609935134,644882164521557245022786551672364124377600596146,49159342611840296389780770690074189524214771459,true),(620393,1,2,428152819409912604499293141885045814281192010250,560855576144924517785027740353137156475277793582,211268375916915467077813684365542874749989832959,true),(99448553,1,2,584399272816319273385861954739211366765904437972,320497671865248618512299755494684491579780607739,164785574118557941341371863112696489298500959136,true),(6165898679,1,2,62955061618282889312048436799469681478597135056,561819419804981314520151689834260738928887926274,31118026315150068660970789526112259213451275263,true),(50710120697,1,2,59292597894364283519341332509189460370202483531,798253703071890961494992969845907770385284221142,41641471186488802687575700071421156742581476393,true),(1402844974243,1,2,870458691068996294115131983534164768257316142982,238556277625310057805113359362992193865584007651,182693736778960107697011259539056088493208654010,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p731,⟨p734,⟨p738,⟨p743,⟨p747,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p749:P 693065010227546039229893674189837127277242543329705396698337888063:=nm1 (N:=693065010227546039229893674189837127277242543329705396698337888063) (F:=693065010227546039229893674189837127277242543329705396698337888062) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,693065010227546039229893674189837127277242543329705396698337888062,346532505113773019614946837094918563638621271664852698349168944031,346532505113773019614946837094918563638621271664852698349168944030,true),(3,1,3,161987274535408626721382474566760168842439569092878342932207773453,408047581973227817246134957937638028570681839188844150154822667557,95371306744955350569413977976141866211347216215776261255266304901,true),(17,1,2,449612418296795344262179323811315858680893648518242328312371231127,106682311906227871973219551745065587584952508080162762406610066417,69208070726156113247281943118116519433747266847532745955636045707,true),(311,1,2,214886595416616599842267848598533291282052664241139042831617619271,433761748467865948552610866155468942125548026705026775373743105794,134488949773436257513709352793381523714226888314277031422876126133,true),(19221977142817,1,2,544002533893029677797759590276491209203238161906173302155403100280,170247290070941259503630388673648610048041461090661814140421616026,133630980961809739934662851865456838814648827983435645591233145131,true),(1136620164594136465945264123823912120601184574563,1,2,615439811576689656200417459530170324228251116613509487031398411171,15852139905964962018980566096850307372184312567503085642112060202,14076656378326344458663481695790898434031846694638806946359003053,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p236,⟨p730,⟨p748,trivial⟩⟩⟩⟩⟩⟩
lemma p750:P 3365629:=nm1 (N:=3365629) (F:=3365628) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,3365628,1682814,1682813,true),(3,1,3,892415,824404,218595,true),(7,1,2,42778,2630300,33431,true),(103,1,2,1898716,3052832,1722251,true),(389,1,2,1250859,1185296,440523,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p163,⟨p67,trivial⟩⟩⟩⟩⟩
lemma p751:P 111469632481:=nm1 (N:=111469632481) (F:=111469632480) (R:=1) (t0:=0) (bases:=[19,2]) (ws:=[(2,5,19,111469632480,55734816240,55734816239,true),(3,2,2,49688377250,20593751743,9179810526,true),(5,1,2,31802809918,103178340020,29437265219,true),(23,1,2,72677204988,51216095513,33392436930,true),(3365629,1,2,102333707250,10470240088,9612111031,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p44,⟨p750,trivial⟩⟩⟩⟩⟩
lemma p752:P 5483:=sm (p:=5483) (fuel:=37) (by decide +kernel)
lemma p753:P 165833:=sm (p:=165833) (fuel:=204) (by decide +kernel)
lemma p754:P 832703:=sm (p:=832703) (fuel:=456) (by decide +kernel)
lemma p755:P 27770645051:=nm1 (N:=27770645051) (F:=27770645050) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,27770645050,13885322525,13885322524,true),(5,2,2,18353828319,13272378932,8771815125,true),(23,1,2,10072174125,24442814460,8865198589,true),(29,1,2,17516697036,5807867652,3663388369,true),(832703,1,2,4079232076,15756183375,2314426924,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p44,⟨p73,⟨p754,trivial⟩⟩⟩⟩⟩
lemma p756:P 50501603349222068579:=nm1 (N:=50501603349222068579) (F:=50501603349222068578) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,50501603349222068578,25250801674611034289,25250801674611034288,true),(5483,1,2,2057950292914613865,10143155327525488386,413335579328315557,true),(165833,1,2,2306745868267620363,7877833479547762248,359833324581506725,true),(27770645051,1,2,13547112548441708191,9803936069685779707,2629917003532253251,true)]) (by decide +kernel) ⟨p3,⟨p752,⟨p753,⟨p755,trivial⟩⟩⟩⟩
lemma p757:P 70289:=sm (p:=70289) (fuel:=133) (by decide +kernel)
lemma p758:P 80633572709:=nm1 (N:=80633572709) (F:=80633572708) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,80633572708,40316786354,40316786353,true),(13,2,3,50398207684,61826587462,38643323005,true),(1697,1,2,21611491298,71090029281,19053621184,true),(70289,1,2,29690905758,52042836451,19163220734,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p612,⟨p757,trivial⟩⟩⟩⟩
lemma p759:P 37897779173231:=nm1 (N:=37897779173231) (F:=37897779173230) (R:=1) (t0:=0) (bases:=[19,2]) (ws:=[(2,1,19,37897779173230,18948889586615,18948889586614,true),(5,1,2,5129179780633,1089384750484,147440044177,true),(47,1,2,6107557037339,10120004306893,1630926794943,true),(80633572709,1,2,15540901907608,30242567035461,12401696827246,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p304,⟨p758,trivial⟩⟩⟩⟩
lemma p760:P 142039:=sm (p:=142039) (fuel:=188) (by decide +kernel)
lemma p761:P 8522341:=nm1 (N:=8522341) (F:=8522340) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,8522340,4261170,4261169,true),(3,1,2,8499540,2848380,2840759,true),(5,1,2,5458276,2255760,1444739,true),(142039,1,2,6244357,6017815,4409279,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p760,trivial⟩⟩⟩⟩
lemma p762:P 102268093:=nm1 (N:=102268093) (F:=102268092) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,102268092,51134046,51134045,true),(3,1,3,43339333,87821648,37217195,true),(8522341,1,2,4096,75121471,3008,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p761,trivial⟩⟩⟩
lemma p763:P 38428258625681:=nm1 (N:=38428258625681) (F:=38428258625680) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,38428258625680,19214129312840,19214129312839,true),(5,1,2,22531630600927,34374141799843,20154581366857,true),(7,1,2,13425374019185,13009825890606,4545139039663,true),(11,1,2,38191500304970,9881655670698,9820774322281,true),(61,1,2,33084935271011,32208852495277,27730317169449,true),(102268093,1,2,11042177859960,10205267738880,2932435283599,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p5,⟨p41,⟨p762,trivial⟩⟩⟩⟩⟩⟩
lemma p764:P 809728186630774570461295992917:=nm1 (N:=809728186630774570461295992917) (F:=809728186630774570461295992916) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,809728186630774570461295992916,404864093315387285230647996458,404864093315387285230647996457,true),(139,1,3,221288605065408224540560191854,484826329014713459670790840582,132496983330987650229359466585,true),(37897779173231,1,2,504043061766079766630667056625,73892714389755758445609005838,45997052613659643335973976483,true),(38428258625681,1,2,781305697080998367202295437560,170348202484915916871267118213,164368763847492709438012818698,true)]) (by decide +kernel) ⟨p3,⟨p660,⟨p759,⟨p763,trivial⟩⟩⟩⟩
lemma p765:P 103682635488288213933177881403234998453796688428749198456299098919:=nm1 (N:=103682635488288213933177881403234998453796688428749198456299098919) (F:=103682635488288213933177881403234998453796688428749198456299098918) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,103682635488288213933177881403234998453796688428749198456299098918,51841317744144106966588940701617499226898344214374599228149549459,51841317744144106966588940701617499226898344214374599228149549458,true),(3,1,2,32652974687911146036635016639419486123306985864433229845703417153,23676553600125689298847621587938504110163234188105322870198560588,7456503220244672707897216205340313425853552966561167620827499625,true),(17,1,3,70158854219149253819984255653405197500910619506328331255742266744,103369079141247527030280949889438785082131907220757121850465014141,69946680271815503224450149765839485438116768035234406029447597398,true),(223,1,2,9439578466620402787764533900632604123625337471363990697522300645,91792600715767718831200002146218269056636510097846078440923992731,8357073998273527620056866577878527679861604498334750967111358077,true),(111469632481,1,2,73864564590437923198011824676962444987563085454070518582751019778,64219471069070558143308689565154673545295065533167695297584771159,45750604683278359411179094350644996063521808223646749287434649018,true),(50501603349222068579,1,2,94273614992134825259725302994790748277716379738078403569622125121,57608318948744995533304095537052422947077490644472545222523053494,52380463279519546231720134969211353624205060002644632458948734441,true),(809728186630774570461295992917,1,2,74403781788714192542830495580224642429468267240449467844963429836,96203759621074383678053470650315731491041083501284277634259262163,69036859493303263362001765561656467539031554660446182543049421616,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p491,⟨p751,⟨p756,⟨p764,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p766:P 2488383251718917134396269153677639962891120522289980762951178374057:=nm1 (N:=2488383251718917134396269153677639962891120522289980762951178374057) (F:=2488383251718917134396269153677639962891120522289980762951178374056) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,2488383251718917134396269153677639962891120522289980762951178374056,1244191625859458567198134576838819981445560261144990381475589187028,1244191625859458567198134576838819981445560261144990381475589187027,true),(3,1,2,513646939861548833031842958271991109872447433795014034749463159728,658245437285789433788142065135216284339557696164988909400571738109,135873665885718056815297565625935872643261857267538523169587436706,true),(103682635488288213933177881403234998453796688428749198456299098919,1,2,16777216,889143546903035413239166997243538633594419612174154638168339337802,5994797,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p765,trivial⟩⟩⟩
lemma p767:P 86861:=sm (p:=86861) (fuel:=147) (by decide +kernel)
lemma p768:P 687823:=sm (p:=687823) (fuel:=415) (by decide +kernel)
lemma p769:P 119681203:=nm1 (N:=119681203) (F:=119681202) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,119681202,59840601,59840600,true),(3,1,2,71340540,56007288,33385277,true),(29,1,2,79947354,110289163,73673446,true),(687823,1,2,82906362,19137323,13256934,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p73,⟨p768,trivial⟩⟩⟩⟩
lemma p770:P 718087219:=nm1 (N:=718087219) (F:=718087218) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,718087218,359043609,359043608,true),(3,1,2,236870399,160405606,52911873,true),(119681203,1,2,64,262158826,23,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p769,trivial⟩⟩⟩
lemma p771:P 599:=sm (p:=599) (fuel:=12) (by decide +kernel)
lemma p772:P 320533:=sm (p:=320533) (fuel:=283) (by decide +kernel)
lemma p773:P 607:=sm (p:=607) (fuel:=12) (by decide +kernel)
lemma p774:P 5693:=sm (p:=5693) (fuel:=38) (by decide +kernel)
lemma p775:P 6053:=sm (p:=6053) (fuel:=39) (by decide +kernel)
lemma p776:P 38299:=sm (p:=38299) (fuel:=98) (by decide +kernel)
lemma p777:P 353:=sm (p:=353) (fuel:=9) (by decide +kernel)
lemma p778:P 2776699:=nm1 (N:=2776699) (F:=2776698) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,2776698,1388349,1388348,true),(3,2,3,1170585,1460937,615893,true),(19,1,2,1147938,1441972,596137,true),(23,1,2,2674967,1952175,1880651,true),(353,1,2,1567711,1409756,795941,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p42,⟨p44,⟨p777,trivial⟩⟩⟩⟩⟩
lemma p779:P 633087373:=nm1 (N:=633087373) (F:=633087372) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,633087372,316543686,316543685,true),(3,1,2,10780022,207435783,3532154,true),(19,1,2,121947337,164474797,31681667,true),(2776699,1,2,89060174,203660585,28650148,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p42,⟨p778,trivial⟩⟩⟩⟩
lemma p780:P 2577946027779504513476099:=nm1 (N:=2577946027779504513476099) (F:=2577946027779504513476098) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,2577946027779504513476098,1288973013889752256738049,1288973013889752256738048,true),(13,1,2,2212758992341858599483925,1504230289788674220507824,1291143827068353235391125,true),(19,1,2,1261308992092408007137422,1279375415049171204745541,625958688767978101674240,true),(31,2,2,42970640761047717687375,2004696257513369258093796,33415394189157066639997,true),(37,1,2,546902106910117880069164,2193966213109121975683394,465442151041658420892679,true),(6053,1,2,185023688610836736239216,608645052575525509487578,43683518378101748367831,true),(38299,1,2,693139248944473305739237,1413097070048452335178381,379943191697726184961585,true),(633087373,1,2,356919320161267751451468,107804532099441558065942,14925650068934370353787,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p42,⟨p84,⟨p38,⟨p775,⟨p776,⟨p779,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p781:P 56586676195686115247116534547572049:=nm1 (N:=56586676195686115247116534547572049) (F:=56586676195686115247116534547572048) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,56586676195686115247116534547572048,28293338097843057623558267273786024,28293338097843057623558267273786023,true),(397,1,2,22380743607642718706182766797799901,11159071753239330219150920646821591,4413553518232214648631432508413651,true),(607,1,2,41313187971165568450661032463938453,11903709936062412175098177305227481,8690742047511681984932453597585539,true),(5693,1,2,46942876934720180882000703558568876,53852389346982749680939104349027283,44674581645577696969473400784264176,true),(2577946027779504513476099,1,2,42571556578694814179796146931375137,6269065701275248171946958586467307,4716373237305289909282030928609199,true)]) (by decide +kernel) ⟨p3,⟨p581,⟨p773,⟨p774,⟨p780,trivial⟩⟩⟩⟩⟩
lemma p782:P 526889658648190858111150981496642630787721273169:=nm1 (N:=526889658648190858111150981496642630787721273169) (F:=526889658648190858111150981496642630787721273168) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,526889658648190858111150981496642630787721273168,263444829324095429055575490748321315393860636584,263444829324095429055575490748321315393860636583,true),(7,1,2,215904385795665251694593271448145951309143761235,141454270340238559616708713781983049515163580513,57963933918041531411191399461920858309366609089,true),(433,1,2,248631300534833867273960858779264348886123954744,357700439792831380818564136185810031592677410895,168793454355794799850262471004937919708729846136,true),(599,1,2,305627051892091393703535192826869729171940855154,223308702359998062020803156115912658737817803321,129532207064449777310783284442017819319865179048,true),(320533,1,2,197077767507139679861827286574877868974599569872,379099411459736588394906232566608407083548046487,141798314784616782274379595633904681850424964504,true),(56586676195686115247116534547572049,1,2,83563488248103890314311361260502943907962692358,250741001077531463718625753625204527543682441624,39766946177340862514260590644809340119913273543,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p502,⟨p771,⟨p772,⟨p781,trivial⟩⟩⟩⟩⟩⟩
lemma p783:P 148314270041827159691445920467281469315045830971650078588313:=nm1 (N:=148314270041827159691445920467281469315045830971650078588313) (F:=148314270041827159691445920467281469315045830971650078588312) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,148314270041827159691445920467281469315045830971650078588312,74157135020913579845722960233640734657522915485825039294156,74157135020913579845722960233640734657522915485825039294155,true),(7,2,3,76905842644631640684313287444545878098591947103881580114004,111422607500000179266375120351471976473102990738925244636079,57776298376635967733251338482158088428284025495708998898972,true),(718087219,1,2,39478344466334703088184789929938168517151084707590801582559,47434056767437832657746732535892979165661887267583616241209,12626013882362602305659396185463475340279943636071370800117,true),(526889658648190858111150981496642630787721273169,1,2,50899756900840771326972091232217298173174356437212004772364,143286535655213889696856222751049558357937723068038144008789,49174296107564156016733460551718109899984485551242447271062,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p770,⟨p782,trivial⟩⟩⟩⟩
lemma p784:P 27586454227779851702608941206914353292598524560726914617426219:=nm1 (N:=27586454227779851702608941206914353292598524560726914617426219) (F:=27586454227779851702608941206914353292598524560726914617426218) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,27586454227779851702608941206914353292598524560726914617426218,13793227113889925851304470603457176646299262280363457308713109,13793227113889925851304470603457176646299262280363457308713108,true),(3,1,2,23645383376093878101399799631124393487769617616415457600953211,19704659769081892335475674663206222130008652021921762083775148,16889602073841159728760824563201532485559412424659669156387941,true),(31,1,2,5060074234596820974987520257616708868891021348824406791146929,4529126377062045061944394590156586704188155514091545475648140,830759745220395810592136458024200163049829410002333125738301,true),(148314270041827159691445920467281469315045830971650078588313,1,2,98079714615416886934934209737619787751599303819750539264,23990929335840759039966333086809758461358628356715241073206061,85296337223664469494336078045772082061899610288900716918,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p84,⟨p783,trivial⟩⟩⟩⟩
lemma p785:P 4792374001358371397480630484347575282696800883738601061168517617119:=nm1 (N:=4792374001358371397480630484347575282696800883738601061168517617119) (F:=4792374001358371397480630484347575282696800883738601061168517617118) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,4792374001358371397480630484347575282696800883738601061168517617118,2396187000679185698740315242173787641348400441869300530584258808559,2396187000679185698740315242173787641348400441869300530584258808558,true),(86861,1,2,1079894529962282949138891927439886059022361927543687933576367413109,2290181581720792702917431626805395549993550471955259817575952539184,516060424753921837400019452566170145137241810660879958595254834209,true),(27586454227779851702608941206914353292598524560726914617426219,1,2,4409397832129901098359820392480140815525401402667512195545059277708,3591053285269884578043758570810614348711102796869520731331017716456,3304079056985915930876250670122376226400529688717634887085423021289,true)]) (by decide +kernel) ⟨p3,⟨p767,⟨p784,trivial⟩⟩⟩
lemma p786:P 751:=sm (p:=751) (fuel:=14) (by decide +kernel)
lemma p787:P 67933078511:=nm1 (N:=67933078511) (F:=67933078510) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,67933078510,33966539255,33966539254,true),(5,1,2,27713116199,32576666605,13289563299,true),(11,1,2,62853089219,3132320001,2898087247,true),(127,1,2,63843126613,47547013398,44684416825,true),(821,1,2,46637796742,45037503088,30919398337,true),(5923,1,2,44901981628,15067090862,9958951543,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p5,⟨p423,⟨p597,⟨p230,trivial⟩⟩⟩⟩⟩⟩
lemma p788:P 3361:=sm (p:=3361) (fuel:=29) (by decide +kernel)
lemma p789:P 6491:=sm (p:=6491) (fuel:=40) (by decide +kernel)
lemma p790:P 1220309:=nm1 (N:=1220309) (F:=1220308) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1220308,610154,610153,true),(47,1,2,523181,81476,34931,true),(6491,1,2,777473,638688,406915,true)]) (by decide +kernel) ⟨p3,⟨p304,⟨p789,trivial⟩⟩⟩
lemma p791:P 463:=sm (p:=463) (fuel:=11) (by decide +kernel)
lemma p792:P 14205767:=nm1 (N:=14205767) (F:=14205766) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,14205766,7102883,7102882,true),(23,2,2,1208730,766590,65227,true),(29,1,2,11093273,5926441,4627953,true),(463,1,2,517351,5896677,214747,true)]) (by decide +kernel) ⟨p3,⟨p44,⟨p73,⟨p791,trivial⟩⟩⟩⟩
lemma p793:P 369349943:=nm1 (N:=369349943) (F:=369349942) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,1,5,369349942,184674971,184674970,true),(13,1,3,367307791,102410606,101844373,true),(14205767,1,2,67108864,342218812,62179285,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p792,trivial⟩⟩⟩
lemma p794:P 6059493925160050829:=nm1 (N:=6059493925160050829) (F:=6059493925160050828) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,6059493925160050828,3029746962580025414,3029746962580025413,true),(3361,1,2,4041684901159484993,4179627317092623175,2787813112548139131,true),(1220309,1,2,3888592824852068963,3591039658857741344,2304497904224666363,true),(369349943,1,2,2219251643905577716,4416668259713450663,1617577048019858836,true)]) (by decide +kernel) ⟨p3,⟨p788,⟨p790,⟨p793,trivial⟩⟩⟩⟩
lemma p795:P 56728982127348395861099:=nm1 (N:=56728982127348395861099) (F:=56728982127348395861098) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,56728982127348395861098,28364491063674197930549,28364491063674197930548,true),(31,1,2,47089805563259843879451,53810706760264784127582,44667392636697410191201,true),(151,1,2,12211466502730788407855,15649874661393955345808,3368788105003151019869,true),(6059493925160050829,1,2,26125710889892305848261,27442849294413600206591,12638406679874036163441,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p87,⟨p794,trivial⟩⟩⟩⟩
lemma p796:P 4447:=sm (p:=4447) (fuel:=33) (by decide +kernel)
lemma p797:P 17939:=sm (p:=17939) (fuel:=67) (by decide +kernel)
lemma p798:P 6493919:=nm1 (N:=6493919) (F:=6493918) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,6493918,3246959,3246958,true),(181,1,2,664407,2171387,222159,true),(17939,1,2,2610400,5099726,2049967,true)]) (by decide +kernel) ⟨p3,⟨p93,⟨p797,trivial⟩⟩⟩
lemma p799:P 1097:=sm (p:=1097) (fuel:=17) (by decide +kernel)
lemma p800:P 6397:=sm (p:=6397) (fuel:=40) (by decide +kernel)
lemma p801:P 125651:=sm (p:=125651) (fuel:=177) (by decide +kernel)
lemma p802:P 4100170158619351:=nm1 (N:=4100170158619351) (F:=4100170158619350) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,4100170158619350,2050085079309675,2050085079309674,true),(3,1,2,4094578672962504,1368587214758732,1366720844465445,true),(5,2,2,521449818471210,3364546075029019,427894909769470,true),(31,1,2,3464190490305654,4077828562420806,3445314311489867,true),(1097,1,2,2875209506456559,241585766384145,169409967211259,true),(6397,1,2,1404562891823013,3277005881284252,1122578009954473,true),(125651,1,2,101411902252105,2268309828973313,56103431261201,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p84,⟨p799,⟨p800,⟨p801,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p803:P 4262637271313053548235884349:=nm1 (N:=4262637271313053548235884349) (F:=4262637271313053548235884348) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,4262637271313053548235884348,2131318635656526774117942174,2131318635656526774117942173,true),(3,2,3,3144518020947267424784109071,372706416788595374483925092,274942944829412267564233411,true),(4447,1,2,1595964661355687565967842443,1796192040076245693144496029,672508317858119701931815733,true),(6493919,1,2,2416569469271452876909433284,1433873647956300903948289424,812890016179282366536237659,true),(4100170158619351,1,2,2748809640137354616859842763,517220739912046323712409951,333535617847975654009022489,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p796,⟨p798,⟨p802,trivial⟩⟩⟩⟩⟩
lemma p804:P 4959417328593801098584725376575242840977748584998801526205206943023:=nm1 (N:=4959417328593801098584725376575242840977748584998801526205206943023) (F:=4959417328593801098584725376575242840977748584998801526205206943022) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,4959417328593801098584725376575242840977748584998801526205206943022,2479708664296900549292362688287621420488874292499400763102603471511,2479708664296900549292362688287621420488874292499400763102603471510,true),(3,1,2,210596754269632101864264732453423536772151497666205882263861274519,4889218410503923731296637132424101662053698085776732898783919851516,207615826607478751110492493980547813384831376438155227166681160969,true),(67,1,2,2031956823078658151080698826945609424958704933626210860149371841738,36267211582110872714281720969802226451636829485903287898223573039,14859287522230487135016892989089906159863612808480697091133378554,true),(751,1,2,4347962446228179368262081310360367734352539512788180529450019411292,2398215053157214415604006176789225479640992524573080213644670979981,2102535096005576072581127636388795613813678226596942856728800525890,true),(67933078511,1,2,4146308451528141489638442094140609074211376531907259321566762513977,2463966229071368964351004295711316052815521331673548239108844812980,2059992802173658055311958511189816326912921818969405856597755198673,true),(56728982127348395861099,1,2,1682173649197692817972311673181150033344680942705104977402973039555,3032167315269492081401501169990893649286461098458989544491862613347,1028474036314078789990824141845844265773342377828864154076082852619,true),(4262637271313053548235884349,1,2,4810334438212314947103482942406770974480863461999159046058863400528,4619982711788906679740238365292144732416169588240296003079200888411,4481103418002739542896838124998891230023994272457400381163564919852,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p6,⟨p786,⟨p787,⟨p795,⟨p803,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p805:P 61991:=sm (p:=61991) (fuel:=124) (by decide +kernel)
lemma p806:P 108179:=sm (p:=108179) (fuel:=164) (by decide +kernel)
lemma p807:P 5408951:=nm1 (N:=5408951) (F:=5408950) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,5408950,2704475,2704474,true),(5,2,2,2316570,5103920,2185929,true),(108179,1,2,3520978,1824827,1187878,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p806,trivial⟩⟩⟩
lemma p808:P 64907413:=nm1 (N:=64907413) (F:=64907412) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,64907412,32453706,32453705,true),(3,1,2,4947637,63258200,4821923,true),(5408951,1,2,4096,41020851,2588,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p807,trivial⟩⟩⟩
lemma p809:P 149:=sm (p:=149) (fuel:=6) (by decide +kernel)
lemma p810:P 113891:=sm (p:=113891) (fuel:=169) (by decide +kernel)
lemma p811:P 166964207:=nm1 (N:=166964207) (F:=166964206) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,166964206,83482103,83482102,true),(733,1,2,24416664,157674928,23058209,true),(113891,1,2,113631842,104753339,71292614,true)]) (by decide +kernel) ⟨p3,⟨p202,⟨p810,trivial⟩⟩⟩
lemma p812:P 290593:=sm (p:=290593) (fuel:=270) (by decide +kernel)
lemma p813:P 83109599:=nm1 (N:=83109599) (F:=83109598) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,83109598,41554799,41554798,true),(11,1,2,7419447,24043330,2146421,true),(13,1,2,33348891,81821148,32831881,true),(290593,1,2,8048250,21651952,2096753,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p40,⟨p812,trivial⟩⟩⟩⟩
lemma p814:P 166219199:=nm1 (N:=166219199) (F:=166219198) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,166219198,83109599,83109598,true),(83109599,1,2,4,55406400,1,true)]) (by decide +kernel) ⟨p3,⟨p813,trivial⟩⟩
lemma p815:P 64494378965593:=nm1 (N:=64494378965593) (F:=64494378965592) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,64494378965592,32247189482796,32247189482795,true),(3,2,2,23679311775320,13605022396757,4995126276274,true),(17,1,2,23207683864042,23621188981271,8499858362270,true),(317,1,2,20213828831209,50318227330206,15770739259079,true),(166219199,1,2,57854347942046,36565829596802,32801187672673,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p17,⟨p814,trivial⟩⟩⟩⟩⟩
lemma p816:P 57131:=sm (p:=57131) (fuel:=120) (by decide +kernel)
lemma p817:P 840239:=sm (p:=840239) (fuel:=458) (by decide +kernel)
lemma p818:P 39047971:=nm1 (N:=39047971) (F:=39047970) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,1,2,39047970,19523985,19523984,true),(3,1,2,8330150,10239273,2184356,true),(5,1,5,30058051,12651037,9738419,true),(13,1,2,16273705,31312457,13049837,true),(59,1,2,28750374,13560015,9984014,true),(1697,1,2,18805895,31379856,15112853,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p40,⟨p114,⟨p612,trivial⟩⟩⟩⟩⟩⟩
lemma p819:P 3436221449:=nm1 (N:=3436221449) (F:=3436221448) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,3436221448,1718110724,1718110723,true),(11,1,2,2607902106,787424446,597611621,true),(39047971,1,2,1234292312,1702504131,611540260,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p818,trivial⟩⟩⟩
lemma p820:P 907562184735069335642983:=nm1 (N:=907562184735069335642983) (F:=907562184735069335642982) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,907562184735069335642982,453781092367534667821491,453781092367534667821490,true),(3,1,2,524824787584857868922122,732620588873450046002275,423659614077069914172278,true),(7,1,2,16049813874616386534941,428942269590268222413852,7585643943383338674713,true),(131,1,2,9635641030946993872941,694317421158616440728252,7371608848786746538713,true),(57131,1,2,54647468932445031366869,890418422368455535857233,53615183501129675279221,true),(840239,1,2,68217161552745390927821,746348222143049689180782,56099469657166462109633,true),(3436221449,1,2,94016430781609877633253,76959328406364796223795,7972391857896007146333,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p201,⟨p816,⟨p817,⟨p819,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p821:P 16300210285348995065650431093040158527592435121244099:=nm1 (N:=16300210285348995065650431093040158527592435121244099) (F:=16300210285348995065650431093040158527592435121244098) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,16300210285348995065650431093040158527592435121244098,8150105142674497532825215546520079263796217560622049,8150105142674497532825215546520079263796217560622048,true),(29,1,2,9123739772881787968876607477869601512469420541681109,5431387584517028608954147678199647824105268523288199,3040118259783135753911017510238996226645572638392409,true),(149,1,2,6093531568749252422036376016592441398095471256213357,1963438614955442679324472994790180432693292865962364,733995143258124987707471353566081366136178282026117,true),(193,1,2,7870818964136448490138570099012286471510824377508581,1468555090763394213118135711472996811044969970740010,709115468813853325993801992125412152888371940988301,true),(166964207,1,2,1494724405058312474137342896668638875853252138138900,1483432546029212933116598778550041621951284492800978,136030320529093660425886578290801938991746367700679,true),(64494378965593,1,2,8616371657636350477347297451209258794707424520359568,13422812533872354599354559939482033695647376685484304,7095364995786462298175616063725308743887355538808933,true),(907562184735069335642983,1,2,15231187969687967537432961377819235061955087250166756,7423305167492097539031087931292996602381891547537342,6936459983222073420479897446227356226645124299727891,true)]) (by decide +kernel) ⟨p3,⟨p73,⟨p809,⟨p32,⟨p811,⟨p815,⟨p820,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p822:P 19938373757213295319922053716731631239071016758309296332426148469169:=nm1 (N:=19938373757213295319922053716731631239071016758309296332426148469169) (F:=19938373757213295319922053716731631239071016758309296332426148469168) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,19938373757213295319922053716731631239071016758309296332426148469168,9969186878606647659961026858365815619535508379154648166213074234584,9969186878606647659961026858365815619535508379154648166213074234583,true),(19,1,2,14082491922050350533662227156074899028926591744914957396112284413265,18071838217788547573465786261556821474273536415723838362676579503857,12764156135178095800984430576913314836274307744746390846500805886463,true),(61991,1,2,7406434250726001698240592878287153577162686809263264970729574327664,14569990897513596833494765652111229297375593939051227150646908568470,5412260845851108881618635088119868254893908313833999206648958092761,true),(64907413,1,2,3235978015030546484882768281275861014649604878246356950735783459797,2195503793554063759580048811777823088349259147804611835680980094677,356328058364680542092370028417240374407531165517168983288518310739,true),(16300210285348995065650431093040158527592435121244099,1,2,11134342714317921269157325058389292889495124539209254394292966306425,2679914138024953303608264068090085055043928208410934470166315768343,1496565508353988092576901634238947209765464371604542636569577873399,true)]) (by decide +kernel) ⟨p3,⟨p42,⟨p805,⟨p808,⟨p821,trivial⟩⟩⟩⟩⟩
lemma p823:P 112843:=sm (p:=112843) (fuel:=168) (by decide +kernel)
lemma p824:P 5323:=sm (p:=5323) (fuel:=36) (by decide +kernel)
lemma p825:P 2203723:=nm1 (N:=2203723) (F:=2203722) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,2203722,1101861,1101860,true),(3,2,2,756598,1951523,670010,true),(23,1,2,782376,223120,79213,true),(5323,1,2,412440,1745922,326759,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p44,⟨p824,trivial⟩⟩⟩⟩
lemma p826:P 2791:=sm (p:=2791) (fuel:=26) (by decide +kernel)
lemma p827:P 9924797:=nm1 (N:=9924797) (F:=9924796) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,9924796,4962398,4962397,true),(7,1,3,2970011,9334180,2793267,true),(127,1,2,9797722,6462802,6380053,true),(2791,1,2,4218457,4509001,1916515,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p423,⟨p826,trivial⟩⟩⟩⟩
lemma p828:P 774134167:=nm1 (N:=774134167) (F:=774134166) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,774134166,387067083,387067082,true),(3,1,2,234315524,179939547,54464240,true),(13,1,2,735470959,468440923,445045199,true),(9924797,1,2,684701462,110036488,97324401,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p827,trivial⟩⟩⟩⟩
lemma p829:P 503:=sm (p:=503) (fuel:=11) (by decide +kernel)
lemma p830:P 1759:=sm (p:=1759) (fuel:=21) (by decide +kernel)
lemma p831:P 42859:=sm (p:=42859) (fuel:=104) (by decide +kernel)
lemma p832:P 78298249921:=nm1 (N:=78298249921) (F:=78298249920) (R:=1) (t0:=0) (bases:=[7,5,2]) (ws:=[(2,6,7,78298249920,39149124960,39149124959,true),(3,1,5,56250109372,59548213463,42779928332,true),(5,1,2,51700998924,36176493509,23887645686,true),(11,1,2,23834936499,70158051537,21356961425,true),(173,1,2,76871499127,759224299,745389713,true),(42859,1,2,43271093085,55295562349,30558785515,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p5,⟨p294,⟨p831,trivial⟩⟩⟩⟩⟩⟩
lemma p833:P 11117:=sm (p:=11117) (fuel:=53) (by decide +kernel)
lemma p834:P 3557:=sm (p:=3557) (fuel:=30) (by decide +kernel)
lemma p835:P 19583:=sm (p:=19583) (fuel:=70) (by decide +kernel)
lemma p836:P 1409977:=nm1 (N:=1409977) (F:=1409976) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,3,5,1409976,704988,704987,true),(3,2,3,171001,1352976,164087,true),(19583,1,2,629206,1247999,556922,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p835,trivial⟩⟩⟩
lemma p837:P 29941270488331:=nm1 (N:=29941270488331) (F:=29941270488330) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,29941270488330,14970635244165,14970635244164,true),(3,1,2,25168602198499,21551736422164,18116368205141,true),(5,1,3,22228299327630,10699554150507,7943313308042,true),(199,1,2,23617660633809,19979752970625,15760020116429,true),(3557,1,2,5211822818740,14052141188986,2446030809863,true),(1409977,1,2,29718862876199,26542760162942,26345597123065,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p440,⟨p834,⟨p836,trivial⟩⟩⟩⟩⟩⟩
lemma p838:P 179647622929987:=nm1 (N:=179647622929987) (F:=179647622929986) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,179647622929986,89823811464993,89823811464992,true),(3,1,2,28022437464190,170306810441923,26565405472658,true),(29941270488331,1,2,64,168241424648718,59,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p837,trivial⟩⟩⟩
lemma p839:P 7069884889358835795661:=nm1 (N:=7069884889358835795661) (F:=7069884889358835795660) (R:=1) (t0:=0) (bases:=[2,7]) (ws:=[(2,2,2,7069884889358835795660,3534942444679417897830,3534942444679417897829,true),(3,1,7,1929009040679868860317,6426881875798879508888,1753566491649336700187,true),(5,1,2,1985017935013383918428,6235494814804593784968,1750745483805549325235,true),(59,1,2,5253145943062948098511,6948747238485811891880,5163136873722427066859,true),(11117,1,2,3728653173780517712306,51517256848150594380,27170171262681387959,true),(179647622929987,1,2,240563113429565844296,1848795373918960507520,62907950865442990459,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p114,⟨p833,⟨p838,trivial⟩⟩⟩⟩⟩⟩
lemma p840:P 6871568708531224676279238796312339185563111:=nm1 (N:=6871568708531224676279238796312339185563111) (F:=6871568708531224676279238796312339185563110) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,6871568708531224676279238796312339185563110,3435784354265612338139619398156169592781555,3435784354265612338139619398156169592781554,true),(5,1,2,3344890794112119973694020649489834973696108,2641396214622561094547091470394639567256800,1285759083064178117984153059524038691913609,true),(23,1,2,1148164420209749277155588490616534360761635,2499592159836688463302032692878326036270889,417654673145685132885825958400461763046375,true),(61,1,2,1774279803942484266584198449238667367123856,18189460420643603128433874742207143112399,4696626583809186532469425287587379268704,true),(503,1,2,2859071525178179665624296380747502866383302,479130042392913395346000250327788606111762,199352887116193499064596644174527912690751,true),(1759,1,2,4950006946938670004881276574251575012225937,3181444134886998395843917348478798537976732,2291786815641700698090705308236037855297641,true),(78298249921,1,2,255877682874931329875670776714129178657645,1208120091108592911209304557306500031509184,44986957514333494229348062997054902837545,true),(7069884889358835795661,1,2,6128685772014841463970292636957751641851241,2754676093704005155330891361235127411801858,2456869005913170468812097495763389003136729,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p44,⟨p41,⟨p829,⟨p830,⟨p832,⟨p839,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p841:P 34438547348981340933083482599543269167494651548080238539:=nm1 (N:=34438547348981340933083482599543269167494651548080238539) (F:=34438547348981340933083482599543269167494651548080238538) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,34438547348981340933083482599543269167494651548080238538,17219273674490670466541741299771634583747325774040119269,17219273674490670466541741299771634583747325774040119268,true),(3,1,2,29847127492738280524468889792223837791555299697837379343,24489504851401914091593852668801989903642884982134445424,21224512350270375479609015291974568514406703196208870013,true),(13,1,2,26840267771401415596384157833226647316506213565834248065,4719959428815714387401563340796219258167665561408732987,3678580680416297305380747165281549572378290897476311453,true),(83,1,2,10933703963978725313779657898656921536520627922260197088,18275358667956950215792491459568909167120520948721429882,5802142566762017300004102228003415513588367025502521647,true),(774134167,1,2,10712691510486197104506842645505033457534249925587827616,7445439694970833456134081352937645445102267046953439240,2316029703689294349447574319178232243266046640831617541,true),(6871568708531224676279238796312339185563111,1,2,18168772847226793364473891698502727923966600400236355769,34139662971032238386949262247088176116864045091917051223,18011090169281245531386481864924463041079166836428276917,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p15,⟨p828,⟨p840,trivial⟩⟩⟩⟩⟩⟩
lemma p842:P 137023934870781484824366462237491551712454547090454322795981431865137:=nm1 (N:=137023934870781484824366462237491551712454547090454322795981431865137) (F:=137023934870781484824366462237491551712454547090454322795981431865136) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,137023934870781484824366462237491551712454547090454322795981431865136,68511967435390742412183231118745775856227273545227161397990715932568,68511967435390742412183231118745775856227273545227161397990715932567,true),(112843,1,2,105615421833160639632001147213832353654994095183226487802111762503417,106026362397173316246992586818608799145117218403909102403371813592217,81723087288167260070448290832985774359022364961926728773973682103783,true),(2203723,1,2,128091034192949817491476489010385308101737864831355278026210701164513,127090333807120850143230460682212717376191967576702992725531739981176,118805027082554096595086107893825494371017926409826031357161574541103,true),(34438547348981340933083482599543269167494651548080238539,1,2,134794993394940445909009867288093917556652023887328717569537970435973,84303144874186491355229329302982705549289550312282965052523342172867,82931802149784998844912761586286920158126981983355643549327554790779,true)]) (by decide +kernel) ⟨p3,⟨p823,⟨p825,⟨p841,trivial⟩⟩⟩⟩
lemma p843:P 647:=sm (p:=647) (fuel:=13) (by decide +kernel)
lemma p844:P 1074127403:=nm1 (N:=1074127403) (F:=1074127402) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1074127402,537063701,537063700,true),(73,1,2,602535936,457314624,256532413,true),(83,1,2,1045540364,889729102,866049675,true),(137,1,2,663390455,851088382,525639609,true),(647,1,2,1071775492,553866295,552653548,true)]) (by decide +kernel) ⟨p3,⟨p264,⟨p15,⟨p293,⟨p843,trivial⟩⟩⟩⟩⟩
lemma p845:P 92374956659:=nm1 (N:=92374956659) (F:=92374956658) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,92374956658,46187478329,46187478328,true),(43,1,2,16725955143,80290135262,14537806017,true),(1074127403,1,2,36521409946,16816163839,6648447106,true)]) (by decide +kernel) ⟨p3,⟨p85,⟨p844,trivial⟩⟩⟩
lemma p846:P 97501:=sm (p:=97501) (fuel:=156) (by decide +kernel)
lemma p847:P 1505983:=nm1 (N:=1505983) (F:=1505982) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1505982,752991,752990,true),(3,1,2,561679,1318756,491849,true),(499,1,2,694488,110456,50937,true),(503,1,2,1045172,796173,552554,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p549,⟨p829,trivial⟩⟩⟩⟩
lemma p848:P 474787:=sm (p:=474787) (fuel:=345) (by decide +kernel)
lemma p849:P 2848723:=nm1 (N:=2848723) (F:=2848722) (R:=1) (t0:=0) (bases:=[2,11]) (ws:=[(2,1,2,2848722,1424361,1424360,true),(3,1,11,1209436,2445577,1038278,true),(474787,1,2,64,1040010,23,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p848,trivial⟩⟩⟩
lemma p850:P 8766559755552629826223:=nm1 (N:=8766559755552629826223) (F:=8766559755552629826222) (R:=1) (t0:=0) (bases:=[3,11,2]) (ws:=[(2,1,3,8766559755552629826222,4383279877776314913111,4383279877776314913110,true),(3,1,11,7445338241621090522059,6284780341678932985536,5337591566458319441969,true),(7,1,2,3502370114128160537986,8223981038367452414144,3285601902124845655793,true),(499,1,2,1083628508952799484527,3296587826967150312841,407488986692382600755,true),(97501,1,2,2362412492280202576468,83496666770762137830,22500681469497518783,true),(1505983,1,2,6724383364955661179930,1951900432552801646333,1497203825068824780172,true),(2848723,1,2,8312087466545612325437,6769769226503537260616,6418813708922127651025,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p549,⟨p846,⟨p847,⟨p849,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p851:P 1063:=sm (p:=1063) (fuel:=16) (by decide +kernel)
lemma p852:P 4139:=sm (p:=4139) (fuel:=32) (by decide +kernel)
lemma p853:P 96013:=sm (p:=96013) (fuel:=155) (by decide +kernel)
lemma p854:P 5457570947:=nm1 (N:=5457570947) (F:=5457570946) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,5457570946,2728785473,2728785472,true),(97,1,2,3527776041,121508398,78543077,true),(293,1,2,3269635644,2312274927,1385285980,true),(96013,1,2,1674662458,3570340416,1095563413,true)]) (by decide +kernel) ⟨p3,⟨p303,⟨p10,⟨p853,trivial⟩⟩⟩⟩
lemma p855:P 141896844623:=nm1 (N:=141896844623) (F:=141896844622) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,141896844622,70948422311,70948422310,true),(13,1,2,22775460331,8156516493,1309179343,true),(5457570947,1,2,67108864,92053203719,43535752,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p854,trivial⟩⟩⟩
lemma p856:P 453250247306176499587:=nm1 (N:=453250247306176499587) (F:=453250247306176499586) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,453250247306176499586,226625123653088249793,226625123653088249792,true),(3,1,2,94798916800126689558,270567192604075436538,56590099912711226795,true),(11,2,2,135264052286404240229,163359169137606177908,48751486241917385029,true),(1063,1,2,195362875161123928827,452699621247466811417,195125540729190356643,true),(4139,1,2,221923093189582215968,453124683199414185238,221861613741679220835,true),(141896844623,1,2,41816996274959625486,396863566082810923472,36614745084389381637,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p851,⟨p852,⟨p855,trivial⟩⟩⟩⟩⟩⟩
lemma p857:P 103861571689316138835020708323:=nm1 (N:=103861571689316138835020708323) (F:=103861571689316138835020708322) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,103861571689316138835020708322,51930785844658069417510354161,51930785844658069417510354160,true),(3,3,2,37373370806757719847086583362,22162733627519472995978041653,7975000266993722848148364284,true),(17,1,2,53231691017319027400859582670,88911616783067219429465935757,45569459767123558421312168184,true),(47,2,2,56469202549300960774537467112,27199745945147267922647715868,14788414406635114871225344289,true),(113,1,2,2283840711452377846148069093,1044467592863348901017323699,22967085627295205221486809,true),(453250247306176499587,1,2,76623733421995680255719167939,28778266212700188601303702353,21231126804294209410636938731,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p304,⟨p210,⟨p856,trivial⟩⟩⟩⟩⟩⟩
lemma p858:P 672192091973254050540254024266457:=nm1 (N:=672192091973254050540254024266457) (F:=672192091973254050540254024266456) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,672192091973254050540254024266456,336096045986627025270127012133228,336096045986627025270127012133227,true),(809,1,2,162229069797708486947394175843217,401925778717895157541041517273360,97002101018049708244730041992087,true),(103861571689316138835020708323,1,2,155829062852028166366685657458683,100754899898523818464116642625906,23357224544024516099326867556363,true)]) (by decide +kernel) ⟨p3,⟨p0,⟨p857,trivial⟩⟩⟩
lemma p859:P 1406595919783505907988311570773974676977560993948604523631456343501817:=nm1 (N:=1406595919783505907988311570773974676977560993948604523631456343501817) (F:=1406595919783505907988311570773974676977560993948604523631456343501816) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,1406595919783505907988311570773974676977560993948604523631456343501816,703297959891752953994155785386987338488780496974302261815728171750908,703297959891752953994155785386987338488780496974302261815728171750907,true),(17,1,2,1088069329398169156763126073832717492986886096969846481968400202841670,300794842103511770072543837848832907959017301122142961412092286750400,232679220471768399137337860177415372036450195441930069990138713526647,true),(19,1,2,1025970197431382106241111691442636692375260637893853638978877611771534,625412952317307079474477685565661039621618943685924480522053175711218,456175822167812400520074312882010972003316896781031908135337106488529,true),(92374956659,1,2,734332309205003051104160207812097399141463396948676598392034343995770,805407993478281351852271595110916367416365218951472862574952310364068,420474070331516768920336278208375173236826222830612900941102245234523,true),(8766559755552629826223,1,2,95053894878248493341290869726453402643317975199035724936445715288902,232397725465244453454587554304580302299173953895728234775458930102604,15704800970642226685057964726546178255495054234198589229225472023059,true),(672192091973254050540254024266457,1,2,207652987800005666611673833600742983349831960008353351694590334390951,1023746953993680804262837930914197036443004101074799290931453871112622,151133748333823068475116776438947862570756318622260354243657189781547,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p42,⟨p845,⟨p850,⟨p858,trivial⟩⟩⟩⟩⟩⟩
lemma p860:P 59051:=sm (p:=59051) (fuel:=122) (by decide +kernel)
lemma p861:P 92119561:=nm1 (N:=92119561) (F:=92119560) (R:=1) (t0:=0) (bases:=[11,3,2]) (ws:=[(2,3,11,92119560,46059780,46059779,true),(3,1,3,31543361,20192066,6914119,true),(5,1,2,43575855,14788835,6995649,true),(13,1,2,71708568,48895968,38062055,true),(59051,1,2,21974024,67592676,16123427,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p40,⟨p860,trivial⟩⟩⟩⟩⟩
lemma p862:P 27733:=sm (p:=27733) (fuel:=83) (by decide +kernel)
lemma p863:P 153089:=sm (p:=153089) (fuel:=196) (by decide +kernel)
lemma p864:P 20207749:=nm1 (N:=20207749) (F:=20207748) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,20207748,10103874,10103873,true),(3,1,2,6048608,4719713,1412710,true),(11,1,2,581666,18071199,520166,true),(153089,1,2,20067919,11717607,11636525,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p863,trivial⟩⟩⟩⟩
lemma p865:P 210718485134393:=nm1 (N:=210718485134393) (F:=210718485134392) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,210718485134392,105359242567196,105359242567195,true),(47,1,2,171115020546682,124839401861224,101376472979551,true),(27733,1,2,154956517504272,33897854588006,24927540146625,true),(20207749,1,2,31200095401332,76960023662172,11395108876267,true)]) (by decide +kernel) ⟨p3,⟨p304,⟨p862,⟨p864,trivial⟩⟩⟩⟩
lemma p866:P 17099:=sm (p:=17099) (fuel:=65) (by decide +kernel)
lemma p867:P 664687:=sm (p:=664687) (fuel:=408) (by decide +kernel)
lemma p868:P 96221:=sm (p:=96221) (fuel:=155) (by decide +kernel)
lemma p869:P 92822666723:=nm1 (N:=92822666723) (F:=92822666722) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,92822666722,46411333361,46411333360,true),(17,2,2,9579267385,68941956356,7114786261,true),(1669,1,2,52806832515,86824200227,49394303799,true),(96221,1,2,20748109107,80584414995,18012564103,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p525,⟨p868,trivial⟩⟩⟩⟩
lemma p870:P 17539:=sm (p:=17539) (fuel:=66) (by decide +kernel)
lemma p871:P 608099:=sm (p:=608099) (fuel:=390) (by decide +kernel)
lemma p872:P 981221249213:=nm1 (N:=981221249213) (F:=981221249212) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,981221249212,490610624606,490610624605,true),(23,1,2,651821212033,838814832277,557221219051,true),(17539,1,2,393021404664,630514322407,252548163680,true),(608099,1,2,235121216396,394741448973,94588340518,true)]) (by decide +kernel) ⟨p3,⟨p44,⟨p870,⟨p871,trivial⟩⟩⟩⟩
lemma p873:P 22748633441754193:=nm1 (N:=22748633441754193) (F:=22748633441754192) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,4,5,22748633441754192,11374316720877096,11374316720877095,true),(3,2,3,20933655728710008,8187870384932792,7534609066884951,true),(7,1,2,15672958481827347,22351048004585694,15399036970644011,true),(23,1,2,15119322367331386,11216135569835212,7454529953644283,true),(981221249213,1,2,19032152002044969,10481211989775235,8768879250079303,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p44,⟨p872,trivial⟩⟩⟩⟩⟩
lemma p874:P 1151962889679798830784537286839407568337:=nm1 (N:=1151962889679798830784537286839407568337) (F:=1151962889679798830784537286839407568336) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,4,5,1151962889679798830784537286839407568336,575981444839899415392268643419703784168,575981444839899415392268643419703784167,true),(3,1,2,813289235064301394987212540859635696464,496878848098432088860620677606393146736,350797948362669004507069497788281175391,true),(17099,1,2,475970008857636355897958104974132943898,909192535833681775195324106995318368309,375661736338001045898391707890289390956,true),(664687,1,2,801620526836910508225764401187417540476,95846821842577905103814613585432350954,66697269946297788885957966965663027677,true),(92822666723,1,2,181087310089125709854084038608091067208,977478701864117476121829540551542975650,153658586032389603586401391468378294877,true),(22748633441754193,1,2,377511584504209048181333361690906709072,1138446274977219442483193659802665437503,373082033275417311079653310628822635376,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p866,⟨p867,⟨p869,⟨p873,trivial⟩⟩⟩⟩⟩⟩
lemma p875:P 1995321772864681067422703880005869844053018210582948705021:=nm1 (N:=1995321772864681067422703880005869844053018210582948705021) (F:=1995321772864681067422703880005869844053018210582948705020) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,2,2,1995321772864681067422703880005869844053018210582948705020,997660886432340533711351940002934922026509105291474352510,997660886432340533711351940002934922026509105291474352509,true),(3,1,5,1195684315275882934745779994516179652338517546962629814386,931653076817826400033209255165186678589172958067755865218,558287383207509948159661295646854401089692060074476976949,true),(5,1,5,1369214285477060656943592910288101002901660575802787277627,1023814765929201828766869563631252722255457551971348290688,702554255788038794377117060509364859034737360053916376747,true),(137,1,2,1748395884127375517888519724445621552950773861060215274062,549258637812701481179607254002221159382007649375171826005,481286554746708173626186087188077017791138662306793039824,true),(210718485134393,1,2,1449050660566648285632572219736015390089608504569179372278,1389267355092746359612899865639545210443999388233024529157,1008919366278749232272159927960594723347080147356006701928,true),(1151962889679798830784537286839407568337,1,2,932823309790759666466683897584975682769995279368764389529,1032583037368851564699950324991666469407353580194849621167,482737942146202085966997718900584424008107493024295050675,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p293,⟨p865,⟨p874,trivial⟩⟩⟩⟩⟩⟩
lemma p876:P 2139159433231680508126261894714641147988086475028107207961912997659279:=nm1 (N:=2139159433231680508126261894714641147988086475028107207961912997659279) (F:=2139159433231680508126261894714641147988086475028107207961912997659278) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,2139159433231680508126261894714641147988086475028107207961912997659278,1069579716615840254063130947357320573994043237514053603980956498829639,1069579716615840254063130947357320573994043237514053603980956498829638,true),(11,1,2,667127196587627933173129669465019551252262500629189164741732310488511,1406943425429936581705453992171467053690708138887150719605673705703763,438775253767077336699809861155523302138464253803715737041126279128151,true),(23,2,2,554816073024981081536323657235122590711862956139226570283943477225679,582405105164624737624558439986307503772077188836880569944806345036437,151053590647510213995017349910426756840008556314185688237760678691915,true),(92119561,1,2,1272740355296843526883498737647928543614505002135126748487660473218769,499888017033762232926543125531768013073619507375603270170954667818160,297419464171036764774809245914380023789919737835434253717017092064401,true),(1995321772864681067422703880005869844053018210582948705021,1,2,1502474067681244474085230505705750169598997753561652637405714354674582,267390087873019922992536800597952765692640679069157847160237231842713,187805858106281078874652894679679576204925519119234722526170381582388,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p44,⟨p861,⟨p875,trivial⟩⟩⟩⟩⟩
lemma p877:P 15583:=sm (p:=15583) (fuel:=62) (by decide +kernel)
lemma p878:P 193043779:=nm1 (N:=193043779) (F:=193043778) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,193043778,96521889,96521888,true),(3,1,2,90050150,34331209,16014660,true),(29,1,2,123115399,101009538,64419737,true),(653,1,2,96394765,146348248,73077749,true),(1699,1,2,111289566,59122427,34084026,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p73,⟨p119,⟨p456,trivial⟩⟩⟩⟩⟩
lemma p879:P 2851:=sm (p:=2851) (fuel:=27) (by decide +kernel)
lemma p880:P 420419:=sm (p:=420419) (fuel:=324) (by decide +kernel)
lemma p881:P 2397229139:=nm1 (N:=2397229139) (F:=2397229138) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,2397229138,1198614569,1198614568,true),(2851,1,2,2384121929,1187611763,1181118317,true),(420419,1,2,401208402,791052578,132393243,true)]) (by decide +kernel) ⟨p3,⟨p879,⟨p880,trivial⟩⟩⟩
lemma p882:P 929:=sm (p:=929) (fuel:=15) (by decide +kernel)
lemma p883:P 2557:=sm (p:=2557) (fuel:=25) (by decide +kernel)
lemma p884:P 9326028479:=nm1 (N:=9326028479) (F:=9326028478) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,9326028478,4663014239,4663014238,true),(13,1,2,7695850136,1310626441,1081530546,true),(151,1,2,6035393201,2699858898,1747229281,true),(929,1,2,7122736614,8054420648,6151548537,true),(2557,1,2,2606919079,3194275070,892900621,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p87,⟨p882,⟨p883,trivial⟩⟩⟩⟩⟩
lemma p885:P 74608227833:=nm1 (N:=74608227833) (F:=74608227832) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,74608227832,37304113916,37304113915,true),(9326028479,1,2,256,47690749556,163,true)]) (by decide +kernel) ⟨p3,⟨p884,trivial⟩⟩
lemma p886:P 163561:=sm (p:=163561) (fuel:=202) (by decide +kernel)
lemma p887:P 161957797:=nm1 (N:=161957797) (F:=161957796) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,161957796,80978898,80978897,true),(3,1,3,148669913,4429294,4065891,true),(7,1,2,6648576,5447869,223642,true),(11,1,2,125812830,152733749,118647360,true),(13,1,2,146468698,73440815,66417182,true),(97,1,2,50556342,94853803,29609326,true),(139,1,2,37109610,113514697,26009776,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p5,⟨p40,⟨p303,⟨p660,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p888:P 105959916940469:=nm1 (N:=105959916940469) (F:=105959916940468) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,105959916940468,52979958470234,52979958470233,true),(163561,1,2,28246857508815,82169276882363,21904734570549,true),(161957797,1,2,94447672423517,50017015300474,44582808415707,true)]) (by decide +kernel) ⟨p3,⟨p886,⟨p887,trivial⟩⟩⟩
lemma p889:P 887:=sm (p:=887) (fuel:=15) (by decide +kernel)
lemma p890:P 1443857:=nm1 (N:=1443857) (F:=1443856) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,1443856,721928,721927,true),(31,1,2,1076507,1317540,982327,true),(41,1,2,772112,223545,119542,true),(71,1,2,899093,1441029,897331,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p55,⟨p66,trivial⟩⟩⟩⟩
lemma p891:P 197:=sm (p:=197) (fuel:=7) (by decide +kernel)
lemma p892:P 2027:=sm (p:=2027) (fuel:=23) (by decide +kernel)
lemma p893:P 23959141:=nm1 (N:=23959141) (F:=23959140) (R:=1) (t0:=0) (bases:=[2,7]) (ws:=[(2,2,2,23959140,11979570,11979569,true),(3,1,7,9149987,4936384,1885203,true),(5,1,2,19355200,14107704,11396795,true),(197,1,2,10696760,14522671,6483768,true),(2027,1,2,23397252,3348583,3270052,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p891,⟨p892,trivial⟩⟩⟩⟩⟩
lemma p894:P 19579962570909743:=nm1 (N:=19579962570909743) (F:=19579962570909742) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,19579962570909742,9789981285454871,9789981285454870,true),(283,1,2,6900976407116964,10019990871420874,3531555300618227,true),(1443857,1,2,4022731066229834,13693502810564485,2813349563977428,true),(23959141,1,2,2033478293845007,14628902626790517,1519285639419307,true)]) (by decide +kernel) ⟨p3,⟨p408,⟨p890,⟨p893,trivial⟩⟩⟩⟩
lemma p895:P 16637994874780270475279:=nm1 (N:=16637994874780270475279) (F:=16637994874780270475278) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,16637994874780270475278,8318997437390135237639,8318997437390135237638,true),(479,1,2,7513009167173503703012,8566908299614117035552,3868450559922753129649,true),(887,1,2,5082193852223618524786,5382913004379033890518,1644249056680334158651,true),(19579962570909743,1,2,4057909219533977659899,14954519700365767467270,3647319513110390274421,true)]) (by decide +kernel) ⟨p3,⟨p45,⟨p889,⟨p894,trivial⟩⟩⟩⟩
lemma p896:P 3794073504164353437055441904904231272737585200085127592361381478618837:=nm1 (N:=3794073504164353437055441904904231272737585200085127592361381478618837) (F:=3794073504164353437055441904904231272737585200085127592361381478618836) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,3794073504164353437055441904904231272737585200085127592361381478618836,1897036752082176718527720952452115636368792600042563796180690739309418,1897036752082176718527720952452115636368792600042563796180690739309417,true),(15583,1,2,882836834846442402624043522781971948195842653480371091800850584501971,1550584487783072142472394332379389793354081785025124609093009555518217,360802999692517379142800658322656048957797904554832130601685295611997,true),(193043779,1,2,1874235347258089247650660849080232186845119498818760754393843398468450,2555913380931958164170053909930345714435724879621607799951770769045566,1262596309168683283298968346356497208623567046612351465201043166284809,true),(2397229139,1,2,313410705104933266835453649238521579732853344585619187876964759070794,3249999922959097674338478804289975295764237208945593775114499874633402,268467325772048634954868454254167535890723329772399933066405508072805,true),(74608227833,1,2,2140012987447353266868017285849056919756191551304833861555915789266980,480773748050383339813171067622824079004431985484968615517430763607480,271176102340212663385561037263576839346090316239534575464155631749387,true),(105959916940469,1,2,1269109931340956134078962945647232127154078994581783739097074337739277,3042241661155045305323812210711942476369948986759146299263267911727219,1017623696924514283538813217451783128440230329834379010814724851332439,true),(16637994874780270475279,1,2,3718411241167455537605611241000321528869300748586905561411357548679725,126417945134158901910513065469849158150530116845950071519199922746309,123896890177851498780160398446863822633485891170671899159704137331695,true)]) (by decide +kernel) ⟨p3,⟨p877,⟨p878,⟨p881,⟨p885,⟨p888,⟨p895,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p897:P 37871:=sm (p:=37871) (fuel:=97) (by decide +kernel)
lemma p898:P 172313051:=nm1 (N:=172313051) (F:=172313050) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,172313050,86156525,86156524,true),(5,2,2,127846779,46261802,34323705,true),(7,1,2,3047971,39340056,695869,true),(13,1,2,22911270,92602869,12312760,true),(37871,1,2,124865801,50191951,36371349,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p40,⟨p897,trivial⟩⟩⟩⟩⟩
lemma p899:P 1378504409:=nm1 (N:=1378504409) (F:=1378504408) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,1378504408,689252204,689252203,true),(172313051,1,2,256,1302821814,241,true)]) (by decide +kernel) ⟨p3,⟨p898,trivial⟩⟩
lemma p900:P 255499:=sm (p:=255499) (fuel:=253) (by decide +kernel)
lemma p901:P 1462476277:=nm1 (N:=1462476277) (F:=1462476276) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1462476276,731238138,731238137,true),(3,3,2,1167145956,585935532,467612567,true),(53,1,2,973355078,1202295392,800190979,true),(255499,1,2,1091660213,397979813,297070615,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p51,⟨p900,trivial⟩⟩⟩⟩
lemma p902:P 103643:=sm (p:=103643) (fuel:=161) (by decide +kernel)
lemma p903:P 16411:=sm (p:=16411) (fuel:=64) (by decide +kernel)
lemma p904:P 8283255319:=nm1 (N:=8283255319) (F:=8283255318) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,8283255318,4141627659,4141627658,true),(3,3,3,5508257880,3686084252,2451198453,true),(13,1,2,7779351771,1872618834,1758699941,true),(719,1,2,1250644990,1229550238,185643299,true),(16411,1,2,7004867955,600045678,507438269,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p106,⟨p903,trivial⟩⟩⟩⟩⟩
lemma p905:P 82832553191:=nm1 (N:=82832553191) (F:=82832553190) (R:=1) (t0:=0) (bases:=[11,5,2]) (ws:=[(2,1,11,82832553190,41416276595,41416276594,true),(5,1,5,4721376176,5772961311,329053264,true),(8283255319,1,2,1024,43319077182,535,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p904,trivial⟩⟩⟩
lemma p906:P 95173468644815176919:=nm1 (N:=95173468644815176919) (F:=95173468644815176918) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,95173468644815176918,47586734322407588459,47586734322407588458,true),(23,1,2,74751746045852487852,22565457170502849576,17723503701573697825,true),(241,1,2,2611196691500071124,9343375935152060175,256346570916321796,true),(103643,1,2,38839510875891784527,58789345622772099379,23991449100417014687,true),(82832553191,1,2,26445684819837561565,20155275617816989990,5600511088179011761,true)]) (by decide +kernel) ⟨p3,⟨p44,⟨p160,⟨p902,⟨p905,trivial⟩⟩⟩⟩⟩
lemma p907:P 74149:=sm (p:=74149) (fuel:=136) (by decide +kernel)
lemma p908:P 673:=sm (p:=673) (fuel:=13) (by decide +kernel)
lemma p909:P 114571:=sm (p:=114571) (fuel:=169) (by decide +kernel)
lemma p910:P 308425133:=nm1 (N:=308425133) (F:=308425132) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,308425132,154212566,154212565,true),(673,1,2,201156199,144641127,94335565,true),(114571,1,2,96340485,120119656,37520891,true)]) (by decide +kernel) ⟨p3,⟨p908,⟨p909,trivial⟩⟩⟩
lemma p911:P 99823:=sm (p:=99823) (fuel:=158) (by decide +kernel)
lemma p912:P 105883:=sm (p:=105883) (fuel:=163) (by decide +kernel)
lemma p913:P 7588943153063:=nm1 (N:=7588943153063) (F:=7588943153062) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,7588943153062,3794471576531,3794471576530,true),(359,1,2,5093452592249,3146733425600,2111985450473,true),(99823,1,2,2763959208182,1089315068556,396738037645,true),(105883,1,2,1048781407979,1153349029091,159391234619,true)]) (by decide +kernel) ⟨p3,⟨p164,⟨p911,⟨p912,trivial⟩⟩⟩⟩
lemma p914:P 589836441930849573359509:=nm1 (N:=589836441930849573359509) (F:=589836441930849573359508) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,589836441930849573359508,294918220965424786679754,294918220965424786679753,true),(3,2,3,350365693619148739826092,473047877391133326750811,280992722549755960812200,true),(7,1,2,49627602591667295472204,569211295479617899113061,47892245976321607473598,true),(308425133,1,2,263460939399662908186892,466392365362401644624260,208322446651430749932351,true),(7588943153063,1,2,431468689271260510027535,310245463659932820078171,226946309250589051468757,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p910,⟨p913,trivial⟩⟩⟩⟩⟩
lemma p915:P 26241469399638339009020539704601:=nm1 (N:=26241469399638339009020539704601) (F:=26241469399638339009020539704600) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,3,7,26241469399638339009020539704600,13120734699819169504510269852300,13120734699819169504510269852299,true),(3,1,2,17879541271201509064036491454111,20281622309237835987675042553230,13818818512119480299464463439899,true),(5,2,2,8406742459613927462253255151763,429944416157384751555357333959,137737408052081906248440023557,true),(74149,1,2,8414803765534493368837079220186,8231013216140114404001649404451,2639423880977282167498217887034,true),(589836441930849573359509,1,2,17079671655150494050555934632266,23845318730400503036948828204782,15520099435943310844573155177829,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p907,⟨p914,trivial⟩⟩⟩⟩⟩
lemma p916:P 20140072445434251564103484669228374473722904164614100730178113141441869:=nm1 (N:=20140072445434251564103484669228374473722904164614100730178113141441869) (F:=20140072445434251564103484669228374473722904164614100730178113141441868) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,20140072445434251564103484669228374473722904164614100730178113141441868,10070036222717125782051742334614187236861452082307050365089056570720934,10070036222717125782051742334614187236861452082307050365089056570720933,true),(1378504409,1,2,11009423805190010548100791266086619045575242142504264957928447183859750,12981103670172970735430896092809299654178070388270837037514837446611803,7096025704537144669860209970716947056111994992174488981899520754803134,true),(1462476277,1,2,5873054095060693124931510381500422704294802737384546471083488213146145,15338016131454739724438053688060676745903615759034447896566217157437274,4472724648583305624777084935673924774995258706327301748386455317803195,true),(95173468644815176919,1,2,2277662639586555029489067267840990441447340237494329450460420238107408,17711342847374400442435860950034584454037125914870231869653574944287425,2002994974803002733597877031858369055609693489087446188027122784999046,true),(26241469399638339009020539704601,1,2,5243968763895502831255042302604777194110492885094192798703674220673215,174286343642241495924385839846401192506648935190253360794041561480243,45379784234125962391901406191405777725980539605679085374545102167229,true)]) (by decide +kernel) ⟨p3,⟨p899,⟨p901,⟨p906,⟨p915,trivial⟩⟩⟩⟩⟩
lemma p917:P 638999:=sm (p:=638999) (fuel:=400) (by decide +kernel)
lemma p918:P 95111:=sm (p:=95111) (fuel:=154) (by decide +kernel)
lemma p919:P 34810627:=nm1 (N:=34810627) (F:=34810626) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,34810626,17405313,17405312,true),(3,1,2,15255877,29725334,13027229,true),(61,1,2,11991678,30583829,10535616,true),(95111,1,2,28390079,11565075,9431987,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p41,⟨p918,trivial⟩⟩⟩⟩
lemma p920:P 2719:=sm (p:=2719) (fuel:=26) (by decide +kernel)
lemma p921:P 2389663:=nm1 (N:=2389663) (F:=2389662) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,2389662,1194831,1194830,true),(3,6,3,1695323,231446,164197,true),(11,1,2,1958681,271523,222553,true),(149,1,2,438884,1156878,212471,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p809,trivial⟩⟩⟩⟩
lemma p922:P 74136403082771:=nm1 (N:=74136403082771) (F:=74136403082770) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,74136403082770,37068201541385,37068201541384,true),(5,1,2,21169289893277,24425502824739,6974583721153,true),(7,1,2,29801372275305,11583644239488,4656396586981,true),(163,1,2,57286685262583,63768813668446,49275441028801,true),(2719,1,2,47779495362359,37640723708952,24258727279765,true),(2389663,1,2,35110087712384,73891793141022,34994243455675,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p224,⟨p920,⟨p921,trivial⟩⟩⟩⟩⟩⟩
lemma p923:P 491:=sm (p:=491) (fuel:=11) (by decide +kernel)
lemma p924:P 2477:=sm (p:=2477) (fuel:=25) (by decide +kernel)
lemma p925:P 8709133:=nm1 (N:=8709133) (F:=8709132) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,2,2,8709132,4354566,4354565,true),(3,1,5,3988582,7379605,3379688,true),(293,1,2,20558,1859434,4389,true),(2477,1,2,6001863,4983136,3434107,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p10,⟨p924,trivial⟩⟩⟩⟩
lemma p926:P 104509597:=nm1 (N:=104509597) (F:=104509596) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,104509596,52254798,52254797,true),(3,1,2,48465834,53517786,24818621,true),(8709133,1,2,4096,88482240,3467,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p925,trivial⟩⟩⟩
lemma p927:P 80050170918121:=nm1 (N:=80050170918121) (F:=80050170918120) (R:=1) (t0:=0) (bases:=[7,3,2]) (ws:=[(2,3,7,80050170918120,40025085459060,40025085459059,true),(3,1,3,55878674137324,61423946205679,42876718873796,true),(5,1,2,75940306872219,31370684432316,29760078901247,true),(13,1,2,31797202580874,63332842352312,25156813473375,true),(491,1,2,8031089585625,32492585142406,3259841411383,true),(104509597,1,2,65465877315798,12091228614391,9888334777906,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p40,⟨p923,⟨p926,trivial⟩⟩⟩⟩⟩⟩
lemma p928:P 577:=sm (p:=577) (fuel:=12) (by decide +kernel)
lemma p929:P 967:=sm (p:=967) (fuel:=16) (by decide +kernel)
lemma p930:P 34400059:=nm1 (N:=34400059) (F:=34400058) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,34400058,17200029,17200028,true),(3,1,2,4423739,9992106,1284953,true),(7,2,2,583329,31013470,525901,true),(11,2,2,7207532,14447829,3027122,true),(967,1,2,31585190,993786,912467,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p5,⟨p929,trivial⟩⟩⟩⟩⟩
lemma p931:P 170183903084683:=nm1 (N:=170183903084683) (F:=170183903084682) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,170183903084682,85091951542341,85091951542340,true),(3,1,2,126917431645484,14422157146399,10755559783452,true),(577,1,2,142688291911198,83350462355510,69884018922743,true),(1429,1,2,107036825069634,70747382582692,44496424611145,true),(34400059,1,2,98440400863689,13052919726172,7550271365245,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p928,⟨p661,⟨p930,trivial⟩⟩⟩⟩⟩
lemma p932:P 27697:=sm (p:=27697) (fuel:=83) (by decide +kernel)
lemma p933:P 2983489:=nm1 (N:=2983489) (F:=2983488) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,6,7,2983488,1491744,1491743,true),(3,1,2,896866,2684533,806996,true),(41,1,2,1416381,2414063,1146051,true),(379,1,2,410071,54865,7541,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p55,⟨p305,trivial⟩⟩⟩⟩
lemma p934:P 134362387798459:=nm1 (N:=134362387798459) (F:=134362387798458) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,134362387798458,67181193899229,67181193899228,true),(3,1,2,83664450578863,106474237605504,66299123854733,true),(271,1,2,115991250648508,44853000682261,38720327390114,true),(27697,1,2,74927936851938,82597278825547,46060834385182,true),(2983489,1,2,108645504382696,122049015132722,98688904132871,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p76,⟨p932,⟨p933,trivial⟩⟩⟩⟩⟩
lemma p935:P 537449551193837:=nm1 (N:=537449551193837) (F:=537449551193836) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,537449551193836,268724775596918,268724775596917,true),(134362387798459,1,2,16,250809790557124,7,true)]) (by decide +kernel) ⟨p3,⟨p934,trivial⟩⟩
lemma p936:P 24148601179858916501899112025775479777332707860252020073744085062054707:=nm1 (N:=24148601179858916501899112025775479777332707860252020073744085062054707) (F:=24148601179858916501899112025775479777332707860252020073744085062054706) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,24148601179858916501899112025775479777332707860252020073744085062054706,12074300589929458250949556012887739888666353930126010036872042531027353,12074300589929458250949556012887739888666353930126010036872042531027352,true),(638999,1,2,1638136095440813425178305490909263459727005199302130875545107515137605,17946004460937530083805629343241895695122150215033388612360736843066369,1217378905612261941361831191248170299726542254372031462333037890664625,true),(34810627,1,2,3749188192685893752723133586957977050006768927900592438362047566714339,6846075021749262614362080340787211032747416951952489621498339057954015,1062886560037765070272265713536569535101543464894250993360023858133167,true),(74136403082771,1,2,19425251154440707584251984835192197079038636805489394045236838411614567,22753156847945334874538684706908799604614738009910116149291715127670231,18302749009593060969349673800194157840660650584914123962692210583610035,true),(80050170918121,1,2,10175455820803872235199964133977762698423141757303298677896418316498886,4131040196471701956507755945113941925626321612188384481711385522238145,1740689520692491482099904093423029045346974166882455740246487966721132,true),(170183903084683,1,2,6447355915398719169177105114248174536426205533490226851254840523101542,5233068124539875578930774874686173163231523463611299642383354332413478,1397159714434182569160518297606264769491601257579279624994868347392271,true),(537449551193837,1,2,19398031103504614552030184802209720100242044625894748578881626263432188,19744981125968060647013692649944868650400973230206207570769364100429117,15860701626854135221133241934629194435734826189381672320573624209852154,true)]) (by decide +kernel) ⟨p3,⟨p917,⟨p919,⟨p922,⟨p927,⟨p931,⟨p935,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p937:P 27457:=sm (p:=27457) (fuel:=83) (by decide +kernel)
lemma p938:P 14950657:=nm1 (N:=14950657) (F:=14950656) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,8,5,14950656,7475328,7475327,true),(3,4,5,5520729,8126861,3000951,true),(7,1,2,7361681,9380954,4619167,true),(103,1,2,14115821,5072450,4789207,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p163,trivial⟩⟩⟩⟩
lemma p939:P 5749:=sm (p:=5749) (fuel:=38) (by decide +kernel)
lemma p940:P 1276279:=nm1 (N:=1276279) (F:=1276278) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1276278,638139,638138,true),(3,1,2,140572,1229421,135410,true),(37,1,2,678350,375477,199568,true),(5749,1,2,1226543,754292,724897,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p38,⟨p939,trivial⟩⟩⟩⟩
lemma p941:P 535210151209:=nm1 (N:=535210151209) (F:=535210151208) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,3,7,535210151208,267605075604,267605075603,true),(3,1,2,63510703058,157233149383,18658068870,true),(101,1,2,90557849932,13126991978,2221094213,true),(173,1,2,205580420175,21444382391,8237035737,true),(1276279,1,2,70147027835,85468019216,11201819527,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p193,⟨p294,⟨p940,trivial⟩⟩⟩⟩⟩
lemma p942:P 4021:=sm (p:=4021) (fuel:=32) (by decide +kernel)
lemma p943:P 36313:=sm (p:=36313) (fuel:=95) (by decide +kernel)
lemma p944:P 905874410893:=nm1 (N:=905874410893) (F:=905874410892) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,905874410892,452937205446,452937205445,true),(3,1,2,629325325242,394141165514,273816120861,true),(11,1,3,75911628739,276385875384,23160938987,true),(47,1,2,146618933322,410457243533,66433936644,true),(4021,1,2,888825470921,421691389422,413754978923,true),(36313,1,2,407511728932,248969932298,112000257809,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p304,⟨p942,⟨p943,trivial⟩⟩⟩⟩⟩⟩
lemma p945:P 539164337:=nm1 (N:=539164337) (F:=539164336) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,539164336,269582168,269582167,true),(53,1,2,203400350,392472292,148060611,true),(701,1,2,378203290,336134622,235785661,true),(907,1,2,381966918,418680714,296611201,true)]) (by decide +kernel) ⟨p3,⟨p51,⟨p226,⟨p1,trivial⟩⟩⟩⟩
lemma p946:P 1117585229376971:=nm1 (N:=1117585229376971) (F:=1117585229376970) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1117585229376970,558792614688485,558792614688484,true),(5,1,2,411965425643134,340788951861949,125621976667096,true),(17,1,2,268728497812880,14768891159471,3551247664448,true),(89,1,2,602369940323364,793932858238929,427923773388406,true),(137,1,2,700290129141620,577658366911460,361966534391009,true),(539164337,1,2,1116063748053825,489009095453230,488343358124189,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p21,⟨p213,⟨p293,⟨p945,trivial⟩⟩⟩⟩⟩⟩
lemma p947:P 417133:=sm (p:=417133) (fuel:=323) (by decide +kernel)
lemma p948:P 73004809:=nm1 (N:=73004809) (F:=73004808) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,3,7,73004808,36502404,36502403,true),(3,1,2,45653121,33452165,20919111,true),(67,1,2,57463761,12300278,9681831,true),(83,1,2,30926139,61846480,26199271,true),(547,1,2,25243205,56751290,19623151,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p6,⟨p15,⟨p573,trivial⟩⟩⟩⟩⟩
lemma p949:P 1743296122466207863:=nm1 (N:=1743296122466207863) (F:=1743296122466207862) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1743296122466207862,871648061233103931,871648061233103930,true),(3,1,2,9146751070848085,1740247205442591834,9130753969327985,true),(7,1,2,1268218742811871353,1085290278588761083,789530507731892305,true),(29,1,2,262216135959294926,218572050146234851,32876295472376298,true),(47,1,2,1061211165744029708,1585247166955773328,965000708920102665,true),(417133,1,2,90259381522252795,1168752868609409118,60512330471892557,true),(73004809,1,2,739738289143990223,759892915954175930,322447734688560493,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p73,⟨p304,⟨p947,⟨p948,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p950:P 65142855957218705784291180061907848589818174718792577223444798629099433:=nm1 (N:=65142855957218705784291180061907848589818174718792577223444798629099433) (F:=65142855957218705784291180061907848589818174718792577223444798629099432) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,65142855957218705784291180061907848589818174718792577223444798629099432,32571427978609352892145590030953924294909087359396288611722399314549716,32571427978609352892145590030953924294909087359396288611722399314549715,true),(3,1,2,35396470775500949562704096492001938144527024861588238711559753523720256,9915461727239252073862361189968636815097049952401446170628348368459725,5387733560289658904119849903654269477960237203202955223056668287487778,true),(7,1,2,9278360495760066486891580782071488278347918700345693219871580101657977,53016804032314191977875350022210869421826951050959508753546480837826032,7551235095801274180976736597615053839191469780793399614375553616914407,true),(27457,1,2,31815359993513444753085848014178519053589652750777277244479859526184609,38838145066110129097238394696883966221168460617694387349503989264689418,18968305098107464376317640678395310461199859560525537902452704847784871,true),(14950657,1,2,15367019742338768362779136662638902697068812277295205569618990902486177,34166934746320783940965251570907833036400841073011668525875078008001359,8059885509574898873960549538892316993526264947763068646487156969783751,true),(535210151209,1,2,11227379010156561287748218871534692250203061144187401614432957923240337,25545065703997095617874219127700688627355349097385942811217656738064262,4402695127252023282558428599073205393151994520224473679108968533272007,true),(905874410893,1,2,14986598120510514941034179152409274306750091318704012185303412478865166,46649418500590635333094160626203315568917004875161193836681824919982233,10732045400081796403045425279037545092370089144759650027865654933644068,true),(1117585229376971,1,2,22340212001263230522968050848675577385476471718996074428598402940558726,33940108649485599306074284792564426362960702240208280791687139867251716,11639483891731249018845483806783916014537532102665597410871184922208603,true),(1743296122466207863,1,2,23434871521241851875044764009442003234672226953001796273746748315684147,23388221402801554644259521682161715731647137089915783957282252051344600,8413815385143187753634573880232561896516707239003381035103451780590103,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p937,⟨p938,⟨p941,⟨p944,⟨p946,⟨p949,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma p951:P 63031:=sm (p:=63031) (fuel:=126) (by decide +kernel)
lemma p952:P 41487109:=nm1 (N:=41487109) (F:=41487108) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,41487108,20743554,20743553,true),(3,1,2,41268967,27730786,27584975,true),(13,1,2,23430021,7877216,4448691,true),(19,1,2,15242797,24852978,9131243,true),(13997,1,2,3651330,38382344,3378075,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p42,⟨p338,trivial⟩⟩⟩⟩⟩
lemma p953:P 414871091:=nm1 (N:=414871091) (F:=414871090) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,1,2,414871090,207435545,207435544,true),(5,1,5,63315569,186013050,28388389,true),(41487109,1,2,1024,309429758,763,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p952,trivial⟩⟩⟩
lemma p954:P 2095426757711891:=nm1 (N:=2095426757711891) (F:=2095426757711890) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,2095426757711890,1047713378855945,1047713378855944,true),(5,1,2,194275344395208,1104740568014134,102424889597507,true),(41,1,2,2056839545664397,1209149540872455,1186883093448769,true),(97,1,2,886465748720018,1580370297737922,668572229539003,true),(127,1,2,778932186439890,237653258526781,88342754809988,true),(414871091,1,2,1962933531409291,1420889206066672,1331046793566469,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p55,⟨p303,⟨p423,⟨p953,trivial⟩⟩⟩⟩⟩⟩
lemma p955:P 160869595949781929574379:=nm1 (N:=160869595949781929574379) (F:=160869595949781929574378) (R:=1) (t0:=0) (bases:=[2,11,3]) (ws:=[(2,1,2,160869595949781929574378,80434797974890964787189,80434797974890964787188,true),(3,1,11,150125393102804389090150,110827798248847133210995,103425800758648737513626,true),(7,1,3,151749084224937096580251,155550713569852101464556,146731756211591020351781,true),(29,1,2,87990741841423955722797,99570600653282070359606,54462068890963349839125,true),(63031,1,2,67673958342587361986819,120907685643963684758977,50862946682121868840515,true),(2095426757711891,1,2,42586488362865150346314,116191329776209095091291,30758955315117538095958,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p73,⟨p951,⟨p954,trivial⟩⟩⟩⟩⟩⟩
lemma p956:P 12421:=sm (p:=12421) (fuel:=56) (by decide +kernel)
lemma p957:P 22067:=sm (p:=22067) (fuel:=74) (by decide +kernel)
lemma p958:P 2840041:=nm1 (N:=2840041) (F:=2840040) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,3,11,2840040,1420020,1420019,true),(3,2,2,1666433,391202,229543,true),(5,1,2,937703,1143819,377657,true),(7,3,2,1825576,1942348,1248539,true),(23,1,2,866917,1792993,547307,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p7,⟨p44,trivial⟩⟩⟩⟩⟩
lemma p959:P 45440657:=nm1 (N:=45440657) (F:=45440656) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,45440656,22720328,22720327,true),(2840041,1,2,65536,37052146,53437,true)]) (by decide +kernel) ⟨p3,⟨p958,trivial⟩⟩
lemma p960:P 11149:=sm (p:=11149) (fuel:=53) (by decide +kernel)
lemma p961:P 496711:=sm (p:=496711) (fuel:=352) (by decide +kernel)
lemma p962:P 287967208829:=nm1 (N:=287967208829) (F:=287967208828) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,287967208828,143983604414,143983604413,true),(13,1,2,240349380743,51381866510,42885437711,true),(11149,1,2,175916997991,129303209418,78990356311,true),(496711,1,2,24954219692,71292157393,6177926178,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p960,⟨p961,trivial⟩⟩⟩⟩
lemma p963:P 839:=sm (p:=839) (fuel:=14) (by decide +kernel)
lemma p964:P 6599:=sm (p:=6599) (fuel:=41) (by decide +kernel)
lemma p965:P 7219:=sm (p:=7219) (fuel:=42) (by decide +kernel)
lemma p966:P 346046700351223:=nm1 (N:=346046700351223) (F:=346046700351222) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,346046700351222,173023350175611,173023350175610,true),(3,2,2,133327051569013,301604349828218,116204022931505,true),(13,1,2,203556054542934,331194792918037,194819673943240,true),(37,1,2,160195654180292,83115371038395,38476660006928,true),(839,1,2,130228748522480,25284991206714,9515573354435,true),(6599,1,2,57749489792954,80592304901990,13449527143603,true),(7219,1,2,239815588181852,139673731371522,96796004725427,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p38,⟨p963,⟨p964,⟨p965,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p967:P 593842772098832033170858783802488121408265875713:=nm1 (N:=593842772098832033170858783802488121408265875713) (F:=593842772098832033170858783802488121408265875712) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,8,5,593842772098832033170858783802488121408265875712,296921386049416016585429391901244060704132937856,296921386049416016585429391901244060704132937855,true),(3,1,2,298723408376800986024685509730134366497963539200,296320711940287693439010685958280625439522737408,149059544381742699544768096530890236870794257407,true),(7,1,2,100049999592748632738163279676136513975187273350,193612851785631393284191291783004318442937453213,32619687655437948542609040335423089158954013072,true),(89,1,2,503595674645999692387873291912624007848447263036,142175438319982675207178046429769827472207656629,120568842701896737993496813073584046933170141878,true),(12421,1,2,591354449500009935149588284279562676715307432219,477914982070535245217065911445158732828150427084,475912420608014230612826105339846106001071262647,true),(22067,1,2,555241102385055905823636855796501525948545601070,462622488188191044035152588102888921990851165608,432550554453795472270977512823079815161379073927,true),(45440657,1,2,236647286192343578576784795387612898727267136350,540736813952097176811336388315333023558833454377,215484477673765835983201207328239491211373641444,true),(287967208829,1,2,190265037385649132078961766594523454418395933533,480938271270793760445390063039754463260177338309,154090851085239657752148065100212233262575658699,true),(346046700351223,1,2,79058540150724006265456494147798999426243589977,186987068646642049161221014858980299686361074496,24893667766670139107275850713305552296397442815,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p213,⟨p956,⟨p957,⟨p959,⟨p962,⟨p966,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma p968:P 99293649429415018494383700688373798867431415248167503755527794982028771228169:=nm1 (N:=99293649429415018494383700688373798867431415248167503755527794982028771228169) (F:=99293649429415018494383700688373798867431415248167503755527794982028771228168) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,99293649429415018494383700688373798867431415248167503755527794982028771228168,49646824714707509247191850344186899433715707624083751877763897491014385614084,49646824714707509247191850344186899433715707624083751877763897491014385614083,true),(173,1,2,45345978695035397295984243275073027127074169405114360474452557777316314842903,69028889532342647761472797475260065929888014507907013297327668693068028903783,31524499019453583837985784364208482548889889197562464102229083371286468623185,true),(751,1,2,718369782092927586494587364034618519604437727915766486755319389449981117647,7086597334414190966065216955486125563177691366220637502528949942019164810467,51270120618563268383007026918156574081295198170708489928009280342859551649,true),(160869595949781929574379,1,2,47135593506100435911293339895641659391938980510785318711958646131802735135044,57657576067990969875050029224231254474384828782364809184735353847504931431923,27370572878579092268504360200282964470692058016254986422744906032445495784152,true),(593842772098832033170858783802488121408265875713,1,2,85922961124761796885572011759707790515221780498537894201946343305970941798744,53176274805029378574718587151901925598409282360071220389748238202959596313014,46015661818132730974782122604360385701302519552387495377749327491725157160529,true)]) (by decide +kernel) ⟨p3,⟨p294,⟨p786,⟨p955,⟨p967,trivial⟩⟩⟩⟩⟩
lemma p969:P 7247:=sm (p:=7247) (fuel:=43) (by decide +kernel)
lemma p970:P 8443:=sm (p:=8443) (fuel:=46) (by decide +kernel)
lemma p971:P 34019:=sm (p:=34019) (fuel:=92) (by decide +kernel)
lemma p972:P 667631:=sm (p:=667631) (fuel:=409) (by decide +kernel)
lemma p973:P 3061:=sm (p:=3061) (fuel:=28) (by decide +kernel)
lemma p974:P 5531:=sm (p:=5531) (fuel:=37) (by decide +kernel)
lemma p975:P 2675001779:=nm1 (N:=2675001779) (F:=2675001778) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,2675001778,1337500889,1337500888,true),(79,1,2,1512370230,418587923,236657754,true),(3061,1,2,723444451,936710505,253329931,true),(5531,1,2,434814751,905870379,147246931,true)]) (by decide +kernel) ⟨p3,⟨p105,⟨p973,⟨p974,trivial⟩⟩⟩⟩
lemma p976:P 5350003559:=nm1 (N:=5350003559) (F:=5350003558) (R:=1) (t0:=0) (bases:=[17,2]) (ws:=[(2,1,17,5350003558,2675001779,2675001778,true),(2675001779,1,2,4,1783334520,1,true)]) (by decide +kernel) ⟨p3,⟨p975,trivial⟩⟩
lemma p977:P 963000640621:=nm1 (N:=963000640621) (F:=963000640620) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,963000640620,481500320310,481500320309,true),(3,2,2,427588058146,820471287905,364302690944,true),(5,1,2,180060241467,564665060004,105580124003,true),(5350003559,1,2,722910993482,775777454828,582365189527,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p976,trivial⟩⟩⟩⟩
lemma p978:P 62347:=sm (p:=62347) (fuel:=125) (by decide +kernel)
lemma p979:P 58679:=sm (p:=58679) (fuel:=121) (by decide +kernel)
lemma p980:P 7804458075774907:=nm1 (N:=7804458075774907) (F:=7804458075774906) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,7804458075774906,3902229037887453,3902229037887452,true),(3,5,2,4139521846773515,1221645409667130,647966561320217,true),(7,1,2,7589239829935167,3692433731158996,3590609991088405,true),(13,1,2,6394401810154382,384885532403447,315347038988158,true),(19,1,2,2449532996057626,7453055736378173,2339240696850332,true),(83,1,2,3125680332915387,7506407150806348,3006311133243061,true),(1907,1,2,2903385144617247,1082607973914616,402747747299005,true),(58679,1,2,7580825186795599,7016270861425914,6815223087529553,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p40,⟨p42,⟨p15,⟨p626,⟨p979,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p981:P 4293481:=nm1 (N:=4293481) (F:=4293480) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,3,7,4293480,2146740,2146739,true),(3,1,2,3418411,3154010,2511179,true),(5,1,2,3410629,373561,296747,true),(37,1,2,2045773,3009925,1434179,true),(967,1,2,2199319,657690,336899,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p38,⟨p929,trivial⟩⟩⟩⟩⟩
lemma p982:P 910544276557:=nm1 (N:=910544276557) (F:=910544276556) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,910544276556,455272138278,455272138277,true),(3,2,2,453400085204,152381397117,75877406750,true),(43,1,2,59084299564,558655419461,36250586606,true),(137,1,2,348617402538,44596676203,17074597930,true),(4293481,1,2,498945337319,129216285871,70805852061,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p85,⟨p293,⟨p981,trivial⟩⟩⟩⟩⟩
lemma p983:P 167035974878381282873:=nm1 (N:=167035974878381282873) (F:=167035974878381282872) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,167035974878381282872,83517987439190641436,83517987439190641435,true),(11,1,2,45324683589118181397,132648492718072947199,35993749043567513411,true),(37,1,2,79087421776578804748,50246048632071347340,23790266998857335323,true),(103,1,2,54807924597116001685,50741246275944617710,16649242187980913743,true),(547,1,2,1674693230404121485,41962755332962374472,420716210004362839,true),(910544276557,1,2,112692137477291866257,147687202115386351819,99638335373811512231,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p38,⟨p163,⟨p573,⟨p982,trivial⟩⟩⟩⟩⟩⟩
lemma p984:P 2113205231215790390088705116495509451522843:=nm1 (N:=2113205231215790390088705116495509451522843) (F:=2113205231215790390088705116495509451522842) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,2113205231215790390088705116495509451522842,1056602615607895195044352558247754725761421,1056602615607895195044352558247754725761420,true),(13,1,2,1641658378722714176803187886384878874227717,703213640508181756450858099614367306395788,546296473205386314077260613395347728116349,true),(62347,1,2,784613577814206945790119344406512774258809,1740665603447325100159968769817377415714140,646293056029004062157291637725810143149133,true),(7804458075774907,1,2,1381886654956893979761892061402304415156946,1630956578290154014080983859506297363098801,1066530168040822695502328937308851997121408,true),(167035974878381282873,1,2,750224131244271433873403847563332904681829,613978953605557253598689439168434795731400,217973067767765493192036823595881123983693,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p978,⟨p980,⟨p983,trivial⟩⟩⟩⟩⟩
lemma p985:P 780464359220749328044135412828213938328013400302198407290215323101763:=nm1 (N:=780464359220749328044135412828213938328013400302198407290215323101763) (F:=780464359220749328044135412828213938328013400302198407290215323101762) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,780464359220749328044135412828213938328013400302198407290215323101762,390232179610374664022067706414106969164006700151099203645107661550881,390232179610374664022067706414106969164006700151099203645107661550880,true),(8443,1,2,704728502839634534320419488712367588654564129630519476434901743524445,124816557011754176262938740401016978355356938455179889812888002617410,112704423095394652206221730517239751694456594877720481179665391248253,true),(34019,1,2,239870100498391428242076823128498437917888140782579161463758076718547,717512985073268602302285465400319739125815926130950964895105394306933,220522448981870273902689175396676628980241953145011327156773054755859,true),(667631,1,2,518855236557438245177753729322239576495137729397401457071106977548823,409421923633795697452659003533569227366363212723993591911140590266291,272185022325574026684361244795633023686100027200935238792899323193227,true),(963000640621,1,2,22256741061381688796034700676167296116554115573710697262242441044045,76694959093474306020481508733336420182767372116066476213263784529714,2187133627679095916153112201208292068130672510815168221044348874205,true),(2113205231215790390088705116495509451522843,1,2,18623502673437506331822991298585022217237341821142648767238923833718,99416174655468626573795123797561020858540041341590344151527664964057,2372276674270748531621360297891744416618502279502611781983821972836,true)]) (by decide +kernel) ⟨p3,⟨p970,⟨p971,⟨p972,⟨p977,⟨p984,trivial⟩⟩⟩⟩⟩⟩
lemma p986:P 302088306534078666013737713076675607014880871311387601516135291748551827782011:=nm1 (N:=302088306534078666013737713076675607014880871311387601516135291748551827782011) (F:=302088306534078666013737713076675607014880871311387601516135291748551827782010) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,302088306534078666013737713076675607014880871311387601516135291748551827782010,151044153267039333006868856538337803507440435655693800758067645874275913891005,151044153267039333006868856538337803507440435655693800758067645874275913891004,true),(5,1,2,228798234688313582657446804717204351348470284634729316666669398920648872423900,140163903593421595642853888359961760804400074108735650820094487006665110267562,106158540451747318122779120296731388549151057048108750327806006384381186624567,true),(7,2,2,94508671453588002426654093797678788639654210552659660343064585397476390178408,152704671800557517872361315784096566909481214289774388930622142602707284603164,47773830845050623271454020501207724553425245087181038977301399463524027605977,true),(109,1,2,91488456326036924136105637041284525183899899457150230930780876271782009100606,246060924464436323410033733846204143486803492368977616029797124531280197918041,74520375845363276588528738956416796922980276773168976192706439197393566115164,true),(7247,1,2,49710240005940488523669829367261482959786726757288883833079411875558433066066,112902707783106267684106077293745713683693742168289784272076147584574948523554,18578741976514205157374774203983696635477686548259210234088492805238854648819,true),(780464359220749328044135412828213938328013400302198407290215323101763,1,2,98254662440073153327650252559129935626358209611418380685616191807547417416895,171522169300196598926843877354923239410729985689941215427062046436300223154752,55787835811773535982216326915856744557118070130544325050343417492912967335117,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p403,⟨p969,⟨p985,trivial⟩⟩⟩⟩⟩⟩
lemma p987:P 98453:=sm (p:=98453) (fuel:=157) (by decide +kernel)
lemma p988:P 267541:=sm (p:=267541) (fuel:=259) (by decide +kernel)
lemma p989:P 2265258410279:=nm1 (N:=2265258410279) (F:=2265258410278) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,2265258410278,1132629205139,1132629205138,true),(43,1,2,1911538936535,1706103887390,1439696237621,true),(98453,1,2,893669993835,882685894192,348229541513,true),(267541,1,2,1735381748218,969557918872,742764317137,true)]) (by decide +kernel) ⟨p3,⟨p85,⟨p987,⟨p988,trivial⟩⟩⟩⟩
lemma p990:P 635801:=sm (p:=635801) (fuel:=399) (by decide +kernel)
lemma p991:P 1271603:=nm1 (N:=1271603) (F:=1271602) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,1271602,635801,635800,true),(635801,1,2,4,423868,1,true)]) (by decide +kernel) ⟨p3,⟨p990,trivial⟩⟩
lemma p992:P 1501921:=nm1 (N:=1501921) (F:=1501920) (R:=1) (t0:=0) (bases:=[13,2]) (ws:=[(2,5,13,1501920,750960,750959,true),(3,2,2,217968,928624,134767,true),(5,1,2,150485,1226646,122903,true),(7,1,2,24888,421180,6979,true),(149,1,2,1154505,1377489,1058855,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p7,⟨p809,trivial⟩⟩⟩⟩⟩
lemma p993:P 693887503:=nm1 (N:=693887503) (F:=693887502) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,693887502,346943751,346943750,true),(3,1,2,56424834,443783390,36087123,true),(7,1,2,508555345,623387452,456885329,true),(11,1,2,553079865,634994552,506137809,true),(1501921,1,2,686762065,597312104,591178385,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p5,⟨p992,trivial⟩⟩⟩⟩⟩
lemma p994:P 499229:=sm (p:=499229) (fuel:=353) (by decide +kernel)
lemma p995:P 30952199:=nm1 (N:=30952199) (F:=30952198) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,30952198,15476099,15476098,true),(31,1,2,18344934,11348518,6726107,true),(499229,1,2,12781261,10831187,4472581,true)]) (by decide +kernel) ⟨p3,⟨p84,⟨p994,trivial⟩⟩⟩
lemma p996:P 68639:=sm (p:=68639) (fuel:=131) (by decide +kernel)
lemma p997:P 1235503:=nm1 (N:=1235503) (F:=1235502) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1235502,617751,617750,true),(3,2,2,72095,387802,22629,true),(68639,1,2,262144,48903,10376,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p996,trivial⟩⟩⟩
lemma p998:P 14826037:=nm1 (N:=14826037) (F:=14826036) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,14826036,7413018,7413017,true),(3,1,2,11733154,10914985,8637992,true),(1235503,1,2,4096,5383716,1487,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p997,trivial⟩⟩⟩
lemma p999:P 5040852581:=nm1 (N:=5040852581) (F:=5040852580) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,5040852580,2520426290,2520426289,true),(5,1,2,3141647882,2959703897,1844598176,true),(17,1,2,4448282920,3289737343,2903017336,true),(14826037,1,2,4597262108,2121203761,1934539746,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p21,⟨p998,trivial⟩⟩⟩⟩
lemma p1000:P 1872305666601307429:=nm1 (N:=1872305666601307429) (F:=1872305666601307428) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,1872305666601307428,936152833300653714,936152833300653713,true),(3,1,3,435232843518464702,479024274360947575,111353130401479506,true),(30952199,1,2,128797460579272051,1289184564816574816,88684076071712531,true),(5040852581,1,2,914540445863722705,1287765309658671719,629017730102219075,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p995,⟨p999,trivial⟩⟩⟩⟩
lemma p1001:P 599959:=sm (p:=599959) (fuel:=387) (by decide +kernel)
lemma p1002:P 229184339:=nm1 (N:=229184339) (F:=229184338) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,229184338,114592169,114592168,true),(191,1,2,35196459,119642403,18373807,true),(599959,1,2,31045081,221188864,29962021,true)]) (by decide +kernel) ⟨p3,⟨p725,⟨p1001,trivial⟩⟩⟩
lemma p1003:P 57899:=sm (p:=57899) (fuel:=120) (by decide +kernel)
lemma p1004:P 593513:=sm (p:=593513) (fuel:=385) (by decide +kernel)
lemma p1005:P 14244313:=nm1 (N:=14244313) (F:=14244312) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,14244312,7122156,7122155,true),(3,1,2,4904695,12609414,4341755,true),(593513,1,2,2532903,11284165,2006533,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1004,trivial⟩⟩⟩
lemma p1006:P 36288185049029:=nm1 (N:=36288185049029) (F:=36288185049028) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,36288185049028,18144092524514,18144092524513,true),(11,1,2,4897588289337,14459371109132,1951490451219,true),(57899,1,2,5752404524962,11068439980551,1754569542190,true),(14244313,1,2,6118189246120,11741798869815,1979667692896,true)]) (by decide +kernel) ⟨p3,⟨p5,⟨p1003,⟨p1005,trivial⟩⟩⟩⟩
lemma p1007:P 46057794352593579732930079:=nm1 (N:=46057794352593579732930079) (F:=46057794352593579732930078) (R:=1) (t0:=0) (bases:=[3,2,5]) (ws:=[(2,1,3,46057794352593579732930078,23028897176296789866465039,23028897176296789866465038,true),(3,1,2,30103002703488474796254352,36023460118097421467511961,23544642824673844190418890,true),(13,1,5,28098857116875018471712490,12870706203844915399293407,7852137508941524217753418,true),(71,1,2,31456482193480930541411843,5227905894950969700926151,3570547200648974797524179,true),(229184339,1,2,10019017590464542540642013,8272725818066420707530722,1799577827322299756325097,true),(36288185049029,1,2,33766872288528343655812869,14858874958871895915640115,10893655246415107387535061,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p66,⟨p1002,⟨p1006,trivial⟩⟩⟩⟩⟩⟩
lemma p1008:P 12067142120379517890027680699:=nm1 (N:=12067142120379517890027680699) (F:=12067142120379517890027680698) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,12067142120379517890027680698,6033571060189758945013840349,6033571060189758945013840348,true),(131,1,2,4472616534597300453684289427,10126230041079120344980613962,3753228681907821702578496489,true),(46057794352593579732930079,1,2,6690136413948476231380268575,3845861634367843767192142338,2132181647188763787648636289,true)]) (by decide +kernel) ⟨p3,⟨p201,⟨p1007,trivial⟩⟩⟩
lemma p1009:P 12758563017773543950086369996968206561659977854941934074140248961:=nm1 (N:=12758563017773543950086369996968206561659977854941934074140248961) (F:=12758563017773543950086369996968206561659977854941934074140248960) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,7,3,12758563017773543950086369996968206561659977854941934074140248960,6379281508886771975043184998484103280829988927470967037070124480,6379281508886771975043184998484103280829988927470967037070124479,true),(5,1,2,7674870589553561963245647778674564428854495067863110484024194861,1002835025341042733724993790945171531232947305609517876070309782,603252030141814828707043759554403274289253578519833117927716679,true),(1271603,1,2,8970837022463909040974707656136575794736630525870029027995104223,823791971999168729941951338784103375839855564222564113285092973,579226948279659638562574740005114341781725627756225978892595205,true),(693887503,1,2,6912540981791594142673551494007116775067065115241963987093099495,2066462259678651421022523416251394130678554400911678631131270863,1119601403187416679552370407054552141753420367083798322878544761,true),(1872305666601307429,1,2,9894791210170569322983495066073810118044229021080147195539623476,5664186357655443353676442856593185484120075179993664243454104367,4392809856911106249246569589528332801801726904984338731931566684,true),(12067142120379517890027680699,1,2,739553225221216255984074209321012221916072408248385653954896366,1898103504628046818582602288811132825619113605577079475787655013,110024033795643663057129482601622768952629373682938255261547904,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p991,⟨p993,⟨p1000,⟨p1008,trivial⟩⟩⟩⟩⟩⟩
lemma p1010:P 982649034088928725673484013218652055949433652918819741517779110892860809984047:=nm1 (N:=982649034088928725673484013218652055949433652918819741517779110892860809984047) (F:=982649034088928725673484013218652055949433652918819741517779110892860809984046) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,982649034088928725673484013218652055949433652918819741517779110892860809984046,491324517044464362836742006609326027974716826459409870758889555446430404992023,491324517044464362836742006609326027974716826459409870758889555446430404992022,true),(17,1,2,970734448024001084274358330728069600255710126122317154476738444244347861253128,378558925470347053209869272150948756161678113201507406789214751354185201449843,373968911394421350448635829003431282653795405576808909046596464340318445469980,true),(2265258410279,1,2,261611630479291952380654140741991627861143450514918360044083493710419720230918,45293728389873585065766606287069396538773103083934123153591757681819722254077,12058594394841351017533054920711310738257711523389402360691646060185958606864,true),(12758563017773543950086369996968206561659977854941934074140248961,1,2,486302065359336874199607077900778909483669937120374054374967714378349785836728,513850476051396210078807576771003071539719971346535129053750106894414477293975,254298878969902871463869674439957701411875343893621239627404249552875881112592,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p989,⟨p1009,trivial⟩⟩⟩⟩
lemma p1011:P 5981:=sm (p:=5981) (fuel:=39) (by decide +kernel)
lemma p1012:P 1910869:=nm1 (N:=1910869) (F:=1910868) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1910868,955434,955433,true),(3,1,2,1089498,910746,519269,true),(17,2,2,776079,1478177,600345,true),(19,1,2,502694,866445,227936,true),(29,1,2,27480,1196840,17211,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p21,⟨p42,⟨p73,trivial⟩⟩⟩⟩⟩
lemma p1013:P 22857814979:=nm1 (N:=22857814979) (F:=22857814978) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,22857814978,11428907489,11428907488,true),(5981,1,2,8181701982,1692880261,605947760,true),(1910869,1,2,9471362460,5849652431,2423861532,true)]) (by decide +kernel) ⟨p3,⟨p1011,⟨p1012,trivial⟩⟩⟩
lemma p1014:P 14783:=sm (p:=14783) (fuel:=61) (by decide +kernel)
lemma p1015:P 39157:=sm (p:=39157) (fuel:=99) (by decide +kernel)
lemma p1016:P 33029:=sm (p:=33029) (fuel:=91) (by decide +kernel)
lemma p1017:P 70626178565191:=nm1 (N:=70626178565191) (F:=70626178565190) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,70626178565190,35313089282595,35313089282594,true),(3,2,2,55029938600872,52282865698233,40737343400162,true),(5,1,2,49046954618372,8314398070482,5774004952931,true),(17,2,2,9777746197606,40699610097389,5634602720384,true),(229,1,2,52744900434468,23450909127520,17513560724329,true),(359,1,2,47488886208842,37967070302831,25528974070570,true),(33029,1,2,11150241431835,70393767697174,11113549126765,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p21,⟨p494,⟨p164,⟨p1016,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p1018:P 5396493115026157436136373:=nm1 (N:=5396493115026157436136373) (F:=5396493115026157436136372) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,5396493115026157436136372,2698246557513078718068186,2698246557513078718068185,true),(3,1,3,2587777978074324906037498,4533900455668049134123873,2174139298221277290189560,true),(11,1,2,1894259123772774677496960,1358846515384091157761382,476977799231507068461269,true),(14783,1,2,3149139994906294016889252,1743392358745042526278531,1017361921291253894812360,true),(39157,1,2,1694338447308277078845212,4344853647691601440595685,1364154910661052351841358,true),(70626178565191,1,2,2579501444111544263931428,4272152800162648158272927,2042071412414155029653836,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p1014,⟨p1015,⟨p1017,trivial⟩⟩⟩⟩⟩⟩
lemma p1019:P 3519811:=nm1 (N:=3519811) (F:=3519810) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,3519810,1759905,1759904,true),(3,2,2,1101059,806250,252209,true),(5,1,2,2131481,1947183,1179149,true),(7,1,2,1913003,2079150,1130009,true),(37,1,2,3142782,811742,724791,true),(151,1,2,671958,1743717,332888,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p7,⟨p38,⟨p87,trivial⟩⟩⟩⟩⟩⟩
lemma p1020:P 1661350793:=nm1 (N:=1661350793) (F:=1661350792) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,1661350792,830675396,830675395,true),(59,1,2,1442222701,897713213,779307043,true),(3519811,1,2,1037663662,730123841,456028300,true)]) (by decide +kernel) ⟨p3,⟨p114,⟨p1019,trivial⟩⟩⟩
lemma p1021:P 1373:=sm (p:=1373) (fuel:=19) (by decide +kernel)
lemma p1022:P 2098894117:=nm1 (N:=2098894117) (F:=2098894116) (R:=1) (t0:=0) (bases:=[2,7]) (ws:=[(2,2,2,2098894116,1049447058,1049447057,true),(3,1,7,798762782,433377111,164927570,true),(11,1,2,763993729,990380097,360496595,true),(37,1,2,1874557182,463026043,413536246,true),(313,1,2,1085990573,369439833,191152175,true),(1373,1,2,1146422331,2044393938,1116654167,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p38,⟨p434,⟨p1021,trivial⟩⟩⟩⟩⟩⟩
lemma p1023:P 524723529251:=nm1 (N:=524723529251) (F:=524723529250) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,524723529250,262361764625,262361764624,true),(5,3,2,299774016901,434301139777,248115798049,true),(2098894117,1,2,60975910970,518200155253,60217857156,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p1022,trivial⟩⟩⟩
lemma p1024:P 443:=sm (p:=443) (fuel:=11) (by decide +kernel)
lemma p1025:P 255841:=sm (p:=255841) (fuel:=253) (by decide +kernel)
lemma p1026:P 8668404763:=nm1 (N:=8668404763) (F:=8668404762) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,8668404762,4334202381,4334202380,true),(3,1,2,1296826545,5346660993,799880957,true),(5647,1,2,5662792168,365005784,238446629,true),(255841,1,2,3599874968,6554004728,2721792325,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p691,⟨p1025,trivial⟩⟩⟩⟩
lemma p1027:P 7680206620019:=nm1 (N:=7680206620019) (F:=7680206620018) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,7680206620018,3840103310009,3840103310008,true),(443,1,2,5352175010573,3199222781446,2229471298269,true),(8668404763,1,2,2137878258359,562203121928,156496028117,true)]) (by decide +kernel) ⟨p3,⟨p1024,⟨p1026,trivial⟩⟩⟩
lemma p1028:P 1057844598828863374491073314389501087:=nm1 (N:=1057844598828863374491073314389501087) (F:=1057844598828863374491073314389501086) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,1,5,1057844598828863374491073314389501086,528922299414431687245536657194750543,528922299414431687245536657194750542,true),(79,1,2,556061377580239051476103686904408882,132253322033655384632282562006306580,69519629368070111430560284914525517,true),(1661350793,1,2,858295879392738494895092822132330941,31060421466662671860042353092313201,25201274163097741861255930753570597,true),(524723529251,1,2,1014732262098996490004854005433252232,473155853928344863196176047698168809,453872440728665038662352613764996194,true),(7680206620019,1,2,556454112795994504786991999008509519,624815140504567214074077233708480277,328669215739145575475510031733484155,true)]) (by decide +kernel) ⟨p3,⟨p105,⟨p1020,⟨p1023,⟨p1027,trivial⟩⟩⟩⟩⟩
lemma p1029:P 630475380902002571196679695376142647853:=nm1 (N:=630475380902002571196679695376142647853) (F:=630475380902002571196679695376142647852) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,630475380902002571196679695376142647852,315237690451001285598339847688071323926,315237690451001285598339847688071323925,true),(149,1,2,526179237635322587793195792919484432384,124140062840101182917129581036132337285,103604241503854103199331186376494259618,true),(1057844598828863374491073314389501087,1,2,3300237304478531043615178356535715836,375118431642066106931957398433388698218,1963565714384414238689984692144588993,true)]) (by decide +kernel) ⟨p3,⟨p809,⟨p1028,trivial⟩⟩⟩
lemma p1030:P 8879204978465325913300608779755824843056481727049130288128790779734755904139573:=nm1 (N:=8879204978465325913300608779755824843056481727049130288128790779734755904139573) (F:=8879204978465325913300608779755824843056481727049130288128790779734755904139572) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,8879204978465325913300608779755824843056481727049130288128790779734755904139572,4439602489232662956650304389877912421528240863524565144064395389867377952069786,4439602489232662956650304389877912421528240863524565144064395389867377952069785,true),(17,1,2,8351578268611147882648475855657098178211360501203634944900170378916215038781296,5647591910721989380971129798106921837129340357453025416972916127251534752324800,5311996511620352291626787121355187595647588748072996971178406759155238246787363,true),(23,1,2,6401795263191001142535628554738467944094572821363321833610322656820890842423178,2563306909102021742982881346061414939302132748986475952524974410688766231637506,1848112085326623313625260290545490699568709328847199528464087429510155770213357,true),(73,1,2,5961454093997802698913251411496640709104449495155319298211370968808192136281708,1805554053952186161731177505916207550464138396232352334934980843339738813881094,1212240018444532302190906013989070404108987855784970162221673427022429079358109,true),(22857814979,1,2,5193790158029933186653142275844009153156304786904972988608523298682276100146649,4663337237474753229086856846320188710151473754875828438670634342859741095473817,2727766180228120233128911782167371955434450181129832962326454978978423794579355,true),(5396493115026157436136373,1,2,3824876878890715348326033431716145840307676775576851383844305309411268129333145,6675753937027400281748882181297212899421452853926176087688268533175147606469991,2875700802586160296785924254398967317907108163044337848027300216014814602856811,true),(630475380902002571196679695376142647853,1,2,1154177082150187537913361987021148351221744447372039131636934961092349648249404,8264762596990442330208829848520655359885868490212551696838607077619185022090048,1074307846478744932587298316056235326080923580087453416236102708538418211907491,true)]) (by decide +kernel) ⟨p3,⟨p21,⟨p44,⟨p264,⟨p1013,⟨p1018,⟨p1029,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p1031:P 41131:=sm (p:=41131) (fuel:=101) (by decide +kernel)
lemma p1032:P 827:=sm (p:=827) (fuel:=14) (by decide +kernel)
lemma p1033:P 14159:=sm (p:=14159) (fuel:=59) (by decide +kernel)
lemma p1034:P 50936294551:=nm1 (N:=50936294551) (F:=50936294550) (R:=1) (t0:=0) (bases:=[3,5,2]) (ws:=[(2,1,3,50936294550,25468147275,25468147274,true),(3,1,5,17672093803,45045596616,15628345481,true),(5,2,3,36418801321,8727257252,6239877689,true),(29,1,2,3522650954,24345941858,1683716023,true),(827,1,2,41438288328,40097190523,32620334020,true),(14159,1,2,17671543919,22171065919,7691901591,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p73,⟨p1032,⟨p1033,trivial⟩⟩⟩⟩⟩⟩
lemma p1035:P 6329:=sm (p:=6329) (fuel:=40) (by decide +kernel)
lemma p1036:P 1327:=sm (p:=1327) (fuel:=18) (by decide +kernel)
lemma p1037:P 180936451:=nm1 (N:=180936451) (F:=180936450) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,1,2,180936450,90468225,90468224,true),(3,3,5,167687449,125040634,115884581,true),(5,2,2,151588649,16299877,13656045,true),(101,1,2,170472250,65619788,61824761,true),(1327,1,2,112098691,96826213,59988419,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p193,⟨p1036,trivial⟩⟩⟩⟩⟩
lemma p1038:P 1305467350152061:=nm1 (N:=1305467350152061) (F:=1305467350152060) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1305467350152060,652733675076030,652733675076029,true),(3,1,2,1270902682094506,881833122787225,858484956195584,true),(5,1,2,21596278610692,448624693933772,7421575024991,true),(19,1,2,1019442077671243,1193081093727577,931679424137453,true),(6329,1,2,340373103852202,770814743957481,200973702532880,true),(180936451,1,2,881328114805120,1263777024411073,853182748943126,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p42,⟨p1035,⟨p1037,trivial⟩⟩⟩⟩⟩⟩
lemma p1039:P 21943:=sm (p:=21943) (fuel:=74) (by decide +kernel)
lemma p1040:P 4827461:=nm1 (N:=4827461) (F:=4827460) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,4827460,2413730,2413729,true),(5,1,2,1509169,2244206,701587,true),(11,1,2,75438,3780083,59070,true),(21943,1,2,929133,4702739,905127,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p5,⟨p1039,trivial⟩⟩⟩⟩
lemma p1041:P 13763:=sm (p:=13763) (fuel:=59) (by decide +kernel)
lemma p1042:P 24239:=sm (p:=24239) (fuel:=78) (by decide +kernel)
lemma p1043:P 252202625893:=nm1 (N:=252202625893) (F:=252202625892) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,252202625892,126101312946,126101312945,true),(3,3,2,190442982730,188721631649,142507280840,true),(7,1,2,13865966032,194828033356,10711541495,true),(13763,1,2,171072691044,103225857635,70019593128,true),(24239,1,2,30827555672,102958342862,12584936557,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p1041,⟨p1042,trivial⟩⟩⟩⟩⟩
lemma p1044:P 4361079056015042764687:=nm1 (N:=4361079056015042764687) (F:=4361079056015042764686) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,4361079056015042764686,2180539528007521382343,2180539528007521382342,true),(3,2,2,3350689349018545561372,3244182606342194244229,2492559287671972967834,true),(199,1,2,1334668978048110093144,1420483546803797257463,434726199501447277584,true),(4827461,1,2,709389680666859817661,1088785810312470960337,177106034623901534037,true),(252202625893,1,2,3050947734665990877721,3764516630167686297869,2633601303118164717017,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p440,⟨p1040,⟨p1043,trivial⟩⟩⟩⟩⟩
lemma p1045:P 3872638201741357975042057:=nm1 (N:=3872638201741357975042057) (F:=3872638201741357975042056) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,3,5,3872638201741357975042056,1936319100870678987521028,1936319100870678987521027,true),(3,1,3,1999104534299951172535454,624511222480468934168867,322380545649870187207750,true),(37,1,2,3722025346786482328815336,2588155469753976367635431,2487498123505766758832112,true),(4361079056015042764687,1,2,7629208677810214872000,3246022101421662292898059,6394756931694350998420,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p38,⟨p1044,trivial⟩⟩⟩⟩
lemma p1046:P 691:=sm (p:=691) (fuel:=13) (by decide +kernel)
lemma p1047:P 67217:=sm (p:=67217) (fuel:=130) (by decide +kernel)
lemma p1048:P 1423:=sm (p:=1423) (fuel:=19) (by decide +kernel)
lemma p1049:P 481693:=sm (p:=481693) (fuel:=347) (by decide +kernel)
lemma p1050:P 56487863544991:=nm1 (N:=56487863544991) (F:=56487863544990) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,56487863544990,28243931772495,28243931772494,true),(3,1,2,4362983859581,17374959895136,1341999233569,true),(5,1,2,45977001075601,44735046062621,36411064817489,true),(41,1,2,47965749827242,31943065179725,27123933832364,true),(67,1,2,54406873885142,1005725330084,968674822573,true),(1423,1,2,46705893361128,36094535846056,29844066253321,true),(481693,1,2,36778952091614,15392606204868,10022045279213,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p55,⟨p6,⟨p1048,⟨p1049,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p1051:P 7776613615700459830101829:=nm1 (N:=7776613615700459830101829) (F:=7776613615700459830101828) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,7776613615700459830101828,3888306807850229915050914,3888306807850229915050913,true),(3,1,2,4698040668718046212555657,6210600059461111092583276,3751973943720606066995795,true),(13,1,2,3465079301547409550167228,2785791829544722808537653,1241284456705753203383870,true),(19,1,2,1303779262382901953990619,525203939867125127332292,88052465913709559566395,true),(691,1,2,7060172277328534574111989,6854782951606798532314696,6223267729841999581393043,true),(67217,1,2,6312761552471921872765383,4093677646979606220960392,3323093075614878660816867,true),(56487863544991,1,2,6105152540271042773479453,6821553629188345648129343,5355367712207360250769415,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p40,⟨p42,⟨p1046,⟨p1047,⟨p1050,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p1052:P 2471048859153696570684048227986490246651839006049443723556699716125711992774171191:=nm1 (N:=2471048859153696570684048227986490246651839006049443723556699716125711992774171191) (F:=2471048859153696570684048227986490246651839006049443723556699716125711992774171190) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,2471048859153696570684048227986490246651839006049443723556699716125711992774171190,1235524429576848285342024113993245123325919503024721861778349858062855996387085595,1235524429576848285342024113993245123325919503024721861778349858062855996387085594,true),(3,1,2,1152487528594119239980155731271016800956682889945686889421684817658082482337130906,1263203396571091300462646908233987897448998374051066852563904871531113834403737158,589153126306258647685691648075730570935808367996099896931623437589451386200592979,true),(5,1,2,1905173900303550576114854316793824114244463967067357622682885504517148912364707868,5064486925654112311564757347996283334334902673216974011340669455135806318641650,3904709643211730054258599590317110144833125764294747721775739011197055723215139,true),(41131,1,2,293799048260933608624243937299624497247574655146805150849172333885188697578410053,700914120772303212572969983406044075016560735627786108983696371451967643173284851,83336232237058840924165252661515299153982258557052590257995811016495941139715661,true),(50936294551,1,2,597529837013770915132085583703510388168823799948096608518832445287338299561957903,2136737652612591975809088119178484244541327672420839667208033978838598864629273006,516689298383223982644741250101540201468064348963072771705018474054829662639942421,true),(1305467350152061,1,2,1122689182409519872777935856069821140997195731912109681699615689669181626956028835,922469498352953704870673037171137161048354893171461791955585286710557881128184564,419112120372356197987585831508596315695175982848986918387227370371994768439564625,true),(3872638201741357975042057,1,2,2137660770199124886840568821396962650935416259631641063738606796875615506432155106,2247828011987052585849619873426040420711160673443811635656233589628659276858165685,1944556353703623355249750693400977713531725268038169675936094478736803095353402764,true),(7776613615700459830101829,1,2,1674673582353673800339701099300735708807602968934938824995125162664872838472144917,1061246787205613196629641615933934986845966745319903538885614025709300725023278053,719225745904366464873028956355197207342365653637263066186723995649467453776571317,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p1031,⟨p1034,⟨p1038,⟨p1045,⟨p1051,trivial⟩⟩⟩⟩⟩⟩⟩⟩
lemma p1053:P 2309:=sm (p:=2309) (fuel:=24) (by decide +kernel)
lemma p1054:P 5521:=sm (p:=5521) (fuel:=37) (by decide +kernel)
lemma p1055:P 12113:=sm (p:=12113) (fuel:=55) (by decide +kernel)
lemma p1056:P 133751747:=nm1 (N:=133751747) (F:=133751746) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,133751746,66875873,66875872,true),(5521,1,2,64675391,112705185,54498367,true),(12113,1,2,128248883,15281275,14652567,true)]) (by decide +kernel) ⟨p3,⟨p1054,⟨p1055,trivial⟩⟩⟩
lemma p1057:P 3863:=sm (p:=3863) (fuel:=31) (by decide +kernel)
lemma p1058:P 3539:=sm (p:=3539) (fuel:=30) (by decide +kernel)
lemma p1059:P 757374313:=nm1 (N:=757374313) (F:=757374312) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,757374312,378687156,378687155,true),(3,1,2,572037516,314237036,237340203,true),(37,1,2,1470405,653859389,1269435,true),(241,1,2,474475832,711873111,445970480,true),(3539,1,2,668980981,331340670,292669823,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p38,⟨p160,⟨p1058,trivial⟩⟩⟩⟩⟩
lemma p1060:P 5851473942239:=nm1 (N:=5851473942239) (F:=5851473942238) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,5851473942238,2925736971119,2925736971118,true),(3863,1,2,3988525737971,4442137054415,3027882914291,true),(757374313,1,2,1552783142716,312801760087,83007000436,true)]) (by decide +kernel) ⟨p3,⟨p1057,⟨p1059,trivial⟩⟩⟩
lemma p1061:P 4330090717256861:=nm1 (N:=4330090717256861) (F:=4330090717256860) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,4330090717256860,2165045358628430,2165045358628429,true),(5,1,2,1989230984121498,2751788629618873,1264163631024080,true),(37,1,2,2704077690695451,153805226335691,96049091902209,true),(5851473942239,1,2,663418031279298,4153268368815119,636326881936422,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p38,⟨p1060,trivial⟩⟩⟩⟩
lemma p1062:P 438863354375417376073:=nm1 (N:=438863354375417376073) (F:=438863354375417376072) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,3,5,438863354375417376072,219431677187708688036,219431677187708688035,true),(3,1,3,396791332564854153662,14024007270187740803,12679583467515632134,true),(41,1,2,19789233569414091833,252137201649898254391,11369374829870246607,true),(103,1,2,189710033743451331626,384564439587901576268,166237923680325457363,true),(4330090717256861,1,2,357364533085665576963,149967624405157816610,122117988524670652203,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p55,⟨p163,⟨p1061,trivial⟩⟩⟩⟩⟩
lemma p1063:P 79801:=sm (p:=79801) (fuel:=141) (by decide +kernel)
lemma p1064:P 289677631:=nm1 (N:=289677631) (F:=289677630) (R:=1) (t0:=0) (bases:=[3,7,2]) (ws:=[(2,1,3,289677630,144838815,144838814,true),(3,1,7,92085503,65864042,20937493,true),(5,1,2,226961652,283284689,221952798,true),(11,2,2,238043248,25160571,20675756,true),(79801,1,2,88938897,288623291,88615185,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p5,⟨p1063,trivial⟩⟩⟩⟩⟩
lemma p1065:P 1481:=sm (p:=1481) (fuel:=19) (by decide +kernel)
lemma p1066:P 296579137:=nm1 (N:=296579137) (F:=296579136) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,6,5,296579136,148289568,148289567,true),(3,1,3,249539254,213399385,179552492,true),(7,1,2,203340548,101373812,69503899,true),(149,1,2,168556266,75716491,43032322,true),(1481,1,2,140757574,13168661,6249896,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p809,⟨p1065,trivial⟩⟩⟩⟩⟩
lemma p1067:P 1073791:=nm1 (N:=1073791) (F:=1073790) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,1073790,536895,536894,true),(3,3,3,23424,708052,15445,true),(5,1,2,141171,827261,108759,true),(41,1,2,157372,288046,42215,true),(97,1,2,940854,1025044,898141,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p55,⟨p303,trivial⟩⟩⟩⟩⟩
lemma p1068:P 23548236631:=nm1 (N:=23548236631) (F:=23548236630) (R:=1) (t0:=0) (bases:=[3,5,2]) (ws:=[(2,1,3,23548236630,11774118315,11774118314,true),(3,1,5,2654719804,22663330029,2554959506,true),(5,1,2,10770631377,7373550995,3372558249,true),(17,1,2,23446285738,16750067231,16677548666,true),(43,1,2,16043818057,22014454872,14998826201,true),(1073791,1,2,4282754718,18256626083,3320361210,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p21,⟨p85,⟨p1067,trivial⟩⟩⟩⟩⟩⟩
lemma p1069:P 6719:=sm (p:=6719) (fuel:=41) (by decide +kernel)
lemma p1070:P 11317:=sm (p:=11317) (fuel:=53) (by decide +kernel)
lemma p1071:P 68354681:=nm1 (N:=68354681) (F:=68354680) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,68354680,34177340,34177339,true),(5,1,2,47630009,13628740,9496599,true),(151,1,2,29287247,6544338,2803987,true),(11317,1,2,25240902,65478774,24178933,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p87,⟨p1070,trivial⟩⟩⟩⟩
lemma p1072:P 1750563380411:=nm1 (N:=1750563380411) (F:=1750563380410) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,1750563380410,875281690205,875281690204,true),(5,1,3,1430365830141,1746780243378,1427274671029,true),(13,1,2,279507879554,1456105240599,232492517986,true),(197,1,2,950202787363,1597717068940,867238072789,true),(68354681,1,2,481860072110,739778096978,203631317291,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p40,⟨p891,⟨p1071,trivial⟩⟩⟩⟩⟩
lemma p1073:P 242980126321892012923:=nm1 (N:=242980126321892012923) (F:=242980126321892012922) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,242980126321892012922,121490063160946006461,121490063160946006460,true),(3,1,2,202374894666861073356,94528452658974317496,78731482856084515973,true),(11,1,2,106845802405636332028,80589832037924688707,35437817076530659856,true),(313,1,2,76519778238148360276,122978549561907890873,38728646177670873038,true),(6719,1,2,131144033171850010797,93226963061601588151,50317530578878303465,true),(1750563380411,1,2,21954442864303600145,163266876301035338105,14751960835825171453,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p434,⟨p1069,⟨p1072,trivial⟩⟩⟩⟩⟩⟩
lemma p1074:P 214324190127996590009800656952686783177425640946397:=nm1 (N:=214324190127996590009800656952686783177425640946397) (F:=214324190127996590009800656952686783177425640946396) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,214324190127996590009800656952686783177425640946396,107162095063998295004900328476343391588712820473198,107162095063998295004900328476343391588712820473197,true),(109,1,2,4412477457195443595163976556421150097901338620988,58615010461184347284979690740905764266061398204852,1206757912668607946225824378327913701435326069559,true),(289677631,1,2,208575934965738843478012893160260810346400727438337,186398481320816085283140129125661843293319470384434,181399204142400084872634328344079531555143993285259,true),(296579137,1,2,168247113636441001983568382476292600145794038684388,70621416352055339439006298735865776580015156477115,55438676591077777562740793919096818594260189180432,true),(23548236631,1,2,25836440713388675288449260295500399105554431979523,37913760497756414644194997972514194691907215530556,4570443610387142586687086132935911034378818004323,true),(242980126321892012923,1,2,144088979739084057899424058198034830976791978072885,5520286469395079035569996429545886241797756507665,3711258373436890133503567605955788446154164021647,true)]) (by decide +kernel) ⟨p3,⟨p403,⟨p1064,⟨p1066,⟨p1068,⟨p1073,trivial⟩⟩⟩⟩⟩⟩
private theorem p1075 : Nat.Prime 290485130061293551369598018573013769780412620975852907456810546859991121111785643629 := by
  have hjac : jacobiSym (2 : ℤ) 290485130061293551369598018573013769780412620975852907456810546859991121111785643629 = -1 := by
    rw [jacobiSym.mod_right (2 : ℤ) (⟨145242565030646775684799009286506884890206310487926453728405273429995560555892821814, by decide +kernel⟩ : Odd 290485130061293551369598018573013769780412620975852907456810546859991121111785643629)]
    norm_num
  have h1N : 1 < 290485130061293551369598018573013769780412620975852907456810546859991121111785643629 := by decide +kernel
  have hlt_N1 : 290485130061293551369598018573013769780412620975852907456810546859991121111785643629 + 1 < 2 ^ 1024 := by decide +kernel
  have hpow_np1 : qPowMod 2 290485130061293551369598018573013769780412620975852907456810546859991121111785643629 (3, 2) (290485130061293551369598018573013769780412620975852907456810546859991121111785643629 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (3 ^ 2) % 290485130061293551369598018573013769780412620975852907456810546859991121111785643629 = (2 * 2 ^ 2 + 1) % 290485130061293551369598018573013769780412620975852907456810546859991121111785643629 := by decide +kernel
  have hcop_D : Nat.Coprime 2 290485130061293551369598018573013769780412620975852907456810546859991121111785643629 := by decide +kernel
  refine prime_of_np1_bls (F := 290485130061293551369598018573013769780412620975852907456810546859991121111785643630) (R := 1) (D := 2) (by decide +kernel) ⟨145242565030646775684799009286506884890206310487926453728405273429995560555892821814, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 2) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p3 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 5) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p14 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 2309) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p1053 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 133751747) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p1056 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 438863354375417376073) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p1062 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 2) (α := (3, 2)) (q := 214324190127996590009800656952686783177425640946397) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p1074 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl0 : legendreSym p 2 = 1 → 2 ∣ p - 1 := h0.1
    have hr0 : legendreSym p 2 = -1 → 2 ∣ p + 1 := h0.2
    have hl1 : legendreSym p 2 = 1 → 10 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl0 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 2 = -1 → 10 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr0 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 2 = 1 → 23090 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 2 = -1 → 23090 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 2 = 1 → 3088327838230 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 2 = -1 → 3088327838230 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 2 = 1 → 1355353914496599156901507016670790 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 2 = -1 → 1355353914496599156901507016670790 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 2 = 1 → 290485130061293551369598018573013769780412620975852907456810546859991121111785643630 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 2 = -1 → 290485130061293551369598018573013769780412620975852907456810546859991121111785643630 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    exact ⟨hl5, hr5⟩
  · exact Or.inl (by decide +kernel)
lemma p1076:P 1161940520245174205478392074292055079121650483903411629827242187439964484447142574517:=nm1 (N:=1161940520245174205478392074292055079121650483903411629827242187439964484447142574517) (F:=1161940520245174205478392074292055079121650483903411629827242187439964484447142574516) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1161940520245174205478392074292055079121650483903411629827242187439964484447142574516,580970260122587102739196037146027539560825241951705814913621093719982242223571287258,580970260122587102739196037146027539560825241951705814913621093719982242223571287257,true),(290485130061293551369598018573013769780412620975852907456810546859991121111785643629,1,2,16,542238909447747962556582968002959036923436892488258760586046354138650092741999868108,7,true)]) (by decide +kernel) ⟨p3,⟨p1075,trivial⟩⟩
lemma p1077:P 465259:=sm (p:=465259) (fuel:=341) (by decide +kernel)
lemma p1078:P 787:=sm (p:=787) (fuel:=14) (by decide +kernel)
lemma p1079:P 595373:=sm (p:=595373) (fuel:=386) (by decide +kernel)
lemma p1080:P 119074601:=nm1 (N:=119074601) (F:=119074600) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,119074600,59537300,59537299,true),(5,2,2,107472154,59883950,54048949,true),(595373,1,2,53949383,85803057,38874973,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p1079,trivial⟩⟩⟩
lemma p1081:P 421047789137:=nm1 (N:=421047789137) (F:=421047789136) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,421047789136,210523894568,210523894567,true),(13,1,2,221976078187,313275558890,165158639347,true),(17,1,2,13390333367,115032884391,3658322665,true),(119074601,1,2,139860004675,417703296605,138749060137,true)]) (by decide +kernel) ⟨p3,⟨p40,⟨p21,⟨p1080,trivial⟩⟩⟩⟩
lemma p1082:P 2526286734823:=nm1 (N:=2526286734823) (F:=2526286734822) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,2526286734822,1263143367411,1263143367410,true),(3,1,3,1220049093458,435412547121,210278855552,true),(421047789137,1,2,64,441097683858,11,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1081,trivial⟩⟩⟩
lemma p1083:P 55669254488559629:=nm1 (N:=55669254488559629) (F:=55669254488559628) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,55669254488559628,27834627244279814,27834627244279813,true),(7,1,2,24331580040408275,16364695116285805,7152581666790861,true),(787,1,2,26856953887150609,34151601163841602,16476024082883035,true),(2526286734823,1,2,31867125393124297,41910776245636848,23991267248196283,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p1078,⟨p1082,trivial⟩⟩⟩⟩
lemma p1084:P 52153:=sm (p:=52153) (fuel:=114) (by decide +kernel)
lemma p1085:P 32858476121:=nm1 (N:=32858476121) (F:=32858476120) (R:=1) (t0:=0) (bases:=[3,5,2]) (ws:=[(2,3,3,32858476120,16429238060,16429238059,true),(5,1,5,1928998529,10876204760,638501399,true),(19,1,2,1278775870,2001240624,77883655,true),(829,1,2,31686758215,7518733532,7250619007,true),(52153,1,2,19747795558,27391028777,16461884428,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p42,⟨p337,⟨p1084,trivial⟩⟩⟩⟩⟩
lemma p1086:P 3154413707617:=nm1 (N:=3154413707617) (F:=3154413707616) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,5,5,3154413707616,1577206853808,1577206853807,true),(3,1,5,1715182613839,2582686169670,1404311173427,true),(32858476121,1,2,1121040395234,2418973498974,859673859773,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1085,trivial⟩⟩⟩
lemma p1087:P 2138692493764327:=nm1 (N:=2138692493764327) (F:=2138692493764326) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,2138692493764326,1069346246882163,1069346246882162,true),(3,1,2,630782385286869,1215534200747261,358507623129861,true),(113,1,2,472201895596141,163079503941757,36006322142477,true),(3154413707617,1,2,1629815412769078,173644512691187,132327814284674,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p210,⟨p1086,trivial⟩⟩⟩⟩
lemma p1088:P 317711:=sm (p:=317711) (fuel:=282) (by decide +kernel)
lemma p1089:P 2541689:=nm1 (N:=2541689) (F:=2541688) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,2541688,1270844,1270843,true),(317711,1,2,256,757523,76,true)]) (by decide +kernel) ⟨p3,⟨p1088,trivial⟩⟩
lemma p1090:P 467:=sm (p:=467) (fuel:=11) (by decide +kernel)
lemma p1091:P 8419:=sm (p:=8419) (fuel:=46) (by decide +kernel)
lemma p1092:P 50891:=sm (p:=50891) (fuel:=113) (by decide +kernel)
lemma p1093:P 96737:=sm (p:=96737) (fuel:=156) (by decide +kernel)
lemma p1094:P 605849:=sm (p:=605849) (fuel:=389) (by decide +kernel)
lemma p1095:P 557381081:=nm1 (N:=557381081) (F:=557381080) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,557381080,278690540,278690539,true),(5,1,2,320424631,223781146,128646259,true),(23,1,2,258274152,57326203,26563292,true),(605849,1,2,500851650,246062615,221107014,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p44,⟨p1094,trivial⟩⟩⟩⟩
lemma p1096:P 215677494530789:=nm1 (N:=215677494530789) (F:=215677494530788) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,215677494530788,107838747265394,107838747265393,true),(96737,1,2,30147706550697,165361705614356,23114494103475,true),(557381081,1,2,64634562759946,195843600750527,58690711014526,true)]) (by decide +kernel) ⟨p3,⟨p1093,⟨p1095,trivial⟩⟩⟩
lemma p1097:P 1678871517375936025155962329609:=nm1 (N:=1678871517375936025155962329609) (F:=1678871517375936025155962329608) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,3,11,1678871517375936025155962329608,839435758687968012577981164804,839435758687968012577981164803,true),(3,1,2,65922637138812292740582706799,537649626745707910805126540936,21111372064476239483558494903,true),(467,1,2,1086322902805911616048785443871,1476875664981297019433322082136,955620393139733917820722039191,true),(1621,1,2,524755480242545422780958780816,283642662051204747272570382232,88656600461359039863881886831,true),(8419,1,2,922297679291513290980803309210,99665094968795316351940786556,54751590484875146184210705667,true),(50891,1,2,1471701838169809388500403783246,945438489419460616556373983520,828773106431552145225688446311,true),(215677494530789,1,2,1307651198499641163545776939077,1013190149394870945654935181849,789160635255187047080299331147,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1090,⟨p255,⟨p1091,⟨p1092,⟨p1096,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p1098:P 8534338536255450919685265475163139203:=nm1 (N:=8534338536255450919685265475163139203) (F:=8534338536255450919685265475163139202) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,8534338536255450919685265475163139202,4267169268127725459842632737581569601,4267169268127725459842632737581569600,true),(2541689,1,2,7806312162499538079911000432089260992,8388893574358391528921775492926442730,7673274461896503083528912959937159943,true),(1678871517375936025155962329609,1,2,2584392625696685209534378367693098810,8247269578038273745899173091880121695,2497461588741544680501808734146405218,true)]) (by decide +kernel) ⟨p3,⟨p1089,⟨p1097,trivial⟩⟩⟩
lemma p1099:P 94387539849232548753424882970661703356661670242965553423099571:=nm1 (N:=94387539849232548753424882970661703356661670242965553423099571) (F:=94387539849232548753424882970661703356661670242965553423099570) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,94387539849232548753424882970661703356661670242965553423099570,47193769924616274376712441485330851678330835121482776711549785,47193769924616274376712441485330851678330835121482776711549784,true),(5,1,2,19037245224848169888890291838155754946143247699294008604226280,53843747643690060692532439080306044837182278620385485434690165,10859872281395232589395348579460636002710006191548816081705254,true),(19,1,2,58914133964292841417168810651342402928686188003997226270092699,66154702397009249134317313062703391851589614507874112130159204,41291965079403616041193670557353372741840392879419823580063421,true),(31,1,2,54993737252543527557310214014498209841221880797016932337097984,62682766571638603878201175001046414456303513649577589582461865,36521341700498197453471141010131209448584525498813652194143314,true),(37,1,2,64127608919430411234142941211538027666969817745832693795017115,89431867005774625177686195839503449326524637882552611840304626,60760687283952533523914749290905856830701842894663761693685153,true),(61,1,2,32165025384508657071025512789106593195037581532133698957829544,40278896111528481047086314478307078382442858642655343118474186,13726088400616733914083245011225862826622509174039480185380007,true),(389,1,2,4011746972991736113257170171894294698217692663027180389141083,88920898223178456304615406178623121139196203306215147932309843,3779398688135666272706446176622170850999138415004626801161375,true),(2138692493764327,1,2,65253102812698850516140165821981834969719002575827859793665331,21858960782595197302192104692992260374908807542649822543271198,15111793543976282591455646895391114567580543439353040499505209,true),(8534338536255450919685265475163139203,1,2,5763485980039377391309324640944528224400311334763789438092239,55753789751954719910401318759987030126584481717251891994120029,3404434378549669148964120599556580471874231716599890724454231,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p42,⟨p84,⟨p38,⟨p41,⟨p67,⟨p1087,⟨p1098,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma p1100:P 14668175762299962304437879108165470665832521503957922023679618458486244481155824583087:=nm1 (N:=14668175762299962304437879108165470665832521503957922023679618458486244481155824583087) (F:=14668175762299962304437879108165470665832521503957922023679618458486244481155824583086) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,14668175762299962304437879108165470665832521503957922023679618458486244481155824583086,7334087881149981152218939554082735332916260751978961011839809229243122240577912291543,7334087881149981152218939554082735332916260751978961011839809229243122240577912291542,true),(3,1,2,10140336191867104659388481453124976613158520321942558937015527186772403022268189785924,1509279856810952548349799218346831350891333727338454362221363757237947152962544932387,1043388448822101478977666599972786051017667086712809796868047292123099042379851328600,true),(465259,1,2,9256109924662998266065608202924035832405869864000213945407938732967439036936839107416,10526470277842149227412071103184404491353517623528907791227379223694584522903653811009,6642555119964499248014814347478767940926177978959538455930435005928293988563902727882,true),(55669254488559629,1,2,10795452451355504460803563898128136183826172658306569221289409804543876921173361554227,1505889484453181837850201068223732398148799238632740928701802601131027846806798274398,1108301304119465192032496553660160044240780838656097103102683171481407240209322645781,true),(94387539849232548753424882970661703356661670242965553423099571,1,2,4985013802753262569211621066162196329324203880378631092513446016062220719192673668258,3568119765197499855770770602314003159675558817491402944645304704430371736158689683296,1212633838565161492223083079541993100033892109064816291666899021550652821902383543633,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1077,⟨p1083,⟨p1099,trivial⟩⟩⟩⟩⟩
lemma p1101:P 4523951:=nm1 (N:=4523951) (F:=4523950) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,4523950,2261975,2261974,true),(5,2,2,221404,3123895,152884,true),(173,1,2,1477660,702109,229330,true),(523,1,2,2688614,3123187,1856130,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p294,⟨p107,trivial⟩⟩⟩⟩
lemma p1102:P 5383501691:=nm1 (N:=5383501691) (F:=5383501690) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,5383501690,2691750845,2691750844,true),(5,1,2,1659731699,4886873894,1506621521,true),(7,1,2,4919620436,1780648769,1627215254,true),(17,1,2,1444772666,3704038698,994054459,true),(4523951,1,2,4959771132,3419734430,3150570219,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p21,⟨p1101,trivial⟩⟩⟩⟩⟩
lemma p1103:P 383:=sm (p:=383) (fuel:=10) (by decide +kernel)
lemma p1104:P 91369:=sm (p:=91369) (fuel:=151) (by decide +kernel)
lemma p1105:P 134238238373:=nm1 (N:=134238238373) (F:=134238238372) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,134238238372,67119119186,67119119185,true),(7,1,2,78979763193,98890226255,58182577083,true),(137,1,2,65452506006,30333800217,14790295708,true),(383,1,2,131592507493,112764136778,110541643675,true),(91369,1,2,6622765133,121851806735,6011669303,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p293,⟨p1103,⟨p1104,trivial⟩⟩⟩⟩⟩
lemma p1106:P 6781:=sm (p:=6781) (fuel:=41) (by decide +kernel)
lemma p1107:P 32203:=sm (p:=32203) (fuel:=90) (by decide +kernel)
lemma p1108:P 630212711:=nm1 (N:=630212711) (F:=630212710) (R:=1) (t0:=0) (bases:=[7,3,2]) (ws:=[(2,1,7,630212710,315106355,315106354,true),(5,1,3,548723927,545295104,474786473,true),(19,1,2,394826373,133050631,83355821,true),(103,1,2,496444139,561503208,442318873,true),(32203,1,2,377456576,153816238,92125959,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p42,⟨p163,⟨p1107,trivial⟩⟩⟩⟩⟩
lemma p1109:P 22961:=sm (p:=22961) (fuel:=76) (by decide +kernel)
lemma p1110:P 51886119751:=nm1 (N:=51886119751) (F:=51886119750) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,51886119750,25943059875,25943059874,true),(3,1,2,10314497649,31152580617,6192855065,true),(5,3,2,39390441151,4496817088,3413853449,true),(23,1,2,25021167143,714132716,344377921,true),(131,1,2,9534513199,3999274979,734900591,true),(22961,1,2,6474993839,45159587081,5635573627,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p44,⟨p201,⟨p1109,trivial⟩⟩⟩⟩⟩⟩
lemma p1111:P 2660806804210672739886493:=nm1 (N:=2660806804210672739886493) (F:=2660806804210672739886492) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,2660806804210672739886492,1330403402105336369943246,1330403402105336369943245,true),(3,1,2,2558208172821082031636622,921135145200087816045454,885616893716054780905081,true),(6781,1,2,2633709379789292260399612,723298027808711408122434,715932023778781733664761,true),(630212711,1,2,1184996518245408944695192,334604176752218402016735,149016750789380665570088,true),(51886119751,1,2,1393022519539206437904720,1614239879095285150903198,845109272856450727509877,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1106,⟨p1108,⟨p1110,trivial⟩⟩⟩⟩⟩
lemma p1112:P 95789044951584218635913749:=nm1 (N:=95789044951584218635913749) (F:=95789044951584218635913748) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,95789044951584218635913748,47894522475792109317956874,47894522475792109317956873,true),(3,2,2,7577938458918470371710136,93263065465278061845343703,7378106451976616321690096,true),(2660806804210672739886493,1,2,68719476736,55579919521870747077108455,39873275576,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1111,trivial⟩⟩⟩
lemma p1113:P 1213:=sm (p:=1213) (fuel:=17) (by decide +kernel)
lemma p1114:P 47161:=sm (p:=47161) (fuel:=109) (by decide +kernel)
lemma p1115:P 201823:=sm (p:=201823) (fuel:=225) (by decide +kernel)
lemma p1116:P 3229169:=nm1 (N:=3229169) (F:=3229168) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,4,3,3229168,1614584,1614583,true),(201823,1,2,65536,167088,3391,true)]) (by decide +kernel) ⟨p3,⟨p1115,trivial⟩⟩
lemma p1117:P 6458339:=nm1 (N:=6458339) (F:=6458338) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,6458338,3229169,3229168,true),(3229169,1,2,4,2152780,1,true)]) (by decide +kernel) ⟨p3,⟨p1116,trivial⟩⟩
lemma p1118:P 12916679:=nm1 (N:=12916679) (F:=12916678) (R:=1) (t0:=0) (bases:=[17,2]) (ws:=[(2,1,17,12916678,6458339,6458338,true),(6458339,1,2,4,4305560,1,true)]) (by decide +kernel) ⟨p3,⟨p1117,trivial⟩⟩
lemma p1119:P 1218326996639:=nm1 (N:=1218326996639) (F:=1218326996638) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,1218326996638,609163498319,609163498318,true),(47161,1,2,300898529084,720270771510,177890185711,true),(12916679,1,2,1165778479345,209817451115,200767667281,true)]) (by decide +kernel) ⟨p3,⟨p1114,⟨p1118,trivial⟩⟩⟩
lemma p1120:P 632851:=sm (p:=632851) (fuel:=398) (by decide +kernel)
lemma p1121:P 1031:=sm (p:=1031) (fuel:=16) (by decide +kernel)
lemma p1122:P 1336177:=nm1 (N:=1336177) (F:=1336176) (R:=1) (t0:=0) (bases:=[5,3,2]) (ws:=[(2,4,5,1336176,668088,668087,true),(3,4,3,774921,632477,366807,true),(1031,1,2,801318,1161087,696314,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1121,trivial⟩⟩⟩
lemma p1123:P 8017063:=nm1 (N:=8017063) (F:=8017062) (R:=1) (t0:=0) (bases:=[3,5,2]) (ws:=[(2,1,3,8017062,4008531,4008530,true),(3,1,5,4788696,3748476,2239013,true),(1336177,1,2,64,4072159,32,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1122,trivial⟩⟩⟩
lemma p1124:P 1453:=sm (p:=1453) (fuel:=19) (by decide +kernel)
lemma p1125:P 643132673:=nm1 (N:=643132673) (F:=643132672) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,8,3,643132672,321566336,321566335,true),(7,1,2,602658083,33255801,31162897,true),(13,1,2,454284000,599071775,423161088,true),(19,1,2,537570784,131064004,109551547,true),(1453,1,2,178992016,491737044,136856683,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p40,⟨p42,⟨p1124,trivial⟩⟩⟩⟩⟩
lemma p1126:P 30420607425116454101:=nm1 (N:=30420607425116454101) (F:=30420607425116454100) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,30420607425116454100,15210303712558227050,15210303712558227049,true),(5,2,3,22708635939609002436,3787437117116109618,2827278542957060929,true),(59,1,2,17575719848881003723,26709419182169441175,15431554745502962449,true),(8017063,1,2,11172498131155715509,26318715103988596675,9666006704092189999,true),(643132673,1,2,17150943124608717133,22303616440658812648,12574635729692792035,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p114,⟨p1123,⟨p1125,trivial⟩⟩⟩⟩⟩
lemma p1127:P 115510270977554238565631707:=nm1 (N:=115510270977554238565631707) (F:=115510270977554238565631706) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,115510270977554238565631706,57755135488777119282815853,57755135488777119282815852,true),(3,1,2,58256049259831586889113884,96091587890943709602593745,48462498012129422154528062,true),(632851,1,2,81927903082704197888381061,76151131109949751433307006,54011668714954333521487637,true),(30420607425116454101,1,2,74530280088252973184151116,76004425057849602150954334,49040064052909243985447787,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1120,⟨p1126,trivial⟩⟩⟩⟩
lemma p1128:P 341409236970044743181525558906994620307299:=nm1 (N:=341409236970044743181525558906994620307299) (F:=341409236970044743181525558906994620307298) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,341409236970044743181525558906994620307298,170704618485022371590762779453497310153649,170704618485022371590762779453497310153648,true),(1213,1,2,183171474335946664739224326183870686519599,292130444507769483726765678129099215585508,156732620047999917392373033720446455028317,true),(1218326996639,1,2,333298181331485568587839024876458056744287,18309372711594224809037996396017652776278,17874386411607596305835355892585181221393,true),(115510270977554238565631707,1,2,284596980018775567448363326069437348817987,288117338188461895944892787624716824753992,240173127907136679710120722016513858799589,true)]) (by decide +kernel) ⟨p3,⟨p1113,⟨p1119,⟨p1127,trivial⟩⟩⟩⟩
lemma p1129:P 2127035398835788688074353669438322349718334770914534085879345721825094454547640599851623371:=nm1 (N:=2127035398835788688074353669438322349718334770914534085879345721825094454547640599851623371) (F:=2127035398835788688074353669438322349718334770914534085879345721825094454547640599851623370) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,2127035398835788688074353669438322349718334770914534085879345721825094454547640599851623370,1063517699417894344037176834719161174859167385457267042939672860912547227273820299925811685,1063517699417894344037176834719161174859167385457267042939672860912547227273820299925811684,true),(3,2,2,1871660885851646720937866502850212055447761742994526475011381702747928771160530974662762122,1503148436885239781095064835154918331235747523249691927542218487575784864160796941630702663,1322678567778901714624777494699176965213057611728756938005385024774979664770243639628365882,true),(5,1,2,947063479300109028691012219446945212720314121305089253255149964354073031505336478382695858,215319613013749040969269404141499963994297679210166341069081517327948331789533408684790548,95871155681738294259237572988570284133753946520237694834352823651571102141900063401116185,true),(5383501691,1,2,1526434720991583756218649370769382825551606231636931144555760373613933079314093892623169671,1444556338320444606755911906300636386256590244449158647926779557533892799182016478477549718,1036663965464649835573896858085967395645424073328519535048073921242374952497244207149484329,true),(134238238373,1,2,1544509962895679776228130931463643738939046878603366418773173585160719804952868341620357638,183695371486213871674910924790884504444815121627992997192406588455114288955254183940963664,133387216570806111684560335878019597985870265390085944358587289006038862830005826241174477,true),(95789044951584218635913749,1,2,1266451315307063045813266254641340588126216162089772496407332658303222606159745047857381348,1623617402887069346846069467361641286081304023765825254678312150853781852673878417347438043,966712823193833388913584834002119590705518790543160125398676766183199219414366280834661520,true),(341409236970044743181525558906994620307299,1,2,1571161923562404903526759639490829957867585000796449804056093206164098771524793974627056845,156648115888168076798432466171144018471837693858744027449475296023002610191712978914725684,115710135908406473217413968232271349506660365894114736952014767127258949115462262052417645,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p1102,⟨p1105,⟨p1112,⟨p1128,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p1130:P 1187:=sm (p:=1187) (fuel:=17) (by decide +kernel)
lemma p1131:P 10211:=sm (p:=10211) (fuel:=51) (by decide +kernel)
lemma p1132:P 26953:=sm (p:=26953) (fuel:=82) (by decide +kernel)
lemma p1133:P 307:=sm (p:=307) (fuel:=9) (by decide +kernel)
lemma p1134:P 2647:=sm (p:=2647) (fuel:=26) (by decide +kernel)
lemma p1135:P 4723:=sm (p:=4723) (fuel:=34) (by decide +kernel)
lemma p1136:P 50662217324401:=nm1 (N:=50662217324401) (F:=50662217324400) (R:=1) (t0:=0) (bases:=[13,5,2]) (ws:=[(2,4,13,50662217324400,25331108662200,25331108662199,true),(3,1,5,16752114584783,11303367579872,3737604054703,true),(5,2,2,37838998628765,17971133102733,13422422403611,true),(11,1,2,37729829140135,9789461649588,7290535924391,true),(307,1,2,21795587733364,14890836334247,6406244078660,true),(2647,1,2,30176099833703,20905488560372,12452003547943,true),(4723,1,2,1913120343920,25278309140181,954566342138,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p5,⟨p1133,⟨p1134,⟨p1135,trivial⟩⟩⟩⟩⟩⟩⟩
lemma p1137:P 622333:=sm (p:=622333) (fuel:=394) (by decide +kernel)
lemma p1138:P 47734301:=nm1 (N:=47734301) (F:=47734300) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,47734300,23867150,23867149,true),(5,2,2,19236462,15701623,6327602,true),(17,1,2,21004881,27231271,11982779,true),(43,1,2,22991802,29070225,14002024,true),(653,1,2,20488716,45731930,19629249,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p21,⟨p85,⟨p119,trivial⟩⟩⟩⟩⟩
lemma p1139:P 859217419:=nm1 (N:=859217419) (F:=859217418) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,859217418,429608709,429608708,true),(3,2,2,24090682,851187191,23865530,true),(47734301,1,2,262144,180560111,55088,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1138,trivial⟩⟩⟩
lemma p1140:P 15465913543:=nm1 (N:=15465913543) (F:=15465913542) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,15465913542,7732956771,7732956770,true),(3,2,2,9714747727,12227664300,7680676193,true),(859217419,1,2,262144,1641737434,27827,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1139,trivial⟩⟩⟩
lemma p1141:P 12527:=sm (p:=12527) (fuel:=56) (by decide +kernel)
lemma p1142:P 86331073:=nm1 (N:=86331073) (F:=86331072) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,6,5,86331072,43165536,43165535,true),(3,1,5,30188798,18714091,6544062,true),(211,1,2,57676739,83521375,55799613,true),(2131,1,2,11118943,1597238,205715,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p595,⟨p184,trivial⟩⟩⟩⟩
lemma p1143:P 2111028174071393:=nm1 (N:=2111028174071393) (F:=2111028174071392) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,5,3,2111028174071392,1055514087035696,1055514087035695,true),(61,1,2,586737941545282,43263740068421,12024698724100,true),(12527,1,2,2008215325633813,1352768545279293,1286885015573155,true),(86331073,1,2,121261799299299,585974721417694,33659592958427,true)]) (by decide +kernel) ⟨p3,⟨p41,⟨p1141,⟨p1142,trivial⟩⟩⟩⟩
lemma p1144:P 975289785086032680260877157721617:=nm1 (N:=975289785086032680260877157721617) (F:=975289785086032680260877157721616) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,4,5,975289785086032680260877157721616,487644892543016340130438578860808,487644892543016340130438578860807,true),(3,1,2,574078357183848603484516521421607,133737142634061358925453545433336,78720807201986045655657935312095,true),(622333,1,2,520504241528713911409024583941651,176492789531776915080846309791117,94192769118791524373270523268697,true),(15465913543,1,2,954675329902687640084429180377102,343072262673109605165146507199001,335820830440688822353107110423300,true),(2111028174071393,1,2,303398812403830843062430003788738,679293999209082378061455261171580,211318723711336815971716247892427,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1137,⟨p1140,⟨p1143,trivial⟩⟩⟩⟩⟩
lemma p1145:P 11969:=sm (p:=11969) (fuel:=55) (by decide +kernel)
lemma p1146:P 39683681:=nm1 (N:=39683681) (F:=39683680) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,5,3,39683680,19841840,19841839,true),(5,1,2,5866065,31502079,4656655,true),(197,1,2,8554034,35961650,7751729,true),(1259,1,2,22319018,19497044,10965587,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p891,⟨p638,trivial⟩⟩⟩⟩
lemma p1147:P 45817:=sm (p:=45817) (fuel:=107) (by decide +kernel)
lemma p1148:P 1282877:=nm1 (N:=1282877) (F:=1282876) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1282876,641438,641437,true),(7,1,2,918458,1049666,751493,true),(45817,1,2,314163,991712,242859,true)]) (by decide +kernel) ⟨p3,⟨p7,⟨p1147,trivial⟩⟩⟩
lemma p1149:P 141116471:=nm1 (N:=141116471) (F:=141116470) (R:=1) (t0:=0) (bases:=[11,2]) (ws:=[(2,1,11,141116470,70558235,70558234,true),(5,1,2,129836621,7594043,6987029,true),(11,1,2,120440716,132344207,112953724,true),(1282877,1,2,137710678,31984951,31213006,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p5,⟨p1148,trivial⟩⟩⟩⟩
lemma p1150:P 367:=sm (p:=367) (fuel:=10) (by decide +kernel)
lemma p1151:P 2819:=sm (p:=2819) (fuel:=27) (by decide +kernel)
lemma p1152:P 229675207:=nm1 (N:=229675207) (F:=229675206) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,229675206,114837603,114837602,true),(3,1,2,217334286,80672042,76337367,true),(37,1,2,218634490,148083424,140964905,true),(367,1,2,222301067,198081205,191721447,true),(2819,1,2,83686027,110001060,40080737,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p38,⟨p1150,⟨p1151,trivial⟩⟩⟩⟩⟩
lemma p1153:P 23622091832566300998497531263:=nm1 (N:=23622091832566300998497531263) (F:=23622091832566300998497531262) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,23622091832566300998497531262,11811045916283150499248765631,11811045916283150499248765630,true),(3,1,2,12845596900139155525040802515,3592164977475715157818909582,1953404619138569398892664069,true),(3061,1,2,3770492651469851320614953386,1259886794726264158969164171,201099628892738999397094718,true),(39683681,1,2,12344970403076585408720580971,22498326749789211114298121061,11757687668540414595475449263,true),(141116471,1,2,15757307875785252045659325228,665938797674627651631234990,444219874165537433662413383,true),(229675207,1,2,320530384864245825098521318,5490565382723069244826658735,74501997863723316524082038,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p973,⟨p1146,⟨p1149,⟨p1152,trivial⟩⟩⟩⟩⟩⟩
lemma p1154:P 1454377611388664275412831199477140969:=nm1 (N:=1454377611388664275412831199477140969) (F:=1454377611388664275412831199477140968) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,1454377611388664275412831199477140968,727188805694332137706415599738570484,727188805694332137706415599738570483,true),(643,1,2,923275195492859962715352397997896839,401636090331009350036371657598176417,254968611255838034322277083335633405,true),(11969,1,2,1061548133729199211601720607632897012,491572340346840674097567130295049662,358797946559307635782752507470411249,true),(23622091832566300998497531263,1,2,1423391304855171211868947743409121519,1318327205814228082392886668339437969,1290239527214858889375897085980120389,true)]) (by decide +kernel) ⟨p3,⟨p427,⟨p1145,⟨p1153,trivial⟩⟩⟩⟩
lemma p1155:P 985985314242283065629970821191985258893639901382111980903412066112445313450248885666566642375387:=nm1 (N:=985985314242283065629970821191985258893639901382111980903412066112445313450248885666566642375387) (F:=985985314242283065629970821191985258893639901382111980903412066112445313450248885666566642375386) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,1,2,985985314242283065629970821191985258893639901382111980903412066112445313450248885666566642375386,492992657121141532814985410595992629446819950691055990451706033056222656725124442833283321187693,492992657121141532814985410595992629446819950691055990451706033056222656725124442833283321187692,true),(3,1,2,878383956074933015283378069223384271741362050081877354386993248703752587161355513711383503353175,35867119389116683448864250656200329050759283766744875505472939136230908762964457318394379674070,31952912246198626061842225805018560924944241939985512748926311596953447973778116394322726161817,true),(7,1,3,880185553949047661184745948066674756504243420386458590131371558028533072411439627321365651577792,243643116340455854715990488120980670108173257600777543461645176214936055593518811683611361365551,217499336170944222138763384603076050174501031477431661372977016829602035746589593217663477142320,true),(1187,1,2,367879454892648415560301727483601756007599144402412608096846762550489918995686871338732215041018,862189488558924320738669961866131977899802284802413011006312286064839969036183657146075994361215,321690185932412703648802225305147162522753492409503982435947818027444006858074374409002368176242,true),(10211,1,2,127690878853723361149331670467974235774926683216702760805318752122407204841767527021713824540861,768662001410841316864020425305560760859299076363435023489450218807623365192442027907089347070812,99546235713500603661818977448192134729161736889882862883678162083756277215078974541095004947037,true),(26953,1,2,872059005979121056397721093511557508768197217987695433986131907522347622490329674845560091894142,893297468260402758113700990436168852449111142456265566325374217924557604292118992215678723525424,790080836866713274077087194704359048569330133480155358256466681589564994472120772513074225222909,true),(50662217324401,1,2,720538866402815765705246109391037438489750533814661627973943845985668280182038604760380696288978,352985318590164404846045849159072999820400830138344492710370397598963691063590299675207338969520,257954796729655703032433953988044629585518515965099689830744086131349649708938807158371600625597,true),(975289785086032680260877157721617,1,2,397599466654790482703121866519551053410015364152423834284629454164579977510088543374661307212361,778145202760613297092137489171334432208494762093600315797493179339103767536316550334107575057294,313787754369714868389241593217335575435113375612455768493810224164245468007475514260199721839997,true),(1454377611388664275412831199477140969,1,2,773707248701760254918124245918665625954275810298148917213649021011994937333489343508641699717720,937584425082700621546449087965476062895601133350108612360577877568272925042242960364314969965691,735726846513764402395820807019437894058973495585722135065838352348436458784067036166870584561444,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p7,⟨p1130,⟨p1131,⟨p1132,⟨p1136,⟨p1144,⟨p1154,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩
lemma p1156:P 11909:=sm (p:=11909) (fuel:=55) (by decide +kernel)
lemma p1157:P 9157:=sm (p:=9157) (fuel:=48) (by decide +kernel)
lemma p1158:P 1997:=sm (p:=1997) (fuel:=22) (by decide +kernel)
lemma p1159:P 312578429:=nm1 (N:=312578429) (F:=312578428) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,312578428,156289214,156289213,true),(109,1,2,176464737,304088050,171671531,true),(359,1,2,132412331,307945407,130449721,true),(1997,1,2,218267524,12793688,8933587,true)]) (by decide +kernel) ⟨p3,⟨p403,⟨p164,⟨p1158,trivial⟩⟩⟩⟩
lemma p1160:P 332024558224949:=nm1 (N:=332024558224949) (F:=332024558224948) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,332024558224948,166012279112474,166012279112473,true),(29,1,2,270872728589219,305250762167936,249030093720803,true),(9157,1,2,123950661374635,153411366634534,57271186379695,true),(312578429,1,2,225590065475308,149232947191128,101394518850955,true)]) (by decide +kernel) ⟨p3,⟨p73,⟨p1157,⟨p1159,trivial⟩⟩⟩⟩
lemma p1161:P 9960736746748471:=nm1 (N:=9960736746748471) (F:=9960736746748470) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,1,3,9960736746748470,4980368373374235,4980368373374234,true),(3,1,2,5497377381082546,8128277619720955,4486034584580294,true),(5,1,2,1444008089224635,5020087430874428,727762116709281,true),(332024558224949,1,2,1073741824,9518394615171293,1026058478,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p14,⟨p1160,trivial⟩⟩⟩⟩
lemma p1162:P 22031:=sm (p:=22031) (fuel:=74) (by decide +kernel)
lemma p1163:P 6857:=sm (p:=6857) (fuel:=41) (by decide +kernel)
lemma p1164:P 30635704601:=nm1 (N:=30635704601) (F:=30635704600) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,3,3,30635704600,15317852300,15317852299,true),(5,2,2,855304518,8436869169,235545172,true),(89,1,2,1583314784,30300814741,1566007002,true),(251,1,2,16897187555,21173261829,11678157265,true),(6857,1,2,11162699179,4644367086,1692263107,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p213,⟨p177,⟨p1163,trivial⟩⟩⟩⟩⟩
lemma p1165:P 1318928354482253:=nm1 (N:=1318928354482253) (F:=1318928354482252) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1318928354482252,659464177241126,659464177241125,true),(47,1,2,167821678262380,598976620670251,76214345820376,true),(229,1,2,561952729043444,1252720595392432,533743743484875,true),(30635704601,1,2,592289541904163,59073721910073,26528163997525,true)]) (by decide +kernel) ⟨p3,⟨p304,⟨p494,⟨p1164,trivial⟩⟩⟩⟩
lemma p1166:P 26378567089645061:=nm1 (N:=26378567089645061) (F:=26378567089645060) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,26378567089645060,13189283544822530,13189283544822529,true),(5,1,2,11254167936343993,5728799097764797,2444138337792043,true),(1318928354482253,1,2,1048576,6796907012420343,270184,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p1165,trivial⟩⟩⟩
lemma p1167:P 40680234808637923722371:=nm1 (N:=40680234808637923722371) (F:=40680234808637923722370) (R:=1) (t0:=0) (bases:=[2,5]) (ws:=[(2,1,2,40680234808637923722370,20340117404318961861185,20340117404318961861184,true),(5,1,2,40541018547181379874549,10413056908751337582346,10377421252762872678317,true),(7,1,5,12809322038577810172110,16870495928340570841684,5312152604653700720705,true),(22031,1,2,33810362383811102411935,7724632917669425948244,6420135956856933353245,true),(26378567089645061,1,2,9378106331548678712477,4704836703123627062714,1084616622347948260253,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p7,⟨p1162,⟨p1166,trivial⟩⟩⟩⟩⟩
lemma p1168:P 3413:=sm (p:=3413) (fuel:=29) (by decide +kernel)
lemma p1169:P 10587127:=nm1 (N:=10587127) (F:=10587126) (R:=1) (t0:=0) (bases:=[3,5,2]) (ws:=[(2,1,3,10587126,5293563,5293562,true),(3,1,5,3342104,2415007,762360,true),(11,1,2,7157867,8872887,5998883,true),(47,1,2,1875606,10538679,1867022,true),(3413,1,2,9123339,2783673,2398799,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p304,⟨p1168,trivial⟩⟩⟩⟩⟩
lemma p1170:P 1061:=sm (p:=1061) (fuel:=16) (by decide +kernel)
lemma p1171:P 17093:=sm (p:=17093) (fuel:=65) (by decide +kernel)
lemma p1172:P 19433:=sm (p:=19433) (fuel:=70) (by decide +kernel)
lemma p1173:P 7972038457:=nm1 (N:=7972038457) (F:=7972038456) (R:=1) (t0:=0) (bases:=[5,2]) (ws:=[(2,3,5,7972038456,3986019228,3986019227,true),(3,1,2,3180600987,4254491975,1697412957,true),(17093,1,2,2118890898,7915474767,2103856814,true),(19433,1,2,3932434538,2700558192,1332127079,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1171,⟨p1172,trivial⟩⟩⟩⟩
lemma p1174:P 39703414176704639:=nm1 (N:=39703414176704639) (F:=39703414176704638) (R:=1) (t0:=0) (bases:=[7,2]) (ws:=[(2,1,7,39703414176704638,19851707088352319,19851707088352318,true),(1061,1,2,14466849680804381,168146361695684,61267983861521,true),(2347,1,2,18303757523236835,18267695915600296,8421630317716017,true),(7972038457,1,2,39566226390280124,37426594806579826,37297274147352123,true)]) (by decide +kernel) ⟨p3,⟨p1170,⟨p646,⟨p1173,trivial⟩⟩⟩⟩
lemma p1175:P 22307:=sm (p:=22307) (fuel:=75) (by decide +kernel)
lemma p1176:P 13294973:=nm1 (N:=13294973) (F:=13294972) (R:=1) (t0:=0) (bases:=[2,3]) (ws:=[(2,2,2,13294972,6647486,6647485,true),(149,1,3,805717,10178018,616819,true),(22307,1,2,1451822,7181242,784197,true)]) (by decide +kernel) ⟨p3,⟨p809,⟨p1175,trivial⟩⟩⟩
lemma p1177:P 6473:=sm (p:=6473) (fuel:=40) (by decide +kernel)
lemma p1178:P 367739:=sm (p:=367739) (fuel:=303) (by decide +kernel)
lemma p1179:P 2259614261:=nm1 (N:=2259614261) (F:=2259614260) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,2259614260,1129807130,1129807129,true),(5,1,2,2012342956,76840689,68431954,true),(73,1,2,165126018,1383364278,101092225,true),(271,1,2,571554895,289484202,73223167,true),(5711,1,2,1349555785,1546995818,923944051,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p264,⟨p76,⟨p316,trivial⟩⟩⟩⟩⟩
lemma p1180:P 1111730216413:=nm1 (N:=1111730216413) (F:=1111730216412) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,2,2,1111730216412,555865108206,555865108205,true),(3,1,2,145758069563,321990715616,42215948107,true),(41,1,2,723381336395,199609970353,129882344637,true),(2259614261,1,2,736214432701,1001069052228,662931953723,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p55,⟨p1179,trivial⟩⟩⟩⟩
lemma p1181:P 15878005861681841039467:=nm1 (N:=15878005861681841039467) (F:=15878005861681841039466) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,15878005861681841039466,7939002930840920519733,7939002930840920519732,true),(3,1,2,6408427908280793060280,8449194605027629672884,3410129394146682771905,true),(6473,1,2,523367116220570426546,14579994557476048988876,480582371144784831457,true),(367739,1,2,13101216788111459180845,14474749997903748094594,11943366146116666680005,true),(1111730216413,1,2,8703286757777092761009,13760180658797819637517,7542433171746566059405,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p1177,⟨p1178,⟨p1180,trivial⟩⟩⟩⟩⟩
lemma p1182:P 67551250951968579587201823805121:=nm1 (N:=67551250951968579587201823805121) (F:=67551250951968579587201823805120) (R:=1) (t0:=0) (bases:=[3,2]) (ws:=[(2,6,3,67551250951968579587201823805120,33775625475984289793600911902560,33775625475984289793600911902559,true),(5,1,2,32855104766841330905698436129045,2908123515796932202877947023036,1414432766824116589156120083823,true),(13294973,1,2,3495256078457614047163361658772,4240917244176278375955937905497,219434748684115606800469562266,true),(15878005861681841039467,1,2,1254295608788169715992470432650,6861824208366832275539868204630,127410756300436186067965957189,true)]) (by decide +kernel) ⟨p3,⟨p14,⟨p1176,⟨p1181,trivial⟩⟩⟩⟩
lemma p1183:P 781482691279664091497364424283455971273198368353458896928787:=nm1 (N:=781482691279664091497364424283455971273198368353458896928787) (F:=781482691279664091497364424283455971273198368353458896928786) (R:=1) (t0:=0) (bases:=[2]) (ws:=[(2,1,2,781482691279664091497364424283455971273198368353458896928786,390741345639832045748682212141727985636599184176729448464393,390741345639832045748682212141727985636599184176729448464392,true),(3,2,2,5759866695251744476846960259902950249996181432447230199367,258574274861470782340172488007851007007734062307003888909806,1905804659070140319867355333541010293697290038157620400385,true),(11,1,2,233957703975156480488812831225710695099822267786948898490551,562751236341594343784493340700979760460039506964263199433730,168474604278271537437479644526160107401274349929030172232777,true),(139,1,2,222498909854204231224086109709232944617131772761482055971262,295642557573718651297580324955981252902524272841641423826531,84173517213730457884611444866315442879207382592179884991570,true),(10587127,1,2,418659482106519136076986011255710943767438025029511190020135,129307514741506188451040028423786824021777899285123845849267,69273213288337360316337642799226671744834523722565801981771,true),(39703414176704639,1,2,676508621141636401319700571848794143495163397564487199058322,60916715255390793559775806629030520287904508713614434856619,52733967753553630163974010591260571189945870774369001350654,true),(67551250951968579587201823805121,1,2,23492644344679793109471109998870300095018622284919103322555,229767851610782880077840921821240641814247145620974449783041,6907196384470644043629684896269981929770152451882335866499,true)]) (by decide +kernel) ⟨p3,⟨p4,⟨p5,⟨p660,⟨p1169,⟨p1174,⟨p1182,trivial⟩⟩⟩⟩⟩⟩⟩
private theorem p1184 : Nat.Prime 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 := by
  have hjac : jacobiSym (5 : ℤ) 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 = -1 := by
    rw [jacobiSym.mod_right (5 : ℤ) (⟨71651151276252127652445803904051594429537218536815367912891275753089513287573951629888449148069132476256, by decide +kernel⟩ : Odd 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513)]
    norm_num
  have h1N : 1 < 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 := by decide +kernel
  have hlt_N1 : 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 + 1 < 2 ^ 1024 := by decide +kernel
  have hpow_np1 : qPowMod 5 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 (9, 4) (143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 + 1) = (1, 0) := by decide +kernel
  have hnorm_np1 : (9 ^ 2) % 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 = (5 * 4 ^ 2 + 1) % 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 := by decide +kernel
  have hcop_D : Nat.Coprime 5 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 := by decide +kernel
  refine prime_of_np1_bls (F := 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952514) (R := 1) (D := 5) (by decide +kernel) ⟨71651151276252127652445803904051594429537218536815367912891275753089513287573951629888449148069132476256, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hjac ?_ ?_
  · intro p hp _ hpN
    have hp_odd : p ≠ 2 := by intro h2; rw [h2] at hpN; omega
    have h0 := np1_dvd_sub_or_add_one (D := 5) (α := (9, 4)) (q := 2) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p3 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h1 := np1_dvd_sub_or_add_one (D := 5) (α := (9, 4)) (q := 19) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p42 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h2 := np1_dvd_sub_or_add_one (D := 5) (α := (9, 4)) (q := 11909) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p1156 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h3 := np1_dvd_sub_or_add_one (D := 5) (α := (9, 4)) (q := 9960736746748471) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p1161 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h4 := np1_dvd_sub_or_add_one (D := 5) (α := (9, 4)) (q := 40680234808637923722371) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p1167 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have h5 := np1_dvd_sub_or_add_one (D := 5) (α := (9, 4)) (q := 781482691279664091497364424283455971273198368353458896928787) (e := 1) hp hp_odd hpN h1N hcop_D hnorm_np1 p1183 (by decide +kernel) hlt_N1 hpow_np1 (by decide +kernel)
    have hl0 : legendreSym p 5 = 1 → 2 ∣ p - 1 := h0.1
    have hr0 : legendreSym p 5 = -1 → 2 ∣ p + 1 := h0.2
    have hl1 : legendreSym p 5 = 1 → 38 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl0 h1.1 (by decide +kernel)
    have hr1 : legendreSym p 5 = -1 → 38 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr0 h1.2 (by decide +kernel)
    have hl2 : legendreSym p 5 = 1 → 452542 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl1 h2.1 (by decide +kernel)
    have hr2 : legendreSym p 5 = -1 → 452542 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr1 h2.2 (by decide +kernel)
    have hl3 : legendreSym p 5 = 1 → 4507651728847046563282 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl2 h3.1 (by decide +kernel)
    have hr3 : legendreSym p 5 = -1 → 4507651728847046563282 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr2 h3.2 (by decide +kernel)
    have hl4 : legendreSym p 5 = 1 → 183372330765060539281639372623614416250581622 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl3 h4.1 (by decide +kernel)
    have hr4 : legendreSym p 5 = -1 → 183372330765060539281639372623614416250581622 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr3 h4.2 (by decide +kernel)
    have hl5 : legendreSym p 5 = 1 → 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952514 ∣ p - 1 := mul_dvd_of_gcd_one_imp hl4 h5.1 (by decide +kernel)
    have hr5 : legendreSym p 5 = -1 → 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952514 ∣ p + 1 := mul_dvd_of_gcd_one_imp hr4 h5.2 (by decide +kernel)
    exact ⟨hl5, hr5⟩
  · exact Or.inl (by decide +kernel)
lemma wt_ok_0:(((checkW1 153 613990108950564578473471 && checkW1 154 724080626761440647134005673) && (checkW1 155 484444074457660685608612982427878788343258047 && checkW1 156 58897585570308972835477732345019207511905894643578207)) && ((checkW1 157 1618016897388564795940937557379 && checkW1 158 849725677678410125342688939643) && (checkW1 159 1423686674832702436722941 && checkW1 160 43551682137131876345147082097778204371641383461750100141)))=true:=by decide +kernel
lemma wt_ok_1:(((checkW1 161 190405742997437509765591771765257783969777776039903141588471 && checkW1 162 4472972117440648057411303005295475993003458124906911) && (checkW1 163 2488383251718917134396269153677639962891120522289980762951178374057 && checkW1 164 141931365135549595405306999)) && ((checkW1 165 33207119872585413886262731 && checkW1 166 21852463681015296782431538507329) && (checkW1 167 1406595919783505907988311570773974676977560993948604523631456343501817 && checkW1 168 75237351089070642242514323254435066750266766660609115998871)))=true:=by decide +kernel
lemma wt_ok_2:(((checkW1 169 1602875158735799084467859176158101 && checkW1 170 22055439873335462417092134653118733) && (checkW1 171 982649034088928725673484013218652055949433652918819741517779110892860809984047 && checkW1 172 2210035610910834020692483939949029031224133541549045796373)) && ((checkW1 173 65142855957218705784291180061907848589818174718792577223444798629099433 && checkW1 174 3978727933963627608479564968519) && (checkW1 175 3794073504164353437055441904904231272737585200085127592361381478618837 && checkW1 176 622865403902835623228291776042875777619479569)))=true:=by decide +kernel
lemma wt_ok_3:(((checkW1 177 137023934870781484824366462237491551712454547090454322795981431865137 && checkW1 178 66706459916647049353906135647011487814411250322065609) && (checkW1 179 53604745034834931257678457727 && checkW1 180 130401074254508120009389173138717793877)) && ((checkW1 181 11071826729981155673494162751 && checkW1 182 9151072526754375878323105033) && (checkW1 183 6488411809840478185923559775213 && checkW1 184 4959417328593801098584725376575242840977748584998801526205206943023)))=true:=by decide +kernel
lemma wt_ok_4:(((checkW1 185 301672519902605097421441125170142512286262164251373023098511 && checkW1 186 24148601179858916501899112025775479777332707860252020073744085062054707) && (checkW1 187 2471048859153696570684048227986490246651839006049443723556699716125711992774171191 && checkW1 188 17209000114694361167907636316402600711)) && ((checkW1 189 3494905560103702104546448630549 && checkW1 190 23454255698817508814244978475589749525294057467826184363) && (checkW1 191 1161940520245174205478392074292055079121650483903411629827242187439964484447142574517 && checkW1 192 98801305081817130209188378637)))=true:=by decide +kernel
lemma wt_ok_5:(((checkW2 193 809 204062500217688017899378303 && checkW1 194 29391777250648662832766413818267739008778362066641) && (checkW1 195 115285755707380573523872999337786136487800742263227 && checkW1 196 35562964124004702618071344164720007214694406459)) && ((checkW1 197 302088306534078666013737713076675607014880871311387601516135291748551827782011 && checkW1 198 3737333862892281663608859051507908823612325984598611411785736693) && (checkW1 199 4792374001358371397480630484347575282696800883738601061168517617119 && checkW2 200 907 40368092426975022607521924823)))=true:=by decide +kernel
lemma wt_ok_6:(((checkW1 201 8353380505871466795934386434785147335659 && checkW1 202 187847543229428143792525902995636601034146243889068280981) && (checkW2 203 154183 153628082483207936706645979 && checkW1 204 35287726896427927249876030624623567201305644709604655631)) && ((checkW1 205 49408660193226983167534343768151037 && checkW1 206 99293649429415018494383700688373798867431415248167503755527794982028771228169) && (checkW1 207 1468283117834837863793717415845940909377404157671983252156746207 && checkW1 208 9686132618174265562556541883804237349)))=true:=by decide +kernel
lemma wt_ok_7:(((checkW1 209 4714368426775081454733615029217633930246819350828231 && checkW1 210 1193270258034288642430221946871755619148403281763809315197) && (checkW1 211 693065010227546039229893674189837127277242543329705396698337888063 && checkW1 212 54376003605652933483729370085855418597738407814902907283)) && ((checkW1 213 67489452928511591498273319423428671338319197703088533 && checkW1 214 55085741329435504592121047702593981601754339938799984729356891407) && (checkW2 215 94784870992840843 344094518696262151 && checkW1 216 37319342052766402587063292540298258220907277813557082227)))=true:=by decide +kernel
lemma wt_ok_8:(((checkW1 217 8879204978465325913300608779755824843056481727049130288128790779734755904139573 && checkW1 218 20140072445434251564103484669228374473722904164614100730178113141441869) && (checkW1 219 9402388515741497918017532337188873 && checkW1 220 2139159433231680508126261894714641147988086475028107207961912997659279)) && ((checkW1 221 19938373757213295319922053716731631239071016758309296332426148469169 && checkW1 222 985985314242283065629970821191985258893639901382111980903412066112445313450248885666566642375387) && (checkW1 223 7172379279011041908485726411895692826136657 && checkW1 224 14668175762299962304437879108165470665832521503957922023679618458486244481155824583087)))=true:=by decide +kernel
lemma wt_ok_9:(checkW1 225 11907066352569393997245161188569061984430981591 && (checkW1 226 143302302552504255304891607808103188859074437073630735825782551506179026575147903259776898296138264952513 && checkW1 227 2127035398835788688074353669438322349718334770914534085879345721825094454547640599851623371))=true:=by decide +kernel
lemma w_153:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 153∧Squarefree d∧d.Coprime (2*153).factorial∧2^153<d^2:=wit1_of_check p29 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_0))))
lemma w_154:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 154∧Squarefree d∧d.Coprime (2*154).factorial∧2^154<d^2:=wit1_of_check p92 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_0))))
lemma w_155:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 155∧Squarefree d∧d.Coprime (2*155).factorial∧2^155<d^2:=wit1_of_check p327 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_0))))
lemma w_156:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 156∧Squarefree d∧d.Coprime (2*156).factorial∧2^156<d^2:=wit1_of_check p446 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_0))))
lemma w_157:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 157∧Squarefree d∧d.Coprime (2*157).factorial∧2^157<d^2:=wit1_of_check p159 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_0))))
lemma w_158:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 158∧Squarefree d∧d.Coprime (2*158).factorial∧2^158<d^2:=wit1_of_check p151 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_0))))
lemma w_159:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 159∧Squarefree d∧d.Coprime (2*159).factorial∧2^159<d^2:=wit1_of_check p37 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_0))))
lemma w_160:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 160∧Squarefree d∧d.Coprime (2*160).factorial∧2^160<d^2:=wit1_of_check p555 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_0))))
lemma w_161:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 161∧Squarefree d∧d.Coprime (2*161).factorial∧2^161<d^2:=wit1_of_check p654 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_1))))
lemma w_162:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 162∧Squarefree d∧d.Coprime (2*162).factorial∧2^162<d^2:=wit1_of_check p418 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_1))))
lemma w_163:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 163∧Squarefree d∧d.Coprime (2*163).factorial∧2^163<d^2:=wit1_of_check p766 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_1))))
lemma w_164:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 164∧Squarefree d∧d.Coprime (2*164).factorial∧2^164<d^2:=wit1_of_check p61 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_1))))
lemma w_165:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 165∧Squarefree d∧d.Coprime (2*165).factorial∧2^165<d^2:=wit1_of_check p50 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_1))))
lemma w_166:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 166∧Squarefree d∧d.Coprime (2*166).factorial∧2^166<d^2:=wit1_of_check p199 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_1))))
lemma w_167:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 167∧Squarefree d∧d.Coprime (2*167).factorial∧2^167<d^2:=wit1_of_check p859 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_1))))
lemma w_168:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 168∧Squarefree d∧d.Coprime (2*168).factorial∧2^168<d^2:=wit1_of_check p634 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_1))))
lemma w_169:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 169∧Squarefree d∧d.Coprime (2*169).factorial∧2^169<d^2:=wit1_of_check p209 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_2))))
lemma w_170:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 170∧Squarefree d∧d.Coprime (2*170).factorial∧2^170<d^2:=wit1_of_check p235 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_2))))
lemma w_171:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 171∧Squarefree d∧d.Coprime (2*171).factorial∧2^171<d^2:=wit1_of_check p1010 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_2))))
lemma w_172:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 172∧Squarefree d∧d.Coprime (2*172).factorial∧2^172<d^2:=wit1_of_check p619 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_2))))
lemma w_173:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 173∧Squarefree d∧d.Coprime (2*173).factorial∧2^173<d^2:=wit1_of_check p950 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_2))))
lemma w_174:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 174∧Squarefree d∧d.Coprime (2*174).factorial∧2^174<d^2:=wit1_of_check p181 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_2))))
lemma w_175:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 175∧Squarefree d∧d.Coprime (2*175).factorial∧2^175<d^2:=wit1_of_check p896 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_2))))
lemma w_176:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 176∧Squarefree d∧d.Coprime (2*176).factorial∧2^176<d^2:=wit1_of_check p343 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_2))))
lemma w_177:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 177∧Squarefree d∧d.Coprime (2*177).factorial∧2^177<d^2:=wit1_of_check p842 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_3))))
lemma w_178:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 178∧Squarefree d∧d.Coprime (2*178).factorial∧2^178<d^2:=wit1_of_check p464 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_3))))
lemma w_179:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 179∧Squarefree d∧d.Coprime (2*179).factorial∧2^179<d^2:=wit1_of_check p132 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_3))))
lemma w_180:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 180∧Squarefree d∧d.Coprime (2*180).factorial∧2^180<d^2:=wit1_of_check p289 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_3))))
lemma w_181:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 181∧Squarefree d∧d.Coprime (2*181).factorial∧2^181<d^2:=wit1_of_check p113 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_3))))
lemma w_182:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 182∧Squarefree d∧d.Coprime (2*182).factorial∧2^182<d^2:=wit1_of_check p103 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_3))))
lemma w_183:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 183∧Squarefree d∧d.Coprime (2*183).factorial∧2^183<d^2:=wit1_of_check p190 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_3))))
lemma w_184:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 184∧Squarefree d∧d.Coprime (2*184).factorial∧2^184<d^2:=wit1_of_check p804 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_3))))
lemma w_185:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 185∧Squarefree d∧d.Coprime (2*185).factorial∧2^185<d^2:=wit1_of_check p671 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_4))))
lemma w_186:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 186∧Squarefree d∧d.Coprime (2*186).factorial∧2^186<d^2:=wit1_of_check p936 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_4))))
lemma w_187:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 187∧Squarefree d∧d.Coprime (2*187).factorial∧2^187<d^2:=wit1_of_check p1052 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_4))))
lemma w_188:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 188∧Squarefree d∧d.Coprime (2*188).factorial∧2^188<d^2:=wit1_of_check p275 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_4))))
lemma w_189:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 189∧Squarefree d∧d.Coprime (2*189).factorial∧2^189<d^2:=wit1_of_check p170 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_4))))
lemma w_190:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 190∧Squarefree d∧d.Coprime (2*190).factorial∧2^190<d^2:=wit1_of_check p498 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_4))))
lemma w_191:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 191∧Squarefree d∧d.Coprime (2*191).factorial∧2^191<d^2:=wit1_of_check p1076 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_4))))
lemma w_192:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 192∧Squarefree d∧d.Coprime (2*192).factorial∧2^192<d^2:=wit1_of_check p142 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_4))))
lemma w_193:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 193∧Squarefree d∧d.Coprime (2*193).factorial∧2^193<d^2:=wit2_of_check p0 p82 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_5))))
lemma w_194:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 194∧Squarefree d∧d.Coprime (2*194).factorial∧2^194<d^2:=wit1_of_check p385 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_5))))
lemma w_195:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 195∧Squarefree d∧d.Coprime (2*195).factorial∧2^195<d^2:=wit1_of_check p401 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_5))))
lemma w_196:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 196∧Squarefree d∧d.Coprime (2*196).factorial∧2^196<d^2:=wit1_of_check p372 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_5))))
lemma w_197:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 197∧Squarefree d∧d.Coprime (2*197).factorial∧2^197<d^2:=wit1_of_check p986 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_5))))
lemma w_198:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 198∧Squarefree d∧d.Coprime (2*198).factorial∧2^198<d^2:=wit1_of_check p705 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_5))))
lemma w_199:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 199∧Squarefree d∧d.Coprime (2*199).factorial∧2^199<d^2:=wit1_of_check p785 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_5))))
lemma w_200:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 200∧Squarefree d∧d.Coprime (2*200).factorial∧2^200<d^2:=wit2_of_check p1 p125 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_5))))
lemma w_201:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 201∧Squarefree d∧d.Coprime (2*201).factorial∧2^201<d^2:=wit1_of_check p302 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_6))))
lemma w_202:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 202∧Squarefree d∧d.Coprime (2*202).factorial∧2^202<d^2:=wit1_of_check p586 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_6))))
lemma w_203:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 203∧Squarefree d∧d.Coprime (2*203).factorial∧2^203<d^2:=wit2_of_check p2 p71 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_6))))
lemma w_204:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 204∧Squarefree d∧d.Coprime (2*204).factorial∧2^204<d^2:=wit1_of_check p517 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_6))))
lemma w_205:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 205∧Squarefree d∧d.Coprime (2*205).factorial∧2^205<d^2:=wit1_of_check p248 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_6))))
lemma w_206:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 206∧Squarefree d∧d.Coprime (2*206).factorial∧2^206<d^2:=wit1_of_check p968 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_6))))
lemma w_207:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 207∧Squarefree d∧d.Coprime (2*207).factorial∧2^207<d^2:=wit1_of_check p689 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_6))))
lemma w_208:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 208∧Squarefree d∧d.Coprime (2*208).factorial∧2^208<d^2:=wit1_of_check p263 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_6))))
lemma w_209:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 209∧Squarefree d∧d.Coprime (2*209).factorial∧2^209<d^2:=wit1_of_check p432 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_7))))
lemma w_210:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 210∧Squarefree d∧d.Coprime (2*210).factorial∧2^210<d^2:=wit1_of_check p603 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_7))))
lemma w_211:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 211∧Squarefree d∧d.Coprime (2*211).factorial∧2^211<d^2:=wit1_of_check p749 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_7))))
lemma w_212:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 212∧Squarefree d∧d.Coprime (2*212).factorial∧2^212<d^2:=wit1_of_check p569 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_7))))
lemma w_213:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 213∧Squarefree d∧d.Coprime (2*213).factorial∧2^213<d^2:=wit1_of_check p481 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_7))))
lemma w_214:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 214∧Squarefree d∧d.Coprime (2*214).factorial∧2^214<d^2:=wit1_of_check p724 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_7))))
lemma w_215:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 215∧Squarefree d∧d.Coprime (2*215).factorial∧2^215<d^2:=wit2_of_check p13 p20 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_7))))
lemma w_216:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 216∧Squarefree d∧d.Coprime (2*216).factorial∧2^216<d^2:=wit1_of_check p538 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_7))))
lemma w_217:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 217∧Squarefree d∧d.Coprime (2*217).factorial∧2^217<d^2:=wit1_of_check p1030 (and_left_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_8))))
lemma w_218:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 218∧Squarefree d∧d.Coprime (2*218).factorial∧2^218<d^2:=wit1_of_check p916 (and_right_of_eq_true (and_left_of_eq_true (and_left_of_eq_true (wt_ok_8))))
lemma w_219:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 219∧Squarefree d∧d.Coprime (2*219).factorial∧2^219<d^2:=wit1_of_check p223 (and_left_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_8))))
lemma w_220:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 220∧Squarefree d∧d.Coprime (2*220).factorial∧2^220<d^2:=wit1_of_check p876 (and_right_of_eq_true (and_right_of_eq_true (and_left_of_eq_true (wt_ok_8))))
lemma w_221:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 221∧Squarefree d∧d.Coprime (2*221).factorial∧2^221<d^2:=wit1_of_check p822 (and_left_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_8))))
lemma w_222:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 222∧Squarefree d∧d.Coprime (2*222).factorial∧2^222<d^2:=wit1_of_check p1155 (and_right_of_eq_true (and_left_of_eq_true (and_right_of_eq_true (wt_ok_8))))
lemma w_223:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 223∧Squarefree d∧d.Coprime (2*223).factorial∧2^223<d^2:=wit1_of_check p315 (and_left_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_8))))
lemma w_224:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 224∧Squarefree d∧d.Coprime (2*224).factorial∧2^224<d^2:=wit1_of_check p1100 (and_right_of_eq_true (and_right_of_eq_true (and_right_of_eq_true (wt_ok_8))))
lemma w_225:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 225∧Squarefree d∧d.Coprime (2*225).factorial∧2^225<d^2:=wit1_of_check p357 (and_left_of_eq_true (wt_ok_9))
lemma w_226:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 226∧Squarefree d∧d.Coprime (2*226).factorial∧2^226<d^2:=wit1_of_check p1184 (and_left_of_eq_true (and_right_of_eq_true (wt_ok_9)))
lemma w_227:∃ d:ℕ,d∣OMA.S_oeis_a242170.centralTrinomial 227∧Squarefree d∧d.Coprime (2*227).factorial∧2^227<d^2:=wit1_of_check p1129 (and_right_of_eq_true (and_right_of_eq_true (wt_ok_9)))
theorem band_proved : OMA.R_oeis_a242170_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h_153_189 : n ≤ 189
  ·
    by_cases h_153_170 : n ≤ 170
    ·
      by_cases h_153_161 : n ≤ 161
      ·
        by_cases h_153_156 : n ≤ 156
        ·
          by_cases h_153_154 : n ≤ 154
          ·
            by_cases h_153_153 : n ≤ 153
            ·
              exact (show n = 153 by omega) ▸ w_153
            ·
              exact (show n = 154 by omega) ▸ w_154
          ·
            by_cases h_155_155 : n ≤ 155
            ·
              exact (show n = 155 by omega) ▸ w_155
            ·
              exact (show n = 156 by omega) ▸ w_156
        ·
          by_cases h_157_158 : n ≤ 158
          ·
            by_cases h_157_157 : n ≤ 157
            ·
              exact (show n = 157 by omega) ▸ w_157
            ·
              exact (show n = 158 by omega) ▸ w_158
          ·
            by_cases h_159_159 : n ≤ 159
            ·
              exact (show n = 159 by omega) ▸ w_159
            ·
              by_cases h_160_160 : n ≤ 160
              ·
                exact (show n = 160 by omega) ▸ w_160
              ·
                exact (show n = 161 by omega) ▸ w_161
      ·
        by_cases h_162_165 : n ≤ 165
        ·
          by_cases h_162_163 : n ≤ 163
          ·
            by_cases h_162_162 : n ≤ 162
            ·
              exact (show n = 162 by omega) ▸ w_162
            ·
              exact (show n = 163 by omega) ▸ w_163
          ·
            by_cases h_164_164 : n ≤ 164
            ·
              exact (show n = 164 by omega) ▸ w_164
            ·
              exact (show n = 165 by omega) ▸ w_165
        ·
          by_cases h_166_167 : n ≤ 167
          ·
            by_cases h_166_166 : n ≤ 166
            ·
              exact (show n = 166 by omega) ▸ w_166
            ·
              exact (show n = 167 by omega) ▸ w_167
          ·
            by_cases h_168_168 : n ≤ 168
            ·
              exact (show n = 168 by omega) ▸ w_168
            ·
              by_cases h_169_169 : n ≤ 169
              ·
                exact (show n = 169 by omega) ▸ w_169
              ·
                exact (show n = 170 by omega) ▸ w_170
    ·
      by_cases h_171_179 : n ≤ 179
      ·
        by_cases h_171_174 : n ≤ 174
        ·
          by_cases h_171_172 : n ≤ 172
          ·
            by_cases h_171_171 : n ≤ 171
            ·
              exact (show n = 171 by omega) ▸ w_171
            ·
              exact (show n = 172 by omega) ▸ w_172
          ·
            by_cases h_173_173 : n ≤ 173
            ·
              exact (show n = 173 by omega) ▸ w_173
            ·
              exact (show n = 174 by omega) ▸ w_174
        ·
          by_cases h_175_176 : n ≤ 176
          ·
            by_cases h_175_175 : n ≤ 175
            ·
              exact (show n = 175 by omega) ▸ w_175
            ·
              exact (show n = 176 by omega) ▸ w_176
          ·
            by_cases h_177_177 : n ≤ 177
            ·
              exact (show n = 177 by omega) ▸ w_177
            ·
              by_cases h_178_178 : n ≤ 178
              ·
                exact (show n = 178 by omega) ▸ w_178
              ·
                exact (show n = 179 by omega) ▸ w_179
      ·
        by_cases h_180_184 : n ≤ 184
        ·
          by_cases h_180_181 : n ≤ 181
          ·
            by_cases h_180_180 : n ≤ 180
            ·
              exact (show n = 180 by omega) ▸ w_180
            ·
              exact (show n = 181 by omega) ▸ w_181
          ·
            by_cases h_182_182 : n ≤ 182
            ·
              exact (show n = 182 by omega) ▸ w_182
            ·
              by_cases h_183_183 : n ≤ 183
              ·
                exact (show n = 183 by omega) ▸ w_183
              ·
                exact (show n = 184 by omega) ▸ w_184
        ·
          by_cases h_185_186 : n ≤ 186
          ·
            by_cases h_185_185 : n ≤ 185
            ·
              exact (show n = 185 by omega) ▸ w_185
            ·
              exact (show n = 186 by omega) ▸ w_186
          ·
            by_cases h_187_187 : n ≤ 187
            ·
              exact (show n = 187 by omega) ▸ w_187
            ·
              by_cases h_188_188 : n ≤ 188
              ·
                exact (show n = 188 by omega) ▸ w_188
              ·
                exact (show n = 189 by omega) ▸ w_189
  ·
    by_cases h_190_208 : n ≤ 208
    ·
      by_cases h_190_198 : n ≤ 198
      ·
        by_cases h_190_193 : n ≤ 193
        ·
          by_cases h_190_191 : n ≤ 191
          ·
            by_cases h_190_190 : n ≤ 190
            ·
              exact (show n = 190 by omega) ▸ w_190
            ·
              exact (show n = 191 by omega) ▸ w_191
          ·
            by_cases h_192_192 : n ≤ 192
            ·
              exact (show n = 192 by omega) ▸ w_192
            ·
              exact (show n = 193 by omega) ▸ w_193
        ·
          by_cases h_194_195 : n ≤ 195
          ·
            by_cases h_194_194 : n ≤ 194
            ·
              exact (show n = 194 by omega) ▸ w_194
            ·
              exact (show n = 195 by omega) ▸ w_195
          ·
            by_cases h_196_196 : n ≤ 196
            ·
              exact (show n = 196 by omega) ▸ w_196
            ·
              by_cases h_197_197 : n ≤ 197
              ·
                exact (show n = 197 by omega) ▸ w_197
              ·
                exact (show n = 198 by omega) ▸ w_198
      ·
        by_cases h_199_203 : n ≤ 203
        ·
          by_cases h_199_200 : n ≤ 200
          ·
            by_cases h_199_199 : n ≤ 199
            ·
              exact (show n = 199 by omega) ▸ w_199
            ·
              exact (show n = 200 by omega) ▸ w_200
          ·
            by_cases h_201_201 : n ≤ 201
            ·
              exact (show n = 201 by omega) ▸ w_201
            ·
              by_cases h_202_202 : n ≤ 202
              ·
                exact (show n = 202 by omega) ▸ w_202
              ·
                exact (show n = 203 by omega) ▸ w_203
        ·
          by_cases h_204_205 : n ≤ 205
          ·
            by_cases h_204_204 : n ≤ 204
            ·
              exact (show n = 204 by omega) ▸ w_204
            ·
              exact (show n = 205 by omega) ▸ w_205
          ·
            by_cases h_206_206 : n ≤ 206
            ·
              exact (show n = 206 by omega) ▸ w_206
            ·
              by_cases h_207_207 : n ≤ 207
              ·
                exact (show n = 207 by omega) ▸ w_207
              ·
                exact (show n = 208 by omega) ▸ w_208
    ·
      by_cases h_209_217 : n ≤ 217
      ·
        by_cases h_209_212 : n ≤ 212
        ·
          by_cases h_209_210 : n ≤ 210
          ·
            by_cases h_209_209 : n ≤ 209
            ·
              exact (show n = 209 by omega) ▸ w_209
            ·
              exact (show n = 210 by omega) ▸ w_210
          ·
            by_cases h_211_211 : n ≤ 211
            ·
              exact (show n = 211 by omega) ▸ w_211
            ·
              exact (show n = 212 by omega) ▸ w_212
        ·
          by_cases h_213_214 : n ≤ 214
          ·
            by_cases h_213_213 : n ≤ 213
            ·
              exact (show n = 213 by omega) ▸ w_213
            ·
              exact (show n = 214 by omega) ▸ w_214
          ·
            by_cases h_215_215 : n ≤ 215
            ·
              exact (show n = 215 by omega) ▸ w_215
            ·
              by_cases h_216_216 : n ≤ 216
              ·
                exact (show n = 216 by omega) ▸ w_216
              ·
                exact (show n = 217 by omega) ▸ w_217
      ·
        by_cases h_218_222 : n ≤ 222
        ·
          by_cases h_218_219 : n ≤ 219
          ·
            by_cases h_218_218 : n ≤ 218
            ·
              exact (show n = 218 by omega) ▸ w_218
            ·
              exact (show n = 219 by omega) ▸ w_219
          ·
            by_cases h_220_220 : n ≤ 220
            ·
              exact (show n = 220 by omega) ▸ w_220
            ·
              by_cases h_221_221 : n ≤ 221
              ·
                exact (show n = 221 by omega) ▸ w_221
              ·
                exact (show n = 222 by omega) ▸ w_222
        ·
          by_cases h_223_224 : n ≤ 224
          ·
            by_cases h_223_223 : n ≤ 223
            ·
              exact (show n = 223 by omega) ▸ w_223
            ·
              exact (show n = 224 by omega) ▸ w_224
          ·
            by_cases h_225_225 : n ≤ 225
            ·
              exact (show n = 225 by omega) ▸ w_225
            ·
              by_cases h_226_226 : n ≤ 226
              ·
                exact (show n = 226 by omega) ▸ w_226
              ·
                exact (show n = 227 by omega) ▸ w_227
end OMA.O242170Band152
theorem OMA.solution : OMA.R_oeis_a242170_R2_H1_R1_H1_R1_H2_R1.H1 := OMA.O242170Band152.band_proved
