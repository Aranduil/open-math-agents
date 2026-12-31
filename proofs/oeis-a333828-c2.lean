import OMAStatements.S_oeis_a333828_c2
import Mathlib

-- Problem: A333828, nontrivial n-adic solutions of x^5 = x, counted.
-- Upstream: statements/oeis-a333828-c2.lean (declaration OMA.S_oeis_a333828_c2.main)
-- Proof sketch:
--   * The compatible families form a subring C n of the product of the rings ZMod (n^k). For every
--     prime p of n, PadicInt.lift of the reductions ZMod (n^k) -> ZMod (p^k) gives a ring map
--     C n -> Z_p, and together they give a ring isomorphism C n = (product over p of Z_p):
--     injective because p^(kn) for all p | n together divide n^k, surjective by the Chinese
--     remainder theorem applied to the approximations appr (z p) (k n).
--   * In the domain Z_p: x^3 = x iff x in {0, 1, -1}; x^5 = x iff x^3 = x or x^2 = -1; x^2 = -1
--     has two roots for p = 1 mod 4 (Hensel's lemma from a square root of -1 mod p) and none
--     otherwise (mod p for p = 3 mod 4, mod 4 for p = 2). So 5 or 3 solutions of x^5 = x, and 3 of x^3 = x.
--   * x is nontrivial iff x^5 = x and not x^3 = x (x^2 = x or x^4 = x, with x^5 = x, give x^3 = x).
--     Counting through the isomorphism gives 5^a 3^b - 3^(a+b).
--   * -x is again nontrivial, and -x = x would make some p-component w with w^3 != w satisfy 2w = 0.

namespace OMA.P333

open PadicInt OMA.S_oeis_a333828_c2

theorem cast_eq {a : ℕ} {R : Type*} [Ring R] (f g : ZMod a →+* R) (y : ZMod a) : f y = g y := by
  rw [Subsingleton.elim f g]

theorem iter {n : ℕ} {x : (k : ℕ) → ZMod (n ^ k)} (hx : IsNAdic n x) {k1 k2 : ℕ} (h : k1 ≤ k2) :
    ZMod.castHom (pow_dvd_pow n h) (ZMod (n ^ k1)) (x k2) = x k1 := by
  induction k2, h using Nat.le_induction with
  | base => exact cast_eq (ZMod.castHom (pow_dvd_pow n (le_refl k1)) (ZMod (n ^ k1))) (RingHom.id _) _
  | succ m hm ih =>
    rw [← hx m] at ih
    rw [← ih]
    exact cast_eq (ZMod.castHom (pow_dvd_pow n (hm.trans (Nat.le_succ m))) (ZMod (n ^ k1)))
      (((ZMod.castHom (pow_dvd_pow n hm) (ZMod (n ^ k1)))).comp
      (ZMod.castHom (pow_dvd_pow n (Nat.le_succ m)) (ZMod (n ^ m)))) _

/-- the ring of n-adic integers -/
def C (n : ℕ) : Subring ((k : ℕ) → ZMod (n ^ k)) where
  carrier := {x | IsNAdic n x}
  mul_mem' := by intro a b ha hb k; simp only [Pi.mul_apply, map_mul, ha k, hb k]
  one_mem' := by intro k; exact map_one _
  add_mem' := by intro a b ha hb k; simp only [Pi.add_apply, map_add, ha k, hb k]
  zero_mem' := by intro k; exact map_zero _
  neg_mem' := by intro a ha k; simp only [Pi.neg_apply, map_neg, ha k]

section prime

variable {n : ℕ} (p : ℕ) (hpn : p ∣ n)

def f (k : ℕ) : C n →+* ZMod (p ^ k) :=
  (ZMod.castHom (pow_dvd_pow_of_dvd hpn k) (ZMod (p ^ k))).comp
    ((Pi.evalRingHom (fun k => ZMod (n ^ k)) k).comp (C n).subtype)

theorem f_apply (k : ℕ) (x : C n) :
    f p hpn k x = ZMod.castHom (pow_dvd_pow_of_dvd hpn k) (ZMod (p ^ k)) (x.1 k) := rfl

theorem f_compat (k1 k2 : ℕ) (hk : k1 ≤ k2) :
    (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp (f p hpn k2) = f p hpn k1 := by
  ext x
  simp only [RingHom.comp_apply, f_apply]
  rw [← iter x.2 hk]
  exact cast_eq ((ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k1))).comp
    (ZMod.castHom (pow_dvd_pow_of_dvd hpn k2) (ZMod (p ^ k2))))
    ((ZMod.castHom (pow_dvd_pow_of_dvd hpn k1) (ZMod (p ^ k1))).comp
    (ZMod.castHom (pow_dvd_pow n hk) (ZMod (n ^ k1)))) _

def Φ [Fact p.Prime] : C n →+* ℤ_[p] := PadicInt.lift (f_compat p hpn)

theorem toZModPow_Φ [Fact p.Prime] (k : ℕ) (x : C n) :
    toZModPow k (Φ p hpn x) = ZMod.castHom (pow_dvd_pow_of_dvd hpn k) (ZMod (p ^ k)) (x.1 k) := by
  have := RingHom.congr_fun (PadicInt.lift_spec (f_compat p hpn) k) x
  exact this

end prime


instance factPF (n : ℕ) (p : n.primeFactors) : Fact (p : ℕ).Prime :=
  ⟨Nat.prime_of_mem_primeFactors p.2⟩

theorem D {n : ℕ} (hn : n ≠ 0) (k : ℕ) : n ^ k ∣ ∏ p ∈ n.primeFactors, p ^ (k * n) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  rw [← pow_mul]
  apply pow_dvd_pow
  have h1 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p)
  have h2 : n.factorization p < p ^ n.factorization p :=
    Nat.lt_pow_self (Nat.prime_of_mem_primeFactors hp).one_lt
  have : n.factorization p ≤ n := by omega
  calc n.factorization p * k ≤ n * k := Nat.mul_le_mul_right k this
    _ = k * n := mul_comm _ _

theorem G {n : ℕ} (hn : n ≠ 0) (k : ℕ) {a b : ℕ}
    (h : ∀ q : n.primeFactors, a ≡ b [MOD (q : ℕ) ^ (k * n)]) : a ≡ b [MOD n ^ k] := by
  rw [Nat.modEq_iff_dvd]
  have hp : ((∏ p ∈ n.primeFactors, p ^ (k * n) : ℕ) : ℤ) ∣ (b : ℤ) - a := by
    push_cast
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      have := ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow (k * n) (k * n)
      have := Nat.isCoprime_iff_coprime.mpr this
      simpa using this
    · intro p hp'
      exact_mod_cast (h ⟨p, hp'⟩).dvd
  exact (Int.natCast_dvd_natCast.mpr (D hn k)).trans hp

theorem L1 {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) {m M : ℕ} (h : m ≤ M) :
    PadicInt.toZModPow m z = ((z.appr M : ℕ) : ZMod (p ^ m)) := by
  have h1 := PadicInt.appr_spec M z
  have h2 : Ideal.span {(p : ℤ_[p]) ^ M} ≤ Ideal.span {(p : ℤ_[p]) ^ m} :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ h)
  have h3 := h2 h1
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at h3
  exact h3

variable (n : ℕ)

noncomputable def Ψ : C n →+* ((p : n.primeFactors) → ℤ_[(p : ℕ)]) :=
  RingHom.pi (fun p => Φ (p : ℕ) (Nat.dvd_of_mem_primeFactors p.2))

theorem Ψ_apply (x : C n) (p : n.primeFactors) (k : ℕ) :
    PadicInt.toZModPow k (Ψ n x p) =
      ZMod.castHom (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors p.2) k)
        (ZMod ((p : ℕ) ^ k)) (x.1 k) :=
  toZModPow_Φ _ _ k x

theorem Ψ_inj (hn : n ≠ 0) : Function.Injective (Ψ n) := by
  have : NeZero n := ⟨hn⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  funext k
  have hK : ∀ q : n.primeFactors, (x.1 (k * n)).val ≡ 0 [MOD (q : ℕ) ^ (k * n)] := by
    intro q
    have h1 := congrArg (fun z => PadicInt.toZModPow (k * n) (z q)) hx
    simp only [Pi.zero_apply, map_zero] at h1
    rw [Ψ_apply, ZMod.castHom_apply, ← ZMod.natCast_val, ← Nat.cast_zero,
      ZMod.natCast_eq_natCast_iff] at h1
    exact h1
  have h2 := G hn k hK
  have hkn : k ≤ k * n := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hn)
  rw [← iter x.2 hkn, ZMod.castHom_apply, ← ZMod.natCast_val,
    (ZMod.natCast_eq_natCast_iff _ 0 _).mpr h2]
  simp


theorem crt (z : (p : n.primeFactors) → ℤ_[(p : ℕ)]) (k : ℕ) :
    ∃ N : ℕ, ∀ q : n.primeFactors, N ≡ (z q).appr (k * n) [MOD (q : ℕ) ^ (k * n)] := by
  obtain ⟨N, hN⟩ := Nat.chineseRemainderOfFinset (fun q : n.primeFactors => (z q).appr (k * n))
    (fun q => (q : ℕ) ^ (k * n)) Finset.univ
    (fun q _ => pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero)
    (by
      intro q _ r _ hqr
      have hne : (q : ℕ) ≠ r := fun h => hqr (Subtype.ext h)
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors q.2)
        (Nat.prime_of_mem_primeFactors r.2)).mpr hne).pow _ _)
  exact ⟨N, fun q => hN q (Finset.mem_univ q)⟩

theorem Ψ_surj (hn : n ≠ 0) : Function.Surjective (Ψ n) := by
  intro z
  choose N hN using crt n z
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  refine ⟨⟨fun k => (N k : ZMod (n ^ k)), ?_⟩, ?_⟩
  · intro k
    rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    apply G hn k
    intro q
    have h1 : N (k + 1) ≡ (z q).appr ((k + 1) * n) [MOD (q : ℕ) ^ (k * n)] :=
      Nat.ModEq.of_dvd (pow_dvd_pow _ (by nlinarith)) (hN (k + 1) q)
    have h2 : (z q).appr ((k + 1) * n) ≡ (z q).appr (k * n) [MOD (q : ℕ) ^ (k * n)] := by
      rw [← ZMod.natCast_eq_natCast_iff, ← L1 (z q) (by nlinarith), ← L1 (z q) le_rfl]
    exact h1.trans (h2.trans (hN k q).symm)
  · funext q
    apply PadicInt.ext_of_toZModPow.mp
    intro m
    rw [Ψ_apply, map_natCast, L1 (z q) (Nat.le_mul_of_pos_right m hpos),
      ZMod.natCast_eq_natCast_iff]
    exact Nat.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_mul_of_pos_right m hpos)) (hN m q)

noncomputable def e (hn : n ≠ 0) : C n ≃+* ((p : n.primeFactors) → ℤ_[(p : ℕ)]) :=
  RingEquiv.ofBijective (Ψ n) ⟨Ψ_inj n hn, Ψ_surj n hn⟩


section loc

variable {p : ℕ} [Fact p.Prime]

theorem two_ne : (2 : ℤ_[p]) ≠ 0 := two_ne_zero

theorem one_ne_neg : (1 : ℤ_[p]) ≠ -1 := by
  intro h
  have : (2 : ℤ_[p]) = 0 := by linear_combination h
  exact two_ne this

theorem sol3 (w : ℤ_[p]) : w ^ 3 = w ↔ w = 0 ∨ w = 1 ∨ w = -1 := by
  constructor
  · intro h
    have : w * ((w - 1) * (w + 1)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inr (Or.inl (by linear_combination h2))
    · exact Or.inr (Or.inr (by linear_combination h2))
  · rintro (h | h | h) <;> subst h <;> ring

theorem sol5 (w : ℤ_[p]) : w ^ 5 = w ↔ w ^ 3 = w ∨ w ^ 2 = -1 := by
  constructor
  · intro h
    have : (w ^ 3 - w) * (w ^ 2 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl (by linear_combination h0)
    · exact Or.inr (by linear_combination h1)
  · rintro (h | h)
    · linear_combination (w ^ 2 + 1) * h
    · linear_combination (w ^ 3 - w) * h

theorem sqi {i : ℤ_[p]} (hi : i ^ 2 = -1) (w : ℤ_[p]) : w ^ 2 = -1 ↔ w = i ∨ w = -i := by
  constructor
  · intro h
    have : (w - i) * (w + i) = 0 := by linear_combination h - hi
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl (by linear_combination h0)
    · exact Or.inr (by linear_combination h1)
  · rintro (h | h) <;> subst h <;> linear_combination hi

theorem exists_i (h : p % 4 = 1) : ∃ i : ℤ_[p], i ^ 2 = -1 := by
  have hp := (Fact.out : p.Prime)
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨c, hc⟩ := hsq
  set a : ℤ := (c.val : ℤ)
  have hca : ((a : ℤ) : ZMod p) = c := by simp [a]
  have hdvd : (p : ℤ) ∣ a ^ 2 + 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [hca]
    linear_combination -hc
  have hnd : ¬ (p : ℤ) ∣ 2 * a := by
    intro hd
    rcases (Int.Prime.dvd_mul' hp hd) with h2 | h2
    · have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
      have : p ≠ 2 := by intro e; subst e; norm_num at h
      have := hp.two_le
      omega
    · have h3 : (p : ℤ) ∣ 1 := by
        have : (p : ℤ) ∣ a ^ 2 := dvd_pow h2 (by norm_num)
        exact (Int.dvd_add_right this).mp hdvd
      have := Int.eq_one_of_dvd_one (by positivity) h3
      have := hp.one_lt
      omega
  let F : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hF : Polynomial.aeval ((a : ℤ_[p])) F = ((a ^ 2 + 1 : ℤ) : ℤ_[p]) := by
    simp [F]
  have hF' : Polynomial.aeval ((a : ℤ_[p])) (Polynomial.derivative F) = ((2 * a : ℤ) : ℤ_[p]) := by
    simp [F]; left; exact map_ofNat _ 2
  have n1 : ‖((a ^ 2 + 1 : ℤ) : ℤ_[p])‖ < 1 := (PadicInt.norm_int_lt_one_iff_dvd _).mpr hdvd
  have n2 : ‖((2 * a : ℤ) : ℤ_[p])‖ = 1 := by
    have := PadicInt.norm_le_one ((2 * a : ℤ) : ℤ_[p])
    have := (PadicInt.norm_int_lt_one_iff_dvd (2 * a)).not.mpr hnd
    linarith
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := (a : ℤ_[p])) (by rw [hF, hF', n2]; simpa using n1)
  refine ⟨z, ?_⟩
  have : Polynomial.aeval z F = z ^ 2 + 1 := by simp [F]
  linear_combination hz.symm.trans this |>.symm

theorem no_i (h : p % 4 ≠ 1) (w : ℤ_[p]) : w ^ 2 ≠ -1 := by
  have hp := (Fact.out : p.Prime)
  intro hw
  rcases hp.eq_two_or_odd with h2 | h2
  · subst h2
    have h1 := congrArg (PadicInt.toZModPow 2) hw
    rw [map_pow, map_neg, map_one] at h1
    have key : ∀ t : ZMod (2 ^ 2), t ^ 2 ≠ -1 := by decide
    exact key _ h1
  · have h1 := congrArg (PadicInt.toZMod (p := p)) hw
    rw [map_pow, map_neg, map_one] at h1
    have : IsSquare (-1 : ZMod p) := ⟨PadicInt.toZMod w, by rw [← h1]; ring⟩
    have := ZMod.exists_sq_eq_neg_one_iff.mp this
    omega

theorem ne_neg_one_zero : (0 : ℤ_[p]) ≠ -1 := by
  intro h; have : (1 : ℤ_[p]) = 0 := by linear_combination h
  exact one_ne_zero this

theorem enc3 : ({0, 1, -1} : Set ℤ_[p]).encard = 3 := by
  rw [Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, Set.encard_singleton]
  · rfl
  · simpa using (one_ne_neg (p := p))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨zero_ne_one, ne_neg_one_zero⟩

theorem set3 : {w : ℤ_[p] | w ^ 3 = w} = {0, 1, -1} := by
  ext w; simp [sol3]

theorem enc_sol3 : {w : ℤ_[p] | w ^ 3 = w}.encard = 3 := by rw [set3, enc3]

theorem enc_sol5 : {w : ℤ_[p] | w ^ 5 = w}.encard = ((if p % 4 = 1 then 5 else 3 : ℕ) : ℕ∞) := by
  split_ifs with h
  · obtain ⟨i, hi⟩ := exists_i h
    have hs : {w : ℤ_[p] | w ^ 5 = w} = {i, -i, 0, 1, -1} := by
      ext w; simp only [Set.mem_ofPred_eq, sol5, sol3, sqi hi, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    have i0 : i ≠ 0 := by
      rintro rfl; exact ne_neg_one_zero (p := p) (by linear_combination hi)
    have i1 : i ≠ 1 := by rintro rfl; exact one_ne_neg (by simpa using hi)
    have im1 : i ≠ -1 := by rintro rfl; exact one_ne_neg (by simpa using hi)
    have imi : i ≠ -i := by
      intro e; apply i0
      have : (2 : ℤ_[p]) * i = 0 := by linear_combination e
      exact (mul_eq_zero.mp this).resolve_left two_ne
    rw [hs, Set.encard_insert_of_notMem, Set.encard_insert_of_notMem, enc3]
    · rfl
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun e => i0 (by linear_combination -e), fun e => im1 (by linear_combination -e),
        fun e => i1 (by linear_combination -e)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨imi, i0, i1, im1⟩
  · have hs : {w : ℤ_[p] | w ^ 5 = w} = {w : ℤ_[p] | w ^ 3 = w} := by
      ext w; simp only [Set.mem_ofPred_eq, sol5]
      exact ⟨fun h' => h'.resolve_right (no_i h w), Or.inl⟩
    rw [hs, enc_sol3]; rfl

theorem card_of_enc {α : Type*} {s : Set α} {c : ℕ} (h : s.encard = c) : Nat.card s = c := by
  have : Finite s := (Set.finite_of_encard_eq_coe h).to_subtype
  have h2 := ENat.card_eq_coe_natCard s
  rw [← Set.encard.eq_1, h] at h2
  exact_mod_cast h2.symm

end loc


def Sol (m n : ℕ) : Set ((k : ℕ) → ZMod (n ^ k)) := {x | IsNAdic n x ∧ ∀ k, x k ^ m = x k}

theorem pow_iff {n m : ℕ} (y : C n) : y ^ m = y ↔ ∀ k, y.1 k ^ m = y.1 k := by
  rw [Subtype.ext_iff, funext_iff]
  simp

theorem enc_Sol {n : ℕ} (hn : n ≠ 0) (m : ℕ) (c : ℕ → ℕ)
    (hc : ∀ (p : ℕ) [Fact p.Prime], {w : ℤ_[p] | w ^ m = w}.encard = c p) :
    (Sol m n).encard = ((∏ p ∈ n.primeFactors, c p : ℕ) : ℕ∞) := by
  have h1 : Sol m n = Subtype.val '' {y : C n | y ^ m = y} := by
    ext x
    constructor
    · rintro ⟨hx, hm⟩
      exact ⟨⟨x, hx⟩, (pow_iff _).mpr hm, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, (pow_iff y).mp hy⟩
  rw [h1, Subtype.val_injective.injOn.encard_image]
  have e1 : {y : C n | y ^ m = y} ≃ {z : (p : n.primeFactors) → ℤ_[(p : ℕ)] | z ^ m = z} :=
    (e n hn).toEquiv.subtypeEquiv (fun y => by
      simp only [Set.mem_ofPred_eq, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
      rw [← map_pow]
      exact (e n hn).injective.eq_iff.symm)
  rw [Set.encard_congr e1]
  have e2 : {z : (p : n.primeFactors) → ℤ_[(p : ℕ)] | z ^ m = z} ≃
      ((p : n.primeFactors) → {w : ℤ_[(p : ℕ)] // w ∈ {w : ℤ_[(p : ℕ)] | w ^ m = w}}) :=
    (Equiv.subtypeEquivRight (fun z => by simp [funext_iff])).trans Equiv.subtypePiEquivPi
  have : ∀ p : n.primeFactors, Finite {w : ℤ_[(p : ℕ)] // w ∈ {w : ℤ_[(p : ℕ)] | w ^ m = w}} :=
    fun p => (Set.finite_of_encard_eq_coe (hc p)).to_subtype
  show ENat.card _ = _
  rw [ENat.card_congr e2, ENat.card_eq_coe_natCard, Nat.card_pi,
    ← Finset.prod_coe_sort n.primeFactors c]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  exact card_of_enc (hc p)


theorem nt_eq (n : ℕ) : nontrivialSols n = Sol 5 n \ Sol 3 n := by
  ext x
  simp only [nontrivialSols, Sol, Set.mem_sdiff, Set.mem_ofPred_eq, not_and]
  constructor
  · rintro ⟨hx, h5, -, h3, -⟩
    exact ⟨⟨hx, h5⟩, fun _ => h3⟩
  · rintro ⟨⟨hx, h5⟩, h3⟩
    refine ⟨hx, h5, fun h2 => h3 hx (fun k => ?_), h3 hx, fun h4 => h3 hx (fun k => ?_)⟩
    · linear_combination (x k) * h2 k + h2 k
    · linear_combination (x k + 1) * (h5 k - x k * h4 k)

theorem sub35 (n : ℕ) : Sol 3 n ⊆ Sol 5 n := by
  rintro x ⟨hx, h3⟩
  exact ⟨hx, fun k => by linear_combination (x k ^ 2 + 1) * h3 k⟩

theorem count {n : ℕ} (hn : 2 ≤ n) :
    (nontrivialSols n).encard =
      ((5 ^ (n.primeFactors.filter (fun p => p % 4 = 1)).card *
          3 ^ (n.primeFactors.filter (fun p => p % 4 ≠ 1)).card -
        3 ^ n.primeFactors.card : ℕ) : ℕ∞) := by
  have hn0 : n ≠ 0 := by omega
  have h5 := enc_Sol hn0 5 (fun p => if p % 4 = 1 then 5 else 3) (fun p _ => enc_sol5)
  have h3 := enc_Sol hn0 3 (fun _ => 3) (fun p _ => enc_sol3)
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const] at h5
  rw [Finset.prod_const] at h3
  have hd := Set.encard_sdiff_add_encard_of_subset (sub35 n)
  rw [h5, h3] at hd
  rw [nt_eq]
  have hfin : (Sol 5 n \ Sol 3 n).encard ≠ ⊤ := by
    intro htop; rw [htop, top_add] at hd; exact ENat.natCast_ne_top _ hd.symm
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hc] at hd ⊢
  have hd' : c + 3 ^ n.primeFactors.card =
      5 ^ (n.primeFactors.filter (fun p => p % 4 = 1)).card *
        3 ^ (n.primeFactors.filter (fun p => ¬ p % 4 = 1)).card := by exact_mod_cast hd
  have : c = 5 ^ (n.primeFactors.filter (fun p => p % 4 = 1)).card *
        3 ^ (n.primeFactors.filter (fun p => ¬ p % 4 = 1)).card - 3 ^ n.primeFactors.card := by
    omega
  rw [this]

theorem neg_mem {n : ℕ} (hn : 2 ≤ n) (x) (hx : x ∈ nontrivialSols n) :
    (fun k => -x k) ∈ nontrivialSols n ∧ (fun k => -x k) ≠ x := by
  have hn0 : n ≠ 0 := by omega
  rw [nt_eq] at hx ⊢
  obtain ⟨⟨hxa, h5⟩, h3⟩ := hx
  refine ⟨⟨⟨fun k => by simp only [map_neg, hxa k], fun k => by linear_combination -(h5 k)⟩,
    fun ⟨_, h⟩ => h3 ⟨hxa, fun k => by linear_combination -(h k)⟩⟩, fun hneg => ?_⟩
  set y : C n := ⟨x, hxa⟩
  have hy3 : ¬ y ^ 3 = y := fun h => h3 ⟨hxa, (pow_iff y).mp h⟩
  have hyn : -y = y := Subtype.ext hneg
  have h1 : ¬ (e n hn0 y) ^ 3 = e n hn0 y := by
    rw [← map_pow]; exact fun h => hy3 ((e n hn0).injective h)
  obtain ⟨p, hp⟩ : ∃ p, ¬ (e n hn0 y p) ^ 3 = e n hn0 y p := by
    by_contra hc; push Not at hc; exact h1 (funext hc)
  have h2 : e n hn0 y p = - e n hn0 y p := by
    have := congrArg (fun z => z p) (congrArg (e n hn0) hyn)
    simp only [map_neg, Pi.neg_apply] at this
    exact this.symm
  have h0 : e n hn0 y p = 0 := by
    have : (2 : ℤ_[(p : ℕ)]) * e n hn0 y p = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left two_ne
  exact hp (by rw [h0]; ring)

end OMA.P333

theorem OMA.solution : type_of% @OMA.S_oeis_a333828_c2.main :=
  ⟨fun n hn => OMA.P333.count hn, fun n hn x hx => OMA.P333.neg_mem hn x hx⟩
