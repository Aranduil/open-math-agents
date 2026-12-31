import OMAStatements.S_oeis_a333828_c2
import Mathlib

-- Problem: A333828, nontrivial n-adic solutions of x^5 = x, counted.
-- Upstream: statements/oeis-a333828-c2.lean (declaration OMA.S_oeis_a333828_c2.main)
-- Proof sketch:
--   * The compatible families form a subring C n of the product of the rings ZMod (n^k) (an equalizer).
--     PadicInt.lift of the reductions ZMod (n^k) -> ZMod (p^k), p prime dividing n, gives a ring map
--     Psi : C n -> (product over p of Z_p).
--   * Chinese remainder theorem: ZMod (n^k) = product over p of ZMod (p^(v_p(n) k)). Hence Psi is
--     injective and surjective.
--   * In the domain Z_p: x^3 = x iff x in {0, 1, -1}; x^5 = x iff x^3 = x or x^2 = -1; x^2 = -1
--     has two roots for p = 1 mod 4 (Hensel's lemma from a square root of -1 mod p) and none
--     otherwise (mod p for p = 3 mod 4, mod 4 for p = 2). So 5 or 3 solutions of x^5 = x, and 3 of x^3 = x.
--   * x is nontrivial iff x^5 = x and not x^3 = x (x^2 = x or x^4 = x, with x^5 = x, give x^3 = x).
--     Counting through the isomorphism gives 5^a 3^b - 3^(a+b).
--   * -x is again nontrivial, and -x = x would make every p-component w satisfy w = -w, so w = 0.

namespace OMA.P333

open PadicInt OMA.S_oeis_a333828_c2

theorem cast_eq {a : ℕ} {R : Type*} [Ring R] (f g : ZMod a →+* R) (y : ZMod a) : f y = g y := by
  rw [Subsingleton.elim f g]

/-- the ring of n-adic integers -/
def C (n : ℕ) : Subring ((k : ℕ) → ZMod (n ^ k)) :=
  (RingHom.pi fun k => (ZMod.castHom (pow_dvd_pow n k.le_succ) (ZMod (n ^ k))).comp
    (Pi.evalRingHom _ (k + 1))).eqLocus (RingHom.id _)

theorem iter {n : ℕ} (x : C n) {k l : ℕ} (h : k ≤ l) :
    ZMod.castHom (pow_dvd_pow n h) (ZMod (n ^ k)) (x.1 l) = x.1 k := by
  have hx : IsNAdic n x.1 := congrFun x.2
  induction h with
  | refl => simp
  | @step m h ih => rw [← ih, ← hx m, ← RingHom.comp_apply, ZMod.castHom_comp]

instance factPF (n : ℕ) (p : n.primeFactors) : Fact (p : ℕ).Prime :=
  ⟨Nat.prime_of_mem_primeFactors p.2⟩

noncomputable def Ψ (n : ℕ) : C n →+* ((p : n.primeFactors) → ℤ_[(p : ℕ)]) :=
  RingHom.pi fun p => PadicInt.lift
    (f := fun k => (ZMod.castHom (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors p.2) k)
      (ZMod ((p : ℕ) ^ k))).comp ((Pi.evalRingHom _ k).comp (C n).subtype))
    fun k l h => RingHom.ext fun x => by
      simp only [RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype]
      rw [← iter x h]
      simp only [← RingHom.comp_apply, ZMod.castHom_comp]

theorem Ψ_apply {n : ℕ} (x : C n) (p : n.primeFactors) (k : ℕ)
    (g : ZMod (n ^ k) →+* ZMod ((p : ℕ) ^ k)) : toZModPow k (Ψ n x p) = g (x.1 k) := by
  rw [Ψ, RingHom.pi_apply, ← RingHom.comp_apply, PadicInt.lift_spec, RingHom.comp_apply]
  exact cast_eq _ g _

theorem Ψ_bij {n : ℕ} (hn : n ≠ 0) : Function.Bijective (Ψ n) := by
  have hv : ∀ p : n.primeFactors, 0 < n.factorization p := fun p =>
    (Nat.prime_of_mem_primeFactors p.2).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors p.2)
  let π (k) (p : n.primeFactors) : ZMod (n ^ k) →+* ZMod ((p : ℕ) ^ (n.factorization p * k)) :=
    ZMod.castHom (pow_mul (p : ℕ) _ k ▸ pow_dvd_pow_of_dvd (Nat.ordProj_dvd n p) k) _
  have crt (k) : Function.Bijective (RingHom.pi (π k)) := by
    have h : n ^ k = ∏ p : n.primeFactors, (p : ℕ) ^ (n.factorization p * k) := by
      simp only [pow_mul, Finset.prod_pow, ← Nat.prod_primeFactors_coe_pow_factorization hn]
    let e := (ZMod.ringEquivCongr h).trans (ZMod.prodEquivPi _ fun a b h =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors a.2) (Nat.prime_of_mem_primeFactors b.2)).2
        (Subtype.coe_injective.ne h)).pow _ _)
    rw [RingHom.ext_zmod (RingHom.pi (π k)) e]
    exact e.bijective
  constructor
  · rw [injective_iff_map_eq_zero]
    refine fun x hx => Subtype.ext (funext fun k => (crt k).1 (funext fun p => ?_))
    have hk := Nat.le_mul_of_pos_left k (hv p)
    show π k p (x.1 k) = π k p 0
    rw [← iter x hk, map_zero]
    exact (Ψ_apply x p _ ((π k p).comp (ZMod.castHom _ _))).symm.trans (by simp [hx])
  · intro z
    choose y hy using fun k => (crt k).2 fun p => toZModPow (n.factorization p * k) (z p)
    have key (k m) (p : n.primeFactors) (h : m ≤ n.factorization p * k)
        (g : ZMod (n ^ k) →+* ZMod ((p : ℕ) ^ m)) : g (y k) = toZModPow m (z p) := by
      rw [← PadicInt.cast_toZModPow m _ h, ← congrFun (hy k) p]
      exact cast_eq g ((ZMod.castHom (pow_dvd_pow _ h) _).comp (π k p)) _
    refine ⟨⟨y, funext fun k => (crt k).1 (funext fun p => ?_)⟩,
      funext fun p => ext_of_toZModPow.1 fun m => ?_⟩
    · exact (key (k + 1) _ p (by gcongr; omega)
        ((π k p).comp (ZMod.castHom (pow_dvd_pow n k.le_succ) _))).trans (key k _ p le_rfl (π k p)).symm
    · exact (Ψ_apply _ p m (ZMod.castHom (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors p.2) m) _)).trans
        (key m m p (Nat.le_mul_of_pos_left m (hv p)) _)

abbrev Sol (m n : ℕ) : Set ((k : ℕ) → ZMod (n ^ k)) := {x | IsNAdic n x ∧ ∀ k, x k ^ m = x k}

theorem nt_eq (n : ℕ) : nontrivialSols n = Sol 5 n \ Sol 3 n :=
  Set.ext fun x => ⟨fun ⟨hx, h5, _, h3, _⟩ => ⟨⟨hx, h5⟩, fun h => h3 h.2⟩,
    fun ⟨⟨hx, h5⟩, h3⟩ => ⟨hx, h5, fun h => h3 ⟨hx, fun k => by linear_combination (x k + 1) * h k⟩,
      fun h => h3 ⟨hx, h⟩,
      fun h => h3 ⟨hx, fun k => by linear_combination (x k + 1) * (h5 k - x k * h k)⟩⟩⟩

theorem enc_Sol {n : ℕ} (hn : n ≠ 0) (m : ℕ) (c : ℕ → ℕ)
    (hc : ∀ (p : ℕ) [Fact p.Prime], {w : ℤ_[p] | w ^ m = w}.encard = c p) :
    (Sol m n).encard = ((∏ p ∈ n.primeFactors, c p : ℕ) : ℕ∞) := by
  let e := RingEquiv.ofBijective _ (Ψ_bij hn)
  have h : Sol m n = (fun z => (e.symm z).1) '' Set.univ.pi fun p => {w | w ^ m = w} := by
    ext x
    constructor
    · rintro ⟨hx, hm⟩
      let y : C n := ⟨x, funext hx⟩
      have : y ^ m = y := Subtype.ext (funext hm)
      exact ⟨e y, fun p _ => congrFun (show e y ^ m = e y by rw [← map_pow, this]) p,
        congrArg Subtype.val (e.symm_apply_apply y)⟩
    · rintro ⟨z, hz, rfl⟩
      have : e.symm z ^ m = e.symm z := by
        rw [← map_pow]; exact congrArg _ (funext fun p => hz p trivial)
      exact ⟨congrFun (e.symm z).2, congrFun (congrArg Subtype.val this)⟩
  have inj : Function.Injective fun z => (e.symm z).1 := Subtype.val_injective.comp e.symm.injective
  rw [h, inj.encard_image, Set.encard_pi_eq_prod_encard, Nat.cast_prod,
    ← Finset.prod_coe_sort n.primeFactors]
  exact Finset.prod_congr rfl fun p _ => hc p

section loc

variable {p : ℕ} [Fact p.Prime]

theorem enc_sol3 : {w : ℤ_[p] | w ^ 3 = w}.encard = 3 := by
  refine Set.encard_eq_three.2 ⟨0, 1, -1, by norm_num, by norm_num, by norm_num, Set.ext fun w => ?_⟩
  show w ^ 3 = w ↔ w = 0 ∨ w = 1 ∨ w = -1
  rw [← sub_eq_zero, show w ^ 3 - w = w * (w - 1) * (w + 1) by ring]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

theorem exists_i (h : p % 4 = 1) : ∃ i : ℤ_[p], i ^ 2 = -1 := by
  obtain ⟨c, hc⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective toZMod c
  have key : ∀ x : ℤ_[p], ‖x‖ < 1 ↔ toZMod x = 0 := fun x => by
    rw [← RingHom.mem_ker, ker_toZMod]; exact mem_nonunits.symm
  have h1 : ‖a ^ 2 + 1‖ < 1 := (key _).2 (by simp [sq, ← hc])
  have h2 : ‖2 * a‖ = 1 := by
    refine (PadicInt.norm_le_one _).antisymm (not_lt.1 fun h' => ?_)
    rw [key, map_mul, map_ofNat, mul_eq_zero] at h'
    rcases h' with h' | h'
    · exact Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega) h'
    · simp [h'] at hc
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := p) (F := (Polynomial.X ^ 2 + 1 : Polynomial ℤ_[p])) (a := a)
    (by simpa [one_add_one_eq_two, ← norm_mul, h2] using h1)
  exact ⟨z, by simpa [add_eq_zero_iff_eq_neg] using hz⟩

theorem enc_sol5 : {w : ℤ_[p] | w ^ 5 = w}.encard = ((if p % 4 = 1 then 5 else 3 : ℕ) : ℕ∞) := by
  have : {w : ℤ_[p] | w ^ 5 = w} = {w | w ^ 3 = w} ∪ {w | w ^ 2 = -1} := Set.ext fun w => by
    show w ^ 5 = w ↔ w ^ 3 = w ∨ w ^ 2 = -1
    rw [← sub_eq_zero, show w ^ 5 - w = (w ^ 3 - w) * (w ^ 2 + 1) by ring, mul_eq_zero,
      sub_eq_zero, add_eq_zero_iff_eq_neg]
  rw [this, Set.encard_union_eq, enc_sol3]
  · split_ifs with h
    · obtain ⟨i, hi⟩ := exists_i h
      have : {w : ℤ_[p] | w ^ 2 = -1} = {i, -i} := Set.ext fun w => by
        show w ^ 2 = -1 ↔ w = i ∨ w = -i
        rw [← hi, sq_eq_sq_iff_eq_or_eq_neg]
      rw [this, Set.encard_pair]
      · rfl
      · intro e
        rw [CharZero.eq_neg_self_iff] at e
        norm_num [e] at hi
    · have hp := (Fact.out : p.Prime)
      have : {w : ℤ_[p] | w ^ 2 = -1} = ∅ := Set.eq_empty_of_forall_notMem fun w (hw : w ^ 2 = -1) => by
        rcases hp.eq_two_or_odd with rfl | h2
        · exact (by decide : ∀ t : ZMod (2 ^ 2), t ^ 2 ≠ -1) (toZModPow 2 w)
            (by rw [← map_pow, hw, map_neg, map_one])
        · exact ZMod.exists_sq_eq_neg_one_iff.1 ⟨toZMod w, by rw [← sq, ← map_pow, hw, map_neg, map_one]⟩
            (by omega)
      rw [this, Set.encard_empty]; rfl
  · refine Set.disjoint_left.2 fun w (h3 : w ^ 3 = w) (h2 : w ^ 2 = -1) => ?_
    have : (1 : ℤ_[p]) = -1 := by linear_combination w * h3 + (2 - w ^ 2) * h2
    norm_num at this

end loc

end OMA.P333

section

open OMA.P333 OMA.S_oeis_a333828_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a333828_c2.main :=
  ⟨fun n hn => by
    have hn0 : n ≠ 0 := by omega
    have h5 := enc_Sol hn0 5 (fun p => if p % 4 = 1 then 5 else 3) fun p _ => enc_sol5
    have h3 := enc_Sol hn0 3 (fun _ => 3) fun p _ => enc_sol3
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const] at h5
    rw [Finset.prod_const] at h3
    have sub : Sol 3 n ⊆ Sol 5 n := fun x ⟨hx, h⟩ =>
      ⟨hx, fun k => by linear_combination (x k ^ 2 + 1) * h k⟩
    rw [nt_eq, Set.encard_sdiff sub (Set.finite_of_encard_eq_coe h3), h5, h3, ← ENat.natCast_sub],
  fun n hn x hx => by
    have hn0 : n ≠ 0 := by omega
    rw [nt_eq] at hx ⊢
    obtain ⟨⟨hxa, h5⟩, h3⟩ := hx
    refine ⟨⟨⟨fun k => by simp only [map_neg, hxa k], fun k => by linear_combination -(h5 k)⟩,
      fun ⟨_, h⟩ => h3 ⟨hxa, fun k => by linear_combination -(h k)⟩⟩,
      fun hneg => h3 ⟨hxa, fun k => ?_⟩⟩
    let e := RingEquiv.ofBijective _ (Ψ_bij hn0)
    let y : C n := ⟨x, funext hxa⟩
    have : e y = 0 := funext fun p => CharZero.eq_neg_self_iff.1
      (congrFun ((congrArg e (Subtype.ext hneg.symm : y = -y)).trans (map_neg e y)) p)
    have : x = 0 := congrArg Subtype.val (e.injective (this.trans (map_zero e).symm))
    simp [this]⟩

end
