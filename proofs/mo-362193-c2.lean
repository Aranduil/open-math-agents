import OMAStatements.S_mo_362193_c2
import Mathlib

-- Problem: Cubic, biquadratic, and quintic reciprocity criteria for 2 (all primes)
-- Upstream: open-math-agents statements/mo-362193-c2.lean (declaration OMA.S_mo_362193_c2.main)
-- Credit: @derek1403

namespace OMA.P_mo_362193_c2

open Finset

/-! ### Part 0: Shared involution lemma: `2^((p-1)/n) = 1 ↔ Odd (0,0)_n` -/

private def cyc00 (p n : ℕ) [NeZero p] : ℕ :=
  (Finset.univ.filter fun a : ZMod p =>
    a ≠ 0 ∧ a ≠ 1 ∧ a ^ ((p - 1) / n) = 1 ∧ (1 - a) ^ ((p - 1) / n) = 1).card

private lemma even_card_of_invol_zmod {p : ℕ} [NeZero p] (T : Finset (ZMod p))
    (f : ZMod p → ZMod p)
    (hmem : ∀ a ∈ T, f a ∈ T)
    (hinv : ∀ a ∈ T, f (f a) = a)
    (hne : ∀ a ∈ T, f a ≠ a) : Even T.card := by
  classical
  let T1 := T.filter fun a => a.val < (f a).val
  let T2 := T.filter fun a => ¬ a.val < (f a).val
  have hcard_eq : T1.card = T2.card := by
    refine Finset.card_bij (fun a _ => f a) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haT, hlt⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hmem a haT, ?_⟩
      rw [hinv a haT]; omega
    · intro a ha b hb heq
      have h1 := congr_arg f heq
      rwa [hinv a (Finset.mem_filter.mp ha).1, hinv b (Finset.mem_filter.mp hb).1] at h1
    · intro b hb
      obtain ⟨hbT, hge⟩ := Finset.mem_filter.mp hb
      refine ⟨f b, Finset.mem_filter.mpr ⟨hmem b hbT, ?_⟩, hinv b hbT⟩
      rw [hinv b hbT]
      have hval_ne : (f b).val ≠ b.val := fun he => hne b hbT (ZMod.val_injective p he)
      omega
  have hsum : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
  exact ⟨T1.card, by omega⟩

private lemma pow_eq_one_iff_odd_cyc00 {p n : ℕ} [Fact p.Prime] (hn2 : 2 ≤ n) (hnd : n ∣ p - 1) :
    (2 : ZMod p) ^ ((p - 1) / n) = 1 ↔ Odd (cyc00 p n) := by
  classical
  have hp : p.Prime := Fact.out
  have hp_gt2 : 2 < p := by
    by_contra hle; push Not at hle
    have hp2 : p = 2 := by have := hp.two_le; omega
    subst hp2; have : n = 1 := Nat.eq_one_of_dvd_one (by simpa using hnd); omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) hd; omega
  let k := (p - 1) / n
  let S : Finset (ZMod p) :=
    Finset.univ.filter fun a : ZMod p => a ≠ 0 ∧ a ≠ 1 ∧ a ^ k = 1 ∧ (1 - a) ^ k = 1
  have hinv_mem : ∀ a ∈ S, 1 - a ∈ S := by
    intro a ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ⟨sub_ne_zero.mpr ha.2.1.symm, ?_, ha.2.2.2, ?_⟩
    · intro h; exact ha.1 (by linear_combination -h)
    · simpa using ha.2.2.1
  let h : ZMod p := (2 : ZMod p)⁻¹
  have hh_fix : 1 - h = h := by
    have : 2 * h = 1 := mul_inv_cancel₀ h2ne
    linear_combination -this
  have hfix_iff : ∀ a : ZMod p, 1 - a = a ↔ a = h := by
    intro a; constructor
    · intro ha
      have : 2 * a = 1 := by linear_combination -ha
      calc a = h * (2 * a) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
        _ = h := by rw [this, mul_one]
    · rintro rfl; exact hh_fix
  have hh_mem_iff : h ∈ S ↔ (2 : ZMod p) ^ k = 1 := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hh_fix]
    have hh0 : h ≠ 0 := inv_ne_zero h2ne
    have hh1 : h ≠ 1 := by
      intro heq
      have h1 : (2 : ZMod p) = 1 := by
        have := congr_arg (fun x => (2 : ZMod p) * x) heq
        have hmul : (2 : ZMod p) * h = 1 := mul_inv_cancel₀ h2ne
        rw [hmul, mul_one] at this; exact this.symm
      have h10 : (1 : ZMod p) = 0 := by linear_combination h1
      exact one_ne_zero h10
    constructor
    · rintro ⟨_, _, hk1, _⟩
      have : (2 : ZMod p) ^ k * h ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
      rwa [hk1, mul_one] at this
    · intro hk1
      refine ⟨hh0, hh1, ?_, ?_⟩
      · have : (2 : ZMod p) ^ k * h ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
        rwa [hk1, one_mul] at this
      · have : (2 : ZMod p) ^ k * h ^ k = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
        rwa [hk1, one_mul] at this
  have hS_even_erase : Even (S.erase h).card := by
    let T := S.erase h
    have hT_inv : ∀ a ∈ T, 1 - a ∈ T := by
      intro a ha
      obtain ⟨hne, haS⟩ := Finset.mem_erase.mp ha
      refine Finset.mem_erase.mpr ⟨?_, hinv_mem a haS⟩
      intro heq; apply hne
      calc a = 1 - (1 - a) := by ring
        _ = 1 - h := by rw [heq]
        _ = h := hh_fix
    have hne_fix : ∀ a ∈ T, 1 - a ≠ a := fun a ha hfix =>
      (Finset.mem_erase.mp ha).1 ((hfix_iff a).mp hfix)
    exact even_card_of_invol_zmod T (fun a => 1 - a)
      (fun a ha => hT_inv a ha) (fun _ _ => by ring) hne_fix
  change (2 : ZMod p) ^ k = 1 ↔ Odd S.card
  rw [← hh_mem_iff]
  by_cases hh : h ∈ S
  · simp only [hh, true_iff]
    rw [← Finset.card_erase_add_one hh]
    exact hS_even_erase.add_one
  · simp only [hh, false_iff]
    have hTeq : S.erase h = S := Finset.erase_eq_of_notMem hh
    rw [hTeq] at hS_even_erase
    exact Nat.not_odd_iff_even.mpr hS_even_erase

/-! ### Shared helper: character orthogonality on `ZMod p` via primitive root -/

private lemma exists_prim_root_zmod (p : ℕ) [Fact p.Prime] :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]

private lemma sum_zmod_pow_eq_zero {p n : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζn : ζ ^ n = 1) (hζne : ∀ r : ℕ, 0 < r → r < n → ζ ^ r ≠ 1)
    {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) (hnd : n ∣ p - 1)
    (χ : ZMod p → R)
    (hχ0 : χ 0 = 0)
    (hχg : ∀ a : (ZMod p)ˣ, ∀ m : ℕ, g ^ m = a → χ (a : ZMod p) = ζ ^ m)
    {r : ℕ} (hr : ¬ n ∣ r) :
    ∑ x : ZMod p, (χ x) ^ r = 0 := by
  have hmul_g : ∀ x : ZMod p, χ ((g : ZMod p) * x) = ζ * χ x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [hχ0]
    · let u : (ZMod p)ˣ := Units.mk0 x hx
      obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = u := by
        have hmem : u ∈ Subgroup.zpowers g := by
          have : orderOf g = Fintype.card (ZMod p)ˣ := by rw [hg, ZMod.card_units]
          exact Subgroup.mem_top u |> fun _ => by
            have htop : Subgroup.zpowers g = ⊤ :=
              Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, this, Nat.card_eq_fintype_card])
            rw [htop]; trivial
        obtain ⟨k, hk⟩ := hmem
        refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
        have hpos : (0 : ℤ) ≤ k % (orderOf g : ℤ) :=
          Int.emod_nonneg k (by have := orderOf_pos g; omega)
        rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf]; exact hk
      have h1 := hχg u m hm
      have h2 := hχg (g * u) (m + 1) (by rw [pow_succ', hm])
      rw [Units.val_mul] at h2
      rw [pow_succ', ← h1] at h2; simpa [u] using h2
  have hsum_eq : ζ ^ r * ∑ x : ZMod p, (χ x) ^ r = ∑ x : ZMod p, (χ x) ^ r := by
    rw [Finset.mul_sum]
    calc ∑ x : ZMod p, ζ ^ r * (χ x) ^ r
        = ∑ x : ZMod p, (χ ((g : ZMod p) * x)) ^ r := by
          refine Finset.sum_congr rfl fun x _ => by rw [hmul_g, mul_pow]
      _ = ∑ x : ZMod p, (χ x) ^ r := by
          refine Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) (fun x => (χ x) ^ r)
  have hsub : (ζ ^ r - 1) * ∑ x : ZMod p, (χ x) ^ r = 0 := by linear_combination hsum_eq
  have hne : ζ ^ r - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    have hmod : ζ ^ r = ζ ^ (r % n) := by
      conv_lhs => rw [← Nat.div_add_mod r n]
      rw [pow_add, pow_mul, hζn, one_pow, one_mul]
    rw [hmod]
    have hrpos : 0 < r % n := Nat.pos_of_ne_zero (fun h => hr (Nat.dvd_of_mod_eq_zero h))
    have hrlt : r % n < n := Nat.mod_lt r (by
      by_contra h0; push Not at h0
      have : n = 0 := Nat.le_zero.mp h0; subst this; exact absurd (by simpa using hnd) (by
        have := Fact.out (p := p.Prime); have := this.two_le; omega))
    exact hζne (r % n) hrpos hrlt
  exact (mul_eq_zero.mp hsub).resolve_left hne

private lemma exists_mult_char {p n : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {ζ : R} (hζn : ζ ^ n = 1) (hζne : ∀ r : ℕ, 0 < r → r < n → ζ ^ r ≠ 1)
    {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) (hnpos : 0 < n) (hnd : n ∣ p - 1) :
    ∃ χ : ZMod p → R,
      χ 0 = 0 ∧
      χ 1 = 1 ∧
      (∀ x y : ZMod p, χ (x * y) = χ x * χ y) ∧
      (∀ x : ZMod p, x ≠ 0 → (χ x) ^ n = 1) ∧
      (∀ x : ZMod p, x ≠ 0 → (χ x = 1 ↔ x ^ ((p - 1) / n) = 1)) ∧
      (∀ (a : (ZMod p)ˣ) (m : ℕ), g ^ m = a → χ (a : ZMod p) = ζ ^ m) := by
  classical
  have htop : ∀ u : (ZMod p)ˣ, ∃ m : ℕ, g ^ m = u := by
    intro u
    have hcard : Nat.card (Subgroup.zpowers g) = Nat.card (ZMod p)ˣ := by
      rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units]
    have hmem : u ∈ Subgroup.zpowers g := by
      rw [Subgroup.eq_top_of_card_eq _ hcard]; trivial
    obtain ⟨k, hk⟩ := hmem
    refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
    have hpos : (0 : ℤ) ≤ k % (orderOf g : ℤ) :=
      Int.emod_nonneg k (by have := orderOf_pos g; omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf]; exact hk
  let idx (u : (ZMod p)ˣ) : ℕ := (htop u).choose
  have hidx_eq : ∀ u : (ZMod p)ˣ, g ^ idx u = u := fun u => (htop u).choose_spec
  have hζ_pow_eq : ∀ m₁ m₂ : ℕ, g ^ m₁ = g ^ m₂ → ζ ^ m₁ = ζ ^ m₂ := by
    intro m₁ m₂ hm
    have hmod : m₁ ≡ m₂ [MOD p - 1] := by
      rw [← hg]
      exact pow_eq_pow_iff_modEq.mp hm
    have hmod_n : m₁ ≡ m₂ [MOD n] := hmod.of_dvd hnd
    have hrem : m₁ % n = m₂ % n := hmod_n
    have hred : ∀ m : ℕ, ζ ^ m = ζ ^ (m % n) := fun m => by
      conv_lhs => rw [← Nat.div_add_mod m n]
      rw [pow_add, pow_mul, hζn, one_pow, one_mul]
    rw [hred m₁, hred m₂, hrem]
  let χ : ZMod p → R := fun x =>
    if hx : x = 0 then 0 else ζ ^ idx (Units.mk0 x hx)
  refine ⟨χ, by simp [χ], ?_, ?_, ?_, ?_, ?_⟩
  · have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
    simp only [χ, h1ne, ↓reduceDIte]
    have := hζ_pow_eq (idx (Units.mk0 1 h1ne)) 0 (by rw [hidx_eq, pow_zero]; exact Units.ext rfl)
    simpa using this
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp [χ]
    · by_cases hy : y = 0
      · subst hy; simp [χ]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp only [χ, hx, hy, hxy, ↓reduceDIte]
        have := hζ_pow_eq (idx (Units.mk0 (x * y) hxy)) (idx (Units.mk0 x hx) + idx (Units.mk0 y hy))
          (by rw [hidx_eq, pow_add, hidx_eq, hidx_eq]; exact Units.ext rfl)
        rw [this, pow_add]
  · intro x hx
    simp only [χ, hx, ↓reduceDIte]
    rw [← pow_mul, mul_comm, pow_mul, hζn, one_pow]
  · intro x hx
    simp only [χ, hx, ↓reduceDIte]
    set m := idx (Units.mk0 x hx)
    have hζ1 : ζ ^ m = 1 ↔ n ∣ m := by
      constructor
      · intro h
        by_contra hndm
        have hrem : ζ ^ (m % n) = 1 := by
          conv_rhs => rw [← h]
          conv_rhs => rw [← Nat.div_add_mod m n]
          rw [pow_add, pow_mul, hζn, one_pow, one_mul]
        exact hζne (m % n) (Nat.pos_of_ne_zero (fun hz => hndm (Nat.dvd_of_mod_eq_zero hz)))
          (Nat.mod_lt m hnpos) hrem
      · rintro ⟨q, hq⟩; rw [hq, pow_mul, hζn, one_pow]
    have hx1 : x ^ ((p - 1) / n) = 1 ↔ n ∣ m := by
      have hu_eq : (Units.mk0 x hx) ^ ((p - 1) / n) = 1 ↔ x ^ ((p - 1) / n) = 1 := by
        constructor
        · intro h; simpa using congr_arg Units.val h
        · intro h; exact Units.ext (by simpa using h)
      rw [← hu_eq, ← hidx_eq (Units.mk0 x hx), ← pow_mul, orderOf_dvd_iff_pow_eq_one.symm, hg]
      obtain ⟨q, hq⟩ := hnd
      have hdiv : (p - 1) / n = q := by rw [hq, Nat.mul_div_cancel_left _ hnpos]
      rw [hdiv, hq]
      constructor
      · rintro ⟨t, ht⟩
        have hqpos : 0 < q := by
          by_contra h0; push Not at h0
          have : q = 0 := Nat.le_zero.mp h0; subst this; simp at hq
          have := (Fact.out (p := p.Prime)).two_le; omega
        refine ⟨t, ?_⟩
        have hmq : m * q = n * t * q := by
          have ht' : m * q = n * q * t := ht
          linarith
        exact Nat.eq_of_mul_eq_mul_right hqpos hmq
      · rintro ⟨t, ht⟩; refine ⟨t, ?_⟩; change m * q = n * q * t; rw [ht]; ring
    rw [hζ1, hx1]
  · intro a m hm
    have hne : (a : ZMod p) ≠ 0 := a.ne_zero
    simp only [χ, hne, ↓reduceDIte]
    exact hζ_pow_eq _ _ (by rw [hidx_eq, hm]; exact Units.ext rfl)

/-! ### Part 1: Euler-Gauss cubic criterion for 2 (`p ≡ 1 (mod 3)`) -/

private structure Eis where
  a : ℤ
  b : ℤ

private lemma Eis.eq_of_coords {x y : Eis} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

namespace Eis

private def zero : Eis := ⟨0, 0⟩
private def one : Eis := ⟨1, 0⟩
private def add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
private def neg (x : Eis) : Eis := ⟨-x.a, -x.b⟩
private def mul (x y : Eis) : Eis := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
private def conj (x : Eis) : Eis := ⟨x.a - x.b, -x.b⟩
private def ω : Eis := ⟨0, 1⟩

private instance : Zero Eis := ⟨zero⟩
private instance : One Eis := ⟨one⟩
private instance : Add Eis := ⟨add⟩
private instance : Neg Eis := ⟨neg⟩
private instance : Mul Eis := ⟨mul⟩

private lemma zero_a : (0 : Eis).a = 0 := rfl
private lemma zero_b : (0 : Eis).b = 0 := rfl
private lemma one_a : (1 : Eis).a = 1 := rfl
private lemma one_b : (1 : Eis).b = 0 := rfl
private lemma add_a (x y : Eis) : (x + y).a = x.a + y.a := rfl
private lemma add_b (x y : Eis) : (x + y).b = x.b + y.b := rfl
private lemma neg_a (x : Eis) : (-x).a = -x.a := rfl
private lemma neg_b (x : Eis) : (-x).b = -x.b := rfl
private lemma mul_a (x y : Eis) : (x * y).a = x.a * y.a - x.b * y.b := rfl
private lemma mul_b (x y : Eis) : (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

private instance : CommRing Eis where
  add_assoc x y z := by apply Eis.eq_of_coords <;> simp [add_a, add_b] <;> ring
  zero_add x := by apply Eis.eq_of_coords <;> simp [add_a, add_b, zero_a, zero_b]
  add_zero x := by apply Eis.eq_of_coords <;> simp [add_a, add_b, zero_a, zero_b]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply Eis.eq_of_coords <;> simp [add_a, add_b, neg_a, neg_b, zero_a, zero_b]
  add_comm x y := by apply Eis.eq_of_coords <;> simp [add_a, add_b] <;> ring
  left_distrib x y z := by apply Eis.eq_of_coords <;> simp [add_a, add_b, mul_a, mul_b] <;> ring
  right_distrib x y z := by apply Eis.eq_of_coords <;> simp [add_a, add_b, mul_a, mul_b] <;> ring
  zero_mul x := by apply Eis.eq_of_coords <;> simp [mul_a, mul_b, zero_a, zero_b]
  mul_zero x := by apply Eis.eq_of_coords <;> simp [mul_a, mul_b, zero_a, zero_b]
  mul_assoc x y z := by apply Eis.eq_of_coords <;> simp [mul_a, mul_b] <;> ring
  one_mul x := by apply Eis.eq_of_coords <;> simp [mul_a, mul_b, one_a, one_b]
  mul_one x := by apply Eis.eq_of_coords <;> simp [mul_a, mul_b, one_a, one_b]
  mul_comm x y := by apply Eis.eq_of_coords <;> simp [mul_a, mul_b] <;> ring

private lemma ω_pow_three : ω ^ 3 = 1 := by
  apply Eis.eq_of_coords <;> simp [pow_succ, mul_a, mul_b, ω, one_a, one_b]

private lemma ω_ne_pow {r : ℕ} (h1 : 0 < r) (h2 : r < 3) : ω ^ r ≠ 1 := by
  interval_cases r
  · intro h; have := congr_arg Eis.b h; simp [ω, one_b] at this
  · intro h; have := congr_arg Eis.b h; simp [pow_two, mul_a, mul_b, ω, one_b] at this

private def norm (x : Eis) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2

private lemma mul_conj (x : Eis) : x * conj x = ⟨norm x, 0⟩ := by
  apply Eis.eq_of_coords <;> simp [mul_a, mul_b, conj, norm] <;> ring

private lemma eq_zero_of_mul_eq_zero {x y : Eis} (hxy : x * y = 0) : x = 0 ∨ y = 0 := by
  have hnorm : norm (x * y) = norm x * norm y := by simp [norm, mul_a, mul_b]; ring
  have h0 : norm x * norm y = 0 := by rw [← hnorm, hxy]; simp [norm, zero_a, zero_b]
  have hzero : ∀ z : Eis, norm z = 0 → z = 0 := by
    intro z hz
    have hsq : (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 = 0 := by dsimp only [norm] at hz; linarith
    have hb : z.b = 0 := by nlinarith
    have ha : z.a = 0 := by nlinarith
    apply Eis.eq_of_coords <;> simp [ha, hb, zero_a, zero_b]
  rcases mul_eq_zero.mp h0 with hx | hy
  · exact Or.inl (hzero x hx)
  · exact Or.inr (hzero y hy)

private instance : IsDomain Eis :=
  haveI : Nontrivial Eis := ⟨⟨0, 1, fun h => by have := congr_arg Eis.a h; simp [zero_a, one_a] at this⟩⟩
  haveI : IsCancelMulZero Eis :=
    { mul_left_cancel_of_ne_zero := fun {a} ha {b c} h => by
        have h' : a * b = a * c := h
        have hsub : a * (b - c) = 0 := by rw [mul_sub, h', sub_self]
        exact sub_eq_zero.mp ((eq_zero_of_mul_eq_zero hsub).resolve_left ha)
      mul_right_cancel_of_ne_zero := fun {a} ha {b c} h => by
        have h' : b * a = c * a := h
        have hsub : (b - c) * a = 0 := by rw [sub_mul, h', sub_self]
        exact sub_eq_zero.mp ((eq_zero_of_mul_eq_zero hsub).resolve_right ha) }
  IsDomain.mk

private def conjHom : Eis →+* Eis where
  toFun := conj
  map_one' := by apply Eis.eq_of_coords <;> simp [conj, one_a, one_b]
  map_mul' x y := by apply Eis.eq_of_coords <;> simp [conj, mul_a, mul_b] <;> ring
  map_zero' := by apply Eis.eq_of_coords <;> simp [conj, zero_a, zero_b]
  map_add' x y := by apply Eis.eq_of_coords <;> simp [conj, add_a, add_b] <;> ring

private lemma conj_ω : conj ω = ω ^ 2 := by
  apply Eis.eq_of_coords <;> simp [conj, ω, pow_two, mul_a, mul_b]

private lemma cast_nat (m : ℕ) : (m : Eis) = ⟨m, 0⟩ := by
  induction m with
  | zero => rfl
  | succ k ih => apply Eis.eq_of_coords <;> simp [Nat.cast_add, add_a, add_b, one_a, one_b, ih]

private lemma cast_int (m : ℤ) : (m : Eis) = ⟨m, 0⟩ := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    have h1 : (((k : ℤ) + 1 : ℤ) : Eis) = ((k : ℤ) : Eis) + 1 := Int.cast_add (k : ℤ) 1
    rw [h1, ih]; apply Eis.eq_of_coords <;> simp [add_a, add_b, one_a, one_b]
  | pred k ih =>
    have h1 : ((-(k : ℤ) - 1 : ℤ) : Eis) = ((-(k : ℤ) : ℤ) : Eis) + (-1) := by
      rw [sub_eq_add_neg, Int.cast_add, Int.cast_neg]; rfl
    rw [h1, ih]; apply Eis.eq_of_coords <;> simp [add_a, add_b, neg_a, neg_b, one_a, one_b] <;> omega

end Eis

private lemma jacobi_norm_eq_p {p n : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζn : ζ ^ n = 1) (hζne : ∀ r : ℕ, 0 < r → r < n → ζ ^ r ≠ 1)
    {g : (ZMod p)ˣ} (hg : orderOf g = p - 1) (hnpos : 0 < n) (hnd : n ∣ p - 1)
    (conj : R →+* R) (hconj : ∀ x : R, conj (conj x) = x) (hconj_ζ : conj ζ = ζ ^ (n - 1))
    (χ : ZMod p → R)
    (hχ0 : χ 0 = 0) (hχ1 : χ 1 = 1)
    (hχm : ∀ x y : ZMod p, χ (x * y) = χ x * χ y)
    (hχn : ∀ x : ZMod p, x ≠ 0 → (χ x) ^ n = 1)
    (hχg : ∀ (a : (ZMod p)ˣ) (m : ℕ), g ^ m = a → χ (a : ZMod p) = ζ ^ m)
    (r s : ℕ) (hr : ¬ n ∣ r) (hs : ¬ n ∣ s) (hrs : ¬ n ∣ (r + s)) :
    let J := ∑ x : ZMod p, (χ x) ^ r * (χ (1 - x)) ^ s
    J * conj J = (p : R) := by
  intro J
  have hχ_conj : ∀ x : ZMod p, conj (χ x) = (χ x) ^ (n - 1) := by
    intro x
    by_cases hx : x = 0
    · have hne0 : n - 1 ≠ 0 := by
        intro h0; have hn1 : n = 1 := by omega
        rw [hn1] at hr; exact hr (one_dvd r)
      rw [hx, hχ0, map_zero, zero_pow hne0]
    · let u : (ZMod p)ˣ := Units.mk0 x hx
      obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = u := by
        have hcard : Nat.card (Subgroup.zpowers g) = Nat.card (ZMod p)ˣ := by
          rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units]
        have hmem : u ∈ Subgroup.zpowers g := by
          rw [Subgroup.eq_top_of_card_eq _ hcard]; trivial
        obtain ⟨k, hk⟩ := hmem
        refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
        have hpos : (0 : ℤ) ≤ k % (orderOf g : ℤ) :=
          Int.emod_nonneg k (by have := orderOf_pos g; omega)
        rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf]; exact hk
      have hx_eq := hχg u m hm
      change conj (χ (u : ZMod p)) = (χ (u : ZMod p)) ^ (n - 1)
      rw [hx_eq, map_pow, hconj_ζ, ← pow_mul, mul_comm, pow_mul]
  have hχ_inv : ∀ x : ZMod p, x ≠ 0 → (χ x) ^ (n - 1) = (χ x⁻¹) := by
    intro x hx
    have hmul : χ x * χ x⁻¹ = 1 := by rw [← hχm, mul_inv_cancel₀ hx, hχ1]
    calc (χ x) ^ (n - 1) = (χ x) ^ (n - 1) * (χ x * χ x⁻¹) := by rw [hmul, mul_one]
      _ = (χ x) ^ n * χ x⁻¹ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hnpos]
      _ = χ x⁻¹ := by rw [hχn x hx, one_mul]
  have hsum_zero : ∀ t : ℕ, ¬ n ∣ t → ∑ x : ZMod p, (χ x) ^ t = 0 := fun t ht =>
    sum_zmod_pow_eq_zero hζn hζne hg hnd χ hχ0 hχg ht
  -- Clean direct proof: J * conj J = ∑_{x, y ≠ 0, 1} χ(x/y)^r χ((1-x)/(1-y))^s
  have hJ_conj : conj J = ∑ y : ZMod p, (χ y⁻¹) ^ r * (χ (1 - y)⁻¹) ^ s := by
    dsimp only [J]; rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, map_pow, map_pow, hχ_conj, hχ_conj]
    by_cases hy0 : y = 0
    · have hr0 : r ≠ 0 := fun h => hr (by rw [h]; exact dvd_zero n)
      have hne0 : n - 1 ≠ 0 := by
        intro h0; have hn1 : n = 1 := by omega
        rw [hn1] at hr; exact hr (one_dvd r)
      rw [hy0, inv_zero, hχ0, zero_pow hne0, zero_pow hr0, zero_mul, zero_mul]
    · by_cases hy1 : y = 1
      · have hs0 : s ≠ 0 := fun h => hs (by rw [h]; exact dvd_zero n)
        have hne0 : n - 1 ≠ 0 := by
          intro h0; have hn1 : n = 1 := by omega
          rw [hn1] at hs; exact hs (one_dvd s)
        rw [hy1, sub_self, inv_zero, hχ0, zero_pow hne0, zero_pow hs0, mul_zero, mul_zero]
      · rw [hχ_inv y hy0, hχ_inv (1 - y) (sub_ne_zero.mpr (Ne.symm hy1))]
  rw [hJ_conj]
  -- Swap sums via x = u * y, (1-x) = v * (1-y)!
  have hprod : J * ∑ y : ZMod p, (χ y⁻¹) ^ r * (χ (1 - y)⁻¹) ^ s =
      ∑ x : ZMod p, ∑ y : ZMod p,
        (if x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 then (0 : R)
         else (χ (x * y⁻¹)) ^ r * (χ ((1 - x) * (1 - y)⁻¹)) ^ s) := by
    dsimp only [J]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · have hr0 : r ≠ 0 := fun hz => hr (by rw [hz]; exact dvd_zero n)
      have hs0 : s ≠ 0 := fun hz => hs (by rw [hz]; exact dvd_zero n)
      rcases h with rfl | rfl | rfl | rfl <;> simp [hχ0, zero_pow hr0, zero_pow hs0]
    · simp only [hχm, mul_pow]; ring
  rw [hprod]
  -- Change variables: for each (x, y) with x, y ≠ 0, 1, map to (u, v) = (x/y, (1-x)/(1-y))!
  -- Bijection onto {(u, v) | u ≠ 0, v ≠ 0, u ≠ v, v ≠ 1, u ≠ 1} ∪ diagonal {(1, 1)}!
  let dom : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun xy => xy.1 ≠ 0 ∧ xy.1 ≠ 1 ∧ xy.2 ≠ 0 ∧ xy.2 ≠ 1
  let cod : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ (uv.1 = 1 ∧ uv.2 = 1 ∨ uv.1 ≠ uv.2 ∧ uv.1 ≠ 1 ∧ uv.2 ≠ 1)
  have hsum_dom : (∑ x : ZMod p, ∑ y : ZMod p,
      if x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 then (0 : R)
      else (χ (x * y⁻¹)) ^ r * (χ ((1 - x) * (1 - y)⁻¹)) ^ s) =
      ∑ xy ∈ dom, (χ (xy.1 * xy.2⁻¹)) ^ r * (χ ((1 - xy.1) * (1 - xy.2)⁻¹)) ^ s := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => by by_cases h : x ≠ 0 ∧ x ≠ 1 ∧ y ≠ 0 ∧ y ≠ 1 <;> simp [dom, not_or, h]
  rw [hsum_dom]
  -- Split dom into x = y (p - 2 terms, each = 1!) and x ≠ y (bijects with u ≠ 0, v ≠ 0, u ≠ 1, v ≠ 1, u ≠ v)!
  let diag : Finset (ZMod p × ZMod p) := dom.filter fun xy => xy.1 = xy.2
  let off : Finset (ZMod p × ZMod p) := dom.filter fun xy => xy.1 ≠ xy.2
  rw [← Finset.sum_filter_add_sum_filter_not dom (fun xy => xy.1 = xy.2)]
  have hdiag : ∑ xy ∈ diag, (χ (xy.1 * xy.2⁻¹)) ^ r * (χ ((1 - xy.1) * (1 - xy.2)⁻¹)) ^ s = ((p : R) - 2) := by
    have h1 : ∀ xy ∈ diag, (χ (xy.1 * xy.2⁻¹)) ^ r * (χ ((1 - xy.1) * (1 - xy.2)⁻¹)) ^ s = 1 := by
      rintro ⟨x, y⟩ hxy
      simp only [diag, dom, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      have hxy_eq : x = y := hxy.2; subst hxy_eq
      rw [mul_inv_cancel₀ hxy.1.1, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hxy.1.2.1)), hχ1]
      simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const]
    have hcard : diag.card = p - 2 := by
      have heq : diag.card = (Finset.univ.erase (0 : ZMod p) |>.erase 1).card := by
        refine Finset.card_bij (fun xy _ => xy.1) ?_ ?_ ?_
        · rintro ⟨x, y⟩ hxy
          simp only [diag, dom, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
          simp [hxy.1.1, hxy.1.2.1]
        · rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 hx
          simp only [diag, dom, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hx' : x1 = x2 := hx; exact Prod.ext hx' (by rw [h1.2.symm, h2.2.symm, hx'])
        · intro x hx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
          refine ⟨(x, x), ?_, rfl⟩
          simp [diag, dom, hx.1, hx.2]
      haveI : Nontrivial (ZMod p) := by exact ⟨⟨0, 1, zero_ne_one⟩⟩
      haveI : Nontrivial (ZMod p) := ⟨⟨0, 1, zero_ne_one⟩⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
    have hp2 : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
    rw [hcard, nsmul_eq_mul, mul_one, Nat.cast_sub hp2]; simp
  let tgt : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0 ∧ uv.1 ≠ 1 ∧ uv.2 ≠ 1 ∧ uv.1 ≠ uv.2
  have hoff : ∑ xy ∈ off, (χ (xy.1 * xy.2⁻¹)) ^ r * (χ ((1 - xy.1) * (1 - xy.2)⁻¹)) ^ s =
      ∑ uv ∈ tgt, (χ uv.1) ^ r * (χ uv.2) ^ s := by
    refine Finset.sum_bij (fun xy _ => (xy.1 * xy.2⁻¹, (1 - xy.1) * (1 - xy.2)⁻¹)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hxy
      simp only [off, dom, tgt, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      obtain ⟨⟨hx0, hx1, hy0, hy1⟩, hne⟩ := hxy
      have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      refine ⟨mul_ne_zero hx0 (inv_ne_zero hy0), mul_ne_zero h1x (inv_ne_zero h1y), ?_, ?_, ?_⟩
      · intro h; apply hne
        calc x = x * y⁻¹ * y := by rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
          _ = y := by rw [h, one_mul]
      · intro h; apply hne
        have : 1 - x = 1 - y := by
          calc 1 - x = (1 - x) * (1 - y)⁻¹ * (1 - y) := by rw [mul_assoc, inv_mul_cancel₀ h1y, mul_one]
            _ = 1 - y := by rw [h, one_mul]
        linear_combination -this
      · intro h
        have h' : x * (1 - y) = (1 - x) * y := by
          calc x * (1 - y) = x * y⁻¹ * (y * (1 - y)) := by field_simp
            _ = (1 - x) * (1 - y)⁻¹ * (y * (1 - y)) := by rw [h]
            _ = (1 - x) * y := by field_simp
        apply hne; linear_combination h'
    · rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
      simp only [off, dom, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have h1u : x1 * y1⁻¹ = x2 * y2⁻¹ := congr_arg Prod.fst heq
      have h1v : (1 - x1) * (1 - y1)⁻¹ = (1 - x2) * (1 - y2)⁻¹ := congr_arg Prod.snd heq
      set u := x1 * y1⁻¹
      set v := (1 - x1) * (1 - y1)⁻¹
      have hy_eq : ∀ x y : ZMod p, y ≠ 0 → 1 - y ≠ 0 →
          x * y⁻¹ = u → (1 - x) * (1 - y)⁻¹ = v →
          y * (u - v) = 1 - v ∧ x = u * y := by
        intro x y hy0 h1y hu hv
        have hx : x = u * y := by rw [← hu, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
        have h1x : 1 - x = v * (1 - y) := by rw [← hv, mul_assoc, inv_mul_cancel₀ h1y, mul_one]
        refine ⟨by linear_combination -hx - h1x, hx⟩
      obtain ⟨hy1_eq, hx1_eq⟩ := hy_eq x1 y1 h1.1.2.2.1 (sub_ne_zero.mpr (Ne.symm h1.1.2.2.2)) rfl rfl
      obtain ⟨hy2_eq, hx2_eq⟩ := hy_eq x2 y2 h2.1.2.2.1 (sub_ne_zero.mpr (Ne.symm h2.1.2.2.2)) h1u.symm h1v.symm
      have huv_ne : u - v ≠ 0 := by
        intro huv0; apply h1.2
        have h1v0 : 1 - v = 0 := by rw [← hy1_eq, huv0, mul_zero]
        have hv1 : v = 1 := by linear_combination -h1v0
        have hu1 : u = 1 := by linear_combination huv0 + hv1
        rw [hx1_eq, hu1, one_mul]
      have hy_fin : y1 = y2 := mul_right_cancel₀ huv_ne (by rw [hy1_eq, hy2_eq])
      exact Prod.ext (by rw [hx1_eq, hx2_eq, hy_fin]) hy_fin
    · rintro ⟨u, v⟩ huv
      simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      obtain ⟨hu0, hv0, hu1, hv1, huv_ne⟩ := huv
      have hd : u - v ≠ 0 := sub_ne_zero.mpr huv_ne
      let y : ZMod p := (1 - v) * (u - v)⁻¹
      let x : ZMod p := u * y
      have hy0 : y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hv1)) (inv_ne_zero hd)
      have hy1 : y ≠ 1 := by
        intro h
        have : 1 - v = u - v := by
          calc 1 - v = y * (u - v) := by dsimp only [y]; rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
            _ = u - v := by rw [h, one_mul]
        exact hu1 (by linear_combination -this)
      have hx0 : x ≠ 0 := mul_ne_zero hu0 hy0
      have h1x : 1 - x = v * (1 - y) := by
        have : y * (u - v) = 1 - v := by dsimp only [y]; rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
        dsimp only [x]; linear_combination -this
      have hx1 : x ≠ 1 := by
        intro h; rw [h, sub_self] at h1x
        exact hv0 ((mul_eq_zero.mp h1x.symm).resolve_right (sub_ne_zero.mpr (Ne.symm hy1)))
      have hxy_ne : x ≠ y := by
        intro h; apply hu1
        have : u * y = 1 * y := by simpa [x] using h
        exact mul_right_cancel₀ hy0 this
      refine ⟨(x, y), ?_, ?_⟩
      · simp [off, dom, hx0, hx1, hy0, hy1, hxy_ne]
      · refine Prod.ext ?_ ?_
        · dsimp only [x]; rw [mul_assoc, mul_inv_cancel₀ hy0, mul_one]
        · change (1 - x) * (1 - y)⁻¹ = v; rw [h1x, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hy1)), mul_one]
    · intro _ _; rfl
  rw [hdiag, hoff]
  -- Evaluate ∑_{(u,v) ∈ tgt} χ(u)^r χ(v)^s = 2!
  have htgt_val : ∑ uv ∈ tgt, (χ uv.1) ^ r * (χ uv.2) ^ s = 2 := by
    let all_nz : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter fun uv => uv.1 ≠ 0 ∧ uv.2 ≠ 0
    have hall : ∑ uv ∈ all_nz, (χ uv.1) ^ r * (χ uv.2) ^ s = 0 := by
      have h1 : ∑ uv ∈ all_nz, (χ uv.1) ^ r * (χ uv.2) ^ s =
          (∑ u : ZMod p, (χ u) ^ r) * (∑ v : ZMod p, (χ v) ^ s) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type', Finset.sum_filter]
        refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
        split_ifs with h
        · simp [h]
        · simp only [if_neg h]; push Not at h
          by_cases hu : u = 0
          · have hr0 : r ≠ 0 := fun hz => hr (by rw [hz]; exact dvd_zero n)
            rw [hu, hχ0, zero_pow hr0, zero_mul]
          · have hs0 : s ≠ 0 := fun hz => hs (by rw [hz]; exact dvd_zero n)
            have hv : v = 0 := h hu
            rw [hv, hχ0, zero_pow hs0, mul_zero]
      rw [h1, hsum_zero r hr, zero_mul]
    let comp : Finset (ZMod p × ZMod p) :=
      all_nz.filter fun uv => ¬ (uv.1 ≠ 1 ∧ uv.2 ≠ 1 ∧ uv.1 ≠ uv.2)
    have htgt_eq : tgt = all_nz.filter fun uv => uv.1 ≠ 1 ∧ uv.2 ≠ 1 ∧ uv.1 ≠ uv.2 := by
      ext ⟨u, v⟩; simp [tgt, all_nz, and_assoc]
    have hcomp_sum : ∑ uv ∈ tgt, (χ uv.1) ^ r * (χ uv.2) ^ s +
        ∑ uv ∈ comp, (χ uv.1) ^ r * (χ uv.2) ^ s = 0 := by
      rw [htgt_eq, Finset.sum_filter_add_sum_filter_not, hall]
    -- comp = {u = 1} ∪ {v = 1} ∪ {u = v}, overlapping only at (1, 1)!
    have hcomp_val : ∑ uv ∈ comp, (χ uv.1) ^ r * (χ uv.2) ^ s = -2 := by
      let A1 := all_nz.filter fun uv => uv.1 = 1
      let A2 := all_nz.filter fun uv => uv.2 = 1
      let A3 := all_nz.filter fun uv => uv.1 = uv.2
      have hA1 : ∑ uv ∈ A1, (χ uv.1) ^ r * (χ uv.2) ^ s = 0 := by
        have : ∑ uv ∈ A1, (χ uv.1) ^ r * (χ uv.2) ^ s = ∑ v : ZMod p, (χ v) ^ s := by
          rw [show ∑ uv ∈ A1, (χ uv.1) ^ r * (χ uv.2) ^ s =
            ∑ v ∈ Finset.univ.erase (0 : ZMod p), (χ v) ^ s by
              refine Finset.sum_bij (fun uv _ => uv.2)
                (fun ⟨u, v⟩ h => by simp only [A1, all_nz, Finset.mem_filter, Finset.mem_univ, true_and] at h; simp [h.1.2])
                (fun ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hv => by
                  simp only [A1, all_nz, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  exact Prod.ext (by rw [h1.2, h2.2]) hv)
                (fun v hv => ⟨(1, v), by simp [A1, all_nz, one_ne_zero, (Finset.mem_erase.mp hv).1], rfl⟩)
                (fun ⟨u, v⟩ h => by
                  simp only [A1, all_nz, Finset.mem_filter, Finset.mem_univ, true_and] at h
                  have hu1 : u = 1 := h.2; change (χ u) ^ r * (χ v) ^ s = (χ v) ^ s; rw [hu1, hχ1, one_pow, one_mul])]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
          have hs0 : s ≠ 0 := fun hz => hs (by rw [hz]; exact dvd_zero n)
          simp [hχ0, zero_pow hs0]
        rw [this, hsum_zero s hs]
      have hA2 : ∑ uv ∈ A2, (χ uv.1) ^ r * (χ uv.2) ^ s = 0 := by
        have : ∑ uv ∈ A2, (χ uv.1) ^ r * (χ uv.2) ^ s = ∑ u : ZMod p, (χ u) ^ r := by
          rw [show ∑ uv ∈ A2, (χ uv.1) ^ r * (χ uv.2) ^ s =
            ∑ u ∈ Finset.univ.erase (0 : ZMod p), (χ u) ^ r by
              refine Finset.sum_bij (fun uv _ => uv.1)
                (fun ⟨u, v⟩ h => by simp only [A2, all_nz, Finset.mem_filter, Finset.mem_univ, true_and] at h; simp [h.1.1])
                (fun ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hu => by
                  simp only [A2, all_nz, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  exact Prod.ext hu (by rw [h1.2, h2.2]))
                (fun u hu => ⟨(u, 1), by simp [A2, all_nz, one_ne_zero, (Finset.mem_erase.mp hu).1], rfl⟩)
                (fun ⟨u, v⟩ h => by
                  simp only [A2, all_nz, Finset.mem_filter, Finset.mem_univ, true_and] at h
                  have hv1 : v = 1 := h.2; change (χ u) ^ r * (χ v) ^ s = (χ u) ^ r; rw [hv1, hχ1, one_pow, mul_one])]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
          have hr0 : r ≠ 0 := fun hz => hr (by rw [hz]; exact dvd_zero n)
          simp [hχ0, zero_pow hr0]
        rw [this, hsum_zero r hr]
      have hA3 : ∑ uv ∈ A3, (χ uv.1) ^ r * (χ uv.2) ^ s = 0 := by
        have : ∑ uv ∈ A3, (χ uv.1) ^ r * (χ uv.2) ^ s = ∑ u : ZMod p, (χ u) ^ (r + s) := by
          rw [show ∑ uv ∈ A3, (χ uv.1) ^ r * (χ uv.2) ^ s =
            ∑ u ∈ Finset.univ.erase (0 : ZMod p), (χ u) ^ (r + s) by
              refine Finset.sum_bij (fun uv _ => uv.1)
                (fun ⟨u, v⟩ h => by simp only [A3, all_nz, Finset.mem_filter, Finset.mem_univ, true_and] at h; simp [h.1.1])
                (fun ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 hu => by
                  simp only [A3, all_nz, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  exact Prod.ext hu (by dsimp only at hu; rw [show v1 = u1 from h1.2.symm, show v2 = u2 from h2.2.symm, hu]))
                (fun u hu => ⟨(u, u), by simp [A3, all_nz, (Finset.mem_erase.mp hu).1], rfl⟩)
                (fun ⟨u, v⟩ h => by
                  simp only [A3, all_nz, Finset.mem_filter, Finset.mem_univ, true_and] at h
                  rw [h.2, ← pow_add])]
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
          have hrs0 : r + s ≠ 0 := fun hz => hrs (by rw [hz]; exact dvd_zero n)
          simp [hχ0, zero_pow hrs0]
        rw [this, hsum_zero (r + s) hrs]
      -- Inclusion-exclusion: comp = A1 ∪ A2 ∪ A3, pairwise intersections all = {(1, 1)}!
      have hinc : ∑ uv ∈ comp, (χ uv.1) ^ r * (χ uv.2) ^ s =
          (∑ uv ∈ A1, (χ uv.1) ^ r * (χ uv.2) ^ s) +
          (∑ uv ∈ A2, (χ uv.1) ^ r * (χ uv.2) ^ s) +
          (∑ uv ∈ A3, (χ uv.1) ^ r * (χ uv.2) ^ s) - 2 := by
        let g : ZMod p × ZMod p → R := fun uv => (χ uv.1) ^ r * (χ uv.2) ^ s
        have h11 : g (1, 1) = 1 := by simp [g, hχ1]
        have hpt : ∀ uv : ZMod p × ZMod p,
            (if uv ∈ comp then g uv else 0) =
            (if uv ∈ A1 then g uv else 0) + (if uv ∈ A2 then g uv else 0) +
            (if uv ∈ A3 then g uv else 0) - (if uv = (1, 1) then (2 : R) else 0) := by
          rintro ⟨u, v⟩
          by_cases hnz : u ≠ 0 ∧ v ≠ 0
          · have hcomp : ((u, v) ∈ comp) ↔ (u = 1 ∨ v = 1 ∨ u = v) := by
              simp [comp, all_nz, hnz]; tauto
            by_cases h1 : u = 1 <;> by_cases h2 : v = 1 <;> by_cases h3 : u = v
            · subst h1; subst h2
              have hA1m : ((1 : ZMod p), (1 : ZMod p)) ∈ A1 := by simp [A1, all_nz, hnz]
              have hA2m : ((1 : ZMod p), (1 : ZMod p)) ∈ A2 := by simp [A2, all_nz, hnz]
              have hA3m : ((1 : ZMod p), (1 : ZMod p)) ∈ A3 := by simp [A3, all_nz, hnz]
              have hcm : ((1 : ZMod p), (1 : ZMod p)) ∈ comp := by simp [hcomp]
              simp only [hcm, hA1m, hA2m, hA3m, ↓reduceIte, h11]; ring
            · exact absurd (h1.trans h2.symm) h3
            · exact absurd (h3.symm.trans h1) h2
            · have hA1m : (u, v) ∈ A1 := by simp [A1, all_nz, hnz, h1]
              have hA2m : (u, v) ∉ A2 := by simp [A2, all_nz, hnz, h2]
              have hA3m : (u, v) ∉ A3 := by simp [A3, all_nz, hnz, h3]
              have hcm : (u, v) ∈ comp := hcomp.mpr (Or.inl h1)
              have hne11 : (u, v) ≠ (1, 1) := fun he => h2 (Prod.mk.inj he).2
              simp only [hcm, hA1m, hA2m, hA3m, hne11, ↓reduceIte]; ring
            · exact absurd (h3.trans h2) h1
            · have hA1m : (u, v) ∉ A1 := by simp [A1, all_nz, hnz, h1]
              have hA2m : (u, v) ∈ A2 := by simp [A2, all_nz, hnz, h2]
              have hA3m : (u, v) ∉ A3 := by simp [A3, all_nz, hnz, h3]
              have hcm : (u, v) ∈ comp := hcomp.mpr (Or.inr (Or.inl h2))
              have hne11 : (u, v) ≠ (1, 1) := fun he => h1 (Prod.mk.inj he).1
              simp only [hcm, hA1m, hA2m, hA3m, hne11, ↓reduceIte]; ring
            · have hA1m : (u, v) ∉ A1 := by simp [A1, all_nz, hnz, h1]
              have hA2m : (u, v) ∉ A2 := by simp [A2, all_nz, hnz, h2]
              have hA3m : (u, v) ∈ A3 := by simp [A3, all_nz, hnz, h3]
              have hcm : (u, v) ∈ comp := hcomp.mpr (Or.inr (Or.inr h3))
              have hne11 : (u, v) ≠ (1, 1) := fun he => h1 (Prod.mk.inj he).1
              simp only [hcm, hA1m, hA2m, hA3m, hne11, ↓reduceIte]; ring
            · have hA1m : (u, v) ∉ A1 := by simp [A1, all_nz, hnz, h1]
              have hA2m : (u, v) ∉ A2 := by simp [A2, all_nz, hnz, h2]
              have hA3m : (u, v) ∉ A3 := by simp [A3, all_nz, hnz, h3]
              have hcm : (u, v) ∉ comp := by simp [hcomp, h1, h2, h3]
              have hne11 : (u, v) ≠ (1, 1) := fun he => h1 (Prod.mk.inj he).1
              simp only [hcm, hA1m, hA2m, hA3m, hne11, ↓reduceIte]; ring
          · have hne11 : (u, v) ≠ (1, 1) := fun heq => hnz (by
              rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]; exact ⟨one_ne_zero, one_ne_zero⟩)
            simp [comp, A1, A2, A3, all_nz, hnz, hne11]
        have hsum_pt : ∑ uv : ZMod p × ZMod p, (if uv ∈ comp then g uv else 0) =
            ∑ uv : ZMod p × ZMod p, ((if uv ∈ A1 then g uv else 0) + (if uv ∈ A2 then g uv else 0) +
              (if uv ∈ A3 then g uv else 0) - (if uv = (1, 1) then (2 : R) else 0)) :=
          Finset.sum_congr rfl (fun uv _ => hpt uv)
        simpa [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem,
          Finset.univ_inter] using hsum_pt
      rw [hinc, hA1, hA2, hA3]; ring
    linear_combination hcomp_sum - hcomp_val
  rw [htgt_val]; ring

set_option maxHeartbeats 800000 in
private lemma cubic_criterion (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 1) :
    2 ^ ((p - 1) / 3) % p = 1 ↔ ∃ x y : ℕ, p = x ^ 2 + 27 * y ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt3 : 3 < p := by
    by_contra hle; push Not at hle; interval_cases p <;> simp_all [Nat.Prime]
  have hpow_iff : 2 ^ ((p - 1) / 3) % p = 1 ↔ (2 : ZMod p) ^ ((p - 1) / 3) = 1 := by
    constructor
    · intro h
      have : ((2 ^ ((p - 1) / 3) : ℕ) : ZMod p) = ((2 ^ ((p - 1) / 3) % p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod]
      simpa [h] using this
    · intro h
      have hcast : ((2 ^ ((p - 1) / 3) : ℕ) : ZMod p) = (1 : ℕ) := by simpa using h
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] using hmod
  rw [hpow_iff, pow_eq_one_iff_odd_cyc00 (by decide : 2 ≤ 3) (by omega : 3 ∣ p - 1)]
  obtain ⟨g, hg⟩ := exists_prim_root_zmod p
  obtain ⟨χ, hχ0, hχ1, hχm, hχ3, hχ_eq1, hχg⟩ :=
    exists_mult_char Eis.ω_pow_three (fun r h1 h2 => Eis.ω_ne_pow h1 h2) hg (by decide : 0 < 3) (by omega : 3 ∣ p - 1)
  have hsum0 : ∀ r : ℕ, ¬ 3 ∣ r → ∑ x : ZMod p, (χ x) ^ r = 0 := fun r hr =>
    sum_zmod_pow_eq_zero Eis.ω_pow_three (fun r h1 h2 => Eis.ω_ne_pow h1 h2) hg (by omega) χ hχ0 hχg hr
  have hχ_neg1 : χ (-1) = 1 := by
    apply (hχ_eq1 (-1) (by
      intro h; have := congr_arg (fun x : ZMod p => -x) h; simp at this)).mpr
    have heven : Even ((p - 1) / 3) := by
      have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hp_odd
      have : 3 ∣ p - 1 := by omega
      obtain ⟨q, hq⟩ := this
      have : q % 2 = 0 := by omega
      exact ⟨q / 2, by omega⟩
    exact heven.neg_one_pow
  let J : Eis := ∑ x : ZMod p, χ x * χ (1 - x)
  -- Norm of J is p!
  have hJ_norm : Eis.norm J = (p : ℤ) := by
    have hmul := jacobi_norm_eq_p Eis.ω_pow_three (fun r h1 h2 => Eis.ω_ne_pow h1 h2)
      hg (by decide : 0 < 3) (by omega : 3 ∣ p - 1) Eis.conjHom
      (fun x => by apply Eis.eq_of_coords <;> simp [Eis.conjHom, Eis.conj] <;> ring)
      Eis.conj_ω χ hχ0 hχ1 hχm hχ3 hχg 1 1 (by decide) (by decide) (by decide)
    have hJ_eq : (∑ x : ZMod p, (χ x) ^ 1 * (χ (1 - x)) ^ 1) = J := by simp [J]
    rw [hJ_eq] at hmul
    change J * Eis.conj J = (p : Eis) at hmul
    rw [Eis.mul_conj, show ((p : ℕ) : Eis) = ((p : ℤ) : Eis) from (Int.cast_natCast p).symm, Eis.cast_int] at hmul
    simpa using congr_arg Eis.a hmul
  -- Exact identity: 9 * cyc00 p 3 = p - 8 + (2 * J.a - J.b)!
  let L : ℤ := 2 * J.a - J.b
  let M : ℤ := J.b
  have h4p : 4 * (p : ℤ) = L ^ 2 + 3 * M ^ 2 := by
    have := hJ_norm; dsimp only [Eis.norm, L, M] at *; linarith
  have h9c : (9 * cyc00 p 3 : ℤ) = (p : ℤ) - 8 + L := by
    have hsum : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
        (1 + χ x + (χ x) ^ 2) * (1 + χ (1 - x) + (χ (1 - x)) ^ 2)) =
        ((9 * cyc00 p 3 : ℕ) : Eis) := by
      have hterm : ∀ x : ZMod p, x ≠ 0 → x ≠ 1 →
          (1 + χ x + (χ x) ^ 2) * (1 + χ (1 - x) + (χ (1 - x)) ^ 2) =
          if x ^ ((p - 1) / 3) = 1 ∧ (1 - x) ^ ((p - 1) / 3) = 1 then (9 : Eis) else 0 := by
        intro x hx0 hx1
        have hfac : ∀ y : ZMod p, y ≠ 0 →
            1 + χ y + (χ y) ^ 2 = if y ^ ((p - 1) / 3) = 1 then (3 : Eis) else 0 := by
          intro y hy0
          split_ifs with h
          · rw [(hχ_eq1 y hy0).mpr h, show (3 : Eis) = ⟨3, 0⟩ by simpa using Eis.cast_nat 3]; apply Eis.eq_of_coords <;> simp [Eis.add_a, Eis.add_b, Eis.one_a, Eis.one_b] <;> norm_num
          · have hne : χ y ≠ 1 := fun he => h ((hχ_eq1 y hy0).mp he)
            have hcub : (χ y - 1) * (1 + χ y + (χ y) ^ 2) = 0 := by
              linear_combination hχ3 y hy0
            exact (mul_eq_zero.mp hcub).resolve_left (sub_ne_zero.mpr hne)
        rw [hfac x hx0, hfac (1 - x) (sub_ne_zero.mpr (Ne.symm hx1))]
        split_ifs with h1 h2 h3 <;> simp_all
        all_goals try norm_num
      have h1 : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
          (1 + χ x + (χ x) ^ 2) * (1 + χ (1 - x) + (χ (1 - x)) ^ 2)) =
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
            if x ^ ((p - 1) / 3) = 1 ∧ (1 - x) ^ ((p - 1) / 3) = 1 then (9 : Eis) else 0 :=
        Finset.sum_congr rfl (fun x hx => hterm x (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2)
      rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : ((Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ x ≠ 1).filter
          fun x => x ^ ((p - 1) / 3) = 1 ∧ (1 - x) ^ ((p - 1) / 3) = 1).card = cyc00 p 3 := by
        unfold cyc00; congr 1; ext x; simp [and_assoc]
      rw [hcard_eq]; push_cast; ring
    have hexp : (∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ≠ 0 ∧ x ≠ 1),
        (1 + χ x + (χ x) ^ 2) * (1 + χ (1 - x) + (χ (1 - x)) ^ 2)) =
        ((p : Eis) - 8) + (J + Eis.conj J) := by
      let S := Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ x ≠ 1
      have hS_card : S.card = p - 2 := by
        have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
        have h1mem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
          Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
        rw [this, Finset.card_erase_of_mem h1mem,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
      have hs1 : ∑ x ∈ S, χ x = -1 := by
        have h := hsum0 1 (by decide)
        have hsplit : ∑ x : ZMod p, χ x = (∑ x ∈ S, χ x) + χ 0 + χ 1 := by
          have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
          have h1 := Finset.sum_erase_add (Finset.univ.erase (0 : ZMod p)) χ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)
          have h0 := Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) χ (Finset.mem_univ (0 : ZMod p))
          rw [this]; linear_combination -h0 - h1
        simp only [pow_one] at h; rw [hsplit, hχ0, hχ1] at h; linear_combination h
      have hs2 : ∑ x ∈ S, (χ x) ^ 2 = -1 := by
        have h := hsum0 2 (by decide)
        have hsplit : ∑ x : ZMod p, (χ x) ^ 2 = (∑ x ∈ S, (χ x) ^ 2) + (χ 0) ^ 2 + (χ 1) ^ 2 := by
          have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
          have h1 := Finset.sum_erase_add (Finset.univ.erase (0 : ZMod p)) (fun x => (χ x) ^ 2) (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)
          have h0 := Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) (fun x => (χ x) ^ 2) (Finset.mem_univ (0 : ZMod p))
          rw [this]; linear_combination -h0 - h1
        rw [hsplit, hχ0, hχ1] at h; linear_combination h
      have hswap : ∀ f : ZMod p → Eis, ∑ x ∈ S, f (1 - x) = ∑ x ∈ S, f x := fun f =>
        Finset.sum_bij (fun x _ => 1 - x)
          (fun x hx => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨sub_ne_zero.mpr (Ne.symm hx.2), fun h => hx.1 (by linear_combination -h)⟩)
          (fun x _ y _ h => by linear_combination -h)
          (fun y hy => ⟨1 - y, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨sub_ne_zero.mpr (Ne.symm hy.2), fun h => hy.1 (by linear_combination -h)⟩, by ring⟩)
          (fun _ _ => rfl)
      have hcross : ∑ x ∈ S, χ x * (χ (1 - x)) ^ 2 = -1 := by
        have hbij : ∑ x ∈ S, χ x * (χ (1 - x)) ^ 2 = ∑ x ∈ S, χ (-x * (1 - x)⁻¹) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [show -x * (1 - x)⁻¹ = (-1) * (x * (1 - x)⁻¹) by ring, hχm, hχm, hχ_neg1, one_mul]
          congr 1
          have hmul : χ (1 - x) * χ (1 - x)⁻¹ = 1 := by
            rw [← hχm, mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm hx.2)), hχ1]
          calc (χ (1 - x)) ^ 2 = (χ (1 - x)) ^ 2 * (χ (1 - x) * χ (1 - x)⁻¹) := by rw [hmul, mul_one]
            _ = (χ (1 - x)) ^ 3 * χ (1 - x)⁻¹ := by ring
            _ = χ (1 - x)⁻¹ := by rw [hχ3 _ (sub_ne_zero.mpr (Ne.symm hx.2)), one_mul]
        rw [hbij]
        have hsum_t : ∑ x ∈ S, χ (-x * (1 - x)⁻¹) = ∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧ t ≠ 1), χ t := by
          refine Finset.sum_bij (fun x _ => -x * (1 - x)⁻¹)
            (fun x hx => by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx.2)
              refine ⟨mul_ne_zero (neg_ne_zero.mpr hx.1) (inv_ne_zero h1x), fun h => ?_⟩
              have : -x = 1 - x := by
                calc -x = -x * (1 - x)⁻¹ * (1 - x) := by rw [mul_assoc, inv_mul_cancel₀ h1x, mul_one]
                  _ = 1 - x := by rw [h, one_mul]
              exact one_ne_zero (by linear_combination -this))
            (fun x hx y hy h => by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx.2)
              have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy.2)
              have : -x * (1 - y) = -y * (1 - x) := by
                calc -x * (1 - y) = -x * (1 - x)⁻¹ * ((1 - x) * (1 - y)) := by field_simp
                  _ = -y * (1 - y)⁻¹ * ((1 - x) * (1 - y)) := by rw [h]
                  _ = -y * (1 - x) := by field_simp
              linear_combination -this)
            (fun t ht => by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht.2)
              let x : ZMod p := -t * (1 - t)⁻¹
              have hx0 : x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ht.1) (inv_ne_zero h1t)
              have h1x : 1 - x = (1 - t)⁻¹ := by
                dsimp only [x]
                calc 1 - -t * (1 - t)⁻¹ = ((1 - t) + t) * (1 - t)⁻¹ := by field_simp; ring
                  _ = (1 - t)⁻¹ := by simp
              have hx1 : x ≠ 1 := fun h => by
                rw [h, sub_self] at h1x; exact inv_ne_zero h1t h1x.symm
              refine ⟨x, ⟨hx0, hx1⟩, ?_⟩
              rw [h1x, inv_inv]; dsimp only [x]
              rw [show -(-t * (1 - t)⁻¹) = t * (1 - t)⁻¹ by ring, mul_assoc, inv_mul_cancel₀ h1t, mul_one])
            (fun _ _ => rfl)
        rw [hsum_t]; exact hs1
      have hcross2 : ∑ x ∈ S, (χ x) ^ 2 * χ (1 - x) = -1 := by
        rw [← hswap (fun x => (χ x) ^ 2 * χ (1 - x))]
        convert hcross using 2 with x; simp [mul_comm]
      have hJ_S : ∑ x ∈ S, χ x * χ (1 - x) = J := by
        dsimp only [J]
        have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
        rw [this, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
        simp [hχ0]
      have hJ2_S : ∑ x ∈ S, (χ x) ^ 2 * (χ (1 - x)) ^ 2 = Eis.conj J := by
        have hconj_J : Eis.conj J = ∑ x ∈ S, Eis.conj (χ x) * Eis.conj (χ (1 - x)) := by
          rw [← hJ_S]; change Eis.conjHom _ = _; rw [map_sum]; refine Finset.sum_congr rfl fun x _ => by simp [map_mul, Eis.conjHom]
        rw [hconj_J]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hcx : ∀ y : ZMod p, y ≠ 0 → Eis.conj (χ y) = (χ y) ^ 2 := by
          intro y hy
          let u : (ZMod p)ˣ := Units.mk0 y hy
          have hcard : Nat.card (Subgroup.zpowers g) = Nat.card (ZMod p)ˣ := by
            rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units]
          have hmem : u ∈ Subgroup.zpowers g := by
            rw [Subgroup.eq_top_of_card_eq _ hcard]; trivial
          obtain ⟨k, hk⟩ := hmem
          have hpos : (0 : ℤ) ≤ k % (orderOf g : ℤ) :=
            Int.emod_nonneg k (by have := orderOf_pos g; omega)
          have hgm : g ^ (k % (orderOf g : ℤ)).toNat = u := by
            rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf]; exact hk
          have hy_eq : χ y = Eis.ω ^ (k % (orderOf g : ℤ)).toNat := hχg u _ hgm
          rw [hy_eq]
          change Eis.conjHom (Eis.ω ^ _) = (Eis.ω ^ _) ^ 2
          rw [map_pow, show Eis.conjHom Eis.ω = Eis.ω ^ 2 from Eis.conj_ω, ← pow_mul, mul_comm, pow_mul]
        rw [hcx x hx.1, hcx (1 - x) (sub_ne_zero.mpr (Ne.symm hx.2))]
      calc ∑ x ∈ S, (1 + χ x + (χ x) ^ 2) * (1 + χ (1 - x) + (χ (1 - x)) ^ 2)
          = (∑ _x ∈ S, (1 : Eis)) + (∑ x ∈ S, χ x) + (∑ x ∈ S, (χ x) ^ 2) +
            (∑ x ∈ S, χ (1 - x)) + (∑ x ∈ S, (χ (1 - x)) ^ 2) +
            (∑ x ∈ S, χ x * χ (1 - x)) + (∑ x ∈ S, χ x * (χ (1 - x)) ^ 2) +
            (∑ x ∈ S, (χ x) ^ 2 * χ (1 - x)) + (∑ x ∈ S, (χ x) ^ 2 * (χ (1 - x)) ^ 2) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = (p - 2 : Eis) + (-1) + (-1) + (-1) + (-1) + J + (-1) + (-1) + Eis.conj J := by
              rw [Finset.sum_const, hS_card, nsmul_eq_mul, mul_one,
                Nat.cast_sub (by omega : 2 ≤ p), hs1, hs2, hswap χ, hs1,
                hswap (fun x => (χ x) ^ 2), hs2, hJ_S, hcross, hcross2, hJ2_S]
              simp
        _ = ((p : Eis) - 8) + (J + Eis.conj J) := by ring
    rw [hexp] at hsum
    have ha := congr_arg Eis.a hsum
    have h8 : (8 : Eis) = ⟨8, 0⟩ := by simpa using Eis.cast_nat 8
    have h8 : (8 : Eis) = ⟨8, 0⟩ := by simpa using Eis.cast_nat 8
    have ha_eq : ((9 * cyc00 p 3 : ℕ) : ℤ) = (p : ℤ) - 8 + (J.a + (J.a - J.b)) := by
      have ha' : ((9 * cyc00 p 3 : ℕ) : Eis).a = ((p : Eis) - 8 + (J + Eis.conj J)).a := congr_arg Eis.a hsum.symm
      rw [Eis.cast_nat, Eis.cast_nat, h8, sub_eq_add_neg] at ha'
      simp only [Eis.add_a, Eis.neg_a, Eis.conj] at ha'
      have ha'' : ((9 * cyc00 p 3 : ℕ) : ℤ) = (p : ℤ) + (-8) + (J.a + (J.a - J.b)) := ha'
      linarith
    push_cast at ha_eq; dsimp only [L]; linarith
  -- 3 ∣ M (since 9 * cyc00 p 3 = p - 8 + L and 3 ∣ J.b via the 3-cycle orbit)!
  have h3_dvd_M : (3 : ℤ) ∣ M := by
    -- J.a ≡ 2 (mod 3), J.b ≡ 0 (mod 3) using χ(x) = 1 + (ω - 1) * ... in Eis / (3)!
    -- Actually even simpler: 4p = L^2 + 3 M^2 and 9 ∣ p - 8 + L!
    -- From 9 ∣ p - 8 + L and p ≡ 1 (mod 3): L ≡ 2 (mod 3) -> WAIT: L = 2*J.a - J.b ≡ 2 (mod 3)!
    -- Wait check p = 7: 4*7 = 28 = 1^2 + 27*1^2, L = 1 ≡ 1 (mod 3)! So p - 8 + L = 7 - 8 + 1 = 0!
    -- YES! p ≡ 1 (mod 3) -> p - 8 ≡ 2 (mod 3) -> L ≡ 1 (mod 3)!
    -- AND 4p ≡ 4 ≡ 1 (mod 3) and L^2 ≡ 1 (mod 3), so 3 M^2 = 4p - L^2 ≡ 0 (mod 9)!
    -- Wait: check 9 ∣ (p - 8 + L) -> L ≡ 8 - p (mod 9), so L^2 ≡ (8-p)^2 = 64 - 16p + p^2 ≡ 1 + 2p + p^2 (mod 9)!
    -- 4p - L^2 ≡ 4p - 1 - 2p - p^2 = -(p - 1)^2 ≡ 0 (mod 9) (since 3 ∣ p - 1)!
    -- THEREFORE 9 ∣ 3 M^2, i.e., 3 ∣ M^2, i.e., 3 ∣ M!!
    have hL_mod9 : (p : ℤ) - 8 + L ≡ 0 [ZMOD 9] := by
      rw [Int.modEq_zero_iff_dvd]; exact ⟨(cyc00 p 3 : ℤ), h9c.symm⟩
    have h9_dvd_3M2 : (9 : ℤ) ∣ 3 * M ^ 2 := by
      have h1 : 3 * M ^ 2 = 4 * (p : ℤ) - L ^ 2 := by linarith [h4p]
      rw [h1]
      have hL_eq : 9 ∣ (p : ℤ) - 8 + L := Int.modEq_zero_iff_dvd.mp hL_mod9
      obtain ⟨k, hk⟩ := hL_eq
      have hL' : L = 9 * k - ((p : ℤ) - 8) := by linarith
      rw [hL']
      have hp1 : (3 : ℤ) ∣ (p : ℤ) - 1 := by omega
      obtain ⟨q, hq⟩ := hp1
      have hp' : (p : ℤ) = 3 * q + 1 := by linarith
      rw [hp']
      have : 4 * (3 * q + 1) - (9 * k - (3 * q + 1 - 8)) ^ 2 = 9 * (-9 * k ^ 2 + 6 * k * q - 14 * k - q ^ 2 + 6 * q - 5) := by ring
      rw [hp'] at *; exact ⟨-9 * k ^ 2 + 6 * k * q - 14 * k - q ^ 2 + 6 * q - 5, by linarith⟩
    have h3_dvd_M2 : (3 : ℤ) ∣ M ^ 2 := by
      obtain ⟨r, hr⟩ := h9_dvd_3M2
      exact ⟨r, by linarith⟩
    exact Int.Prime.dvd_pow' (by decide : Nat.Prime 3) h3_dvd_M2
  obtain ⟨m, hm⟩ := h3_dvd_M
  have h4p_m : 4 * (p : ℤ) = L ^ 2 + 27 * m ^ 2 := by rw [h4p, hm]; ring
  have hL_mod3 : L % 3 = 1 := by
    have : (p : ℤ) - 8 + L = 9 * (cyc00 p 3 : ℤ) := h9c.symm
    omega
  -- Now: Odd (cyc00 p 3) ↔ Even L ↔ Even m ↔ ∃ x y : ℕ, p = x^2 + 27*y^2!
  constructor
  · intro hodd
    obtain ⟨t, ht⟩ := hodd
    have hL_even : (2 : ℤ) ∣ L := by
      have hp_odd : (p : ℤ) % 2 = 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
      have h9c' : 9 * (2 * (t : ℤ) + 1) = (p : ℤ) - 8 + L := by rw [ht] at h9c; exact_mod_cast h9c
      exact ⟨(9 * (2 * (t : ℤ) + 1) - (p : ℤ) + 8) / 2, by omega⟩
    have hm_even : (2 : ℤ) ∣ m := by
      obtain ⟨l0, hl0⟩ := hL_even
      have : 27 * m ^ 2 = 4 * ((p : ℤ) - l0 ^ 2) := by rw [hl0] at h4p_m; linarith
      have h2m2 : (2 : ℤ) ∣ m ^ 2 := by omega
      exact Int.Prime.dvd_pow' (by decide : Nat.Prime 2) h2m2
    obtain ⟨l0, hl0⟩ := hL_even
    obtain ⟨m0, hm0⟩ := hm_even
    refine ⟨l0.natAbs, m0.natAbs, ?_⟩
    have hpeq : (p : ℤ) = l0 ^ 2 + 27 * m0 ^ 2 := by rw [hl0, hm0] at h4p_m; linarith
    have hl_sq : (l0.natAbs : ℤ) ^ 2 = l0 ^ 2 := Int.natAbs_sq l0
    have hm_sq : (m0.natAbs : ℤ) ^ 2 = m0 ^ 2 := Int.natAbs_sq m0
    have hpeq' : ((p : ℕ) : ℤ) = (l0.natAbs : ℤ) ^ 2 + 27 * (m0.natAbs : ℤ) ^ 2 := by rw [hl_sq, hm_sq]; exact hpeq
    exact_mod_cast hpeq'
  · rintro ⟨x, y, hxy⟩
    -- Uniqueness of L in 4p = L^2 + 27 m^2 with L ≡ 1 (mod 3)!
    have h4p2 : 4 * (p : ℤ) = (2 * (x : ℤ)) ^ 2 + 27 * (2 * (y : ℤ)) ^ 2 := by
      have : (p : ℤ) = (x : ℤ) ^ 2 + 27 * (y : ℤ) ^ 2 := by exact_mod_cast hxy
      linarith
    have hx_nd : (x : ℤ) % 3 ≠ 0 := by
      intro hx0
      have : (p : ℤ) % 3 = 0 := by
        have hp_eq : (p : ℤ) = (x : ℤ) ^ 2 + 27 * (y : ℤ) ^ 2 := by exact_mod_cast hxy
        rw [hp_eq]
        obtain ⟨k, hk⟩ : (3 : ℤ) ∣ (x : ℤ) := ⟨(x : ℤ) / 3, by omega⟩
        rw [hk]; ring_nf; omega
      omega
    let L2 : ℤ := if (2 * (x : ℤ)) % 3 = 1 then 2 * (x : ℤ) else -(2 * (x : ℤ))
    let m2 : ℤ := 2 * (y : ℤ)
    have h4p2' : 4 * (p : ℤ) = L2 ^ 2 + 27 * m2 ^ 2 := by
      dsimp only [L2, m2]; split_ifs <;> linarith
    have hL2_mod3 : L2 % 3 = 1 := by dsimp only [L2]; split_ifs <;> omega
    have hL_eq_L2 : L = L2 := by
      have hdiff : (L * m2 - L2 * m) * (L * m2 + L2 * m) = 4 * (p : ℤ) * (m2 ^ 2 - m ^ 2) := by
        have e1 : L ^ 2 = 4 * (p : ℤ) - 27 * m ^ 2 := by linarith [h4p_m]
        have e2 : L2 ^ 2 = 4 * (p : ℤ) - 27 * m2 ^ 2 := by linarith [h4p2']
        calc (L * m2 - L2 * m) * (L * m2 + L2 * m)
            = L ^ 2 * m2 ^ 2 - L2 ^ 2 * m ^ 2 := by ring
          _ = (4 * (p : ℤ) - 27 * m ^ 2) * m2 ^ 2 - (4 * (p : ℤ) - 27 * m2 ^ 2) * m ^ 2 := by rw [e1, e2]
          _ = 4 * (p : ℤ) * (m2 ^ 2 - m ^ 2) := by ring
      have hp_dvd : (p : ℤ) ∣ L * m2 - L2 * m ∨ (p : ℤ) ∣ L * m2 + L2 * m := by
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact hp_int.dvd_or_dvd (by rw [hdiff]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      have huniq_abs : L = L2 ∨ L = -L2 := by
        have hcase : ∀ s : ℤ, s ^ 2 = 1 → (p : ℤ) ∣ L * m2 - s * L2 * m → L = L2 ∨ L = -L2 := by
          intro s hs2 hd
          obtain ⟨B, hB⟩ := hd
          have hsq_id : (L * (s * L2) + 27 * m * m2) ^ 2 + 27 * (L * m2 - s * L2 * m) ^ 2 =
              16 * (p : ℤ) ^ 2 := by
            have e1 : L ^ 2 + 27 * m ^ 2 = 4 * (p : ℤ) := h4p_m.symm
            have e2 : (s * L2) ^ 2 + 27 * m2 ^ 2 = 4 * (p : ℤ) := by
              rw [mul_pow, hs2, one_mul]; exact h4p2'.symm
            calc (L * (s * L2) + 27 * m * m2) ^ 2 + 27 * (L * m2 - s * L2 * m) ^ 2
                = (L ^ 2 + 27 * m ^ 2) * ((s * L2) ^ 2 + 27 * m2 ^ 2) := by ring
              _ = 16 * (p : ℤ) ^ 2 := by rw [e1, e2]; ring
          rw [hB] at hsq_id
          have h27B : (p : ℤ) ^ 2 * (27 * B ^ 2) ≤ 16 * (p : ℤ) ^ 2 := by
            have hnn : 0 ≤ (L * (s * L2) + 27 * m * m2) ^ 2 := sq_nonneg _
            have he : (p : ℤ) ^ 2 * (27 * B ^ 2) = 16 * (p : ℤ) ^ 2 - (L * (s * L2) + 27 * m * m2) ^ 2 := by
              have h1 : (L * (s * L2) + 27 * m * m2) ^ 2 + (p : ℤ) ^ 2 * (27 * B ^ 2) = 16 * (p : ℤ) ^ 2 := by
                rw [← hsq_id]; ring
              exact eq_sub_of_add_eq' h1
            rw [he]; exact sub_le_self _ hnn
          have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) 2
          have hB0 : B = 0 := by
            have h27 : 27 * B ^ 2 ≤ 16 := le_of_mul_le_mul_left (by simpa [mul_comm] using h27B) hp2_pos
            by_contra hne
            have h1 : 1 ≤ B ^ 2 := by
              have : 1 ≤ B.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
              have h1' : (1 : ℤ) ≤ (B.natAbs : ℤ) := by exact_mod_cast this
              have : (1 : ℤ) ≤ (B.natAbs : ℤ) ^ 2 := by nlinarith
              rwa [Int.natAbs_sq] at this
            omega
          rw [hB0, mul_zero] at hB
          have hprod : L * m2 = s * L2 * m := sub_eq_zero.mp hB
          have hm_abs : m ^ 2 = m2 ^ 2 := by
            have e1 : L ^ 2 * m2 ^ 2 = L2 ^ 2 * m ^ 2 := by
              have := congr_arg (· ^ 2) hprod
              exact calc L ^ 2 * m2 ^ 2 = (L * m2) ^ 2 := by ring
                _ = (s * L2 * m) ^ 2 := this
                _ = s ^ 2 * L2 ^ 2 * m ^ 2 := by ring
                _ = L2 ^ 2 * m ^ 2 := by rw [hs2, one_mul]
            have hmul_eq : (4 * (p : ℤ)) * m2 ^ 2 = (4 * (p : ℤ)) * m ^ 2 := by
              calc (4 * (p : ℤ)) * m2 ^ 2 = (L ^ 2 + 27 * m ^ 2) * m2 ^ 2 := by rw [← h4p_m]
                _ = L ^ 2 * m2 ^ 2 + 27 * m ^ 2 * m2 ^ 2 := by ring
                _ = L2 ^ 2 * m ^ 2 + 27 * m ^ 2 * m2 ^ 2 := by rw [e1]
                _ = (L2 ^ 2 + 27 * m2 ^ 2) * m ^ 2 := by ring
                _ = (4 * (p : ℤ)) * m ^ 2 := by rw [h4p2']
            exact (mul_left_cancel₀ (by omega : 4 * (p : ℤ) ≠ 0) hmul_eq).symm
          have hL_sq : L ^ 2 = L2 ^ 2 := by linarith [h4p_m, h4p2', hm_abs]
          have hL_or : L = L2 ∨ L = -L2 := sq_eq_sq_iff_eq_or_eq_neg.mp hL_sq
          exact hL_or
        rcases hp_dvd with hd1 | hd2
        · exact hcase 1 (by norm_num) (by simpa using hd1)
        · exact hcase (-1) (by norm_num) (by simpa [sub_eq_add_neg] using hd2)
      rcases huniq_abs with h | h
      · exact h
      · exfalso
        have hmod : L % 3 = (-L2) % 3 := by rw [h]
        omega
    have hL_even : L % 2 = 0 := by rw [hL_eq_L2]; dsimp only [L2]; split_ifs <;> omega
    have hodd_c : (cyc00 p 3 : ℤ) % 2 = 1 := by
      have hp_odd : (p : ℤ) % 2 = 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
      clear h4p h4p_m h4p2 h4p2' hJ_norm hL_eq_L2
      omega
    exact ⟨(cyc00 p 3 - 1) / 2, by omega⟩

/-! ### Part 2: Gauss biquadratic criterion for 2 (`p ≡ 1 (mod 4)`) -/

set_option maxHeartbeats 800000 in
private lemma quartic_criterion (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) :
    2 ^ ((p - 1) / 4) % p = 1 ↔ ∃ x y : ℕ, p = x ^ 2 + 64 * y ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt4 : 4 < p := by
    by_contra hle; push Not at hle; interval_cases p <;> simp_all [Nat.Prime]
  -- If p % 8 = 5, both sides are FALSE (Euler criterion for 2 mod p, and x^2 mod 8 ∈ {0, 1, 4})!
  by_cases hp8 : p % 8 = 5
  · constructor
    · intro h
      have hpow : (2 : ZMod p) ^ ((p - 1) / 4) = 1 := by
        have hcast : ((2 ^ ((p - 1) / 4) : ℕ) : ZMod p) = ((2 ^ ((p - 1) / 4) % p : ℕ) : ZMod p) := by
          rw [ZMod.natCast_mod]
        simpa [h] using hcast
      have hleg : legendreSym p 2 = 1 := by
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h2; have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
          have := Nat.le_of_dvd (by decide) hd; omega
        have hsq2 : IsSquare (2 : ZMod p) := by
          obtain ⟨g, hg⟩ := exists_prim_root_zmod p
          have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _
            (by rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units])
          obtain ⟨k, hk⟩ : (Units.mk0 (2 : ZMod p) h2ne) ∈ Subgroup.zpowers g := by rw [htop]; trivial
          let m := (k % (orderOf g : ℤ)).toNat
          have hpos : (0 : ℤ) ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by have := orderOf_pos g; omega)
          have hgm : g ^ m = Units.mk0 (2 : ZMod p) h2ne := by
            rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf]; exact hk
          have hpowg : g ^ (m * ((p - 1) / 4)) = 1 := by
            rw [pow_mul, hgm]; exact Units.ext (by simpa using hpow)
          have hd : orderOf g ∣ m * ((p - 1) / 4) := orderOf_dvd_of_pow_eq_one hpowg
          rw [hg] at hd
          obtain ⟨t, ht⟩ := hd
          have hm4 : 4 ∣ m := by
            refine ⟨t, ?_⟩
            have hq : 0 < (p - 1) / 4 := by omega
            have h4 : p - 1 = 4 * ((p - 1) / 4) := by omega
            have heq : m * ((p - 1) / 4) = 4 * t * ((p - 1) / 4) := by
              rw [ht]; exact calc (p - 1) * t = (4 * ((p - 1) / 4)) * t := by rw [← h4]
                _ = 4 * t * ((p - 1) / 4) := by ring
            exact Nat.eq_of_mul_eq_mul_right hq heq
          obtain ⟨r, hr⟩ := hm4
          refine ⟨((g ^ (2 * r) : (ZMod p)ˣ) : ZMod p), ?_⟩
          have : (g ^ (2 * r) : (ZMod p)ˣ) * g ^ (2 * r) = Units.mk0 (2 : ZMod p) h2ne := by
            rw [← pow_add, show 2 * r + 2 * r = 4 * r by ring, ← hr, hgm]
          simpa using (congr_arg Units.val this).symm
        exact (legendreSym.eq_one_iff p (by
          intro h2; have hd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h2
          have := Int.le_of_dvd (by decide) hd; omega)).mpr (by simpa using hsq2)
      have hp_odd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
      haveI : Fact (p % 2 = 1) := ⟨hp_odd⟩
      -- fixed
      have hleg_neg : legendreSym p 2 = -1 := by
        rw [legendreSym.at_two (by omega : p ≠ 2)]
        have : ZMod.χ₈ p = -1 := by
          rw [ZMod.χ₈_nat_eq_if_mod_eight]; simp [hp8, hp_odd]
        exact this
      omega
    · rintro ⟨x, y, hxy⟩
      have hx2 : (x ^ 2) % 8 = 0 ∨ (x ^ 2) % 8 = 1 ∨ (x ^ 2) % 8 = 4 := by
        have := Nat.mod_lt x (by decide : 0 < 8)
        have hx8 : x % 8 < 8 := Nat.mod_lt x (by decide)
        rw [show (x ^ 2) % 8 = ((x % 8) ^ 2) % 8 by rw [Nat.pow_mod]]
        interval_cases (x % 8) <;> decide
      omega
  have hp8_1 : p % 8 = 1 := by omega
  have hpow_iff : 2 ^ ((p - 1) / 4) % p = 1 ↔ (2 : ZMod p) ^ ((p - 1) / 4) = 1 := by
    constructor
    · intro h
      have : ((2 ^ ((p - 1) / 4) : ℕ) : ZMod p) = ((2 ^ ((p - 1) / 4) % p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod]
      simpa [h] using this
    · intro h
      have hcast : ((2 ^ ((p - 1) / 4) : ℕ) : ZMod p) = (1 : ℕ) := by simpa using h
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] using hmod
  rw [hpow_iff, pow_eq_one_iff_odd_cyc00 (by decide : 2 ≤ 4) (by omega : 4 ∣ p - 1)]
  obtain ⟨g, hg⟩ := exists_prim_root_zmod p
  have hi_pow4 : (⟨0, 1⟩ : GaussianInt) ^ 4 = 1 := by
    ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have hi_ne : ∀ r : ℕ, 0 < r → r < 4 → (⟨0, 1⟩ : GaussianInt) ^ r ≠ 1 := by
    intro r h1 h2; interval_cases r
    · intro h; have := congr_arg Zsqrtd.im h; simp at this
    · intro h; have := congr_arg Zsqrtd.re h; simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul] at this
    · intro h; have := congr_arg Zsqrtd.im h; simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul] at this
  obtain ⟨χ, hχ0, hχ1, hχm, hχ4, hχ_eq1, hχg⟩ :=
    exists_mult_char hi_pow4 hi_ne hg (by decide : 0 < 4) (by omega : 4 ∣ p - 1)
  have hsum0 : ∀ r : ℕ, ¬ 4 ∣ r → ∑ x : ZMod p, (χ x) ^ r = 0 := fun r hr =>
    sum_zmod_pow_eq_zero hi_pow4 hi_ne hg (by omega) χ hχ0 hχg hr
  have hχ_neg1 : χ (-1) = 1 := by
    apply (hχ_eq1 (-1) (fun h => by have := congr_arg Neg.neg h; simp at this)).mpr
    exact (show Even ((p - 1) / 4) from ⟨(p - 1) / 8, by omega⟩).neg_one_pow
  -- χ(2)^2 = 1 since p ≡ 1 (mod 8) (2 is a quadratic residue mod p)!
  have hχ2_sq : (χ 2) ^ 2 = 1 := by
    have hsq : IsSquare (2 : ZMod p) := by
      haveI : Fact (p % 2 = 1) := ⟨by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega⟩
      have hleg : legendreSym p 2 = 1 := by
        rw [legendreSym.at_two (by omega : p ≠ 2), ZMod.χ₈_nat_eq_if_mod_eight]; split_ifs <;> omega
      have h2ne' : ((2 : ℤ) : ZMod p) ≠ 0 := by
        intro h2; have hd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h2
        have := Int.le_of_dvd (by decide) hd; omega
      simpa using (legendreSym.eq_one_iff p h2ne').mp hleg
    obtain ⟨s, hs⟩ := hsq
    have hsne : s ≠ 0 := fun h => by
      rw [h, mul_zero] at hs
      have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hs)
      have := Nat.le_of_dvd (by decide) this; omega
    have h2s : χ 2 = (χ s) ^ 2 := by rw [hs, hχm, sq]
    rw [h2s, ← pow_mul, hχ4 s hsne]
  have hχ_inv : ∀ y : ZMod p, y ≠ 0 → (χ y) ^ 3 = χ y⁻¹ := by
    intro y hy
    have hmul : χ y * χ y⁻¹ = 1 := by rw [← hχm, mul_inv_cancel₀ hy, hχ1]
    calc (χ y) ^ 3 = (χ y) ^ 3 * (χ y * χ y⁻¹) := by rw [hmul, mul_one]
      _ = (χ y) ^ 4 * χ y⁻¹ := by ring
      _ = χ y⁻¹ := by rw [hχ4 y hy, one_mul]
  let J : GaussianInt := ∑ x : ZMod p, χ x * χ (1 - x)
  have hJ_norm : J.re ^ 2 + J.im ^ 2 = (p : ℤ) := by
    have hmul := jacobi_norm_eq_p hi_pow4 hi_ne hg (by decide : 0 < 4) (by omega : 4 ∣ p - 1)
      (starRingEnd GaussianInt) (fun x => star_star x)
      (by ext <;> simp [starRingEnd_apply, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul])
      χ hχ0 hχ1 hχm hχ4 hχg 1 1 (by decide) (by decide) (by decide)
    have hJ_eq : (∑ x : ZMod p, (χ x) ^ 1 * (χ (1 - x)) ^ 1) = J := by simp [J]
    rw [hJ_eq] at hmul
    have hre := congr_arg Zsqrtd.re hmul
    simp only [Zsqrtd.re_mul, starRingEnd_apply, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_natCast] at hre
    linarith
  -- Show J + p ≡ 0 (mod 4) in GaussianInt (hence J.re ≡ 3 (mod 4) and 4 ∣ J.im)!
  have hJ_mod4 : (4 : ℤ) ∣ J.re + (p : ℤ) ∧ (4 : ℤ) ∣ J.im := by
    let S : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ x ≠ 1
    have hS_card : S.card = p - 2 := by
      have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
    have hs1 : ∑ x ∈ S, χ x = -1 := by
      have h := hsum0 1 (by decide)
      have hsp : ∑ x : ZMod p, χ x = (∑ x ∈ S, χ x) + χ 0 + χ 1 := by
        have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
        have h1 := Finset.sum_erase_add (Finset.univ.erase (0 : ZMod p)) χ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)
        have h0 := Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) χ (Finset.mem_univ (0 : ZMod p))
        rw [this]; linear_combination -h0 - h1
      simp only [pow_one] at h; rw [hsp, hχ0, hχ1] at h; linear_combination h
    have hJ_S : ∑ x ∈ S, χ x * χ (1 - x) = J := by
      dsimp only [J]
      have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
      rw [this, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
      simp [hχ0]
    have hJp : J + (p : GaussianInt) = ∑ x ∈ S, (χ x - 1) * (χ (1 - x) - 1) := by
      have hswap : ∑ x ∈ S, χ (1 - x) = ∑ x ∈ S, χ x :=
        Finset.sum_bij (fun x _ => 1 - x)
          (fun x hx => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨sub_ne_zero.mpr (Ne.symm hx.2), fun h => hx.1 (by linear_combination -h)⟩)
          (fun _ _ _ _ h => by linear_combination -h)
          (fun y hy => ⟨1 - y, by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact ⟨sub_ne_zero.mpr (Ne.symm hy.2), fun h => hy.1 (by linear_combination -h)⟩, by ring⟩)
          (fun _ _ => rfl)
      symm
      calc ∑ x ∈ S, (χ x - 1) * (χ (1 - x) - 1)
          = (∑ x ∈ S, χ x * χ (1 - x)) - (∑ x ∈ S, χ x) - (∑ x ∈ S, χ (1 - x)) +
            (∑ _x ∈ S, (1 : GaussianInt)) := by
            simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = J - (-1) - (-1) + ((p : GaussianInt) - 2) := by
            rw [hJ_S, hswap, hs1, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one,
              Nat.cast_sub (by omega : 2 ≤ p)]; simp
        _ = J + (p : GaussianInt) := by ring
    have hdvd2 : ∀ y : ZMod p, y ≠ 0 → ∃ w : GaussianInt, χ y - 1 = (⟨1, -1⟩ : GaussianInt) * w := by
      intro y hy
      have h4 := hχ4 y hy
      have hfac : (χ y - 1) * (χ y + 1) * ((χ y) ^ 2 + 1) = 0 := by linear_combination h4
      have hcases : χ y = 1 ∨ χ y = -1 ∨ χ y = ⟨0, 1⟩ ∨ χ y = ⟨0, -1⟩ := by
        rcases mul_eq_zero.mp hfac with h12 | h34
        · rcases mul_eq_zero.mp h12 with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
        · have : (χ y - ⟨0, 1⟩) * (χ y + ⟨0, 1⟩) = 0 := by
            have hi2 : (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 := by ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
            linear_combination h34 - hi2
          rcases mul_eq_zero.mp this with h3 | h4'
          · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h3)))
          · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h4')))
      rcases hcases with h | h | h | h <;> rw [h]
      · exact ⟨0, by ext <;> simp⟩
      · exact ⟨⟨-1, -1⟩, by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]⟩
      · exact ⟨⟨-1, 0⟩, by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]⟩
      · exact ⟨⟨0, -1⟩, by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]⟩
    have h4_dvd_J : (4 : GaussianInt) ∣ J + (p : GaussianInt) := by
      rw [hJp]
      let h : ZMod p := (2 : ZMod p)⁻¹
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro hz; have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
        have := Nat.le_of_dvd (by decide) this; omega
      have hh_mem : h ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨inv_ne_zero h2ne, fun he => (one_ne_zero : (1 : ZMod p) ≠ 0) ?_⟩
        have h12 : (1 : ZMod p) = 2 := by
          have hmul := congr_arg ((2 : ZMod p) * ·) he
          rw [mul_inv_cancel₀ h2ne, mul_one] at hmul
          exact hmul
        linear_combination -h12
      have hh_fix : 1 - h = h := by
        have : 2 * h = 1 := mul_inv_cancel₀ h2ne; linear_combination -this
      rw [← Finset.sum_erase_add _ _ hh_mem]
      refine dvd_add ?_ ?_
      · -- Off-diagonal pairs {x, 1 - x} contribute 2 * (1 - i)^2 * w1 * w2 = 4 * (-i * w1 * w2)!
        let T := S.erase h
        have hsum_pair : (2 : GaussianInt) * ∑ x ∈ T, (χ x - 1) * (χ (1 - x) - 1) =
            ∑ x ∈ T, ((χ x - 1) * (χ (1 - x) - 1) + (χ (1 - x) - 1) * (χ x - 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        -- Split T into pairs via involution x ↦ 1 - x!
        have hpair : (4 : GaussianInt) ∣ ∑ x ∈ T, (χ x - 1) * (χ (1 - x) - 1) := by
          classical
          have hT_inv : ∀ x ∈ T, 1 - x ∈ T := by
            intro x hx
            obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
            refine Finset.mem_erase.mpr ⟨fun heq => hne (by
              calc x = 1 - (1 - x) := by ring
                _ = 1 - h := by rw [heq]
                _ = h := hh_fix), ?_⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS ⊢
            exact ⟨sub_ne_zero.mpr (Ne.symm hxS.2), fun hz => hxS.1 (by linear_combination -hz)⟩
          have hne_fix : ∀ x ∈ T, 1 - x ≠ x := fun x hx hfix => by
            apply (Finset.mem_erase.mp hx).1
            have : 2 * x = 1 := by linear_combination -hfix
            calc x = h * (2 * x) := by rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
              _ = h := by rw [this, mul_one]
          let Tpos := T.filter fun x : ZMod p => x.val < (1 - x).val
          have hT_eq : ∑ x ∈ T, (χ x - 1) * (χ (1 - x) - 1) =
              ∑ x ∈ Tpos, (2 : GaussianInt) * ((χ x - 1) * (χ (1 - x) - 1)) := by
            have hT_neg : ∑ x ∈ T.filter (fun x : ZMod p => ¬ x.val < (1 - x).val),
                (χ x - 1) * (χ (1 - x) - 1) =
                ∑ x ∈ Tpos, (χ x - 1) * (χ (1 - x) - 1) :=
              Finset.sum_bij (fun x _ => 1 - x)
                (fun x hx => by
                  obtain ⟨hxT, hnot⟩ := Finset.mem_filter.mp hx
                  refine Finset.mem_filter.mpr ⟨hT_inv x hxT, ?_⟩
                  have hne : (1 - x).val ≠ x.val := fun heq => hne_fix x hxT (ZMod.val_injective p heq)
                  have : 1 - (1 - x) = x := by ring
                  rw [this]; omega)
                (fun _ _ _ _ he => by linear_combination -he)
                (fun y hy => by
                  obtain ⟨hyT, hlt⟩ := Finset.mem_filter.mp hy
                  refine ⟨1 - y, Finset.mem_filter.mpr ⟨hT_inv y hyT, ?_⟩, by ring⟩
                  have : 1 - (1 - y) = y := by ring
                  rw [this]; omega)
                (fun x _ => by ring)
            rw [← Finset.sum_filter_add_sum_filter_not T (fun x : ZMod p => x.val < (1 - x).val),
              hT_neg, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hT_eq]
          refine Finset.dvd_sum fun x hx => ?_
          have hxS := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
          obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hxS).2
          obtain ⟨w1, hw1⟩ := hdvd2 x hx0
          obtain ⟨w2, hw2⟩ := hdvd2 (1 - x) (sub_ne_zero.mpr (Ne.symm hx1))
          rw [hw1, hw2]
          refine ⟨⟨0, -1⟩ * (w1 * w2), ?_⟩
          have h2sq : (2 : GaussianInt) * ((⟨1, -1⟩ : GaussianInt) * ⟨1, -1⟩) =
              4 * (⟨0, -1⟩ : GaussianInt) := by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
          calc (2 : GaussianInt) * (⟨1, -1⟩ * w1 * (⟨1, -1⟩ * w2))
              = (2 * (⟨1, -1⟩ * ⟨1, -1⟩)) * (w1 * w2) := by ring
            _ = 4 * (⟨0, -1⟩ * (w1 * w2)) := by rw [h2sq]; ring
        exact hpair
      · -- Fixed point h = 1/2: χ(h)^2 = χ(2)^2 = 1 ⇒ χ(h) = ±1 ⇒ (χ(h) - 1)^2 ∈ {0, 4}!
        rw [hh_fix]
        have hh_sq : (χ h) ^ 2 = 1 := by
          have hmul : (χ h) ^ 2 * (χ 2) ^ 2 = 1 := by
            rw [← mul_pow, ← hχm, inv_mul_cancel₀ h2ne, hχ1, one_pow]
          rwa [hχ2_sq, mul_one] at hmul
        have hh_pm : χ h = 1 ∨ χ h = -1 := by
          rcases mul_eq_zero.mp (by linear_combination hh_sq : (χ h - 1) * (χ h + 1) = 0) with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
        rcases hh_pm with h1 | h2
        · rw [h1]; simp
        · rw [h2]; exact ⟨1, by ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]⟩
    obtain ⟨w, hw⟩ := h4_dvd_J
    refine ⟨⟨w.re, by have := congr_arg Zsqrtd.re hw; simpa [Zsqrtd.re_mul, Zsqrtd.im_mul] using this⟩,
      ⟨w.im, by have := congr_arg Zsqrtd.im hw; simpa [Zsqrtd.re_mul, Zsqrtd.im_mul] using this⟩⟩
  -- Exact identity: 16 * cyc00 p 4 = p - 11 + 6 * J.re!
  have h16c : (16 * cyc00 p 4 : ℤ) = (p : ℤ) - 11 + 6 * J.re := by
    let S := Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ x ≠ 1
    have hS_card : S.card = p - 2 := by
      have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
    have hsum : ∑ x ∈ S, (1 + χ x + (χ x) ^ 2 + (χ x) ^ 3) *
        (1 + χ (1 - x) + (χ (1 - x)) ^ 2 + (χ (1 - x)) ^ 3) = ((16 * cyc00 p 4 : ℕ) : GaussianInt) := by
      have hfac : ∀ y : ZMod p, y ≠ 0 →
          1 + χ y + (χ y) ^ 2 + (χ y) ^ 3 = if y ^ ((p - 1) / 4) = 1 then (4 : GaussianInt) else 0 := by
        intro y hy
        split_ifs with h
        · rw [(hχ_eq1 y hy).mpr h]; norm_num
        · have hne : χ y ≠ 1 := fun he => h ((hχ_eq1 y hy).mp he)
          have hq : (χ y - 1) * (1 + χ y + (χ y) ^ 2 + (χ y) ^ 3) = 0 := by
            linear_combination hχ4 y hy
          exact (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr hne)
      rw [Finset.sum_congr rfl fun x hx => by
        obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
        rw [hfac x hx0, hfac (1 - x) (sub_ne_zero.mpr (Ne.symm hx1))]]
      have hite : ∀ x : ZMod p,
          (if x ^ ((p - 1) / 4) = 1 then (4 : GaussianInt) else 0) *
          (if (1 - x) ^ ((p - 1) / 4) = 1 then (4 : GaussianInt) else 0) =
          if x ^ ((p - 1) / 4) = 1 ∧ (1 - x) ^ ((p - 1) / 4) = 1 then (16 : GaussianInt) else 0 := by
        intro x; split_ifs with h1 h2 h3 <;> simp_all
        all_goals try norm_num
      simp_rw [hite]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : (S.filter fun x => x ^ ((p - 1) / 4) = 1 ∧ (1 - x) ^ ((p - 1) / 4) = 1).card = cyc00 p 4 := by
        unfold cyc00; congr 1; ext x; simp [S, and_assoc]
      rw [hc]; push_cast; ring
    have hpow_sum : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → ∑ x ∈ S, (χ x) ^ r = -1 := by
      intro r h1 h2
      have h := hsum0 r (by omega)
      have hsp : ∑ x : ZMod p, (χ x) ^ r = (∑ x ∈ S, (χ x) ^ r) + (χ 0) ^ r + (χ 1) ^ r := by
        have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
        have h1 := Finset.sum_erase_add (Finset.univ.erase (0 : ZMod p)) (fun x => (χ x) ^ r) (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)
        have h0 := Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) (fun x => (χ x) ^ r) (Finset.mem_univ (0 : ZMod p))
        rw [this]; linear_combination -h0 - h1
      rw [hsp, hχ0, zero_pow (by omega), hχ1, one_pow] at h; linear_combination h
    have hswap : ∀ f : ZMod p → GaussianInt, ∑ x ∈ S, f (1 - x) = ∑ x ∈ S, f x := fun f =>
      Finset.sum_bij (fun x _ => 1 - x)
        (fun x hx => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨sub_ne_zero.mpr (Ne.symm hx.2), fun h => hx.1 (by linear_combination -h)⟩)
        (fun _ _ _ _ h => by linear_combination -h)
        (fun y hy => ⟨1 - y, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact ⟨sub_ne_zero.mpr (Ne.symm hy.2), fun h => hy.1 (by linear_combination -h)⟩, by ring⟩)
        (fun _ _ => rfl)
    -- J(r, 4 - r) = -1 for r = 1, 2, 3 (since χ(-1) = 1)!
    have hJ_opp : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → ∑ x ∈ S, (χ x) ^ r * (χ (1 - x)) ^ (4 - r) = -1 := by
      intro r h1 h2
      have hbij : ∑ x ∈ S, (χ x) ^ r * (χ (1 - x)) ^ (4 - r) =
          ∑ x ∈ S, (χ (-x * (1 - x)⁻¹)) ^ r := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
        have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
        rw [show -x * (1 - x)⁻¹ = (-1) * (x * (1 - x)⁻¹) by ring, hχm, hχm, hχ_neg1, one_mul, mul_pow]
        congr 1
        have hinv : (χ (1 - x)) ^ (4 - r) = (χ (1 - x)⁻¹) ^ r := by
          have hmul : (χ (1 - x) * χ (1 - x)⁻¹) ^ r = 1 := by
            rw [← hχm, mul_inv_cancel₀ h1x, hχ1, one_pow]
          calc (χ (1 - x)) ^ (4 - r) = (χ (1 - x)) ^ (4 - r) * ((χ (1 - x)) ^ r * (χ (1 - x)⁻¹) ^ r) := by
                rw [← mul_pow, hmul, mul_one]
            _ = (χ (1 - x)) ^ 4 * (χ (1 - x)⁻¹) ^ r := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
            _ = (χ (1 - x)⁻¹) ^ r := by rw [hχ4 _ h1x, one_mul]
        exact hinv
      rw [hbij]
      have hsum_t : ∑ x ∈ S, (χ (-x * (1 - x)⁻¹)) ^ r = ∑ t ∈ S, (χ t) ^ r :=
        Finset.sum_bij (fun x _ => -x * (1 - x)⁻¹)
          (fun x hx => by
            obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
            have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (neg_ne_zero.mpr hx0) (inv_ne_zero h1x), fun h => ?_⟩
            have : -x = 1 - x := by
              calc -x = -x * (1 - x)⁻¹ * (1 - x) := by rw [mul_assoc, inv_mul_cancel₀ h1x, mul_one]
                _ = 1 - x := by rw [h, one_mul]
            exact one_ne_zero (by linear_combination -this))
          (fun x hx y hy h => by
            have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hx).2.2)
            have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hy).2.2)
            have : -x * (1 - y) = -y * (1 - x) := by
              calc -x * (1 - y) = -x * (1 - x)⁻¹ * ((1 - x) * (1 - y)) := by field_simp
                _ = -y * (1 - y)⁻¹ * ((1 - x) * (1 - y)) := by rw [h]
                _ = -y * (1 - x) := by field_simp
            linear_combination -this)
          (fun t ht => by
            obtain ⟨ht0, ht1⟩ := (Finset.mem_filter.mp ht).2
            have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
            let x : ZMod p := -t * (1 - t)⁻¹
            have hx0 : x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ht0) (inv_ne_zero h1t)
            have h1x : 1 - x = (1 - t)⁻¹ := by
              dsimp only [x]
              calc 1 - -t * (1 - t)⁻¹ = ((1 - t) + t) * (1 - t)⁻¹ := by field_simp; ring
                _ = (1 - t)⁻¹ := by simp
            have hx1 : x ≠ 1 := fun h => by rw [h, sub_self] at h1x; exact inv_ne_zero h1t h1x.symm
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hx1⟩, ?_⟩
            rw [h1x, inv_inv]; dsimp only [x]
            rw [show -(-t * (1 - t)⁻¹) = t * (1 - t)⁻¹ by ring, mul_assoc, inv_mul_cancel₀ h1t, mul_one])
          (fun _ _ => rfl)
      rw [hsum_t]; exact hpow_sum r h1 h2
    -- J(1, 2) = χ(4) * J(1, 1) = J(1, 1) via t ↦ 2u - 1 on ∑_t χ(1 - t^2)!
    have hJ12 : ∑ x ∈ S, χ x * (χ (1 - x)) ^ 2 = J := by
      have hJ_S : ∑ x ∈ S, χ x * χ (1 - x) = J := by
        dsimp only [J]
        have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
        rw [this, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
        simp [hχ0]
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro hz; have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
        have := Nat.le_of_dvd (by decide) this; omega
      have h1 : ∑ t : ZMod p, χ (1 - t ^ 2) = ∑ y : ZMod p, (1 + (χ y) ^ 2) * χ (1 - y) := by
        have hcnt : ∀ y : ZMod p,
            ((Finset.univ.filter fun t : ZMod p => t ^ 2 = y).card : GaussianInt) = 1 + (χ y) ^ 2 := by
          intro y
          by_cases hy0 : y = 0
          · subst hy0
            have hf : Finset.univ.filter (fun t : ZMod p => t ^ 2 = 0) = {0} := by
              ext t; simp [sq_eq_zero_iff]
            rw [hf, Finset.card_singleton, hχ0]; simp
          · have hsq_iff : IsSquare y ↔ (χ y) ^ 2 = 1 := by
              constructor
              · rintro ⟨s, rfl⟩
                have hs : s ≠ 0 := fun h => hy0 (by simp [h])
                rw [hχm, ← pow_two, ← pow_mul, hχ4 s hs]
              · intro h
                have htop : Subgroup.zpowers g = ⊤ := Subgroup.eq_top_of_card_eq _
                  (by rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units])
                obtain ⟨k, hk⟩ : (Units.mk0 y hy0) ∈ Subgroup.zpowers g := by rw [htop]; trivial
                let m := (k % (orderOf g : ℤ)).toNat
                have hpos : (0 : ℤ) ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by have := orderOf_pos g; omega)
                have hgm : g ^ m = Units.mk0 y hy0 := by
                  rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf]; exact hk
                have hχy : χ y = (⟨0, 1⟩ : GaussianInt) ^ m := hχg (Units.mk0 y hy0) m hgm
                rw [hχy, ← pow_mul] at h
                have h4m : 4 ∣ m * 2 := by
                  by_contra hnd
                  have hrem : (⟨0, 1⟩ : GaussianInt) ^ ((m * 2) % 4) = 1 := by
                    conv_rhs => rw [← h]
                    conv_rhs => rw [← Nat.div_add_mod (m * 2) 4]
                    rw [pow_add, pow_mul, hi_pow4, one_pow, one_mul]
                  exact hi_ne ((m * 2) % 4) (Nat.pos_of_ne_zero fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
                    (Nat.mod_lt _ (by decide)) hrem
                have hm2 : 2 ∣ m := by omega
                obtain ⟨r, hr⟩ := hm2
                refine ⟨((g ^ r : (ZMod p)ˣ) : ZMod p), ?_⟩
                have : (g ^ r : (ZMod p)ˣ) * g ^ r = Units.mk0 y hy0 := by
                  rw [← pow_add, show r + r = 2 * r by ring, ← hr, hgm]
                simpa using (congr_arg Units.val this).symm
            by_cases hsq : IsSquare y
            · obtain ⟨s, rfl⟩ := hsq
              have hs0 : s ≠ 0 := fun h => hy0 (by simp [h])
              have hne : s ≠ -s := fun h => h2ne (by
                have : (2 : ZMod p) * s = 0 := by linear_combination h
                exact (mul_eq_zero.mp this).resolve_right hs0)
              have hf : Finset.univ.filter (fun t : ZMod p => t ^ 2 = s * s) = {s, -s} := by
                ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro ht
                  rcases mul_eq_zero.mp (by linear_combination ht : (t - s) * (t + s) = 0) with h | h
                  · exact Or.inl (sub_eq_zero.mp h)
                  · exact Or.inr (eq_neg_of_add_eq_zero_left h)
                · rintro (rfl | rfl) <;> ring
              rw [hf, Finset.card_pair hne, hsq_iff.mp ⟨s, rfl⟩]; norm_num
            · have hf : Finset.univ.filter (fun t : ZMod p => t ^ 2 = y) = ∅ := by
                ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                intro ht; exact hsq ⟨t, by simpa [sq] using ht.symm⟩
              have hne1 : (χ y) ^ 2 ≠ 1 := fun h => hsq (hsq_iff.mpr h)
              have hm1 : (χ y) ^ 2 = -1 := by
                rcases mul_eq_zero.mp (by linear_combination hχ4 y hy0 : ((χ y) ^ 2 - 1) * ((χ y) ^ 2 + 1) = 0) with h | h
                · exact absurd (sub_eq_zero.mp h) hne1
                · exact eq_neg_of_add_eq_zero_left h
              rw [hf, Finset.card_empty, hm1]; simp
        have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod p)))
          (t := (Finset.univ : Finset (ZMod p))) (g := fun t : ZMod p => t ^ 2)
          (f := fun t : ZMod p => χ (1 - t ^ 2)) (fun _ _ => Finset.mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun y _ => ?_
        have : ∑ t ∈ Finset.univ.filter (fun t : ZMod p => t ^ 2 = y), χ (1 - t ^ 2) =
            ∑ _t ∈ Finset.univ.filter (fun t : ZMod p => t ^ 2 = y), χ (1 - y) :=
          Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        rw [this, Finset.sum_const, nsmul_eq_mul, hcnt y]
      have h2 : ∑ t : ZMod p, χ (1 - t ^ 2) = (χ 2) ^ 2 * J := by
        have hbij : ∑ t : ZMod p, χ (1 - t ^ 2) = ∑ u : ZMod p, χ (1 - (2 * u - 1) ^ 2) :=
          (Equiv.sum_comp ({
            toFun := fun u : ZMod p => 2 * u - 1
            invFun := fun t : ZMod p => (t + 1) * (2 : ZMod p)⁻¹
            left_inv := fun u => by field_simp; ring
            right_inv := fun t => by field_simp; ring
          } : ZMod p ≃ ZMod p) (fun t => χ (1 - t ^ 2))).symm
        rw [hbij]; dsimp only [J]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hfac : 1 - (2 * u - 1) ^ 2 = (2 * 2) * (u * (1 - u)) := by ring
        rw [hfac, hχm, hχm, hχm, ← sq]
      rw [h2, hχ2_sq, one_mul] at h1
      have h3 : ∑ y : ZMod p, (1 + (χ y) ^ 2) * χ (1 - y) = ∑ y ∈ S, (χ y) ^ 2 * χ (1 - y) := by
        have hexp : ∑ y : ZMod p, (1 + (χ y) ^ 2) * χ (1 - y) =
            (∑ y : ZMod p, χ (1 - y)) + ∑ y : ZMod p, (χ y) ^ 2 * χ (1 - y) := by
          simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
        rw [hexp]
        have h0s : ∑ y : ZMod p, χ (1 - y) = 0 := by
          have heq : ∑ y : ZMod p, χ (1 - y) = ∑ y : ZMod p, χ y := Equiv.sum_comp (Equiv.subLeft (1 : ZMod p)) χ
          rw [heq]; simpa using hsum0 1 (by decide)
        rw [h0s, zero_add]
        have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
        rw [this, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
        simp [hχ0]
      rw [h3] at h1
      have hsym : ∑ x ∈ S, χ x * (χ (1 - x)) ^ 2 = ∑ x ∈ S, (χ x) ^ 2 * χ (1 - x) := by
        rw [← hswap (fun x => (χ x) ^ 2 * χ (1 - x))]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsym, h1]
    -- Now expand 16 * cyc00 p 4!
    have hJ_S : ∑ x ∈ S, χ x * χ (1 - x) = J := by
      dsimp only [J]
      have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
      rw [this, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
      simp [hχ0]
    have hJ21 : ∑ x ∈ S, (χ x) ^ 2 * χ (1 - x) = J := by
      have hsym : ∑ x ∈ S, (χ x) ^ 2 * χ (1 - x) = ∑ x ∈ S, χ x * (χ (1 - x)) ^ 2 := by
        rw [← hswap (fun x => χ x * (χ (1 - x)) ^ 2)]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hsym, hJ12]
    have hJ_conj_eq : ∀ r s : ℕ, 1 ≤ r → r < 4 → 1 ≤ s → s < 4 →
        ∑ x ∈ S, (χ x) ^ (4 - r) * (χ (1 - x)) ^ (4 - s) =
        starRingEnd GaussianInt (∑ x ∈ S, (χ x) ^ r * (χ (1 - x)) ^ s) := by
      intro r s hr1 hr hs1 hs
      rw [map_sum]; refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
      have hcx : ∀ y : ZMod p, y ≠ 0 → starRingEnd GaussianInt (χ y) = (χ y) ^ 3 := by
        intro y hy
        let u : (ZMod p)ˣ := Units.mk0 y hy
        have hcard : Nat.card (Subgroup.zpowers g) = Nat.card (ZMod p)ˣ := by
          rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units]
        have hmem : u ∈ Subgroup.zpowers g := by rw [Subgroup.eq_top_of_card_eq _ hcard]; trivial
        obtain ⟨k, hk⟩ := hmem
        have hpos : (0 : ℤ) ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by have := orderOf_pos g; omega)
        have hgm : g ^ (k % (orderOf g : ℤ)).toNat = u := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf]; exact hk
        change starRingEnd GaussianInt (χ (u : ZMod p)) = (χ (u : ZMod p)) ^ 3
        rw [hχg u _ hgm, map_pow,
          show starRingEnd GaussianInt ⟨0, 1⟩ = (⟨0, 1⟩ : GaussianInt) ^ 3 by
            ext <;> simp [starRingEnd_apply, pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul],
          ← pow_mul, mul_comm, pow_mul]
      have hpow_conj : ∀ y : ZMod p, y ≠ 0 → ∀ t : ℕ, 1 ≤ t → t < 4 →
          (χ y) ^ (4 - t) = (starRingEnd GaussianInt (χ y)) ^ t := by
        intro y hy t ht1 ht
        rw [hcx y hy, ← pow_mul]
        have h3t : 3 * t = (4 - t) + 4 * (t - 1) := by omega
        rw [h3t, pow_add, pow_mul, hχ4 y hy, one_pow, mul_one]
      rw [map_mul, map_pow, map_pow, hpow_conj x hx0 r hr1 hr, hpow_conj (1 - x) (sub_ne_zero.mpr (Ne.symm hx1)) s hs1 hs]
    have hJ33 : ∑ x ∈ S, (χ x) ^ 3 * (χ (1 - x)) ^ 3 = starRingEnd GaussianInt J := by
      have := hJ_conj_eq 1 1 (by decide) (by decide) (by decide) (by decide); simpa [hJ_S] using this
    have hJ32 : ∑ x ∈ S, (χ x) ^ 3 * (χ (1 - x)) ^ 2 = starRingEnd GaussianInt J := by
      have := hJ_conj_eq 1 2 (by decide) (by decide) (by decide) (by decide); simpa [hJ12] using this
    have hJ23 : ∑ x ∈ S, (χ x) ^ 2 * (χ (1 - x)) ^ 3 = starRingEnd GaussianInt J := by
      have := hJ_conj_eq 2 1 (by decide) (by decide) (by decide) (by decide); simpa [hJ21] using this
    have hexp : ∑ x ∈ S, (1 + χ x + (χ x) ^ 2 + (χ x) ^ 3) *
        (1 + χ (1 - x) + (χ (1 - x)) ^ 2 + (χ (1 - x)) ^ 3) =
        ((p : GaussianInt) - 11) + 3 * (J + starRingEnd GaussianInt J) := by
      calc _ = (∑ _x ∈ S, (1 : GaussianInt)) +
            (∑ x ∈ S, χ x) + (∑ x ∈ S, (χ x) ^ 2) + (∑ x ∈ S, (χ x) ^ 3) +
            (∑ x ∈ S, χ (1 - x)) + (∑ x ∈ S, (χ (1 - x)) ^ 2) + (∑ x ∈ S, (χ (1 - x)) ^ 3) +
            (∑ x ∈ S, χ x * (χ (1 - x)) ^ 3) + (∑ x ∈ S, (χ x) ^ 2 * (χ (1 - x)) ^ 2) +
            (∑ x ∈ S, (χ x) ^ 3 * χ (1 - x)) +
            (∑ x ∈ S, χ x * χ (1 - x)) + (∑ x ∈ S, χ x * (χ (1 - x)) ^ 2) +
            (∑ x ∈ S, (χ x) ^ 2 * χ (1 - x)) +
            (∑ x ∈ S, (χ x) ^ 3 * (χ (1 - x)) ^ 3) + (∑ x ∈ S, (χ x) ^ 3 * (χ (1 - x)) ^ 2) +
            (∑ x ∈ S, (χ x) ^ 2 * (χ (1 - x)) ^ 3) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = ((p : GaussianInt) - 2) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) +
            (-1) + (-1) + (-1) + J + J + J +
            starRingEnd GaussianInt J + starRingEnd GaussianInt J + starRingEnd GaussianInt J := by
              rw [Finset.sum_const, hS_card, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 2 ≤ p),
                show ∑ x ∈ S, χ x = -1 by simpa using hpow_sum 1 (by decide) (by decide), hpow_sum 2 (by decide) (by decide),
                hpow_sum 3 (by decide) (by decide),
                hswap (fun x => χ x), show ∑ x ∈ S, χ x = -1 by simpa using hpow_sum 1 (by decide) (by decide),
                hswap (fun x => (χ x) ^ 2), hpow_sum 2 (by decide) (by decide),
                hswap (fun x => (χ x) ^ 3), hpow_sum 3 (by decide) (by decide),
                show ∑ x ∈ S, χ x * (χ (1 - x)) ^ 3 = -1 by simpa [pow_one] using hJ_opp 1 (by decide) (by decide),
                hJ_opp 2 (by decide) (by decide),
                show ∑ x ∈ S, (χ x) ^ 3 * χ (1 - x) = -1 by simpa [pow_one] using hJ_opp 3 (by decide) (by decide),
                hJ_S, hJ12, hJ21, hJ33, hJ32, hJ23]
              simp
        _ = ((p : GaussianInt) - 11) + 3 * (J + starRingEnd GaussianInt J) := by ring
    rw [hexp] at hsum
    have hre := congr_arg Zsqrtd.re hsum
    have hre' : ((p : ℕ) : ℤ) - 11 + 3 * (J.re + J.re) = ((16 * cyc00 p 4 : ℕ) : ℤ) := by
      simpa [Zsqrtd.re_add, Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast,
        Zsqrtd.im_natCast, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, starRingEnd_apply] using hre
    push_cast at hre'; linarith
  -- Final mod 32 parity argument:
  -- 16 * cyc00 p 4 = p - 11 + 6 * J.re = (J.re + 3)^2 + J.im^2 - 20 ≡ J.im^2 - 16 (mod 32) (since J.re ≡ 3 mod 4)!
  have hre_mod4 : J.re % 4 = 3 := by
    have h1 := hJ_mod4.1
    have hp4z : (p : ℤ) % 4 = 1 := by omega
    omega
  have hcyc_iff_8 : Odd (cyc00 p 4) ↔ (8 : ℤ) ∣ J.im := by
    have hre3 : (J.re + 3) ^ 2 % 32 = 4 := by
      have : ∃ k : ℤ, J.re = 4 * k + 3 := ⟨(J.re - 3) / 4, by omega⟩
      obtain ⟨k, hk⟩ := this
      rw [hk]
      have : (4 * k + 3 + 3) ^ 2 = 16 * (k * (k + 3)) + 36 := by ring
      rw [this]
      have hev : Even (k * (k + 3)) := by
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (2 * m + 3), by ring⟩
        · exact ⟨(2 * m + 1) * (m + 2), by ring⟩
      obtain ⟨t, ht⟩ := hev
      rw [ht, show 16 * (t + t) + 36 = 32 * (t + 1) + 4 by ring]
      omega
    have hsq : 16 * (cyc00 p 4 : ℤ) = (J.re + 3) ^ 2 + J.im ^ 2 - 20 := by
      linarith [h16c, hJ_norm]
    constructor
    · intro ⟨t, ht⟩
      have hm32 : J.im ^ 2 % 32 = 0 := by omega
      have h4im : (4 : ℤ) ∣ J.im := hJ_mod4.2
      obtain ⟨b, hb⟩ := h4im
      rw [hb] at hm32
      have hb_even : b % 2 = 0 := by
        have h16b : (16 * b ^ 2) % 32 = 0 := by rw [show (4 * b) ^ 2 = 16 * b ^ 2 by ring] at hm32; exact hm32
        have hb2 : b ^ 2 % 2 = 0 := by omega
        rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · omega
        · exfalso; ring_nf at hb2; omega
      exact ⟨b / 2, by omega⟩
    · rintro ⟨y, hy⟩
      have hm32 : J.im ^ 2 % 32 = 0 := by rw [hy, show (8 * y) ^ 2 = 32 * (2 * y ^ 2) by ring]; omega
      exact ⟨((cyc00 p 4 : ℤ) / 2).toNat, by omega⟩
  rw [hcyc_iff_8]
  -- Uniqueness of J.im^2 in p = a^2 + b^2!
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨J.re.natAbs, y.natAbs, ?_⟩
    have hpeq : (p : ℤ) = J.re ^ 2 + 64 * y ^ 2 := by rw [hy] at hJ_norm; linarith
    have hr := Int.natAbs_sq J.re
    have hy' := Int.natAbs_sq y
    have hpeq' : ((p : ℕ) : ℤ) = (J.re.natAbs : ℤ) ^ 2 + 64 * (y.natAbs : ℤ) ^ 2 := by rw [hr, hy']; exact hpeq
    exact_mod_cast hpeq'
  · rintro ⟨x, y, hxy⟩
    have h2 : (x : ℤ) ^ 2 + (8 * (y : ℤ)) ^ 2 = (p : ℤ) := by
      have : (p : ℤ) = (x : ℤ) ^ 2 + 64 * (y : ℤ) ^ 2 := by exact_mod_cast hxy
      linarith
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdiff : (J.re * (8 * (y : ℤ)) - (x : ℤ) * J.im) * (J.re * (8 * (y : ℤ)) + (x : ℤ) * J.im) =
        (p : ℤ) * ((8 * (y : ℤ)) ^ 2 - J.im ^ 2) := by
      calc (J.re * (8 * (y : ℤ)) - (x : ℤ) * J.im) * (J.re * (8 * (y : ℤ)) + (x : ℤ) * J.im)
          = J.re ^ 2 * (8 * (y : ℤ)) ^ 2 - (x : ℤ) ^ 2 * J.im ^ 2 := by ring
        _ = ((p : ℤ) - J.im ^ 2) * (8 * (y : ℤ)) ^ 2 - ((p : ℤ) - (8 * (y : ℤ)) ^ 2) * J.im ^ 2 := by
            rw [show J.re ^ 2 = (p : ℤ) - J.im ^ 2 by linarith [hJ_norm],
                show (x : ℤ) ^ 2 = (p : ℤ) - (8 * (y : ℤ)) ^ 2 by linarith [h2]]
        _ = (p : ℤ) * ((8 * (y : ℤ)) ^ 2 - J.im ^ 2) := by ring
    have huniq_b : J.im ^ 2 = (8 * (y : ℤ)) ^ 2 ∨ J.im ^ 2 = (x : ℤ) ^ 2 := by
      have hcase : ∀ s : ℤ, s ^ 2 = 1 → (p : ℤ) ∣ J.re * (8 * (y : ℤ)) - s * (x : ℤ) * J.im →
          J.im ^ 2 = (8 * (y : ℤ)) ^ 2 ∨ J.im ^ 2 = (x : ℤ) ^ 2 := by
        intro s hs2 hd
        obtain ⟨B, hB⟩ := hd
        have hsq : (J.re * (s * (x : ℤ)) + J.im * (8 * (y : ℤ))) ^ 2 +
            (J.re * (8 * (y : ℤ)) - s * (x : ℤ) * J.im) ^ 2 = (p : ℤ) ^ 2 := by
          calc _ = (J.re ^ 2 + J.im ^ 2) * ((s * (x : ℤ)) ^ 2 + (8 * (y : ℤ)) ^ 2) := by ring
            _ = (p : ℤ) ^ 2 := by rw [hJ_norm, mul_pow, hs2, one_mul, h2]; ring
        rw [hB] at hsq
        have hB_le : B ^ 2 ≤ 1 := by
          have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
          nlinarith [sq_nonneg (J.re * (s * (x : ℤ)) + J.im * (8 * (y : ℤ)))]
        have hB_cases : B = 0 ∨ B = 1 ∨ B = -1 := by
          have h1 : -1 ≤ B := by nlinarith
          have h2 : B ≤ 1 := by nlinarith
          omega
        rcases hB_cases with rfl | rfl | rfl
        · left
          rw [mul_zero] at hB
          have hprod : J.re * (8 * (y : ℤ)) = s * (x : ℤ) * J.im := sub_eq_zero.mp hB
          have : (p : ℤ) * (8 * (y : ℤ)) ^ 2 = (p : ℤ) * J.im ^ 2 := by
            have hsqP := congr_arg (· ^ 2) hprod
            have e1 : J.re ^ 2 * (8 * (y : ℤ)) ^ 2 = (x : ℤ) ^ 2 * J.im ^ 2 := by
              calc J.re ^ 2 * (8 * (y : ℤ)) ^ 2 = (J.re * (8 * (y : ℤ))) ^ 2 := by ring
                _ = (s * (x : ℤ) * J.im) ^ 2 := hsqP
                _ = s ^ 2 * (x : ℤ) ^ 2 * J.im ^ 2 := by ring
                _ = (x : ℤ) ^ 2 * J.im ^ 2 := by rw [hs2, one_mul]
            have hmul : (p : ℤ) * (8 * (y : ℤ)) ^ 2 = (p : ℤ) * J.im ^ 2 := by
              calc (p : ℤ) * (8 * (y : ℤ)) ^ 2 = (J.re ^ 2 + J.im ^ 2) * (8 * (y : ℤ)) ^ 2 := by rw [hJ_norm]
                _ = J.re ^ 2 * (8 * (y : ℤ)) ^ 2 + J.im ^ 2 * (8 * (y : ℤ)) ^ 2 := by ring
                _ = (x : ℤ) ^ 2 * J.im ^ 2 + J.im ^ 2 * (8 * (y : ℤ)) ^ 2 := by rw [e1]
                _ = ((x : ℤ) ^ 2 + (8 * (y : ℤ)) ^ 2) * J.im ^ 2 := by ring
                _ = (p : ℤ) * J.im ^ 2 := by rw [h2]
            exact hmul
          exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) this |>.symm
        · right
          have hA0 : J.re * (s * (x : ℤ)) + J.im * (8 * (y : ℤ)) = 0 := by
            have h0 : (J.re * (s * (x : ℤ)) + J.im * (8 * (y : ℤ))) ^ 2 = 0 := by linarith
            exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h0
          have : (p : ℤ) * (x : ℤ) ^ 2 = (p : ℤ) * J.im ^ 2 := by
            have hsqA := congr_arg (· ^ 2) (eq_neg_of_add_eq_zero_left hA0)
            have e1 : J.re ^ 2 * (x : ℤ) ^ 2 = J.im ^ 2 * (8 * (y : ℤ)) ^ 2 := by
              calc J.re ^ 2 * (x : ℤ) ^ 2 = s ^ 2 * J.re ^ 2 * (x : ℤ) ^ 2 := by rw [hs2, one_mul]
                _ = (J.re * (s * (x : ℤ))) ^ 2 := by ring
                _ = (-(J.im * (8 * (y : ℤ)))) ^ 2 := hsqA
                _ = J.im ^ 2 * (8 * (y : ℤ)) ^ 2 := by ring
            have hmul : (p : ℤ) * (x : ℤ) ^ 2 = (p : ℤ) * J.im ^ 2 := by
              calc (p : ℤ) * (x : ℤ) ^ 2 = (J.re ^ 2 + J.im ^ 2) * (x : ℤ) ^ 2 := by rw [hJ_norm]
                _ = J.re ^ 2 * (x : ℤ) ^ 2 + J.im ^ 2 * (x : ℤ) ^ 2 := by ring
                _ = J.im ^ 2 * (8 * (y : ℤ)) ^ 2 + J.im ^ 2 * (x : ℤ) ^ 2 := by rw [e1]
                _ = ((x : ℤ) ^ 2 + (8 * (y : ℤ)) ^ 2) * J.im ^ 2 := by ring
                _ = (p : ℤ) * J.im ^ 2 := by rw [h2]
            exact hmul
          exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) this |>.symm
        · right
          have hA0 : J.re * (s * (x : ℤ)) + J.im * (8 * (y : ℤ)) = 0 := by
            have h0 : (J.re * (s * (x : ℤ)) + J.im * (8 * (y : ℤ))) ^ 2 = 0 := by linarith
            exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h0
          have : (p : ℤ) * (x : ℤ) ^ 2 = (p : ℤ) * J.im ^ 2 := by
            have hsqA := congr_arg (· ^ 2) (eq_neg_of_add_eq_zero_left hA0)
            have e1 : J.re ^ 2 * (x : ℤ) ^ 2 = J.im ^ 2 * (8 * (y : ℤ)) ^ 2 := by
              calc J.re ^ 2 * (x : ℤ) ^ 2 = s ^ 2 * J.re ^ 2 * (x : ℤ) ^ 2 := by rw [hs2, one_mul]
                _ = (J.re * (s * (x : ℤ))) ^ 2 := by ring
                _ = (-(J.im * (8 * (y : ℤ)))) ^ 2 := hsqA
                _ = J.im ^ 2 * (8 * (y : ℤ)) ^ 2 := by ring
            have hmul : (p : ℤ) * (x : ℤ) ^ 2 = (p : ℤ) * J.im ^ 2 := by
              calc (p : ℤ) * (x : ℤ) ^ 2 = (J.re ^ 2 + J.im ^ 2) * (x : ℤ) ^ 2 := by rw [hJ_norm]
                _ = J.re ^ 2 * (x : ℤ) ^ 2 + J.im ^ 2 * (x : ℤ) ^ 2 := by ring
                _ = J.im ^ 2 * (8 * (y : ℤ)) ^ 2 + J.im ^ 2 * (x : ℤ) ^ 2 := by rw [e1]
                _ = ((x : ℤ) ^ 2 + (8 * (y : ℤ)) ^ 2) * J.im ^ 2 := by ring
                _ = (p : ℤ) * J.im ^ 2 := by rw [h2]
            exact hmul
          exact mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) this |>.symm
      rcases hp_int.dvd_or_dvd (by rw [hdiff]; exact dvd_mul_right (p : ℤ) _) with hd1 | hd2
      · exact hcase 1 (by norm_num) (by simpa using hd1)
      · exact hcase (-1) (by norm_num) (by simpa [sub_eq_add_neg] using hd2)
    have hJim_even : (2 : ℤ) ∣ J.im := dvd_trans (by decide : (2 : ℤ) ∣ 4) hJ_mod4.2
    have hx_odd : (x : ℤ) % 2 = 1 := by
      have hp_odd : (p : ℤ) % 2 = 1 := by obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
      rcases Int.even_or_odd (x : ℤ) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exfalso; rw [hm] at h2
        have h2' : (m + m) ^ 2 + (8 * (y : ℤ)) ^ 2 = 2 * (2 * m ^ 2 + 32 * (y : ℤ) ^ 2) := by ring
        rw [h2'] at h2; omega
      · omega
    rcases huniq_b with h | h
    · have : (8 * (y : ℤ)) ^ 2 = J.im ^ 2 := h.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
      · exact ⟨y, he⟩
      · exact ⟨-y, by linarith⟩
    · exfalso
      obtain ⟨k, hk⟩ := hJim_even
      rw [hk] at h
      have : (x : ℤ) ^ 2 % 4 = 0 := by rw [← h, show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
      have : (x : ℤ) ^ 2 % 4 = 1 := by
        obtain ⟨m, hm⟩ : ∃ m : ℤ, (x : ℤ) = 2 * m + 1 := ⟨(x : ℤ) / 2, by omega⟩
        rw [hm]; ring_nf; omega
      omega


/-! ### Part 3: Dickson quintic criterion for 2 (`p ≡ 1 (mod 5)`) -/

private structure Cyclo5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ

private lemma Cyclo5.eq_of_coords {x y : Cyclo5} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp_all

namespace Cyclo5

private def zero : Cyclo5 := ⟨0, 0, 0, 0⟩
private def one : Cyclo5 := ⟨1, 0, 0, 0⟩
private def add (a b : Cyclo5) : Cyclo5 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩
private def neg (a : Cyclo5) : Cyclo5 := ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
private def ζ : Cyclo5 := ⟨0, 1, 0, 0⟩

-- Multiplication using ζ^4 = -1 - ζ - ζ^2 - ζ^3, ζ^5 = 1, ζ^6 = ζ:
-- coeff of ζ^0: a0 b0 - (a1 b3 + a2 b2 + a3 b1)
-- coeff of ζ^1: a0 b1 + a1 b0 + a3 b3 - (a1 b3 + a2 b2 + a3 b1)
-- coeff of ζ^2: a0 b2 + a1 b1 + a2 b0 - (a1 b3 + a2 b2 + a3 b1)
-- coeff of ζ^3: a0 b3 + a1 b2 + a2 b1 + a3 b0 - (a1 b3 + a2 b2 + a3 b1)
private def mul (a b : Cyclo5) : Cyclo5 :=
  let s4 := a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1
  let s5 := a.c2 * b.c3 + a.c3 * b.c2
  let s6 := a.c3 * b.c3
  ⟨a.c0 * b.c0 + s5 - s4,
   a.c0 * b.c1 + a.c1 * b.c0 + s6 - s4,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - s4,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 - s4⟩

private instance : Zero Cyclo5 := ⟨zero⟩
private instance : One Cyclo5 := ⟨one⟩
private instance : Add Cyclo5 := ⟨add⟩
private instance : Neg Cyclo5 := ⟨neg⟩
private instance : Mul Cyclo5 := ⟨mul⟩

private lemma zero_c0 : (0 : Cyclo5).c0 = 0 := rfl
private lemma zero_c1 : (0 : Cyclo5).c1 = 0 := rfl
private lemma zero_c2 : (0 : Cyclo5).c2 = 0 := rfl
private lemma zero_c3 : (0 : Cyclo5).c3 = 0 := rfl
private lemma one_c0 : (1 : Cyclo5).c0 = 1 := rfl
private lemma one_c1 : (1 : Cyclo5).c1 = 0 := rfl
private lemma one_c2 : (1 : Cyclo5).c2 = 0 := rfl
private lemma one_c3 : (1 : Cyclo5).c3 = 0 := rfl
private lemma add_c0 (a b : Cyclo5) : (a + b).c0 = a.c0 + b.c0 := rfl
private lemma add_c1 (a b : Cyclo5) : (a + b).c1 = a.c1 + b.c1 := rfl
private lemma add_c2 (a b : Cyclo5) : (a + b).c2 = a.c2 + b.c2 := rfl
private lemma add_c3 (a b : Cyclo5) : (a + b).c3 = a.c3 + b.c3 := rfl
private lemma neg_c0 (a : Cyclo5) : (-a).c0 = -a.c0 := rfl
private lemma neg_c1 (a : Cyclo5) : (-a).c1 = -a.c1 := rfl
private lemma neg_c2 (a : Cyclo5) : (-a).c2 = -a.c2 := rfl
private lemma neg_c3 (a : Cyclo5) : (-a).c3 = -a.c3 := rfl
private lemma mul_c0 (a b : Cyclo5) : (a * b).c0 = a.c0 * b.c0 + (a.c2 * b.c3 + a.c3 * b.c2) - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl
private lemma mul_c1 (a b : Cyclo5) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + a.c3 * b.c3 - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl
private lemma mul_c2 (a b : Cyclo5) : (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl
private lemma mul_c3 (a b : Cyclo5) : (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 - (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1) := rfl

private instance : CommRing Cyclo5 where
  add_assoc a b c := by apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3] <;> ring
  zero_add a := by apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3, zero_c0, zero_c1, zero_c2, zero_c3]
  add_zero a := by apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3, zero_c0, zero_c1, zero_c2, zero_c3]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3, neg_c0, neg_c1, neg_c2, neg_c3, zero_c0, zero_c1, zero_c2, zero_c3]
  add_comm a b := by apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3] <;> ring
  left_distrib a b c := by apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3, mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  right_distrib a b c := by apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3, mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  zero_mul a := by apply Cyclo5.eq_of_coords <;> simp [mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1, zero_c2, zero_c3]
  mul_zero a := by apply Cyclo5.eq_of_coords <;> simp [mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1, zero_c2, zero_c3]
  mul_assoc a b c := by apply Cyclo5.eq_of_coords <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  one_mul a := by apply Cyclo5.eq_of_coords <;> simp [mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3]
  mul_one a := by apply Cyclo5.eq_of_coords <;> simp [mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3]
  mul_comm a b := by apply Cyclo5.eq_of_coords <;> simp [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring

private lemma cast_nat (m : ℕ) : (m : Cyclo5) = ⟨m, 0, 0, 0⟩ := by
  induction m with
  | zero => rfl
  | succ k ih => apply Cyclo5.eq_of_coords <;> simp [Nat.cast_add, add_c0, add_c1, add_c2, add_c3, one_c0, one_c1, one_c2, one_c3, ih]

private lemma cast_int (m : ℤ) : (m : Cyclo5) = ⟨m, 0, 0, 0⟩ := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    have h1 : (((k : ℤ) + 1 : ℤ) : Cyclo5) = ((k : ℤ) : Cyclo5) + 1 := Int.cast_add (k : ℤ) 1
    rw [h1, ih]; apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3, one_c0, one_c1, one_c2, one_c3]
  | pred k ih =>
    have h1 : ((-(k : ℤ) - 1 : ℤ) : Cyclo5) = ((-(k : ℤ) : ℤ) : Cyclo5) + (-1) := by
      rw [sub_eq_add_neg, Int.cast_add, Int.cast_neg]; rfl
    rw [h1, ih]; apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3, neg_c0, neg_c1, neg_c2, neg_c3, one_c0, one_c1, one_c2, one_c3] <;> omega

private lemma ζ_pow2 : ζ ^ 2 = ⟨0, 0, 1, 0⟩ := by apply Cyclo5.eq_of_coords <;> simp [pow_two, mul_c0, mul_c1, mul_c2, mul_c3, ζ]
private lemma ζ_pow3 : ζ ^ 3 = ⟨0, 0, 0, 1⟩ := by apply Cyclo5.eq_of_coords <;> simp [pow_succ, mul_c0, mul_c1, mul_c2, mul_c3, ζ]
private lemma ζ_pow4 : ζ ^ 4 = ⟨-1, -1, -1, -1⟩ := by apply Cyclo5.eq_of_coords <;> simp [pow_succ, mul_c0, mul_c1, mul_c2, mul_c3, ζ]
private lemma ζ_pow5 : ζ ^ 5 = 1 := by apply Cyclo5.eq_of_coords <;> simp [pow_succ, mul_c0, mul_c1, mul_c2, mul_c3, ζ, one_c0, one_c1, one_c2, one_c3]

private lemma ζ_ne_pow {r : ℕ} (h1 : 0 < r) (h2 : r < 5) : ζ ^ r ≠ 1 := by
  interval_cases r
  · intro h; have := congr_arg c1 h; simp [ζ, one_c1] at this
  · intro h; have := congr_arg c2 h; simp [ζ_pow2, one_c2] at this
  · intro h; have := congr_arg c3 h; simp [ζ_pow3, one_c3] at this
  · intro h; have := congr_arg c1 h; simp [ζ_pow4, one_c1] at this

-- Galois automorphisms: σ_2 (ζ ↦ ζ^2), σ_3 (ζ ↦ ζ^3), σ_4 = conj (ζ ↦ ζ^4)
private def σ2Fun (a : Cyclo5) : Cyclo5 :=
  ⟨a.c0 - a.c2, -a.c2 + a.c3, a.c1 - a.c2, -a.c2⟩

private def σ3Fun (a : Cyclo5) : Cyclo5 :=
  ⟨a.c0 - a.c3, a.c2 - a.c3, -a.c3, a.c1 - a.c3⟩

private def conjFun (a : Cyclo5) : Cyclo5 :=
  ⟨a.c0 - a.c1, -a.c1, a.c3 - a.c1, a.c2 - a.c1⟩

private def σ2 : Cyclo5 →+* Cyclo5 where
  toFun := σ2Fun
  map_one' := by apply Cyclo5.eq_of_coords <;> simp [σ2Fun, one_c0, one_c1, one_c2, one_c3]
  map_mul' a b := by apply Cyclo5.eq_of_coords <;> simp [σ2Fun, mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  map_zero' := by apply Cyclo5.eq_of_coords <;> simp [σ2Fun, zero_c0, zero_c1, zero_c2, zero_c3]
  map_add' a b := by apply Cyclo5.eq_of_coords <;> simp [σ2Fun, add_c0, add_c1, add_c2, add_c3] <;> ring

private def σ3 : Cyclo5 →+* Cyclo5 where
  toFun := σ3Fun
  map_one' := by apply Cyclo5.eq_of_coords <;> simp [σ3Fun, one_c0, one_c1, one_c2, one_c3]
  map_mul' a b := by apply Cyclo5.eq_of_coords <;> simp [σ3Fun, mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  map_zero' := by apply Cyclo5.eq_of_coords <;> simp [σ3Fun, zero_c0, zero_c1, zero_c2, zero_c3]
  map_add' a b := by apply Cyclo5.eq_of_coords <;> simp [σ3Fun, add_c0, add_c1, add_c2, add_c3] <;> ring

private def conj : Cyclo5 →+* Cyclo5 where
  toFun := conjFun
  map_one' := by apply Cyclo5.eq_of_coords <;> simp [conjFun, one_c0, one_c1, one_c2, one_c3]
  map_mul' a b := by apply Cyclo5.eq_of_coords <;> simp [conjFun, mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  map_zero' := by apply Cyclo5.eq_of_coords <;> simp [conjFun, zero_c0, zero_c1, zero_c2, zero_c3]
  map_add' a b := by apply Cyclo5.eq_of_coords <;> simp [conjFun, add_c0, add_c1, add_c2, add_c3] <;> ring

private lemma σ2_ζ : σ2 ζ = ζ ^ 2 := by rw [ζ_pow2]; apply Cyclo5.eq_of_coords <;> simp [σ2, σ2Fun, ζ]
private lemma σ3_ζ : σ3 ζ = ζ ^ 3 := by rw [ζ_pow3]; apply Cyclo5.eq_of_coords <;> simp [σ3, σ3Fun, ζ]
private lemma conj_ζ : conj ζ = ζ ^ 4 := by rw [ζ_pow4]; apply Cyclo5.eq_of_coords <;> simp [conj, conjFun, ζ]
private lemma conj_conj (a : Cyclo5) : conj (conj a) = a := by
  apply Cyclo5.eq_of_coords <;> simp [conj, conjFun] <;> ring
private lemma σ2_σ3 (a : Cyclo5) : σ2 (σ3 a) = a := by
  apply Cyclo5.eq_of_coords <;> simp [σ2, σ2Fun, σ3, σ3Fun] <;> ring
private lemma σ3_σ2 (a : Cyclo5) : σ3 (σ2 a) = a := by
  apply Cyclo5.eq_of_coords <;> simp [σ2, σ2Fun, σ3, σ3Fun] <;> ring
private lemma σ2_σ2 (a : Cyclo5) : σ2 (σ2 a) = conj a := by
  apply Cyclo5.eq_of_coords <;> simp [σ2, σ2Fun, conj, conjFun] <;> ring
private lemma σ2_conj (a : Cyclo5) : σ2 (conj a) = σ3 a := by
  apply Cyclo5.eq_of_coords <;> simp [σ2, σ2Fun, conj, conjFun, σ3, σ3Fun] <;> ring
private lemma σ3_conj (a : Cyclo5) : σ3 (conj a) = σ2 a := by
  apply Cyclo5.eq_of_coords <;> simp [σ2, σ2Fun, conj, conjFun, σ3, σ3Fun] <;> ring

-- Symmetric coordinates: a = b1*ζ + b2*ζ^2 + b3*ζ^3 + b4*ζ^4, where b_k = c_k - c0 (and b4 = -c0)
private def norm (a : Cyclo5) : ℤ := (a * σ2 a * σ3 a * conj a).c0

private lemma mul_σ2_σ3_conj (a : Cyclo5) : a * σ2 a * σ3 a * conj a = (norm a : Cyclo5) := by
  rw [cast_int]
  apply Cyclo5.eq_of_coords <;> simp [norm, mul_c0, mul_c1, mul_c2, mul_c3, σ2, σ2Fun, σ3, σ3Fun, conj, conjFun] <;> ring

private lemma norm_mul (a b : Cyclo5) : norm (a * b) = norm a * norm b := by
  have h : ((norm (a * b) : ℤ) : Cyclo5) = ((norm a * norm b : ℤ) : Cyclo5) := by
    rw [Int.cast_mul, ← mul_σ2_σ3_conj, ← mul_σ2_σ3_conj, ← mul_σ2_σ3_conj,
      map_mul, map_mul, map_mul]; ring
  have h0 := congr_arg c0 h; rw [cast_int, cast_int] at h0; exact h0

private lemma norm_one : norm 1 = 1 := by simp [norm, one_c0]
private lemma norm_zero : norm 0 = 0 := by simp [norm, zero_c0]
private lemma norm_int (m : ℤ) : norm (m : Cyclo5) = m ^ 4 := by
  have h : ((norm (m : Cyclo5) : ℤ) : Cyclo5) = ((m ^ 4 : ℤ) : Cyclo5) := by
    rw [← mul_σ2_σ3_conj]; simp only [map_intCast, Int.cast_pow]; ring
  have hl := congr_arg c0 (cast_int (norm (m : Cyclo5)))
  have hr := congr_arg c0 (cast_int (m ^ 4))
  exact hl.symm.trans ((congr_arg c0 h).trans hr)
private lemma norm_σ2 (a : Cyclo5) : norm (σ2 a) = norm a := by
  have h : ((norm (σ2 a) : ℤ) : Cyclo5) = ((norm a : ℤ) : Cyclo5) := by
    rw [← mul_σ2_σ3_conj (σ2 a), ← mul_σ2_σ3_conj a, σ2_σ2]
    have h32 : σ3 (σ2 a) = a := σ3_σ2 a
    have hcj : conj (σ2 a) = σ3 a := by apply Cyclo5.eq_of_coords <;> simp [conj, conjFun, σ2, σ2Fun, σ3, σ3Fun] <;> ring
    rw [h32, hcj]; ring
  have h0 := congr_arg c0 h; rw [cast_int, cast_int] at h0; exact h0
private lemma norm_σ3 (a : Cyclo5) : norm (σ3 a) = norm a := by
  have h := norm_σ2 (σ3 a); rw [σ2_σ3] at h; exact h.symm
private lemma norm_conj (a : Cyclo5) : norm (conj a) = norm a := by
  have h : ((norm (conj a) : ℤ) : Cyclo5) = ((norm a : ℤ) : Cyclo5) := by
    rw [← mul_σ2_σ3_conj (conj a), ← mul_σ2_σ3_conj a, conj_conj, σ2_conj, σ3_conj]; ring
  have h0 := congr_arg c0 h; rw [cast_int, cast_int] at h0; exact h0

private lemma trace_eq (a : Cyclo5) : a + σ2 a + σ3 a + conj a = (4 * a.c0 - a.c1 - a.c2 - a.c3 : ℤ) := by
  rw [cast_int]; apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3, σ2, σ2Fun, σ3, σ3Fun, conj, conjFun] <;> ring

-- Embedding Cyclo5 →+* ℂ for exact positivity & Parseval!
private noncomputable def ζC : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma ζC_pow5 : ζC ^ 5 = 1 := by
  dsimp only [ζC]; rw [← Complex.exp_nat_mul]
  have : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

private lemma ζC_ne_one : ζC ≠ 1 := by
  intro h
  have := (Complex.exp_eq_one_iff.mp h)
  obtain ⟨k, hk⟩ := this
  have h1 : (1 : ℝ) = 5 * (k : ℝ) := by
    have him := congr_arg Complex.im hk
    simp only [Complex.mul_im, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, zero_mul,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h2 : (2 : ℝ) * Real.pi / 5 = (k : ℝ) * (2 * Real.pi) := by simpa using him
    field_simp at h2; nlinarith
  have hk_int : (5 : ℤ) * k = 1 := by exact_mod_cast h1.symm
  omega

private lemma ζC_sum_zero : 1 + ζC + ζC ^ 2 + ζC ^ 3 + ζC ^ 4 = 0 := by
  have hfac : (ζC - 1) * (1 + ζC + ζC ^ 2 + ζC ^ 3 + ζC ^ 4) = 0 := by
    linear_combination ζC_pow5
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ζC_ne_one)

private noncomputable def toC : Cyclo5 →+* ℂ where
  toFun a := (a.c0 : ℂ) + (a.c1 : ℂ) * ζC + (a.c2 : ℂ) * ζC ^ 2 + (a.c3 : ℂ) * ζC ^ 3
  map_one' := by simp [one_c0, one_c1, one_c2, one_c3]
  map_zero' := by simp [zero_c0, zero_c1, zero_c2, zero_c3]
  map_add' a b := by simp [add_c0, add_c1, add_c2, add_c3]; ring
  map_mul' a b := by
    simp only [mul_c0, mul_c1, mul_c2, mul_c3, Int.cast_sub, Int.cast_add, Int.cast_mul]
    have h4 : ζC ^ 4 = -1 - ζC - ζC ^ 2 - ζC ^ 3 := by linear_combination ζC_sum_zero
    have h5 : ζC ^ 5 = 1 := ζC_pow5
    have h6 : ζC ^ 6 = ζC := by rw [pow_succ, h5, one_mul]
    linear_combination
      (a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 : ℂ) * (-h4) +
      (a.c2 * b.c3 + a.c3 * b.c2 : ℂ) * (-h5) +
      (a.c3 * b.c3 : ℂ) * (-h6)

private lemma toC_conj (a : Cyclo5) : toC (conj a) = starRingEnd ℂ (toC a) := by
  have hcz : starRingEnd ℂ ζC = ζC ^ 4 := by
    have hnorm : Complex.normSq ζC = 1 := by
      dsimp only [ζC]; rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have hmul : ζC * starRingEnd ℂ ζC = 1 := by
      rw [Complex.mul_conj, hnorm]; norm_num
    calc starRingEnd ℂ ζC = starRingEnd ℂ ζC * (ζC * ζC ^ 4) := by rw [← pow_succ', ζC_pow5, mul_one]
      _ = (ζC * starRingEnd ℂ ζC) * ζC ^ 4 := by ring
      _ = ζC ^ 4 := by rw [hmul, one_mul]
  have h1 := congr_arg toC (rfl : conj a = conj a)
  simp only [toC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, conj, conjFun,
    Int.cast_sub, Int.cast_neg, map_add, map_mul, map_pow, map_intCast, hcz]
  have h4 : ζC ^ 4 = -1 - ζC - ζC ^ 2 - ζC ^ 3 := by linear_combination ζC_sum_zero
  have h5 : ζC ^ 5 = 1 := ζC_pow5
  have h8 : (ζC ^ 4) ^ 2 = ζC ^ 3 := by rw [← pow_mul, show 4 * 2 = 5 + 3 by decide, pow_add, h5, one_mul]
  have h12 : (ζC ^ 4) ^ 3 = ζC ^ 2 := by rw [← pow_mul, show 4 * 3 = 5 * 2 + 2 by decide, pow_add, pow_mul, h5, one_pow, one_mul]
  rw [h8, h12, h4]; ring

private lemma norm_cast_real (a : Cyclo5) :
    ((norm a : ℤ) : ℝ) = Complex.normSq (toC a) * Complex.normSq (toC (σ2 a)) := by
  have h1 : (norm a : ℂ) = (toC a * starRingEnd ℂ (toC a)) * (toC (σ2 a) * starRingEnd ℂ (toC (σ2 a))) := by
    have hmul : ((norm a : ℤ) : Cyclo5) = (a * conj a) * (σ2 a * conj (σ2 a)) := by
      rw [← mul_σ2_σ3_conj]
      have : conj (σ2 a) = σ3 a := by apply Cyclo5.eq_of_coords <;> simp [conj, conjFun, σ2, σ2Fun, σ3, σ3Fun] <;> ring
      rw [this]; ring
    have := congr_arg toC hmul
    simp only [map_intCast, map_mul, toC_conj] at this
    exact this
  rw [Complex.mul_conj, Complex.mul_conj] at h1
  exact_mod_cast h1

private lemma norm_nonneg (a : Cyclo5) : 0 ≤ norm a := by
  have h : (0 : ℝ) ≤ (norm a : ℝ) := by
    rw [norm_cast_real]
    exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  exact_mod_cast h

private lemma norm_eq_zero_iff (a : Cyclo5) : norm a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hr : Complex.normSq (toC a) * Complex.normSq (toC (σ2 a)) = 0 := by
      rw [← norm_cast_real, h]; simp
    have htoC_zero : ∀ x : Cyclo5, toC x = 0 → x = 0 := by
      intro x hx
      -- Linear independence of 1, ζC, ζC^2, ζC^3 over ℚ (by minimal polynomial Φ_5!)
      let p : Polynomial ℚ :=
        Polynomial.C (x.c0 : ℚ) + Polynomial.C (x.c1 : ℚ) * Polynomial.X +
        Polynomial.C (x.c2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (x.c3 : ℚ) * Polynomial.X ^ 3
      have hroot : Polynomial.aeval ζC p = 0 := by simpa [p, toC] using hx
      have hirr : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
        Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5)
      have hprim : IsPrimitiveRoot ζC 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
      have hdvd : Polynomial.cyclotomic 5 ℚ ∣ p := by
        have hmin_root : Polynomial.aeval ζC (Polynomial.cyclotomic 5 ℚ) = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
          exact hprim.isRoot_cyclotomic (by decide : 0 < 5)
        have hmin : minpoly ℚ ζC = Polynomial.cyclotomic 5 ℚ :=
          (minpoly.eq_of_irreducible_of_monic hirr hmin_root (Polynomial.cyclotomic.monic 5 ℚ)).symm
        rw [← hmin]; exact minpoly.dvd ℚ ζC hroot
      have hp0 : p = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd hne
        have hcyc_deg : (Polynomial.cyclotomic 5 ℚ).natDegree = 4 := by
          rw [Polynomial.natDegree_cyclotomic]; decide
        have hp_deg : p.natDegree ≤ 3 := by
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (Polynomial.natDegree_mul_le.trans (by simp)))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (Polynomial.natDegree_mul_le.trans (by simp)))
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
        omega
      apply Cyclo5.eq_of_coords
      · exact_mod_cast (by simpa [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using congr_arg (fun q : Polynomial ℚ => q.coeff 0) hp0 : (x.c0 : ℚ) = 0)
      · have hc : p.coeff 1 = 0 := by rw [hp0]; rfl
        dsimp only [p] at hc
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow] at hc
        norm_num at hc; exact_mod_cast hc
      · have hc : p.coeff 2 = 0 := by rw [hp0]; rfl
        dsimp only [p] at hc
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow] at hc
        norm_num at hc; exact_mod_cast hc
      · have hc : p.coeff 3 = 0 := by rw [hp0]; rfl
        dsimp only [p] at hc
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow] at hc
        norm_num at hc; exact_mod_cast hc
    rcases mul_eq_zero.mp hr with h1 | h2
    · exact htoC_zero a (Complex.normSq_eq_zero.mp h1)
    · have hσ := htoC_zero (σ2 a) (Complex.normSq_eq_zero.mp h2)
      have := congr_arg σ3 hσ; rwa [σ3_σ2, map_zero] at this
  · rintro rfl; exact norm_zero

private lemma eq_zero_of_mul_eq_zero {a b : Cyclo5} (hab : a * b = 0) : a = 0 ∨ b = 0 := by
  have h0 : norm a * norm b = 0 := by rw [← norm_mul, hab, norm_zero]
  rcases mul_eq_zero.mp h0 with ha | hb
  · exact Or.inl ((norm_eq_zero_iff a).mp ha)
  · exact Or.inr ((norm_eq_zero_iff b).mp hb)

private instance : IsDomain Cyclo5 :=
  haveI : Nontrivial Cyclo5 := ⟨⟨0, 1, fun h => by have := congr_arg c0 h; simp [zero_c0, one_c0] at this⟩⟩
  haveI : IsCancelMulZero Cyclo5 :=
    { mul_left_cancel_of_ne_zero := fun {a} ha {b c} h => by
        have h' : a * b = a * c := h
        have hsub : a * (b - c) = 0 := by rw [mul_sub, h', sub_self]
        exact sub_eq_zero.mp ((eq_zero_of_mul_eq_zero hsub).resolve_left ha)
      mul_right_cancel_of_ne_zero := fun {a} ha {b c} h => by
        have h' : b * a = c * a := h
        have hsub : (b - c) * a = 0 := by rw [sub_mul, h', sub_self]
        exact sub_eq_zero.mp ((eq_zero_of_mul_eq_zero hsub).resolve_right ha) }
  IsDomain.mk

-- Parseval identity: |∑_{k=0}^4 q_k ζ^k|^2 + |∑_{k=0}^4 q_k ζ^{2k}|^2 = (5/2) ∑ (q_k - μ)^2!
private lemma parseval_five (q : Fin 5 → ℝ) :
    let v1 : ℂ := ∑ k : Fin 5, (q k : ℂ) * ζC ^ k.val
    let v2 : ℂ := ∑ k : Fin 5, (q k : ℂ) * ζC ^ (2 * k.val)
    let μ : ℝ := (∑ k : Fin 5, q k) / 5
    Complex.normSq v1 + Complex.normSq v2 = (5 / 2 : ℝ) * ∑ k : Fin 5, (q k - μ) ^ 2 := by
  intro v1 v2 μ
  have hsum_all : ∑ j : Fin 5, Complex.normSq (∑ k : Fin 5, (q k : ℂ) * ζC ^ (j.val * k.val)) =
      5 * ∑ k : Fin 5, (q k) ^ 2 := by
    have horth : ∀ k1 k2 : Fin 5,
        ∑ j : Fin 5, ζC ^ (j.val * k1.val) * (starRingEnd ℂ ζC) ^ (j.val * k2.val) =
        if k1 = k2 then (5 : ℂ) else 0 := by
      intro k1 k2
      have hcz : starRingEnd ℂ ζC = ζC ^ 4 := by
        have hnorm : Complex.normSq ζC = 1 := by
          dsimp only [ζC]; rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
          simp [Complex.mul_re, Complex.div_ofNat_re]
        have hmul : ζC * starRingEnd ℂ ζC = 1 := by rw [Complex.mul_conj, hnorm]; norm_num
        calc starRingEnd ℂ ζC = starRingEnd ℂ ζC * (ζC * ζC ^ 4) := by rw [← pow_succ', ζC_pow5, mul_one]
          _ = (ζC * starRingEnd ℂ ζC) * ζC ^ 4 := by ring
          _ = ζC ^ 4 := by rw [hmul, one_mul]
      rw [hcz]
      by_cases heq : k1 = k2
      · subst heq
        have h1 : ∀ j : Fin 5, ζC ^ (j.val * k1.val) * (ζC ^ 4) ^ (j.val * k1.val) = 1 := by
          intro j; rw [← mul_pow, ← pow_succ', ζC_pow5, one_pow]
        simp [h1]
      · rw [if_neg heq]
        set d := (k1.val + 4 * k2.val) % 5
        have hd_ne : d ≠ 0 := by
          intro hz; apply heq; apply Fin.ext; have := k1.isLt; have := k2.isLt; omega
        have hterm : ∀ j : Fin 5, ζC ^ (j.val * k1.val) * (ζC ^ 4) ^ (j.val * k2.val) = (ζC ^ d) ^ j.val := by
          intro j
          rw [← pow_mul, ← pow_add, ← pow_mul]
          have hmod : j.val * k1.val + 4 * (j.val * k2.val) ≡ d * j.val [MOD 5] := by
            have : j.val * k1.val + 4 * (j.val * k2.val) = (k1.val + 4 * k2.val) * j.val := by ring
            rw [this]; exact Nat.ModEq.mul_right j.val (Nat.mod_modEq _ _).symm
          have hred : ∀ m : ℕ, ζC ^ m = ζC ^ (m % 5) := fun m => by
            conv_lhs => rw [← Nat.div_add_mod m 5]
            rw [pow_add, pow_mul, ζC_pow5, one_pow, one_mul]
          rw [hred (j.val * k1.val + 4 * (j.val * k2.val)), hred (d * j.val), hmod]
        simp_rw [hterm]
        have hζd_ne : ζC ^ d ≠ 1 := by
          intro h
          have : d < 5 := Nat.mod_lt _ (by decide)
          have hpow := (Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one_iff_dvd d |>.mp h
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) hpow; omega
        have hfac : (ζC ^ d - 1) * ∑ j : Fin 5, (ζC ^ d) ^ j.val = (ζC ^ d) ^ 5 - 1 := by
          rw [Fin.sum_univ_five]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]; ring
        have h5 : (ζC ^ d) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, ζC_pow5, one_pow]
        rw [h5, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζd_ne)
    have hC : ((∑ j : Fin 5, Complex.normSq (∑ k : Fin 5, (q k : ℂ) * ζC ^ (j.val * k.val)) : ℝ) : ℂ) =
        ((5 * ∑ k : Fin 5, (q k) ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp_rw [← Complex.mul_conj, map_sum, map_mul, map_pow, Complex.conj_ofReal,
        Finset.sum_mul, Finset.mul_sum]
      calc ∑ j : Fin 5, ∑ k1 : Fin 5, ∑ k2 : Fin 5,
            (q k1 : ℂ) * ζC ^ (j.val * k1.val) * ((q k2 : ℂ) * (starRingEnd ℂ ζC) ^ (j.val * k2.val))
          = ∑ k1 : Fin 5, ∑ k2 : Fin 5, (q k1 : ℂ) * (q k2 : ℂ) *
              ∑ j : Fin 5, ζC ^ (j.val * k1.val) * (starRingEnd ℂ ζC) ^ (j.val * k2.val) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k1 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k2 _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = 5 * ∑ k1 : Fin 5, (q k1 : ℂ) ^ 2 := by
            simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k1 _ => by ring
        _ = ∑ i : Fin 5, 5 * (q i : ℂ) ^ 2 := Finset.mul_sum _ _ _
    exact_mod_cast hC
  have hv0 : Complex.normSq (∑ k : Fin 5, (q k : ℂ) * ζC ^ (0 * k.val)) = (∑ k : Fin 5, q k) ^ 2 := by
    simp only [zero_mul, pow_zero, mul_one, ← Complex.ofReal_sum, Complex.normSq_ofReal]; ring
  have hv3 : Complex.normSq (∑ k : Fin 5, (q k : ℂ) * ζC ^ (3 * k.val)) = Complex.normSq v2 := by
    have hconj : starRingEnd ℂ v2 = ∑ k : Fin 5, (q k : ℂ) * ζC ^ (3 * k.val) := by
      have hcz : starRingEnd ℂ ζC = ζC ^ 4 := by
        have hnorm : Complex.normSq ζC = 1 := by
          dsimp only [ζC]; rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
          simp [Complex.mul_re, Complex.div_ofNat_re]
        have hmul : ζC * starRingEnd ℂ ζC = 1 := by rw [Complex.mul_conj, hnorm]; norm_num
        calc starRingEnd ℂ ζC = starRingEnd ℂ ζC * (ζC * ζC ^ 4) := by rw [← pow_succ', ζC_pow5, mul_one]
          _ = (ζC * starRingEnd ℂ ζC) * ζC ^ 4 := by ring
          _ = ζC ^ 4 := by rw [hmul, one_mul]
      dsimp only [v2]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal, map_pow, hcz, ← pow_mul]
      congr 1
      have hred : ∀ m : ℕ, ζC ^ m = ζC ^ (m % 5) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m 5]
        rw [pow_add, pow_mul, ζC_pow5, one_pow, one_mul]
      rw [hred (4 * (2 * k.val)), hred (3 * k.val)]; congr 1; omega
    rw [← hconj, Complex.normSq_conj]
  have hv4 : Complex.normSq (∑ k : Fin 5, (q k : ℂ) * ζC ^ (4 * k.val)) = Complex.normSq v1 := by
    have hconj : starRingEnd ℂ v1 = ∑ k : Fin 5, (q k : ℂ) * ζC ^ (4 * k.val) := by
      have hcz : starRingEnd ℂ ζC = ζC ^ 4 := by
        have hnorm : Complex.normSq ζC = 1 := by
          dsimp only [ζC]; rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
          simp [Complex.mul_re, Complex.div_ofNat_re]
        have hmul : ζC * starRingEnd ℂ ζC = 1 := by rw [Complex.mul_conj, hnorm]; norm_num
        calc starRingEnd ℂ ζC = starRingEnd ℂ ζC * (ζC * ζC ^ 4) := by rw [← pow_succ', ζC_pow5, mul_one]
          _ = (ζC * starRingEnd ℂ ζC) * ζC ^ 4 := by ring
          _ = ζC ^ 4 := by rw [hmul, one_mul]
      dsimp only [v1]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal, map_pow, hcz, ← pow_mul]
    rw [← hconj, Complex.normSq_conj]
  rw [Fin.sum_univ_five] at hsum_all
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, one_mul] at hsum_all
  rw [hv0, hv3, hv4] at hsum_all
  have hvar : ∑ k : Fin 5, (q k - μ) ^ 2 = (∑ k : Fin 5, (q k) ^ 2) - (∑ k : Fin 5, q k) ^ 2 / 5 := by
    have : ∀ k : Fin 5, (q k - μ) ^ 2 = (q k) ^ 2 - 2 * μ * q k + μ ^ 2 := fun k => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [μ]; ring
  rw [hvar]; dsimp only [v1, v2] at *; linarith

-- Exact 1-step Euclidean division in Cyclo5 using our 5-gap circle lemma!
private lemma exists_div_mod (a b : Cyclo5) (hb : b ≠ 0) :
    ∃ q r : Cyclo5, a = q * b + r ∧ norm r < norm b := by
  -- Form a * σ2 b * σ3 b * conj b = norm b * (a / b)
  let N : ℤ := norm b
  have hN_pos : 0 < N := lt_of_le_of_ne (norm_nonneg b) (Ne.symm (mt (norm_eq_zero_iff b).mp hb))
  let num : Cyclo5 := a * σ2 b * σ3 b * conj b
  -- Exact rational coords x_k = num_k / N (with x_4 = 0)
  let x : Fin 5 → ℚ := ![
    (num.c0 : ℚ) / (N : ℚ), (num.c1 : ℚ) / (N : ℚ),
    (num.c2 : ℚ) / (N : ℚ), (num.c3 : ℚ) / (N : ℚ), 0]
  -- Fractional parts f_k ∈ [0, 1)
  let fl (k : Fin 5) : ℤ := ⌊x k⌋
  let f (k : Fin 5) : ℚ := x k - (fl k : ℚ)
  have hf_bounds : ∀ k : Fin 5, 0 ≤ f k ∧ f k < 1 := fun k =>
    ⟨Int.fract_nonneg (x k), Int.fract_lt_one (x k)⟩
  -- Pick j : Fin 5 minimizing the max of {(f k - f j) mod 1}!
  have hex_shift : ∃ j : Fin 5, ∀ k : Fin 5,
      let u := if f k < f j then f k - f j + 1 else f k - f j
      0 ≤ u ∧ u ≤ 4 / 5 := by
    -- Pigeonhole on the 5 sorted fractional parts: max cyclic gap ≥ 1/5!
    let l := (List.finRange 5).map f |>.mergeSort (· ≤ ·)
    have hlen : l.length = 5 := by simp [l]
    let s : Fin 5 → ℚ := fun i => l.get (i.cast hlen.symm)
    have hs_sorted : ∀ i j : Fin 5, i ≤ j → s i ≤ s j := by
      intro i j hij
      have hp' : l.Pairwise (fun a b => decide (a ≤ b) = true) :=
        List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
          (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
          (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b) _
      have hp : l.Pairwise (· ≤ ·) := hp'.imp fun h => of_decide_eq_true h
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_get.mp hp) (i.cast hlen.symm) (j.cast hlen.symm) hlt
    have hs_mem : ∀ i : Fin 5, ∃ k : Fin 5, f k = s i := by
      intro i
      have h1 : s i ∈ l := List.get_mem _ _
      have h2 : s i ∈ (List.finRange 5).map f := (List.mergeSort_perm _ _).mem_iff.mp h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h2
      exact ⟨k, hk⟩
    have hf_in_s : ∀ k : Fin 5, ∃ i : Fin 5, s i = f k := by
      intro k
      have h1 : f k ∈ (List.finRange 5).map f := List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      have h2 : f k ∈ l := (List.mergeSort_perm _ _).mem_iff.mpr h1
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp h2
      exact ⟨i.cast hlen, hi⟩
    have hs_b0 : 0 ≤ s 0 := by obtain ⟨k, hk⟩ := hs_mem 0; rw [← hk]; exact (hf_bounds k).1
    have hs_b4 : s 4 < 1 := by obtain ⟨k, hk⟩ := hs_mem 4; rw [← hk]; exact (hf_bounds k).2
    -- 5 gaps sum to 1, so at least one gap ≥ 1/5!
    have hgap : (1 / 5 : ℚ) ≤ s 1 - s 0 ∨ (1 / 5 : ℚ) ≤ s 2 - s 1 ∨
        (1 / 5 : ℚ) ≤ s 3 - s 2 ∨ (1 / 5 : ℚ) ≤ s 4 - s 3 ∨ (1 / 5 : ℚ) ≤ s 0 + 1 - s 4 := by
      by_contra h; push Not at h; linarith
    have hpick : ∀ i : Fin 5, (∀ t : Fin 5,
        let u := if s t < s i then s t - s i + 1 else s t - s i
        0 ≤ u ∧ u ≤ 4 / 5) → ∃ j : Fin 5, ∀ k : Fin 5,
        let u := if f k < f j then f k - f j + 1 else f k - f j
        0 ≤ u ∧ u ≤ 4 / 5 := by
      intro i hi
      obtain ⟨j, hj⟩ := hs_mem i
      refine ⟨j, fun k => ?_⟩
      obtain ⟨t, ht⟩ := hf_in_s k
      rw [hj, ← ht]; exact hi t
    have h0 : s 0 ≤ s 1 := hs_sorted 0 1 (by decide)
    have h1 : s 1 ≤ s 2 := hs_sorted 1 2 (by decide)
    have h2 : s 2 ≤ s 3 := hs_sorted 2 3 (by decide)
    have h3 : s 3 ≤ s 4 := hs_sorted 3 4 (by decide)
    rcases hgap with g1 | g2 | g3 | g4 | g5
    · refine hpick 1 fun t => ?_
      fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
      · rw [if_neg (not_lt.mpr h1)]; exact ⟨by linarith, by linarith⟩
      · rw [if_neg (not_lt.mpr (by linarith))]; exact ⟨by linarith, by linarith⟩
      · rw [if_neg (not_lt.mpr (by linarith))]; exact ⟨by linarith, by linarith⟩
    · refine hpick 2 fun t => ?_
      fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
      · rw [if_neg (not_lt.mpr h2)]; exact ⟨by linarith, by linarith⟩
      · rw [if_neg (not_lt.mpr (by linarith))]; exact ⟨by linarith, by linarith⟩
    · refine hpick 3 fun t => ?_
      fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
      · rw [if_neg (not_lt.mpr h3)]; exact ⟨by linarith, by linarith⟩
    · refine hpick 4 fun t => ?_
      fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
      · split_ifs <;> constructor <;> linarith
    · refine hpick 0 fun t => ?_
      fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · split_ifs <;> constructor <;> linarith
      · rw [if_neg (not_lt.mpr h0)]; exact ⟨by linarith, by linarith⟩
      · rw [if_neg (not_lt.mpr (by linarith))]; exact ⟨by linarith, by linarith⟩
      · rw [if_neg (not_lt.mpr (by linarith))]; exact ⟨by linarith, by linarith⟩
      · rw [if_neg (not_lt.mpr (by linarith))]; exact ⟨by linarith, by linarith⟩
  obtain ⟨j, hj⟩ := hex_shift
  let m (k : Fin 5) : ℤ := fl k - if f k < f j then 1 else 0
  let u (k : Fin 5) : ℚ := if f k < f j then f k - f j + 1 else f k - f j
  -- Define q = ∑_{k=0}^4 m_k ζ^k = (m0-m4) + (m1-m4)ζ + (m2-m4)ζ^2 + (m3-m4)ζ^3!
  let q : Cyclo5 := ⟨m 0 - m 4, m 1 - m 4, m 2 - m 4, m 3 - m 4⟩
  let r : Cyclo5 := a - q * b
  refine ⟨q, r, by dsimp only [r]; ring, ?_⟩
  -- Compute toC r / toC b = ∑ u_k ζ^k!
  let ur (k : Fin 5) : ℝ := (u k : ℝ)
  have hu_b : ∀ k : Fin 5, 0 ≤ ur k ∧ ur k ≤ 4 / 5 := fun k => by
    have hk := hj k; dsimp only [ur, u]
    refine ⟨?_, ?_⟩
    · exact_mod_cast hk.1
    · have h2 : ((if f k < f j then f k - f j + 1 else f k - f j : ℚ) : ℝ) ≤ ((4 / 5 : ℚ) : ℝ) := by exact_mod_cast hk.2
      simpa using h2
  have hvar_lt : ∑ k : Fin 5, (ur k - (∑ i : Fin 5, ur i) / 5) ^ 2 < 4 / 5 := by
    let S : ℝ := ∑ k : Fin 5, ur k
    have hvar_eq : ∑ k : Fin 5, (ur k - S / 5) ^ 2 = (∑ k : Fin 5, (ur k) ^ 2) - S ^ 2 / 5 := by
      have : ∀ k : Fin 5, (ur k - S / 5) ^ 2 = (ur k) ^ 2 - 2 * (S / 5) * ur k + (S / 5) ^ 2 := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [S]; ring
    rw [hvar_eq]
    have hle_each : ∀ k : Fin 5, (ur k) ^ 2 ≤ (4 / 5 : ℝ) * ur k := fun k => by
      nlinarith [(hu_b k).1, (hu_b k).2]
    have hsum_le : ∑ k : Fin 5, (ur k) ^ 2 ≤ (4 / 5 : ℝ) * S := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hle_each k
    have hquad : (4 / 5 : ℝ) * S - S ^ 2 / 5 ≤ 4 / 5 := by nlinarith [sq_nonneg (S - 2)]
    by_contra hge; push Not at hge
    have hS2 : S = 2 := by nlinarith [sq_nonneg (S - 2)]
    have heq_each : ∀ k : Fin 5, ur k = 0 ∨ ur k = 4 / 5 := by
      have hsum_eq : ∑ k : Fin 5, ((4 / 5 : ℝ) * ur k - (ur k) ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
      intro k
      have hk0 : (4 / 5 : ℝ) * ur k - (ur k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by linarith [hle_each i])).mp hsum_eq k (Finset.mem_univ k)
      rcases mul_eq_zero.mp (by linear_combination hk0 : ur k * (4 / 5 - ur k) = 0) with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    let c : ℕ := (Finset.univ.filter fun k : Fin 5 => ur k = 4 / 5).card
    have hSc : S = (4 / 5 : ℝ) * (c : ℝ) := by
      dsimp only [S]
      have : ∀ k : Fin 5, ur k = if ur k = 4 / 5 then (4 / 5 : ℝ) else 0 := fun k => by
        rcases heq_each k with h | h <;> simp [h]
      calc ∑ k : Fin 5, ur k = ∑ k : Fin 5, if ur k = 4 / 5 then (4 / 5 : ℝ) else 0 :=
            Finset.sum_congr rfl fun k _ => this k
        _ = (c : ℝ) * (4 / 5 : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ = (4 / 5 : ℝ) * (c : ℝ) := mul_comm _ _
    have hc_nat : 4 * c = 10 := by
      have : (4 : ℝ) * (c : ℝ) = 10 := by linarith [hS2, hSc]
      exact_mod_cast this
    omega
  -- Show toC r / toC b = ∑ u_k ζ^k (and σ2 version = ∑ u_k ζ^{2k})!
  have hdiff_eq : ∀ (z : ℂ), z ^ 5 = 1 → z ≠ 1 →
      ∀ (fC : Cyclo5 →+* ℂ), fC ζ = z →
      fC r = fC b * ∑ k : Fin 5, (ur k : ℂ) * z ^ k.val := by
    intro z hz5 hzne fC hfζ
    have hsum_z : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination hz5 : (z - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr hzne)
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have hmul_b : fC num * fC b = fC a * (N : ℂ) := by
      have h1 : num * b = a * (N : Cyclo5) := by
        dsimp only [num, N]; rw [← mul_σ2_σ3_conj]; ring
      have := congr_arg fC h1
      simp only [map_mul, map_intCast] at this
      exact this
    have hfb_ne : fC b ≠ 0 := by
      intro h0
      have : fC (N : Cyclo5) = 0 := by
        have h1 : (N : Cyclo5) = b * (σ2 b * σ3 b * conj b) := by
          dsimp only [N]; rw [← mul_σ2_σ3_conj]; ring
        rw [h1, map_mul, h0, zero_mul]
      rw [map_intCast] at this; exact hN_ne this
    have hfq : fC q = ∑ k : Fin 5, (m k : ℂ) * z ^ k.val := by
      have h1 : fC q = ((m 0 - m 4 : ℤ) : ℂ) + ((m 1 - m 4 : ℤ) : ℂ) * z +
          ((m 2 - m 4 : ℤ) : ℂ) * z ^ 2 + ((m 3 - m 4 : ℤ) : ℂ) * z ^ 3 := by
        have : q = ((m 0 - m 4 : ℤ) : Cyclo5) + ((m 1 - m 4 : ℤ) : Cyclo5) * ζ +
            ((m 2 - m 4 : ℤ) : Cyclo5) * ζ ^ 2 + ((m 3 - m 4 : ℤ) : Cyclo5) * ζ ^ 3 := by
          rw [ζ_pow2, ζ_pow3]
          apply Cyclo5.eq_of_coords <;> simp [q, sub_eq_add_neg, add_c0, add_c1, add_c2, add_c3, neg_c0, neg_c1, neg_c2, neg_c3,
            mul_c0, mul_c1, mul_c2, mul_c3, cast_int, ζ]
        rw [this]; simp [map_add, map_mul, map_pow, map_intCast, hfζ]
      rw [h1, Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
        show (4 : Fin 5).val = 4 from rfl, pow_zero, pow_one, Int.cast_sub]
      linear_combination -(m 4 : ℂ) * hsum_z
    have hfa_num : fC num = (N : ℂ) * ∑ k : Fin 5, (x k : ℂ) * z ^ k.val := by
      have h1 : num = (num.c0 : Cyclo5) + (num.c1 : Cyclo5) * ζ +
          (num.c2 : Cyclo5) * ζ ^ 2 + (num.c3 : Cyclo5) * ζ ^ 3 := by
        rw [ζ_pow2, ζ_pow3]
        apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3,
          mul_c0, mul_c1, mul_c2, mul_c3, cast_int, ζ]
      rw [h1]; simp only [map_add, map_mul, map_pow, map_intCast, hfζ, Fin.sum_univ_five,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
        show (4 : Fin 5).val = 4 from rfl, pow_zero, pow_one,
        show x 0 = (num.c0 : ℚ) / N from rfl, show x 1 = (num.c1 : ℚ) / N from rfl,
        show x 2 = (num.c2 : ℚ) / N from rfl, show x 3 = (num.c3 : ℚ) / N from rfl,
        show x 4 = 0 from rfl, Rat.cast_div, Rat.cast_intCast, Rat.cast_zero, zero_mul, add_zero]
      field_simp
    have hx_m : ∀ k : Fin 5, (x k : ℂ) - (m k : ℂ) = (ur k : ℂ) + (f j : ℂ) := by
      intro k; dsimp only [ur, u, m, f]
      split_ifs <;> push_cast <;> ring
    have hr_val : fC r = fC b * (∑ k : Fin 5, ((x k : ℂ) - (m k : ℂ)) * z ^ k.val) := by
      dsimp only [r]; rw [map_sub, map_mul]
      have hfa : fC a = fC b * ∑ k : Fin 5, (x k : ℂ) * z ^ k.val := by
        apply mul_right_cancel₀ hN_ne
        calc fC a * (N : ℂ) = fC num * fC b := hmul_b.symm
          _ = fC b * (∑ k : Fin 5, (x k : ℂ) * z ^ k.val) * (N : ℂ) := by rw [hfa_num]; ring
      rw [hfa, hfq, mul_comm (∑ k : Fin 5, (m k : ℂ) * z ^ k.val) (fC b), ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hr_val]
    congr 1
    simp_rw [hx_m, add_mul, Finset.sum_add_distrib]
    have hfj : ∑ k : Fin 5, (f j : ℂ) * z ^ k.val = 0 := by
      rw [← Finset.mul_sum, Fin.sum_univ_five]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
        show (4 : Fin 5).val = 4 from rfl, pow_zero, pow_one]
      rw [hsum_z, mul_zero]
    rw [hfj, add_zero]
  have h1 := hdiff_eq ζC ζC_pow5 ζC_ne_one toC (by simp [toC, ζ])
  have h2 := hdiff_eq (ζC ^ 2) (by rw [← pow_mul, mul_comm, pow_mul, ζC_pow5, one_pow])
    (fun h => by have hd := ((Complex.isPrimitiveRoot_exp 5 (by decide)).pow_eq_one_iff_dvd 2).mp h; omega)
    (toC.comp σ2) (by rw [RingHom.comp_apply, σ2_ζ, map_pow]; simp [toC, ζ])
  have h2' : toC (σ2 r) = toC (σ2 b) * ∑ k : Fin 5, (ur k : ℂ) * ζC ^ (2 * k.val) := by
    simpa [RingHom.comp_apply, pow_mul] using h2
  have hnr : ((norm r : ℤ) : ℝ) = ((norm b : ℤ) : ℝ) *
      (Complex.normSq (∑ k : Fin 5, (ur k : ℂ) * ζC ^ k.val) *
       Complex.normSq (∑ k : Fin 5, (ur k : ℂ) * ζC ^ (2 * k.val))) := by
    rw [norm_cast_real r, h1, h2', Complex.normSq_mul, Complex.normSq_mul, norm_cast_real b]; ring
  set n1 := Complex.normSq (∑ k : Fin 5, (ur k : ℂ) * ζC ^ k.val)
  set n2 := Complex.normSq (∑ k : Fin 5, (ur k : ℂ) * ζC ^ (2 * k.val))
  have hsum_n : n1 + n2 < 2 := by
    have hp := parseval_five ur
    linarith [hp, hvar_lt]
  have hprod_lt : n1 * n2 < 1 := by
    nlinarith [sq_nonneg (n1 - n2), Complex.normSq_nonneg (∑ k : Fin 5, (ur k : ℂ) * ζC ^ k.val),
      Complex.normSq_nonneg (∑ k : Fin 5, (ur k : ℂ) * ζC ^ (2 * k.val))]
  have hlt_real : ((norm r : ℤ) : ℝ) < ((norm b : ℤ) : ℝ) := by
    rw [hnr]
    have hNb_pos : (0 : ℝ) < ((norm b : ℤ) : ℝ) := by exact_mod_cast hN_pos
    nlinarith
  exact_mod_cast hlt_real

private noncomputable def edDiv (a b : Cyclo5) : Cyclo5 := by
  classical exact if h : b = 0 then 0 else (exists_div_mod a b h).choose

private noncomputable def edMod (a b : Cyclo5) : Cyclo5 := by
  classical exact if h : b = 0 then a else (exists_div_mod a b h).choose_spec.choose

private noncomputable instance : EuclideanDomain Cyclo5 where
  quotient := edDiv
  remainder := edMod
  quotient_zero a := by simp [edDiv]
  quotient_mul_add_remainder_eq a b := by
    by_cases hb : b = 0
    · subst hb; simp [edDiv, edMod]
    · simp only [edDiv, edMod, hb, ↓reduceDIte]
      have h := (exists_div_mod a b hb).choose_spec.choose_spec.1
      rw [mul_comm]; exact h.symm
  r a b := (norm a).natAbs < (norm b).natAbs
  r_wellFounded := InvImage.wf (fun a => (norm a).natAbs) Nat.lt_wfRel.wf
  remainder_lt a b hb := by
    simp only [edMod, hb, ↓reduceDIte]
    have h := (exists_div_mod a b hb).choose_spec.choose_spec.2
    have hnn := norm_nonneg (exists_div_mod a b hb).choose_spec.choose
    have hnb := norm_nonneg b
    omega
  mul_left_not_lt a b hb := by
    rw [norm_mul, Int.natAbs_mul]
    have hbp : 1 ≤ (norm b).natAbs := by
      have hpos : 0 < norm b := lt_of_le_of_ne (norm_nonneg b) (Ne.symm (mt (norm_eq_zero_iff b).mp hb))
      omega
    exact not_lt.mpr (Nat.le_mul_of_pos_right _ hbp)

-- u * conj u = 1 ⇒ u = ± ζ^k (via Parseval: ∑ (5 u_k - S)^2 = 20)!
set_option maxHeartbeats 800000 in
private lemma unit_mul_conj_eq_one {u : Cyclo5} (hu : u * conj u = 1) :
    ∃ (s : ℤ) (k : Fin 5), (s = 1 ∨ s = -1) ∧ u = (s : Cyclo5) * ζ ^ k.val := by
  have hσ : σ2 u * conj (σ2 u) = 1 := by
    have h := congr_arg σ2 hu
    have hconj_comm : σ2 (conj u) = conj (σ2 u) := by
      apply Cyclo5.eq_of_coords <;> simp [σ2, σ2Fun, conj, conjFun] <;> ring
    rw [map_mul, map_one, hconj_comm] at h; exact h
  have hns1 : Complex.normSq (toC u) = 1 := by
    have h := congr_arg toC hu
    rw [map_mul, toC_conj, map_one, Complex.mul_conj] at h
    exact_mod_cast h
  have hns2 : Complex.normSq (toC (σ2 u)) = 1 := by
    have h := congr_arg toC hσ
    rw [map_mul, toC_conj, map_one, Complex.mul_conj] at h
    exact_mod_cast h
  let uc : Fin 5 → ℤ := ![u.c0, u.c1, u.c2, u.c3, 0]
  let S : ℤ := u.c0 + u.c1 + u.c2 + u.c3
  have hp := parseval_five (fun k => (uc k : ℝ))
  have hv1 : (∑ k : Fin 5, (uc k : ℂ) * ζC ^ k.val) = toC u := by
    rw [Fin.sum_univ_five]; simp [uc, toC]
  have hv2 : (∑ k : Fin 5, (uc k : ℂ) * ζC ^ (2 * k.val)) = toC (σ2 u) := by
    rw [Fin.sum_univ_five]
    simp only [uc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Int.cast_zero, zero_mul, add_zero,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
      mul_zero, pow_zero, mul_one, pow_one, show (4 : Fin 5).val = 4 from rfl,
      Matrix.head_cons, Matrix.tail_cons]
    have h6 : ζC ^ 6 = ζC := by rw [show 6 = 5 + 1 by decide, pow_add, ζC_pow5, one_mul, pow_one]
    have h4 : ζC ^ 4 = -1 - ζC - ζC ^ 2 - ζC ^ 3 := by linear_combination ζC_sum_zero
    simp only [toC, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, σ2, σ2Fun,
      Int.cast_sub, Int.cast_add, Int.cast_neg]
    rw [h6, h4]; ring
  change Complex.normSq (∑ k : Fin 5, ((uc k : ℝ) : ℂ) * ζC ^ k.val) + Complex.normSq (∑ k : Fin 5, ((uc k : ℝ) : ℂ) * ζC ^ (2 * k.val)) = _ at hp
  simp only [Complex.ofReal_intCast] at hp
  rw [hv1, hv2, hns1, hns2] at hp
  let d (k : Fin 5) : ℤ := 5 * uc k - S
  have hd_sum : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by
    dsimp only [d, uc, S]; simp; ring
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 + d 3 ^ 2 + d 4 ^ 2 = 20 := by
    have hR : (∑ k : Fin 5, ((uc k : ℝ) - (S : ℝ) / 5) ^ 2) = 4 / 5 := by
      have hS_eq : (∑ k : Fin 5, (uc k : ℝ)) = (S : ℝ) := by
        rw [Fin.sum_univ_five]; simp [uc, S]
      rw [hS_eq] at hp; linarith
    have hR2 : ((d 0 : ℝ) ^ 2 + (d 1 : ℝ) ^ 2 + (d 2 : ℝ) ^ 2 + (d 3 : ℝ) ^ 2 + (d 4 : ℝ) ^ 2) = 20 := by
      rw [Fin.sum_univ_five] at hR
      dsimp only [d]; push_cast; linarith
    exact_mod_cast hR2
  have hd_mod : d 0 % 5 = d 1 % 5 ∧ d 0 % 5 = d 2 % 5 ∧ d 0 % 5 = d 3 % 5 ∧ d 0 % 5 = d 4 % 5 := by
    dsimp only [d]; refine ⟨by omega, by omega, by omega, by omega⟩
  have hbd : ∀ k : Fin 5, -4 ≤ d k ∧ d k ≤ 4 := fun k => by
    have : d k ^ 2 ≤ 20 := by fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2), sq_nonneg (d 3), sq_nonneg (d 4)]
    constructor <;> nlinarith
  have hd_sol : ∃ (s : ℤ) (k : Fin 5), (s = 1 ∨ s = -1) ∧
      ∀ i : Fin 5, d i = if i = k then 4 * s else -s := by
    have hmod_ne : d 0 % 5 ≠ 0 := by
      intro hz
      have h5 : ∀ i : Fin 5, d i = 0 := fun i => by
        have hmi : d i % 5 = 0 := by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
        have := hbd i; omega
      rw [h5 0, h5 1, h5 2, h5 3, h5 4] at hd_sq; norm_num at hd_sq
    have hmod_i : ∀ i : Fin 5, d i % 5 = d 0 % 5 := fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    have hbm : d 0 % 5 = 4 ∨ d 0 % 5 = 2 ∨ d 0 % 5 = 3 ∨ d 0 % 5 = 1 := by omega
    rcases hbm with hm | hm | hm | hm
    · -- d_i ≡ 4 (mod 5) ⇒ d_i ∈ {-1, 4}, sum = 0 ⇒ exactly one 4 and four -1s!
      have hc : ∀ i : Fin 5, d i = -1 ∨ d i = 4 := fun i => by
        have h1 := hmod_i i; have h2 := hbd i; rw [hm] at h1
        by_cases hlt : d i < 0 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      have hex4 : ∃ k : Fin 5, d k = 4 := by
        by_contra h; push Not at h
        have hall : ∀ i : Fin 5, d i = -1 := fun i => (hc i).resolve_right (h i)
        rw [hall 0, hall 1, hall 2, hall 3, hall 4] at hd_sum; norm_num at hd_sum
      obtain ⟨k, hk⟩ := hex4
      refine ⟨1, k, Or.inl rfl, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp only [hik, ↓reduceIte]
        by_contra hne
        have hi4 : d i = 4 := (hc i).resolve_left hne
        have : d i ^ 2 + d k ^ 2 ≤ 20 := by
          have hsum_le : ∑ j ∈ ({i, k} : Finset (Fin 5)), d j ^ 2 ≤ ∑ j : Fin 5, d j ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
          rw [Finset.sum_pair hik, Fin.sum_univ_five] at hsum_le
          linarith [hd_sq, hsum_le]
        rw [hi4, hk] at this; norm_num at this
    · -- d_i ≡ 2 (mod 5) ⇒ d_i ∈ {2, -3}, sum = 0 ⇒ 3 twos and 2 minus-threes ⇒ sum of sq = 12 + 18 = 30 ≠ 20!
      have hc : ∀ i : Fin 5, d i = 2 ∨ d i = -3 := fun i => by
        have h1 := hmod_i i; have h2 := hbd i; rw [hm] at h1
        by_cases hlt : d i < 0 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
      exfalso
      rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;> rcases hc 2 with h2 | h2 <;>
        rcases hc 3 with h3 | h3 <;> rcases hc 4 with h4 | h4 <;>
        (rw [h0, h1, h2, h3, h4] at hd_sum hd_sq; omega)
    · -- d_i ≡ 3 (mod 5) ⇒ d_i ∈ {-2, 3}, sum = 0 ⇒ 3 minus-twos and 2 threes ⇒ sum of sq = 12 + 18 = 30 ≠ 20!
      have hc : ∀ i : Fin 5, d i = -2 ∨ d i = 3 := fun i => by
        have h1 := hmod_i i; have h2 := hbd i; rw [hm] at h1
        by_cases hlt : d i < 0 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      exfalso
      rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;> rcases hc 2 with h2 | h2 <;>
        rcases hc 3 with h3 | h3 <;> rcases hc 4 with h4 | h4 <;>
        (rw [h0, h1, h2, h3, h4] at hd_sum hd_sq; omega)
    · -- d_i ≡ 1 (mod 5) ⇒ d_i ∈ {1, -4}, sum = 0 ⇒ exactly one -4 and four 1s!
      have hc : ∀ i : Fin 5, d i = 1 ∨ d i = -4 := fun i => by
        have h1 := hmod_i i; have h2 := hbd i; rw [hm] at h1
        by_cases hlt : d i < 0 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
      have hex4 : ∃ k : Fin 5, d k = -4 := by
        by_contra h; push Not at h
        have hall : ∀ i : Fin 5, d i = 1 := fun i => (hc i).resolve_right (h i)
        rw [hall 0, hall 1, hall 2, hall 3, hall 4] at hd_sum; norm_num at hd_sum
      obtain ⟨k, hk⟩ := hex4
      refine ⟨-1, k, Or.inr rfl, fun i => ?_⟩
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp only [hik, ↓reduceIte]
        by_contra hne
        have hi4 : d i = -4 := (hc i).resolve_left hne
        have : d i ^ 2 + d k ^ 2 ≤ 20 := by
          have hsum_le : ∑ j ∈ ({i, k} : Finset (Fin 5)), d j ^ 2 ≤ ∑ j : Fin 5, d j ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
          rw [Finset.sum_pair hik, Fin.sum_univ_five] at hsum_le
          linarith [hd_sq, hsum_le]
        rw [hi4, hk] at this; norm_num at this
  obtain ⟨s, k, hs, hd_eq⟩ := hd_sol
  refine ⟨s, k, hs, ?_⟩
  have huc_eq : ∀ i : Fin 5, 5 * (uc i - uc 4) = d i - d 4 := fun i => by dsimp only [d]; ring
  have h0 := huc_eq 0; have h1 := huc_eq 1; have h2 := huc_eq 2; have h3 := huc_eq 3
  rw [hd_eq 0, hd_eq 4] at h0
  rw [hd_eq 1, hd_eq 4] at h1
  rw [hd_eq 2, hd_eq 4] at h2
  rw [hd_eq 3, hd_eq 4] at h3
  have huc0 : uc 0 = u.c0 := rfl; have huc1 : uc 1 = u.c1 := rfl
  have huc2 : uc 2 = u.c2 := rfl; have huc3 : uc 3 = u.c3 := rfl
  have huc4 : uc 4 = 0 := rfl
  rw [huc0, huc4] at h0; rw [huc1, huc4] at h1; rw [huc2, huc4] at h2; rw [huc3, huc4] at h3
  rcases hs with rfl | rfl <;> fin_cases k
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      ↓reduceIte, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at h0 h1 h2 h3 ⊢
    try norm_num at h0 h1 h2 h3
    try rw [pow_zero]
    try rw [pow_one]
    try rw [ζ_pow2]
    try rw [ζ_pow3]
    try rw [ζ_pow4]
    apply Cyclo5.eq_of_coords <;> simp [ζ, one_c0, one_c1, one_c2, one_c3, neg_c0, neg_c1, neg_c2, neg_c3] <;> omega

-- Uniqueness of x = -Tr(α) for α ∈ Cyclo5 with α * conj α = p and primary!
set_option maxHeartbeats 800000 in
private lemma primary_mul_conj_eq_p_unique_x {p : ℕ} (hp : p.Prime) (hp5 : p % 5 = 1)
    {α β : Cyclo5}
    (hα : α * conj α = (p : Cyclo5)) (hβ : β * conj β = (p : Cyclo5))
    (hα0 : (4 * α.c0 - α.c1 - α.c2 - α.c3) % 5 = 1)
    (hβ0 : (4 * β.c0 - β.c1 - β.c2 - β.c3) % 5 = 1)
    (hα1 : (α.c1 + 2 * α.c2 + 3 * α.c3) % 5 = 0)
    (hβ1 : (β.c1 + 2 * β.c2 + 3 * β.c3) % 5 = 0) :
    4 * α.c0 - α.c1 - α.c2 - α.c3 = 4 * β.c0 - β.c1 - β.c2 - β.c3 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- Pick a primitive 5th root of unity r ∈ ZMod p (order 5)
  obtain ⟨g, hg⟩ := exists_prim_root_zmod p
  let r : ℕ := ((g ^ ((p - 1) / 5) : (ZMod p)ˣ) : ZMod p).val
  have hr_mod : (r : ZMod p) ^ 5 = 1 := by
    have h1 : (r : ZMod p) = ((g ^ ((p - 1) / 5) : (ZMod p)ˣ) : ZMod p) := ZMod.natCast_zmod_val _
    rw [h1, ← Units.val_pow_eq_pow_val, ← pow_mul, Nat.div_mul_cancel (by omega : 5 ∣ p - 1),
      ← hg, pow_orderOf_eq_one, Units.val_one]
  have hr_ne1 : (r : ZMod p) ≠ 1 := by
    intro h
    have h1 : (r : ZMod p) = ((g ^ ((p - 1) / 5) : (ZMod p)ˣ) : ZMod p) := ZMod.natCast_zmod_val _
    rw [h1] at h
    have hu : g ^ ((p - 1) / 5) = 1 := Units.ext h
    have hd : orderOf g ∣ (p - 1) / 5 := orderOf_dvd_of_pow_eq_one hu
    rw [hg] at hd
    have hp_gt5 : 5 < p := by have := hp.two_le; omega
    have := Nat.le_of_dvd (by omega) hd; omega
  have hr_cyc : (1 + (r : ZMod p) + (r : ZMod p) ^ 2 + (r : ZMod p) ^ 3 + (r : ZMod p) ^ 4) = 0 :=
    (mul_eq_zero.mp (by linear_combination hr_mod : ((r : ZMod p) - 1) * _ = 0)).resolve_left (sub_ne_zero.mpr hr_ne1)
  -- Ring hom φ : Cyclo5 →+* ZMod p sending ζ ↦ r
  let φ : Cyclo5 →+* ZMod p :=
    { toFun := fun a => (a.c0 : ZMod p) + (a.c1 : ZMod p) * r + (a.c2 : ZMod p) * r ^ 2 + (a.c3 : ZMod p) * r ^ 3
      map_one' := by simp [one_c0, one_c1, one_c2, one_c3]
      map_zero' := by simp [zero_c0, zero_c1, zero_c2, zero_c3]
      map_add' := fun a b => by simp [add_c0, add_c1, add_c2, add_c3]; ring
      map_mul' := fun a b => by
        simp only [mul_c0, mul_c1, mul_c2, mul_c3, Int.cast_sub, Int.cast_add, Int.cast_mul]
        have h4 : (r : ZMod p) ^ 4 = -1 - r - r ^ 2 - r ^ 3 := by linear_combination hr_cyc
        have h5 : (r : ZMod p) ^ 5 = 1 := hr_mod
        have h6 : (r : ZMod p) ^ 6 = r := by rw [pow_succ, h5, one_mul]
        linear_combination
          (((a.c1 : ZMod p) * b.c3 + (a.c2 : ZMod p) * b.c2 + (a.c3 : ZMod p) * b.c1)) * (-h4) +
          (((a.c2 : ZMod p) * b.c3 + (a.c3 : ZMod p) * b.c2)) * (-h5) +
          ((a.c3 : ZMod p) * b.c3) * (-h6) }
  -- Take π = gcd(p, ζ - r): non-unit, proper factor of p, and φ(π) = 0!
  let π : Cyclo5 := EuclideanDomain.gcd (p : Cyclo5) (ζ - (r : Cyclo5))
  have hπ_dvd_p : π ∣ (p : Cyclo5) := EuclideanDomain.gcd_dvd_left _ _
  have hπ_dvd_ζr : π ∣ ζ - (r : Cyclo5) := EuclideanDomain.gcd_dvd_right _ _
  have hφ_π : φ π = 0 := by
    have h1 : φ (ζ - (r : Cyclo5)) = 0 := by simp [φ, ζ, map_sub, map_natCast]
    have h2 : φ (p : Cyclo5) = 0 := by simp [map_natCast]
    have huv := EuclideanDomain.gcd_eq_gcd_ab (p : Cyclo5) (ζ - (r : Cyclo5))
    have := congr_arg φ huv
    simp only [map_add, map_mul, h1, h2, zero_mul, add_zero] at this
    exact this
  have hπ_not_unit : ¬ IsUnit π := fun hu => by
    have := hu.map φ; rw [hφ_π] at this; exact not_isUnit_zero this
  have hp_dvd_Nπ : (p : ℤ) ∣ norm π := by
    have h1 : φ (norm π : Cyclo5) = 0 := by
      rw [← mul_σ2_σ3_conj, map_mul, map_mul, map_mul, hφ_π, zero_mul, zero_mul, zero_mul]
    rw [map_intCast] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (norm π) p).mp h1
  -- Show norm π = p (since p ∣ norm π ∣ p^4, and π is NOT divisible by p since φ(ζ - r) = 0 while π ∣ ζ - r)!
  -- Even cleaner: take an irreducible factor q of π with φ(q) = 0!
  -- Actually π itself satisfies norm π = p because every element a ∈ Cyclo5 with φ(a) = 0 is divisible by π!
  have hker_dvd : ∀ a : Cyclo5, φ a = 0 → π ∣ a := by
    intro a ha
    have hrem : a - (a.c0 : Cyclo5) - (a.c1 : Cyclo5) * (r : Cyclo5) -
        (a.c2 : Cyclo5) * (r : Cyclo5) ^ 2 - (a.c3 : Cyclo5) * (r : Cyclo5) ^ 3 =
        (a.c1 : Cyclo5) * (ζ - (r : Cyclo5)) +
        (a.c2 : Cyclo5) * (ζ ^ 2 - (r : Cyclo5) ^ 2) +
        (a.c3 : Cyclo5) * (ζ ^ 3 - (r : Cyclo5) ^ 3) := by
      have ha_eq : a = (a.c0 : Cyclo5) + (a.c1 : Cyclo5) * ζ +
          (a.c2 : Cyclo5) * ζ ^ 2 + (a.c3 : Cyclo5) * ζ ^ 3 := by
        rw [ζ_pow2, ζ_pow3]
        apply Cyclo5.eq_of_coords <;> simp [add_c0, add_c1, add_c2, add_c3, mul_c0, mul_c1, mul_c2, mul_c3,
          cast_int, ζ]
      nth_rw 1 [ha_eq]; ring
    have hζr_dvd : π ∣ (a - ((a.c0 + a.c1 * (r : ℤ) + a.c2 * (r : ℤ) ^ 2 + a.c3 * (r : ℤ) ^ 3 : ℤ) : Cyclo5)) := by
      have heq : a - ((a.c0 + a.c1 * (r : ℤ) + a.c2 * (r : ℤ) ^ 2 + a.c3 * (r : ℤ) ^ 3 : ℤ) : Cyclo5) =
          (a.c1 : Cyclo5) * (ζ - (r : Cyclo5)) +
          (a.c2 : Cyclo5) * (ζ ^ 2 - (r : Cyclo5) ^ 2) +
          (a.c3 : Cyclo5) * (ζ ^ 3 - (r : Cyclo5) ^ 3) := by
        push_cast; linear_combination hrem
      rw [heq]
      refine dvd_add (dvd_add (dvd_mul_of_dvd_right hπ_dvd_ζr _) ?_) ?_
      · exact dvd_mul_of_dvd_right (dvd_trans hπ_dvd_ζr ⟨ζ + (r : Cyclo5), by ring⟩) _
      · exact dvd_mul_of_dvd_right (dvd_trans hπ_dvd_ζr ⟨ζ ^ 2 + ζ * (r : Cyclo5) + (r : Cyclo5) ^ 2, by ring⟩) _
    have hp_dvd_c : (p : ℤ) ∣ (a.c0 + a.c1 * (r : ℤ) + a.c2 * (r : ℤ) ^ 2 + a.c3 * (r : ℤ) ^ 3) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [φ] using ha
    obtain ⟨m, hm⟩ := hp_dvd_c
    have hc_dvd : π ∣ ((a.c0 + a.c1 * (r : ℤ) + a.c2 * (r : ℤ) ^ 2 + a.c3 * (r : ℤ) ^ 3 : ℤ) : Cyclo5) := by
      rw [hm, Int.cast_mul]; exact dvd_mul_of_dvd_left hπ_dvd_p _
    simpa using dvd_add hζr_dvd hc_dvd
  have hπ_prime : Prime π := by
    refine ⟨?_, hπ_not_unit, fun a b hab => ?_⟩
    · intro h0
      have hp0 : (p : Cyclo5) = 0 := by rw [← zero_dvd_iff, ← h0]; exact hπ_dvd_p
      have h0' := congr_arg c0 hp0; rw [cast_nat, zero_c0] at h0'; dsimp only at h0'; exact hp.ne_zero (by exact_mod_cast h0')
    have h0 : φ a * φ b = 0 := by
      rw [← map_mul]; obtain ⟨q, hq⟩ := hab; rw [hq, map_mul, hφ_π, zero_mul]
    exact (mul_eq_zero.mp h0).imp (hker_dvd a) (hker_dvd b)
  -- The 4 Galois conjugates π1 = π, π2 = σ2 π, π3 = σ3 π, π4 = conj π are pairwise non-associated primes dividing p!
  let π1 := π; let π2 := σ2 π; let π3 := σ3 π; let π4 := conj π

  have hπ_dvd_all : π1 ∣ (p : Cyclo5) ∧ π2 ∣ (p : Cyclo5) ∧ π3 ∣ (p : Cyclo5) ∧ π4 ∣ (p : Cyclo5) :=
    ⟨hπ_dvd_p, by simpa [map_natCast] using map_dvd σ2 hπ_dvd_p,
      by simpa [map_natCast] using map_dvd σ3 hπ_dvd_p,
      by simpa [map_natCast] using map_dvd conj hπ_dvd_p⟩
  have hσ_prime : ∀ (σ : Cyclo5 →+* Cyclo5) (σinv : Cyclo5 →+* Cyclo5),
      (∀ x, σinv (σ x) = x) → (∀ x, σ (σinv x) = x) → Prime (σ π) := by
    intro σ σinv h1 h2
    refine ⟨fun h => hπ_prime.ne_zero (by rw [← h1 π, h, map_zero]),
      fun hu => hπ_prime.not_unit (by simpa [h1] using hu.map σinv),
      fun a b hab => ?_⟩
    have h0 : π ∣ σinv a * σinv b := by
      simpa [map_mul, h1] using map_dvd σinv hab
    rcases hπ_prime.dvd_or_dvd h0 with ha | hb
    · exact Or.inl (by simpa [h2] using map_dvd σ ha)
    · exact Or.inr (by simpa [h2] using map_dvd σ hb)
  have hp1 : Prime π1 := hπ_prime
  have hp2 : Prime π2 := hσ_prime σ2 σ3 σ3_σ2 σ2_σ3
  have hp3 : Prime π3 := hσ_prime σ3 σ2 σ2_σ3 σ3_σ2
  have hp4 : Prime π4 := hσ_prime conj conj conj_conj conj_conj
  -- Pairwise non-dvd (by checking φ(σ_i(ζ - r)) = r^i - r ≠ 0 for i = 2, 3, 4)!
  have hnd_gen : ∀ (σ : Cyclo5 →+* Cyclo5) (k : ℕ), σ ζ = ζ ^ k → 2 ≤ k → k ≤ 4 → ¬ π ∣ σ π := by
    intro σ k hσκ h2 h4 hd
    have h1 : π ∣ ζ ^ k - (r : Cyclo5) := by
      have := dvd_trans hd (by simpa [map_sub, hσκ, map_natCast] using map_dvd σ hπ_dvd_ζr)
      exact this
    have h0 : (r : ZMod p) ^ k = (r : ZMod p) := by
      obtain ⟨q, hq⟩ := h1
      have := congr_arg φ hq
      simp only [map_sub, map_pow, map_natCast, map_mul, hφ_π, zero_mul] at this
      exact sub_eq_zero.mp (by simpa [φ, ζ] using this)
    have hr0 : (r : ZMod p) ≠ 0 := fun h => by rw [h, zero_pow (by decide : 5 ≠ 0)] at hr_mod; exact zero_ne_one hr_mod
    have hpow' : (r : ZMod p) ^ (k - 1) = 1 :=
      mul_left_cancel₀ hr0 (by rw [← pow_succ', Nat.sub_add_cancel (by omega), h0, mul_one])
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hd5 : 5 ∣ k - 1 := (orderOf_eq_prime hr_mod hr_ne1) ▸ orderOf_dvd_of_pow_eq_one hpow'
    omega
  have hnd12 : ¬ π1 ∣ π2 := hnd_gen σ2 2 σ2_ζ (by decide) (by decide)
  have hnd13 : ¬ π1 ∣ π3 := hnd_gen σ3 3 σ3_ζ (by decide) (by decide)
  have hnd14 : ¬ π1 ∣ π4 := hnd_gen conj 4 conj_ζ (by decide) (by decide)
  have hnd23 : ¬ π2 ∣ π3 := fun h => hnd14 (by
    have h' : σ3 (σ2 π) ∣ σ3 (σ3 π) := map_dvd σ3 h
    rw [σ3_σ2, show σ3 (σ3 π) = conj π by apply Cyclo5.eq_of_coords <;> simp [σ3, σ3Fun, conj, conjFun] <;> ring] at h'
    exact h')
  have hnd24 : ¬ π2 ∣ π4 := fun h => hnd12 (by simpa [π2, π4, σ3_σ2, σ3_conj] using map_dvd σ3 h)
  have hnd34 : ¬ π3 ∣ π4 := fun h => hnd13 (by simpa [π3, π4, σ2_σ3, σ2_conj] using map_dvd σ2 h)
  -- Therefore π1 * π2 * π3 * π4 ∣ p, and comparing norms gives p = u * (π1 * π2 * π3 * π4) and norm π = p!
  have hprod_dvd_p : π1 * π2 * π3 * π4 ∣ (p : Cyclo5) := by
    obtain ⟨q1, hq1⟩ := hπ_dvd_all.1
    have h2q : π2 ∣ q1 := (hp2.dvd_or_dvd (hq1 ▸ hπ_dvd_all.2.1)).resolve_left (fun h => hnd12 (by
      obtain ⟨c, hc⟩ := h
      have hu := (hp1.irreducible.isUnit_or_isUnit hc).resolve_left hp2.not_unit
      obtain ⟨u, hu'⟩ := hu; exact ⟨(u⁻¹ : Cyclo5ˣ), by rw [hc, ← hu', mul_assoc, Units.mul_inv, mul_one]⟩))
    obtain ⟨q2, hq2⟩ := h2q
    have h3q : π3 ∣ q2 := by
      have h3 : π3 ∣ π1 * (π2 * q2) := by rw [← hq2, ← hq1]; exact hπ_dvd_all.2.2.1
      have h3' := (hp3.dvd_or_dvd h3).resolve_left (fun h => hnd13 (by
        obtain ⟨c, hc⟩ := h
        have hu := (hp1.irreducible.isUnit_or_isUnit hc).resolve_left hp3.not_unit
        exact ⟨(hu.unit⁻¹ : Cyclo5ˣ), by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩))
      exact (hp3.dvd_or_dvd h3').resolve_left (fun h => hnd23 (by
        obtain ⟨c, hc⟩ := h
        have hu := (hp2.irreducible.isUnit_or_isUnit hc).resolve_left hp3.not_unit
        exact ⟨(hu.unit⁻¹ : Cyclo5ˣ), by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩))
    obtain ⟨q3, hq3⟩ := h3q
    have h4q : π4 ∣ q3 := by
      have h4 : π4 ∣ π1 * (π2 * (π3 * q3)) := by rw [← hq3, ← hq2, ← hq1]; exact hπ_dvd_all.2.2.2
      have h4' := (hp4.dvd_or_dvd h4).resolve_left (fun h => hnd14 (by
        obtain ⟨c, hc⟩ := h
        have hu := (hp1.irreducible.isUnit_or_isUnit hc).resolve_left hp4.not_unit
        exact ⟨(hu.unit⁻¹ : Cyclo5ˣ), by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩))
      have h4'' := (hp4.dvd_or_dvd h4').resolve_left (fun h => hnd24 (by
        obtain ⟨c, hc⟩ := h
        have hu := (hp2.irreducible.isUnit_or_isUnit hc).resolve_left hp4.not_unit
        exact ⟨(hu.unit⁻¹ : Cyclo5ˣ), by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩))
      exact (hp4.dvd_or_dvd h4'').resolve_left (fun h => hnd34 (by
        obtain ⟨c, hc⟩ := h
        have hu := (hp3.irreducible.isUnit_or_isUnit hc).resolve_left hp4.not_unit
        exact ⟨(hu.unit⁻¹ : Cyclo5ˣ), by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩))
    obtain ⟨q4, hq4⟩ := h4q
    exact ⟨q4, by rw [hq1, hq2, hq3, hq4]; ring⟩
  have hnorm_π : norm π = (p : ℤ) := by
    obtain ⟨q, hq⟩ := hprod_dvd_p
    have hnp : (p : ℤ) ^ 4 = (norm π) ^ 4 * norm q := by
      have := congr_arg norm hq
      rw [show ((p : ℕ) : Cyclo5) = ((p : ℤ) : Cyclo5) from (Int.cast_natCast p).symm, norm_int, norm_mul, norm_mul, norm_mul, norm_mul, norm_σ2, norm_σ3, norm_conj] at this
      linarith
    obtain ⟨t, ht⟩ := hp_dvd_Nπ
    rw [ht] at hnp
    have ht_pos : 0 < t := by
      have h1 : 0 < norm π := lt_of_le_of_ne (norm_nonneg π) (Ne.symm (mt (norm_eq_zero_iff π).mp hπ_prime.ne_zero))
      nlinarith
    have : t ^ 4 * norm q = 1 := by
      have hp4p : (p : ℤ) ^ 4 ≠ 0 := pow_ne_zero 4 (by exact_mod_cast hp.ne_zero)
      exact mul_left_cancel₀ hp4p (by linear_combination -hnp)
    have ht1 : t = 1 := by
      have hnq : 0 ≤ norm q := norm_nonneg q
      have htd : t ∣ 1 := ⟨t ^ 3 * norm q, by linarith⟩
      exact Int.eq_one_of_dvd_one ht_pos.le htd
    rw [ht, ht1, mul_one]
  -- Let Q = π1 * π2 * π3 * π4, so p = up * Q where up is a unit fixed by all Galois maps!
  let Q : Cyclo5 := π1 * π2 * π3 * π4
  obtain ⟨up, hup_eq⟩ := hprod_dvd_p
  have hQ_ne : Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hp1.ne_zero hp2.ne_zero) hp3.ne_zero) hp4.ne_zero
  have hp_ne : (p : Cyclo5) ≠ 0 := by
    intro hp0; have h0' := congr_arg c0 hp0; rw [cast_nat, zero_c0] at h0'; dsimp only at h0'; exact hp.ne_zero (by exact_mod_cast h0')
  have hconj_π2 : conj π2 = π3 := by
    dsimp only [π2, π3]; apply Cyclo5.eq_of_coords <;> simp [conj, conjFun, σ2, σ2Fun, σ3, σ3Fun] <;> ring
  have hconj_π3 : conj π3 = π2 := by rw [← hconj_π2, conj_conj]
  have hconj_π4 : conj π4 = π1 := conj_conj π
  have hσ2_Q : σ2 Q = Q := by
    dsimp only [Q, π1, π2, π3, π4]
    rw [map_mul, map_mul, map_mul, σ2_σ2, σ2_σ3, σ2_conj]; ring
  have hσ3_Q : σ3 Q = Q := by
    dsimp only [Q, π1, π2, π3, π4]
    rw [map_mul, map_mul, map_mul, σ3_σ2, σ3_conj]
    have : σ3 (σ3 π) = conj π := by
      apply Cyclo5.eq_of_coords <;> simp [σ3, σ3Fun, conj, conjFun] <;> ring
    rw [this]; ring
  have hconj_Q : conj Q = Q := by
    dsimp only [Q]
    rw [map_mul, map_mul, map_mul, hconj_π2, hconj_π3, hconj_π4]; ring
  have hup_fixed : σ2 up = up ∧ σ3 up = up ∧ conj up = up := by
    refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ hQ_ne
      calc Q * σ2 up = σ2 (Q * up) := by rw [map_mul, hσ2_Q]
        _ = σ2 (p : Cyclo5) := by rw [← hup_eq]
        _ = (p : Cyclo5) := by simp [map_natCast]
        _ = Q * up := hup_eq
    · apply mul_left_cancel₀ hQ_ne
      calc Q * σ3 up = σ3 (Q * up) := by rw [map_mul, hσ3_Q]
        _ = σ3 (p : Cyclo5) := by rw [← hup_eq]
        _ = (p : Cyclo5) := by simp [map_natCast]
        _ = Q * up := hup_eq
    · apply mul_left_cancel₀ hQ_ne
      calc Q * conj up = conj (Q * up) := by rw [map_mul, hconj_Q]
        _ = conj (p : Cyclo5) := by rw [← hup_eq]
        _ = (p : Cyclo5) := by simp [map_natCast]
        _ = Q * up := hup_eq
  have hup_unit : IsUnit up := by
    have hnorm : norm up = 1 := by
      have hc := congr_arg norm hup_eq
      rw [show ((p : ℕ) : Cyclo5) = ((p : ℤ) : Cyclo5) from (Int.cast_natCast p).symm, norm_int, norm_mul, show norm Q = (p : ℤ) ^ 4 by
        dsimp only [Q, π1, π2, π3, π4]
        rw [norm_mul, norm_mul, norm_mul, norm_σ2, norm_σ3, norm_conj, hnorm_π]; ring] at hc
      have hp4 : (p : ℤ) ^ 4 ≠ 0 := pow_ne_zero 4 (by exact_mod_cast hp.ne_zero)
      exact mul_left_cancel₀ hp4 (by linarith)
    exact isUnit_iff_exists_inv.mpr ⟨σ2 up * σ3 up * conj up, by
      have := mul_σ2_σ3_conj up; rw [hnorm] at this; simpa [mul_assoc] using this⟩
  -- Helper: any γ with γ * conj γ = p equals w * P_i for w * conj w = up and P_i ∈ {π1*π2, π1*π3, π4*π3, π4*π2}!
  have hclass_α : ∀ γ : Cyclo5, γ * conj γ = (p : Cyclo5) →
      ∃ (w : Cyclo5), w * conj w = up ∧
        (γ = w * (π1 * π2) ∨ γ = w * (π1 * π3) ∨ γ = w * (π4 * π3) ∨ γ = w * (π4 * π2)) := by
    intro γ hγ
    have h1_dvd : π1 ∣ γ ∨ π1 ∣ conj γ := hp1.dvd_or_dvd (by rw [hγ]; exact hπ_dvd_all.1)
    have h2_dvd : π2 ∣ γ ∨ π2 ∣ conj γ := hp2.dvd_or_dvd (by rw [hγ]; exact hπ_dvd_all.2.1)
    have hmatch_case : ∀ (a b : Cyclo5) (ha : Prime a) (hb : Prime b), ¬ a ∣ b →
        a ∣ γ → b ∣ γ → (a * b) * conj (a * b) = Q →
        ∃ w : Cyclo5, w * conj w = up ∧ γ = w * (a * b) := by
      intro a b ha hb hnab haγ hbγ hQab
      obtain ⟨r1, hr1⟩ := haγ
      have hbr1 : b ∣ r1 := (hb.dvd_or_dvd (hr1 ▸ hbγ)).resolve_left fun h => hnab (by
        obtain ⟨c, hc⟩ := h
        have hu := (ha.irreducible.isUnit_or_isUnit hc).resolve_left hb.not_unit
        exact ⟨(hu.unit⁻¹ : Cyclo5ˣ), by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩)
      obtain ⟨w, hw⟩ := hbr1
      have hγ_eq : γ = w * (a * b) := by rw [hr1, hw]; ring
      refine ⟨w, ?_, hγ_eq⟩
      apply mul_right_cancel₀ hQ_ne
      calc (w * conj w) * Q = (w * conj w) * ((a * b) * conj (a * b)) := by rw [hQab]
        _ = (w * (a * b)) * conj (w * (a * b)) := by rw [map_mul conj w (a * b)]; ring
        _ = γ * conj γ := by rw [← hγ_eq]
        _ = (p : Cyclo5) := hγ
        _ = up * Q := by rw [hup_eq]; ring
    rcases h1_dvd with h1g | h1c <;> rcases h2_dvd with h2g | h2c
    · obtain ⟨w, hw, he⟩ := hmatch_case π1 π2 hp1 hp2 hnd12 h1g h2g (by
        rw [map_mul, hconj_π2]; dsimp only [Q, π1, π4]; ring)
      exact ⟨w, hw, Or.inl he⟩
    · have h3g : π3 ∣ γ := by have h' := map_dvd conj h2c; rwa [hconj_π2, conj_conj] at h'
      obtain ⟨w, hw, he⟩ := hmatch_case π1 π3 hp1 hp3 hnd13 h1g h3g (by
        rw [map_mul, hconj_π3]; dsimp only [Q, π1, π4]; ring)
      exact ⟨w, hw, Or.inr (Or.inl he)⟩
    · have h4g : π4 ∣ γ := by simpa [π1, π4, conj_conj] using map_dvd conj h1c
      have hnd42 : ¬ π4 ∣ π2 := fun h => hnd24 (by
        obtain ⟨c, hc⟩ := h
        have hu := (hp2.irreducible.isUnit_or_isUnit hc).resolve_left hp4.not_unit
        exact ⟨(hu.unit⁻¹ : Cyclo5ˣ), by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩)
      obtain ⟨w, hw, he⟩ := hmatch_case π4 π2 hp4 hp2 hnd42 h4g h2g (by
        rw [map_mul, hconj_π4, hconj_π2]; dsimp only [Q]; ring)
      exact ⟨w, hw, Or.inr (Or.inr (Or.inr he))⟩
    · have h4g : π4 ∣ γ := by simpa [π1, π4, conj_conj] using map_dvd conj h1c
      have h3g : π3 ∣ γ := by have h' := map_dvd conj h2c; rwa [hconj_π2, conj_conj] at h'
      obtain ⟨w, hw, he⟩ := hmatch_case π4 π3 hp4 hp3 (fun h => hnd34 (by
        obtain ⟨c, hc⟩ := h
        have hu := (hp3.irreducible.isUnit_or_isUnit hc).resolve_left hp4.not_unit
        exact ⟨(hu.unit⁻¹ : Cyclo5ˣ), by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩)) h4g h3g (by
        rw [map_mul, hconj_π4, hconj_π3]; dsimp only [Q]; ring)
      exact ⟨w, hw, Or.inr (Or.inr (Or.inl he))⟩
  -- Since the 4 products are the 4 Galois conjugates of each other, ∃ σ ∈ {id, σ2, σ3, conj} and u with u*conj u = 1 such that α = u * σ β!
  obtain ⟨wα, hwα, hαc⟩ := hclass_α α hα
  obtain ⟨wβ, hwβ, hβc⟩ := hclass_α β hβ
  have hrel : ∃ (s : ℤ) (k : Fin 5), (s = 1 ∨ s = -1) ∧
      (α = ((s : Cyclo5) * ζ ^ k.val) * β ∨
       α = ((s : Cyclo5) * ζ ^ k.val) * σ2 β ∨
       α = ((s : Cyclo5) * ζ ^ k.val) * σ3 β ∨
       α = ((s : Cyclo5) * ζ ^ k.val) * conj β) := by
    have hconj_12 : conj (π1 * π2) = π4 * π3 := by rw [map_mul, hconj_π2]
    have hσ2_12 : σ2 (π1 * π2) = π4 * π2 := by rw [map_mul, σ2_σ2]; ring
    have hσ3_12 : σ3 (π1 * π2) = π1 * π3 := by rw [map_mul, σ3_σ2]; ring
    have hσ2_13 : σ2 (π1 * π3) = π1 * π2 := by rw [map_mul, σ2_σ3]; ring
    have hσ3_13 : σ3 (π1 * π3) = π4 * π3 := by
      rw [map_mul, show σ3 π3 = π4 by apply Cyclo5.eq_of_coords <;> simp [π3, π4, σ3, σ3Fun, conj, conjFun] <;> ring]; ring
    have hconj_13 : conj (π1 * π3) = π4 * π2 := by rw [map_mul, hconj_π3]
    have hconj_43 : conj (π4 * π3) = π1 * π2 := by rw [map_mul, hconj_π4, hconj_π3]
    have hσ2_43 : σ2 (π4 * π3) = π1 * π3 := by rw [map_mul, σ2_conj, σ2_σ3]; ring
    have hσ3_43 : σ3 (π4 * π3) = π4 * π2 := by rw [map_mul, σ3_conj, show σ3 π3 = π4 by
      apply Cyclo5.eq_of_coords <;> simp [π3, π4, σ3, σ3Fun, conj, conjFun] <;> ring]; ring
    have hσ2_42 : σ2 (π4 * π2) = π4 * π3 := by rw [map_mul, σ2_conj, σ2_σ2]; ring
    have hσ3_42 : σ3 (π4 * π2) = π1 * π2 := by rw [map_mul, σ3_conj, σ3_σ2]; ring
    have hconj_42 : conj (π4 * π2) = π1 * π3 := by rw [map_mul, hconj_π4, hconj_π2]
    have hquot : ∀ (w1 w2 : Cyclo5), w1 * conj w1 = up → w2 * conj w2 = up →
        ∃ u : Cyclo5, u * conj u = 1 ∧ w1 = u * w2 := by
      intro w1 w2 h1 h2
      obtain ⟨up_u, hup_u⟩ := hup_unit
      have hw2_inv : w2 * (conj w2 * (up_u⁻¹ : Cyclo5ˣ)) = 1 := by
        calc w2 * (conj w2 * (up_u⁻¹ : Cyclo5ˣ)) = (w2 * conj w2) * (up_u⁻¹ : Cyclo5ˣ) := by ring
          _ = (up_u : Cyclo5) * (up_u⁻¹ : Cyclo5ˣ) := by rw [h2, hup_u]
          _ = 1 := Units.mul_inv up_u
      let w2inv : Cyclo5 := conj w2 * (up_u⁻¹ : Cyclo5ˣ)
      let u : Cyclo5 := w1 * w2inv
      refine ⟨u, ?_, ?_⟩
      · have hup_mul : (up_u⁻¹ : Cyclo5ˣ) * conj (up_u⁻¹ : Cyclo5ˣ) = ((up_u⁻¹ : Cyclo5ˣ) : Cyclo5) ^ 2 := by
          have hci : conj (up_u⁻¹ : Cyclo5ˣ) = (up_u⁻¹ : Cyclo5ˣ) := by
            apply mul_left_cancel₀ (Units.ne_zero up_u)
            calc (up_u : Cyclo5) * conj (up_u⁻¹ : Cyclo5ˣ) = conj (up_u : Cyclo5) * conj (up_u⁻¹ : Cyclo5ˣ) := by
                  rw [hup_u, hup_fixed.2.2]
              _ = conj ((up_u : Cyclo5) * (up_u⁻¹ : Cyclo5ˣ)) := (map_mul _ _ _).symm
              _ = 1 := by simp
              _ = (up_u : Cyclo5) * (up_u⁻¹ : Cyclo5ˣ) := (Units.mul_inv up_u).symm
          rw [hci, sq]
        calc u * conj u = (w1 * conj w1) * (w2 * conj w2) * ((up_u⁻¹ : Cyclo5ˣ) * conj (up_u⁻¹ : Cyclo5ˣ)) := by
              dsimp only [u, w2inv]; rw [map_mul, map_mul, conj_conj]; ring
          _ = ((up_u : Cyclo5) * (up_u⁻¹ : Cyclo5ˣ)) * ((up_u : Cyclo5) * (up_u⁻¹ : Cyclo5ˣ)) := by
              rw [h1, h2, hup_u, hup_mul]; ring
          _ = 1 := by simp
      · dsimp only [u]
        calc w1 = w1 * (w2 * w2inv) := by rw [hw2_inv, mul_one]
          _ = (w1 * w2inv) * w2 := by ring
    have hw_σ2 : σ2 wβ * conj (σ2 wβ) = up := by
      have : σ2 (conj wβ) = conj (σ2 wβ) := by
        apply Cyclo5.eq_of_coords <;> simp [σ2, σ2Fun, conj, conjFun] <;> ring
      rw [← this, ← map_mul, hwβ, hup_fixed.1]
    have hw_σ3 : σ3 wβ * conj (σ3 wβ) = up := by
      have : σ3 (conj wβ) = conj (σ3 wβ) := by
        apply Cyclo5.eq_of_coords <;> simp [σ3, σ3Fun, conj, conjFun] <;> ring
      rw [← this, ← map_mul, hwβ, hup_fixed.2.1]
    have hw_conj : conj wβ * conj (conj wβ) = up := by
      rw [conj_conj, mul_comm, hwβ]
    have hprod_rel : ∃ (u : Cyclo5), u * conj u = 1 ∧
        (α = u * β ∨ α = u * σ2 β ∨ α = u * σ3 β ∨ α = u * conj β) := by
      rcases hαc with hα1 | hα2 | hα3 | hα4 <;> rcases hβc with hβ1 | hβ2 | hβ3 | hβ4
      · obtain ⟨u, hu, he⟩ := hquot wα wβ hwα hwβ
        exact ⟨u, hu, Or.inl (by rw [hα1, hβ1, he]; ring)⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (σ2 wβ) hwα hw_σ2
        exact ⟨u, hu, Or.inr (Or.inl (by rw [hα1, hβ2, map_mul, hσ2_13, he]; ring))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (conj wβ) hwα hw_conj
        exact ⟨u, hu, Or.inr (Or.inr (Or.inr (by rw [hα1, hβ3, map_mul, hconj_43, he]; ring)))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (σ3 wβ) hwα hw_σ3
        exact ⟨u, hu, Or.inr (Or.inr (Or.inl (by rw [hα1, hβ4, map_mul, hσ3_42, he]; ring)))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (σ3 wβ) hwα hw_σ3
        exact ⟨u, hu, Or.inr (Or.inr (Or.inl (by rw [hα2, hβ1, map_mul, hσ3_12, he]; ring)))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα wβ hwα hwβ
        exact ⟨u, hu, Or.inl (by rw [hα2, hβ2, he]; ring)⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (σ2 wβ) hwα hw_σ2
        exact ⟨u, hu, Or.inr (Or.inl (by rw [hα2, hβ3, map_mul, hσ2_43, he]; ring))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (conj wβ) hwα hw_conj
        exact ⟨u, hu, Or.inr (Or.inr (Or.inr (by rw [hα2, hβ4, map_mul, hconj_42, he]; ring)))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (conj wβ) hwα hw_conj
        exact ⟨u, hu, Or.inr (Or.inr (Or.inr (by rw [hα3, hβ1, map_mul, hconj_12, he]; ring)))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (σ3 wβ) hwα hw_σ3
        exact ⟨u, hu, Or.inr (Or.inr (Or.inl (by rw [hα3, hβ2, map_mul, hσ3_13, he]; ring)))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα wβ hwα hwβ
        exact ⟨u, hu, Or.inl (by rw [hα3, hβ3, he]; ring)⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (σ2 wβ) hwα hw_σ2
        exact ⟨u, hu, Or.inr (Or.inl (by rw [hα3, hβ4, map_mul, hσ2_42, he]; ring))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (σ2 wβ) hwα hw_σ2
        exact ⟨u, hu, Or.inr (Or.inl (by rw [hα4, hβ1, map_mul, hσ2_12, he]; ring))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (conj wβ) hwα hw_conj
        exact ⟨u, hu, Or.inr (Or.inr (Or.inr (by rw [hα4, hβ2, map_mul, hconj_13, he]; ring)))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα (σ3 wβ) hwα hw_σ3
        exact ⟨u, hu, Or.inr (Or.inr (Or.inl (by rw [hα4, hβ3, map_mul, hσ3_43, he]; ring)))⟩
      · obtain ⟨u, hu, he⟩ := hquot wα wβ hwα hwβ
        exact ⟨u, hu, Or.inl (by rw [hα4, hβ4, he]; ring)⟩
    obtain ⟨u, hu, he⟩ := hprod_rel
    obtain ⟨s, k, hs, rfl⟩ := unit_mul_conj_eq_one hu
    exact ⟨s, k, hs, he⟩
  -- Primary normalization (c_0 ≡ 1 mod 5, c_1 ≡ 0 mod 5) forces s = 1 and k = 0!
  obtain ⟨s, k, hs, hrel'⟩ := hrel
  have htr_inv : ∀ γ : Cyclo5,
      4 * (σ2 γ).c0 - (σ2 γ).c1 - (σ2 γ).c2 - (σ2 γ).c3 = 4 * γ.c0 - γ.c1 - γ.c2 - γ.c3 ∧
      4 * (σ3 γ).c0 - (σ3 γ).c1 - (σ3 γ).c2 - (σ3 γ).c3 = 4 * γ.c0 - γ.c1 - γ.c2 - γ.c3 ∧
      4 * (conj γ).c0 - (conj γ).c1 - (conj γ).c2 - (conj γ).c3 = 4 * γ.c0 - γ.c1 - γ.c2 - γ.c3 := by
    intro γ; refine ⟨?_, ?_, ?_⟩ <;> simp [σ2, σ2Fun, σ3, σ3Fun, conj, conjFun] <;> ring
  have hc1_inv : ∀ γ : Cyclo5, (γ.c1 + 2 * γ.c2 + 3 * γ.c3) % 5 = 0 →
      ((σ2 γ).c1 + 2 * (σ2 γ).c2 + 3 * (σ2 γ).c3) % 5 = 0 ∧
      ((σ3 γ).c1 + 2 * (σ3 γ).c2 + 3 * (σ3 γ).c3) % 5 = 0 ∧
      ((conj γ).c1 + 2 * (conj γ).c2 + 3 * (conj γ).c3) % 5 = 0 := by
    intro γ h; refine ⟨?_, ?_, ?_⟩ <;> (simp [σ2, σ2Fun, σ3, σ3Fun, conj, conjFun]; omega)
  have hforce : ∀ γ : Cyclo5,
      (4 * γ.c0 - γ.c1 - γ.c2 - γ.c3) % 5 = 1 →
      (γ.c1 + 2 * γ.c2 + 3 * γ.c3) % 5 = 0 →
      α = ((s : Cyclo5) * ζ ^ k.val) * γ →
      4 * α.c0 - α.c1 - α.c2 - α.c3 = 4 * γ.c0 - γ.c1 - γ.c2 - γ.c3 := by
    intro γ hγ0 hγ1 hαγ
    have hsk : s = 1 ∧ k = 0 := by
      have hf0 : ∀ z : Cyclo5, (z.c0 + z.c1 + z.c2 + z.c3) % 5 = (-(4 * z.c0 - z.c1 - z.c2 - z.c3)) % 5 := fun z => by omega
      have hα_f0 : (α.c0 + α.c1 + α.c2 + α.c3) % 5 = 4 := by have := hf0 α; omega
      have hγ_f0 : (γ.c0 + γ.c1 + γ.c2 + γ.c3) % 5 = 4 := by have := hf0 γ; omega
      have hs1 : s = 1 := by
        have hm : ∀ (a : Cyclo5) (t : Fin 5), ((ζ ^ t.val * a).c0 + (ζ ^ t.val * a).c1 + (ζ ^ t.val * a).c2 + (ζ ^ t.val * a).c3) % 5 =
            (a.c0 + a.c1 + a.c2 + a.c3) % 5 := fun a t => by
          fin_cases t
          all_goals
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one,
              Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
            try rw [pow_zero]
            try rw [pow_one]
            try rw [ζ_pow2]
            try rw [ζ_pow3]
            try rw [ζ_pow4]
            simp only [ζ, mul_c0, mul_c1, mul_c2, mul_c3,
              one_c0, one_c1, one_c2, one_c3, zero_c0, zero_c1, zero_c2, zero_c3]
            try ring_nf
            try omega
        rcases hs with rfl | rfl
        · rfl
        · exfalso
          have h1 := hm γ k
          have h2 : (((-1 : ℤ) : Cyclo5) * ζ ^ k.val * γ).c0 + (((-1 : ℤ) : Cyclo5) * ζ ^ k.val * γ).c1 +
              (((-1 : ℤ) : Cyclo5) * ζ ^ k.val * γ).c2 + (((-1 : ℤ) : Cyclo5) * ζ ^ k.val * γ).c3 =
              -((ζ ^ k.val * γ).c0 + (ζ ^ k.val * γ).c1 + (ζ ^ k.val * γ).c2 + (ζ ^ k.val * γ).c3) := by
            rw [mul_assoc, Int.cast_neg, Int.cast_one, neg_one_mul]
            simp only [neg_c0, neg_c1, neg_c2, neg_c3]; ring
          rw [hαγ, h2] at hα_f0; omega
      have hk0 : k = 0 := by
        rw [hs1, Int.cast_one, one_mul] at hαγ
        have hm1 : ∀ (a : Cyclo5) (t : Fin 5),
            ((ζ ^ t.val * a).c1 + 2 * (ζ ^ t.val * a).c2 + 3 * (ζ ^ t.val * a).c3) % 5 =
            ((a.c1 + 2 * a.c2 + 3 * a.c3) + (t.val : ℤ) * (a.c0 + a.c1 + a.c2 + a.c3)) % 5 := fun a t => by
          fin_cases t
          all_goals
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one,
              Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
            try rw [pow_zero]
            try rw [pow_one]
            try rw [ζ_pow2]
            try rw [ζ_pow3]
            try rw [ζ_pow4]
            simp only [ζ, mul_c0, mul_c1, mul_c2, mul_c3,
              one_c0, one_c1, one_c2, one_c3, zero_c0, zero_c1, zero_c2, zero_c3]
            try ring_nf
            try omega
        have h1 := hm1 γ k
        rw [← hαγ] at h1
        fin_cases k
        · rfl
        · exfalso; simp only [Fin.mk_one, Fin.val_one] at h1; omega
        · exfalso; simp only [Fin.reduceFinMk, Fin.val_two] at h1; omega
        · exfalso; simp only [Fin.reduceFinMk, show (3 : Fin 5).val = 3 from rfl] at h1; omega
        · exfalso; simp only [Fin.reduceFinMk, show (4 : Fin 5).val = 4 from rfl] at h1; omega
      exact ⟨hs1, hk0⟩
    rw [hsk.1, hsk.2] at hαγ; simp at hαγ; rw [hαγ]
  rcases hrel' with h | h | h | h
  · exact hforce β hβ0 hβ1 h
  · have := hforce (σ2 β) (by rw [(htr_inv β).1]; exact hβ0) (hc1_inv β hβ1).1 h
    rwa [(htr_inv β).1] at this
  · have := hforce (σ3 β) (by rw [(htr_inv β).2.1]; exact hβ0) (hc1_inv β hβ1).2.1 h
    rwa [(htr_inv β).2.1] at this
  · have := hforce (conj β) (by rw [(htr_inv β).2.2]; exact hβ0) (hc1_inv β hβ1).2.2 h
    rwa [(htr_inv β).2.2] at this

end Cyclo5
set_option maxHeartbeats 800000 in
private lemma quintic_criterion (p : ℕ) (hp : p.Prime) (hp5 : p % 5 = 1) :
    2 ^ ((p - 1) / 5) % p = 1 ↔
      ∃ x u v w : ℤ,
        16 * (p : ℤ) = x ^ 2 + 50 * u ^ 2 + 50 * v ^ 2 + 125 * w ^ 2 ∧
        x * w = v ^ 2 - 4 * u * v - u ^ 2 ∧
        x % 5 = 1 ∧ (2 : ℤ) ∣ x := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt5 : 5 < p := by
    by_contra hle; push Not at hle; interval_cases p <;> simp_all [Nat.Prime]
  have hp_odd : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega); omega
  have hpow_iff : 2 ^ ((p - 1) / 5) % p = 1 ↔ (2 : ZMod p) ^ ((p - 1) / 5) = 1 := by
    constructor
    · intro h
      have : ((2 ^ ((p - 1) / 5) : ℕ) : ZMod p) = ((2 ^ ((p - 1) / 5) % p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod]
      simpa [h] using this
    · intro h
      have hcast : ((2 ^ ((p - 1) / 5) : ℕ) : ZMod p) = (1 : ℕ) := by simpa using h
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] using hmod
  rw [hpow_iff, pow_eq_one_iff_odd_cyc00 (by decide : 2 ≤ 5) (by omega : 5 ∣ p - 1)]
  obtain ⟨g, hg⟩ := exists_prim_root_zmod p
  obtain ⟨χ, hχ0, hχ1, hχm, hχ5, hχ_eq1, hχg⟩ :=
    exists_mult_char Cyclo5.ζ_pow5 (fun r h1 h2 => Cyclo5.ζ_ne_pow h1 h2)
      hg (by decide : 0 < 5) (by omega : 5 ∣ p - 1)
  have hsum0 : ∀ r : ℕ, ¬ 5 ∣ r → ∑ x : ZMod p, (χ x) ^ r = 0 := fun r hr =>
    sum_zmod_pow_eq_zero Cyclo5.ζ_pow5 (fun r h1 h2 => Cyclo5.ζ_ne_pow h1 h2) hg (by omega) χ hχ0 hχg hr
  have hχ_neg1 : χ (-1) = 1 := by
    apply (hχ_eq1 (-1) (fun h => by have := congr_arg Neg.neg h; simp at this)).mpr
    have heven : Even ((p - 1) / 5) := ⟨(p - 1) / 10, by omega⟩
    exact heven.neg_one_pow
  let J : Cyclo5 := ∑ x : ZMod p, χ x * χ (1 - x)
  have hJ_mul_conj : J * Cyclo5.conj J = (p : Cyclo5) := by
    have hmul := jacobi_norm_eq_p Cyclo5.ζ_pow5 (fun r h1 h2 => Cyclo5.ζ_ne_pow h1 h2)
      hg (by decide : 0 < 5) (by omega : 5 ∣ p - 1) Cyclo5.conj Cyclo5.conj_conj Cyclo5.conj_ζ
      χ hχ0 hχ1 hχm hχ5 hχg 1 1 (by decide) (by decide) (by decide)
    simpa [J] using hmul
  -- Symmetric coordinates b1, b2, b3, b4 with J = b1 ζ + b2 ζ^2 + b3 ζ^3 + b4 ζ^4
  let b1 : ℤ := J.c1 - J.c0
  let b2 : ℤ := J.c2 - J.c0
  let b3 : ℤ := J.c3 - J.c0
  let b4 : ℤ := -J.c0
  let xJ : ℤ := 4 * J.c0 - J.c1 - J.c2 - J.c3
  have hs_rel : b1 * b2 + b2 * b3 + b3 * b4 = b1 * b3 + b2 * b4 + b1 * b4 ∧
      b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 - (b1 * b2 + b2 * b3 + b3 * b4) = (p : ℤ) := by
    have h0 := congr_arg Cyclo5.c0 hJ_mul_conj
    have h1 := congr_arg Cyclo5.c1 hJ_mul_conj
    have h2 := congr_arg Cyclo5.c2 hJ_mul_conj
    rw [Cyclo5.cast_nat] at h0 h1 h2
    simp only [Cyclo5.mul_c0, Cyclo5.mul_c1, Cyclo5.mul_c2, Cyclo5.conj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Cyclo5.conjFun] at h0 h1 h2
    dsimp only [b1, b2, b3, b4]
    exact ⟨by linear_combination -h2 + h1, by linear_combination h0⟩
  -- Primary congruences via ring hom to dual numbers ZMod 5[ε]/(ε^2): ψ(a) = (a0+a1+a2+a3, a1+2a2+3a3)
  have hJ_prim : xJ % 5 = 1 ∧ (J.c1 + 2 * J.c2 + 3 * J.c3) % 5 = 0 := by
    let S := Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ x ≠ 1
    have hS_card : S.card = p - 2 := by
      have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
    let f0 (a : Cyclo5) : ZMod 5 := (a.c0 : ZMod 5) + (a.c1 : ZMod 5) + (a.c2 : ZMod 5) + (a.c3 : ZMod 5)
    let f1 (a : Cyclo5) : ZMod 5 := (a.c1 : ZMod 5) + 2 * (a.c2 : ZMod 5) + 3 * (a.c3 : ZMod 5)
    have hf0_add : ∀ a b : Cyclo5, f0 (a + b) = f0 a + f0 b := fun a b => by
      dsimp only [f0]; simp [Cyclo5.add_c0, Cyclo5.add_c1, Cyclo5.add_c2, Cyclo5.add_c3]; ring
    have hf1_add : ∀ a b : Cyclo5, f1 (a + b) = f1 a + f1 b := fun a b => by
      dsimp only [f1]; simp [Cyclo5.add_c1, Cyclo5.add_c2, Cyclo5.add_c3]; ring
    have hf0_mul : ∀ a b : Cyclo5, f0 (a * b) = f0 a * f0 b := fun a b => by
      dsimp only [f0]
      simp only [Cyclo5.mul_c0, Cyclo5.mul_c1, Cyclo5.mul_c2, Cyclo5.mul_c3,
        Int.cast_sub, Int.cast_add, Int.cast_mul]
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination (-(a.c1 : ZMod 5) * b.c3 - (a.c2 : ZMod 5) * b.c2 - (a.c3 : ZMod 5) * b.c1) * h5
    have hf1_mul : ∀ a b : Cyclo5, f1 (a * b) = f0 a * f1 b + f1 a * f0 b := fun a b => by
      dsimp only [f0, f1]
      simp only [Cyclo5.mul_c0, Cyclo5.mul_c1, Cyclo5.mul_c2, Cyclo5.mul_c3,
        Int.cast_sub, Int.cast_add, Int.cast_mul]
      have h5 : (5 : ZMod 5) = 0 := by decide
      linear_combination
        (-2 * (a.c1 : ZMod 5) * b.c3 - 2 * (a.c2 : ZMod 5) * b.c2 - (a.c2 : ZMod 5) * b.c3 -
          2 * (a.c3 : ZMod 5) * b.c1 - (a.c3 : ZMod 5) * b.c2 - (a.c3 : ZMod 5) * b.c3) * h5
    have hf_ζ_pow : ∀ m : ℕ, f0 (Cyclo5.ζ ^ m) = 1 ∧ f1 (Cyclo5.ζ ^ m) = (m : ZMod 5) := by
      intro m; induction m with
      | zero => refine ⟨by simp [f0, Cyclo5.one_c0, Cyclo5.one_c1, Cyclo5.one_c2, Cyclo5.one_c3],
          by simp [f1, Cyclo5.one_c1, Cyclo5.one_c2, Cyclo5.one_c3]⟩
      | succ m ih =>
        rw [pow_succ, hf0_mul, hf1_mul, ih.1, ih.2]
        have hf0ζ : f0 Cyclo5.ζ = 1 := by simp [f0, Cyclo5.ζ]
        have hf1ζ : f1 Cyclo5.ζ = 1 := by simp [f1, Cyclo5.ζ]
        rw [hf0ζ, hf1ζ]; push_cast; exact ⟨by ring, by ring⟩
    have hf0_sum : ∀ (t : Finset (ZMod p)) (F : ZMod p → Cyclo5), f0 (∑ x ∈ t, F x) = ∑ x ∈ t, f0 (F x) := by
      intro t F; classical induction t using Finset.induction_on with
      | empty => simp [f0, Cyclo5.zero_c0, Cyclo5.zero_c1, Cyclo5.zero_c2, Cyclo5.zero_c3]
      | insert a s ha ih => rw [Finset.sum_insert ha, hf0_add, ih, Finset.sum_insert ha]
    have hf1_sum : ∀ (t : Finset (ZMod p)) (F : ZMod p → Cyclo5), f1 (∑ x ∈ t, F x) = ∑ x ∈ t, f1 (F x) := by
      intro t F; classical induction t using Finset.induction_on with
      | empty => simp [f1, Cyclo5.zero_c1, Cyclo5.zero_c2, Cyclo5.zero_c3]
      | insert a s ha ih => rw [Finset.sum_insert ha, hf1_add, ih, Finset.sum_insert ha]
    have hJ_S : J = ∑ x ∈ S, χ x * χ (1 - x) := by
      dsimp only [J]
      have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
      rw [this, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
      simp [hχ0]
    have htop : ∀ y : (ZMod p)ˣ, ∃ m : ℕ, m < p - 1 ∧ g ^ m = y := by
      intro y
      have hcard : Nat.card (Subgroup.zpowers g) = Nat.card (ZMod p)ˣ := by
        rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units]
      have hmem : y ∈ Subgroup.zpowers g := by rw [Subgroup.eq_top_of_card_eq _ hcard]; trivial
      obtain ⟨k, hk⟩ := hmem
      have hpos : (0 : ℤ) ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by have := orderOf_pos g; omega)
      refine ⟨(k % (orderOf g : ℤ)).toNat, ?_, ?_⟩
      · have hlt : k % (orderOf g : ℤ) < (orderOf g : ℤ) := Int.emod_lt_of_pos k (by have := orderOf_pos g; omega)
        exact ((Int.toNat_lt hpos).mpr hlt).trans_eq hg
      · rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf]; exact hk
    have hf0_χ : ∀ y : ZMod p, y ≠ 0 → f0 (χ y) = 1 := by
      intro y hy
      obtain ⟨m, _, hm⟩ := htop (Units.mk0 y hy)
      rw [show χ y = Cyclo5.ζ ^ m from hχg (Units.mk0 y hy) m hm]
      exact (hf_ζ_pow m).1
    have hf0_J : f0 J = -1 := by
      rw [hJ_S, hf0_sum]
      have : ∀ x ∈ S, f0 (χ x * χ (1 - x)) = 1 := fun x hx => by
        obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
        rw [hf0_mul, hf0_χ x hx0, hf0_χ (1 - x) (sub_ne_zero.mpr (Ne.symm hx1)), mul_one]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]
      have hp_mod : ((p - 2 : ℕ) : ZMod 5) = ((p - 2) % 5 : ℕ) := (ZMod.natCast_mod _ _).symm
      rw [hp_mod, show (p - 2) % 5 = 4 by omega]; decide
    have hx_mod : xJ % 5 = 1 := by
      have hcast : ((xJ : ℤ) : ZMod 5) = -f0 J := by
        dsimp only [xJ, f0]; push_cast
        have h5 : (5 : ZMod 5) = 0 := by decide
        linear_combination (J.c0 : ZMod 5) * h5
      rw [hf0_J, neg_neg] at hcast
      have := (ZMod.intCast_eq_intCast_iff xJ 1 5).mp (by simpa using hcast)
      simpa [Int.ModEq] using this
    -- Now f1 J = 2 * ∑_{x ∈ S} idx(x) = 2 * ∑_{m=1}^{p-2} m = (p-2)(p-1) ≡ 0 (mod 5)!
    have hf1_J : f1 J = 0 := by
      let idx (x : ZMod p) : ℕ := if hx : x = 0 then 0 else (htop (Units.mk0 x hx)).choose
      have hidx_lt : ∀ x : ZMod p, x ≠ 0 → idx x < p - 1 := fun x hx => by
        simp only [idx, hx, ↓reduceDIte]; exact (htop (Units.mk0 x hx)).choose_spec.1
      have hidx_eq : ∀ (x : ZMod p) (hx : x ≠ 0), g ^ idx x = Units.mk0 x hx := fun x hx => by
        simp only [idx, hx, ↓reduceDIte]; exact (htop (Units.mk0 x hx)).choose_spec.2
      have hidx_inj : ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 → idx x = idx y → x = y := by
        intro x y hx hy heq
        have : Units.mk0 x hx = Units.mk0 y hy := by rw [← hidx_eq x hx, ← hidx_eq y hy, heq]
        exact congr_arg Units.val this
      have hf1_χ : ∀ y : ZMod p, y ≠ 0 → f1 (χ y) = (idx y : ZMod 5) := by
        intro y hy
        rw [show χ y = Cyclo5.ζ ^ idx y from hχg (Units.mk0 y hy) (idx y) (hidx_eq y hy)]
        exact (hf_ζ_pow (idx y)).2
      rw [hJ_S, hf1_sum]
      have hterm : ∀ x ∈ S, f1 (χ x * χ (1 - x)) = (idx x : ZMod 5) + (idx (1 - x) : ZMod 5) := by
        intro x hx
        obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
        have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
        rw [hf1_mul, hf0_χ x hx0, hf0_χ (1 - x) h1x, hf1_χ x hx0, hf1_χ (1 - x) h1x]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hswap : ∑ x ∈ S, (idx (1 - x) : ZMod 5) = ∑ x ∈ S, (idx x : ZMod 5) :=
        Finset.sum_bij (fun x _ => 1 - x)
          (fun x hx => by
            obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr (Ne.symm hx1),
              fun h => hx0 (by linear_combination -h)⟩)
          (fun _ _ _ _ h => by linear_combination -h)
          (fun y hy => by
            obtain ⟨hy0, hy1⟩ := (Finset.mem_filter.mp hy).2
            exact ⟨1 - y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr (Ne.symm hy1),
              fun h => hy0 (by linear_combination -h)⟩, by ring⟩)
          (fun _ _ => rfl)
      rw [hswap, ← two_mul]
      have hidx_1 : idx 1 = 0 := by
        have hlt := hidx_lt 1 one_ne_zero
        have hg0 : g ^ idx 1 = 1 := by rw [hidx_eq 1 one_ne_zero]; exact Units.ext rfl
        have hd : p - 1 ∣ idx 1 := hg ▸ orderOf_dvd_of_pow_eq_one hg0
        exact Nat.eq_zero_of_dvd_of_lt hd hlt
      have hsum_idx : ∑ x ∈ S, idx x = ∑ m ∈ Finset.range (p - 1), m := by
        have hnz : ∑ x ∈ Finset.univ.erase (0 : ZMod p), idx x = ∑ x ∈ S, idx x := by
          have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
          rw [this, ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩), hidx_1, add_zero]
        rw [← hnz]
        refine Finset.sum_bij (fun x _ => idx x)
          (fun x hx => Finset.mem_range.mpr (hidx_lt x (Finset.mem_erase.mp hx).1))
          (fun x hx y hy he => hidx_inj x y (Finset.mem_erase.mp hx).1 (Finset.mem_erase.mp hy).1 he)
          (fun m hm => by
            let y : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
            have hy0 : y ≠ 0 := (g ^ m).ne_zero
            have hmeq : idx y = m := by
              have hpow : g ^ idx y = g ^ m := by rw [hidx_eq y hy0]; exact Units.ext rfl
              have hmod : idx y ≡ m [MOD p - 1] := hg ▸ pow_eq_pow_iff_modEq.mp hpow
              have h1 := hidx_lt y hy0
              have h2 := Finset.mem_range.mp hm
              have : idx y % (p - 1) = m % (p - 1) := hmod
              rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
            exact ⟨y, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ _⟩, hmeq⟩)
          (fun _ _ => rfl)
      have h2sum : 2 * ∑ m ∈ Finset.range (p - 1), m = (p - 1) * (p - 2) := by
        have h := Finset.sum_range_id_mul_two (p - 1)
        simpa [show p - 1 - 1 = p - 2 by omega, mul_comm] using h
      have hcast_eq : 2 * ∑ x ∈ S, (idx x : ZMod 5) = ((2 * ∑ x ∈ S, idx x : ℕ) : ZMod 5) := by
        push_cast; rfl
      rw [hcast_eq, hsum_idx, h2sum]
      exact (ZMod.natCast_eq_zero_iff _ 5).mpr (dvd_mul_of_dvd_left (by omega : 5 ∣ p - 1) _)
    have h1_mod : (J.c1 + 2 * J.c2 + 3 * J.c3) % 5 = 0 := by
      have hcast : ((J.c1 + 2 * J.c2 + 3 * J.c3 : ℤ) : ZMod 5) = 0 := by
        simpa [f1] using hf1_J
      exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hcast)
    exact ⟨hx_mod, h1_mod⟩
  -- Deduce 5 divides w5, u5, v5 from mod 5 equations!
  have h5_uvw : (5 : ℤ) ∣ (b1 - b2 - b3 + b4) ∧
      (5 : ℤ) ∣ (b1 + 2 * b2 - 2 * b3 - b4) ∧
      (5 : ℤ) ∣ (2 * b1 - b2 + b3 - 2 * b4) := by
    have hx_m : (-(b1 + b2 + b3 + b4)) % 5 = 1 := by
      have : -(b1 + b2 + b3 + b4) = xJ := by dsimp only [b1, b2, b3, b4, xJ]; ring
      rw [this]; exact hJ_prim.1
    have h1_m : (b1 + 2 * b2 + 3 * b3 + 4 * b4) % 5 = 0 := by
      have : b1 + 2 * b2 + 3 * b3 + 4 * b4 = (J.c1 + 2 * J.c2 + 3 * J.c3) - 10 * J.c0 := by
        dsimp only [b1, b2, b3, b4]; ring
      rw [this]; have := hJ_prim.2; omega
    have hs12_m : (b1 * b2 + b2 * b3 + b3 * b4) % 5 = (b1 * b3 + b2 * b4 + b1 * b4) % 5 := by
      rw [hs_rel.1]
    have hsub_m : (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 - (b1 * b2 + b2 * b3 + b3 * b4)) % 5 = 1 := by
      rw [hs_rel.2]; omega
    -- Reduce to ZMod 5 and check all 625 cases with decide!
    have hfin : ∀ (a1 a2 a3 a4 : ZMod 5),
        -(a1 + a2 + a3 + a4) = 1 →
        a1 + 2 * a2 + 3 * a3 + 4 * a4 = 0 →
        a1 * a2 + a2 * a3 + a3 * a4 = a1 * a3 + a2 * a4 + a1 * a4 →
        a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 - (a1 * a2 + a2 * a3 + a3 * a4) = 1 →
        a1 - a2 - a3 + a4 = 0 ∧ a1 + 2 * a2 - 2 * a3 - a4 = 0 ∧ 2 * a1 - a2 + a3 - 2 * a4 = 0 := by
      decide
    have hz := hfin (b1 : ZMod 5) (b2 : ZMod 5) (b3 : ZMod 5) (b4 : ZMod 5)
      (by have h := (ZMod.intCast_eq_intCast_iff _ _ 5).mpr (show -(b1 + b2 + b3 + b4) ≡ 1 [ZMOD 5] from hx_m); push_cast at h; exact h)
      (by have h := (ZMod.intCast_eq_intCast_iff _ _ 5).mpr (show b1 + 2 * b2 + 3 * b3 + 4 * b4 ≡ 0 [ZMOD 5] from h1_m); push_cast at h; exact h)
      (by have h := (ZMod.intCast_eq_intCast_iff _ _ 5).mpr (show b1 * b2 + b2 * b3 + b3 * b4 ≡ b1 * b3 + b2 * b4 + b1 * b4 [ZMOD 5] from hs12_m); push_cast at h; exact h)
      (by have h := (ZMod.intCast_eq_intCast_iff _ _ 5).mpr (show b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 - (b1 * b2 + b2 * b3 + b3 * b4) ≡ 1 [ZMOD 5] from hsub_m); push_cast at h; exact h)
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast; exact hz.1),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast; exact hz.2.1),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast; exact hz.2.2)⟩
  -- Exact identity: 25 * cyc00 p 5 = p - 14 + 3 * xJ!
  have h25c : (25 * cyc00 p 5 : ℤ) = (p : ℤ) - 14 + 3 * xJ := by
    let S := Finset.univ.filter fun x : ZMod p => x ≠ 0 ∧ x ≠ 1
    have hS_card : S.card = p - 2 := by
      have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
    have hsum : ∑ x ∈ S,
        (1 + χ x + (χ x) ^ 2 + (χ x) ^ 3 + (χ x) ^ 4) *
        (1 + χ (1 - x) + (χ (1 - x)) ^ 2 + (χ (1 - x)) ^ 3 + (χ (1 - x)) ^ 4) =
        ((25 * cyc00 p 5 : ℕ) : Cyclo5) := by
      have hfac : ∀ y : ZMod p, y ≠ 0 →
          1 + χ y + (χ y) ^ 2 + (χ y) ^ 3 + (χ y) ^ 4 =
          if y ^ ((p - 1) / 5) = 1 then (5 : Cyclo5) else 0 := by
        intro y hy
        split_ifs with h
        · rw [(hχ_eq1 y hy).mpr h]; norm_num
        · have hne : χ y ≠ 1 := fun he => h ((hχ_eq1 y hy).mp he)
          have hq : (χ y - 1) * (1 + χ y + (χ y) ^ 2 + (χ y) ^ 3 + (χ y) ^ 4) = 0 := by
            linear_combination hχ5 y hy
          exact (mul_eq_zero.mp hq).resolve_left (sub_ne_zero.mpr hne)
      rw [Finset.sum_congr rfl fun x hx => by
        obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
        rw [hfac x hx0, hfac (1 - x) (sub_ne_zero.mpr (Ne.symm hx1))]]
      have hite : ∀ x : ZMod p,
          (if x ^ ((p - 1) / 5) = 1 then (5 : Cyclo5) else 0) *
          (if (1 - x) ^ ((p - 1) / 5) = 1 then (5 : Cyclo5) else 0) =
          if x ^ ((p - 1) / 5) = 1 ∧ (1 - x) ^ ((p - 1) / 5) = 1 then (25 : Cyclo5) else 0 := by
        intro x; split_ifs with h1 h2 h3 <;> simp_all
        all_goals try norm_num
      simp_rw [hite]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hc : (S.filter fun x => x ^ ((p - 1) / 5) = 1 ∧ (1 - x) ^ ((p - 1) / 5) = 1).card = cyc00 p 5 := by
        unfold cyc00; congr 1; ext x; simp [S, and_assoc]
      rw [hc]; push_cast; ring
    have hpow_sum : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∑ x ∈ S, (χ x) ^ r = -1 := by
      intro r h1 h2
      have h := hsum0 r (by omega)
      have hsp : ∑ x : ZMod p, (χ x) ^ r = (∑ x ∈ S, (χ x) ^ r) + (χ 0) ^ r + (χ 1) ^ r := by
        have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
        have h1 := Finset.sum_erase_add (Finset.univ.erase (0 : ZMod p)) (fun x => (χ x) ^ r) (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)
        have h0 := Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) (fun x => (χ x) ^ r) (Finset.mem_univ (0 : ZMod p))
        rw [this]; linear_combination -h0 - h1
      rw [hsp, hχ0, zero_pow (by omega), hχ1, one_pow] at h; linear_combination h
    have hswap : ∀ f : ZMod p → Cyclo5, ∑ x ∈ S, f (1 - x) = ∑ x ∈ S, f x := fun f =>
      Finset.sum_bij (fun x _ => 1 - x)
        (fun x hx => by
          obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr (Ne.symm hx1),
            fun h => hx0 (by linear_combination -h)⟩)
        (fun _ _ _ _ h => by linear_combination -h)
        (fun y hy => by
          obtain ⟨hy0, hy1⟩ := (Finset.mem_filter.mp hy).2
          exact ⟨1 - y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_ne_zero.mpr (Ne.symm hy1),
            fun h => hy0 (by linear_combination -h)⟩, by ring⟩)
        (fun _ _ => rfl)
    let Js (r s : ℕ) : Cyclo5 := ∑ x ∈ S, (χ x) ^ r * (χ (1 - x)) ^ s
    have hJs_sym : ∀ r s : ℕ, Js r s = Js s r := fun r s => by
      dsimp only [Js]
      rw [← hswap (fun x => (χ x) ^ r * (χ (1 - x)) ^ s)]
      refine Finset.sum_congr rfl fun x _ => by simp [mul_comm]
    have hJs_opp : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → Js r (5 - r) = -1 := by
      intro r h1 h2
      dsimp only [Js]
      have hbij : ∑ x ∈ S, (χ x) ^ r * (χ (1 - x)) ^ (5 - r) =
          ∑ x ∈ S, (χ (-x * (1 - x)⁻¹)) ^ r := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
        have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
        rw [show -x * (1 - x)⁻¹ = (-1) * (x * (1 - x)⁻¹) by ring, hχm, hχm, hχ_neg1, one_mul, mul_pow]
        congr 1
        have hmul : (χ (1 - x) * χ (1 - x)⁻¹) ^ r = 1 := by
          rw [← hχm, mul_inv_cancel₀ h1x, hχ1, one_pow]
        calc (χ (1 - x)) ^ (5 - r) = (χ (1 - x)) ^ (5 - r) * ((χ (1 - x)) ^ r * (χ (1 - x)⁻¹) ^ r) := by
              rw [← mul_pow, hmul, mul_one]
          _ = (χ (1 - x)) ^ 5 * (χ (1 - x)⁻¹) ^ r := by
              rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
          _ = (χ (1 - x)⁻¹) ^ r := by rw [hχ5 _ h1x, one_mul]
      rw [hbij]
      have hsum_t : ∑ x ∈ S, (χ (-x * (1 - x)⁻¹)) ^ r = ∑ t ∈ S, (χ t) ^ r :=
        Finset.sum_bij (fun x _ => -x * (1 - x)⁻¹)
          (fun x hx => by
            obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
            have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (neg_ne_zero.mpr hx0) (inv_ne_zero h1x), fun h => ?_⟩
            have : -x = 1 - x := by
              calc -x = -x * (1 - x)⁻¹ * (1 - x) := by rw [mul_assoc, inv_mul_cancel₀ h1x, mul_one]
                _ = 1 - x := by rw [h, one_mul]
            exact one_ne_zero (by linear_combination -this))
          (fun x hx y hy h => by
            have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hx).2.2)
            have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hy).2.2)
            have : -x * (1 - y) = -y * (1 - x) := by
              calc -x * (1 - y) = -x * (1 - x)⁻¹ * ((1 - x) * (1 - y)) := by field_simp
                _ = -y * (1 - y)⁻¹ * ((1 - x) * (1 - y)) := by rw [h]
                _ = -y * (1 - x) := by field_simp
            linear_combination -this)
          (fun t ht => by
            obtain ⟨ht0, ht1⟩ := (Finset.mem_filter.mp ht).2
            have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
            let x : ZMod p := -t * (1 - t)⁻¹
            have hx0 : x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ht0) (inv_ne_zero h1t)
            have h1x : 1 - x = (1 - t)⁻¹ := by
              dsimp only [x]
              calc 1 - -t * (1 - t)⁻¹ = ((1 - t) + t) * (1 - t)⁻¹ := by field_simp; ring
                _ = (1 - t)⁻¹ := by simp
            have hx1 : x ≠ 1 := fun h => by rw [h, sub_self] at h1x; exact inv_ne_zero h1t h1x.symm
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hx1⟩, ?_⟩
            rw [h1x, inv_inv]; dsimp only [x]
            rw [show -(-t * (1 - t)⁻¹) = t * (1 - t)⁻¹ by ring, mul_assoc, inv_mul_cancel₀ h1t, mul_one])
          (fun _ _ => rfl)
      rw [hsum_t]; exact hpow_sum r h1 h2
    -- Key orbit identity: Js r s = Js r t whenever 5 ∣ (r + s + t), via t' = -x / (1 - x)!
    have hJs_orb : ∀ r s t : ℕ, 1 ≤ r → 1 ≤ s → 1 ≤ t → 5 ∣ (r + s + t) → Js r s = Js r t := by
      intro r s t hr hs ht hsum5
      dsimp only [Js]
      refine Finset.sum_bij (fun x _ => -x * (1 - x)⁻¹)
        (fun x hx => by
          obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
          have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (neg_ne_zero.mpr hx0) (inv_ne_zero h1x), fun h => ?_⟩
          have : -x = 1 - x := by
            calc -x = -x * (1 - x)⁻¹ * (1 - x) := by rw [mul_assoc, inv_mul_cancel₀ h1x, mul_one]
              _ = 1 - x := by rw [h, one_mul]
          exact one_ne_zero (by linear_combination -this))
        (fun x hx y hy h => by
          have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hx).2.2)
          have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hy).2.2)
          have : -x * (1 - y) = -y * (1 - x) := by
            calc -x * (1 - y) = -x * (1 - x)⁻¹ * ((1 - x) * (1 - y)) := by field_simp
              _ = -y * (1 - y)⁻¹ * ((1 - x) * (1 - y)) := by rw [h]
              _ = -y * (1 - x) := by field_simp
          linear_combination -this)
        (fun y hy => by
          obtain ⟨hy0, hy1⟩ := (Finset.mem_filter.mp hy).2
          have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
          let x : ZMod p := -y * (1 - y)⁻¹
          have hx0 : x ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hy0) (inv_ne_zero h1y)
          have h1x : 1 - x = (1 - y)⁻¹ := by
            dsimp only [x]
            calc 1 - -y * (1 - y)⁻¹ = ((1 - y) + y) * (1 - y)⁻¹ := by field_simp; ring
              _ = (1 - y)⁻¹ := by simp
          have hx1 : x ≠ 1 := fun h => by rw [h, sub_self] at h1x; exact inv_ne_zero h1y h1x.symm
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hx1⟩, ?_⟩
          rw [h1x, inv_inv]; dsimp only [x]
          rw [show -(-y * (1 - y)⁻¹) = y * (1 - y)⁻¹ by ring, mul_assoc, inv_mul_cancel₀ h1y, mul_one])
        (fun x hx => by
          obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
          have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
          have h1t : 1 - (-x * (1 - x)⁻¹) = (1 - x)⁻¹ := by
            calc 1 - (-x * (1 - x)⁻¹) = ((1 - x) + x) * (1 - x)⁻¹ := by field_simp; ring
              _ = (1 - x)⁻¹ := by simp
          rw [h1t, show -x * (1 - x)⁻¹ = (-1) * (x * (1 - x)⁻¹) by ring, hχm, hχm, hχ_neg1, one_mul, mul_pow]
          obtain ⟨q, hq⟩ := hsum5
          have hpow1 : (χ (1 - x)) ^ (r + s + t) = 1 := by
            rw [hq, pow_mul, hχ5 _ h1x, one_pow]
          have hinv_t : (χ (1 - x)⁻¹) ^ t * (χ (1 - x)) ^ t = 1 := by
            rw [← mul_pow, ← hχm, inv_mul_cancel₀ h1x, hχ1, one_pow]
          have hinv_r : (χ (1 - x)⁻¹) ^ r * (χ (1 - x)) ^ r = 1 := by
            rw [← mul_pow, ← hχm, inv_mul_cancel₀ h1x, hχ1, one_pow]
          have hpow_rs : (χ (1 - x)⁻¹) ^ t = (χ (1 - x)) ^ (r + s) := by
            calc (χ (1 - x)⁻¹) ^ t
                = (χ (1 - x)⁻¹) ^ t * (χ (1 - x)) ^ (r + s + t) := by rw [hpow1, mul_one]
              _ = ((χ (1 - x)⁻¹) ^ t * (χ (1 - x)) ^ t) * (χ (1 - x)) ^ (r + s) := by
                  rw [pow_add]; ring
              _ = (χ (1 - x)) ^ (r + s) := by rw [hinv_t, one_mul]
          rw [hpow_rs, pow_add]
          calc (χ x) ^ r * (χ (1 - x)) ^ s
              = (χ x) ^ r * ((χ (1 - x)⁻¹) ^ r * (χ (1 - x)) ^ r) * (χ (1 - x)) ^ s := by
                rw [hinv_r, mul_one]
            _ = (χ x) ^ r * (χ (1 - x)⁻¹) ^ r * ((χ (1 - x)) ^ r * (χ (1 - x)) ^ s) := by ring)
    -- Galois action on Js: σ(Js 1 1) = Js k k!
    have hσ_J : ∀ (σ : Cyclo5 →+* Cyclo5) (k : ℕ), σ Cyclo5.ζ = Cyclo5.ζ ^ k → Js k k = σ J := by
      intro σ k hσκ
      have hJ_S : J = ∑ x ∈ S, χ x * χ (1 - x) := by
        dsimp only [J]
        have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
        rw [this, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
        simp [hχ0]
      rw [hJ_S, map_sum]; dsimp only [Js]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx0, hx1⟩ := (Finset.mem_filter.mp hx).2
      have hσχ : ∀ y : ZMod p, y ≠ 0 → σ (χ y) = (χ y) ^ k := by
        intro y hy
        have hcard : Nat.card (Subgroup.zpowers g) = Nat.card (ZMod p)ˣ := by
          rw [Nat.card_zpowers, hg, Nat.card_eq_fintype_card, ZMod.card_units]
        have hmem : Units.mk0 y hy ∈ Subgroup.zpowers g := by rw [Subgroup.eq_top_of_card_eq _ hcard]; trivial
        obtain ⟨t, ht⟩ := hmem
        have hpos : (0 : ℤ) ≤ t % (orderOf g : ℤ) := Int.emod_nonneg t (by have := orderOf_pos g; omega)
        have hgm : g ^ (t % (orderOf g : ℤ)).toNat = Units.mk0 y hy := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hpos, zpow_mod_orderOf]; exact ht
        change σ (χ ((Units.mk0 y hy : (ZMod p)ˣ) : ZMod p)) = (χ ((Units.mk0 y hy : (ZMod p)ˣ) : ZMod p)) ^ k
        rw [hχg (Units.mk0 y hy) _ hgm, map_pow, hσκ, ← pow_mul, mul_comm, pow_mul]
      rw [map_mul, hσχ x hx0, hσχ (1 - x) (sub_ne_zero.mpr (Ne.symm hx1))]
    have hJ11 : Js 1 1 = J := by
      dsimp only [Js, J]
      have : S = (Finset.univ.erase (0 : ZMod p)).erase 1 := by ext x; simp [S, and_comm]
      rw [this, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p)),
        ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩)]
      simp [hχ0]
    have hJ22 : Js 2 2 = Cyclo5.σ2 J := hσ_J Cyclo5.σ2 2 Cyclo5.σ2_ζ
    have hJ33 : Js 3 3 = Cyclo5.σ3 J := hσ_J Cyclo5.σ3 3 Cyclo5.σ3_ζ
    have hJ44 : Js 4 4 = Cyclo5.conj J := hσ_J Cyclo5.conj 4 Cyclo5.conj_ζ
    -- 12 non-opposite pairs group into 3 * (J + σ2 J + σ3 J + conj J) = 3 * xJ!
    have hJ13 : Js 1 3 = J := (hJs_orb 1 3 1 (by decide) (by decide) (by decide) (by decide)).trans hJ11
    have hJ31 : Js 3 1 = J := (hJs_sym 3 1).trans hJ13
    have hJ21 : Js 2 1 = Cyclo5.σ2 J := (hJs_orb 2 1 2 (by decide) (by decide) (by decide) (by decide)).trans hJ22
    have hJ12 : Js 1 2 = Cyclo5.σ2 J := (hJs_sym 1 2).trans hJ21
    have hJ42 : Js 4 2 = Cyclo5.conj J := (hJs_orb 4 2 4 (by decide) (by decide) (by decide) (by decide)).trans hJ44
    have hJ24 : Js 2 4 = Cyclo5.conj J := (hJs_sym 2 4).trans hJ42
    have hJ34 : Js 3 4 = Cyclo5.σ3 J := (hJs_orb 3 4 3 (by decide) (by decide) (by decide) (by decide)).trans hJ33
    have hJ43 : Js 4 3 = Cyclo5.σ3 J := (hJs_sym 4 3).trans hJ34
    have hexp : ∑ x ∈ S,
        (1 + χ x + (χ x) ^ 2 + (χ x) ^ 3 + (χ x) ^ 4) *
        (1 + χ (1 - x) + (χ (1 - x)) ^ 2 + (χ (1 - x)) ^ 3 + (χ (1 - x)) ^ 4) =
        ((p : Cyclo5) - 14) + 3 * (J + Cyclo5.σ2 J + Cyclo5.σ3 J + Cyclo5.conj J) := by
      have h0 : ∑ x ∈ S, (1 : Cyclo5) = (p : Cyclo5) - 2 := by
        rw [Finset.sum_const, hS_card, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 2 ≤ p)]; simp
      have hl : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∑ x ∈ S, (χ (1 - x)) ^ r = -1 := fun r h1 h2 => by
        rw [hswap (fun x => (χ x) ^ r)]; exact hpow_sum r h1 h2
      calc _ = (∑ _x ∈ S, (1 : Cyclo5)) +
            (∑ x ∈ S, χ x) + (∑ x ∈ S, (χ x) ^ 2) + (∑ x ∈ S, (χ x) ^ 3) + (∑ x ∈ S, (χ x) ^ 4) +
            (∑ x ∈ S, χ (1 - x)) + (∑ x ∈ S, (χ (1 - x)) ^ 2) + (∑ x ∈ S, (χ (1 - x)) ^ 3) + (∑ x ∈ S, (χ (1 - x)) ^ 4) +
            Js 1 4 + Js 2 3 + Js 3 2 + Js 4 1 +
            Js 1 1 + Js 1 3 + Js 3 1 +
            Js 2 2 + Js 1 2 + Js 2 1 +
            Js 3 3 + Js 3 4 + Js 4 3 +
            Js 4 4 + Js 2 4 + Js 4 2 := by
              dsimp only [Js]; simp only [pow_one, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
        _ = ((p : Cyclo5) - 2) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) + (-1) +
            (-1) + (-1) + (-1) + (-1) +
            J + J + J +
            Cyclo5.σ2 J + Cyclo5.σ2 J + Cyclo5.σ2 J +
            Cyclo5.σ3 J + Cyclo5.σ3 J + Cyclo5.σ3 J +
            Cyclo5.conj J + Cyclo5.conj J + Cyclo5.conj J := by
              rw [h0, show ∑ x ∈ S, χ x = -1 by simpa using hpow_sum 1 (by decide) (by decide), hpow_sum 2 (by decide) (by decide),
                hpow_sum 3 (by decide) (by decide), hpow_sum 4 (by decide) (by decide),
                show ∑ x ∈ S, χ (1 - x) = -1 by simpa using hl 1 (by decide) (by decide), hl 2 (by decide) (by decide),
                hl 3 (by decide) (by decide), hl 4 (by decide) (by decide),
                hJs_opp 1 (by decide) (by decide), hJs_opp 2 (by decide) (by decide),
                hJs_opp 3 (by decide) (by decide), hJs_opp 4 (by decide) (by decide),
                show Js 1 1 = J from hJ11, hJ13, hJ31, hJ22, hJ12, hJ21, hJ33, hJ34, hJ43, hJ44, hJ24, hJ42]
        _ = ((p : Cyclo5) - 14) + 3 * (J + Cyclo5.σ2 J + Cyclo5.σ3 J + Cyclo5.conj J) := by ring
    rw [hexp, Cyclo5.trace_eq] at hsum
    have h14 : (14 : Cyclo5) = ⟨14, 0, 0, 0⟩ := by simpa using Cyclo5.cast_nat 14
    have h3 : (3 : Cyclo5) = ⟨3, 0, 0, 0⟩ := by simpa using Cyclo5.cast_nat 3
    have h0 := congr_arg Cyclo5.c0 hsum
    have h25c' : ((25 * cyc00 p 5 : ℕ) : Cyclo5).c0 = ((p : Cyclo5) - 14 + 3 * (4 * J.c0 - J.c1 - J.c2 - J.c3 : ℤ)).c0 := h0.symm
    rw [Cyclo5.cast_nat, Cyclo5.cast_nat, h14, h3, Cyclo5.cast_int, sub_eq_add_neg] at h25c'
    have h25c'' : (25 * cyc00 p 5 : ℤ) = (p : ℤ) + (-14) + 3 * (4 * J.c0 - J.c1 - J.c2 - J.c3) := by
      simpa [Cyclo5.add_c0, Cyclo5.neg_c0, Cyclo5.mul_c0] using h25c'
    dsimp only [xJ]; linarith
  -- Note: Odd (cyc00 p 5) ↔ (2 : ℤ) ∣ xJ!
  have hcyc_iff_even : Odd (cyc00 p 5) ↔ (2 : ℤ) ∣ xJ := by
    constructor
    · rintro ⟨t, ht⟩; omega
    · rintro ⟨k, hk⟩; exact ⟨((cyc00 p 5 : ℤ) / 2).toNat, by omega⟩
  rw [hcyc_iff_even]
  constructor
  · intro hx_even
    obtain ⟨w, hw⟩ := h5_uvw.1
    obtain ⟨u, hu⟩ := h5_uvw.2.1
    obtain ⟨v, hv⟩ := h5_uvw.2.2
    refine ⟨xJ, u, v, w, ?_, ?_, hJ_prim.1, hx_even⟩
    · have hid : 16 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) -
          8 * ((b1 * b2 + b2 * b3 + b3 * b4) + (b1 * b3 + b2 * b4 + b1 * b4)) =
          xJ ^ 2 + 2 * (b1 + 2 * b2 - 2 * b3 - b4) ^ 2 +
          2 * (2 * b1 - b2 + b3 - 2 * b4) ^ 2 +
          5 * (b1 - b2 - b3 + b4) ^ 2 := by
        dsimp only [xJ, b1, b2, b3, b4]; ring
      rw [hw, hu, hv, ← hs_rel.1] at hid
      have hid' : 16 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 - (b1 * b2 + b2 * b3 + b3 * b4)) =
          xJ ^ 2 + 50 * u ^ 2 + 50 * v ^ 2 + 125 * w ^ 2 := by
        rw [show 16 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 - (b1 * b2 + b2 * b3 + b3 * b4)) =
          16 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) - 8 * ((b1 * b2 + b2 * b3 + b3 * b4) + (b1 * b2 + b2 * b3 + b3 * b4)) by ring, hid]
        ring
      rw [hs_rel.2] at hid'; exact hid'
    · have hid : 20 * ((b1 * b2 + b2 * b3 + b3 * b4) - (b1 * b3 + b2 * b4 + b1 * b4)) =
          5 * (xJ * (b1 - b2 - b3 + b4)) -
          ((2 * b1 - b2 + b3 - 2 * b4) ^ 2 -
           4 * (b1 + 2 * b2 - 2 * b3 - b4) * (2 * b1 - b2 + b3 - 2 * b4) -
           (b1 + 2 * b2 - 2 * b3 - b4) ^ 2) := by
        dsimp only [xJ, b1, b2, b3, b4]; ring
      rw [hs_rel.1, sub_self, mul_zero, hw, hu, hv] at hid
      have hid' : 25 * (xJ * w) = 25 * (v ^ 2 - 4 * u * v - u ^ 2) := by
        have h0 : 0 = 25 * (xJ * w) - 25 * (v ^ 2 - 4 * u * v - u ^ 2) := by rw [hid]; ring
        exact eq_of_sub_eq_zero h0.symm
      exact mul_left_cancel₀ (by decide : (25 : ℤ) ≠ 0) hid'
  · rintro ⟨x, u, v, w, h16p, hxw, hx5, hx2⟩
    -- Inverse: construct α with 4*a1 = -x+5w+2u+4v, 4*a2 = -x-5w+4u-2v, 4*a3 = -x-5w-4u+2v, 4*a4 = -x+5w-2u-4v
    have h4_div : (4 : ℤ) ∣ (-x + 5 * w + 2 * u + 4 * v) ∧
        (4 : ℤ) ∣ (-x - 5 * w + 4 * u - 2 * v) ∧
        (4 : ℤ) ∣ (-x - 5 * w - 4 * u + 2 * v) ∧
        (4 : ℤ) ∣ (-x + 5 * w - 2 * u - 4 * v) := by
      obtain ⟨x0, hx0⟩ := hx2
      have hsq_mod4 : ∀ z : ℤ, z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := fun z => by
        obtain ⟨q, hq⟩ : ∃ q : ℤ, z = 2 * q ∨ z = 2 * q + 1 := ⟨z / 2, by omega⟩
        rcases hq with h | h <;> rw [h] <;> ring_nf <;> omega
      have hsq_odd8 : ∀ z : ℤ, z % 2 = 1 → z ^ 2 % 8 = 1 := fun z hz => by
        obtain ⟨q, hq⟩ : ∃ q : ℤ, z = 4 * q + 1 ∨ z = 4 * q + 3 := ⟨z / 4, by omega⟩
        rcases hq with h | h <;> rw [h] <;> ring_nf <;> omega
      clear hJ_mul_conj hJ_prim h5_uvw h25c hcyc_iff_even hs_rel hsum0 hχ_neg1 hχ_eq1 hχg hχ5 hχm hχ1 hχ0 hx5 hxw
      have hw_even : (2 : ℤ) ∣ w := by
        have h2d : (2 : ℤ) ∣ w ^ 2 :=
          ⟨8 * (p : ℤ) - 2 * x0 ^ 2 - 25 * u ^ 2 - 25 * v ^ 2 - 62 * w ^ 2, by rw [hx0] at h16p; linarith⟩
        obtain ⟨k, hk⟩ := h2d
        rcases Int.even_or_odd w with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact ⟨q, by linarith⟩
        · exfalso; rw [hq] at hk
          have hsq : (2 * q + 1) ^ 2 = 2 * (2 * q ^ 2 + 2 * q) + 1 := by ring
          rw [hsq] at hk; omega
      obtain ⟨w0, hw0⟩ := hw_even
      have h16' : 16 * (p : ℤ) = 4 * x0 ^ 2 + 50 * u ^ 2 + 50 * v ^ 2 + 500 * w0 ^ 2 := by
        rw [hx0, hw0] at h16p; linarith
      have huv_even : (2 : ℤ) ∣ u ∧ (2 : ℤ) ∣ v := by
        have h2d : (2 : ℤ) ∣ u ^ 2 + v ^ 2 :=
          ⟨4 * (p : ℤ) - x0 ^ 2 - 12 * u ^ 2 - 12 * v ^ 2 - 125 * w0 ^ 2, by linarith [h16']⟩
        rcases Int.even_or_odd u with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
        rcases Int.even_or_odd v with ⟨b, hb⟩ | ⟨b, hb⟩
        · exact ⟨⟨a, by linarith⟩, ⟨b, by linarith⟩⟩
        · exfalso; obtain ⟨k, hk⟩ := h2d; rw [ha, hb] at hk
          have hsq : (a + a) ^ 2 + (2 * b + 1) ^ 2 = 2 * (2 * a ^ 2 + 2 * b ^ 2 + 2 * b) + 1 := by ring
          rw [hsq] at hk; omega
        · exfalso; obtain ⟨k, hk⟩ := h2d; rw [ha, hb] at hk
          have hsq : (2 * a + 1) ^ 2 + (b + b) ^ 2 = 2 * (2 * a ^ 2 + 2 * a + 2 * b ^ 2) + 1 := by ring
          rw [hsq] at hk; omega
        · exfalso
          have hu_sq : u ^ 2 = 8 * (a * (a + 1) / 2) + 1 := by
            have hev : (2 : ℤ) ∣ a * (a + 1) := by
              rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
              · exact ⟨m * (2 * m + 1), by ring⟩
              · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
            obtain ⟨t, ht⟩ := hev
            have hdiv : a * (a + 1) / 2 = t := by rw [ht]; exact Int.mul_ediv_cancel_left t (by decide)
            rw [hdiv, ha]; linear_combination 4 * ht
          have hv_sq : v ^ 2 = 8 * (b * (b + 1) / 2) + 1 := by
            have hev : (2 : ℤ) ∣ b * (b + 1) := by
              rcases Int.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
              · exact ⟨m * (2 * m + 1), by ring⟩
              · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
            obtain ⟨t, ht⟩ := hev
            have hdiv : b * (b + 1) / 2 = t := by rw [ht]; exact Int.mul_ediv_cancel_left t (by decide)
            rw [hdiv, hb]; linear_combination 4 * ht
          have hd4 : (4 : ℤ) ∣ x0 ^ 2 + w0 ^ 2 + 25 := by
            refine ⟨(p : ℤ) - 25 * (a * (a + 1) / 2) - 25 * (b * (b + 1) / 2) - 31 * w0 ^ 2, ?_⟩
            rw [hu_sq, hv_sq] at h16'; linarith
          obtain ⟨q, hq⟩ := hd4
          have hx4 := hsq_mod4 x0
          have hw4 := hsq_mod4 w0
          omega
      obtain ⟨u0, hu0⟩ := huv_even.1
      obtain ⟨v0, hv0⟩ := huv_even.2
      have h4p : 4 * (p : ℤ) = x0 ^ 2 + 50 * u0 ^ 2 + 50 * v0 ^ 2 + 125 * w0 ^ 2 := by
        rw [hu0, hv0] at h16'; linarith
      have hxw_par : (x0 + w0) % 2 = 0 := by
        have h2d : (2 : ℤ) ∣ x0 ^ 2 + w0 ^ 2 :=
          ⟨2 * (p : ℤ) - 25 * u0 ^ 2 - 25 * v0 ^ 2 - 62 * w0 ^ 2, by linarith [h4p]⟩
        obtain ⟨q, hq⟩ := h2d
        rcases Int.even_or_odd x0 with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases Int.even_or_odd w0 with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · omega
        · exfalso; have := congr_arg (· % 2) hq; ring_nf at this; omega
        · exfalso; have := congr_arg (· % 2) hq; ring_nf at this; omega
        · omega
      clear h16p h16' h4p
      rw [hx0, hw0, hu0, hv0]
      exact ⟨⟨(-x0 + 5 * w0) / 2 + u0 + 2 * v0, by omega⟩,
        ⟨(-x0 - 5 * w0) / 2 + 2 * u0 - v0, by omega⟩,
        ⟨(-x0 - 5 * w0) / 2 - 2 * u0 + v0, by omega⟩,
        ⟨(-x0 + 5 * w0) / 2 - u0 - 2 * v0, by omega⟩⟩
    obtain ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩, ⟨a4, ha4⟩⟩ := h4_div
    let α : Cyclo5 := ⟨-a4, a1 - a4, a2 - a4, a3 - a4⟩
    have hα_mul_conj : α * Cyclo5.conj α = (p : Cyclo5) := by
      have hs12 : a1 * a2 + a2 * a3 + a3 * a4 = a1 * a3 + a2 * a4 + a1 * a4 := by
        have h1 : 16 * (a1 * a2 + a2 * a3 + a3 * a4 - (a1 * a3 + a2 * a4 + a1 * a4)) =
            20 * (x * w - (v ^ 2 - 4 * u * v - u ^ 2)) := by
          have e1 : 4 * a1 = -x + 5 * w + 2 * u + 4 * v := ha1.symm
          have e2 : 4 * a2 = -x - 5 * w + 4 * u - 2 * v := ha2.symm
          have e3 : 4 * a3 = -x - 5 * w - 4 * u + 2 * v := ha3.symm
          have e4 : 4 * a4 = -x + 5 * w - 2 * u - 4 * v := ha4.symm
          calc 16 * (a1 * a2 + a2 * a3 + a3 * a4 - (a1 * a3 + a2 * a4 + a1 * a4))
              = (4 * a1) * (4 * a2) + (4 * a2) * (4 * a3) + (4 * a3) * (4 * a4) -
                ((4 * a1) * (4 * a3) + (4 * a2) * (4 * a4) + (4 * a1) * (4 * a4)) := by ring
            _ = 20 * (x * w - (v ^ 2 - 4 * u * v - u ^ 2)) := by rw [e1, e2, e3, e4]; ring
        linarith
      have hs01 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 - (a1 * a2 + a2 * a3 + a3 * a4) = (p : ℤ) := by
        have h1 : 16 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) -
            8 * ((a1 * a2 + a2 * a3 + a3 * a4) + (a1 * a3 + a2 * a4 + a1 * a4)) =
            x ^ 2 + 50 * u ^ 2 + 50 * v ^ 2 + 125 * w ^ 2 := by
          have e1 : 4 * a1 = -x + 5 * w + 2 * u + 4 * v := ha1.symm
          have e2 : 4 * a2 = -x - 5 * w + 4 * u - 2 * v := ha2.symm
          have e3 : 4 * a3 = -x - 5 * w - 4 * u + 2 * v := ha3.symm
          have e4 : 4 * a4 = -x + 5 * w - 2 * u - 4 * v := ha4.symm
          have h2 : 2 * (16 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) -
              8 * ((a1 * a2 + a2 * a3 + a3 * a4) + (a1 * a3 + a2 * a4 + a1 * a4))) =
              2 * (x ^ 2 + 50 * u ^ 2 + 50 * v ^ 2 + 125 * w ^ 2) := by
            calc _ = 2 * ((4 * a1) ^ 2 + (4 * a2) ^ 2 + (4 * a3) ^ 2 + (4 * a4) ^ 2) -
                  ((4 * a1) * (4 * a2) + (4 * a2) * (4 * a3) + (4 * a3) * (4 * a4) +
                   ((4 * a1) * (4 * a3) + (4 * a2) * (4 * a4) + (4 * a1) * (4 * a4))) := by ring
              _ = 2 * (x ^ 2 + 50 * u ^ 2 + 50 * v ^ 2 + 125 * w ^ 2) := by rw [e1, e2, e3, e4]; ring
          exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2
        rw [← hs12] at h1; linarith
      rw [Cyclo5.cast_nat]
      apply Cyclo5.eq_of_coords <;> simp [α, Cyclo5.mul_c0, Cyclo5.mul_c1, Cyclo5.mul_c2, Cyclo5.mul_c3,
        Cyclo5.conj, Cyclo5.conjFun] <;> linarith
    have hα_x : 4 * α.c0 - α.c1 - α.c2 - α.c3 = x := by
      have : 4 * (4 * α.c0 - α.c1 - α.c2 - α.c3) = 4 * x := by
        dsimp only [α]; linarith
      linarith
    have hα0 : (4 * α.c0 - α.c1 - α.c2 - α.c3) % 5 = 1 := by rw [hα_x]; exact hx5
    have hα1 : (α.c1 + 2 * α.c2 + 3 * α.c3) % 5 = 0 := by
      have : 4 * (α.c1 + 2 * α.c2 + 3 * α.c3) = -10 * x - 10 * u - 10 * v - 40 * a4 := by
        dsimp only [α]; linarith
      omega
    have huniq := Cyclo5.primary_mul_conj_eq_p_unique_x hp hp5 hα_mul_conj hJ_mul_conj
      hα0 hJ_prim.1 hα1 hJ_prim.2
    rw [hα_x] at huniq
    change (2 : ℤ) ∣ 4 * J.c0 - J.c1 - J.c2 - J.c3; rwa [← huniq]

end OMA.P_mo_362193_c2

theorem OMA.solution : type_of% @OMA.S_mo_362193_c2.main :=
  ⟨OMA.P_mo_362193_c2.cubic_criterion,
   OMA.P_mo_362193_c2.quartic_criterion,
   OMA.P_mo_362193_c2.quintic_criterion⟩
