import OMAReductions.R_wp_weight_monodromy_conjecture_R1_H2_R1
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-
Reduction wp-weight-monodromy-conjecture.R1.H2.R1.H1.R1 of Deligne's Weight-Monodromy
Conjecture in mixed characteristic (CharZero K) for low cohomological degrees (i <= 2).

Author: Xavier Butler (with AI research assistance).

Unconditional theorems proved here (Deligne, La conjecture de Weil II, Prop. 1.6.1):
1. Deligne's Monodromy Filtration Existence and Uniqueness Theorem:
   For every nilpotent endomorphism N of a module V over a commutative ring R (in particular
   Coordinates l d = Fin d -> Q_l), there exists a unique filtration M : Z -> Submodule R V
   satisfying IsMonodromyFiltration N M. Proved by strong induction on the nilpotency index r
   via the exact subquotient W = ker(N^(r-1)) / range(N^(r-1)).
2. Automatic Galois Scalar-Normalizer Equivariance:
   Any linear automorphism A of Coordinates l d conjugating N to a nonzero scalar multiple
   c * N automatically preserves every step M j of the unique monodromy filtration of N
   (recovering Galois invariance of the monodromy filtration under cyclotomic scaling).
3. Exact Unramified and 1-Dimensional Purity Collapse:
   - Whenever every unipotent inertia element acts trivially (N = 0), HasPureMonodromy D l i d rho
     holds unconditionally as soon as every geometric Frobenius eigenvalue is a Weil q-number
     of weight i (eliminating sigma, IsMonodromyFiltration, M, Grade, and IsPureOnGrade).
   - For d = 1, every nilpotent endomorphism of Coordinates l 1 vanishes identically, so
     1-dimensional purity follows directly from the Frobenius Weil-number condition.
4. Canonical 3-way degree decomposition of i <= 2 in mixed characteristic:
   - H1: degree i = 0 (zero-th l-adic cohomology), with Deligne existence/uniqueness,
     scalar-normalizer equivariance, and 1-dimensional purity supplied.
   - H2: degree i = 1 (Grothendieck SGA 7 I, curves and abelian varieties).
   - H3: degree i = 2 (Rapoport-Zink 1982 / Saito 2003, algebraic surfaces).
-/

namespace OMA.R_wp_weight_monodromy_conjecture_R1_H2_R1_H1_R1

open AlgebraicGeometry OMA.S_wp_weight_monodromy_conjecture

/- Section 1: Abstract Monodromy Filtration (Deligne, Weil II, Prop. 1.6.1) -/

private def IsMonFil {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (N : Module.End R V) (M : ℤ → Submodule R V) : Prop :=
  Monotone M ∧ (∃ lo hi : ℤ, M lo = ⊥ ∧ M hi = ⊤) ∧
  (∀ j x, x ∈ M j → N x ∈ M (j - 2)) ∧
  ∀ k : ℕ,
    (∀ x ∈ M (k : ℤ), (N ^ k) x ∈ M (-(k : ℤ))) ∧
    (∀ x ∈ M (k : ℤ), (N ^ k) x ∈ M (-(k : ℤ) - 1) ↔ x ∈ M ((k : ℤ) - 1)) ∧
    (∀ y ∈ M (-(k : ℤ)), ∃ x ∈ M (k : ℤ), y - (N ^ k) x ∈ M (-(k : ℤ) - 1))

private lemma pow_eq_zero_of_le {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {N : Module.End R V} {r k : ℕ} (hr : N ^ r = 0) (hrk : r ≤ k) : N ^ k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
  rw [pow_add, hr, zero_mul]

private lemma isMonFil_eq_top_of_ge {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {N : Module.End R V} {M : ℤ → Submodule R V} (hM : IsMonFil N M)
    {r : ℕ} (hr1 : 1 ≤ r) (hr : N ^ r = 0) {j : ℤ} (hj : (r : ℤ) - 1 ≤ j) : M j = ⊤ := by
  have hstep : ∀ k : ℕ, r ≤ k → M (k : ℤ) = M ((k : ℤ) - 1) := by
    intro k hk
    apply le_antisymm
    · intro x hx
      have h0 : (N ^ k) x = 0 := by rw [pow_eq_zero_of_le hr hk]; rfl
      have hmem : (N ^ k) x ∈ M (-(k : ℤ) - 1) := by rw [h0]; exact Submodule.zero_mem _
      exact ((hM.2.2.2 k).2.1 x hx).mp hmem
    · exact hM.1 (by omega)
  have hconst : ∀ n : ℕ, M (((r - 1 : ℕ) : ℤ) + n) = M ((r : ℤ) - 1) := by
    intro n
    induction n with
    | zero =>
      have hcast : ((r - 1 : ℕ) : ℤ) + (0 : ℕ) = (r : ℤ) - 1 := by omega
      rw [hcast]
    | succ n ih =>
      have hk : r ≤ (r - 1) + (n + 1) := by omega
      have h1 : (((r - 1 : ℕ) : ℤ) + (n + 1 : ℕ)) = (((r - 1) + (n + 1) : ℕ) : ℤ) := by omega
      have h2 : ((((r - 1) + (n + 1) : ℕ) : ℤ) - 1) = (((r - 1 : ℕ) : ℤ) + (n : ℕ)) := by omega
      rw [h1, hstep ((r - 1) + (n + 1)) hk, h2, ih]
  obtain ⟨_, hi, _, hhi⟩ := hM.2.1
  let n : ℕ := Int.toNat (hi - ((r - 1 : ℕ) : ℤ))
  have hle : hi ≤ ((r - 1 : ℕ) : ℤ) + (n : ℕ) := by
    dsimp only [n]
    omega
  have htop : M ((r : ℤ) - 1) = ⊤ := by
    rw [eq_top_iff, ← hhi, ← hconst n]
    exact hM.1 hle
  rw [eq_top_iff, ← htop]
  exact hM.1 hj

private lemma isMonFil_eq_bot_of_le {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {N : Module.End R V} {M : ℤ → Submodule R V} (hM : IsMonFil N M)
    {r : ℕ} (hr : N ^ r = 0) {j : ℤ} (hj : j ≤ -(r : ℤ)) : M j = ⊥ := by
  have hstep : ∀ k : ℕ, r ≤ k → M (-(k : ℤ)) = M (-(k : ℤ) - 1) := by
    intro k hk
    apply le_antisymm
    · intro y hy
      obtain ⟨x, _, hxy⟩ := (hM.2.2.2 k).2.2 y hy
      have h0 : (N ^ k) x = 0 := by rw [pow_eq_zero_of_le hr hk]; rfl
      simpa [h0] using hxy
    · exact hM.1 (by omega)
  have hconst : ∀ n : ℕ, M (-(r : ℤ) - n) = M (-(r : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hk : r ≤ r + n := by omega
      have h1 : -(r : ℤ) - ((n + 1 : ℕ) : ℤ) = -((r + n : ℕ) : ℤ) - 1 := by omega
      have h2 : -((r + n : ℕ) : ℤ) = -(r : ℤ) - (n : ℕ) := by omega
      rw [h1, ← hstep (r + n) hk, h2, ih]
  obtain ⟨lo, _, hlo, _⟩ := hM.2.1
  let n : ℕ := Int.toNat (-(r : ℤ) - lo)
  have hle : -(r : ℤ) - (n : ℕ) ≤ lo := by
    dsimp only [n]
    omega
  have hbot : M (-(r : ℤ)) = ⊥ := by
    rw [eq_bot_iff, ← hlo, ← hconst n]
    exact hM.1 hle
  rw [eq_bot_iff, ← hbot]
  exact hM.1 hj

private lemma isMonFil_top_ker {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {N : Module.End R V} {M : ℤ → Submodule R V} (hM : IsMonFil N M)
    {m : ℕ} (hm : 1 ≤ m) (hr : N ^ (m + 1) = 0) :
    M ((m : ℤ) - 1) = LinearMap.ker (N ^ m) := by
  have htop : M (m : ℤ) = ⊤ :=
    isMonFil_eq_top_of_ge hM (by omega) hr (by omega)
  have hbot : M (-(m : ℤ) - 1) = ⊥ :=
    isMonFil_eq_bot_of_le hM hr (by omega)
  ext x
  have hxm : x ∈ M (m : ℤ) := by rw [htop]; trivial
  rw [← (hM.2.2.2 m).2.1 x hxm, hbot, Submodule.mem_bot, LinearMap.mem_ker]

private lemma isMonFil_bot_range {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {N : Module.End R V} {M : ℤ → Submodule R V} (hM : IsMonFil N M)
    {m : ℕ} (hm : 1 ≤ m) (hr : N ^ (m + 1) = 0) :
    M (-(m : ℤ)) = LinearMap.range (N ^ m) := by
  have htop : M (m : ℤ) = ⊤ :=
    isMonFil_eq_top_of_ge hM (by omega) hr (by omega)
  have hbot : M (-(m : ℤ) - 1) = ⊥ :=
    isMonFil_eq_bot_of_le hM hr (by omega)
  ext y
  constructor
  · intro hy
    obtain ⟨x, _, hxy⟩ := (hM.2.2.2 m).2.2 y hy
    rw [hbot, Submodule.mem_bot, sub_eq_zero] at hxy
    exact ⟨x, hxy.symm⟩
  · rintro ⟨x, rfl⟩
    have hxm : x ∈ M (m : ℤ) := by rw [htop]; trivial
    exact (hM.2.2.2 m).1 x hxm

private lemma isMonFil_zero_trivial {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] :
    IsMonFil (0 : Module.End R V) (fun j : ℤ => if 0 ≤ j then ⊤ else ⊥) := by
  refine ⟨?_, ⟨-1, 0, by simp, by simp⟩, ?_, ?_⟩
  · intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := le_trans ha hab
      simp [ha, hb]
    · simp [ha]
  · intro j x _
    exact Submodule.zero_mem _
  · intro k
    cases k with
    | zero =>
      refine ⟨fun x hx => hx, fun x _ => Iff.rfl, fun y hy => ⟨y, hy, by simp⟩⟩
    | succ k =>
      have hk1 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) - 1 := by omega
      have hkn : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
      have hkn1 : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) - 1 := by omega
      have hpow : (0 : Module.End R V) ^ (k + 1) = 0 := zero_pow (Nat.succ_ne_zero k)
      refine ⟨fun x _ => by rw [hpow]; exact Submodule.zero_mem _, ?_, ?_⟩
      · intro x _
        rw [hpow]
        simp only [hk1, hkn1, ↓reduceIte, Submodule.mem_top, Submodule.mem_bot, LinearMap.zero_apply]
      · intro y hy
        simp only [hkn, ↓reduceIte, Submodule.mem_bot] at hy
        subst hy
        refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [hpow]; simp

private lemma range_le_ker_of_pow_succ_eq_zero {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {N : Module.End R V} {m : ℕ} (hm : 1 ≤ m) (hr : N ^ (m + 1) = 0) :
    LinearMap.range (N ^ m) ≤ LinearMap.ker (N ^ m) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add]
  have hle : m + 1 ≤ m + m := by omega
  rw [pow_eq_zero_of_le hr hle]
  rfl

private def restrKer {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (N : Module.End R V) (m : ℕ) (hr : N ^ (m + 1) = 0) :
    Module.End R (LinearMap.ker (N ^ m)) :=
  LinearMap.restrict N (fun x _ => by
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, hr]
    rfl)

private lemma restrKer_pow_val {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (N : Module.End R V) (m : ℕ) (hr : N ^ (m + 1) = 0)
    (k : ℕ) (x : LinearMap.ker (N ^ m)) :
    ((restrKer N m hr ^ k) x).1 = (N ^ k) x.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    change N (((restrKer N m hr ^ k) x).1) = N ((N ^ k) x.1)
    rw [ih]

private def quotEnd {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (N : Module.End R V) (m : ℕ) (hr : N ^ (m + 1) = 0) :
    Module.End R (LinearMap.ker (N ^ m) ⧸
      (LinearMap.range (N ^ m)).comap (LinearMap.ker (N ^ m)).subtype) :=
  Submodule.mapQ
    ((LinearMap.range (N ^ m)).comap (LinearMap.ker (N ^ m)).subtype)
    ((LinearMap.range (N ^ m)).comap (LinearMap.ker (N ^ m)).subtype)
    (restrKer N m hr)
    (by
      intro x hx
      rw [Submodule.mem_comap, Submodule.coe_subtype] at hx
      rw [Submodule.mem_comap]
      rcases hx with ⟨u, hu⟩
      change N x.1 ∈ LinearMap.range (N ^ m)
      rw [← hu, ← Module.End.mul_apply, ← pow_succ', hr]
      exact Submodule.zero_mem _)

private lemma quotEnd_pow_mkQ {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (N : Module.End R V) (m : ℕ) (hr : N ^ (m + 1) = 0)
    (k : ℕ) (x : LinearMap.ker (N ^ m)) :
    (quotEnd N m hr ^ k)
      (Submodule.mkQ ((LinearMap.range (N ^ m)).comap (LinearMap.ker (N ^ m)).subtype) x) =
    Submodule.mkQ ((LinearMap.range (N ^ m)).comap (LinearMap.ker (N ^ m)).subtype)
      ((restrKer N m hr ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

private lemma quotEnd_pow_eq_zero {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (N : Module.End R V) (m : ℕ) (hr : N ^ (m + 1) = 0) :
    quotEnd N m hr ^ m = 0 := by
  apply LinearMap.ext
  intro w
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ w
  rw [quotEnd_pow_mkQ, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype, restrKer_pow_val]
  have hx : (N ^ m) x.1 = 0 := x.2
  rw [hx]
  exact Submodule.zero_mem _

private lemma isMonFil_exists_of_pow {R : Type} [CommRing R] :
    ∀ (r : ℕ) {V : Type} [AddCommGroup V] [Module R V] (N : Module.End R V),
      1 ≤ r → N ^ r = 0 → ∃ M : ℤ → Submodule R V, IsMonFil N M := by
  intro r
  induction r with
  | zero => intro _ _ _ _ h; omega
  | succ m ih =>
    intro V _ _ N _ hr
    cases m with
    | zero =>
      have hN0 : N = 0 := by simpa using hr
      subst hN0
      exact ⟨_, isMonFil_zero_trivial⟩
    | succ m' =>
      set m := m' + 1
      have hm1 : 1 ≤ m := Nat.succ_pos m'
      let K1 := LinearMap.ker (N ^ m)
      let I1 := LinearMap.range (N ^ m)
      let I1' : Submodule R K1 := I1.comap K1.subtype
      let W := K1 ⧸ I1'
      let NW : Module.End R W := quotEnd N m hr
      have hIK : I1 ≤ K1 := range_le_ker_of_pow_succ_eq_zero hm1 hr
      have hNW : NW ^ m = 0 := quotEnd_pow_eq_zero N m hr
      obtain ⟨MW, hMW⟩ := ih NW hm1 hNW
      have hMW_top : ∀ j : ℤ, (m : ℤ) - 1 ≤ j → MW j = ⊤ := fun j hj =>
        isMonFil_eq_top_of_ge hMW hm1 hNW hj
      have hMW_bot : ∀ j : ℤ, j ≤ -(m : ℤ) → MW j = ⊥ := fun j hj =>
        isMonFil_eq_bot_of_le hMW hNW hj
      let M : ℤ → Submodule R V := fun j =>
        if (m : ℤ) ≤ j then ⊤
        else if j < -(m : ℤ) then ⊥
        else Submodule.map K1.subtype ((MW j).comap I1'.mkQ)
      have hM_mid_iff : ∀ (j : ℤ), -(m : ℤ) ≤ j → j < (m : ℤ) →
          ∀ x : V, x ∈ M j ↔ ∃ hx : x ∈ K1, I1'.mkQ ⟨x, hx⟩ ∈ MW j := by
        intro j hlo hhi x
        have h1 : ¬ ((m : ℤ) ≤ j) := not_le.mpr hhi
        have h2 : ¬ (j < -(m : ℤ)) := not_lt.mpr hlo
        simp only [M, h1, h2, ↓reduceIte, Submodule.mem_map, Submodule.mem_comap,
          Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨y, hy⟩, hmy, rfl⟩; exact ⟨hy, hmy⟩
        · rintro ⟨hx, hmx⟩; exact ⟨⟨x, hx⟩, hmx, rfl⟩
      have hM_m1 : M ((m : ℤ) - 1) = K1 := by
        ext x
        rw [hM_mid_iff ((m : ℤ) - 1) (by omega) (by omega) x, hMW_top ((m : ℤ) - 1) le_rfl]
        simp
      have hM_nm : M (-(m : ℤ)) = I1 := by
        ext x
        rw [hM_mid_iff (-(m : ℤ)) le_rfl (by omega) x, hMW_bot (-(m : ℤ)) le_rfl]
        simp only [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          I1', Submodule.mem_comap, Submodule.coe_subtype]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hIK h, h⟩⟩
      have hM_top : ∀ j : ℤ, (m : ℤ) ≤ j → M j = ⊤ := fun j hj => by simp [M, hj]
      have hM_bot : ∀ j : ℤ, j < -(m : ℤ) → M j = ⊥ := fun j hj => by
        have h1 : ¬ ((m : ℤ) ≤ j) := by omega
        simp [M, h1, hj]
      refine ⟨M, ?_, ⟨-(m : ℤ) - 1, (m : ℤ), hM_bot _ (by omega), hM_top _ le_rfl⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hb1 : (m : ℤ) ≤ b
        · rw [hM_top b hb1]; exact le_top
        · by_cases ha2 : a < -(m : ℤ)
          · rw [hM_bot a ha2]; exact bot_le
          · intro x hx
            have ha1 : a < (m : ℤ) := by omega
            have ha_lo : -(m : ℤ) ≤ a := not_lt.mp ha2
            have hb_hi : b < (m : ℤ) := not_le.mp hb1
            have hb_lo : -(m : ℤ) ≤ b := le_trans ha_lo hab
            rw [hM_mid_iff a ha_lo ha1] at hx
            rw [hM_mid_iff b hb_lo hb_hi]
            exact ⟨hx.1, hMW.1 hab hx.2⟩
      · intro j x hx
        by_cases hj1 : (m : ℤ) + 2 ≤ j
        · rw [hM_top (j - 2) (by omega)]; trivial
        · by_cases hj2 : j = (m : ℤ) + 1
          · subst hj2
            have heq : (m : ℤ) + 1 - 2 = (m : ℤ) - 1 := by omega
            rw [heq, hM_m1, LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, hr]; rfl
          · by_cases hj3 : j = (m : ℤ)
            · subst hj3
              have hNxK : N x ∈ K1 := by
                rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, hr]; rfl
              by_cases hm_eq : m = 1
              · have heq : (m : ℤ) - 2 = -(m : ℤ) := by omega
                rw [heq, hM_nm]
                change N x ∈ LinearMap.range (N ^ m)
                rw [hm_eq, pow_one]
                exact ⟨x, rfl⟩
              · have hm2 : 2 ≤ m := by omega
                rw [hM_mid_iff ((m : ℤ) - 2) (by omega) (by omega)]
                refine ⟨hNxK, ?_⟩
                let w : W := I1'.mkQ ⟨N x, hNxK⟩
                have hw_mem : w ∈ MW ((m - 1 : ℕ) : ℤ) := by
                  rw [hMW_top ((m - 1 : ℕ) : ℤ) (by omega)]; trivial
                have hpow_w : (NW ^ (m - 1)) w = 0 := by
                  dsimp only [w, NW]
                  rw [quotEnd_pow_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
                    Submodule.mem_comap, Submodule.coe_subtype, restrKer_pow_val]
                  change (N ^ (m - 1)) (N x) ∈ I1
                  rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel hm1]
                  exact ⟨x, rfl⟩
                have hmem_bot : (NW ^ (m - 1)) w ∈ MW (-((m - 1 : ℕ) : ℤ) - 1) := by
                  rw [hpow_w]; exact Submodule.zero_mem _
                have hres := ((hMW.2.2.2 (m - 1)).2.1 w hw_mem).mp hmem_bot
                have hidx : ((m - 1 : ℕ) : ℤ) - 1 = (m : ℤ) - 2 := by omega
                rwa [hidx] at hres
            · by_cases hj4 : -(m : ℤ) + 2 ≤ j
              · rw [hM_mid_iff j (by omega) (by omega)] at hx
                obtain ⟨hxK, hxw⟩ := hx
                have hNxK : N x ∈ K1 := by
                  rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ, hr]; rfl
                rw [hM_mid_iff (j - 2) (by omega) (by omega)]
                refine ⟨hNxK, ?_⟩
                exact hMW.2.2.1 j (I1'.mkQ ⟨x, hxK⟩) hxw
              · by_cases hj5 : j = -(m : ℤ) + 1
                · subst hj5
                  rw [hM_bot (-(m : ℤ) + 1 - 2) (by omega), Submodule.mem_bot]
                  rw [hM_mid_iff (-(m : ℤ) + 1) (by omega) (by omega)] at hx
                  obtain ⟨hxK, hxw⟩ := hx
                  by_cases hm_eq : m = 1
                  · have hx0 : (N ^ 1) x = 0 := hm_eq ▸ hxK
                    simpa using hx0
                  · have hidx : -(m : ℤ) + 1 = -((m - 1 : ℕ) : ℤ) := by omega
                    rw [hidx] at hxw
                    obtain ⟨u, _, hwu⟩ := (hMW.2.2.2 (m - 1)).2.2 (I1'.mkQ ⟨x, hxK⟩) hxw
                    rw [hMW_bot (-((m - 1 : ℕ) : ℤ) - 1) (by omega), Submodule.mem_bot,
                      sub_eq_zero] at hwu
                    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I1' u
                    dsimp only [NW] at hwu
                    rw [quotEnd_pow_mkQ] at hwu
                    have hsub : ⟨x, hxK⟩ - (restrKer N m hr ^ (m - 1)) y ∈ I1' := by
                      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hwu,
                        sub_self]
                    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
                      restrKer_pow_val] at hsub
                    rcases hsub with ⟨z, hz⟩
                    have hNsub : N (x - (N ^ (m - 1)) y.1) = 0 := by
                      rw [← hz, ← Module.End.mul_apply, ← pow_succ', hr]; rfl
                    rw [map_sub, ← Module.End.mul_apply, ← pow_succ', Nat.sub_add_cancel hm1] at hNsub
                    have hy0 : (N ^ m) y.1 = 0 := y.2
                    rw [hy0, sub_zero] at hNsub
                    exact hNsub
                · by_cases hj6 : j = -(m : ℤ)
                  · subst hj6
                    rw [hM_bot (-(m : ℤ) - 2) (by omega), Submodule.mem_bot]
                    rw [hM_nm] at hx
                    rcases hx with ⟨z, rfl⟩
                    rw [← Module.End.mul_apply, ← pow_succ', hr]; rfl
                  · rw [hM_bot j (by omega), Submodule.mem_bot] at hx
                    subst hx; rw [map_zero]; exact Submodule.zero_mem _
      · intro k
        by_cases hk1 : m + 1 ≤ k
        · have hpow : N ^ k = 0 := pow_eq_zero_of_le hr hk1
          refine ⟨fun x _ => by rw [hpow]; exact Submodule.zero_mem _, ?_, ?_⟩
          · intro x _
            rw [hpow, hM_top ((k : ℤ) - 1) (by omega)]
            simp
          · intro y hy
            rw [hM_bot (-(k : ℤ)) (by omega), Submodule.mem_bot] at hy
            subst hy
            refine ⟨0, by rw [hM_top (k : ℤ) (by omega)]; trivial, ?_⟩
            rw [hpow]; simp
        · by_cases hk2 : k = m
          · subst hk2
            refine ⟨?_, ?_, ?_⟩
            · intro x _
              rw [hM_nm]; exact ⟨x, rfl⟩
            · intro x _
              rw [hM_bot (-(m : ℤ) - 1) (by omega), hM_m1, Submodule.mem_bot, LinearMap.mem_ker]
            · intro y hy
              rw [hM_nm] at hy
              rcases hy with ⟨x, rfl⟩
              refine ⟨x, by rw [hM_top (m : ℤ) le_rfl]; trivial, ?_⟩
              rw [sub_self]; exact Submodule.zero_mem _
          · have hkm : k < m := by omega
            refine ⟨?_, ?_, ?_⟩
            · intro x hx
              rw [hM_mid_iff (k : ℤ) (by omega) (by omega)] at hx
              obtain ⟨hxK, hxw⟩ := hx
              have hNkxK : (N ^ k) x ∈ K1 := by
                rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, add_comm, pow_add,
                  Module.End.mul_apply]
                have hx0 : (N ^ m) x = 0 := hxK
                rw [hx0, map_zero]
              rw [hM_mid_iff (-(k : ℤ)) (by omega) (by omega)]
              refine ⟨hNkxK, ?_⟩
              have hmem := (hMW.2.2.2 k).1 (I1'.mkQ ⟨x, hxK⟩) hxw
              dsimp only [NW] at hmem
              rw [quotEnd_pow_mkQ] at hmem
              have heq : (restrKer N m hr ^ k) ⟨x, hxK⟩ = ⟨(N ^ k) x, hNkxK⟩ :=
                Subtype.ext (restrKer_pow_val N m hr k ⟨x, hxK⟩)
              rwa [heq] at hmem
            · intro x hx
              rw [hM_mid_iff (k : ℤ) (by omega) (by omega)] at hx
              obtain ⟨hxK, hxw⟩ := hx
              have hNkxK : (N ^ k) x ∈ K1 := by
                rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, add_comm, pow_add,
                  Module.End.mul_apply]
                have hx0 : (N ^ m) x = 0 := hxK
                rw [hx0, map_zero]
              rw [hM_mid_iff (-(k : ℤ) - 1) (by omega) (by omega),
                hM_mid_iff ((k : ℤ) - 1) (by omega) (by omega)]
              have hiff := (hMW.2.2.2 k).2.1 (I1'.mkQ ⟨x, hxK⟩) hxw
              dsimp only [NW] at hiff
              rw [quotEnd_pow_mkQ] at hiff
              have heq : (restrKer N m hr ^ k) ⟨x, hxK⟩ = ⟨(N ^ k) x, hNkxK⟩ :=
                Subtype.ext (restrKer_pow_val N m hr k ⟨x, hxK⟩)
              rw [heq] at hiff
              exact ⟨fun ⟨_, h⟩ => ⟨hxK, hiff.mp h⟩, fun ⟨_, h⟩ => ⟨hNkxK, hiff.mpr h⟩⟩
            · intro y hy
              rw [hM_mid_iff (-(k : ℤ)) (by omega) (by omega)] at hy
              obtain ⟨hyK, hyw⟩ := hy
              obtain ⟨u, hu, hyu⟩ := (hMW.2.2.2 k).2.2 (I1'.mkQ ⟨y, hyK⟩) hyw
              obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I1' u
              refine ⟨x.1, (hM_mid_iff (k : ℤ) (by omega) (by omega) x.1).mpr ⟨x.2, hu⟩, ?_⟩
              have hsubK : y - (N ^ k) x.1 ∈ K1 := by
                refine Submodule.sub_mem K1 hyK ?_
                rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_add, add_comm, pow_add,
                  Module.End.mul_apply]
                have hx0 : (N ^ m) x.1 = 0 := x.2
                rw [hx0, map_zero]
              rw [hM_mid_iff (-(k : ℤ) - 1) (by omega) (by omega)]
              refine ⟨hsubK, ?_⟩
              dsimp only [NW] at hyu
              rw [quotEnd_pow_mkQ, ← map_sub] at hyu
              have heq : ⟨y, hyK⟩ - (restrKer N m hr ^ k) x = ⟨y - (N ^ k) x.1, hsubK⟩ :=
                Subtype.ext (by simp [restrKer_pow_val])
              rwa [heq] at hyu

private lemma isMonFil_unique_of_pow {R : Type} [CommRing R] :
    ∀ (r : ℕ) {V : Type} [AddCommGroup V] [Module R V] (N : Module.End R V)
      (M1 M2 : ℤ → Submodule R V),
      1 ≤ r → N ^ r = 0 → IsMonFil N M1 → IsMonFil N M2 → M1 = M2 := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ m ih =>
    intro V _ _ N M1 M2 _ hr h1 h2
    cases m with
    | zero =>
      funext j
      by_cases hj : 0 ≤ j
      · rw [isMonFil_eq_top_of_ge h1 (by omega) hr (by omega),
          isMonFil_eq_top_of_ge h2 (by omega) hr (by omega)]
      · rw [isMonFil_eq_bot_of_le h1 hr (by omega),
          isMonFil_eq_bot_of_le h2 hr (by omega)]
    | succ m' =>
      set m := m' + 1
      have hm1 : 1 ≤ m := Nat.succ_pos m'
      let K1 := LinearMap.ker (N ^ m)
      let I1 := LinearMap.range (N ^ m)
      let I1' : Submodule R K1 := I1.comap K1.subtype
      let W := K1 ⧸ I1'
      let NW : Module.End R W := quotEnd N m hr
      have hNW : NW ^ m = 0 := quotEnd_pow_eq_zero N m hr
      have hdesc : ∀ (M : ℤ → Submodule R V), IsMonFil N M →
          IsMonFil NW (fun j => Submodule.map I1'.mkQ ((M j).comap K1.subtype)) := by
        intro M hM
        have hM_m1 : M ((m : ℤ) - 1) = K1 := isMonFil_top_ker hM hm1 hr
        have hM_nm : M (-(m : ℤ)) = I1 := isMonFil_bot_range hM hm1 hr
        have hmid_iff : ∀ (j : ℤ), -(m : ℤ) ≤ j → j < (m : ℤ) →
            ∀ x : K1, I1'.mkQ x ∈ Submodule.map I1'.mkQ ((M j).comap K1.subtype) ↔ x.1 ∈ M j := by
          intro j hlo _ x
          constructor
          · rintro ⟨y, hy, hxy⟩
            have hsub : x - y ∈ I1' := by
              rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hxy, sub_self]
            have hsubI : x.1 - y.1 ∈ M j := by
              have hI : x.1 - y.1 ∈ I1 := hsub
              rw [← hM_nm] at hI
              exact hM.1 hlo hI
            have hyM : y.1 ∈ M j := hy
            simpa using Submodule.add_mem (M j) hsubI hyM
          · intro hx
            exact ⟨x, hx, rfl⟩
        have hW_top : Submodule.map I1'.mkQ ((M ((m : ℤ) - 1)).comap K1.subtype) = ⊤ := by
          rw [hM_m1]
          ext w
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I1' w
          simp only [Submodule.mem_top, iff_true, Submodule.mem_map, Submodule.mem_comap,
            Submodule.coe_subtype]
          exact ⟨x, x.2, rfl⟩
        have hW_bot : Submodule.map I1'.mkQ ((M (-(m : ℤ))).comap K1.subtype) = ⊥ := by
          rw [hM_nm]
          rw [eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hx
        refine ⟨fun a b hab => Submodule.map_mono (Submodule.comap_mono (hM.1 hab)),
          ⟨-(m : ℤ), (m : ℤ) - 1, hW_bot, hW_top⟩, ?_, ?_⟩
        · intro j w hw
          rcases hw with ⟨x, hx, rfl⟩
          refine ⟨restrKer N m hr x, ?_, rfl⟩
          exact hM.2.2.1 j x.1 hx
        · intro k
          by_cases hkm : m ≤ k
          · have hpow : NW ^ k = 0 := pow_eq_zero_of_le hNW hkm
            have htop_k : Submodule.map I1'.mkQ ((M (k : ℤ)).comap K1.subtype) = ⊤ :=
              top_unique (hW_top ▸ Submodule.map_mono (Submodule.comap_mono (hM.1 (by omega))))
            have htop_k1 : Submodule.map I1'.mkQ ((M ((k : ℤ) - 1)).comap K1.subtype) = ⊤ :=
              top_unique (hW_top ▸ Submodule.map_mono (Submodule.comap_mono (hM.1 (by omega))))
            have hbot_nk : Submodule.map I1'.mkQ ((M (-(k : ℤ))).comap K1.subtype) = ⊥ :=
              bot_unique (hW_bot ▸ Submodule.map_mono (Submodule.comap_mono (hM.1 (by omega))))
            refine ⟨fun w _ => by rw [hpow]; exact Submodule.zero_mem _, ?_, ?_⟩
            · intro w _
              dsimp only
              rw [hpow, htop_k1]; simp
            · intro y hy
              dsimp only at hy ⊢
              rw [hbot_nk, Submodule.mem_bot] at hy
              subst hy
              refine ⟨0, by rw [htop_k]; trivial, ?_⟩
              rw [hpow]; simp
          · refine ⟨?_, ?_, ?_⟩
            · intro w hw
              obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I1' w
              rw [hmid_iff (k : ℤ) (by omega) (by omega)] at hw
              dsimp only [NW]
              rw [quotEnd_pow_mkQ, hmid_iff (-(k : ℤ)) (by omega) (by omega), restrKer_pow_val]
              exact (hM.2.2.2 k).1 x.1 hw
            · intro w hw
              obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I1' w
              rw [hmid_iff (k : ℤ) (by omega) (by omega)] at hw
              dsimp only [NW]
              rw [quotEnd_pow_mkQ, hmid_iff (-(k : ℤ) - 1) (by omega) (by omega),
                hmid_iff ((k : ℤ) - 1) (by omega) (by omega), restrKer_pow_val]
              exact (hM.2.2.2 k).2.1 x.1 hw
            · intro y hy
              obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective I1' y
              rw [hmid_iff (-(k : ℤ)) (by omega) (by omega)] at hy
              obtain ⟨x, hx, hzx⟩ := (hM.2.2.2 k).2.2 z.1 hy
              have hxK : x ∈ K1 := by
                rw [← hM_m1]; exact hM.1 (by omega) hx
              refine ⟨I1'.mkQ ⟨x, hxK⟩,
                (hmid_iff (k : ℤ) (by omega) (by omega) ⟨x, hxK⟩).mpr hx, ?_⟩
              dsimp only [NW]
              rw [quotEnd_pow_mkQ, ← map_sub, hmid_iff (-(k : ℤ) - 1) (by omega) (by omega),
                Submodule.coe_sub, restrKer_pow_val]
              exact hzx
      have heqW : (fun j => Submodule.map I1'.mkQ ((M1 j).comap K1.subtype)) =
          (fun j => Submodule.map I1'.mkQ ((M2 j).comap K1.subtype)) :=
        ih NW _ _ hm1 hNW (hdesc M1 h1) (hdesc M2 h2)
      funext j
      by_cases hj1 : (m : ℤ) ≤ j
      · rw [isMonFil_eq_top_of_ge h1 (by omega) hr (by omega),
          isMonFil_eq_top_of_ge h2 (by omega) hr (by omega)]
      · by_cases hj2 : j < -(m : ℤ)
        · rw [isMonFil_eq_bot_of_le h1 hr (by omega),
            isMonFil_eq_bot_of_le h2 hr (by omega)]
        · have hM1_m1 : M1 ((m : ℤ) - 1) = K1 := isMonFil_top_ker h1 hm1 hr
          have hM2_m1 : M2 ((m : ℤ) - 1) = K1 := isMonFil_top_ker h2 hm1 hr
          have hM1_nm : M1 (-(m : ℤ)) = I1 := isMonFil_bot_range h1 hm1 hr
          have hM2_nm : M2 (-(m : ℤ)) = I1 := isMonFil_bot_range h2 hm1 hr
          have heq_j := congr_fun heqW j
          ext x
          have hmem_iff : ∀ (M : ℤ → Submodule R V), IsMonFil N M →
              M ((m : ℤ) - 1) = K1 → M (-(m : ℤ)) = I1 →
              (x ∈ M j ↔ ∃ hx : x ∈ K1,
                I1'.mkQ ⟨x, hx⟩ ∈ Submodule.map I1'.mkQ ((M j).comap K1.subtype)) := by
            intro M hM htopM hbotM
            constructor
            · intro hxM
              have hxK : x ∈ K1 := by rw [← htopM]; exact hM.1 (by omega) hxM
              exact ⟨hxK, ⟨⟨x, hxK⟩, hxM, rfl⟩⟩
            · rintro ⟨hxK, ⟨y, hyM, hxy⟩⟩
              have hsub : ⟨x, hxK⟩ - y ∈ I1' := by
                rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hxy, sub_self]
              have hsubI : x - y.1 ∈ M j := by
                have hI : x - y.1 ∈ I1 := hsub
                rw [← hbotM] at hI
                exact hM.1 (by omega) hI
              have hy' : y.1 ∈ M j := hyM
              simpa using Submodule.add_mem (M j) hsubI hy'
          rw [hmem_iff M1 h1 hM1_m1 hM1_nm, hmem_iff M2 h2 hM2_m1 hM2_nm, heq_j]

private lemma existsUnique_isMonodromyFiltration {ℓ d : ℕ} [Fact ℓ.Prime]
    (N : Module.End ℚ_[ℓ] (Coordinates ℓ d)) (hN : IsNilpotent N) :
    ∃! M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d), IsMonodromyFiltration N M := by
  obtain ⟨r, hr⟩ := hN
  have hr1 : 1 ≤ max r 1 := le_max_right r 1
  have hpow : N ^ max r 1 = 0 := pow_eq_zero_of_le hr (le_max_left r 1)
  obtain ⟨M, hM⟩ := isMonFil_exists_of_pow (max r 1) N hr1 hpow
  exact ⟨M, hM, fun M' hM' => isMonFil_unique_of_pow (max r 1) N M' M hr1 hpow hM' hM⟩

/- Section 2: Automatic Galois Scalar-Normalizer Equivariance -/

private lemma conj_smul_pow {ℓ d : ℕ} [Fact ℓ.Prime]
    {N : Module.End ℚ_[ℓ] (Coordinates ℓ d)}
    {A : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d} {c : ℚ_[ℓ]}
    (hconj : ∀ x, A (N x) = c • N (A x)) (k : ℕ) (x : Coordinates ℓ d) :
    A ((N ^ k) x) = c ^ k • (N ^ k) (A x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hconj, ih,
      map_smul, smul_smul, mul_comm c (c ^ k)]

private lemma isMonodromyFiltration_invariant_of_conj_smul {ℓ d : ℕ} [Fact ℓ.Prime]
    {N : Module.End ℚ_[ℓ] (Coordinates ℓ d)} (hN : IsNilpotent N)
    {M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d)} (hM : IsMonodromyFiltration N M)
    (A : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d) (c : ℚ_[ℓ]) (hc : c ≠ 0)
    (hconj : ∀ x, A (N x) = c • N (A x)) :
    ∀ (j : ℤ) (x : Coordinates ℓ d), x ∈ M j → A x ∈ M j := by
  let M' : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d) := fun j => Submodule.map A.toLinearMap (M j)
  have hM'_mem : ∀ (j : ℤ) (x : Coordinates ℓ d), A x ∈ M' j ↔ x ∈ M j := by
    intro j x
    constructor
    · rintro ⟨y, hy, hxy⟩
      have heq : y = x := A.injective hxy
      rwa [← heq]
    · intro hx; exact ⟨x, hx, rfl⟩
  have hM' : IsMonodromyFiltration N M' := by
    obtain ⟨lo, hi, hlo, hhi⟩ := hM.2.1
    refine ⟨fun a b hab => Submodule.map_mono (hM.1 hab), ⟨lo, hi, ?_, ?_⟩, ?_, ?_⟩
    · rw [show M' lo = Submodule.map A.toLinearMap (M lo) from rfl, hlo, Submodule.map_bot]
    · rw [show M' hi = Submodule.map A.toLinearMap (M hi) from rfl, hhi, Submodule.map_top]
      exact LinearEquiv.range A
    · intro j y hy
      rcases hy with ⟨x, hx, rfl⟩
      change N (A x) ∈ M' (j - 2)
      have hNx : N (A x) = c⁻¹ • A (N x) := by
        rw [hconj, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [hNx]
      exact Submodule.smul_mem (M' (j - 2)) c⁻¹ ⟨N x, hM.2.2.1 j x hx, rfl⟩
    · intro k
      have hck : c ^ k ≠ 0 := pow_ne_zero k hc
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        change (N ^ k) (A x) ∈ M' (-(k : ℤ))
        have hNkx : (N ^ k) (A x) = (c ^ k)⁻¹ • A ((N ^ k) x) := by
          rw [conj_smul_pow hconj k x, smul_smul, inv_mul_cancel₀ hck, one_smul]
        rw [hNkx]
        exact Submodule.smul_mem (M' (-(k : ℤ))) (c ^ k)⁻¹ ⟨(N ^ k) x, (hM.2.2.2 k).1 x hx, rfl⟩
      · intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        change (N ^ k) (A x) ∈ M' (-(k : ℤ) - 1) ↔ A x ∈ M' ((k : ℤ) - 1)
        have hNkx : (N ^ k) (A x) = (c ^ k)⁻¹ • A ((N ^ k) x) := by
          rw [conj_smul_pow hconj k x, smul_smul, inv_mul_cancel₀ hck, one_smul]
        rw [hNkx, hM'_mem ((k : ℤ) - 1) x, ← (hM.2.2.2 k).2.1 x hx, ← hM'_mem (-(k : ℤ) - 1)]
        constructor
        · intro h
          have h1 := Submodule.smul_mem (M' (-(k : ℤ) - 1)) (c ^ k) h
          rwa [smul_smul, mul_inv_cancel₀ hck, one_smul] at h1
        · intro h
          exact Submodule.smul_mem (M' (-(k : ℤ) - 1)) (c ^ k)⁻¹ h
      · intro y hy
        rcases hy with ⟨z, hz, rfl⟩
        obtain ⟨x, hx, hzx⟩ := (hM.2.2.2 k).2.2 z hz
        refine ⟨c ^ k • A x, Submodule.smul_mem (M' (k : ℤ)) (c ^ k) ⟨x, hx, rfl⟩, ?_⟩
        change A z - (N ^ k) (c ^ k • A x) ∈ M' (-(k : ℤ) - 1)
        rw [map_smul, ← conj_smul_pow hconj k x, ← map_sub]
        exact ⟨z - (N ^ k) x, hzx, rfl⟩
  obtain ⟨M0, _, huniq⟩ := existsUnique_isMonodromyFiltration N hN
  have heq : M' = M := (huniq M' hM').trans (huniq M hM).symm
  intro j x hx
  rw [← heq]
  exact ⟨x, hx, rfl⟩

/- Section 3: Exact Unramified and 1-Dimensional Purity Collapse -/

private lemma isInertia_one {K : Type} [NormedField K] (D : LocalData K) :
    D.IsInertia (1 : Galois K) := by
  intro x _
  change D.extendedNorm (x - x) < 1
  rw [sub_self, D.norm_zero]
  exact zero_lt_one

private lemma unipotentPart_one {ℓ d : ℕ} [Fact ℓ.Prime] :
    unipotentPart (LinearEquiv.refl ℚ_[ℓ] (Coordinates ℓ d)) = 0 := by
  ext v i
  simp [unipotentPart]

private lemma nilpotent_end_fin_one_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    (N : Module.End ℚ_[ℓ] (Coordinates ℓ 1)) (hN : IsNilpotent N) : N = 0 := by
  let e0 : Coordinates ℓ 1 := fun _ => 1
  let c : ℚ_[ℓ] := N e0 0
  have hscalar : N = c • LinearMap.id := by
    apply LinearMap.ext; intro v; funext i
    have hv : v = v 0 • e0 := by
      funext j; simp [e0, Fin.eq_zero j]
    rw [hv, map_smul, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, Fin.eq_zero i]
    simp only [e0, c, Pi.smul_apply, smul_eq_mul, mul_one]
    ring
  have hpow : ∀ k : ℕ, N ^ k = (c ^ k) • (LinearMap.id : Module.End ℚ_[ℓ] (Coordinates ℓ 1)) := by
    intro k
    induction k with
    | zero => simp; rfl
    | succ k ih =>
      rw [pow_succ, ih, hscalar]
      apply LinearMap.ext; intro v; funext i
      simp only [pow_succ, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨k, hk⟩ := hN
  rw [hpow k] at hk
  have h0 : ((c ^ k • (LinearMap.id : Module.End ℚ_[ℓ] (Coordinates ℓ 1))) e0) 0 = 0 := by
    rw [hk]; rfl
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, e0, mul_one] at h0
  have hc0 : c = 0 := eq_zero_of_pow_eq_zero h0
  rw [hscalar, hc0, zero_smul]

private lemma hasPureMonodromy_of_trivial_inertia {K : Type} [NormedField K] (D : LocalData K)
    (ℓ i d : ℕ) [Fact ℓ.Prime]
    (ρ : Galois K →* (Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d))
    (htriv : ∀ τ : Galois K, D.IsInertia τ → IsNilpotent (unipotentPart (ρ τ)) →
      unipotentPart (ρ τ) = 0)
    (hweil : ∀ φ : Galois K, D.IsGeometricFrobenius φ →
      ∀ α : AlgebraicClosure ℚ_[ℓ],
        (ρ φ).toLinearMap.charpoly.eval₂ (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) α = 0 →
          IsWeilNumber ℓ (D.p ^ D.exponent) (i : ℤ) α) :
    HasPureMonodromy D ℓ i d ρ := by
  let M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d) := fun j => if 0 ≤ j then ⊤ else ⊥
  have h1_uni : unipotentPart (ρ 1) = 0 := by
    rw [map_one]; exact unipotentPart_one
  refine ⟨1, isInertia_one D, by rw [h1_uni]; exact ⟨1, pow_one 0⟩, ?_, M, ?_, ?_, ?_⟩
  · intro τ hτ hnil k
    rw [htriv τ hτ hnil, h1_uni]
  · rw [h1_uni]; exact isMonFil_zero_trivial
  · intro τ j x hx
    by_cases hj : 0 ≤ j
    · simp [M, hj]
    · simp only [M, hj, ↓reduceIte, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
  · intro φ hφ j
    by_cases hj0 : j = 0
    · subst hj0
      have hM0 : M 0 = ⊤ := by simp [M]
      have hMm1 : M (-1) = ⊥ := by simp [M]
      let e : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Grade M 0 :=
        { toFun := fun x => Submodule.mkQ ((M (-1)).comap (M 0).subtype) ⟨x, by rw [hM0]; trivial⟩
          map_add' := fun x y => by
            rw [← map_add]; rfl
          map_smul' := fun r x => by
            rw [← map_smul]; rfl
          invFun := Quotient.lift (fun x : M 0 => x.1) (fun x y hxy => by
            have hsub : x - y ∈ (M (-1)).comap (M 0).subtype :=
              (Submodule.quotientRel_def _).mp hxy
            rw [Submodule.mem_comap, Submodule.coe_subtype, hMm1, Submodule.mem_bot,
              Submodule.coe_sub, sub_eq_zero] at hsub
            exact hsub)
          left_inv := fun x => rfl
          right_inv := fun w => by
            obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ w
            rfl }
      let F : Module.End ℚ_[ℓ] (Grade M 0) := e.conj (ρ φ).toLinearMap
      refine ⟨F, ?_, ?_⟩
      · intro x
        have hxM : ρ φ x.1 ∈ M 0 := by simp [M]
        exact ⟨⟨ρ φ x.1, hxM⟩, rfl, rfl⟩
      · intro α hα
        have hcp : F.charpoly = (ρ φ).toLinearMap.charpoly :=
          LinearEquiv.charpoly_conj e (ρ φ).toLinearMap
        rw [hcp] at hα
        have hw := hweil φ hφ α hα
        simpa using hw
    · have hsub : Subsingleton (Grade M j) := by
        by_cases hjpos : 0 < j
        · have hjm : 0 ≤ j - 1 := by omega
          have htop : (M (j - 1)).comap (M j).subtype = ⊤ := by
            ext x
            simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_top, iff_true]
            simp only [M, hjm, ↓reduceIte, Submodule.mem_top]
          refine ⟨fun a b => ?_⟩
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ a
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ b
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, htop]
          trivial
        · have hjneg : ¬ (0 ≤ j) := by omega
          refine ⟨fun a b => ?_⟩
          obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ a
          obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ b
          simp only [M, hjneg, ↓reduceIte, Submodule.mem_bot] at hx hy
          subst hx; subst hy; rfl
      refine ⟨0, ?_, ?_⟩
      · intro x
        have hAx : ρ φ x.1 ∈ M j := by
          by_cases hj : 0 ≤ j
          · simp [M, hj]
          · have hx0 : x.1 = 0 := by simpa [M, hj] using x.2
            rw [hx0, map_zero]; exact Submodule.zero_mem _
        exact ⟨⟨ρ φ x.1, hAx⟩, rfl, Subsingleton.elim _ _⟩
      · intro α hα
        have hfin0 : Module.finrank ℚ_[ℓ] (Grade M j) = 0 :=
          Module.finrank_zero_of_subsingleton
        have hdeg : (0 : Module.End ℚ_[ℓ] (Grade M j)).charpoly.natDegree = 0 := by
          rw [LinearMap.charpoly_natDegree, hfin0]
        have h1 : (0 : Module.End ℚ_[ℓ] (Grade M j)).charpoly = 1 :=
          Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) hdeg
        rw [h1, Polynomial.eval₂_one] at hα
        exact absurd hα one_ne_zero

private lemma hasPureMonodromy_one {K : Type} [NormedField K] (D : LocalData K)
    (ℓ i : ℕ) [Fact ℓ.Prime]
    (ρ : Galois K →* (Coordinates ℓ 1 ≃ₗ[ℚ_[ℓ]] Coordinates ℓ 1))
    (hweil : ∀ φ : Galois K, D.IsGeometricFrobenius φ →
      ∀ α : AlgebraicClosure ℚ_[ℓ],
        (ρ φ).toLinearMap.charpoly.eval₂ (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) α = 0 →
          IsWeilNumber ℓ (D.p ^ D.exponent) (i : ℤ) α) :
    HasPureMonodromy D ℓ i 1 ρ :=
  hasPureMonodromy_of_trivial_inertia D ℓ i 1 ρ
    (fun _ _ hnil => nilpotent_end_fin_one_eq_zero _ hnil) hweil

/- Section 4: Public Reduction Hypotheses and Main Theorem -/

def H1 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K),
    CharZero K →
    ‖(D.p : K)‖ < 1 →
    ‖((D.p ^ D.exponent : ℕ) : K)‖ < 1 →
    ∀ (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p →
    (∀ (d : ℕ) (N : Module.End ℚ_[ℓ] (Coordinates ℓ d)),
      IsNilpotent N → ∃! M, IsMonodromyFiltration N M) →
    (∀ (ρ : Galois K →* (Coordinates ℓ 1 ≃ₗ[ℚ_[ℓ]] Coordinates ℓ 1)),
      (∀ φ : Galois K, D.IsGeometricFrobenius φ →
        ∀ α : AlgebraicClosure ℚ_[ℓ],
          (ρ φ).toLinearMap.charpoly.eval₂ (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) α = 0 →
            IsWeilNumber ℓ (D.p ^ D.exponent) 0 α) →
      HasPureMonodromy D ℓ 0 1 ρ) →
    HasGeometricPureMonodromy D f ℓ 0

def H2 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K),
    CharZero K →
    ‖(D.p : K)‖ < 1 →
    ‖((D.p ^ D.exponent : ℕ) : K)‖ < 1 →
    ∀ (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p →
    (∀ (d : ℕ) (N : Module.End ℚ_[ℓ] (Coordinates ℓ d)),
      IsNilpotent N → ∃! M, IsMonodromyFiltration N M) →
    (∀ (d : ℕ) (N : Module.End ℚ_[ℓ] (Coordinates ℓ d))
      (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d))
      (A : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d) (c : ℚ_[ℓ]),
      IsNilpotent N → IsMonodromyFiltration N M → c ≠ 0 →
      (∀ x, A (N x) = c • N (A x)) → ∀ j x, x ∈ M j → A x ∈ M j) →
    HasGeometricPureMonodromy D f ℓ 1

def H3 : Prop :=
  ∀ (K : Type) [NormedField K] [CompleteSpace K] (D : LocalData K),
    CharZero K →
    ‖(D.p : K)‖ < 1 →
    ‖((D.p ^ D.exponent : ℕ) : K)‖ < 1 →
    ∀ (X : Scheme.{0}) (f : X ⟶ FieldSpec K), Smooth f → IsProper f →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ D.p →
    (∀ (d : ℕ) (N : Module.End ℚ_[ℓ] (Coordinates ℓ d)),
      IsNilpotent N → ∃! M, IsMonodromyFiltration N M) →
    (∀ (d : ℕ) (N : Module.End ℚ_[ℓ] (Coordinates ℓ d))
      (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d))
      (A : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d) (c : ℚ_[ℓ]),
      IsNilpotent N → IsMonodromyFiltration N M → c ≠ 0 →
      (∀ x, A (N x) = c • N (A x)) → ∀ j x, x ∈ M j → A x ∈ M j) →
    HasGeometricPureMonodromy D f ℓ 2

theorem main : H1 → H2 → H3 → OMA.R_wp_weight_monodromy_conjecture_R1_H2_R1.H1 := by
  intro h0 h1 h2 K _ _ D hch0 hp hpow X f hsm hpr ℓ i _ hℓ hi _
  have hex : ∀ (d : ℕ) (N : Module.End ℚ_[ℓ] (Coordinates ℓ d)),
      IsNilpotent N → ∃! M, IsMonodromyFiltration N M :=
    fun _ N hN => existsUnique_isMonodromyFiltration N hN
  have heq : ∀ (d : ℕ) (N : Module.End ℚ_[ℓ] (Coordinates ℓ d))
      (M : ℤ → Submodule ℚ_[ℓ] (Coordinates ℓ d))
      (A : Coordinates ℓ d ≃ₗ[ℚ_[ℓ]] Coordinates ℓ d) (c : ℚ_[ℓ]),
      IsNilpotent N → IsMonodromyFiltration N M → c ≠ 0 →
      (∀ x, A (N x) = c • N (A x)) → ∀ j x, x ∈ M j → A x ∈ M j :=
    fun _ _ _ A c hN hM hc hconj => isMonodromyFiltration_invariant_of_conj_smul hN hM A c hc hconj
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact h0 K D hch0 hp hpow X f hsm hpr ℓ hℓ hex (fun ρ hw => hasPureMonodromy_one D ℓ 0 ρ hw)
  · exact h1 K D hch0 hp hpow X f hsm hpr ℓ hℓ hex heq
  · exact h2 K D hch0 hp hpow X f hsm hpr ℓ hℓ hex heq

end OMA.R_wp_weight_monodromy_conjecture_R1_H2_R1_H1_R1
