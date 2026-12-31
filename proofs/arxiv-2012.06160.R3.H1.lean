import OMAReductions.R_arxiv_2012_06160_R3
import Mathlib

-- Credit: @GusEllerm

namespace Arxiv201206160H1

private structure Eis where
  a : ℤ
  b : ℤ

private lemma eis_eq_iff {x y : Eis} : x = y ↔ x.a = y.a ∧ x.b = y.b := by
  cases x; cases y; simp

private def eZero : Eis := ⟨0, 0⟩
private def eOne : Eis := ⟨1, 0⟩
private def eInt (k : ℤ) : Eis := ⟨k, 0⟩
private def eAdd (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
private def eNeg (x : Eis) : Eis := ⟨-x.a, -x.b⟩
private def eSub (x y : Eis) : Eis := ⟨x.a - y.a, x.b - y.b⟩
private def eMul (x y : Eis) : Eis := ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
private def eConj (x : Eis) : Eis := ⟨x.a - x.b, -x.b⟩
private def eNorm (x : Eis) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2
private def eCube (x : Eis) : Eis := eMul (eMul x x) x
private def eDvd (x y : Eis) : Prop := ∃ q : Eis, y = eMul q x
private def eCoprime (x y : Eis) : Prop := ∃ s t : Eis, eAdd (eMul s x) (eMul t y) = eOne

private lemma eMul_comm (x y : Eis) : eMul x y = eMul y x := by
  rw [eis_eq_iff]; simp only [eMul]; constructor <;> ring

private lemma eMul_assoc (x y z : Eis) : eMul (eMul x y) z = eMul x (eMul y z) := by
  rw [eis_eq_iff]; simp only [eMul]; constructor <;> ring

private lemma eMul_add (x y z : Eis) : eMul x (eAdd y z) = eAdd (eMul x y) (eMul x z) := by
  rw [eis_eq_iff]; simp only [eMul, eAdd]; constructor <;> ring

private lemma eAdd_mul (x y z : Eis) : eMul (eAdd x y) z = eAdd (eMul x z) (eMul y z) := by
  rw [eis_eq_iff]; simp only [eMul, eAdd]; constructor <;> ring

private lemma eMul_one (x : Eis) : eMul x eOne = x := by
  rw [eis_eq_iff]; simp only [eMul, eOne]; constructor <;> ring

private lemma eOne_mul (x : Eis) : eMul eOne x = x := by
  rw [eis_eq_iff]; simp only [eMul, eOne]; constructor <;> ring

private lemma eMul_zero (x : Eis) : eMul x eZero = eZero := by
  rw [eis_eq_iff]; simp only [eMul, eZero]; constructor <;> ring

private lemma eAdd_zero (x : Eis) : eAdd x eZero = x := by
  rw [eis_eq_iff]; simp only [eAdd, eZero]; constructor <;> ring

private lemma eSub_add_cancel (x y : Eis) : eAdd (eSub x y) y = x := by
  rw [eis_eq_iff]; simp only [eAdd, eSub]; constructor <;> ring

private lemma eSub_eq_add_neg (x y : Eis) : eSub x y = eAdd x (eNeg y) := by
  rw [eis_eq_iff]; simp only [eAdd, eSub, eNeg]; constructor <;> ring

private lemma eMul_neg (x y : Eis) : eMul x (eNeg y) = eNeg (eMul x y) := by
  rw [eis_eq_iff]; simp only [eMul, eNeg]; constructor <;> ring

private lemma eNorm_mul (x y : Eis) : eNorm (eMul x y) = eNorm x * eNorm y := by
  simp only [eNorm, eMul]; ring

private lemma eMul_conj (x : Eis) : eMul x (eConj x) = eInt (eNorm x) := by
  rw [eis_eq_iff]; simp only [eMul, eConj, eInt, eNorm]; constructor <;> ring

private lemma eConj_mul (x y : Eis) : eConj (eMul x y) = eMul (eConj x) (eConj y) := by
  rw [eis_eq_iff]; simp only [eMul, eConj]; constructor <;> ring

private lemma eConj_add (x y : Eis) : eConj (eAdd x y) = eAdd (eConj x) (eConj y) := by
  rw [eis_eq_iff]; simp only [eAdd, eConj]; constructor <;> ring

private lemma eConj_conj (x : Eis) : eConj (eConj x) = x := by
  rw [eis_eq_iff]; simp only [eConj]; constructor <;> ring

private lemma eConj_int (k : ℤ) : eConj (eInt k) = eInt k := by
  rw [eis_eq_iff]; simp only [eConj, eInt]; constructor <;> ring

private lemma eNorm_conj (x : Eis) : eNorm (eConj x) = eNorm x := by
  simp only [eNorm, eConj]; ring

private lemma eNorm_int (k : ℤ) : eNorm (eInt k) = k ^ 2 := by
  simp only [eNorm, eInt]; ring

private lemma eNorm_nonneg (x : Eis) : 0 ≤ eNorm x := by
  simp only [eNorm]
  nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]

private lemma eNorm_eq_zero {x : Eis} : eNorm x = 0 ↔ x = eZero := by
  constructor
  · intro h
    rw [eis_eq_iff]
    simp only [eNorm, eZero] at h ⊢
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]
    exact ⟨ha, hb⟩
  · rintro rfl; simp [eNorm, eZero]

private lemma eNorm_pos {x : Eis} (hx : x ≠ eZero) : 0 < eNorm x := by
  have h0 := eNorm_nonneg x
  have hne : eNorm x ≠ 0 := fun h => hx (eNorm_eq_zero.mp h)
  omega

private lemma eDvd_refl (x : Eis) : eDvd x x := ⟨eOne, (eOne_mul x).symm⟩

private lemma eDvd_zero (x : Eis) : eDvd x eZero := ⟨eZero, by rw [eis_eq_iff]; simp [eMul, eZero]⟩

private lemma eDvd_trans {x y z : Eis} (h1 : eDvd x y) (h2 : eDvd y z) : eDvd x z := by
  rcases h1 with ⟨q1, rfl⟩
  rcases h2 with ⟨q2, rfl⟩
  exact ⟨eMul q2 q1, (eMul_assoc q2 q1 x).symm⟩

private lemma eDvd_mul_left {x y : Eis} (z : Eis) (h : eDvd x y) : eDvd x (eMul z y) := by
  rcases h with ⟨q, rfl⟩
  exact ⟨eMul z q, (eMul_assoc z q x).symm⟩

private lemma eDvd_mul_right {x y : Eis} (z : Eis) (h : eDvd x y) : eDvd x (eMul y z) := by
  rw [eMul_comm]; exact eDvd_mul_left z h

private lemma eDvd_add {x y z : Eis} (h1 : eDvd x y) (h2 : eDvd x z) : eDvd x (eAdd y z) := by
  rcases h1 with ⟨q1, rfl⟩
  rcases h2 with ⟨q2, rfl⟩
  exact ⟨eAdd q1 q2, (eAdd_mul q1 q2 x).symm⟩

private lemma eDvd_sub {x y z : Eis} (h1 : eDvd x y) (h2 : eDvd x z) : eDvd x (eSub y z) := by
  rcases h1 with ⟨q1, rfl⟩
  rcases h2 with ⟨q2, rfl⟩
  refine ⟨eSub q1 q2, ?_⟩
  rw [eis_eq_iff]; simp only [eSub, eMul]; constructor <;> ring

private lemma eDvd_conj {x y : Eis} (h : eDvd x y) : eDvd (eConj x) (eConj y) := by
  rcases h with ⟨q, rfl⟩
  exact ⟨eConj q, eConj_mul q x⟩

private lemma eDvd_norm {x y : Eis} (h : eDvd x y) : eNorm x ∣ eNorm y := by
  rcases h with ⟨q, rfl⟩
  exact ⟨eNorm q, by rw [eNorm_mul, mul_comm]⟩

private lemma eMul_cancel_right {x y z : Eis} (hz : z ≠ eZero) (h : eMul x z = eMul y z) :
    x = y := by
  have hsub : eMul (eSub x y) z = eZero := by
    rw [eis_eq_iff] at h ⊢
    simp only [eMul, eSub, eZero] at h ⊢
    constructor <;> linarith
  have hn : eNorm (eSub x y) * eNorm z = 0 := by
    rw [← eNorm_mul, hsub, eNorm_eq_zero.mpr rfl]
  have hnz : eNorm z ≠ 0 := (eNorm_pos hz).ne'
  have hnx : eNorm (eSub x y) = 0 := (mul_eq_zero.mp hn).resolve_right hnz
  have h0 := eNorm_eq_zero.mp hnx
  rw [eis_eq_iff] at h0 ⊢
  simp only [eSub, eZero] at h0
  constructor <;> omega

private lemma eDivMod (x y : Eis) (hy : y ≠ eZero) :
    ∃ q r : Eis, x = eAdd (eMul q y) r ∧ eNorm r < eNorm y := by
  have hN : 0 < eNorm y := eNorm_pos hy
  let N := eNorm y
  let xy := eMul x (eConj y)
  let qa := (2 * xy.a + N) / (2 * N)
  let qb := (2 * xy.b + N) / (2 * N)
  let q : Eis := ⟨qa, qb⟩
  let r := eSub x (eMul q y)
  have hqa : -N ≤ 2 * (xy.a - qa * N) ∧ 2 * (xy.a - qa * N) ≤ N := by
    have h1 := Int.ediv_mul_le (2 * xy.a + N) (by omega : (2 * N : ℤ) ≠ 0)
    have h2 : 2 * xy.a + N < (qa + 1) * (2 * N) := by
      have hmod := Int.emod_lt_of_pos (2 * xy.a + N) (by omega : 0 < 2 * N)
      have hdiv := Int.mul_ediv_add_emod (2 * xy.a + N) (2 * N)
      change 2 * N * qa + (2 * xy.a + N) % (2 * N) = 2 * xy.a + N at hdiv
      linarith
    have h1' : qa * (2 * N) ≤ 2 * xy.a + N := h1
    constructor <;> linarith
  have hqb : -N ≤ 2 * (xy.b - qb * N) ∧ 2 * (xy.b - qb * N) ≤ N := by
    have h1 := Int.ediv_mul_le (2 * xy.b + N) (by omega : (2 * N : ℤ) ≠ 0)
    have h2 : 2 * xy.b + N < (qb + 1) * (2 * N) := by
      have hmod := Int.emod_lt_of_pos (2 * xy.b + N) (by omega : 0 < 2 * N)
      have hdiv := Int.mul_ediv_add_emod (2 * xy.b + N) (2 * N)
      change 2 * N * qb + (2 * xy.b + N) % (2 * N) = 2 * xy.b + N at hdiv
      linarith
    have h1' : qb * (2 * N) ≤ 2 * xy.b + N := h1
    constructor <;> linarith
  have hrc : eMul r (eConj y) = ⟨xy.a - qa * N, xy.b - qb * N⟩ := by
    rw [eis_eq_iff]
    simp only [r, q, xy, N, eSub, eMul, eConj, eNorm]
    constructor <;> ring
  have hnorm_rc : eNorm r * N = (xy.a - qa * N) ^ 2 - (xy.a - qa * N) * (xy.b - qb * N) +
      (xy.b - qb * N) ^ 2 := by
    have h1 : eNorm (eMul r (eConj y)) = eNorm r * N := by
      rw [eNorm_mul, eNorm_conj]
    rw [← h1, hrc]
    rfl
  refine ⟨q, r, ?_, ?_⟩
  · rw [eis_eq_iff]; simp only [r, eAdd, eSub]; constructor <;> ring
  · set da := 2 * (xy.a - qa * N)
    set db := 2 * (xy.b - qb * N)
    have h4 : 4 * (eNorm r * N) = da ^ 2 - da * db + db ^ 2 := by
      change 4 * (eNorm r * N) = (2 * (xy.a - qa * N)) ^ 2 -
        (2 * (xy.a - qa * N)) * (2 * (xy.b - qb * N)) + (2 * (xy.b - qb * N)) ^ 2
      linarith
    have hda2 : da ^ 2 ≤ N ^ 2 := by nlinarith [hqa.1, hqa.2]
    have hdb2 : db ^ 2 ≤ N ^ 2 := by nlinarith [hqb.1, hqb.2]
    have hdab : -da * db ≤ N ^ 2 := by nlinarith [hqa.1, hqa.2, hqb.1, hqb.2]
    have hlt : 4 * (eNorm r * N) < 4 * (N * N) := by nlinarith
    nlinarith

private lemma eBezout_aux : ∀ k : ℕ, ∀ x y : Eis, (eNorm y).natAbs = k →
    ∃ g s t : Eis, eDvd g x ∧ eDvd g y ∧ g = eAdd (eMul s x) (eMul t y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y hk
    by_cases hy : y = eZero
    · subst hy
      exact ⟨x, eOne, eZero, eDvd_refl x, eDvd_zero x, by
        rw [eis_eq_iff]; simp [eAdd, eMul, eOne, eZero]⟩
    · obtain ⟨q, r, hxr, hlt⟩ := eDivMod x y hy
      have hr_nn := eNorm_nonneg r
      have hy_nn := eNorm_nonneg y
      have hrk : (eNorm r).natAbs < k := by omega
      obtain ⟨g, s, t, hgy, hgr, hgst⟩ := ih (eNorm r).natAbs hrk y r rfl
      refine ⟨g, t, eSub s (eMul t q), ?_, hgy, ?_⟩
      · rw [hxr]
        exact eDvd_add (eDvd_mul_left q hgy) hgr
      · have hr_eq : r = eSub x (eMul q y) := by
          rw [hxr, eis_eq_iff]; simp only [eAdd, eSub]; constructor <;> ring
        rw [hgst, hr_eq, eis_eq_iff]
        simp only [eAdd, eSub, eMul]
        constructor <;> ring

private lemma eBezout (x y : Eis) :
    ∃ g s t : Eis, eDvd g x ∧ eDvd g y ∧ g = eAdd (eMul s x) (eMul t y) :=
  eBezout_aux (eNorm y).natAbs x y rfl

private lemma eCoprime_symm {x y : Eis} (h : eCoprime x y) : eCoprime y x := by
  rcases h with ⟨s, t, hst⟩
  refine ⟨t, s, ?_⟩
  rw [← hst, eis_eq_iff]; simp only [eAdd]; constructor <;> ring

private lemma eCoprime_mul_left {x y z : Eis} (h1 : eCoprime x z) (h2 : eCoprime y z) :
    eCoprime (eMul x y) z := by
  rcases h1 with ⟨s1, t1, h1⟩
  rcases h2 with ⟨s2, t2, h2⟩
  refine ⟨eMul s1 s2, eAdd (eMul t1 (eMul s2 y)) (eMul (eAdd (eMul s1 x) (eMul t1 z)) t2), ?_⟩
  have h12 : eMul (eAdd (eMul s1 x) (eMul t1 z)) (eAdd (eMul s2 y) (eMul t2 z)) = eOne := by
    rw [h1, h2, eMul_one]
  rw [← h12, eis_eq_iff]
  simp only [eAdd, eMul]
  constructor <;> ring

private lemma eCoprime_of_dvd_left {x x' y : Eis} (hd : eDvd x x') (hc : eCoprime x' y) :
    eCoprime x y := by
  rcases hd with ⟨q, rfl⟩
  rcases hc with ⟨s, t, hst⟩
  exact ⟨eMul s q, t, by rw [eMul_assoc, hst]⟩

private lemma eEuclid {x y z : Eis} (hc : eCoprime x y) (hd : eDvd x (eMul y z)) : eDvd x z := by
  rcases hc with ⟨s, t, hst⟩
  have h1 : eDvd x (eMul (eAdd (eMul s x) (eMul t y)) z) := by
    rw [eAdd_mul, eMul_assoc, eMul_assoc]
    exact eDvd_add (eDvd_mul_left s (eDvd_mul_right z (eDvd_refl x))) (eDvd_mul_left t hd)
  rw [hst, eOne_mul] at h1
  exact h1

private lemma eUnit_inv {u : Eis} (hu : eNorm u = 1) : eMul u (eConj u) = eOne := by
  rw [eMul_conj, hu]; rfl

private lemma eCube_mul (x y : Eis) : eCube (eMul x y) = eMul (eCube x) (eCube y) := by
  rw [eis_eq_iff]; simp only [eCube, eMul]; constructor <;> ring

private lemma eCube_of_norm_cube_aux : ∀ m : ℕ, ∀ α : Eis, ∀ y : ℤ,
    0 < y → y.natAbs = m → eNorm α = y ^ 3 → eCoprime α (eConj α) →
    ∃ u γ : Eis, eNorm u = 1 ∧ α = eMul u (eCube γ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro α y hy hm hnorm hcop
    by_cases hy1 : y = 1
    · subst hy1
      exact ⟨α, eOne, by simpa using hnorm, by
        rw [eis_eq_iff]; simp [eMul, eCube, eOne]⟩
    · have hm2 : 2 ≤ m := by omega
      let p : ℕ := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hpy : (p : ℤ) ∣ y := by
        rw [← Int.natAbs_dvd_natAbs, hm]
        simpa using hpm
      obtain ⟨y', hy'⟩ := hpy
      have hy'_pos : 0 < y' := by
        have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
        nlinarith
      obtain ⟨g, s, t, hgα, hgp, hgst⟩ := eBezout α (eInt (p : ℤ))
      have hg_dvd_p2 : eNorm g ∣ (p : ℤ) ^ 2 := by
        have h := eDvd_norm hgp
        rwa [eNorm_int] at h
      have hg_pos : 0 < eNorm g := by
        have hne : g ≠ eZero := by
          rintro rfl
          rcases hgp with ⟨q, hq⟩
          rw [eMul_zero] at hq
          have hp0 : (p : ℤ) = 0 := by
            have := (eis_eq_iff.mp hq).1
            simpa [eInt, eZero] using this
          exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp0
        exact eNorm_pos hne
      have hg_not_one : eNorm g ≠ 1 := by
        intro h1
        have hcop_ap : eCoprime α (eInt (p : ℤ)) := by
          refine ⟨eMul (eConj g) s, eMul (eConj g) t, ?_⟩
          have hmul : eAdd (eMul (eMul (eConj g) s) α) (eMul (eMul (eConj g) t) (eInt p)) =
              eMul (eConj g) g := by
            rw [hgst, eMul_add, eMul_assoc, eMul_assoc]
          rw [hmul, eMul_comm, eUnit_inv h1]
        have hp_dvd_prod : eDvd (eInt (p : ℤ)) (eMul α (eConj α)) := by
          rw [eMul_conj, hnorm, hy']
          refine ⟨eInt ((p : ℤ) ^ 2 * y' ^ 3), ?_⟩
          rw [eis_eq_iff]; simp only [eMul, eInt]; constructor <;> ring
        have hp_dvd_conj : eDvd (eInt (p : ℤ)) (eConj α) :=
          eEuclid (eCoprime_symm hcop_ap) hp_dvd_prod
        have hp_dvd_a : eDvd (eInt (p : ℤ)) α := by
          have h := eDvd_conj hp_dvd_conj
          rwa [eConj_int, eConj_conj] at h
        rcases hcop_ap with ⟨u1, u2, hu12⟩
        have hp_dvd_one : eDvd (eInt (p : ℤ)) eOne := by
          rw [← hu12]
          exact eDvd_add (eDvd_mul_left u1 hp_dvd_a) (eDvd_mul_left u2 (eDvd_refl _))
        have hpn := eDvd_norm hp_dvd_one
        rw [eNorm_int] at hpn
        have h1n : eNorm eOne = 1 := by simp [eNorm, eOne]
        rw [h1n] at hpn
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        have hle := Int.le_of_dvd (by omega) hpn
        nlinarith
      have hg_not_p2 : eNorm g ≠ (p : ℤ) ^ 2 := by
        intro hp2
        rcases hgp with ⟨q, hq⟩
        have hqn : eNorm q = 1 := by
          have h1 := congrArg eNorm hq
          rw [eNorm_int, eNorm_mul, hp2] at h1
          have hp_pos : (0 : ℤ) < (p : ℤ) ^ 2 := pow_pos (Nat.cast_pos.mpr hp.pos) 2
          nlinarith
        have hpg : eDvd (eInt (p : ℤ)) g := by
          refine ⟨eConj q, ?_⟩
          rw [hq, ← eMul_assoc, eMul_comm (eConj q) q, eUnit_inv hqn, eOne_mul]
        have hp_dvd_a : eDvd (eInt (p : ℤ)) α := eDvd_trans hpg hgα
        have hp_dvd_c : eDvd (eInt (p : ℤ)) (eConj α) := by
          have h := eDvd_conj hp_dvd_a
          rwa [eConj_int] at h
        rcases hcop with ⟨u1, u2, hu12⟩
        have hp_dvd_one : eDvd (eInt (p : ℤ)) eOne := by
          rw [← hu12]
          exact eDvd_add (eDvd_mul_left u1 hp_dvd_a) (eDvd_mul_left u2 hp_dvd_c)
        have hpn := eDvd_norm hp_dvd_one
        rw [eNorm_int] at hpn
        have h1n : eNorm eOne = 1 := by simp [eNorm, eOne]
        rw [h1n] at hpn
        have hp2' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        have hle := Int.le_of_dvd (by omega) hpn
        nlinarith
      have hgn : eNorm g = p := by
        have hd_nat : (eNorm g).natAbs ∣ p ^ 2 := by
          rw [← Int.natAbs_dvd_natAbs] at hg_dvd_p2
          simpa using hg_dvd_p2
        rw [Nat.dvd_prime_pow hp] at hd_nat
        rcases hd_nat with ⟨e, he2, hge⟩
        have hpos_eq : ((eNorm g).natAbs : ℤ) = eNorm g := Int.natAbs_of_nonneg hg_pos.le
        interval_cases e
        · simp at hge; omega
        · simp at hge; omega
        · exfalso; apply hg_not_p2
          rw [← hpos_eq, hge]; push_cast; ring
      have hcop_g : eCoprime g (eConj α) := eCoprime_of_dvd_left hgα hcop
      have hcop_g3 : eCoprime (eCube g) (eConj α) :=
        eCoprime_mul_left (eCoprime_mul_left hcop_g hcop_g) hcop_g
      have hg3_dvd_prod : eDvd (eCube g) (eMul α (eConj α)) := by
        rw [eMul_conj, hnorm, hy']
        refine ⟨eMul (eInt (y' ^ 3)) (eCube (eConj g)), ?_⟩
        have hgg : eMul g (eConj g) = eInt (p : ℤ) := by
          rw [eMul_conj, hgn]
        have hgg3 : eMul (eCube (eConj g)) (eCube g) = eInt ((p : ℤ) ^ 3) := by
          rw [← eCube_mul, eMul_comm (eConj g) g, hgg, eis_eq_iff]
          simp only [eCube, eMul, eInt]; constructor <;> ring
        rw [eMul_assoc, hgg3, eis_eq_iff]
        simp only [eMul, eInt]; constructor <;> ring
      have hg3_dvd_a : eDvd (eCube g) α :=
        eEuclid hcop_g3 (by rwa [eMul_comm] at hg3_dvd_prod)
      rcases hg3_dvd_a with ⟨α', hα'⟩
      have hnorm' : eNorm α' = y' ^ 3 := by
        have h1 := congrArg eNorm hα'
        rw [hnorm, eNorm_mul, eCube, eNorm_mul, eNorm_mul, hgn, hy'] at h1
        have hp_pos : (0 : ℤ) < (p : ℤ) ^ 3 := pow_pos (Nat.cast_pos.mpr hp.pos) 3
        nlinarith
      have hcop' : eCoprime α' (eConj α') := by
        have hd1 : eDvd α' α := ⟨eCube g, by rw [hα', eMul_comm]⟩
        have hd2 : eDvd (eConj α') (eConj α) := eDvd_conj hd1
        exact eCoprime_symm (eCoprime_of_dvd_left hd2 (eCoprime_symm (eCoprime_of_dvd_left hd1 hcop)))
      have hy'_lt : y'.natAbs < m := by
        have hp2 : 2 ≤ p := hp.two_le
        have : m = p * y'.natAbs := by
          rw [← hm, hy', Int.natAbs_mul]; simp
        nlinarith
      obtain ⟨u, γ', hu, hγ'⟩ := ih y'.natAbs hy'_lt α' y' hy'_pos rfl hnorm' hcop'
      refine ⟨u, eMul γ' g, hu, ?_⟩
      rw [hα', hγ', eCube_mul, eMul_assoc]

private lemma eUnit_elim {u γ α : Eis} (hu : eNorm u = 1) (hα : α = eMul u (eCube γ))
    (h3b : (3 : ℤ) ∣ α.b) (h3n : ¬ (3 : ℤ) ∣ eNorm α) :
    ∃ γ' : Eis, α = eCube γ' := by
  have hua : -1 ≤ u.a ∧ u.a ≤ 1 := by
    simp only [eNorm] at hu
    constructor <;> nlinarith [sq_nonneg (2 * u.b - u.a), sq_nonneg u.a]
  have hub : -1 ≤ u.b ∧ u.b ≤ 1 := by
    simp only [eNorm] at hu
    constructor <;> nlinarith [sq_nonneg (2 * u.a - u.b), sq_nonneg u.b]
  have hcb : (3 : ℤ) ∣ (eCube γ).b := by
    refine ⟨γ.a * γ.b * (γ.a - γ.b), ?_⟩
    simp only [eCube, eMul]; ring
  have hca : ¬ (3 : ℤ) ∣ (eCube γ).a := by
    intro h3a
    apply h3n
    rw [hα, eNorm_mul, hu, one_mul]
    rcases h3a with ⟨ka, hka⟩
    rcases hcb with ⟨kb, hkb⟩
    refine ⟨3 * ka ^ 2 - 3 * ka * kb + 3 * kb ^ 2, ?_⟩
    simp only [eNorm]
    rw [hka, hkb]; ring
  have hαb : α.b = u.a * (eCube γ).b + u.b * (eCube γ).a - u.b * (eCube γ).b := by
    rw [hα]; rfl
  rcases hcb with ⟨kb, hkb⟩
  rcases h3b with ⟨k3, hk3⟩
  have h_ub_zero : u.b = 0 := by
    by_contra hne
    have h_ub_pm : u.b = 1 ∨ u.b = -1 := by omega
    rcases h_ub_pm with h1 | h1
    · apply hca
      refine ⟨k3 - u.a * kb + kb, ?_⟩
      rw [h1, hkb] at hαb; linarith
    · apply hca
      refine ⟨-k3 + u.a * kb + kb, ?_⟩
      rw [h1, hkb] at hαb; linarith
  have h_ua_pm : u.a = 1 ∨ u.a = -1 := by
    simp only [eNorm, h_ub_zero] at hu
    have hfac : (u.a - 1) * (u.a + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; omega
    · right; omega
  rcases h_ua_pm with h1 | h1
  · refine ⟨γ, ?_⟩
    rw [hα, eis_eq_iff]
    simp only [eMul, h1, h_ub_zero]; constructor <;> ring
  · refine ⟨eNeg γ, ?_⟩
    rw [hα, eis_eq_iff]
    simp only [eMul, eCube, eNeg, h1, h_ub_zero]; constructor <;> ring

private lemma eCube_params {u v y : ℤ} (hy : 0 < y)
    (heq : u ^ 2 + 3 * v ^ 2 = 4 * y ^ 3)
    (h3v : (3 : ℤ) ∣ v) (h2y : ¬ (2 : ℤ) ∣ y) (h3y : ¬ (3 : ℤ) ∣ y)
    (hcop_uv : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v)) :
    ∃ m n : ℤ, 4 * y = m ^ 2 + 3 * n ^ 2 ∧
      4 * u = m * (m ^ 2 - 9 * n ^ 2) ∧ 4 * v = 3 * n * (m ^ 2 - n ^ 2) := by
  have huv_even : (2 : ℤ) ∣ u + v := by
    have hdec : ∀ a b : ZMod 2, a ^ 2 + 3 * b ^ 2 = 0 → a + b = 0 := by decide
    have h2 : (2 : ℤ) ∣ u ^ 2 + 3 * v ^ 2 := ⟨2 * y ^ 3, by linarith⟩
    have hz : ((u ^ 2 + 3 * v ^ 2 : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (u ^ 2 + 3 * v ^ 2) 2).mpr h2
    push_cast at hz
    have hsum := hdec (u : ZMod 2) (v : ZMod 2) hz
    have hsum' : ((u + v : ℤ) : ZMod 2) = 0 := by push_cast; exact hsum
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (u + v) 2).mp hsum'
  obtain ⟨a, ha⟩ := huv_even
  let α : Eis := ⟨a, v⟩
  have h2ab : 2 * α.a - α.b = u := by change 2 * a - v = u; omega
  have hnorm : eNorm α = y ^ 3 := by
    have h4 : 4 * eNorm α = (2 * α.a - α.b) ^ 2 + 3 * α.b ^ 2 := by
      simp only [eNorm]; ring
    rw [h2ab] at h4
    change 4 * eNorm α = u ^ 2 + 3 * v ^ 2 at h4
    linarith
  have hgcd_ab : Int.gcd α.a α.b = 1 := by
    by_contra hne
    let d := Int.gcd α.a α.b
    have hd_pos : 0 < d := by
      have : α.a ≠ 0 ∨ α.b ≠ 0 := by
        by_contra h0
        push Not at h0
        have h0n : eNorm α = 0 := by simp [eNorm, h0.1, h0.2]
        have hy3 : 0 < y ^ 3 := pow_pos hy 3
        linarith
      exact Int.gcd_pos_iff.mpr this
    have hd2 : 2 ≤ d := by omega
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hpa : (p : ℤ) ∣ α.a := dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_left (a := α.a) (b := α.b))
    have hpb : (p : ℤ) ∣ α.b := dvd_trans (Int.ofNat_dvd.mpr hpd) (Int.gcd_dvd_right (a := α.a) (b := α.b))
    have hpn : (p : ℤ) ∣ y ^ 3 := by
      rw [← hnorm]
      rcases hpa with ⟨ka, hka⟩
      rcases hpb with ⟨kb, hkb⟩
      refine ⟨(p : ℤ) * (ka ^ 2 - ka * kb + kb ^ 2), ?_⟩
      simp only [eNorm, hka, hkb]; ring
    have hpy : (p : ℤ) ∣ y := (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hpn
    have hp2 : p ≠ 2 := fun h => h2y (by simpa [h] using hpy)
    have hp3 : p ≠ 3 := fun h => h3y (by simpa [h] using hpy)
    have hpu : (p : ℤ) ∣ u := by
      rw [← h2ab]
      exact dvd_sub (dvd_mul_of_dvd_right hpa 2) hpb
    exact hcop_uv p hp hp2 hp3 ⟨hpu, hpb⟩
  have hcop_α : eCoprime α (eConj α) := by
    obtain ⟨g, s, t, hga, hgc, hgst⟩ := eBezout α (eConj α)
    have hg_u : eDvd g (eInt u) := by
      have hsum : eAdd α (eConj α) = eInt u := by
        rw [eis_eq_iff]; simp only [eAdd, eConj, eInt]; constructor <;> omega
      rw [← hsum]
      exact eDvd_add hga hgc
    have hg_3v : eDvd g (eInt (3 * v)) := by
      have hdiff : eMul (eSub α (eConj α)) ⟨1, 2⟩ = eInt (-3 * v) := by
        rw [eis_eq_iff]; simp only [eMul, eSub, eConj, eInt, α]; constructor <;> ring
      have h1 : eDvd g (eInt (-3 * v)) := by
        rw [← hdiff]
        exact eDvd_mul_right ⟨1, 2⟩ (eDvd_sub hga hgc)
      have h2 : eMul (eInt (-1)) (eInt (-3 * v)) = eInt (3 * v) := by
        rw [eis_eq_iff]; simp only [eMul, eInt]; constructor <;> ring
      rw [← h2]
      exact eDvd_mul_left (eInt (-1)) h1
    have hg_6a : eDvd g (eInt (6 * α.a)) := by
      have h1 : eAdd (eMul (eInt 3) (eInt u)) (eInt (3 * v)) = eInt (6 * α.a) := by
        rw [eis_eq_iff]; simp only [eAdd, eMul, eInt]
        constructor
        · rw [← h2ab]; change 3 * (2 * α.a - α.b) - 0 * 0 + 3 * α.b = 6 * α.a; ring
        · ring
      rw [← h1]
      exact eDvd_add (eDvd_mul_left (eInt 3) hg_u) hg_3v
    have hg_6b : eDvd g (eInt (6 * α.b)) := by
      have h1 : eMul (eInt 2) (eInt (3 * v)) = eInt (6 * α.b) := by
        rw [eis_eq_iff]; simp only [eMul, eInt, α]; constructor <;> ring
      rw [← h1]
      exact eDvd_mul_left (eInt 2) hg_3v
    have hbez := Int.gcd_eq_gcd_ab α.a α.b
    rw [hgcd_ab] at hbez
    have hg_6 : eDvd g (eInt 6) := by
      have h1 : eAdd (eMul (eInt (Int.gcdA α.a α.b)) (eInt (6 * α.a)))
          (eMul (eInt (Int.gcdB α.a α.b)) (eInt (6 * α.b))) = eInt 6 := by
        rw [eis_eq_iff]; simp only [eAdd, eMul, eInt]
        constructor
        · push_cast at hbez; linarith
        · ring
      rw [← h1]
      exact eDvd_add (eDvd_mul_left _ hg_6a) (eDvd_mul_left _ hg_6b)
    have hgn_dvd_36 : eNorm g ∣ 36 := by
      have h := eDvd_norm hg_6
      rwa [eNorm_int] at h
    have hgn_dvd_y3 : eNorm g ∣ y ^ 3 := by
      have h := eDvd_norm hga
      rwa [hnorm] at h
    have hgn_pos : 0 < eNorm g := by
      have hne : g ≠ eZero := by
        rintro rfl
        rcases hg_6 with ⟨q, hq⟩
        rw [eMul_zero] at hq
        have := (eis_eq_iff.mp hq).1
        simp [eInt, eZero] at this
      exact eNorm_pos hne
    have hgn_not2 : ¬ (2 : ℤ) ∣ eNorm g := fun h =>
      h2y ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow (dvd_trans h hgn_dvd_y3))
    have hgn_not3 : ¬ (3 : ℤ) ∣ eNorm g := fun h =>
      h3y ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow (dvd_trans h hgn_dvd_y3))
    have hgn_one : eNorm g = 1 := by
      have hle : eNorm g ≤ 36 := Int.le_of_dvd (by omega) hgn_dvd_36
      interval_cases h : eNorm g <;> omega
    refine ⟨eMul (eConj g) s, eMul (eConj g) t, ?_⟩
    have hmul : eAdd (eMul (eMul (eConj g) s) α) (eMul (eMul (eConj g) t) (eConj α)) =
        eMul (eConj g) g := by
      rw [hgst, eMul_add, eMul_assoc, eMul_assoc]
    rw [hmul, eMul_comm, eUnit_inv hgn_one]
  obtain ⟨unit, γ0, hunit, hα_eq⟩ := eCube_of_norm_cube_aux y.natAbs α y hy rfl hnorm hcop_α
  have h3n : ¬ (3 : ℤ) ∣ eNorm α := by
    rw [hnorm]
    intro h3
    exact h3y ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h3)
  obtain ⟨γ, hγ⟩ := eUnit_elim hunit hα_eq h3v h3n
  refine ⟨2 * γ.a - γ.b, γ.b, ?_, ?_, ?_⟩
  · have hgn : eNorm γ = y := by
      have h1 : (eNorm γ) ^ 3 = y ^ 3 := by
        rw [← hnorm, hγ, eCube, eNorm_mul, eNorm_mul]; ring
      have hsub : (eNorm γ - y) * ((eNorm γ) ^ 2 + eNorm γ * y + y ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h | h
      · linarith
      · exfalso; nlinarith [sq_nonneg (2 * eNorm γ + y), sq_pos_of_pos hy]
    rw [← hgn]; simp only [eNorm]; ring
  · have ha_eq : α.a = (eCube γ).a := congrArg Eis.a hγ
    have hb_eq : α.b = (eCube γ).b := congrArg Eis.b hγ
    rw [← h2ab, ha_eq, hb_eq]
    simp only [eCube, eMul]; ring
  · have hb_eq : v = (eCube γ).b := congrArg Eis.b hγ
    rw [hb_eq]
    simp only [eCube, eMul]; ring

private lemma coprime_cube_split_aux : ∀ m : ℕ, ∀ x y d : ℤ,
    0 < x → 0 < y → 0 < d → d.natAbs = m → x * y = d ^ 3 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) →
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ x = a ^ 3 ∧ y = b ^ 3 ∧ a * b = d := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x y d hx hy hd hm hmul hcop
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨1, 1, by omega, by omega, by nlinarith, by nlinarith, by omega⟩
    · have hm2 : 2 ≤ m := by omega
      let p : ℕ := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      have hpd : (p : ℤ) ∣ d := by
        rw [← Int.natAbs_dvd_natAbs, hm]; simpa using hpm
      have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      obtain ⟨d', hd'⟩ := hpd
      have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
      have hd'_pos : 0 < d' := by nlinarith
      have hp_dvd_xy : (p : ℤ) ∣ x * y := by
        rw [hmul, hd']; exact ⟨(p : ℤ) ^ 2 * d' ^ 3, by ring⟩
      have hd'_lt : d'.natAbs < m := by
        have hp2 : 2 ≤ p := hp.two_le
        have : m = p * d'.natAbs := by rw [← hm, hd', Int.natAbs_mul]; simp
        nlinarith
      rcases hp_int.dvd_or_dvd hp_dvd_xy with hpx | hpy
      · have hpy_not : ¬ (p : ℤ) ∣ y := fun h => hcop p hp ⟨hpx, h⟩
        have hp3_dvd_x : (p : ℤ) ^ 3 ∣ x := by
          have hcop_py : IsCoprime ((p : ℤ) ^ 3) y :=
            ((hp_int.coprime_iff_not_dvd).mpr hpy_not).pow_left
          have hdiv : (p : ℤ) ^ 3 ∣ x * y := by rw [hmul, hd']; exact ⟨d' ^ 3, by ring⟩
          exact hcop_py.dvd_of_dvd_mul_right hdiv
        obtain ⟨x', hx'⟩ := hp3_dvd_x
        have hp3_pos : (0 : ℤ) < (p : ℤ) ^ 3 := pow_pos hp_pos 3
        have hx'_pos : 0 < x' := by nlinarith
        have hmul' : x' * y = d' ^ 3 := by
          have : (p : ℤ) ^ 3 * (x' * y) = (p : ℤ) ^ 3 * d' ^ 3 := by
            calc (p : ℤ) ^ 3 * (x' * y) = x * y := by rw [hx']; ring
              _ = d ^ 3 := hmul
              _ = (p : ℤ) ^ 3 * d' ^ 3 := by rw [hd']; ring
          nlinarith
        have hcop' : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ∣ x' ∧ (q : ℤ) ∣ y) := by
          intro q hq ⟨hqx', hqy⟩
          exact hcop q hq ⟨dvd_trans hqx' ⟨(p : ℤ) ^ 3, by rw [hx', mul_comm]⟩, hqy⟩
        obtain ⟨a', b', ha', hb', hxa', hyb', hab'⟩ := ih d'.natAbs hd'_lt x' y d' hx'_pos hy hd'_pos rfl hmul' hcop'
        exact ⟨p * a', b', mul_pos hp_pos ha', hb', by rw [hx', hxa']; ring, hyb', by rw [hd', ← hab']; ring⟩
      · have hpx_not : ¬ (p : ℤ) ∣ x := fun h => hcop p hp ⟨h, hpy⟩
        have hp3_dvd_y : (p : ℤ) ^ 3 ∣ y := by
          have hcop_px : IsCoprime ((p : ℤ) ^ 3) x :=
            ((hp_int.coprime_iff_not_dvd).mpr hpx_not).pow_left
          have hdiv : (p : ℤ) ^ 3 ∣ y * x := by rw [mul_comm, hmul, hd']; exact ⟨d' ^ 3, by ring⟩
          exact hcop_px.dvd_of_dvd_mul_right hdiv
        obtain ⟨y', hy'⟩ := hp3_dvd_y
        have hp3_pos : (0 : ℤ) < (p : ℤ) ^ 3 := pow_pos hp_pos 3
        have hy'_pos : 0 < y' := by nlinarith
        have hmul' : x * y' = d' ^ 3 := by
          have : (p : ℤ) ^ 3 * (x * y') = (p : ℤ) ^ 3 * d' ^ 3 := by
            calc (p : ℤ) ^ 3 * (x * y') = x * y := by rw [hy']; ring
              _ = d ^ 3 := hmul
              _ = (p : ℤ) ^ 3 * d' ^ 3 := by rw [hd']; ring
          nlinarith
        have hcop' : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ∣ x ∧ (q : ℤ) ∣ y') := by
          intro q hq ⟨hqx, hqy'⟩
          exact hcop q hq ⟨hqx, dvd_trans hqy' ⟨(p : ℤ) ^ 3, by rw [hy', mul_comm]⟩⟩
        obtain ⟨a', b', ha', hb', hxa', hyb', hab'⟩ := ih d'.natAbs hd'_lt x y' d' hx hy'_pos hd'_pos rfl hmul' hcop'
        exact ⟨a', p * b', ha', mul_pos hp_pos hb', hxa', by rw [hy', hyb']; ring, by rw [hd', ← hab']; ring⟩

private lemma coprime_cube_split {x y d : ℤ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (hmul : x * y = d ^ 3) (hcop : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ x = a ^ 3 ∧ y = b ^ 3 ∧ a * b = d :=
  coprime_cube_split_aux d.natAbs x y d hx hy hd rfl hmul hcop

private lemma extract_25_cube_aux : ∀ m : ℕ, ∀ n : ℤ, n ≠ 0 → n.natAbs = m →
    ∃ (a b : ℕ) (s : ℤ), a < 3 ∧ b < 3 ∧ s ≠ 0 ∧ ¬ (2 : ℤ) ∣ s ∧ ¬ (5 : ℤ) ∣ s ∧
      ∃ r : ℤ, r ≠ 0 ∧ n = 2 ^ a * 5 ^ b * s * r ^ 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hn hm
    by_cases h2 : (2 : ℤ) ∣ n
    · obtain ⟨n', hn'⟩ := h2
      have hn'_ne : n' ≠ 0 := fun h => hn (by simp [hn', h])
      have hlt : n'.natAbs < m := by
        have : m = 2 * n'.natAbs := by rw [← hm, hn', Int.natAbs_mul]; simp
        have : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'_ne
        omega
      obtain ⟨a, b, s, ha, hb, hs, h2s, h5s, r, hr, heq⟩ := ih n'.natAbs hlt n' hn'_ne rfl
      by_cases ha2 : a + 1 < 3
      · refine ⟨a + 1, b, s, ha2, hb, hs, h2s, h5s, r, hr, ?_⟩
        rw [hn', heq]; ring
      · have ha_eq : a = 2 := by omega
        refine ⟨0, b, s, by omega, hb, hs, h2s, h5s, 2 * r, by omega, ?_⟩
        rw [hn', heq, ha_eq]; ring
    · by_cases h5 : (5 : ℤ) ∣ n
      · obtain ⟨n', hn'⟩ := h5
        have hn'_ne : n' ≠ 0 := fun h => hn (by simp [hn', h])
        have hlt : n'.natAbs < m := by
          have : m = 5 * n'.natAbs := by rw [← hm, hn', Int.natAbs_mul]; simp
          have : 0 < n'.natAbs := Int.natAbs_pos.mpr hn'_ne
          omega
        obtain ⟨a, b, s, ha, hb, hs, h2s, h5s, r, hr, heq⟩ := ih n'.natAbs hlt n' hn'_ne rfl
        by_cases hb2 : b + 1 < 3
        · refine ⟨a, b + 1, s, ha, hb2, hs, h2s, h5s, r, hr, ?_⟩
          rw [hn', heq]; ring
        · have hb_eq : b = 2 := by omega
          refine ⟨a, 0, s, ha, by omega, hs, h2s, h5s, 5 * r, by omega, ?_⟩
          rw [hn', heq, hb_eq]; ring
      · exact ⟨0, 0, n, by omega, by omega, hn, h2, h5, 1, by omega, by ring⟩

private lemma cases_25 (a1 a2 b1 b2 : ℕ) (ha1 : a1 < 3) (ha2 : a2 < 3)
    (hb1 : b1 < 3) (hb2 : b2 < 3)
    (ha : a1 + a2 = 0 ∨ a1 + a2 = 3) (hb : b1 + b2 = 0 ∨ b1 + b2 = 3) :
    let c : ℤ := 2 ^ a1 * 5 ^ b1
    let c' : ℤ := 2 ^ a2 * 5 ^ b2
    let k : ℤ := (if a1 + a2 = 0 then 1 else 2) * (if b1 + b2 = 0 then 1 else 5)
    (c = 1 ∧ c' = 1 ∧ k = 1) ∨ (c = 2 ∧ c' = 4 ∧ k = 2) ∨ (c = 4 ∧ c' = 2 ∧ k = 2) ∨
    (c = 5 ∧ c' = 25 ∧ k = 5) ∨ (c = 25 ∧ c' = 5 ∧ k = 5) ∨
    (c = 10 ∧ c' = 100 ∧ k = 10) ∨ (c = 100 ∧ c' = 10 ∧ k = 10) ∨
    (c = 20 ∧ c' = 50 ∧ k = 10) ∨ (c = 50 ∧ c' = 20 ∧ k = 10) := by
  interval_cases a1 <;> interval_cases a2 <;> interval_cases b1 <;> interval_cases b2 <;>
    simp_all

private lemma int_mul_cube_25 {U V A : ℤ} (hU : U ≠ 0) (hV : V ≠ 0)
    (hmul : U * V = -A ^ 3)
    (hcop : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ¬ ((p : ℤ) ∣ U ∧ (p : ℤ) ∣ V)) :
    ∃ (c c' k r w : ℤ),
      ((c = 1 ∧ c' = 1 ∧ k = 1) ∨ (c = 2 ∧ c' = 4 ∧ k = 2) ∨ (c = 4 ∧ c' = 2 ∧ k = 2) ∨
       (c = 5 ∧ c' = 25 ∧ k = 5) ∨ (c = 25 ∧ c' = 5 ∧ k = 5) ∨
       (c = 10 ∧ c' = 100 ∧ k = 10) ∨ (c = 100 ∧ c' = 10 ∧ k = 10) ∨
       (c = 20 ∧ c' = 50 ∧ k = 10) ∨ (c = 50 ∧ c' = 20 ∧ k = 10)) ∧
      U = c * r ^ 3 ∧ V = c' * w ^ 3 ∧ A = -k * r * w ∧ r ≠ 0 ∧ w ≠ 0 := by
  obtain ⟨a1, b1, s1, ha1, hb1, hs1, h2s1, h5s1, r1, hr1, hUeq⟩ :=
    extract_25_cube_aux U.natAbs U hU rfl
  obtain ⟨a2, b2, s2, ha2, hb2, hs2, h2s2, h5s2, w1, hw1, hVeq⟩ :=
    extract_25_cube_aux V.natAbs V hV rfl
  have hmul' : (2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) * (s1 * s2) * (r1 * w1) ^ 3 = -A ^ 3 := by
    calc (2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) * (s1 * s2) * (r1 * w1) ^ 3
        = U * V := by rw [hUeq, hVeq]; ring
      _ = -A ^ 3 := hmul
  have hcop_s : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ s1.natAbs ∧ (p : ℤ) ∣ s2.natAbs) := by
    intro p hp ⟨hp1, hp2⟩
    have h1 : (p : ℤ) ∣ s1 := Int.dvd_natAbs.mp hp1
    have h2 : (p : ℤ) ∣ s2 := Int.dvd_natAbs.mp hp2
    have hp2' : p ≠ 2 := fun h => h2s1 (by simpa [h] using h1)
    have hp5' : p ≠ 5 := fun h => h5s1 (by simpa [h] using h1)
    have hU' : (p : ℤ) ∣ U := by rw [hUeq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _
    have hV' : (p : ℤ) ∣ V := by rw [hVeq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
    exact hcop p hp hp2' hp5' ⟨hU', hV'⟩
  have hrw_dvd : r1 * w1 ∣ A := by
    have hdiv : (r1 * w1) ^ 3 ∣ A ^ 3 := by
      refine ⟨-((2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) * (s1 * s2)), ?_⟩
      linarith
    exact (Int.pow_dvd_pow_iff (by omega : 3 ≠ 0)).mp hdiv
  obtain ⟨A1, hA1⟩ := hrw_dvd
  have hmul2 : (2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) * (s1 * s2) = -A1 ^ 3 := by
    have hrw3 : (r1 * w1) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero hr1 hw1)
    have : (2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) * (s1 * s2) * (r1 * w1) ^ 3 =
        (-A1 ^ 3) * (r1 * w1) ^ 3 := by
      rw [hmul', hA1]; ring
    exact mul_right_cancel₀ hrw3 this
  have h2_s12 : ¬ (2 : ℤ) ∣ s1 * s2 := fun h => by
    have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    rcases hp2.dvd_or_dvd h with h1 | h2
    · exact h2s1 h1
    · exact h2s2 h2
  have h5_s12 : ¬ (5 : ℤ) ∣ s1 * s2 := fun h => by
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    rcases hp5.dvd_or_dvd h with h1 | h2
    · exact h5s1 h1
    · exact h5s2 h2
  have ha_mod : a1 + a2 = 0 ∨ a1 + a2 = 3 := by
    have hpow2 : ∀ k : ℕ, (2 : ℤ) ^ k ∣ A1 ^ 3 → ¬ (2 : ℤ) ^ (k + 1) ∣ A1 ^ 3 → k % 3 = 0 := by
      intro k hk1 hk2
      have hdiv : 2 ^ k ∣ A1.natAbs ^ 3 := by
        rw [← Int.natAbs_dvd_natAbs] at hk1; simpa using hk1
      have hndiv : ¬ 2 ^ (k + 1) ∣ A1.natAbs ^ 3 := by
        intro h; apply hk2; rw [← Int.natAbs_dvd_natAbs]; simpa using h
      have hA1_ne : A1.natAbs ≠ 0 := by
        intro h0
        have : A1 = 0 := Int.natAbs_eq_zero.mp h0
        have : (2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) * (s1 * s2) = 0 := by rw [hmul2, this]; ring
        have hpos : (2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) ≠ 0 := by positivity
        exact mul_ne_zero hs1 hs2 ((mul_eq_zero.mp this).resolve_left hpos)
      have hfac := Nat.factorization_le_iff_dvd (by positivity) (pow_ne_zero 3 hA1_ne) |>.mpr hdiv 2
      have hfac2 : ¬ k + 1 ≤ (A1.natAbs ^ 3).factorization 2 := fun h =>
        hndiv (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.ordProj_dvd _ 2))
      rw [Nat.Prime.factorization_pow Nat.prime_two] at hfac
      rw [Nat.factorization_pow] at hfac hfac2
      simp only [Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul] at hfac hfac2
      omega
    have hk1 : (2 : ℤ) ^ (a1 + a2) ∣ A1 ^ 3 := by
      refine ⟨-(5 ^ (b1 + b2) * (s1 * s2)), ?_⟩; linarith
    have hk2 : ¬ (2 : ℤ) ^ (a1 + a2 + 1) ∣ A1 ^ 3 := by
      intro ⟨q, hq⟩
      have h2eq : (2 : ℤ) ^ (a1 + a2) * (5 ^ (b1 + b2) * (s1 * s2)) =
          (2 : ℤ) ^ (a1 + a2) * (-(2 * q)) := by
        calc (2 : ℤ) ^ (a1 + a2) * (5 ^ (b1 + b2) * (s1 * s2)) = -A1 ^ 3 := by
              rw [← hmul2]; ring
          _ = (2 : ℤ) ^ (a1 + a2) * (-(2 * q)) := by rw [hq]; ring
      have hcancel : 5 ^ (b1 + b2) * (s1 * s2) = -(2 * q) :=
        mul_left_cancel₀ (by positivity) h2eq
      have h2div : (2 : ℤ) ∣ 5 ^ (b1 + b2) * (s1 * s2) := ⟨-q, by linarith⟩
      have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      rcases hp2.dvd_or_dvd h2div with h5 | hs
      · have h25 : (2 : ℤ) ∣ 5 := hp2.dvd_of_dvd_pow h5
        omega
      · exact h2_s12 hs
    have := hpow2 (a1 + a2) hk1 hk2
    omega
  have hb_mod : b1 + b2 = 0 ∨ b1 + b2 = 3 := by
    have hpow5 : ∀ k : ℕ, (5 : ℤ) ^ k ∣ A1 ^ 3 → ¬ (5 : ℤ) ^ (k + 1) ∣ A1 ^ 3 → k % 3 = 0 := by
      intro k hk1 hk2
      have hdiv : 5 ^ k ∣ A1.natAbs ^ 3 := by
        rw [← Int.natAbs_dvd_natAbs] at hk1; simpa using hk1
      have hndiv : ¬ 5 ^ (k + 1) ∣ A1.natAbs ^ 3 := by
        intro h; apply hk2; rw [← Int.natAbs_dvd_natAbs]; simpa using h
      have hA1_ne : A1.natAbs ≠ 0 := by
        intro h0
        have : A1 = 0 := Int.natAbs_eq_zero.mp h0
        have : (2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) * (s1 * s2) = 0 := by rw [hmul2, this]; ring
        have hpos : (2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) ≠ 0 := by positivity
        exact mul_ne_zero hs1 hs2 ((mul_eq_zero.mp this).resolve_left hpos)
      have hfac := Nat.factorization_le_iff_dvd (by positivity) (pow_ne_zero 3 hA1_ne) |>.mpr hdiv 5
      have hfac2 : ¬ k + 1 ≤ (A1.natAbs ^ 3).factorization 5 := fun h =>
        hndiv (Nat.dvd_trans (Nat.pow_dvd_pow 5 h) (Nat.ordProj_dvd _ 5))
      rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 5)] at hfac
      rw [Nat.factorization_pow] at hfac hfac2
      simp only [Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul] at hfac hfac2
      omega
    have hk1 : (5 : ℤ) ^ (b1 + b2) ∣ A1 ^ 3 := by
      refine ⟨-((2 : ℤ) ^ (a1 + a2) * (s1 * s2)), ?_⟩; linarith
    have hk2 : ¬ (5 : ℤ) ^ (b1 + b2 + 1) ∣ A1 ^ 3 := by
      intro ⟨q, hq⟩
      have h5eq : (5 : ℤ) ^ (b1 + b2) * ((2 : ℤ) ^ (a1 + a2) * (s1 * s2)) =
          (5 : ℤ) ^ (b1 + b2) * (-(5 * q)) := by
        calc (5 : ℤ) ^ (b1 + b2) * ((2 : ℤ) ^ (a1 + a2) * (s1 * s2)) = -A1 ^ 3 := by
              rw [← hmul2]; ring
          _ = (5 : ℤ) ^ (b1 + b2) * (-(5 * q)) := by rw [hq]; ring
      have hcancel : (2 : ℤ) ^ (a1 + a2) * (s1 * s2) = -(5 * q) :=
        mul_left_cancel₀ (by positivity) h5eq
      have h5div : (5 : ℤ) ∣ (2 : ℤ) ^ (a1 + a2) * (s1 * s2) := ⟨-q, by linarith⟩
      have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      rcases hp5.dvd_or_dvd h5div with h2 | hs
      · have h52 : (5 : ℤ) ∣ 2 := hp5.dvd_of_dvd_pow h2
        omega
      · exact h5_s12 hs
    have := hpow5 (b1 + b2) hk1 hk2
    omega
  let k2 : ℤ := if a1 + a2 = 0 then 1 else 2
  let k5 : ℤ := if b1 + b2 = 0 then 1 else 5
  have hk2_pow : (2 : ℤ) ^ (a1 + a2) = k2 ^ 3 := by
    rcases ha_mod with h0 | h3
    · simp [k2, h0]
    · simp [k2, h3]
  have hk5_pow : (5 : ℤ) ^ (b1 + b2) = k5 ^ 3 := by
    rcases hb_mod with h0 | h3
    · simp [k5, h0]
    · simp [k5, h3]
  have hk_dvd : k2 * k5 ∣ A1 := by
    have hdiv : (k2 * k5) ^ 3 ∣ A1 ^ 3 := by
      refine ⟨-(s1 * s2), ?_⟩
      have hA1c : A1 ^ 3 = -((2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) * (s1 * s2)) := by linarith
      rw [hA1c, hk2_pow, hk5_pow]; ring
    exact (Int.pow_dvd_pow_iff (by omega : 3 ≠ 0)).mp hdiv
  obtain ⟨A2, hA2⟩ := hk_dvd
  have hs12_eq : s1 * s2 = -A2 ^ 3 := by
    have hk3 : (k2 * k5) ^ 3 ≠ 0 := by
      have hk2_ne : k2 ≠ 0 := by rcases ha_mod with h0 | h3 <;> [simp [k2, h0]; simp [k2, h3]]
      have hk5_ne : k5 ≠ 0 := by rcases hb_mod with h0 | h3 <;> [simp [k5, h0]; simp [k5, h3]]
      exact pow_ne_zero 3 (mul_ne_zero hk2_ne hk5_ne)
    have : (k2 * k5) ^ 3 * (s1 * s2) = (k2 * k5) ^ 3 * (-A2 ^ 3) := by
      calc (k2 * k5) ^ 3 * (s1 * s2) = (2 : ℤ) ^ (a1 + a2) * 5 ^ (b1 + b2) * (s1 * s2) := by
            rw [hk2_pow, hk5_pow]; ring
        _ = -A1 ^ 3 := hmul2
        _ = (k2 * k5) ^ 3 * (-A2 ^ 3) := by rw [hA2]; ring
    exact mul_left_cancel₀ hk3 this
  have hA2_ne : A2 ≠ 0 := by
    intro h0; rw [h0] at hs12_eq; exact mul_ne_zero hs1 hs2 (by simpa using hs12_eq)
  have hA2_pos : 0 < (A2.natAbs : ℤ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hA2_ne)
  have hnat_mul : (s1.natAbs : ℤ) * (s2.natAbs : ℤ) = (A2.natAbs : ℤ) ^ 3 := by
    have h1 := congrArg (fun z : ℤ => (z.natAbs : ℤ)) hs12_eq
    simpa [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_pow] using h1
  obtain ⟨u1, v1, hu1, hv1, hs1_abs, hs2_abs, huv_abs⟩ := coprime_cube_split
    (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hs1))
    (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hs2))
    hA2_pos hnat_mul hcop_s
  let u1s : ℤ := if 0 < s1 then u1 else -u1
  let v1s : ℤ := if 0 < s2 then v1 else -v1
  have hs1_eq : s1 = u1s ^ 3 := by
    dsimp only [u1s]
    split_ifs with h
    · have : (s1.natAbs : ℤ) = s1 := Int.natAbs_of_nonneg h.le
      rw [← this, hs1_abs]
    · have : (s1.natAbs : ℤ) = -s1 := Int.ofNat_natAbs_of_nonpos (by omega)
      have : s1 = -(u1 ^ 3) := by linarith
      rw [this]; ring
  have hs2_eq : s2 = v1s ^ 3 := by
    dsimp only [v1s]
    split_ifs with h
    · have : (s2.natAbs : ℤ) = s2 := Int.natAbs_of_nonneg h.le
      rw [← this, hs2_abs]
    · have : (s2.natAbs : ℤ) = -s2 := Int.ofNat_natAbs_of_nonpos (by omega)
      have : s2 = -(v1 ^ 3) := by linarith
      rw [this]; ring
  have hu1s_ne : u1s ≠ 0 := by dsimp only [u1s]; split_ifs <;> omega
  have hv1s_ne : v1s ≠ 0 := by dsimp only [v1s]; split_ifs <;> omega
  have huv_A2 : u1s * v1s = -A2 := by
    have hcube : (u1s * v1s) ^ 3 = (-A2) ^ 3 := by
      calc (u1s * v1s) ^ 3 = s1 * s2 := by rw [hs1_eq, hs2_eq]; ring
        _ = -A2 ^ 3 := hs12_eq
        _ = (-A2) ^ 3 := by ring
    have hsub : (u1s * v1s - (-A2)) * ((u1s * v1s) ^ 2 + (u1s * v1s) * (-A2) + (-A2) ^ 2) = 0 := by
      linarith
    rcases mul_eq_zero.mp hsub with h | h
    · linarith
    · exfalso
      have hsq_pos : 0 < (-A2) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hA2_ne)
      nlinarith [sq_nonneg (2 * (u1s * v1s) + (-A2))]
  refine ⟨2 ^ a1 * 5 ^ b1, 2 ^ a2 * 5 ^ b2, k2 * k5, u1s * r1, v1s * w1, ?_, ?_, ?_, ?_,
    mul_ne_zero hu1s_ne hr1, mul_ne_zero hv1s_ne hw1⟩
  · exact cases_25 a1 a2 b1 b2 ha1 ha2 hb1 hb2 ha_mod hb_mod
  · rw [hUeq, hs1_eq]; ring
  · rw [hVeq, hs2_eq]; ring
  · rw [hA1, hA2]
    calc r1 * w1 * (k2 * k5 * A2) = -(k2 * k5) * (u1s * r1) * (v1s * w1) := by
          have : A2 = -(u1s * v1s) := by linarith
          rw [this]; ring

private lemma no_mod16_2_4 {r w D : ℤ} (hprim : ¬ ((2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ w ∧ (2 : ℤ) ∣ D))
    (heq : 2 * r ^ 3 + 4 * w ^ 3 + 20 * r * w * D = 40 * D ^ 3) : False := by
  have h1 : r ^ 3 + 2 * w ^ 3 + 10 * r * w * D = 20 * D ^ 3 := by linarith
  have h2r : (2 : ℤ) ∣ r := by
    have : (2 : ℤ) ∣ r ^ 3 := ⟨10 * D ^ 3 - w ^ 3 - 5 * r * w * D, by linarith⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow this
  obtain ⟨r', rfl⟩ := h2r
  have h2 : 4 * r' ^ 3 + w ^ 3 + 10 * r' * w * D = 10 * D ^ 3 := by linarith
  have h2w : (2 : ℤ) ∣ w := by
    have : (2 : ℤ) ∣ w ^ 3 := ⟨5 * D ^ 3 - 2 * r' ^ 3 - 5 * r' * w * D, by linarith⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow this
  obtain ⟨w', rfl⟩ := h2w
  have h3 : 2 * r' ^ 3 + 4 * w' ^ 3 + 10 * r' * w' * D = 5 * D ^ 3 := by linarith
  have h2D : (2 : ℤ) ∣ D := by
    have : (2 : ℤ) ∣ D ^ 3 := ⟨r' ^ 3 + 2 * w' ^ 3 + 5 * r' * w' * D - 2 * D ^ 3, by linarith⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow this
  exact hprim ⟨⟨r', by ring⟩, ⟨w', by ring⟩, h2D⟩

private lemma no_mod16_10_100 {r w D : ℤ} (hprim : ¬ ((2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ w ∧ (2 : ℤ) ∣ D))
    (heq : 10 * r ^ 3 + 100 * w ^ 3 + 100 * r * w * D = 40 * D ^ 3) : False := by
  have h1 : r ^ 3 + 10 * w ^ 3 + 10 * r * w * D = 4 * D ^ 3 := by linarith
  have h2r : (2 : ℤ) ∣ r := by
    have : (2 : ℤ) ∣ r ^ 3 := ⟨2 * D ^ 3 - 5 * w ^ 3 - 5 * r * w * D, by linarith⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow this
  obtain ⟨r', rfl⟩ := h2r
  have h2 : 4 * r' ^ 3 + 5 * w ^ 3 + 10 * r' * w * D = 2 * D ^ 3 := by linarith
  have h2w : (2 : ℤ) ∣ w := by
    have : (2 : ℤ) ∣ w ^ 3 := ⟨D ^ 3 - 2 * r' ^ 3 - 2 * w ^ 3 - 5 * r' * w * D, by linarith⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow this
  obtain ⟨w', rfl⟩ := h2w
  have h3 : 2 * r' ^ 3 + 20 * w' ^ 3 + 10 * r' * w' * D = D ^ 3 := by linarith
  have h2D : (2 : ℤ) ∣ D := by
    have : (2 : ℤ) ∣ D ^ 3 := ⟨r' ^ 3 + 10 * w' ^ 3 + 5 * r' * w' * D, by linarith⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow this
  exact hprim ⟨⟨r', by ring⟩, ⟨w', by ring⟩, h2D⟩

private lemma no_mod16_20_50 {r w D : ℤ} (hprim : ¬ ((2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ w ∧ (2 : ℤ) ∣ D))
    (heq : 20 * r ^ 3 + 50 * w ^ 3 + 100 * r * w * D = 40 * D ^ 3) : False := by
  have h1 : 2 * r ^ 3 + 5 * w ^ 3 + 10 * r * w * D = 4 * D ^ 3 := by linarith
  have h2w : (2 : ℤ) ∣ w := by
    have : (2 : ℤ) ∣ w ^ 3 := ⟨2 * D ^ 3 - r ^ 3 - 2 * w ^ 3 - 5 * r * w * D, by linarith⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow this
  obtain ⟨w', rfl⟩ := h2w
  have h2 : r ^ 3 + 20 * w' ^ 3 + 10 * r * w' * D = 2 * D ^ 3 := by linarith
  have h2r : (2 : ℤ) ∣ r := by
    have : (2 : ℤ) ∣ r ^ 3 := ⟨D ^ 3 - 10 * w' ^ 3 - 5 * r * w' * D, by linarith⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow this
  obtain ⟨r', rfl⟩ := h2r
  have h3 : 4 * r' ^ 3 + 10 * w' ^ 3 + 10 * r' * w' * D = D ^ 3 := by linarith
  have h2D : (2 : ℤ) ∣ D := by
    have : (2 : ℤ) ∣ D ^ 3 := ⟨2 * r' ^ 3 + 5 * w' ^ 3 + 5 * r' * w' * D, by linarith⟩
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow this
  exact hprim ⟨⟨r', by ring⟩, ⟨w', by ring⟩, h2D⟩

private lemma strip_two_triple : ∀ m : ℕ, ∀ r w D : ℤ, D ≠ 0 → D.natAbs = m →
    ∃ r' w' D' k : ℤ, 0 < k ∧ r = k * r' ∧ w = k * w' ∧ D = k * D' ∧
      ¬ ((2 : ℤ) ∣ r' ∧ (2 : ℤ) ∣ w' ∧ (2 : ℤ) ∣ D') := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro r w D hD hm
    by_cases h2 : (2 : ℤ) ∣ r ∧ (2 : ℤ) ∣ w ∧ (2 : ℤ) ∣ D
    · obtain ⟨⟨r1, hr1⟩, ⟨w1, hw1⟩, ⟨D1, hD1⟩⟩ := h2
      have hD1_ne : D1 ≠ 0 := fun h => hD (by simp [hD1, h])
      have hlt : D1.natAbs < m := by
        have : m = 2 * D1.natAbs := by rw [← hm, hD1, Int.natAbs_mul]; simp
        have : 0 < D1.natAbs := Int.natAbs_pos.mpr hD1_ne
        omega
      obtain ⟨r', w', D', k, hk, hr', hw', hD', hprim⟩ := ih D1.natAbs hlt r1 w1 D1 hD1_ne rfl
      refine ⟨r', w', D', 2 * k, by omega, ?_, ?_, ?_, hprim⟩
      · rw [hr1, hr']; ring
      · rw [hw1, hw']; ring
      · rw [hD1, hD']; ring
    · exact ⟨r, w, D, 1, by omega, by ring, by ring, by ring, h2⟩

private lemma C1_of_E {A D B : ℤ} (hD : 0 < D) (hA : A ≠ 0) (hgcd : Int.gcd A D = 1)
    (heq : B ^ 2 = A ^ 3 + (5 * A * D + 20 * D ^ 3) ^ 2) :
    ∃ r w D' : ℤ, 0 < D' ∧ r ≠ 0 ∧ w ≠ 0 ∧
      r ^ 3 + w ^ 3 + 10 * r * w * D' = 40 * D' ^ 3 ∧
      (D' = D ∨ 5 * D' ≤ |A|) := by
  let U := 20 * D ^ 3 + 5 * A * D - B
  let V := 20 * D ^ 3 + 5 * A * D + B
  have hUV : U * V = -A ^ 3 := by dsimp only [U, V]; linarith
  have hU_ne : U ≠ 0 := fun h => hA (by have : A ^ 3 = 0 := by rw [h] at hUV; linarith
                                        exact eq_zero_of_pow_eq_zero this)
  have hV_ne : V ≠ 0 := fun h => hA (by have : A ^ 3 = 0 := by rw [h] at hUV; linarith
                                        exact eq_zero_of_pow_eq_zero this)
  have hcop : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ¬ ((p : ℤ) ∣ U ∧ (p : ℤ) ∣ V) := by
    intro p hp hp2 hp5 ⟨hpU, hpV⟩
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpA3 : (p : ℤ) ∣ A ^ 3 := by
      have : (p : ℤ) ∣ U * V := dvd_mul_of_dvd_left hpU V
      rw [hUV] at this
      exact dvd_neg.mp this
    have hpA : (p : ℤ) ∣ A := hp_int.dvd_of_dvd_pow hpA3
    have hsum : U + V = 10 * D * (4 * D ^ 2 + A) := by dsimp only [U, V]; ring
    have hp40D3 : (p : ℤ) ∣ 40 * D ^ 3 := by
      have h1 : (p : ℤ) ∣ U + V := dvd_add hpU hpV
      rw [hsum] at h1
      have h2 : 40 * D ^ 3 = 10 * D * (4 * D ^ 2 + A) - 10 * D * A := by ring
      rw [h2]
      exact dvd_sub h1 (dvd_mul_of_dvd_right hpA _)
    have hpD3 : (p : ℤ) ∣ D ^ 3 := by
      rcases hp_int.dvd_or_dvd hp40D3 with h40 | hD3
      · exfalso
        have h40' : p ∣ 2 ^ 3 * 5 := Int.ofNat_dvd.mp h40
        rcases hp.dvd_mul.mp h40' with h2 | h5
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
        · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)
      · exact hD3
    have hpD : (p : ℤ) ∣ D := hp_int.dvd_of_dvd_pow hpD3
    have hpA_nat : p ∣ A.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hpA
    have hpD_nat : p ∣ D.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hpD
    have hpd : p ∣ Int.gcd A D := Nat.dvd_gcd hpA_nat hpD_nat
    rw [hgcd] at hpd
    exact hp.not_dvd_one hpd
  obtain ⟨c, c', k, r, w, hcases, hUeq, hVeq, hAeq, hr, hw⟩ := int_mul_cube_25 hU_ne hV_ne hUV hcop
  have hmain : c * r ^ 3 + c' * w ^ 3 + 10 * k * r * w * D = 40 * D ^ 3 := by
    have : U + V = 40 * D ^ 3 + 10 * A * D := by dsimp only [U, V]; ring
    rw [hUeq, hVeq, hAeq] at this
    linarith
  have elim2 : ∀ c0 c0' k0 : ℤ,
      ((c0 = 2 ∧ c0' = 4 ∧ k0 = 2) ∨ (c0 = 10 ∧ c0' = 100 ∧ k0 = 10) ∨
       (c0 = 20 ∧ c0' = 50 ∧ k0 = 10)) →
      ∀ r0 w0 : ℤ, c0 * r0 ^ 3 + c0' * w0 ^ 3 + 10 * k0 * r0 * w0 * D = 40 * D ^ 3 → False := by
    intro c0 c0' k0 hc r0 w0 h0
    obtain ⟨r', w', D', s, hs, hr', hw', hD', hprim⟩ := strip_two_triple D.natAbs r0 w0 D hD.ne' rfl
    have hred : c0 * r' ^ 3 + c0' * w' ^ 3 + 10 * k0 * r' * w' * D' = 40 * D' ^ 3 := by
      have : s ^ 3 * (c0 * r' ^ 3 + c0' * w' ^ 3 + 10 * k0 * r' * w' * D') =
          s ^ 3 * (40 * D' ^ 3) := by
        calc s ^ 3 * (c0 * r' ^ 3 + c0' * w' ^ 3 + 10 * k0 * r' * w' * D')
            = c0 * r0 ^ 3 + c0' * w0 ^ 3 + 10 * k0 * r0 * w0 * D := by rw [hr', hw', hD']; ring
          _ = 40 * D ^ 3 := h0
          _ = s ^ 3 * (40 * D' ^ 3) := by rw [hD']; ring
      exact mul_left_cancel₀ (by positivity) this
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact no_mod16_2_4 hprim hred
    · exact no_mod16_10_100 hprim hred
    · exact no_mod16_20_50 hprim hred
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨r, w, D, hD, hr, hw, by linarith, Or.inl rfl⟩
  · exact absurd hmain (elim2 2 4 2 (Or.inl ⟨rfl, rfl, rfl⟩) r w)
  · exact absurd (by linarith : 2 * w ^ 3 + 4 * r ^ 3 + 20 * w * r * D = 40 * D ^ 3)
      (elim2 2 4 2 (Or.inl ⟨rfl, rfl, rfl⟩) w r)
  · by_cases hwpos : 0 < w
    · refine ⟨4 * D, -2 * r, w, hwpos, by omega, by omega, by linarith, Or.inr ?_⟩
      have h1 : |A| = 5 * |r| * |w| := by
        rw [hAeq]; simp [abs_mul]
      have hr1 : 1 ≤ |r| := Int.one_le_abs hr
      nlinarith [abs_of_pos hwpos]
    · have hwneg : 0 < -w := by omega
      refine ⟨-4 * D, 2 * r, -w, hwneg, by omega, by omega, by linarith, Or.inr ?_⟩
      have h1 : |A| = 5 * |r| * |w| := by
        rw [hAeq]; simp [abs_mul]
      have hr1 : 1 ≤ |r| := Int.one_le_abs hr
      have hwabs : |w| = -w := abs_of_neg (by omega)
      nlinarith
  · by_cases hrpos : 0 < r
    · refine ⟨4 * D, -2 * w, r, hrpos, by omega, by omega, by linarith, Or.inr ?_⟩
      have h1 : |A| = 5 * |r| * |w| := by
        rw [hAeq]; simp [abs_mul]
      have hw1 : 1 ≤ |w| := Int.one_le_abs hw
      nlinarith [abs_of_pos hrpos]
    · have hrneg : 0 < -r := by omega
      refine ⟨-4 * D, 2 * w, -r, hrneg, by omega, by omega, by linarith, Or.inr ?_⟩
      have h1 : |A| = 5 * |r| * |w| := by
        rw [hAeq]; simp [abs_mul]
      have hw1 : 1 ≤ |w| := Int.one_le_abs hw
      have hrabs : |r| = -r := abs_of_neg (by omega)
      nlinarith
  · exact absurd hmain (elim2 10 100 10 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) r w)
  · exact absurd (by linarith : 10 * w ^ 3 + 100 * r ^ 3 + 100 * w * r * D = 40 * D ^ 3)
      (elim2 10 100 10 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) w r)
  · exact absurd hmain (elim2 20 50 10 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) r w)
  · exact absurd (by linarith : 20 * w ^ 3 + 50 * r ^ 3 + 100 * w * r * D = 40 * D ^ 3)
      (elim2 20 50 10 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) w r)

private lemma E_int_of_rat {t Y : ℚ} (ht : t ≠ 0) (heq : Y ^ 2 = t ^ 3 + (5 * t + 20) ^ 2) :
    ∃ A D B : ℤ, 0 < D ∧ A ≠ 0 ∧ Int.gcd A D = 1 ∧ A = t.num ∧ D ^ 2 = (t.den : ℤ) ∧
      B ^ 2 = A ^ 3 + (5 * A * D + 20 * D ^ 3) ^ 2 := by
  let a : ℤ := t.num
  let q : ℕ := t.den
  have hq_pos : 0 < q := t.den_pos
  have ha_ne : a ≠ 0 := Rat.num_ne_zero.mpr ht
  have hcop : Nat.Coprime a.natAbs q := t.reduced
  let b : ℤ := Y.num
  let c : ℕ := Y.den
  have hc_pos : 0 < c := Y.den_pos
  have hcopY : Nat.Coprime b.natAbs c := Y.reduced
  have hrat_eq : (b : ℚ) ^ 2 / (c : ℚ) ^ 2 =
      ((a : ℚ) ^ 3 + (5 * a * q + 20 * (q : ℚ) ^ 2) ^ 2 / (q : ℚ)) / (q : ℚ) ^ 3 := by
    have ht_eq : t = (a : ℚ) / (q : ℚ) := (Rat.num_div_den t).symm
    have hY_eq : Y = (b : ℚ) / (c : ℚ) := (Rat.num_div_den Y).symm
    rw [ht_eq, hY_eq] at heq
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
    field_simp [hq0, hc0] at heq ⊢
    linarith
  have hint_eq : b ^ 2 * (q : ℤ) ^ 3 = (c : ℤ) ^ 2 * (a ^ 3 + (5 * a + 20 * q) ^ 2 * q) := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
    have h1 : (b : ℚ) ^ 2 * (q : ℚ) ^ 3 =
        (c : ℚ) ^ 2 * ((a : ℚ) ^ 3 + (5 * a + 20 * q) ^ 2 * q) := by
      field_simp [hq0, hc0] at hrat_eq
      linarith
    exact_mod_cast h1
  have hcop_rhs : Nat.Coprime (a ^ 3 + (5 * a + 20 * q) ^ 2 * q).natAbs q := by
    have h1 : IsCoprime (a ^ 3 + (5 * a + 20 * (q : ℤ)) ^ 2 * q) (q : ℤ) := by
      have haq : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcop
      have h3 : IsCoprime (a ^ 3) (q : ℤ) := haq.pow_left
      rcases h3 with ⟨u, v, huv⟩
      exact ⟨u, v - u * (5 * a + 20 * q) ^ 2, by linarith⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp h1
  have hq3_dvd_c2 : q ^ 3 ∣ c ^ 2 := by
    have h1 : (q : ℤ) ^ 3 ∣ (c : ℤ) ^ 2 * (a ^ 3 + (5 * a + 20 * q) ^ 2 * q) := ⟨b ^ 2, by linarith⟩
    have h2 : q ^ 3 ∣ c ^ 2 * (a ^ 3 + (5 * a + 20 * q) ^ 2 * q).natAbs := by
      rw [← Int.natAbs_dvd_natAbs] at h1
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    exact (Nat.Coprime.pow_left 3 hcop_rhs.symm).dvd_of_dvd_mul_right h2
  have hc2_dvd_q3 : c ^ 2 ∣ q ^ 3 := by
    have h1 : (c : ℤ) ^ 2 ∣ b ^ 2 * (q : ℤ) ^ 3 :=
      ⟨a ^ 3 + (5 * a + 20 * q) ^ 2 * q, by linarith⟩
    have h2 : c ^ 2 ∣ b.natAbs ^ 2 * q ^ 3 := by
      rw [← Int.natAbs_dvd_natAbs] at h1
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    exact ((hcopY.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_left h2
  have hc2_eq_q3 : c ^ 2 = q ^ 3 := Nat.dvd_antisymm hc2_dvd_q3 hq3_dvd_c2
  have hq_dvd_c : q ∣ c := by
    have : q ^ 2 ∣ c ^ 2 := dvd_trans ⟨q, by ring⟩ hq3_dvd_c2
    exact (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp this
  obtain ⟨D_nat, hD_nat⟩ := hq_dvd_c
  have hD_pos : 0 < D_nat := by
    by_contra h0
    have : D_nat = 0 := by omega
    rw [this] at hD_nat
    omega
  have hq_eq : q = D_nat ^ 2 := by
    have : q ^ 2 * q = q ^ 2 * D_nat ^ 2 := by
      calc q ^ 2 * q = q ^ 3 := by ring
        _ = c ^ 2 := hc2_eq_q3.symm
        _ = q ^ 2 * D_nat ^ 2 := by rw [hD_nat]; ring
    exact mul_left_cancel₀ (by positivity) this
  have hc_eq : c = D_nat ^ 3 := by rw [hD_nat, hq_eq]; ring
  have hgcd_aD : Int.gcd a (D_nat : ℤ) = 1 := by
    rw [hq_eq] at hcop
    have : Nat.Coprime a.natAbs D_nat :=
      (Nat.coprime_pow_right_iff (by omega : 0 < 2) a.natAbs D_nat).mp hcop
    simpa [Int.gcd] using this
  refine ⟨a, (D_nat : ℤ), b, Nat.cast_pos.mpr hD_pos, ha_ne, hgcd_aD, rfl, by exact_mod_cast hq_eq.symm, ?_⟩
  have h1 : (D_nat : ℤ) ^ 6 * b ^ 2 =
      (D_nat : ℤ) ^ 6 * (a ^ 3 + (5 * a * D_nat + 20 * (D_nat : ℤ) ^ 3) ^ 2) := by
    have hq_z : (q : ℤ) = (D_nat : ℤ) ^ 2 := by exact_mod_cast hq_eq
    have hc_z : (c : ℤ) = (D_nat : ℤ) ^ 3 := by exact_mod_cast hc_eq
    rw [hq_z, hc_z] at hint_eq
    calc (D_nat : ℤ) ^ 6 * b ^ 2 = b ^ 2 * ((D_nat : ℤ) ^ 2) ^ 3 := by ring
      _ = ((D_nat : ℤ) ^ 3) ^ 2 * (a ^ 3 + (5 * a + 20 * (D_nat : ℤ) ^ 2) ^ 2 * (D_nat : ℤ) ^ 2) := hint_eq
      _ = (D_nat : ℤ) ^ 6 * (a ^ 3 + (5 * a * D_nat + 20 * (D_nat : ℤ) ^ 3) ^ 2) := by ring
  exact mul_left_cancel₀ (by positivity) h1

private lemma C1_descent_from_E_rat {z X Y0 D : ℤ} (hz : 0 < z) (hX : X ≠ 0)
    (ht : (Y0 / X : ℚ) ^ 2 = (z * 60 / X : ℚ) ^ 3 + (5 * (z * 60 / X : ℚ) + 20) ^ 2 ∨
          (Y0 / X : ℚ) ^ 2 = (-z * 60 / X : ℚ) ^ 3 + (5 * (-z * 60 / X : ℚ) + 20) ^ 2)
    (hD_z : 12 * z < D) (hD_X : |X| < D ^ 2) :
    ∃ r' w' D' : ℤ, 0 < D' ∧ D' < D ∧ r' ≠ 0 ∧ w' ≠ 0 ∧
      r' ^ 3 + w' ^ 3 + 10 * r' * w' * D' = 40 * D' ^ 3 := by
  have helper : ∀ s : ℤ, s = 60 ∨ s = -60 →
      (Y0 / X : ℚ) ^ 2 = (s * z / X : ℚ) ^ 3 + (5 * (s * z / X : ℚ) + 20) ^ 2 →
      ∃ r' w' D' : ℤ, 0 < D' ∧ D' < D ∧ r' ≠ 0 ∧ w' ≠ 0 ∧
        r' ^ 3 + w' ^ 3 + 10 * r' * w' * D' = 40 * D' ^ 3 := by
    intro s hs heq
    let t : ℚ := (s * z : ℤ) / (X : ℚ)
    have hX_q : (X : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX
    have ht_ne : t ≠ 0 := by
      dsimp only [t]
      apply div_ne_zero _ hX_q
      have hs0 : s ≠ 0 := by omega
      exact Int.cast_ne_zero.mpr (mul_ne_zero hs0 hz.ne')
    have heq' : ((Y0 : ℚ) / (X : ℚ)) ^ 2 = t ^ 3 + (5 * t + 20) ^ 2 := by
      simpa [t] using heq
    obtain ⟨A, D1, B, hD1, hA, hgcd, hAnum, hD1den, hEint⟩ := E_int_of_rat ht_ne heq'
    obtain ⟨r', w', D', hD', hr', hw', hC1', hle⟩ := C1_of_E hD1 hA hgcd hEint
    have hnum_le : |A| ≤ 60 * z := by
      have hdiv : (t.num : ℚ) / (t.den : ℚ) = (s * z : ℤ) / (X : ℚ) := by
        rw [Rat.num_div_den]
      have hden0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_pos.ne'
      have hcross : t.num * X = s * z * (t.den : ℤ) := by
        have : (t.num : ℚ) * (X : ℚ) = ((s * z : ℤ) : ℚ) * (t.den : ℚ) := by
          field_simp [hden0, hX_q] at hdiv; linarith
        exact_mod_cast this
      have hcop : IsCoprime t.num (t.den : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using t.reduced)
      have hdvd : t.num ∣ s * z := by
        have : t.num ∣ s * z * (t.den : ℤ) := ⟨X, by linarith⟩
        exact hcop.dvd_of_dvd_mul_right this
      have hsz_ne : s * z ≠ 0 := mul_ne_zero (by omega) hz.ne'
      have hle_abs : t.num.natAbs ≤ (s * z).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hsz_ne) (Int.natAbs_dvd_natAbs.mpr hdvd)
      have h1 : |A| ≤ |s * z| := by
        rw [hAnum, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
        exact_mod_cast hle_abs
      have h2 : |s * z| = 60 * z := by
        rcases hs with rfl | rfl <;> simp [abs_mul, abs_of_pos hz]
      omega
    have hden_le : D1 ^ 2 ≤ |X| := by
      have hdiv : (t.num : ℚ) / (t.den : ℚ) = (s * z : ℤ) / (X : ℚ) := by
        rw [Rat.num_div_den]
      have hden0 : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_pos.ne'
      have hcross : t.num * X = s * z * (t.den : ℤ) := by
        have : (t.num : ℚ) * (X : ℚ) = ((s * z : ℤ) : ℚ) * (t.den : ℚ) := by
          field_simp [hden0, hX_q] at hdiv; linarith
        exact_mod_cast this
      have hcop : IsCoprime (t.den : ℤ) t.num :=
        (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using t.reduced)).symm
      have hdvd : (t.den : ℤ) ∣ X := by
        have : (t.den : ℤ) ∣ t.num * X := ⟨s * z, by linarith⟩
        exact hcop.dvd_of_dvd_mul_left this
      have hle_abs : t.den ≤ X.natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hX) (by simpa using Int.natAbs_dvd_natAbs.mpr hdvd)
      rw [hD1den, ← Int.natCast_natAbs]
      exact_mod_cast hle_abs
    have hD'_lt : D' < D := by
      rcases hle with rfl | h5
      · nlinarith
      · omega
    exact ⟨r', w', D', hD', hD'_lt, hr', hw', hC1'⟩
  rcases ht with h1 | h2
  · exact helper 60 (Or.inl rfl) (by convert h1 using 2 <;> ring)
  · exact helper (-60) (Or.inr rfl) (by convert h2 using 2 <;> ring)

private lemma C1_strip_gcd : ∀ m : ℕ, ∀ r w D : ℤ, 0 < D → D.natAbs = m →
    r ≠ 0 → w ≠ 0 → r ^ 3 + w ^ 3 + 10 * r * w * D = 40 * D ^ 3 →
    ∃ r' w' D' : ℤ, 0 < D' ∧ D' ≤ D ∧ r' ≠ 0 ∧ w' ≠ 0 ∧
      r' ^ 3 + w' ^ 3 + 10 * r' * w' * D' = 40 * D' ^ 3 ∧
      (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ r' ∧ (p : ℤ) ∣ w' ∧ (p : ℤ) ∣ D')) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro r w D hD hm hr hw heq
    by_cases hprim : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ w ∧ (p : ℤ) ∣ D)
    · exact ⟨r, w, D, hD, le_refl D, hr, hw, heq, hprim⟩
    · push Not at hprim
      obtain ⟨p, hp, ⟨r1, hr1⟩, ⟨w1, hw1⟩, ⟨D1, hD1⟩⟩ := hprim
      have hp_pos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.pos
      have hD1_pos : 0 < D1 := by nlinarith
      have hr1_ne : r1 ≠ 0 := fun h => hr (by simp [hr1, h])
      have hw1_ne : w1 ≠ 0 := fun h => hw (by simp [hw1, h])
      have hlt : D1.natAbs < m := by
        have : m = p * D1.natAbs := by rw [← hm, hD1, Int.natAbs_mul]; simp
        have : 2 ≤ p := hp.two_le
        have : 0 < D1.natAbs := Int.natAbs_pos.mpr hD1_pos.ne'
        nlinarith
      have heq1 : r1 ^ 3 + w1 ^ 3 + 10 * r1 * w1 * D1 = 40 * D1 ^ 3 := by
        have : (p : ℤ) ^ 3 * (r1 ^ 3 + w1 ^ 3 + 10 * r1 * w1 * D1) =
            (p : ℤ) ^ 3 * (40 * D1 ^ 3) := by
          calc (p : ℤ) ^ 3 * (r1 ^ 3 + w1 ^ 3 + 10 * r1 * w1 * D1)
              = r ^ 3 + w ^ 3 + 10 * r * w * D := by rw [hr1, hw1, hD1]; ring
            _ = 40 * D ^ 3 := heq
            _ = (p : ℤ) ^ 3 * (40 * D1 ^ 3) := by rw [hD1]; ring
        exact mul_left_cancel₀ (by positivity) this
      obtain ⟨r', w', D', hD', hle', hr', hw', heq', hprim'⟩ :=
        ih D1.natAbs hlt r1 w1 D1 hD1_pos rfl hr1_ne hw1_ne heq1
      exact ⟨r', w', D', hD', by nlinarith, hr', hw', heq', hprim'⟩

private lemma dvd_mul_bezout {a b n : ℤ} (h1 : a ∣ n) (h2 : b ∣ n) (s t : ℤ)
    (hbez : s * a + t * b = 1) : a * b ∣ n := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  refine ⟨s * q2 + t * q1, ?_⟩
  calc n = (s * a + t * b) * n := by rw [hbez, one_mul]
    _ = s * a * (b * q2) + t * b * (a * q1) := by rw [← hq2, ← hq1]; ring
    _ = a * b * (s * q2 + t * q1) := by ring

private lemma exists_odd_repr {t : ℤ} (ht : ¬ (2 : ℤ) ∣ t) : ∃ q : ℤ, t = 2 * q + 1 :=
  ⟨t / 2, by omega⟩

private lemma mod16_of_odd_ab {A B : ℤ} (hA : ∃ a : ℤ, A = 2 * a + 1)
    (hB : ∃ b : ℤ, B = 2 * b + 1) :
    (16 : ℤ) ∣ 4 * (27 * B ^ 2 + A ^ 2) ∧ ¬ (32 : ℤ) ∣ 4 * (27 * B ^ 2 + A ^ 2) := by
  rcases hA with ⟨a, rfl⟩
  rcases hB with ⟨b, rfl⟩
  have hsq : ∀ q : ℤ, (2 * q + 1) ^ 2 % 8 = 1 := by
    intro q
    have hev : (q * (q + 1)) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one q with h0 | h1
      · have hq : q = 2 * (q / 2) := by omega
        have : q * (q + 1) = 2 * ((q / 2) * (q + 1)) := by
          calc q * (q + 1) = (2 * (q / 2)) * (q + 1) := by rw [← hq]
            _ = 2 * ((q / 2) * (q + 1)) := by ring
        omega
      · have hq : q + 1 = 2 * (q / 2 + 1) := by omega
        have : q * (q + 1) = 2 * (q * (q / 2 + 1)) := by
          calc q * (q + 1) = q * (2 * (q / 2 + 1)) := by rw [← hq]
            _ = 2 * (q * (q / 2 + 1)) := by ring
        omega
    have h4 : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
    omega
  have ha := hsq a
  have hb := hsq b
  have h1 : (27 * (2 * b + 1) ^ 2 + (2 * a + 1) ^ 2) % 8 = 4 := by
    have : (2 * b + 1) ^ 2 = 8 * ((2 * b + 1) ^ 2 / 8) + 1 := by omega
    have : (2 * a + 1) ^ 2 = 8 * ((2 * a + 1) ^ 2 / 8) + 1 := by omega
    omega
  constructor
  · refine ⟨(27 * (2 * b + 1) ^ 2 + (2 * a + 1) ^ 2) / 4, ?_⟩; omega
  · intro ⟨q, hq⟩; omega

private lemma mod5_sq_zero {a b : ℤ} (h : (5 : ℤ) ∣ 27 * a ^ 2 + b ^ 2) : (5 : ℤ) ∣ a := by
  have hdec : ∀ x y : ZMod 5, 27 * x ^ 2 + y ^ 2 = 0 → x = 0 := by decide
  have hz : ((27 * a ^ 2 + b ^ 2 : ℤ) : ZMod 5) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (27 * a ^ 2 + b ^ 2) 5).mpr h
  push_cast at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp (hdec (a : ZMod 5) (b : ZMod 5) hz)

private lemma mod2_cube_sum {a b : ℤ} (h : (2 : ℤ) ∣ a ^ 3 + b ^ 3) : (2 : ℤ) ∣ a + b := by
  have hdec : ∀ x y : ZMod 2, x ^ 3 + y ^ 3 = 0 → x + y = 0 := by decide
  have hz : ((a ^ 3 + b ^ 3 : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 3 + b ^ 3) 2).mpr h
  push_cast at hz
  have hs := hdec (a : ZMod 2) (b : ZMod 2) hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) 2).mp (by push_cast; exact hs)

private lemma mod4_odd_sum {a b d : ℤ} (hd : ¬ (2 : ℤ) ∣ d)
    (heq : a ^ 3 + b ^ 3 + 5 * a * b * d = 5 * d ^ 3) : ¬ (2 : ℤ) ∣ a + b := by
  intro hab
  have hdec : ∀ x y z : ZMod 4, x ^ 3 + y ^ 3 + 5 * x * y * z = 5 * z ^ 3 →
      (z = 1 ∨ z = 3) → (x + y = 0 ∨ x + y = 2) → False := by decide
  have hz : (d : ZMod 4) = 1 ∨ (d : ZMod 4) = 3 := by
    have hd4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    have hmod : (d : ZMod 4) = ((d % 4 : ℤ) : ZMod 4) := by
      have h0 : ((d - d % 4 : ℤ) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (d - d % 4) 4).mpr ⟨d / 4, by omega⟩
      rw [Int.cast_sub] at h0
      exact sub_eq_zero.mp h0
    rw [hmod]
    rcases hd4 with h1 | h3
    · left; simp [h1]
    · right; simp [h3]
  have hxy : ((a : ZMod 4) + (b : ZMod 4) = 0) ∨ ((a : ZMod 4) + (b : ZMod 4) = 2) := by
    have hab4 : (a + b) % 4 = 0 ∨ (a + b) % 4 = 2 := by omega
    have hmod : ((a + b : ℤ) : ZMod 4) = (((a + b) % 4 : ℤ) : ZMod 4) := by
      have h0 : ((a + b - (a + b) % 4 : ℤ) : ZMod 4) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b - (a + b) % 4) 4).mpr ⟨(a + b) / 4, by omega⟩
      rw [Int.cast_sub] at h0
      exact sub_eq_zero.mp h0
    rw [Int.cast_add] at hmod
    rw [hmod]
    rcases hab4 with h0 | h2
    · left; simp [h0]
    · right; simp [h2]
  have h4 : (a : ZMod 4) ^ 3 + (b : ZMod 4) ^ 3 + 5 * (a : ZMod 4) * (b : ZMod 4) * (d : ZMod 4) =
      5 * (d : ZMod 4) ^ 3 := by
    have := congrArg (Int.cast (R := ZMod 4)) heq
    simpa using this
  exact hdec (a : ZMod 4) (b : ZMod 4) (d : ZMod 4) h4 hz hxy

private lemma mod3_cube_sum {a b : ℤ} (h : (3 : ℤ) ∣ a ^ 3 + b ^ 3) : (3 : ℤ) ∣ a + b := by
  have hdec : ∀ x y : ZMod 3, x ^ 3 + y ^ 3 = 0 → x + y = 0 := by decide
  have hz : ((a ^ 3 + b ^ 3 : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 3 + b ^ 3) 3).mpr h
  push_cast at hz
  have hs := hdec (a : ZMod 3) (b : ZMod 3) hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) 3).mp (by push_cast; exact hs)

private lemma odd_27_sum_mod2 {k l D : ℤ} (hkl : ¬ (2 : ℤ) ∣ k + l) :
    ¬ (2 : ℤ) ∣ 27 * l ^ 2 + (3 * k + 10 * D) ^ 2 := by
  intro h2
  have hdec : ∀ a b : ZMod 2, a + b ≠ 0 → 27 * b ^ 2 + (3 * a) ^ 2 ≠ 0 := by decide
  have hkl2 : (k : ZMod 2) + (l : ZMod 2) ≠ 0 := fun h0 =>
    hkl ((ZMod.intCast_zmod_eq_zero_iff_dvd (k + l) 2).mp (by push_cast; exact h0))
  have hz : ((27 * l ^ 2 + (3 * k + 10 * D) ^ 2 : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
  have h10 : (10 : ZMod 2) = 0 := by decide
  push_cast at hz
  rw [h10, zero_mul, add_zero] at hz
  exact hdec (k : ZMod 2) (l : ZMod 2) hkl2 hz

private lemma C1_p5_p2 {r w D : ℤ} (heq : r ^ 3 + w ^ 3 + 10 * r * w * D = 40 * D ^ 3)
    (hprim : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ w ∧ (p : ℤ) ∣ D)) :
    let x := 3 * (r + w) - 10 * D
    let v := r - w
    let nm := 27 * v ^ 2 + (30 * D + x) ^ 2
    (¬ (5 : ℤ) ∣ nm) ∧ ((5 : ℤ) ∣ x) ∧
    (((4 : ℤ) ∣ nm ∧ ¬ (8 : ℤ) ∣ nm ∧ (2 : ℤ) ∣ x) ∨
     ((16 : ℤ) ∣ nm ∧ ¬ (32 : ℤ) ∣ nm ∧ (4 : ℤ) ∣ x ∧ (2 : ℤ) ∣ v ∧ (2 : ℤ) ∣ 30 * D + x)) := by
  intro x v nm
  have hprod : x * nm = 320 * D ^ 3 := by
    dsimp only [x, v, nm]
    linear_combination 108 * heq
  have h5_not_nm : ¬ (5 : ℤ) ∣ nm := by
    intro h5nm
    have hv5 : (5 : ℤ) ∣ v := mod5_sq_zero h5nm
    have hx5 : (5 : ℤ) ∣ x := by
      rcases hv5 with ⟨kv, hkv⟩
      have h1 : (5 : ℤ) ∣ (30 * D + x) ^ 2 := by
        obtain ⟨kn, hkn⟩ := h5nm
        refine ⟨kn - 27 * 5 * kv ^ 2, ?_⟩
        dsimp only [nm] at hkn; rw [hkv] at hkn; linarith
      have h2 : (5 : ℤ) ∣ 30 * D + x :=
        (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h1
      have : x = (30 * D + x) - 30 * D := by ring
      rw [this]; exact dvd_sub h2 ⟨6 * D, by ring⟩
    have h5rw : (5 : ℤ) ∣ r + w := by
      obtain ⟨kx, hkx⟩ := hx5
      have : 3 * (r + w) = 5 * (kx + 2 * D) := by dsimp only [x] at hkx; linarith
      omega
    have h5r : (5 : ℤ) ∣ r := by
      obtain ⟨k1, hk1⟩ := h5rw
      obtain ⟨k2, hk2⟩ := hv5
      have : 2 * r = 5 * (k1 + k2) := by dsimp only [v] at hk2; linarith
      omega
    have h5w : (5 : ℤ) ∣ w := by
      obtain ⟨k1, hk1⟩ := h5rw
      obtain ⟨kr, hkr⟩ := h5r
      exact ⟨k1 - kr, by linarith⟩
    have h5D : (5 : ℤ) ∣ D := by
      obtain ⟨kr, hkr⟩ := h5r
      obtain ⟨kw, hkw⟩ := h5w
      have h8D3 : (5 : ℤ) ∣ 8 * D ^ 3 := by
        refine ⟨5 * (kr ^ 3 + kw ^ 3 + 2 * kr * kw * D), ?_⟩
        rw [hkr, hkw] at heq; linarith
      have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      have h5D3 : (5 : ℤ) ∣ D ^ 3 := (hp5.dvd_or_dvd h8D3).resolve_left (by omega)
      exact hp5.dvd_of_dvd_pow h5D3
    exact hprim 5 (by norm_num) ⟨h5r, h5w, h5D⟩
  have h5_x : (5 : ℤ) ∣ x := by
    have h5p : (5 : ℤ) ∣ x * nm := by rw [hprod]; exact ⟨64 * D ^ 3, by ring⟩
    have hp5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    exact (hp5.dvd_or_dvd h5p).resolve_right h5_not_nm
  have h2_dich : (4 ∣ nm ∧ ¬ (8 : ℤ) ∣ nm ∧ (2 : ℤ) ∣ x) ∨
      (16 ∣ nm ∧ ¬ (32 : ℤ) ∣ nm ∧ (4 : ℤ) ∣ x ∧ (2 : ℤ) ∣ v ∧ (2 : ℤ) ∣ 30 * D + x) := by
    have hrw_par : (2 : ℤ) ∣ r + w :=
      mod2_cube_sum ⟨20 * D ^ 3 - 5 * r * w * D, by linarith⟩
    by_cases hr_even : (2 : ℤ) ∣ r
    · have hw_even : (2 : ℤ) ∣ w := by
        obtain ⟨k, hk⟩ := hrw_par; obtain ⟨r', hr'⟩ := hr_even; exact ⟨k - r', by linarith⟩
      have hD_odd : ¬ (2 : ℤ) ∣ D := fun hD2 => hprim 2 Nat.prime_two ⟨hr_even, hw_even, hD2⟩
      obtain ⟨r', hr'⟩ := hr_even
      obtain ⟨w', hw'⟩ := hw_even
      have heq' : r' ^ 3 + w' ^ 3 + 5 * r' * w' * D = 5 * D ^ 3 := by
        rw [hr', hw'] at heq; linarith
      have hrw'_odd : ¬ (2 : ℤ) ∣ r' + w' := mod4_odd_sum hD_odd heq'
      obtain ⟨s1, hs1⟩ := exists_odd_repr hrw'_odd
      obtain ⟨s2, hs2⟩ := exists_odd_repr hD_odd
      right
      have hx4 : (4 : ℤ) ∣ x := ⟨3 * s1 - 5 * s2 - 1, by dsimp only [x]; rw [hr', hw']; linarith⟩
      have hv2 : (2 : ℤ) ∣ v := ⟨r' - w', by dsimp only [v]; rw [hr', hw']; ring⟩
      have h30x2 : (2 : ℤ) ∣ 30 * D + x :=
        ⟨3 * (r' + w') + 10 * D, by dsimp only [x]; rw [hr', hw']; ring⟩
      let A2 := 3 * (r' + w') + 10 * D
      let B2 := r' - w'
      have hA2_odd : ∃ a : ℤ, A2 = 2 * a + 1 := ⟨3 * s1 + 5 * D + 1, by dsimp only [A2]; linarith⟩
      have hB2_odd : ∃ b : ℤ, B2 = 2 * b + 1 := ⟨s1 - w', by dsimp only [B2]; linarith⟩
      have hnm_eq : nm = 4 * (27 * B2 ^ 2 + A2 ^ 2) := by
        dsimp only [nm, v, x, A2, B2]; rw [hr', hw']; ring
      obtain ⟨h16, h32⟩ := mod16_of_odd_ab hA2_odd hB2_odd
      rw [← hnm_eq] at h16 h32
      exact ⟨h16, h32, hx4, hv2, h30x2⟩
    · left
      obtain ⟨k, hk⟩ := hrw_par
      have hv_even : (2 : ℤ) ∣ r - w := ⟨k - w, by linarith⟩
      obtain ⟨l, hl⟩ := hv_even
      have hkl_odd : ¬ (2 : ℤ) ∣ k + l := by
        intro ⟨m, hm⟩
        exact hr_even ⟨m, by linarith⟩
      have hx2 : (2 : ℤ) ∣ x := ⟨3 * k - 5 * D, by dsimp only [x]; linarith⟩
      have hnm_eq : nm = 4 * (27 * l ^ 2 + (3 * k + 10 * D) ^ 2) := by
        dsimp only [nm, v, x]
        have hrw1 : r + w = 2 * k := hk
        have hrw2 : r - w = 2 * l := hl
        linear_combination 27 * (r - w + 2 * l) * hrw2 + (3 * (r + w) + 20 * D + 6 * k + 20 * D) * (3 * hrw1)
      have hM_odd : ¬ (2 : ℤ) ∣ 27 * l ^ 2 + (3 * k + 10 * D) ^ 2 := odd_27_sum_mod2 hkl_odd
      refine ⟨⟨27 * l ^ 2 + (3 * k + 10 * D) ^ 2, hnm_eq⟩, ?_, hx2⟩
      intro ⟨q, hq⟩
      rw [hnm_eq] at hq
      exact hM_odd ⟨q, by linarith⟩
  exact ⟨h5_not_nm, h5_x, h2_dich⟩

private lemma C1_finish_3dvd {z y m n D : ℤ} (hz : 0 < z) (hD_lb : 9 * z * y ≤ 2 * D)
    (h4y : 4 * y = m ^ 2 + 3 * n ^ 2)
    (h4v0 : 4 * (15 * z * y + 30 * z ^ 3) = 3 * n * (m ^ 2 - n ^ 2)) :
    ∃ r' w' D' : ℤ, 0 < D' ∧ D' < D ∧ r' ≠ 0 ∧ w' ≠ 0 ∧
      r' ^ 3 + w' ^ 3 + 10 * r' * w' * D' = 40 * D' ^ 3 := by
  have hmnz : 5 * z * (m ^ 2 + 3 * n ^ 2) + 40 * z ^ 3 = n * (m ^ 2 - n ^ 2) := by
    have h3 : 3 * (5 * z * (m ^ 2 + 3 * n ^ 2) + 40 * z ^ 3) = 3 * (n * (m ^ 2 - n ^ 2)) := by
      linear_combination -15 * z * h4y + h4v0
    linarith only [h3]
  let X := n - 5 * z
  have hX_ne : X ≠ 0 := by
    intro h0
    have hn5 : n = 5 * z := by dsimp only [X] at h0; omega
    rw [hn5] at hmnz
    have hz3 : 0 < z ^ 3 := pow_pos hz 3
    nlinarith [sq_nonneg m]
  have hcurve : (20 * m / X : ℚ) ^ 2 = (z * 60 / X : ℚ) ^ 3 + (5 * (z * 60 / X : ℚ) + 20) ^ 2 := by
    have hXq : (X : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX_ne
    have hpoly : 400 * m ^ 2 * X = (z * 60) ^ 3 + (5 * (z * 60) + 20 * X) ^ 2 * X := by
      dsimp only [X]; linear_combination -400 * hmnz
    have hq := congrArg (Int.cast (R := ℚ)) hpoly
    push_cast at hq
    field_simp [hXq]
    linear_combination hq
  have hbounds : 12 * z < D ∧ |X| < D ^ 2 := by
    have h8D : 9 * z * (m ^ 2 + 3 * n ^ 2) ≤ 8 * D := by
      have : 9 * z * (m ^ 2 + 3 * n ^ 2) = 4 * (9 * z * y) := by rw [← h4y]; ring
      linarith only [this, hD_lb]
    by_cases hn_pos : 0 < n
    · have hX_pos : 0 < n - 5 * z := by
        have h1 : (n - 5 * z) * m ^ 2 = n ^ 3 + 15 * z * n ^ 2 + 40 * z ^ 3 := by linarith only [hmnz]
        have h2 : 0 < n ^ 3 + 15 * z * n ^ 2 + 40 * z ^ 3 := by positivity
        nlinarith [sq_nonneg m]
      have hn_gt : 5 * z < n := by omega
      have h1 : 12 * z < D := by nlinarith [sq_nonneg m]
      have h2 : |X| < D ^ 2 := by
        have hXabs : |X| = n - 5 * z := abs_of_pos hX_pos
        rw [hXabs]
        have hDn : n < D := by nlinarith [sq_nonneg m]
        nlinarith
      exact ⟨h1, h2⟩
    · let k := -n
      have hk_nn : 0 ≤ k := by dsimp only [k]; omega
      have hk_gt : 15 * z < k := by
        have h1 : 5 * z * m ^ 2 + 15 * z * k ^ 2 + 40 * z ^ 3 = k ^ 3 - k * m ^ 2 := by
          dsimp only [k]; linarith only [hmnz]
        have hz3 : 0 < z ^ 3 := pow_pos hz 3
        nlinarith [sq_nonneg m, sq_nonneg k]
      have hk2 : k ^ 2 = n ^ 2 := by dsimp only [k]; ring
      have h1 : 12 * z < D := by nlinarith [sq_nonneg m]
      have h2 : |X| < D ^ 2 := by
        have hXabs : |X| = k + 5 * z := by
          dsimp only [X, k]
          rw [abs_of_neg (by omega)]; ring
        rw [hXabs]
        have hDk : 2 * k < D := by nlinarith [sq_nonneg m]
        nlinarith
      exact ⟨h1, h2⟩
  exact C1_descent_from_E_rat (Y0 := 20 * m) hz hX_ne (Or.inl (by push_cast; exact hcurve))
    hbounds.1 hbounds.2

private lemma C1_finish_3ndvd {z y m n D : ℤ} (hz : 0 < z) (hD_lb : z * y ≤ 2 * D)
    (h4y : 4 * y = m ^ 2 + 3 * n ^ 2)
    (h4u0 : 4 * (15 * z * y + 10 * z ^ 3) = m * (m ^ 2 - 9 * n ^ 2)) :
    ∃ r' w' D' : ℤ, 0 < D' ∧ D' < D ∧ r' ≠ 0 ∧ w' ≠ 0 ∧
      r' ^ 3 + w' ^ 3 + 10 * r' * w' * D' = 40 * D' ^ 3 := by
  have hmnz : 40 * z ^ 3 + 15 * (m ^ 2 + 3 * n ^ 2) * z = m * (m ^ 2 - 9 * n ^ 2) := by
    linear_combination -15 * z * h4y + h4u0
  let X := m + 5 * z
  have hX_ne : X ≠ 0 := by
    intro h0
    have hm5 : m = -5 * z := by dsimp only [X] at h0; omega
    rw [hm5] at hmnz
    have hz3 : 0 < z ^ 3 := pow_pos hz 3
    nlinarith [sq_nonneg n]
  have hcurve : (60 * n / X : ℚ) ^ 2 = (-z * 60 / X : ℚ) ^ 3 + (5 * (-z * 60 / X : ℚ) + 20) ^ 2 := by
    have hXq : (X : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX_ne
    have hpoly : (60 * n) ^ 2 * X = (-z * 60) ^ 3 + (5 * (-z * 60) + 20 * X) ^ 2 * X := by
      dsimp only [X]; linear_combination 400 * hmnz
    have hq := congrArg (Int.cast (R := ℚ)) hpoly
    push_cast at hq
    field_simp [hXq]
    linear_combination hq
  have hbounds : 12 * z < D ∧ |X| < D ^ 2 := by
    have h8D : z * (m ^ 2 + 3 * n ^ 2) ≤ 8 * D := by
      have : z * (m ^ 2 + 3 * n ^ 2) = 4 * (z * y) := by rw [← h4y]; ring
      linarith only [this, hD_lb]
    by_cases hm_pos : 0 < m
    · have hm_gt : 15 * z < m := by
        have hz3 : 0 < z ^ 3 := pow_pos hz 3
        have : 15 * m ^ 2 * z < m ^ 3 := by nlinarith [sq_nonneg n]
        nlinarith
      have h1 : 12 * z < D := by nlinarith [sq_nonneg n]
      have h2 : |X| < D ^ 2 := by
        have hXabs : |X| = m + 5 * z := abs_of_pos (by dsimp only [X]; omega)
        rw [hXabs]
        have hD_m : 2 * m ≤ D := by nlinarith [sq_nonneg n]
        nlinarith
      exact ⟨h1, h2⟩
    · let k := -m
      have hk_nn : 0 ≤ k := by dsimp only [k]; omega
      have hquad : 9 * (k - 5 * z) * n ^ 2 = k ^ 3 + 15 * k ^ 2 * z + 40 * z ^ 3 := by
        dsimp only [k]; linarith only [hmnz]
      have hk_gt : 5 * z < k := by
        have hz3 : 0 < z ^ 3 := pow_pos hz 3
        have hpos : 0 < k ^ 3 + 15 * k ^ 2 * z + 40 * z ^ 3 := by positivity
        nlinarith [sq_nonneg n]
      have hlb_z : 100 * z ^ 2 < k ^ 2 + 3 * n ^ 2 := by
        have hmul3 : 3 * (k - 5 * z) * (k ^ 2 + 3 * n ^ 2 - 100 * z ^ 2) =
            4 * (k - 5 * z) ^ 3 + 60 * z * (k - 5 * z) ^ 2 + 540 * z ^ 3 := by
          linear_combination hquad
        have hpos : 0 < 3 * (k - 5 * z) * (k ^ 2 + 3 * n ^ 2 - 100 * z ^ 2) := by
          rw [hmul3]; nlinarith [sq_nonneg (k - 5 * z), pow_pos hz 3]
        nlinarith
      have hlb_k : 16 * k * z < k ^ 2 + 3 * n ^ 2 := by
        have hmul3 : 3 * (k - 5 * z) * (k ^ 2 + 3 * n ^ 2 - 16 * k * z) =
            4 * k * (k - 6 * z) ^ 2 + 96 * k * z ^ 2 + 40 * z ^ 3 := by
          linear_combination hquad
        have hpos : 0 < 3 * (k - 5 * z) * (k ^ 2 + 3 * n ^ 2 - 16 * k * z) := by
          rw [hmul3]; nlinarith [sq_nonneg (k - 6 * z), pow_pos hz 3]
        nlinarith
      have hk2 : k ^ 2 = m ^ 2 := by dsimp only [k]; ring
      have h1 : 12 * z < D := by nlinarith
      have h2 : |X| < D ^ 2 := by
        have hXabs : |X| = k - 5 * z := by
          dsimp only [X, k]
          rw [abs_of_neg (by omega)]; ring
        rw [hXabs]
        have hD_k : 2 * k < D := by nlinarith
        nlinarith
      exact ⟨h1, h2⟩
  exact C1_descent_from_E_rat (Y0 := 60 * n) hz hX_ne (Or.inr (by push_cast; exact hcurve))
    hbounds.1 hbounds.2

private lemma C1_step {r w D : ℤ} (hD : 0 < D) (_hr : r ≠ 0) (_hw : w ≠ 0)
    (heq : r ^ 3 + w ^ 3 + 10 * r * w * D = 40 * D ^ 3)
    (hprim : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ w ∧ (p : ℤ) ∣ D)) :
    ∃ r' w' D' : ℤ, 0 < D' ∧ D' < D ∧ r' ≠ 0 ∧ w' ≠ 0 ∧
      r' ^ 3 + w' ^ 3 + 10 * r' * w' * D' = 40 * D' ^ 3 := by
  let x := 3 * (r + w) - 10 * D
  let v := r - w
  let nm := 27 * v ^ 2 + (30 * D + x) ^ 2
  have hprod : x * nm = 320 * D ^ 3 := by
    dsimp only [x, v, nm]
    linear_combination 108 * heq
  have hnm_nn : 0 ≤ nm := by dsimp only [nm]; positivity
  have hx_pos : 0 < x := by
    have : 0 < x * nm := by rw [hprod]; positivity
    nlinarith
  have hnm_pos : 0 < nm := by
    have : 0 < x * nm := by rw [hprod]; positivity
    nlinarith
  have hcop_p : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 →
      ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ nm) := by
    intro p hp hp2 hp3 hp5 ⟨hpx, hpnm⟩
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hp320D3 : (p : ℤ) ∣ 320 * D ^ 3 := by
      rw [← hprod]; exact dvd_mul_of_dvd_left hpx nm
    have hpD : (p : ℤ) ∣ D := by
      rcases hp_int.dvd_or_dvd hp320D3 with h320 | hD3
      · exfalso
        have h320' : p ∣ 320 := Int.ofNat_dvd.mp h320
        have : 320 = 2 ^ 6 * 5 := by norm_num
        rw [this] at h320'
        rcases hp.dvd_mul.mp h320' with h2 | h5
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
        · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5)
      · exact hp_int.dvd_of_dvd_pow hD3
    have hprw_sum : (p : ℤ) ∣ r + w := by
      have h1 : (p : ℤ) ∣ 3 * (r + w) := by
        have : 3 * (r + w) = x + 10 * D := by dsimp only [x]; ring
        rw [this]; exact dvd_add hpx (dvd_mul_of_dvd_right hpD 10)
      rcases hp_int.dvd_or_dvd h1 with h3 | hs
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (Int.ofNat_dvd.mp h3)) hp3
      · exact hs
    have hpv : (p : ℤ) ∣ v := by
      have h1 : (p : ℤ) ∣ 27 * v ^ 2 := by
        have h30 : (p : ℤ) ∣ 30 * D + x := dvd_add (dvd_mul_of_dvd_right hpD 30) hpx
        have : 27 * v ^ 2 = nm - (30 * D + x) ^ 2 := by dsimp only [nm]; ring
        rw [this]; exact dvd_sub hpnm (dvd_pow h30 (by omega))
      rcases hp_int.dvd_or_dvd h1 with h27 | hv2
      · exfalso
        have : p ∣ 3 ^ 3 := Int.ofNat_dvd.mp h27
        exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow this))
      · exact hp_int.dvd_of_dvd_pow hv2
    have hpr : (p : ℤ) ∣ r := by
      have h2r : (p : ℤ) ∣ 2 * r := by
        have : 2 * r = (r + w) + v := by dsimp only [v]; ring
        rw [this]; exact dvd_add hprw_sum hpv
      rcases hp_int.dvd_or_dvd h2r with h2 | hr'
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.ofNat_dvd.mp h2)) hp2
      · exact hr'
    have hpw : (p : ℤ) ∣ w := by
      have : w = (r + w) - r := by ring
      rw [this]; exact dvd_sub hprw_sum hpr
    exact hprim p hp ⟨hpr, hpw, hpD⟩
  have hcop_uv_gen : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 →
      ¬ ((p : ℤ) ∣ 30 * D + x ∧ (p : ℤ) ∣ v) := by
    intro p hp hp2 hp3 hp5 ⟨h1, h2⟩
    have hpnm : (p : ℤ) ∣ nm := by
      dsimp only [nm]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_pow h2 (by omega)) 27) (dvd_pow h1 (by omega))
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    have hpD : (p : ℤ) ∣ D := by
      have h320D3 : (p : ℤ) ∣ 320 * D ^ 3 := by
        rw [← hprod]; exact dvd_mul_of_dvd_right hpnm x
      rcases hp_int.dvd_or_dvd h320D3 with h320 | hD3
      · exfalso
        have h320' : p ∣ 320 := Int.ofNat_dvd.mp h320
        have : 320 = 2 ^ 6 * 5 := by norm_num
        rw [this] at h320'
        rcases hp.dvd_mul.mp h320' with h2' | h5'
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2'))
        · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5')
      · exact hp_int.dvd_of_dvd_pow hD3
    have hpx : (p : ℤ) ∣ x := by
      have : x = (30 * D + x) - 30 * D := by ring
      rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_right hpD 30)
    exact hcop_p p hp hp2 hp3 hp5 ⟨hpx, hpnm⟩
  obtain ⟨h5_not_nm, h5_x, h2_dich⟩ := C1_p5_p2 heq hprim
  change ¬ (5 : ℤ) ∣ nm at h5_not_nm
  change (5 : ℤ) ∣ x at h5_x
  change ((4 : ℤ) ∣ nm ∧ ¬ (8 : ℤ) ∣ nm ∧ (2 : ℤ) ∣ x) ∨
      ((16 : ℤ) ∣ nm ∧ ¬ (32 : ℤ) ∣ nm ∧ (4 : ℤ) ∣ x ∧ (2 : ℤ) ∣ v ∧ (2 : ℤ) ∣ 30 * D + x) at h2_dich
  -- Split on 3 ∣ D
  by_cases h3D : (3 : ℤ) ∣ D
  · -- Branch 3 ∣ D: 9 ∣ D, 27 ∣ x, 27 ∣ (30D+x), 27 ∣ nm, ¬81 ∣ nm, ¬3 ∣ v
    have h3rw : (3 : ℤ) ∣ r + w := by
      obtain ⟨d1, hd1⟩ := h3D
      exact mod3_cube_sum ⟨40 * 9 * d1 ^ 3 - 10 * r * w * d1, by rw [hd1] at heq; linarith⟩
    have h3_not_r : ¬ (3 : ℤ) ∣ r := by
      intro h3r
      have h3w : (3 : ℤ) ∣ w := by
        obtain ⟨k, hk⟩ := h3rw; obtain ⟨r1, hr1⟩ := h3r; exact ⟨k - r1, by linarith⟩
      exact hprim 3 (by norm_num) ⟨h3r, h3w, h3D⟩
    have h3_not_w : ¬ (3 : ℤ) ∣ w := by
      intro h3w
      have h3r : (3 : ℤ) ∣ r := by
        obtain ⟨k, hk⟩ := h3rw; obtain ⟨w1, hw1⟩ := h3w; exact ⟨k - w1, by linarith⟩
      exact hprim 3 (by norm_num) ⟨h3r, h3w, h3D⟩
    have h3_not_v : ¬ (3 : ℤ) ∣ v := by
      intro h3v
      have : (3 : ℤ) ∣ 2 * r := by
        obtain ⟨k1, hk1⟩ := h3rw; obtain ⟨k2, hk2⟩ := h3v
        exact ⟨k1 + k2, by dsimp only [v] at hk2; linarith⟩
      exact h3_not_r (by omega)
    obtain ⟨k, hk⟩ := h3rw
    have h9_rw3 : (9 : ℤ) ∣ r ^ 3 + w ^ 3 := by
      refine ⟨k * (3 * k ^ 2 - r * w), ?_⟩
      have : r ^ 3 + w ^ 3 = (r + w) * ((r + w) ^ 2 - 3 * r * w) := by ring
      rw [this, hk]; ring
    have h9D : (9 : ℤ) ∣ D := by
      obtain ⟨d1, hd1⟩ := h3D
      have h9_10 : (9 : ℤ) ∣ 10 * r * w * (3 * d1) := by
        obtain ⟨q1, hq1⟩ := h9_rw3
        refine ⟨40 * 3 * d1 ^ 3 - q1, ?_⟩
        rw [hd1] at heq; linarith
      have h3_rwd : (3 : ℤ) ∣ 10 * r * w * d1 := by
        obtain ⟨q, hq⟩ := h9_10
        exact ⟨q, by linarith⟩
      have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      have h3_d1 : (3 : ℤ) ∣ d1 := by
        rcases hp3.dvd_or_dvd h3_rwd with h10rw | hd
        · rcases hp3.dvd_or_dvd h10rw with h10r | hw'
          · rcases hp3.dvd_or_dvd h10r with h10 | hr'
            · omega
            · exact absurd hr' h3_not_r
          · exact absurd hw' h3_not_w
        · exact hd
      obtain ⟨d2, hd2⟩ := h3_d1
      exact ⟨d2, by rw [hd1, hd2]; ring⟩
    obtain ⟨d, hd⟩ := h9D
    have hkd_mod3 : (3 : ℤ) ∣ k - d := by
      have heq9 : k * (3 * k ^ 2 - r * w) + 10 * r * w * d = 40 * 81 * d ^ 3 := by
        have hrw3 : r ^ 3 + w ^ 3 = 9 * k * (3 * k ^ 2 - r * w) := by
          have : r ^ 3 + w ^ 3 = (r + w) * ((r + w) ^ 2 - 3 * r * w) := by ring
          rw [this, hk]; ring
        rw [hrw3, hd] at heq; linarith
      have h3rwkd : (3 : ℤ) ∣ r * w * (d - k) := by
        refine ⟨40 * 27 * d ^ 3 - k ^ 3 - 3 * r * w * d, ?_⟩
        linarith
      have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
      rcases hp3.dvd_or_dvd h3rwkd with hrw' | hdk
      · rcases hp3.dvd_or_dvd hrw' with hr' | hw'
        · exact absurd hr' h3_not_r
        · exact absurd hw' h3_not_w
      · obtain ⟨q, hq⟩ := hdk
        exact ⟨-q, by linarith⟩
    have h27x : (27 : ℤ) ∣ x := by
      obtain ⟨q, hq⟩ := hkd_mod3
      refine ⟨q - 3 * d, ?_⟩
      dsimp only [x]; rw [hk, hd]; linarith
    have h27_30x : (27 : ℤ) ∣ 30 * D + x := by
      obtain ⟨q, hq⟩ := h27x
      exact ⟨10 * d + q, by rw [hd, hq]; ring⟩
    obtain ⟨a1_3, ha1_3⟩ := h27_30x
    have hnm_27 : nm = 27 * (v ^ 2 + 3 * (3 * a1_3) ^ 2) := by
      dsimp only [nm]; rw [ha1_3]; ring
    have h81_not_nm : ¬ (81 : ℤ) ∣ nm := by
      intro h81
      obtain ⟨q, hq⟩ := h81
      have h3v2 : (3 : ℤ) ∣ v ^ 2 := ⟨q - 9 * a1_3 ^ 2, by rw [hnm_27] at hq; linarith⟩
      exact h3_not_v ((Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h3v2)
    -- Unify Case A (v_2(nm) = 2) and Case B (v_2(nm) = 4) into (z, y, u0, v0)
    have hunif : ∃ z y u0 v0 : ℤ, 0 < z ∧ 0 < y ∧ ¬ (2 : ℤ) ∣ y ∧ ¬ (3 : ℤ) ∣ y ∧
        (3 : ℤ) ∣ v0 ∧ u0 ^ 2 + 3 * v0 ^ 2 = 4 * y ^ 3 ∧
        v0 = 15 * z * y + 30 * z ^ 3 ∧ 9 * z * y ≤ 2 * D ∧
        (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ ((p : ℤ) ∣ u0 ∧ (p : ℤ) ∣ v0)) := by
      rcases h2_dich with ⟨h4nm, h8nm, h2x⟩ | ⟨h16nm, h32nm, h4x, h2v, h2_30x⟩
      · -- Case A: x = 270 * x1, nm = 108 * nm1, x1 * nm1 = (2 * d)^3
        have h270x : (270 : ℤ) ∣ x :=
          dvd_mul_bezout h27x (dvd_mul_bezout h2x h5_x (-2) 1 (by ring)) 3 (-8) (by ring)
        have h108nm : (108 : ℤ) ∣ nm :=
          dvd_mul_bezout ⟨v ^ 2 + 3 * (3 * a1_3) ^ 2, hnm_27⟩ h4nm 3 (-20) (by ring)
        obtain ⟨x1, hx1⟩ := h270x
        obtain ⟨nm1, hnm1⟩ := h108nm
        have hx1_pos : 0 < x1 := by linarith only [hx_pos, hx1]
        have hnm1_pos : 0 < nm1 := by linarith only [hnm_pos, hnm1]
        have hd_pos : 0 < d := by linarith only [hD, hd]
        have hmul1 : x1 * nm1 = (2 * d) ^ 3 := by
          have h1 : 270 * 108 * (x1 * nm1) = 270 * 108 * (2 * d) ^ 3 := by
            calc 270 * 108 * (x1 * nm1) = x * nm := by rw [hx1, hnm1]; ring
              _ = 320 * D ^ 3 := hprod
              _ = 270 * 108 * (2 * d) ^ 3 := by rw [hd]; ring
          linarith only [h1]
        have h2_nm1 : ¬ (2 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h8nm ⟨27 * q, by rw [hnm1, hq]; ring⟩
        have h3_nm1 : ¬ (3 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h81_not_nm ⟨4 * q, by rw [hnm1, hq]; ring⟩
        have h5_nm1 : ¬ (5 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h5_not_nm ⟨108 * q, by rw [hnm1, hq]; ring⟩
        have hcop1 : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ x1 ∧ (p : ℤ) ∣ nm1) := by
          intro p hp ⟨hpx1, hpnm1⟩
          have hp2 : p ≠ 2 := fun h => h2_nm1 (by simpa [h] using hpnm1)
          have hp3 : p ≠ 3 := fun h => h3_nm1 (by simpa [h] using hpnm1)
          have hp5 : p ≠ 5 := fun h => h5_nm1 (by simpa [h] using hpnm1)
          exact hcop_p p hp hp2 hp3 hp5
            ⟨dvd_mul_of_dvd_right hpx1 270 |>.trans ⟨1, by rw [hx1]; ring⟩,
             dvd_mul_of_dvd_right hpnm1 108 |>.trans ⟨1, by rw [hnm1]; ring⟩⟩
        obtain ⟨z, y, hz, hy, hx1z, hnm1y, hzy⟩ :=
          coprime_cube_split hx1_pos hnm1_pos (by linarith only [hd_pos]) hmul1 hcop1
        have h2y : ¬ (2 : ℤ) ∣ y := fun h => h2_nm1 (by rw [hnm1y]; exact dvd_pow h (by decide))
        have h3y : ¬ (3 : ℤ) ∣ y := fun h => h3_nm1 (by rw [hnm1y]; exact dvd_pow h (by decide))
        refine ⟨z, y, v, 3 * a1_3, hz, hy, h2y, h3y, ⟨a1_3, rfl⟩, ?_, ?_, ?_, ?_⟩
        · linarith only [hnm_27, hnm1, hnm1y]
        · have h1 : 27 * a1_3 = 30 * (9 * d) + 270 * z ^ 3 := by
            rw [← ha1_3, hd, hx1, hx1z]
          linarith only [h1, hzy]
        · linarith only [hd, hzy]
        · intro p hp hp2 hp3 ⟨hpv, hp3a⟩
          have hp5 : p ≠ 5 := by
            rintro rfl
            apply h5_not_nm
            rw [hnm_27]
            exact dvd_mul_of_dvd_right (dvd_add (dvd_pow hpv (by decide))
              (dvd_mul_of_dvd_right (dvd_pow hp3a (by decide)) 3)) 27
          have hp30x : (p : ℤ) ∣ 30 * D + x := by
            rw [ha1_3]
            obtain ⟨q, hq⟩ := hp3a
            exact ⟨9 * q, by linarith only [hq]⟩
          exact hcop_uv_gen p hp hp2 hp3 hp5 ⟨hp30x, hpv⟩
      · -- Case B: x = 540 * x1, nm = 432 * nm1, x1 * nm1 = d^3
        have h540x : (540 : ℤ) ∣ x :=
          dvd_mul_bezout h27x (dvd_mul_bezout h4x h5_x (-1) 1 (by ring)) 3 (-4) (by ring)
        have h432nm : (432 : ℤ) ∣ nm :=
          dvd_mul_bezout ⟨v ^ 2 + 3 * (3 * a1_3) ^ 2, hnm_27⟩ h16nm 3 (-5) (by ring)
        obtain ⟨x1, hx1⟩ := h540x
        obtain ⟨nm1, hnm1⟩ := h432nm
        have hx1_pos : 0 < x1 := by linarith only [hx_pos, hx1]
        have hnm1_pos : 0 < nm1 := by linarith only [hnm_pos, hnm1]
        have hd_pos : 0 < d := by linarith only [hD, hd]
        have hmul1 : x1 * nm1 = d ^ 3 := by
          have h1 : 540 * 432 * (x1 * nm1) = 540 * 432 * d ^ 3 := by
            calc 540 * 432 * (x1 * nm1) = x * nm := by rw [hx1, hnm1]; ring
              _ = 320 * D ^ 3 := hprod
              _ = 540 * 432 * d ^ 3 := by rw [hd]; ring
          linarith only [h1]
        have h2_nm1 : ¬ (2 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h32nm ⟨27 * q, by rw [hnm1, hq]; ring⟩
        have h3_nm1 : ¬ (3 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h81_not_nm ⟨16 * q, by rw [hnm1, hq]; ring⟩
        have h5_nm1 : ¬ (5 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h5_not_nm ⟨432 * q, by rw [hnm1, hq]; ring⟩
        have hcop1 : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ x1 ∧ (p : ℤ) ∣ nm1) := by
          intro p hp ⟨hpx1, hpnm1⟩
          have hp2 : p ≠ 2 := fun h => h2_nm1 (by simpa [h] using hpnm1)
          have hp3 : p ≠ 3 := fun h => h3_nm1 (by simpa [h] using hpnm1)
          have hp5 : p ≠ 5 := fun h => h5_nm1 (by simpa [h] using hpnm1)
          exact hcop_p p hp hp2 hp3 hp5
            ⟨dvd_mul_of_dvd_right hpx1 540 |>.trans ⟨1, by rw [hx1]; ring⟩,
             dvd_mul_of_dvd_right hpnm1 432 |>.trans ⟨1, by rw [hnm1]; ring⟩⟩
        obtain ⟨z, y, hz, hy, hx1z, hnm1y, hzy⟩ := coprime_cube_split hx1_pos hnm1_pos hd_pos hmul1 hcop1
        have h2y : ¬ (2 : ℤ) ∣ y := fun h => h2_nm1 (by rw [hnm1y]; exact dvd_pow h (by decide))
        have h3y : ¬ (3 : ℤ) ∣ y := fun h => h3_nm1 (by rw [hnm1y]; exact dvd_pow h (by decide))
        obtain ⟨v2, hv2⟩ := h2v
        have h2a1 : (2 : ℤ) ∣ a1_3 := by
          obtain ⟨q, hq⟩ := h2_30x
          have : 27 * a1_3 = 2 * q := by linarith only [ha1_3, hq]
          exact ⟨q - 13 * a1_3, by linarith only [this]⟩
        obtain ⟨a1_6, ha1_6⟩ := h2a1
        refine ⟨z, y, v2, 3 * a1_6, hz, hy, h2y, h3y, ⟨a1_6, rfl⟩, ?_, ?_, ?_, ?_⟩
        · have h1 : 432 * y ^ 3 = 27 * ((2 * v2) ^ 2 + 3 * (3 * (2 * a1_6)) ^ 2) := by
            rw [← hnm1y, ← hnm1, hnm_27, hv2, ha1_6]
          linarith only [h1]
        · have h1 : 54 * a1_6 = 30 * (9 * d) + 540 * z ^ 3 := by
            rw [← hx1z, ← hx1, ← hd]
            linarith only [ha1_3, ha1_6]
          linarith only [h1, hzy]
        · linarith only [hd, hzy, hd_pos]
        · intro p hp hp2 hp3 ⟨hpv2, hp3a6⟩
          have hpv : (p : ℤ) ∣ v := by rw [hv2]; exact dvd_mul_of_dvd_right hpv2 2
          have hp30x : (p : ℤ) ∣ 30 * D + x := by
            rw [ha1_3, ha1_6]
            obtain ⟨q, hq⟩ := hp3a6
            exact ⟨18 * q, by linarith only [hq]⟩
          have hp5 : p ≠ 5 := by
            rintro rfl
            apply h5_not_nm
            dsimp only [nm]
            exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hpv (by decide)) 27) (dvd_pow hp30x (by decide))
          exact hcop_uv_gen p hp hp2 hp3 hp5 ⟨hp30x, hpv⟩
    obtain ⟨z, y, u0, v0, hz, hy, h2y, h3y, h3v0, hnorm0, hv0eq, hD_lb, hcop0⟩ := hunif
    obtain ⟨m, n, h4y, _, h4v0⟩ := eCube_params hy hnorm0 h3v0 h2y h3y hcop0
    rw [hv0eq] at h4v0
    exact C1_finish_3dvd hz hD_lb h4y h4v0
  · -- Branch ¬(3 ∣ D): 3 ∤ x, 3 ∤ nm
    have h3x : ¬ (3 : ℤ) ∣ x := by
      intro ⟨q, hq⟩
      exact h3D ⟨3 * (r + w) - 3 * q - 3 * D, by dsimp only [x] at hq; omega⟩
    have h3nm : ¬ (3 : ℤ) ∣ nm := by
      intro h3
      have h3_30x : (3 : ℤ) ∣ (30 * D + x) ^ 2 := by
        obtain ⟨q, hq⟩ := h3
        exact ⟨q - 9 * v ^ 2, by dsimp only [nm] at hq; linarith⟩
      have h3_lin : (3 : ℤ) ∣ 30 * D + x :=
        (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow h3_30x
      exact h3x (by obtain ⟨q, hq⟩ := h3_lin; exact ⟨q - 10 * D, by linarith⟩)
    -- Unify Case A (v_2(nm) = 2) and Case B (v_2(nm) = 4) into (z, y, u0, v0)
    have hunif : ∃ z y u0 v0 : ℤ, 0 < z ∧ 0 < y ∧ ¬ (2 : ℤ) ∣ y ∧ ¬ (3 : ℤ) ∣ y ∧
        (3 : ℤ) ∣ v0 ∧ u0 ^ 2 + 3 * v0 ^ 2 = 4 * y ^ 3 ∧
        u0 = 15 * z * y + 10 * z ^ 3 ∧ z * y ≤ 2 * D ∧
        (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬ ((p : ℤ) ∣ u0 ∧ (p : ℤ) ∣ v0)) := by
      rcases h2_dich with ⟨h4nm, h8nm, h2x⟩ | ⟨h16nm, h32nm, h4x, h2v, h2_30x⟩
      · -- Case A: x = 10 * x1, nm = 4 * nm1, x1 * nm1 = (2 * D)^3
        have h10x : (10 : ℤ) ∣ x := dvd_mul_bezout h2x h5_x (-2) 1 (by ring)
        obtain ⟨x1, hx1⟩ := h10x
        obtain ⟨nm1, hnm1⟩ := h4nm
        have hx1_pos : 0 < x1 := by linarith only [hx_pos, hx1]
        have hnm1_pos : 0 < nm1 := by linarith only [hnm_pos, hnm1]
        have hmul1 : x1 * nm1 = (2 * D) ^ 3 := by
          have h1 : 40 * (x1 * nm1) = 40 * (2 * D) ^ 3 := by
            calc 40 * (x1 * nm1) = x * nm := by rw [hx1, hnm1]; ring
              _ = 320 * D ^ 3 := hprod
              _ = 40 * (2 * D) ^ 3 := by ring
          linarith only [h1]
        have h2_nm1 : ¬ (2 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h8nm ⟨q, by rw [hnm1, hq]; ring⟩
        have h3_nm1 : ¬ (3 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h3nm ⟨4 * q, by rw [hnm1, hq]; ring⟩
        have h5_nm1 : ¬ (5 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h5_not_nm ⟨4 * q, by rw [hnm1, hq]; ring⟩
        have hcop1 : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ x1 ∧ (p : ℤ) ∣ nm1) := by
          intro p hp ⟨hpx1, hpnm1⟩
          have hp2 : p ≠ 2 := fun h => h2_nm1 (by simpa [h] using hpnm1)
          have hp3 : p ≠ 3 := fun h => h3_nm1 (by simpa [h] using hpnm1)
          have hp5 : p ≠ 5 := fun h => h5_nm1 (by simpa [h] using hpnm1)
          exact hcop_p p hp hp2 hp3 hp5
            ⟨dvd_mul_of_dvd_right hpx1 10 |>.trans ⟨1, by rw [hx1]; ring⟩,
             dvd_mul_of_dvd_right hpnm1 4 |>.trans ⟨1, by rw [hnm1]; ring⟩⟩
        obtain ⟨z, y, hz, hy, hx1z, hnm1y, hzy⟩ :=
          coprime_cube_split hx1_pos hnm1_pos (by linarith only [hD]) hmul1 hcop1
        have h2y : ¬ (2 : ℤ) ∣ y := fun h => h2_nm1 (by rw [hnm1y]; exact dvd_pow h (by decide))
        have h3y : ¬ (3 : ℤ) ∣ y := fun h => h3_nm1 (by rw [hnm1y]; exact dvd_pow h (by decide))
        refine ⟨z, y, 30 * D + x, 3 * v, hz, hy, h2y, h3y, ⟨v, rfl⟩, ?_, ?_, by linarith only [hzy], ?_⟩
        · have h1 : (30 * D + x) ^ 2 + 3 * (3 * v) ^ 2 = nm := by dsimp only [nm]; ring
          linarith only [h1, hnm1, hnm1y]
        · rw [hx1, hx1z]; linarith only [hzy]
        · intro p hp hp2 hp3 ⟨hp30x, hp3v⟩
          have hpv : (p : ℤ) ∣ v := by
            have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
            rcases hp_int.dvd_or_dvd hp3v with h3 | hv'
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (Int.ofNat_dvd.mp h3)) hp3
            · exact hv'
          have hp5 : p ≠ 5 := by
            rintro rfl
            apply h5_not_nm
            dsimp only [nm]
            exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hpv (by decide)) 27) (dvd_pow hp30x (by decide))
          exact hcop_uv_gen p hp hp2 hp3 hp5 ⟨hp30x, hpv⟩
      · -- Case B: x = 20 * x1, nm = 16 * nm1, x1 * nm1 = D^3
        have h20x : (20 : ℤ) ∣ x := dvd_mul_bezout h4x h5_x (-1) 1 (by ring)
        obtain ⟨x1, hx1⟩ := h20x
        obtain ⟨nm1, hnm1⟩ := h16nm
        have hx1_pos : 0 < x1 := by linarith only [hx_pos, hx1]
        have hnm1_pos : 0 < nm1 := by linarith only [hnm_pos, hnm1]
        have hmul1 : x1 * nm1 = D ^ 3 := by
          have h1 : 320 * (x1 * nm1) = 320 * D ^ 3 := by
            calc 320 * (x1 * nm1) = x * nm := by rw [hx1, hnm1]; ring
              _ = 320 * D ^ 3 := hprod
          linarith only [h1]
        have h2_nm1 : ¬ (2 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h32nm ⟨q, by rw [hnm1, hq]; ring⟩
        have h3_nm1 : ¬ (3 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h3nm ⟨16 * q, by rw [hnm1, hq]; ring⟩
        have h5_nm1 : ¬ (5 : ℤ) ∣ nm1 := fun ⟨q, hq⟩ => h5_not_nm ⟨16 * q, by rw [hnm1, hq]; ring⟩
        have hcop1 : ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ x1 ∧ (p : ℤ) ∣ nm1) := by
          intro p hp ⟨hpx1, hpnm1⟩
          have hp2 : p ≠ 2 := fun h => h2_nm1 (by simpa [h] using hpnm1)
          have hp3 : p ≠ 3 := fun h => h3_nm1 (by simpa [h] using hpnm1)
          have hp5 : p ≠ 5 := fun h => h5_nm1 (by simpa [h] using hpnm1)
          exact hcop_p p hp hp2 hp3 hp5
            ⟨dvd_mul_of_dvd_right hpx1 20 |>.trans ⟨1, by rw [hx1]; ring⟩,
             dvd_mul_of_dvd_right hpnm1 16 |>.trans ⟨1, by rw [hnm1]; ring⟩⟩
        obtain ⟨z, y, hz, hy, hx1z, hnm1y, hzy⟩ := coprime_cube_split hx1_pos hnm1_pos hD hmul1 hcop1
        have h2y : ¬ (2 : ℤ) ∣ y := fun h => h2_nm1 (by rw [hnm1y]; exact dvd_pow h (by decide))
        have h3y : ¬ (3 : ℤ) ∣ y := fun h => h3_nm1 (by rw [hnm1y]; exact dvd_pow h (by decide))
        obtain ⟨v2, hv2⟩ := h2v
        obtain ⟨u2, hu2⟩ := h2_30x
        refine ⟨z, y, u2, 3 * v2, hz, hy, h2y, h3y, ⟨v2, rfl⟩, ?_, ?_, by linarith only [hzy, hD], ?_⟩
        · have h1 : 4 * (u2 ^ 2 + 3 * (3 * v2) ^ 2) = nm := by
            dsimp only [nm]; rw [hv2, hu2]; ring
          linarith only [h1, hnm1, hnm1y]
        · rw [hx1, hx1z] at hu2; linarith only [hu2, hzy]
        · intro p hp hp2 hp3 ⟨hpu2, hp3v2⟩
          have hpv2 : (p : ℤ) ∣ v2 := by
            have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
            rcases hp_int.dvd_or_dvd hp3v2 with h3 | hv'
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (Int.ofNat_dvd.mp h3)) hp3
            · exact hv'
          have hpv : (p : ℤ) ∣ v := by rw [hv2]; exact dvd_mul_of_dvd_right hpv2 2
          have hp30x : (p : ℤ) ∣ 30 * D + x := by rw [hu2]; exact dvd_mul_of_dvd_right hpu2 2
          have hp5 : p ≠ 5 := by
            rintro rfl
            apply h5_not_nm
            dsimp only [nm]
            exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hpv (by decide)) 27) (dvd_pow hp30x (by decide))
          exact hcop_uv_gen p hp hp2 hp3 hp5 ⟨hp30x, hpv⟩
    obtain ⟨z, y, u0, v0, hz, hy, h2y, h3y, h3v0, hnorm0, hu0eq, hD_lb, hcop0⟩ := hunif
    obtain ⟨m, n, h4y, h4u0, _⟩ := eCube_params hy hnorm0 h3v0 h2y h3y hcop0
    rw [hu0eq] at h4u0
    exact C1_finish_3ndvd hz hD_lb h4y h4u0

private lemma no_C1 : ∀ m : ℕ, ∀ r w D : ℤ, 0 < D → D.natAbs = m →
    r ≠ 0 → w ≠ 0 → r ^ 3 + w ^ 3 + 10 * r * w * D ≠ 40 * D ^ 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro r w D hD hm hr hw heq
    obtain ⟨r1, w1, D1, hD1, hle1, hr1, hw1, heq1, hprim1⟩ :=
      C1_strip_gcd D.natAbs r w D hD rfl hr hw heq
    obtain ⟨r2, w2, D2, hD2, hlt2, hr2, hw2, heq2⟩ :=
      C1_step hD1 hr1 hw1 heq1 hprim1
    have hlt : D2.natAbs < m := by omega
    exact ih D2.natAbs hlt r2 w2 D2 hD2 rfl hr2 hw2 heq2

private lemma no_rat_point (X Y : ℚ) (hX : X ≠ 10) : Y ^ 2 ≠ X ^ 3 - 5 * X ^ 2 - 100 := by
  intro heq
  let t := X - 10
  have ht : t ≠ 0 := sub_ne_zero.mpr hX
  have hE : Y ^ 2 = t ^ 3 + (5 * t + 20) ^ 2 := by
    dsimp only [t]; linarith
  obtain ⟨A, D, B, hD, hA, hgcd, _, _, hEint⟩ := E_int_of_rat ht hE
  obtain ⟨r, w, D', hD', hr, hw, hC1, _⟩ := C1_of_E hD hA hgcd hEint
  exact no_C1 D'.natAbs r w D' hD' rfl hr hw hC1

end Arxiv201206160H1

theorem OMA.solution : OMA.R_arxiv_2012_06160_R3.H1 := by
  intro X Y _ hX10
  exact Arxiv201206160H1.no_rat_point X Y (ne_of_lt hX10)
