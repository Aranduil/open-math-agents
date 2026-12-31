import FormalConjectures.OEIS.«228425»
import Mathlib

-- Reduction OeisA228425.conjecture_4.R2
-- Credit: @TheBeems
-- Unlike R1.H1.R1, use one short window to control all higher powers,
-- including squares. A natural window starts at the quadratic minimum.
namespace OMA.R_OeisA228425_conjecture_4_R2

open Filter

private lemma gap {a b e W : ℕ} (ha : 0 < a) (hab : a < b) (he : 2 ≤ e)
    (hw : W ^ 2 < a ^ e) : a ^ e + W < b ^ e := by
  have gt : W < a ^ (e - 1) := by
    by_contra! h
    have hle : a ^ e ≤ (a ^ (e - 1)) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right ha (by omega)
    exact (not_le_of_gt hw) (hle.trans (Nat.pow_le_pow_left h 2))
  have hstep : a ^ (e - 1) * (a + 1) ≤ b ^ (e - 1) * b :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hab.le _) hab
  have ax : a ^ (e - 1) * a = a ^ e := by
    rw [← pow_succ, show e - 1 + 1 = e by omega]
  have bx : b ^ (e - 1) * b = b ^ e := by
    rw [← pow_succ, show e - 1 + 1 = e by omega]
  rw [mul_add, mul_one, ax, bx] at hstep
  omega

/-- Distinct represented prime powers in one interval of length n/4.
This is the open distribution estimate, for both residue classes. -/
def H1 : Prop :=
  ∀ m : ℕ, 5 < m → (m ≡ 0 [MOD 6] ∨ m ≡ 4 [MOD 6]) →
    ∀ᶠ n : ℕ in atTop, ∃ A : ℕ, ∃ S : Finset ℕ,
      Nat.log 2 ((m + 5) * n ^ 2) + 1 < S.card ∧
      ∀ v ∈ S, A ≤ v ∧ v ≤ A + n / 4 ∧
        (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ v = p ^ e) ∧
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
          v = Nat.polygonalNumber 5 x + Nat.polygonalNumber m y

/-- Elementary size bounds for the polygonal sums. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 < m → ∀ᶠ n : ℕ in atTop,
    ∀ x y : ℕ, 0 < x → 0 < y → x + y = n →
      let v := Nat.polygonalNumber 5 x + Nat.polygonalNumber m y
      (n / 4) ^ 2 < v ∧ v < 2 ^ (Nat.log 2 ((m + 5) * n ^ 2) + 1)

theorem main : H1 → H2 → type_of% @OeisA228425.conjecture_4 := by
  classical
  intro many bounds m hm hmod
  filter_upwards [many m hm hmod, bounds m hm] with n hn size
  obtain ⟨A, S, hcard, hS⟩ := hn
  let K := Nat.log 2 ((m + 5) * n ^ 2) + 1
  by_contra noneFound
  have hw : ∀ v : ↥S, ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ e < K ∧
      v.val = p ^ e ∧ (n / 4) ^ 2 < p ^ e := by
    intro v
    obtain ⟨_, _, ⟨p, e, hp, he, hpow⟩, x, y, hx, hy, hs, hv⟩ := hS v.val v.property
    have htwo : 2 ≤ e := by
      by_contra! hf
      apply noneFound
      refine ⟨x, y, hx, hy, hs, ?_⟩
      rw [← hv, hpow, show e = 1 by omega, pow_one]
      exact hp
    have hsize : (n / 4) ^ 2 < p ^ e ∧ p ^ e < 2 ^ K := by
      rw [← hpow, hv]
      exact size x y hx hy hs
    have hlt : e < K := by
      by_contra! hge
      have hle : 2 ^ K ≤ p ^ e :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hge).trans (Nat.pow_le_pow_left hp.two_le e)
      exact (not_le_of_gt hsize.2) hle
    exact ⟨p, e, hp, htwo, hlt, hpow, hsize.1⟩
  choose p e hp he hlt hpow hlo using hw
  let f : ↥S → Fin K := fun v => ⟨e v, hlt v⟩
  have impossible (u v : ↥S) (heq : e u = e v) (hpq : p u < p v) : False := by
    have h := gap (hp u).pos hpq (he u) (hlo u)
    rw [← hpow u, heq, ← hpow v] at h
    have hu := (hS u.val u.property).1
    have hv := (hS v.val v.property).2.1
    omega
  have hf : Function.Injective f := by
    intro u v huv
    have heq : e u = e v := congrArg Fin.val huv
    rcases lt_trichotomy (p u) (p v) with h | h | h
    · exact (impossible u v heq h).elim
    · apply Subtype.ext
      rw [hpow u, hpow v, h, heq]
    · exact (impossible v u heq.symm h).elim
  have hc : S.card ≤ K := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  exact (not_le_of_gt hcard) hc

end OMA.R_OeisA228425_conjecture_4_R2