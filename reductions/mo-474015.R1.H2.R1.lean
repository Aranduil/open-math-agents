import OMAReductions.R_mo_474015_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

-- Reduction mo-474015.R1.H2.R1 by @qtyan0721, with OpenAI Codex (GPT-6).
-- Split off the singular denominators of a small cubic norm representation.
-- The regular branch is motivated by Entin and ChatGPT 6.3 Astra,
-- Hexagon 2612.04302v2, Theorem 3 (1.1), unconditional in the preprint.
-- We use no imported analytic result about cubic roots.
namespace OMA.R_mo_474015_R1_H2_R1

open Real Filter

-- The exceptional primes are indexed by a pair in a box of side O(P^(1/3)).
def H1 : Prop :=
  ∃ N : ℕ, ∀ P H : ℕ, N ≤ P → H^3 ≤ 2*P →
    (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3} : Set ℕ).ncard : ℝ) * Real.log P ≤ (P : ℝ)/512

-- Only regular inverse residues for prime divisors of cubic norms.
-- The cardinality counts primes, not triples. The power saving is uniform in X.
def H2 : Prop :=
  ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∃ N : ℕ, ∀ P H X : ℕ, N ≤ P → H^3 ≤ 2*P →
    1 ≤ X → X ≤ P →
    (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard : ℝ) ≤
      C * ((X : ℝ) / Real.log P + (P : ℝ) ^ (1 - c))


/-- A convenient lower bound from the lcm argument. -/
theorem primeLogLower {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ) / 3 ≤ (Nat.primeCounting n : ℝ) * log n := by
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / 2^3 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow] at hlog
  push_cast at hlog
  have hl := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  nlinarith [log_two_gt_d9, log_two_lt_d9]

/-- An eventual bound in doubling intervals yields a subsequential
    cumulative bound. No prime number theorem is required. -/
theorem doublingDensity {B : ℕ → ℕ} {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → ((B (2*n) : ℝ) - B n) * log n ≤ n / (256 : ℝ)) :
    ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 13 * B n ≤ Nat.primeCounting n := by
  intro M
  by_contra! hbad
  let F (n : ℕ) : ℝ := (B n : ℝ) * log n / n
  let K := max 16 (max M N)
  have hdrop (n : ℕ) (hn : K ≤ n) : F (2*n) ≤ F n - 1/400 := by
    have h16 : 16 ≤ n := by unfold K at hn; omega
    have h4 : (2 : ℝ)^2 ≤ n := by norm_num; exact_mod_cast (show 4 ≤ n by omega)
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have haux : log (2 * (n : ℝ)) ≤ 3/2 * log n := by
      rw [Real.log_mul (by norm_num) hp.ne']
      linarith
    have hπ : (Nat.primeCounting n : ℝ) ≤ 13 * B n := by
      exact_mod_cast (hbad n (by unfold K at hn; omega)).le
    have hl := (primeLogLower h16).trans (mul_le_mul_of_nonneg_right hπ
      (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))))
    have hb := mul_le_mul_of_nonneg_left haux (Nat.cast_nonneg (B (2*n)) (α := ℝ))
    have hg := h n (by unfold K at hn; omega)
    unfold F
    push_cast
    field_simp
    linarith
  have hi (k : ℕ) : F (2^k * K) ≤ F K - k / 400 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := hdrop (2^k * K) (Nat.le_mul_of_pos_left _ (by positivity))
      rw [pow_succ', mul_assoc]
      push_cast
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (400 * F K)
  have hp : 1 ≤ 2^k * K :=
    (show 1 ≤ K by unfold K; omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hF : 0 ≤ F (2^k * K) := div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (by exact_mod_cast hp))) (Nat.cast_nonneg _)
  linarith [hi k]

theorem noCube (u v : ℤ) (h : u^3 = 2*v^3) : u = 0 ∧ v = 0 := by
  suffices ∀ n : ℕ, ∀ x y : ℤ, y.natAbs = n → x^3 = 2*y^3 → x = 0 ∧ y = 0 from
    this _ u v rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hy he
    by_cases hz : y = 0
    · subst y
      simp at he
      exact ⟨he, rfl⟩
    have ex : 2 ∣ x := by
      apply (by norm_num; exact Nat.prime_two : Prime (2 : ℤ)).dvd_of_dvd_pow (n := 3)
      rw [he]
      exact dvd_mul_right _ _
    obtain ⟨z, rfl⟩ := ex
    have hy3 : y^3 = 2*(2*z^3) := by linarith
    have ey : 2 ∣ y := by
      apply (by norm_num; exact Nat.prime_two : Prime (2 : ℤ)).dvd_of_dvd_pow (n := 3)
      rw [hy3]
      exact dvd_mul_right _ _
    obtain ⟨w, rfl⟩ := ey
    have hi := ih w.natAbs (by omega) z w rfl (by linarith)
    omega

theorem normIdentity {R : Type*} [CommRing R] (t u v a : R)
    (ha : a^3 = 2) (ht : t+u*a+v*a^2 = 0) :
    t^3 + 2*u^3 + 4*v^3 - 6*t*u*v = 0 ∧
    (u^3-2*v^3)*a = 4*u*v^2-u^2*t-v*t^2 := by
  have he : t = -(u*a+v*a^2) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc, ht])
  rw [he]
  constructor
  · linear_combination -(a^3*v^3 + 3*a^2*u*v^2 + 3*a*u^2*v + u^3 + 2*v^3)*ha
  · linear_combination (2*u*v^2 + a*v^3)*ha

theorem eliminant {R : Type*} [CommRing R] (t u v : R) :
    (4*u*v^2-u^2*t-v*t^2)^3 - 2*(u^3-2*v^3)^3 =
    (t^3+2*u^3+4*v^3-6*t*u*v) *
    (-t^3*v^3-3*t^2*u^2*v^2+t*(-3*u^4*v+6*u*v^4)-u^6+8*u^3*v^3+4*v^6) := by
  ring

theorem boxSize (P : ℕ) : ∃ H : ℕ, H^3 ≤ 2*P ∧ 2*P < (H+1)^3 := by
  have hex : ∃ n : ℕ, 2*P < (n+1)^3 :=
    ⟨2*P, lt_of_lt_of_le (by omega : 2*P < 2*P+1) (Nat.le_self_pow (by decide) _)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h : Nat.find hex = 0
  · simp [h]
  have hh := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  rw [Nat.sub_add_cancel (by omega)] at hh
  exact le_of_not_gt hh

theorem smallRelation {H p : ℕ} (hp : p.Prime) (hh : H < p) (hbox : p < (H+1)^3)
    (a : ZMod p) :
    ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
      u^3-2*v^3 ≠ 0 ∧ (t : ZMod p)+u*a+v*a^2 = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let f (x : Fin (H+1) × Fin (H+1) × Fin (H+1)) : ZMod p :=
    x.1.val + x.2.1.val*a + x.2.2.val*a^2
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      ← mul_assoc, ← sq, ← pow_succ]
    exact hbox)
  let t : ℤ := (x.1.val : ℤ) - y.1.val
  let u : ℤ := (x.2.1.val : ℤ) - y.2.1.val
  let v : ℤ := (x.2.2.val : ℤ) - y.2.2.val
  have hr : (t : ZMod p)+u*a+v*a^2 = 0 := by
    unfold t u v
    push_cast
    unfold f at he
    linear_combination he
  refine ⟨t,u,v,by unfold t; rw [abs_le]; omega,by unfold u; rw [abs_le]; omega,by unfold v; rw [abs_le]; omega,?_,hr⟩
  intro hzero
  obtain ⟨hu,hv⟩ := noCube u v (sub_eq_zero.mp hzero)
  simp [hu,hv] at hr
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  have ht : t = 0 := by
    by_contra hne'
    have ht' := Int.le_of_dvd (abs_pos.mpr hne') ((dvd_abs _ _).mpr hd)
    have ht0 : |t| ≤ (H : ℤ) := by unfold t; rw [abs_le]; omega
    omega
  unfold u at hu
  unfold v at hv
  unfold t at ht
  apply hne
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem cover {P H X : ℕ} (hP : 2 ≤ P) (hH : H^3 ≤ 2*P) (hbox : 2*P < (H+1)^3)
    {ε : ℝ} (he : 0 < ε) (hX : ⌊2*ε*P⌋₊ ≤ X) :
    ({p : ℕ | p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)} : Set ℕ).ncard ≤ ({p : ℕ | p ≤ P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)} : Set ℕ).ncard +
      (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3} : Set ℕ).ncard + ({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard) := by
  let S : Set ℕ := {p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3}
  let R : Set ℕ := {p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)}
  let A : Set ℕ := {p : ℕ | p ≤ P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)}
  let B : Set ℕ := {p : ℕ | p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)}
  have hs : B ⊆ A ∪ (S ∪ R) := by
    rintro p ⟨hp,hpr,hmod,a,ha,hcut⟩
    by_cases hl : p ≤ P
    · exact Or.inl ⟨hl,hpr,hmod,a,ha,hcut⟩
    have : NeZero p := ⟨hpr.ne_zero⟩
    have hh : H < p := by
      by_contra! hle
      have hl2 : 2 < p := by omega
      have hpow := Nat.pow_le_pow_left hle 3
      nlinarith [show 2*p < p^3 by nlinarith]
    obtain ⟨t,u,v,ht,hu,hv,hq,hr⟩ := smallRelation hpr hh (hp.trans_lt hbox) a
    right
    by_cases hd : (p : ℤ) ∣ u^3-2*v^3
    · exact Or.inl ⟨by omega,hp,hpr,u,v,hu,hv,hq,hd⟩
    obtain ⟨hf,hb⟩ := normIdentity (t : ZMod p) u v a ha hr
    have hf0 : t^3+2*u^3+4*v^3-6*t*u*v ≠ 0 := by
      intro heq
      have hk := eliminant t u v
      rw [heq, zero_mul] at hk
      exact hq (noCube _ _ (sub_eq_zero.mp hk)).2
    refine Or.inr ⟨by omega,hp,hpr,hmod,t,u,v,ht,hu,hv,hf0,?_,hd,a.val,?_,?_,?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hf
    · by_contra! hz
      have haz : a = 0 := by
        apply ZMod.val_injective p
        rw [ZMod.val_zero]
        omega
      have heq : (2 : ZMod p) = 0 := by simpa [haz] using ha.symm
      have hx := ZMod.val_ofNat_of_lt (n := p) (a := 2) (by omega)
      rw [heq,ZMod.val_zero] at hx
      exact (by decide : (0 : ℕ) ≠ 2) hx
    · refine le_trans (Nat.le_floor (hcut.trans ?_)) hX
      have hpr' : (p : ℝ) ≤ 2*P := by exact_mod_cast hp
      linarith [mul_le_mul_of_nonneg_left hpr' he.le]
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, sub_eq_zero]
      exact hb
  have hfin : (A ∪ (S ∪ R)).Finite := (Set.finite_le_nat (2*P)).subset (by
    rintro p (h|h|h)
    · exact h.1.trans (by omega)
    · exact h.2.1
    · exact h.2.1)
  exact (Set.ncard_le_ncard hs hfin).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_union_le _ _) _))

-- Use the saving only after multiplying the estimate by log P.
theorem regularBound (h : H2) : ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ P H : ℕ, N ≤ P →
    H^3 ≤ 2*P → ∃ X : ℕ, ⌊2*ε*P⌋₊ ≤ X ∧
      (({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard : ℝ) * log P ≤ (P : ℝ)/512 := by
  obtain ⟨C,c,hC,hc,N,h⟩ := h
  have hpos : 0 < C := by linarith
  let ε : ℝ := 1/(2048*C)
  have he : 0 < ε := by unfold ε; positivity
  have hce : 2048*C*ε = 1 := by unfold ε; field_simp
  have hsmall : 2*ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hC he.le]
  obtain ⟨L,hL⟩ := exists_nat_gt (1/(2*ε))
  have hs := (isLittleO_log_rpow_atTop hc).bound (show (0 : ℝ) < 2*ε by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually hs)
  refine ⟨ε,he,max 2 (max N (max L K)),?_⟩
  intro P H hP hH
  have hp : 1 < (P : ℝ) := by exact_mod_cast (show 1 < P by omega)
  have hp0 : 0 < (P : ℝ) := by linarith
  have hl := log_pos hp
  let X := ⌊2*ε*P⌋₊
  have hxl : 1 ≤ X := by
    apply Nat.le_floor
    have hlt := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp hL
    have hlp : (L : ℝ) ≤ P := by exact_mod_cast (show L ≤ P by omega)
    push_cast
    linarith [mul_le_mul_of_nonneg_left hlp he.le]
  have hxf : (X : ℝ) ≤ 2*ε*P := Nat.floor_le (by positivity)
  have hxu : X ≤ P := by
    have hi : (X : ℝ) ≤ P := hxf.trans (by simpa using mul_le_mul_of_nonneg_right hsmall hp0.le)
    exact_mod_cast hi
  refine ⟨X,le_rfl,?_⟩
  have hb : log P ≤ 2*ε*(P : ℝ)^c := by
    have hh : ‖log P‖ ≤ 2*ε*‖(P : ℝ)^c‖ := hK P (by omega)
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl,
      abs_of_pos (Real.rpow_pos_of_pos hp0 _)] at hh
  have hpow : (P : ℝ)^(1-c)*log P ≤ 2*ε*P := by
    apply (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hp0.le (1-c))).trans
    rw [← mul_assoc, mul_comm _ (2*ε), mul_assoc, ← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_right (h P H X (by omega) hH hxl hxu) hl.le
  apply hh.trans
  rw [mul_assoc C, add_mul, div_mul_cancel₀ _ hl.ne']
  calc
    _ ≤ C * (2*ε*P + 2*ε*P) := mul_le_mul_of_nonneg_left (add_le_add hxf hpow) hpos.le
    _ = (P : ℝ)/512 := by linear_combination (P : ℝ)/512 * hce

theorem main : H1 → H2 → OMA.R_mo_474015_R1.H2 := by
  rintro ⟨N,hN⟩ hreg
  obtain ⟨ε,he,L,hL⟩ := regularBound hreg
  refine ⟨ε,he,?_⟩
  let B (P : ℕ) := ({p : ℕ | p ≤ P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ a : ZMod p, a ^ 3 = 2 ∧ (a.val : ℝ) ≤ ε * (p : ℝ)} : Set ℕ).ncard
  apply doublingDensity (B := B) (N := max 2 (max N L))
  intro P hP
  obtain ⟨H,hH,hbox⟩ := boxSize P
  obtain ⟨X,hX,hr⟩ := hL P H (by omega) hH
  have hs := hN P H (by omega) hH
  have hi : (B (2*P) : ℝ) ≤ B P +
      ((({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ ∃ u v : ℤ, |u| ≤ (H : ℤ) ∧
      |v| ≤ (H : ℤ) ∧ u^3 - 2*v^3 ≠ 0 ∧ (p : ℤ) ∣ u^3 - 2*v^3} : Set ℕ).ncard : ℝ) + ({p : ℕ | P < p ∧ p ≤ 2*P ∧ p.Prime ∧ p % 3 = 1 ∧
      ∃ t u v : ℤ, |t| ≤ (H : ℤ) ∧ |u| ≤ (H : ℤ) ∧ |v| ≤ (H : ℤ) ∧
        t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ≠ 0 ∧
        (p : ℤ) ∣ t^3 + 2*u^3 + 4*v^3 - 6*t*u*v ∧ ¬ (p : ℤ) ∣ u^3 - 2*v^3 ∧
        ∃ n : ℕ, 1 ≤ n ∧ n ≤ X ∧
          (p : ℤ) ∣ (u^3 - 2*v^3)*n - (4*u*v^2 - u^2*t - v*t^2)} : Set ℕ).ncard) := by
    exact_mod_cast cover (by omega : 2 ≤ P) hH hbox he hX
  have hi' := mul_le_mul_of_nonneg_right hi (Real.log_natCast_nonneg P)
  linarith only [hi',hs,hr]

end OMA.R_mo_474015_R1_H2_R1
