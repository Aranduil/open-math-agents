import OMAStatements.S_mo_515349
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
Prime-supported discrete mean square at zeta zeros. This follows Luigi A.'s
Landau–Gonek argument in https://mathoverflow.net/questions/515349.
After expanding with p > q, divide the kernel at p/q by p. The nearest
prime power m lies in [2,2p/q] and log(p/q) ≤ 2 log m. Summing over all
prime powers m ≤ 2T/q gives a nonnegative majorant. The shifted estimate
is applied with centres q and mq, using division by zero = 0 at equality.
-/

namespace OMA.R_mo_515349_R1

open OMA.S_mo_515349 Real Finset

/-- Landau–Gonek, restricted to ratios of distinct primes. The main
term vanishes since a reduced denominator q > 1 rules out prime powers. -/
def H1 : Prop :=
  RiemannHypothesis →
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, exp 1 < T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ h : (criticalZeros T).Finite,
        ∀ p q : ℕ, p.Prime → q.Prime → q < p → (p : ℝ) ≤ T →
        ∃ m : ℕ, IsPrimePow m ∧ (m : ℝ) ≤ 2*T/q ∧
          ‖∑ ρ ∈ h.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * ((p : ℂ)^ρ / (q : ℂ)^ρ)‖ / (p : ℝ) ≤
            C * (log T * log (log T) / q + log T / |(p : ℝ) - q| +
              log m / |(p : ℝ) - (m*q : ℕ)|)

/-- A shifted reciprocal estimate for primes, uniformly in the integer centre. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ T₀ : ℝ, exp 1 < T₀ ∧
    ∀ T : ℝ, T₀ ≤ T → ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime ∧ (p : ℝ) ≤ T) →
      ∀ M : ℕ, ∑ p ∈ A, log p / |(p : ℝ) - M| ≤ B * (log T * log (log T))

/-- The prime mass, its reciprocal-weighted version, and the mass of
all prime powers weighted by the logarithm of the whole power. -/
def H3 : Prop :=
  ∃ D : ℝ, 0 < D ∧
    (∀ T : ℝ, exp 1 ≤ T → ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime ∧ (p : ℝ) ≤ T) →
      (∑ p ∈ A, log p) ≤ D*T ∧ (∑ p ∈ A, log p / p) ≤ D*log T) ∧
    ∀ X : ℝ, 1 ≤ X →
      (∑ m ∈ Ioc 0 ⌊X⌋₊ with IsPrimePow m, log m) ≤ D*X

/-- Finiteness and the upper triangle of the expansion, for the exact
polynomial, diagonal and multiplicities in the statement. -/
def H4 : Prop :=
  ∀ T : ℝ, 0 < T → ∃ h : (criticalZeros T).Finite,
    ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) →
      |(∑ ρ ∈ h.toFinset, OMA.S_mo_515349.multiplicity ρ * ‖primePolynomial A ρ‖ ^ 2) -
        (∑ ρ ∈ h.toFinset, OMA.S_mo_515349.multiplicity ρ) * diagonal A| ≤
        2 * ∑ q ∈ A, ∑ p ∈ A with q < p, log q * (log p *
          (‖∑ ρ ∈ h.toFinset, (OMA.S_mo_515349.multiplicity ρ : ℂ) * ((p : ℂ)^ρ / (q : ℂ)^ρ)‖ / (p : ℝ)))

-- The estimates start here.

/- Sum the three error terms with the smaller prime fixed. -/
set_option maxHeartbeats 900000 in
lemma one_column (T C B D : ℝ) (hT : exp 1 < T) (hC : 0 < C) (hB : 0 < B)
    (q : ℕ) (hq : q.Prime) (hqt : (q : ℝ) ≤ T)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime ∧ (p : ℝ) ≤ T)
    (hf : (∑ p ∈ A, log p) ≤ D*T)
    (hshift : ∀ M : ℕ, ∑ p ∈ A, log p / |(p : ℝ) - M| ≤ B * (log T * log (log T)))
    (hpow : ∀ X : ℝ, 1 ≤ X →
      (∑ m ∈ Ioc 0 ⌊X⌋₊ with IsPrimePow m, log m) ≤ D*X)
    (K : ℕ → ℝ)
    (hK : ∀ p ∈ A, q < p → ∃ m : ℕ, IsPrimePow m ∧ (m : ℝ) ≤ 2*T/q ∧
      K p ≤ C * (log T * log (log T) / q + log T / |(p : ℝ) - q| +
        log m / |(p : ℝ) - (m*q : ℕ)|)) :
    ∑ p ∈ A with q < p, log p * K p ≤
      (C*D*(1+2*B)*T*log T*log (log T)) / q + C*B*(log T)^2*log (log T) := by
  have qt : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have tp : 0 < T := (exp_pos _).trans hT
  have l1 : 1 < log T := (lt_log_iff_exp_lt tp).mpr hT
  have lp : 0 < log T := by linarith
  have ll : 0 < log (log T) := log_pos l1
  have ltq : 1 ≤ 2*T/q := (one_le_div qt).mpr (by linarith)
  let W := (Ioc 0 ⌊2*T/q⌋₊).filter IsPrimePow
  let shift := fun M p : ℕ => log p / |(p : ℝ) - M|
  let F := fun p : ℕ => log p * (log T * log (log T) / q) + log T * shift q p +
    ∑ m ∈ W, log m * shift (m*q) p
  have lpos : ∀ p ∈ A, 0 ≤ log p :=
    fun p hp => log_nonneg (by exact_mod_cast (hA p hp).1.one_le)
  have mpos : ∀ m ∈ W, 0 ≤ log m := by
    intro m hm
    exact log_nonneg (by exact_mod_cast (mem_filter.mp hm).2.one_lt.le)
  have shiftpos (M p : ℕ) (hp : p ∈ A) : 0 ≤ shift M p :=
    div_nonneg (lpos p hp) (abs_nonneg _)
  have hfpos (p : ℕ) (hp : p ∈ A) : 0 ≤ F p := by
    exact add_nonneg (add_nonneg (mul_nonneg (lpos p hp) (by positivity))
      (mul_nonneg lp.le (shiftpos q p hp)))
      (sum_nonneg fun m hm => mul_nonneg (mpos m hm) (shiftpos _ p hp))
  have aux : (∑ p ∈ A, ∑ m ∈ W, log m * shift (m*q) p) ≤
      D*(2*T/q) * (B * (log T * log (log T))) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ m ∈ W, log m * (B * (log T * log (log T))) := by
        refine sum_le_sum fun m hm => ?_
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (hshift (m*q)) (mpos m hm)
      _ ≤ _ := by
        rw [←sum_mul]
        exact mul_le_mul_of_nonneg_right (hpow _ ltq) (by positivity)
  calc
    _ ≤ ∑ p ∈ A with q < p, C * F p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨ha,lt⟩ := mem_filter.mp hp
      obtain ⟨m,hm,ml,le⟩ := hK p ha lt
      have mw : m ∈ W := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm.pos,
        (Nat.le_floor_iff (by positivity)).mpr ml⟩,hm⟩
      refine (mul_le_mul_of_nonneg_left le (lpos _ ha)).trans ?_
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hC.le
      dsimp only [F]
      have low : log m * shift (m*q) p ≤ ∑ j ∈ W, log j * shift (j*q) p :=
        single_le_sum (fun j hj => mul_nonneg (mpos j hj) (shiftpos (j*q) p ha)) mw
      dsimp only [shift] at low ⊢
      refine le_trans ?_ (add_le_add_right low (log p * (log T * log (log T) / q) +
        log T * (log p / |(p : ℝ) - q|)))
      exact le_of_eq (by ring)
    _ ≤ ∑ p ∈ A, C * F p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun p hp _ => mul_nonneg hC.le (hfpos p hp))
    _ ≤ C * (D*T*(log T*log (log T)/q) + log T*(B*(log T*log (log T))) +
        D*(2*T/q)*(B*(log T*log (log T)))) := by
      rw [←mul_sum]
      simp only [F,sum_add_distrib,←sum_mul,←mul_sum]
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hf (by positivity))
        (mul_le_mul_of_nonneg_left (hshift q) lp.le)) aux
    _ = _ := by ring

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_515349.main := by
  intro he hs hm ht rh
  obtain ⟨C,hC,U,hu,e⟩ := he rh
  obtain ⟨B,hB,V,hv,b⟩ := hs
  obtain ⟨D,hD,f,g⟩ := hm
  refine ⟨2*(C*D*(1+2*B)*D + C*B*D), by positivity, max U V, lt_max_of_lt_left hu, ?_⟩
  intro T hT
  obtain ⟨hU,hV⟩ := max_le_iff.mp hT
  have h1 := hu.trans_le hU
  have tp := (exp_pos _).trans h1
  have l1 := (lt_log_iff_exp_lt tp).mpr h1
  have lp : 0 < log T := by linarith
  have ll : 0 < log (log T) := log_pos l1
  obtain ⟨h,hh⟩ := ht T tp
  refine ⟨h,?_⟩
  intro A hA
  obtain ⟨hF,hG⟩ := f T h1.le A hA
  let X := C*D*(1+2*B)*T*log T*log (log T)
  let Y := C*B*(log T)^2*log (log T)
  apply (hh A (fun p hp => (hA p hp).1)).trans
  calc
    _ ≤ 2 * ∑ q ∈ A, (X*(log q/q) + Y*log q) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun q hq => ?_
      obtain ⟨qp,qt⟩ := hA q hq
      rw [←mul_sum, show X*(log q/q) + Y*log q = log q * (X/q + Y) by ring]
      apply mul_le_mul_of_nonneg_left _ (log_nonneg (by exact_mod_cast qp.one_le))
      exact one_column T C B D h1 hC hB q qp qt A hA hF (b T hV A hA) g _
        (fun p hp lt => e T hU h p q (hA p hp).1 qp lt (hA p hp).2)
    _ ≤ 2 * (X*(D*log T) + Y*(D*T)) := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hG (by unfold X;positivity))
        (mul_le_mul_of_nonneg_left hF (by unfold Y;positivity))) (by norm_num)
    _ = _ := by dsimp only [X,Y]; ring

end OMA.R_mo_515349_R1
