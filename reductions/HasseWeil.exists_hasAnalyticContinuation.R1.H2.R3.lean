import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation.R1.H2.R3
-- Credit: @Magicalliuning

/-!
# Removing local corrections at two rational primes

Write uₚ(s) = exp(-s log p). A continuation of D(u₂) L as B(u₂) A
need not by itself give an entire L. We use a second, independently depleted
continuation Q(u₃) L = G. On the possible pole half-plane, a vertical
translate by an integral period of u₂ avoids both the zeros of Q(u₃)
and the exceptional real axis for A. This gives local quotients with
nonzero denominators, including at common zeros of the local polynomials.
No agreement of the two candidate factors at 2 is assumed.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R3

open Complex Polynomial Filter Topology

/-- A completed product with an unknown correction at 2, after stripping its
archimedean factors. Only nonreal zeros in the far left half-plane matter. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ (D B : ℂ[X]) (A : ℂ → ℂ), Differentiable ℂ A ∧
      (∀ s : ℂ, 1/2 < s.re → D.eval (exp (-s * (Real.log 2 : ℂ))) ≠ 0) ∧
      (∀ s : ℂ, s.re ≤ 1/2 → s.im ≠ 0 → A s ≠ 0) ∧
      ∀ s : ℂ, 2 < s.re → D.eval (exp (-s * (Real.log 2 : ℂ))) * E.LSeries s =
        B.eval (exp (-s * (Real.log 2 : ℂ))) * A s

/-- Entire continuation after multiplication by a nonzero polynomial in 3⁻ˢ.
No zero-free region or functional equation for this continuation is required. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ (Q : ℂ[X]) (G : ℂ → ℂ), Q ≠ 0 ∧ Differentiable ℂ G ∧
      ∀ s : ℂ, 2 < s.re → Q.eval (exp (-s * (Real.log 3 : ℂ))) * E.LSeries s = G s

/-- Local quotients representing the same function on a right half-plane glue. -/
theorem glue_quotients (f : ℂ → ℂ) (c : ℝ)
    (h : ∀ z : ℂ, ∃ g d : ℂ → ℂ, Differentiable ℂ g ∧ Differentiable ℂ d ∧
      d z ≠ 0 ∧ ∀ s : ℂ, c < s.re → g s = d s * f s) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, c < s.re → L s = f s := by
  choose g d hg hd hn he using h
  have cross (x y : ℂ) : (fun s => g x s * d y s) = fun s => g y s * d x s := by
    have hx : AnalyticOnNhd ℂ (fun s => g x s * d y s) Set.univ :=
      fun z _ => ((hg x).mul (hd y)).analyticAt z
    have hy : AnalyticOnNhd ℂ (fun s => g y s * d x s) Set.univ :=
      fun z _ => ((hg y).mul (hd x)).analyticAt z
    apply hx.eq_of_eventuallyEq hy (z₀ := ((c + 1 : ℝ) : ℂ))
    have hm : ((c + 1 : ℝ) : ℂ) ∈ {z : ℂ | c < z.re} := by simp
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hm] with s hs
    rw [he x s hs, he y s hs]
    ring
  refine ⟨fun s => g s s / d s s, fun z => ?_, fun s hs => ?_⟩
  · apply (((hg z).analyticAt z).div ((hd z).analyticAt z) (hn z)).congr
    filter_upwards [((hd z).continuous.continuousAt (x := z)).eventually_ne (hn z)] with w hw
    exact (div_eq_div_iff hw (hn w)).2 (congrFun (cross z w) w)
  · change g s s / d s s = f s
    rw [he s s hs, mul_div_cancel_left₀ _ (hn s)]

/-- The logarithms of 2 and 3 have no nontrivial integral relation. -/
theorem log_indep {n : ℕ} (hn : 0 < n) (k : ℤ)
    (h : (n : ℝ) * Real.log 3 = k * Real.log 2) : False := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk : 0 < k := by
    have hk' : (0 : ℝ) < k := pos_of_mul_pos_left (h ▸ mul_pos (Nat.cast_pos.mpr hn) h₃) h₂.le
    exact_mod_cast hk'
  have hk' : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  have hp : (3 : ℝ) ^ n = 2 ^ k.toNat := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow, hk', h]
  have he : (3 : ℕ) ^ n = 2 ^ k.toNat := by exact_mod_cast hp
  have hd : 3 ∣ (2 : ℕ) ^ k.toNat := he ▸ dvd_pow_self _ hn.ne'
  exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

/-- Translate by a period of 2⁻ˢ so that the new argument is nonreal
and the prescribed polynomial in 3⁻ˢ does not vanish. -/
theorem avoid_roots (Q : ℂ[X]) (hQ : Q ≠ 0) (z : ℂ) :
    ∃ t : ℂ, t.re = 0 ∧ (z + t).im ≠ 0 ∧
      Q.eval (exp (-(z + t) * (Real.log 3 : ℂ))) ≠ 0 ∧
      ∀ s : ℂ, exp (-(s + t) * (Real.log 2 : ℂ)) = exp (-s * (Real.log 2 : ℂ)) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hπ := Real.pi_pos
  let r (n : ℕ) : ℝ := n * (2 * Real.pi) / Real.log 2
  let t (n : ℕ) : ℂ := -(r n : ℂ) * I
  have hr (n : ℕ) : r n * Real.log 2 = n * (2 * Real.pi) :=
    div_mul_cancel₀ _ h₂.ne'
  have per (n : ℕ) (s : ℂ) :
      exp (-(s + t n) * (Real.log 2 : ℂ)) = exp (-s * (Real.log 2 : ℂ)) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨(n : ℤ), ?_⟩
    have e := congrArg Complex.ofReal (hr n)
    push_cast at e ⊢
    unfold t
    linear_combination I * e
  let u (n : ℕ) := exp (-(z + t n) * (Real.log 3 : ℂ))
  have sep {m n : ℕ} (hmn : m < n) (eq : u n = u m) : False := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
    have e : (r n - r m) * Real.log 3 = (k : ℝ) * (2 * Real.pi) := by
      have hi := congrArg Complex.im hk
      generalize Real.log 3 = a at hi ⊢
      simp [t, Complex.mul_im, Complex.mul_re] at hi
      linarith
    apply log_indep (Nat.sub_pos_of_lt hmn) k
    rw [Nat.cast_sub hmn.le]
    apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    linear_combination Real.log 2 * e - Real.log 3 * hr n + Real.log 3 * hr m
  have hu : Function.Injective u := by
    intro m n he
    rcases lt_trichotomy m n with h | h | h
    · exact (sep h he.symm).elim
    · exact h
    · exact (sep h he).elim
  obtain ⟨v, ⟨n, rfl⟩, hv⟩ := Set.Infinite.exists_notMem_finset
    (Set.infinite_range_of_injective hu)
    (insert (exp (-((z.re : ℝ) : ℂ) * (Real.log 3 : ℂ))) Q.roots.toFinset)
  have ht : (t n).re = 0 := by simp [t]
  refine ⟨t n, ht, ?_, ?_, per n⟩
  · intro hz
    have e : z + t n = (z.re : ℂ) := by
      apply Complex.ext
      · simp [ht]
      · exact hz.trans (Complex.ofReal_im _).symm
    apply hv
    unfold u
    rw [e]
    exact Finset.mem_insert_self _ _
  · intro h
    exact hv (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hQ).mpr h)))

/-- The argument works for any right-half-plane function with two local
corrections, even when their vanishing loci intersect. -/
theorem remove_corrections (f : ℂ → ℂ) (D B Q : ℂ[X]) (A G : ℂ → ℂ)
    (c : ℝ) (hc : 1/2 ≤ c) (hA : Differentiable ℂ A) (hG : Differentiable ℂ G)
    (hQ : Q ≠ 0)
    (hD : ∀ s : ℂ, 1/2 < s.re → D.eval (exp (-s * (Real.log 2 : ℂ))) ≠ 0)
    (hz : ∀ s : ℂ, s.re ≤ 1/2 → s.im ≠ 0 → A s ≠ 0)
    (h₂ : ∀ s : ℂ, c < s.re → D.eval (exp (-s * (Real.log 2 : ℂ))) * f s =
      B.eval (exp (-s * (Real.log 2 : ℂ))) * A s)
    (h₃ : ∀ s : ℂ, c < s.re → Q.eval (exp (-s * (Real.log 3 : ℂ))) * f s = G s) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, c < s.re → L s = f s := by
  apply glue_quotients f c
  intro z
  have diff (P : ℂ[X]) (l : ℂ) :
      Differentiable ℂ (fun s : ℂ => P.eval (exp (-s * l))) :=
    P.differentiable.comp ((differentiable_id.neg.mul_const l).cexp)
  by_cases h : 1/2 < z.re
  · exact ⟨fun s => B.eval (exp (-s * (Real.log 2 : ℂ))) * A s,
      fun s => D.eval (exp (-s * (Real.log 2 : ℂ))), (diff B _).mul hA,
      diff D _, hD z h, fun s hs => (h₂ s hs).symm⟩
  obtain ⟨t, ht, hnr, hq, hp⟩ := avoid_roots Q hQ z
  have hne := hz (z + t) (by simpa [ht] using le_of_not_gt h) hnr
  have shift : Differentiable ℂ (fun s : ℂ => s + t) := differentiable_id.add_const t
  refine ⟨fun s => G (s + t) * A s,
    fun s => Q.eval (exp (-(s + t) * (Real.log 3 : ℂ))) * A (s + t),
    (hG.comp shift).mul hA, ((diff Q _).comp shift).mul (hA.comp shift),
    mul_ne_zero hq hne, fun s hs => ?_⟩
  have hst : c < (s + t).re := by simpa [ht] using hs
  have eq := h₂ (s + t) hst
  rw [hp s] at eq
  dsimp only
  rw [← h₃ (s + t) hst]
  apply mul_left_cancel₀ (hD s (hc.trans_lt hs))
  linear_combination
    Q.eval (exp (-(s + t) * (Real.log 3 : ℂ))) * A s * eq -
    Q.eval (exp (-(s + t) * (Real.log 3 : ℂ))) * A (s + t) * h₂ s hs

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1.H2 := by
  intro h₁ h₂ K _ _ E _
  obtain ⟨D, B, A, hA, hD, hz, he⟩ := h₁ K E
  obtain ⟨Q, G, hQ, hG, hf⟩ := h₂ K E
  exact remove_corrections E.LSeries D B Q A G 2 (by norm_num) hA hG hQ hD hz he hf

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R3
