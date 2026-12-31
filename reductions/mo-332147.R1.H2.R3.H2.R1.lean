import OMAReductions.R_mo_332147_R1_H2_R3
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
Two square roots for Sun's problem. This implements the effective
Chebotarev route suggested by @TommyMaHaoKun in the parent reduction.
The analytic reference for H2 is Grenié and Molteni, Corollary 1.2
(https://arxiv.org/pdf/1709.07609v3#page=3). The group has order at most
four, hence each conjugacy class is a singleton. One may choose F to
test unramified primes with the indicated arithmetic Frobenius. Only
the forward implication for the residue map is needed.
-/

namespace OMA.R_mo_332147_R1_H2_R3_H2_R1

open Real NumberField
open scoped NumberField

/-- A critical-line continuation for Dedekind zeta in degree at most four. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Module.finrank ℚ K ≤ 4 →
    ∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {1}ᶜ ∧
      (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2

/-- Effective Chebotarev in degree at most four, conditional on the
critical-line statement for the field under consideration. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Module.finrank ℚ K ≤ 4 →
    (∃ Z : ℂ → ℂ, DifferentiableOn ℂ Z {1}ᶜ ∧
      (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2) →
    ∀ σ : K ≃ₐ[ℚ] K, ∃ F : ℕ → Bool,
      (∀ p, F p = true → p.Prime ∧
        ∃ (k : Type) (_ : Field k) (_ : CharP k p) (φ : 𝓞 K →+* k),
          ∀ u v : 𝓞 K, σ (u : K) = (v : K) → φ v = φ u ^ p) ∧
      ∀ x : ℕ, 2 ≤ x →
        |(Module.finrank ℚ K : ℝ) * (((Finset.Icc 1 x).filter fun p => F p = true).card : ℝ) -
          (∫ t in (2 : ℝ)..(x : ℝ), 1 / log t)| ≤
        √(x : ℝ) * ((1/(2*π) + 3/log (x : ℝ)) * log ((NumberField.discr K).natAbs : ℝ) +
          (Module.finrank ℚ K : ℝ)*(log (x : ℝ)/(8*π) + 1/(4*π) + 6/log (x : ℝ)))

/-- The two quadratic generators with the required automorphism and
the absolute field discriminant bound, including the dependent case. -/
def H3 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ a b : ℤ, (a = -1 ∨ a = 1) → (b = -1 ∨ b = 1) →
    (b = 1 ∨ ¬ IsSquare (2*n)) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Module.finrank ℚ K ≤ 4 ∧ (NumberField.discr K).natAbs ≤ 1024*n^2 ∧
      ∃ (σ : K ≃ₐ[ℚ] K) (u v : 𝓞 K),
        u^2 = -(n : 𝓞 K) ∧ v^2 = 2*(n : 𝓞 K) ∧
        σ (u : K) = (a : K)*(u : K) ∧ σ (v : K) = (b : K)*(v : K)

/-- Recover the Jacobi symbol from arithmetic Frobenius in any residue field. -/
def H4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ d a : ℤ, (a = -1 ∨ a = 1) →
    ∀ (k : Type) [Field k] [CharP k p], ∀ u : k,
      u ≠ 0 → u^2 = (d : k) → u^p = (a : k)*u → jacobiSym d p = a

-- End of hypotheses

lemma measure_lower (n : ℝ) (hn : 2 ≤ n) :
    n / log (2*n) ≤ (∫ t in (2:ℝ)..2*n, 1/log t) - (∫ t in (2:ℝ)..n, 1/log t) := by
  have int {a b : ℝ} (ha : 2 ≤ a) (le : a ≤ b) :
      IntervalIntegrable (fun t : ℝ => 1/log t) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le le]
    apply continuousOn_const.div
    · exact continuousOn_log.mono fun x hx => show x ≠ 0 by linarith [hx.1]
    · exact fun x hx => (log_pos (by linarith [hx.1])).ne'
  have le : n ≤ 2*n := by linarith
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (int (by norm_num : (2:ℝ) ≤ 2) hn) (int hn le),add_sub_cancel_left]
  calc
    _ = ∫ _t in n..2*n, 1/log (2*n) := by
      rw [intervalIntegral.integral_const,smul_eq_mul]
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on le intervalIntegrable_const (int hn le)
      intro x hx
      exact one_div_le_one_div_of_le (log_pos (by linarith [hx.1]))
        (log_le_log (by linarith [hx.1]) hx.2)

lemma symbols (h : H4) {n p : ℕ} (hn : 0 < n) (lt : n < p) (hp : p.Prime) (pt : 2 < p)
    (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1)
    {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K)
    (u v : 𝓞 K) (hu : u^2 = -(n : 𝓞 K)) (hv : v^2 = 2*(n : 𝓞 K))
    (su : σ (u : K) = (a : K)*(u : K)) (sv : σ (v : K) = (b : K)*(v : K))
    {k : Type} [Field k] [CharP k p] (φ : 𝓞 K →+* k)
    (fr : ∀ i j : 𝓞 K, σ (i : K) = (j : K) → φ j = φ i ^ p) :
    jacobiSym (-(n : ℤ)) p = a ∧ jacobiSym (2*(n : ℤ)) p = b := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : (n : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k p n).mp (Nat.not_dvd_of_pos_of_lt hn lt)
  have tw : (2 : k) ≠ 0 := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff k p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) pt)
  have power (x : 𝓞 K) (c : ℤ) (e : σ (x : K) = (c : K)*(x : K)) :
      φ x ^ p = (c : k) * φ x := by
    have eq : σ (x : K) = (↑((c : 𝓞 K)*x) : K) := by
      change σ (x : K) = algebraMap (𝓞 K) K ((c : 𝓞 K)*x)
      rw [map_mul,map_intCast]
      exact e
    rw [←fr _ _ eq,map_mul,map_intCast]
  have eu : φ u ^ 2 = -(n : k) := by rw [← map_pow,hu,map_neg,map_natCast]
  have ev : φ v ^ 2 = 2*(n : k) := by rw [← map_pow,hv,map_mul,map_ofNat,map_natCast]
  constructor
  · refine h p pt _ _ ha k (φ u) ?_ (by simpa only [Int.cast_neg,Int.cast_natCast] using eu)
      (power u a su)
    exact fun z => (neg_ne_zero.mpr nz) (by rw [←eu,z];norm_num)
  · refine h p pt _ _ hb k (φ v) ?_ (by push_cast; exact ev) (power v b sv)
    exact fun z => (mul_ne_zero tw nz) (by rw [←ev,z];norm_num)

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_332147_R1_H2_R3.H2 := by
  intro rh gm fld sign n hn a b ha hb ok
  have hn2 : 2 ≤ n := by omega
  have n1 : 0 < n := by omega
  obtain ⟨K,kf,nf,gal,deg,disc,σ,u,v,hu,hv,su,sv⟩ := fld n n1 a b ha hb ok
  obtain ⟨F,fr,count⟩ := gm K deg (rh K deg) σ
  let S := (Finset.Ioo n (2*n)).filter fun p =>
    p.Prime ∧ jacobiSym (-(n : ℤ)) p = a ∧ jacobiSym (2*(n : ℤ)) p = b
  let C := fun x => (Finset.Icc 1 x).filter fun p => F p = true
  let d : ℝ := Module.finrank ℚ K
  let L := fun x : ℝ => (∫ t in (2:ℝ)..x, 1/log t)
  let E := fun x : ℝ => √x * ((1/(2*π) + 3/log x) * log (1024*(n : ℝ)^2) +
    4*(log x/(8*π) + 1/(4*π) + 6/log x))
  have deg' : d ≤ 4 := by unfold d;exact_mod_cast deg
  have err (x : ℕ) (hx : 2 ≤ x) :
      |d * ((C x).card : ℝ) - L x| ≤ E x := by
    have pos : (1:ℝ) < x := by exact_mod_cast (show 1 < x from hx)
    have lp := log_pos pos
    have disc0 : (0:ℝ) < (NumberField.discr K).natAbs := by
      exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
    apply (count x hx).trans
    unfold E
    gcongr
    · exact_mod_cast disc
  have sub : C n ⊆ C (2*n) := by
    intro p hp
    obtain ⟨bounds,fp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp bounds).1,(Finset.mem_Icc.mp bounds).2.trans (by omega)⟩,fp⟩
  have inc : C (2*n) \ C n ⊆ S := by
    intro p hp
    obtain ⟨hbig,hsmall⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨bound,fp⟩ := Finset.mem_filter.mp hbig
    obtain ⟨left,right⟩ := Finset.mem_Icc.mp bound
    have lt : n < p := lt_of_not_ge fun le =>
      hsmall (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨left,le⟩,fp⟩)
    obtain ⟨pp,k,inst,cp,φ,hr⟩ := fr p fp
    have pt : p < 2*n := lt_of_le_of_ne right fun eq =>
      Nat.not_prime_mul (by decide : 2 ≠ 1) (by omega : n ≠ 1) (eq ▸ pp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lt,pt⟩,pp,
      symbols sign n1 lt pp (by omega) a b ha hb σ u v hu hv su sv φ hr⟩
  have cap : d * ((C (2*n)).card : ℝ) - d * ((C n).card : ℝ) ≤ 4 * (S.card : ℝ) := by
    rw [←mul_sub, ←Nat.cast_sub (Finset.card_le_card sub), ←Finset.card_sdiff_of_subset sub]
    exact mul_le_mul deg' (by exact_mod_cast Finset.card_le_card inc)
      (Nat.cast_nonneg _) (by norm_num)
  have hlo := (abs_le.mp (err n hn2)).2
  have hhi := (abs_le.mp (err (2*n) (by omega))).1
  push_cast at hhi
  change (n : ℝ)/log (2*n) ≤ 4*(S.card : ℝ)+(E n+E (2*n))
  apply (measure_lower n (by exact_mod_cast hn2)).trans
  change L (2*n) - L n ≤ _
  linarith only [hlo,hhi,cap]

end OMA.R_mo_332147_R1_H2_R3_H2_R1
