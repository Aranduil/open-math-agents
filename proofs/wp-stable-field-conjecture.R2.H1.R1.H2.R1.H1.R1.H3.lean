import OMAReductions.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- Build a large subset of a finite intersection of scaled
Artin-Schreier images. The parameter map has finite fibres.
Modulo the Artin-Schreier image, every multiple of the map
by a perfect-core scalar acts like multiplication by a scalar.
This lets us add one constraint by changing the parameter. -/

namespace CoreImages

open Filter Polynomial

variable {K : Type} [Field K] {p : ℕ}

private def Core (p : ℕ) (x : K) : Prop :=
  ∀ n : ℕ, ∃ y : K, y ^ (p ^ n) = x

private lemma coreInv {b : K} (hb : Core p b) : Core p b⁻¹ := by
  intro n
  obtain ⟨u, hu⟩ := hb n
  exact ⟨u⁻¹, by rw [inv_pow, hu]⟩

private lemma coreMul {a b : K} (ha : Core p a) (hb : Core p b) : Core p (a*b) := by
  intro n
  obtain ⟨u, hu⟩ := ha n
  obtain ⟨v, hv⟩ := hb n
  exact ⟨u*v, by rw [mul_pow, hu, hv]⟩

variable [Fact p.Prime] [CharP K p]

private lemma coreRoot {b : K} (hb : Core p b) :
    ∃ w : K, w^p = b ∧ Core p (w-b) := by
  obtain ⟨w, hw⟩ := hb 1
  rw [pow_one] at hw
  refine ⟨w, hw, fun n => ?_⟩
  obtain ⟨v, hv⟩ := hb (n+1)
  obtain ⟨u, hu⟩ := hb n
  have h : v^(p^n) = w := by
    apply frobenius_inj K p
    rw [frobenius_def, frobenius_def, ← pow_mul, ← pow_succ, hv, hw]
  exact ⟨v-u, by rw [sub_pow_char_pow, h, hu]⟩

private lemma parameter (c : K) (hc : Core p c) :
    ∃ g : K → K, Tendsto g cofinite cofinite ∧
      (∀ x, ∃ z : K, c * g x = z^p - z) ∧
      (∀ d, Core p d → ∃ e, Core p e ∧ ∀ x, ∃ z : K,
        d * g x = (z^p - z) + e*x) := by
  by_cases h : c = 0
  · refine ⟨id, tendsto_id, fun x => ⟨0, ?_⟩, fun d hd => ⟨d, hd, fun x => ⟨0, ?_⟩⟩⟩
    · simp [h, zero_pow (Fact.out : p.Prime).ne_zero]
    · simp [zero_pow (Fact.out : p.Prime).ne_zero]
  refine ⟨fun x => c⁻¹ * (x^p - x), ?_, fun x => ⟨x, ?_⟩, ?_⟩
  · have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have hf : Tendsto (fun x : K => x^p-x) cofinite cofinite := by
      let P : K[X] := X^p-X
      have hP : P.natDegree ≠ 0 := by
        unfold P
        rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp), natDegree_X_pow]
        exact (Fact.out : p.Prime).ne_zero
      let := P.tendstoCofinite_of_natDegree_ne_zero hP
      simpa [P] using TendstoCofinite.tendsto_cofinite P.eval
    have inj : Function.Injective (fun x : K => c⁻¹ * x) :=
      fun _ _ he => mul_left_cancel₀ (inv_ne_zero h) he
    exact inj.tendsto_cofinite.comp hf
  · exact mul_inv_cancel_left₀ h _
  · intro d hd
    obtain ⟨w, hw, hwc⟩ := coreRoot (coreMul hd (coreInv hc))
    refine ⟨w-d*c⁻¹, hwc, fun x => ⟨w*x, ?_⟩⟩
    rw [mul_pow, hw]
    ring

private lemma build {ι : Type} (a : ι → K) (ha : ∀ i, Core p (a i) ∧ a i ≠ 0)
    (s : Finset ι) :
    ∃ f : K → K, Tendsto f cofinite cofinite ∧
      (∀ i ∈ s, ∀ x, ∃ z : K, a i * (z^p-z) = f x) ∧
      (∀ b, Core p b → ∃ c, Core p c ∧ ∀ x, ∃ z : K,
        b * f x = (z^p-z) + c*x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id, tendsto_id, by simp, fun b hb =>
      ⟨b, hb, fun x => ⟨0, by simp [zero_pow (Fact.out : p.Prime).ne_zero]⟩⟩⟩
  | @insert i s _ ih =>
    obtain ⟨f, hf, hmem, hmod⟩ := ih
    obtain ⟨c, hc, hlin⟩ := hmod (a i)⁻¹ (coreInv (ha i).1)
    obtain ⟨g, hg, hz, hgmod⟩ := parameter c hc
    refine ⟨f ∘ g, hf.comp hg, ?_, ?_⟩
    · intro j hj x
      rcases Finset.mem_insert.mp hj with rfl|hs
      · obtain ⟨u, hu⟩ := hlin (g x)
        obtain ⟨v, hv⟩ := hz x
        refine ⟨u+v, ?_⟩
        rw [add_pow_char, show u^p + v^p - (u+v) = (u^p-u)+(v^p-v) by ring,
          ← hv, ← hu, mul_inv_cancel_left₀ (ha j).2]
        rfl
      · exact hmem j hs (g x)
    · intro b hb
      obtain ⟨d, hd, hdlin⟩ := hmod b hb
      obtain ⟨e, he, helin⟩ := hgmod d hd
      refine ⟨e, he, fun x => ?_⟩
      obtain ⟨u, hu⟩ := hdlin (g x)
      obtain ⟨v, hv⟩ := helin x
      refine ⟨u+v, ?_⟩
      rw [Function.comp_apply, hu, hv, add_pow_char]
      ring

private theorem nonzero [Infinite K] {ι : Type} [Fintype ι] (a : ι → K)
    (ha : ∀ i, Core p (a i) ∧ a i ≠ 0)
    (h : ∀ y, (∀ i, ∃ x : K, a i * (x^p-x) = y) → y = 0) : False := by
  obtain ⟨f, hf, hm, _⟩ := build a ha Finset.univ
  have h0 : ∀ᶠ y : K in cofinite, y ≠ 0 := by simp [Filter.Eventually]
  have hn : ∀ᶠ x : K in cofinite, f x ≠ 0 := hf.eventually h0
  obtain ⟨x, hx⟩ := hn.exists
  exact hx (h (f x) fun i => hm i (Finset.mem_univ i) x)

end CoreImages

theorem OMA.solution : OMA.R_wp_stable_field_conjecture_R2_H1_R1_H2_R1_H1_R1.H3 := by
  intro K _ p hp _ hchar hI _ _
  dsimp only
  intro _ _ h
  obtain ⟨n, a, _, _, ha, _, hzero⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hchar ▸ ringChar.charP K
  exact CoreImages.nonzero (p := p) a ha hzero
