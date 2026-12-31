import OMAReductions.R_arxiv_2301_12823_R1_H1_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-- Use the orthogonality integral of @Shoomie in the parent reduction.
-- The cofinite change-of-mean lemma below is adapted from constantterm/gln
-- under Apache-2.0, at the following source.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/SlidingFunctions/EllipticCurves/Transfer.lean#L8-L21

open Filter
open scoped Topology
namespace IndexPrimeLaw

theorem mean_restrict {X : Type*} [Infinite X] {T : ℕ → Finset X} (lim : Tendsto T atTop atTop) {G : X → Prop} [DecidablePred G] {f g : X → ℝ} {m}
    (e : ∀ᶠ i in cofinite, G i ∧ f i = g i) : Tendsto (fun x => (∑ i ∈ T x, f i) / (T x).card) atTop (𝓝 m) ↔
    Tendsto (fun x => (∑ i ∈ T x with G i, g i) / ((T x).filter G).card) atTop (𝓝 m) := by
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_card_atTop_atTop.comp lim)
  have key {f g : X → ℝ} {m} (e : ∀ᶠ i in cofinite, G i ∧ f i = g i) : Tendsto (fun x => (∑ i ∈ T x, f i) / (T x).card) atTop (𝓝 m) ↔
      Tendsto (fun x => (∑ i ∈ T x with G i, g i) / (T x).card) atTop (𝓝 m) := by
    have s : Summable fun i => (if G i then g i else 0) - f i :=
      summable_of_hasFiniteSupport (Set.Finite.subset e fun i n (h : _ ∧ _) => n (by simp [h]))
    have z := (s.hasSum.comp lim).div_atTop big
    exact ⟨fun h => by simpa [sub_div, Finset.sum_filter] using z.add h, fun h => by simpa [sub_div, Finset.sum_filter] using h.sub z⟩
  have one := (key (f := 1) (g := 1) (e.mono fun _ h => ⟨h.1, rfl⟩)).1
    (tendsto_const_nhds (x := 1) |>.congr' ((big.eventually_ne_atTop 0).mono fun x n => by simpa using (div_self n).symm))
  rw [key e, ← tendsto_mul_iff_of_ne_zero (one.inv₀ one_ne_zero) (by simp), inv_one, mul_one]
  exact tendsto_congr' ((big.eventually_ne_atTop 0).mono fun x n => (div_div_div_cancel_right₀ n ..).trans (by simp))

/-- A strict cutoff at the K-th prime lists exactly the first K terms,
including K = 0. Filtering commutes with this bijection. -/
lemma below (K : ℕ) (G : ℕ → Prop) [DecidablePred G] :
    ((Nat.nth Nat.Prime K).primesBelow.filter G) =
      ((Finset.range K).filter (fun k => G (Nat.nth Nat.Prime k))).image (Nat.nth Nat.Prime) := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_range, Finset.mem_image]
  have hi := Nat.infinite_setOfPred_prime
  constructor
  · rintro ⟨⟨hl, hp⟩, hg⟩
    refine ⟨Nat.count Nat.Prime p, ⟨?_, ?_⟩, Nat.nth_count hp⟩
    · exact (Nat.nth_lt_nth hi).mp (by rwa [Nat.nth_count hp])
    · rwa [Nat.nth_count hp]
  · rintro ⟨k, ⟨hk, hg⟩, rfl⟩
    exact ⟨⟨(Nat.nth_lt_nth hi).mpr hk, Nat.nth_mem_of_infinite hi k⟩, hg⟩

end IndexPrimeLaw

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2.H3 := by
  intro d hd x y he law m hm
  let P := Nat.nth Nat.Prime
  have mono : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let F : ℝ → ℝ := fun a => (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval (Real.cos a)
  let G : ℕ → Prop := fun p => ¬ (p : ℤ) ∣ d
  have evt : ∀ᶠ k in cofinite, G (P k) ∧ F (y k) = F (x (P k)) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [mono.tendsto_atTop.eventually (eventually_gt_atTop d.natAbs)] with k hk
    have hn : G (P k) := by
      intro h
      exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hd) hk)
        (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h)
    exact ⟨hn, congrArg F (he k hn)⟩
  have ht := (law F (by unfold F; fun_prop)).comp mono.tendsto_atTop
  have zero : (∫ t in (0 : ℝ)..1, F (Real.pi * t) * (2 * Real.sin (Real.pi * t) ^ 2)) = 0 :=
    OMA.R_arxiv_2301_12823_R1.integral_chebyshev_U_satoTate_pos m hm
  rw [zero] at ht
  have hz := (IndexPrimeLaw.mean_restrict (m := 0) tendsto_finset_range evt).2
  simp only [Finset.card_range] at hz
  apply hz
  refine ht.congr fun K => ?_
  simp only [Function.comp_apply, P, G, IndexPrimeLaw.below K (fun p : ℕ => ¬ (p : ℤ) ∣ d),
    Finset.card_image_of_injective _ mono.injective, Finset.sum_image mono.injective.injOn]
