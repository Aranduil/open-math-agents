import OMAReductions.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-
Erdős 208 (i) — Apache-2.0. Ported and reorganized for Lean 4.33.1.
Short-interval argument adapted from Max Guillabert, max-otc/crx-erdos-208,
Solution.lean, following Granville. The statement and the squarefree sequence
are imported from Formal Conjectures (Copyright 2025 The Formal Conjectures Authors).
Joint radical bound and its dependencies from OpenAI, openai/math, lean/OAI
@ 0a7d702ba75db81ba09de7600adeefcd637588c1, via the rational specialization
used in Peilin Liu's jsp-000737-lean @ 103c3009c4563e483cc3c9ae883917f01f048851
and the shared Erdos873 Lean 4.33.1 port. Arithmetic and tensor lemmas from
lefttosolve2/open-math-agents ABC.abc.variants.quality.R3 @ cdebf15c1181655de010ca6aef6ea326b82de276
(based on openai/math @ 25d68c071b4859f800ddbe07a3d51f37830104d2).
See the repository LICENSE. Original modules are indicated in the text.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.DegreeBounds
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α] [Nonempty α]
lemma quota_le (T : ℕ) (b : β) (e : τ) :
    F.quota T b e * Fintype.card α ≤ T * F.mass b e := by
  have h : (F.quota T b e : ℝ) ≤ (T : ℝ) * F.mass b e / Fintype.card α := by
    unfold quota
    set r := (T : ℝ) * _ with hr
    rcases le_total 0 r with hr0 | hr0
    · apply (Nat.floor_le hr0).trans
      rw [hr, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
        (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity))) (by positivity)
    · rw [Nat.floor_of_nonpos hr0, Nat.cast_zero]
      positivity
  exact_mod_cast (le_div_iff₀ (by positivity : (0 : ℝ) < Fintype.card α)).mp h
lemma degH_le (T J : ℕ) (b : β) : F.degH T J b ≤ k * T := by
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := α))
  calc
    F.degH T J b * Fintype.card α
      ≤ ∑ e, T * F.mass b e * F.len e := by
        rw [degH, Finset.sum_mul]
        refine Finset.sum_le_sum fun e _ => ?_
        rw [mul_right_comm]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans
          (F.quota_le T b e))
    _ = ∑ i : α, T * ∑ e, F.mult e (idx b i) * F.len e := by
      simp only [mass, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : α, T * k := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (F.budget _)
    _ = _ := by simp; ac_rfl
lemma degH_add_L (T J : ℕ) (b : β) :
    F.degH T J b + F.L T J b = (k + 1) * T :=
  Nat.add_sub_of_le ((F.degH_le T J b).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.FrameSubstitution
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime]
  {α R : Type} [Fintype α] [CommRing R]
lemma waeval_pull {A : Type*} [CommRing A] [Algebra R A]
    (x : α → W p s A) (m : Matrix α α (W p s R)) (f : WP α s R) :
    waeval x (pull m f) = waeval ((m.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull, algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, map_waeval_wx]
lemma deg_pull (m : Matrix α α (W p s R)) {d : ℝ} {f : WP α s R}
    (hf : Deg (wt p) d f) : Deg (wt p) d (pull m f) := by
  refine hf.waeval_wt fun i => ?_
  rw [← zero_add (1 : ℝ)]
  exact WDeg.sum fun _ _ => WDeg.map_C.mul WDeg.wx
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate.Residual
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable {α τ : Type} [Fintype τ]
variable {m : τ → α → ℕ}
private def expansion (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ) (f : WP α s R) :
    WP (τ ⊕ α) s R :=
  waeval (p := p) (fun j => (∏ e, wx (.inl e) ^ m e j) + wx (.inr j)) f
private def inc (p : ℕ) : (τ ⊕ α) × Fin s → ℝ :=
  scaledWt p (Sum.elim 0 1)
private def trimmed (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ) (r : ℝ) (f : WP α s R) :=
  keep (fun I => Finsupp.weight (inc p) I ≤ r) (expansion p m f)
private theorem trimmed_high (r : ℝ) (f : WP α s R) :
    High (inc p) r (expansion p m f - trimmed p m r f) :=
  fun I h => lt_of_not_ge (onSupp_sub_keep _ _ I h)
variable [NeZero s]
private def baseSlot (e : τ) : (τ ⊕ α) × Fin s := (.inl e, 0)
private def divide (p : ℕ) [Fact p.Prime] (m : τ → α → ℕ)
    (b : τ → ℕ) (r : ℝ) (f : WP α s R) :=
  divAxes (trimmed p m r f) baseSlot b
variable {f : WP α s R} {r : ℝ} {b : τ → ℕ}
private theorem degree_divide {k D : ℝ} {t : τ → ℝ}
    (hf : Deg (wt p) D f)
    (hk : 0 ≤ k)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k) :
    Deg (scaledWt p (Sum.elim t (fun _ => k)))
      (k * D - ∑ e, b e * t e) (divide p m b r f) := by
  have h : Deg (scaledWt p (Sum.elim t (fun _ => k))) (k * D) (expansion p m f) := by
    refine Deg.waeval_scaled (v := fun _ => k) (hf.scaled hk) ?_
    intro j
    refine WDeg.add (WDeg.mono ?_ (hcost j)) WDeg.wx_scaled
    exact WDeg.prod fun e _ => WDeg.wx_scaled.pow _
  have h' : Deg (scaledWt p (Sum.elim t (fun _ => k))) (k * D) (trimmed p m r f) :=
    h.keep _
  simpa [divide, baseSlot, scaledWt, wt] using h'.divAxes baseSlot b
private theorem energy_divide [CharP R p] {D : ℝ} (hf : Deg (wt p) D f) :
    Deg (energy p) (((s : ℝ) - 1) * D) (divide p m b r f) := by
  have h : Deg (energy p) (((s : ℝ) - 1) * D) (trimmed p m r f) := by
    apply Deg.keep
    apply hf.to_energy.waeval_energy
    intro j
    refine WEnergy.add ?_ WEnergy.wx
    exact WEnergy.prod fun e _ => WEnergy.wx.pow _
  simpa [divide, baseSlot, energy] using h.divAxes baseSlot b
public def Detects (p : ℕ) [Fact p.Prime] (f : WP α s R)
    (μ : α → ℕ) (pen d : ℝ) : Prop :=
  ∀ {ι : Type} (w : ι → ℝ) (_hw : ∀ i, 0 ≤ w i)
    (G : W p s (MvPolynomial ι R))
    (Y Δ : α → W p s (MvPolynomial ι R)),
    Low w 1 (W.base G) → (∀ j, WLow w pen (Δ j)) →
    Low w d (waeval (fun j => G ^ μ j * Y j + Δ j) f)
private theorem extracted {pen : ℝ} (hp : 0 ≤ pen)
    (h : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * r)) :
    (∏ e, X (baseSlot e) ^ b e) * divide p m b r f = trimmed p m r f := by
  classical
  apply prod_mul_divAxes
  · exact fun _ _ hij => Sum.inl.inj (congrArg Prod.fst hij)
  intro I hI e
  obtain hb | hb := Nat.eq_zero_or_pos (b e)
  · exact hb ▸ Nat.zero_le _
  let w : (τ ⊕ α) × Fin s → ℝ := Pi.single (baseSlot e) 1 + pen • inc p
  have hw i : 0 ≤ w i := by
    apply add_nonneg
    · rw [Pi.single_apply]; split <;> simp
    · exact mul_nonneg hp (scaledWt_nonneg p (by rintro (_ | _) <;> simp) i)
  have order : Low w (b e + pen * r) (expansion p m f) := by
    unfold expansion
    simp_rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
    refine h e hb w hw _ _ _ ?_ ?_
    · exact Low.X (by simp [w, baseSlot, inc, scaledWt])
    · exact fun j k => Low.X (by simp [w, baseSlot, inc, scaledWt, wt])
  obtain ⟨hI', hinc⟩ := mem_support_keep.mp hI
  have horder : b e + pen * r ≤ Finsupp.weight w I := order I hI'
  unfold w at horder
  rw [weight_add, Finsupp.weight_single_index,
      nsmul_eq_mul, mul_one, weight_smul] at horder
  exact_mod_cast le_of_add_le_add_right
    (horder.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinc hp)))
variable {σ : Type}
private theorem jet_substitute
    (hextract : (∏ e, X (baseSlot e) ^ b e) * divide p m b r f = trimmed p m r f)
    {z : σ → W p s R}
    (g : τ → W p s (WP σ s R)) (Δ : α → W p s (WP σ s R))
    (hΔ : ∀ j, WLow (wt p) 1 (W.map (shift z) (Δ j))) :
    Jet z r
      (waeval (fun j => (∏ e, g e ^ m e j) + Δ j) f)
      ((∏ e, W.base (g e) ^ b e) * waeval (Sum.elim g Δ) (divide p m b r f)) := by
  have h1 : waeval (Sum.elim g Δ) (expansion p m f) =
      waeval (fun j => (∏ e, g e ^ m e j) + Δ j) f := by
    rw [expansion, algHom_waeval]
    exact waeval_congr (by simp) _
  have h2 : waeval (Sum.elim g Δ) (trimmed p m r f) =
      (∏ e, W.base (g e) ^ b e) * waeval (Sum.elim g Δ) (divide p m b r f) := by
    simp [← hextract, baseSlot, W.base_apply]
  rw [← h1, ← h2, Jet, ← map_sub, algHom_waeval]
  apply (trimmed_high r f).waeval_scaled
  rintro (e | j)
  · exact WLow.any (wt_nonneg _)
  · exact hΔ j
public theorem residual [CharP R p] {k D pen : ℝ} {t : τ → ℝ}
    (hf : Deg (wt p) D f)
    (hp : 0 ≤ pen)
    (h : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * r))
    (hk : 0 ≤ k)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k)
    {A : α → MvPolynomial σ (W p s R)} (hA : ∀ j, Deg 1 k (A j))
    {g : τ → MvPolynomial σ (W p s R)} (hg : ∀ e, Deg 1 (t e) (g e)) :
    ∃ ψ : WP σ s R,
      Deg (wt p) (k * D - ∑ e, b e * t e) ψ ∧
      Deg (energy p) (((s : ℝ) - 1) * D) ψ ∧
      ∀ z : σ → W p s R,
        (∀ j, eval z (A j) = ∏ e, eval z (g e) ^ m e j) →
        Jet z r (waeval (fun j => expandW (A j)) f)
          ((∏ e, W.base (expandW (g e)) ^ b e) * ψ) := by
  let diff j := A j - ∏ e, g e ^ m e j
  have hd j : Deg 1 k (diff j) :=
    (hA j).sub ((Deg.prod fun e _ => (hg e).pow _).mono (hcost j))
  refine ⟨waeval (Sum.elim (fun e => expandW (g e)) (fun j => expandW (diff j)))
    (divide p m b r f), ?_, ?_, ?_⟩
  · apply (degree_divide hf hk hcost).waeval_scaled
    rintro (e | j)
    · exact (hg e).expandW
    · exact (hd j).expandW
  · apply (energy_divide hf).waeval_energy
    rintro (_ | _) <;> exact WEnergy.expandW _
  · intro z hz
    have hΔ j : WLow (wt p) 1 (W.map (shift z) (expandW (diff j))) :=
      WLow.expandW_shift (by simp [diff, hz])
    simpa [diff] using
      jet_substitute (extracted hp h) (fun e => expandW (g e)) _ hΔ
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
end

-- OAI.NumberTheory.ABC.Split.DisplacementEncoding
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Split
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ K : Type*} [Field K] {s : ℕ} [NeZero s]
public def DisplacementAgreement (p L : ℕ) (Φ Φ' : Mixed σ s K) : Prop :=
  ∀ c : RingCon (Mixed σ s K), (∀ k : σ →₀ ℕ, L < k.degree → c (displacement p s k) 0) →
    c Φ Φ'
public def DisplacementEncoded (p L : ℕ) (h : MvPolynomial σ K) (wd : ℝ) (td : ℕ) (Φ : Mixed σ s K) : Prop :=
  ∃ B : Mixed σ s K, WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    DisplacementAgreement p L (ordinary h * B) Φ
variable {p : ℕ} {h : MvPolynomial σ K} {wd : ℝ} {L td : ℕ}
  {Φ Φ' : Mixed σ s K}
theorem DisplacementEncoded.of_matches_zero (hΦ : DisplacementAgreement p L Φ 0) :
    DisplacementEncoded p L h wd td Φ :=
  ⟨0, .zero, by simp, fun c hc => by rw [mul_zero]; exact c.symm (hΦ c hc)⟩
theorem DisplacementEncoded.zero : DisplacementEncoded p L h wd td (0 : Mixed σ s K) :=
  DisplacementEncoded.of_matches_zero fun c _ => c.refl _
theorem DisplacementEncoded.add (hΦ : DisplacementEncoded p L h wd td Φ)
    (hΦ' : DisplacementEncoded p L h wd td Φ') :
    DisplacementEncoded p L h wd td (Φ + Φ') := by
  obtain ⟨B, hw, ht, hz⟩ := hΦ
  obtain ⟨B', hw', ht', hz'⟩ := hΦ'
  refine ⟨B + B', hw.add hw', (totalDegree_add ..).trans (max_le ht ht'), fun c hc => ?_⟩
  rw [mul_add]
  exact c.add (hz c hc) (hz' c hc)
theorem DisplacementEncoded.sum {ι : Type*} {t : Finset ι} {a : ι → Mixed σ s K}
    (ha : ∀ i ∈ t, DisplacementEncoded p L h wd td (a i)) :
    DisplacementEncoded p L h wd td (∑ i ∈ t, a i) :=
  Finset.sum_induction _ _ (fun _ _ => DisplacementEncoded.add) DisplacementEncoded.zero ha
theorem displacementEncoded_term {m : WP σ s K} {w : ℝ} {r : MvPolynomial σ K}
    (hm : Deg (wt p) w m)
    (hw : w + P p s * L ≤ wd)
    (hr : r.totalDegree ≤ td)
    (hdiv : ∀ k : σ →₀ ℕ, k.degree ≤ L → h ∣ hasse k (h * r)) :
    DisplacementEncoded p L h wd td (C (m * aeval (basePow p s) (h * r))) := by
  rw [map_mul, taylor, Finset.mul_sum]
  refine DisplacementEncoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree L with hk' | hk'
  · obtain ⟨q, hq⟩ := hdiv k hk'
    rw [hq, map_mul, mul_left_comm, mul_assoc]
    refine ⟨_, ?_, ?_, fun c _ => c.refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine DisplacementEncoded.of_matches_zero fun c hc => ?_
    refine c.trans (c.mul (c.refl _) (hc k hk')) ?_
    rw [mul_zero]; exact c.refl _
theorem displacementEncoded_residual [Fact p.Prime] [Fintype σ]
    {M E : ℝ} {a : MvPolynomial σ K} {R : WP σ s K}
    (hM : Deg (wt p) (M * P p s) R)
    (hE : Deg (energy p) E R)
    (ht : a.totalDegree + M ≤ (td : ℝ))
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd)
    (hdiv : ∀ (q : MvPolynomial σ K) (k : σ →₀ ℕ), k.degree ≤ L →
      h ∣ hasse k (h * a * q)) :
    DisplacementEncoded p L h wd td (C (aeval (basePow p s) (h * a) * R)) := by
  rw [R.as_sum, Finset.mul_sum, map_sum]
  refine DisplacementEncoded.sum fun m hm => ?_
  have wn (i : σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i : σ) (j : Fin s) (hj : j ≠ 0) :
      wt p (i, j) ≤ energy p (i, j) := by
    have hj' : 1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k, r, hr, hk, heq⟩ := factor_base (P := p ^ (s-1))
    (pow_pos (Fact.out : p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (coeff m R)
  rw [heq]
  change DisplacementEncoded _ _ _ _ _ (C (_ * (_ * aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul, mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine displacementEncoded_term (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk' : (k.degree : ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht' : (a.totalDegree : ℝ) + k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)
theorem displacementEncoded_prod [Fact p.Prime] [Fintype σ] {τ : Type*} [Fintype τ]
    {g : τ → MvPolynomial σ K} {b n : τ → ℕ} {R : WP σ s K}
    {M E : ℝ}
    (hg : ∀ e, (g e).totalDegree ≤ n e)
    (hM : Deg (wt p) ((M - ∑ e, (b e : ℝ) * n e) * P p s) R)
    (hE : Deg (energy p) E R)
    (hw : E + Fintype.card σ * P p s + P p s * L ≤ wd) :
    let b' (e : τ) := b e - L
    let H : ℕ := ∑ e, b' e * n e
    DisplacementEncoded p L (∏ e, g e ^ b' e) wd ⌈M - H⌉₊
      (C ((∏ e, aeval (basePow p s) (g e) ^ b e) * R)) := by
  intro b' H
  let h := ∏ e, g e ^ b' e
  let a := ∏ e, g e ^ (b e - b' e)
  have hb (e : τ) : b' e ≤ b e := Nat.sub_le ..
  have ha : h * a = ∏ e, g e ^ b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add, Nat.add_sub_cancel' (hb _)]
  have ht : H + a.totalDegree ≤ ∑ e, b e * n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul, Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine displacementEncoded_residual hM hE ?_ hw ?_
  · have ht' : (H : ℝ) + a.totalDegree ≤ ∑ e, (b e : ℝ) * n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk
public def rectCon [Fact p.Prime] (z : σ → W p s K) (d : ℝ) (J : ℕ) :
    RingCon (Mixed σ s K) where
  r := Rect z d J
  iseqv := ⟨Rect.refl, Rect.symm, Rect.trans⟩
  add' := Rect.add
  mul' := Rect.mul
theorem DisplacementAgreement.rect [Fact p.Prime] [CharP K p] {d : ℝ} {J : ℕ}
    (h : DisplacementAgreement p (2 * J) Φ Φ') (hd : d < P p s * (J + 1)) (z : σ → W p s K) :
    Rect z d J (ordShift (center z) Φ) (ordShift (center z) Φ') := by
  refine h ((rectCon z d J).comap (ordShift (center z))) fun k hk => ?_
  rw [RingCon.comap_rel, map_zero]
  exact rect_displacement z hd hk
end OAI.NumberTheory.ABC.Split
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate.ProductJet
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s] {σ α τ : Type}
private theorem aeval_basePow (g : MvPolynomial σ (W p s (ZMod p))) :
    aeval (basePow p s) (map W.base g) =
      W.base (expandW g) ^ (p ^ (s - 1)) := by
  rw [base_expandW]
  generalize map W.base g = h
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_eq, rename_C, ← map_pow, ZMod.pow_card_pow]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_pow_char_pow]
  | mul_X a i ha => rw [map_mul, map_mul, ha, rename_X, mul_pow, aeval_X]; rfl
variable [Fintype σ] [Fintype τ]
public theorem mix {m : τ → α → ℕ} {f : WP α s (ZMod p)} {g : τ → MvPolynomial σ (W p s (ZMod p))}
    {A : α → MvPolynomial σ (W p s (ZMod p))} {quota t : τ → ℕ} {pen ρ : ℝ} {T k : ℕ}
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1) (hp : 0 ≤ pen)
    (hcost : ∀ j, ∑ e, m e j * t e ≤ k)
    (hA : ∀ j, Deg 1 k (A j)) (hg : ∀ e, Deg 1 (t e) (g e)) :
    let D := T * (p : ℝ) ^ (s - 1)
    let J := ⌊ρ * T⌋₊
    let quota' e := quota e - 2 * J
    Deg (wt p) D f →
    (∀ e, 0 < quota e →
      Detects p f (m e) pen (quota e * (p : ℝ) ^ (s - 1) + pen * (ρ * D))) →
    ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((s + 2) * D) B ∧
      B.totalDegree ≤ k * T - ∑ e, quota' e * t e ∧
      ∀ z : σ → (W p s (ZMod p)), (∀ j, eval z (A j) = ∏ e, eval z (g e) ^ m e j) →
        Rect z (ρ * D) J (ordShift (W.base ∘ z)
          (ordinary (∏ e, map W.base (g e) ^ quota' e) * B))
          (C (waeval (fun j => expandW (A j)) f)) := by
  intro D J quota' hf h
  have pp : 0 < P p s := P_pos
  have hd : ρ * D < P p s * (J + 1) := by
    unfold D
    rw [← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) pp
  have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  let b e := p ^ (s - 1) * quota e
  have hb : ∀ e, 0 < b e → Detects p f (m e) pen (b e + pen * (ρ * D)) := by
    intro e he
    rw [show b e = quota e * p ^ (s - 1) from mul_comm .., Nat.cast_mul, Nat.cast_pow]
    exact h e (Nat.pos_of_mul_pos_left he)
  obtain ⟨ψ, hw, he, hjet⟩ := residual hf hp hb (Nat.cast_nonneg k)
    (fun j => by exact_mod_cast hcost j) hA hg
  have hw' : Deg (wt p) (((k : ℝ) * T - ∑ e, (quota e : ℝ) * t e) * P p s) ψ := by
    rw [sub_mul, mul_assoc, mul_comm (∑ e, _) (P p s), Finset.mul_sum]
    simpa only [b, D, P, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hw
  have hwd : ((s : ℝ) - 1) * D + Fintype.card σ * P p s + P p s * ((2 * J : ℕ) : ℝ) ≤
      (s + 2) * D := by
    push_cast
    calc
      _ ≤ ((s : ℝ) - 1) * D + T * P p s + P p s * (2 * T) := by gcongr
      _ = _ := by unfold D P; ring
  obtain ⟨B, hB, ht, heq⟩ := displacementEncoded_prod
    (fun e => (deg_one_nat_iff _).mp ((hg e).map W.base)) hw' he hwd
  refine ⟨B, hB, ht.trans ?_, fun z hz => ?_⟩
  · rw [Nat.ceil_le, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
  · have hz0 : W.base ∘ z = center z := by
      funext j; exact (ZMod.pow_card_pow _).symm
    rw [hz0]
    refine (heq.rect hd z).trans ?_
    simp only [ordShift_C, aeval_basePow, ← pow_mul]
    exact Rect.C (hjet z hz).symm
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.PolynomialCertificate
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.PolynomialCertificate
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial JetCount
open scoped Matrix
variable {α β γ τ σ ι : Type} [Fintype α]
variable {p s : ℕ} [Fact p.Prime]
private def act (L : Matrix α α (W p s (ZMod p))) (Y : α → MvPolynomial σ (W p s (ZMod p))) :
    α → MvPolynomial σ (W p s (ZMod p)) :=
  L.map C *ᵥ Y
private theorem eval_act (L : Matrix α α (W p s (ZMod p))) (Y : α → MvPolynomial σ (W p s (ZMod p))) (z : σ → (W p s (ZMod p))) :
    eval z ∘ act L Y = L *ᵥ (eval z ∘ Y) := by
  ext1
  simp [act, Matrix.mulVec, dotProduct]
private theorem deg_act (L : Matrix α α (W p s (ZMod p))) {k : ℝ} {Y : α → MvPolynomial σ (W p s (ZMod p))}
    (h : ∀ j, Deg 1 k (Y j)) (j : α) :
    Deg 1 k (act L Y j) :=
  Deg.sum fun i _ => (h i).C_mul _
private theorem common [DecidableEq α] (L : (Matrix α α (W p s (ZMod p)))ˣ)
    (Y : α → MvPolynomial σ (W p s (ZMod p))) (f : WP α s (ZMod p)) :
    waeval (expandW ∘ act (↑L⁻¹) Y) (pull L.val f) = waeval (expandW ∘ Y) f := by
  let g := W.map (p := p) (s := s) (algebraMap (ZMod p) (WP σ s (ZMod p)))
  have h : expandW ∘ act (↑L⁻¹) Y = (L⁻¹).val.map g *ᵥ (expandW ∘ Y) := by
    ext1
    simp [act, Matrix.mulVec, dotProduct, g]
  rw [waeval_pull, h, Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one,
    Matrix.one_mulVec]
  · exact map_zero _
  · exact map_one _
variable {idx : β → α → γ} [Fintype τ] {E k T : ℕ} (F : ProbePlan idx τ σ E k)
variable [DecidableEq α] [NeZero s]
variable {ρ : ℝ} {M : β → (Matrix α α (W p s (ZMod p)))ˣ} {f : WP α s (ZMod p)}
omit [DecidableEq α] [Fintype α] in
private theorem degree_a (j : γ) : Deg 1 k (F.a j) :=
  (Deg.prod fun e _ => ((deg_one_nat_iff _).mpr (F.deg e)).pow _).mono
    (by exact_mod_cast F.budget j)
private theorem detection
    (hf : IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f)
    (b : β) (e : τ) (hq : 0 < F.quota T b e) :
    PolynomialCertificate.Detects p (pull (M b).val f) (F.mult e ∘ idx b) (E + s)
      (F.quota T b e * (p : ℝ) ^ (s - 1) + (E + s) * (ρ * (T * (p : ℝ) ^ (s - 1)))) := by
  intro v w hw G Y Δ hG hΔ
  refine (hf.order b _ (fun _ => F.mult_le ..) hw G Y Δ hG hΔ).mono ?_
  conv_rhs => rw [add_mul, mul_assoc ((E : ℝ) + s)]
  refine add_le_add ?_ le_rfl
  rw [← mul_assoc, mul_comm _ (T : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Nat.floor_le (Nat.pos_of_floor_pos hq).le
variable [Fintype σ] [Nonempty α]
private theorem representatives
    (hf : IsTarget E M ρ (T * (p : ℝ) ^ (s - 1)) f)
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1)
    {Y : α → MvPolynomial σ (W p s (ZMod p))} (hY : ∀ j, Deg 1 k (Y j)) (b : β) :
    let D := T * (p : ℝ) ^ (s - 1)
    let J := ⌊ρ * T⌋₊
    ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((s + 2) * D) B ∧
      B.totalDegree + J ≤ F.L T J b ∧
      ∀ z : σ → (W p s (ZMod p)), (M b).val *ᵥ (F.val z ∘ idx b) = eval z ∘ Y →
        Rect z (ρ * D) J (ordShift (W.base ∘ z)
          (ordinary (map (Int.castRingHom _) (F.h T J b)) * B))
          (C (waeval (expandW ∘ Y) f)) := by
  intro D J
  let A := act ((M b)⁻¹).val Y
  have hA : ∀ j, Deg 1 k (A j) := deg_act _ hY
  let g e := map (Int.castRingHom (W p s (ZMod p))) (F.g e)
  have hg : ∀ e, Deg 1 (F.len e) (g e) :=
    fun e => ((deg_one_nat_iff _).mpr (F.deg e)).map _
  obtain ⟨B, hw, ht, hz⟩ := PolynomialCertificate.mix (m := fun e j => F.mult e (idx b j))
    hT hρ (by positivity : 0 ≤ (E : ℝ) + s)
    (fun j => F.budget _) hA hg (deg_pull _ hf.deg) (F.detection hf b)
  refine ⟨B, hw, ?_, fun z hzY => ?_⟩
  · have hJ : J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
    change B.totalDegree ≤ k * T - F.degH T J b at ht
    unfold L
    rw [add_mul, one_mul, add_comm (k * T), Nat.add_sub_assoc (F.degH_le ..), add_comm T]
    exact add_le_add ht hJ
  · have ha : eval z ∘ A = F.val z ∘ idx b := by
      rw [eval_act, ← hzY, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    have harg (j : α) : eval z (A j) = ∏ e, eval z (g e) ^ F.mult e (idx b j) := by
      rw [show eval z (A j) = _ from congrFun ha j, Function.comp_apply, val, a]
      simp [g, eval_map]
      rfl
    have hgg (e : τ) : map W.base (g e) = map (Int.castRingHom _) (F.g e) := by
      unfold g
      rw [map_map, show W.base.comp (Int.castRingHom (W p s (ZMod p))) = Int.castRingHom (ZMod p)
        from Subsingleton.elim ..]
    rw [← common (M b)]
    rw [h, map_prod]
    simp only [map_pow, ← hgg]
    exact hz z harg
variable [DecidableEq σ] [Fintype β] [DecidableEq β]
public theorem certificate {R : Type} [CommRing R] {red : R →+* (W p s (ZMod p))}
    {z : ι → σ → R} {x : ι → α → (W p s (ZMod p))} {first : β} {target : ι}
    {P : MvPolynomial α (ZMod p)} {T₀ : ℕ} {degree radius : ℝ}
    (hT : Fintype.card σ ≤ T) (hρ : ρ ≤ 1) (hdvd : T₀ ∣ T)
    (hP : Avoids E T₀ M ρ P)
    (hrel : ∀ i b, (M b).val *ᵥ (fun j => red (F.val (z i) (idx b j))) = x i)
    (hx : eval (W.base ∘ x target) P ≠ 0)
    (hd : (s + 3) * (T * (p : ℝ) ^ (s - 1)) ≤ degree)
    (hr : radius ≤ ρ * (T * (p : ℝ) ^ (s - 1))) :
    OAI.NumberTheory.ABC.HasCert (fun i j => red (z i j))
      (fun i b => (F.S T ⌊ρ * T⌋₊ (z i) b).map (W.base.comp red))
      first target degree radius := by
  let D := T * (p : ℝ) ^ (s - 1)
  let J := ⌊ρ * T⌋₊
  let z' i := red ∘ z i
  let c i := W.base ∘ z' i
  obtain ⟨f, hf, ht⟩ := hP _ hx T hdvd
  have hrel' i b : (M b).val *ᵥ (F.val (z' i) ∘ idx b) = x i := by
    rw [show F.val (z' i) ∘ idx b =
      (fun j => red (F.val (z i) (idx b j))) from funext fun _ => F.val_map red _ _]
    exact hrel i b
  let Y := act (M first).val (fun j => map (Int.castRingHom _) (F.a (idx first j)))
  have hY : ∀ j, Deg 1 k (Y j) :=
    deg_act _ (fun j => (F.degree_a _).map _)
  have hY' i : eval (z' i) ∘ Y = x i := by
    rw [eval_act, ← hrel' i first]
    congr 1
    funext j
    simp only [Function.comp_apply, eval_map, val]
    rfl
  let Φ := waeval (expandW ∘ Y) f
  have hΦ : waeval (z' target) Φ ≠ 0 := by
    unfold Φ
    rw [algHom_waeval]
    simp_rw [Function.comp_apply, map_waeval_expandW_self]
    rw [← hY' target] at ht
    exact ht
  choose B hB hL he using F.representatives hf hT hρ hY
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) radius
  let H b : Mixed σ s (ZMod p) := ordinary (map (Int.castRingHom _) (F.h T J b))
  refine hasCert_pairing c (fun i b t => if t = b then ordShift (c i) (H b) else 0)
    B (fun _ => C Φ) ?_ hB hL ?_ (normalizes_witt ha hinv _) ?_
  · intro i b t m n
    rw [F.S_map, F.S_apply]
    split
    · rw [← coeff_ordinary, ordinary_translate, map_mul ordinary,
        ordinary_monomial, map_one, map_mul]
      rfl
    · rw [map_zero, zero_mul, coeff_zero_apply]
  · intro i b
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    have := he b (z' i) ((hrel' i b).trans (hY' i).symm)
    exact fun m hm => (this m hm).mono hr
  · apply le_trans _ hd
    calc
      _ ≤ (s + 2) * D + 1 * D := add_le_add le_rfl
        (hr.trans (mul_le_mul_of_nonneg_right hρ (by positivity)))
      _ = _ := by unfold D; ring
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Vojta.Geometry.Ultrafield.Basic
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Vojta.Geometry
variable {ι : Type*} (u : Ultrafilter ι) (F : ι → Type*) [∀ i, CommRing (F i)]
private def ultraCon : RingCon (∀ i, F i) where
  r x y := ∀ᶠ i in u, x i = y i
  iseqv := {
    refl := fun _ => .of_forall fun _ => rfl
    symm := fun h => h.mono fun _ => Eq.symm
    trans := fun h k => (h.and k).mono fun _ e => e.1.trans e.2
  }
  mul' h k := (h.and k).mono fun _ e => congrArg₂ (· * ·) e.1 e.2
  add' h k := (h.and k).mono fun _ e => congrArg₂ (· + ·) e.1 e.2
private lemma ultraCon_isField (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (ultraCon u F).Quotient := by
  refine ⟨⟨0, 1, fun h => ?_⟩, mul_comm, ?_⟩
  · have h : ∀ᶠ i in u, (0 : F i) = 1 :=
      ((ultraCon u F).eq (a := 0) (b := 1)).mp h
    obtain ⟨_, hi⟩ := h.exists
    exact zero_ne_one hi
  · intro a
    obtain ⟨x, rfl⟩ := (ultraCon u F).mk'_surjective a
    intro h
    have hx : ∀ᶠ i in u, x i ≠ 0 :=
      Ultrafilter.frequently_iff_eventually.mp <| not_eventually.mp
        (fun e => h (((ultraCon u F).eq (a := x) (b := 0)).mpr e))
    refine ⟨(ultraCon u F).mk' x⁻¹, ?_⟩
    rw [← map_mul]
    exact ((ultraCon u F).eq (a := _) (b := 1)).mpr
      (hx.mono fun _ e => mul_inv_cancel₀ e)
section
public def Ultrafield : Type _ := (ultraCon u F).Quotient
namespace Ultrafield
public instance instCommRing : CommRing (Ultrafield u F) :=
  inferInstanceAs (CommRing (ultraCon u F).Quotient)
variable {u F}
public def mk : (∀ i, F i) →+* Ultrafield u F := (ultraCon u F).mk'
lemma mk_surjective : Function.Surjective (mk (u := u) (F := F)) :=
  (ultraCon u F).mk'_surjective
lemma mk_eq_mk {x y : ∀ i, F i} :
    mk (u := u) x = mk y ↔ ∀ᶠ i in u, x i = y i := (ultraCon u F).eq
public def rep (x : Ultrafield u F) : ∀ i, F i :=
  (mk_surjective x).choose
@[simp] lemma mk_rep (x : Ultrafield u F) : mk (rep x) = x :=
  (mk_surjective x).choose_spec
lemma mk_ne_mk {x y : ∀ i, F i} :
    mk (u := u) x ≠ mk y ↔ ∀ᶠ i in u, x i ≠ y i := by
  rw [Ne, mk_eq_mk, not_eventually, Ultrafilter.frequently_iff_eventually]
lemma mk_eq_zero {x : ∀ i, F i} :
    mk (u := u) x = 0 ↔ ∀ᶠ i in u, x i = 0 := by
  rw [← map_zero mk, mk_eq_mk]
  rfl
lemma mk_ne_zero {x : ∀ i, F i} :
    mk (u := u) x ≠ 0 ↔ ∀ᶠ i in u, x i ≠ 0 := by
  rw [← map_zero mk, mk_ne_mk]
  rfl
lemma mk_eq_iff {x : ∀ i, F i} {y : Ultrafield u F} :
    mk x = y ↔ ∀ᶠ i in u, x i = rep y i := by
  rw [← mk_eq_mk, mk_rep]
lemma eventually_rep_mk (u : Ultrafilter ι) (x : ∀ i, F i) :
    ∀ᶠ i in u, rep (mk (u := u) x) i = x i :=
  mk_eq_mk.mp (mk_rep _)
public instance [∀ i, CharZero (F i)] : CharZero (Ultrafield u F) where
  cast_injective m n h := by
    have H : mk (u := u) (m : ∀ i, F i) = mk n := by rw [map_natCast, map_natCast, h]
    simp only [mk_eq_mk, Pi.natCast_apply, Nat.cast_inj] at H
    exact H.exists.choose_spec
public def lift {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y) :
    Ultrafield u F →+* R :=
  (ultraCon u F).lift f (fun _ _ => h _ _)
@[simp] lemma lift_mk {R : Type*} [NonAssocSemiring R] (f : (∀ i, F i) →+* R)
    (h : ∀ x y, (∀ᶠ i in u, x i = y i) → f x = f y)
    (x : ∀ i, F i) :
    lift f h (mk x) = f x := by rfl
variable {G : ι → Type*} [∀ i, CommRing (G i)]
public def map (f : ∀ i, F i →+* G i) : Ultrafield u F →+* Ultrafield u G :=
  lift (mk.comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom F i)))
    (fun _ _ h => mk_eq_mk.mpr (h.mono fun i e => congrArg (f i) e))
@[simp] lemma map_mk (f : ∀ i, F i →+* G i) (x : ∀ i, F i) :
    map f (mk (u := u) x) = mk (fun i => f i (x i)) := by rfl
variable {κ : Type*} {v : Ultrafilter κ}
public def reindex (σ : κ → ι) (h : Tendsto σ v u) :
    Ultrafield u F →+* Ultrafield v (fun j => F (σ j)) :=
  lift (mk.comp (RingHom.pi fun j => Pi.evalRingHom F (σ j)))
    (fun _ _ e => mk_eq_mk.mpr (h.eventually e))
@[simp] lemma reindex_mk (σ : κ → ι) (h : Tendsto σ v u) (x : ∀ i, F i) :
    reindex σ h (mk x) = mk (fun j => x (σ j)) := by rfl
section Germ
variable (u) (K : Type*) [CommRing K]
public def germEquiv : Ultrafield u (fun _ => K) ≃+* Germ (u : Filter ι) K := by
  refine RingEquiv.ofBijective
    (lift (Germ.coeRingHom _) (fun _ _ h => Germ.coe_eq.mpr h)) ⟨?_, ?_⟩
  · intro x y e
    obtain ⟨_, rfl⟩ := mk_surjective x
    obtain ⟨_, rfl⟩ := mk_surjective y
    exact mk_eq_mk.mpr (Germ.coe_eq.mp e)
  · intro x
    refine Germ.inductionOn x fun f => ⟨mk f, ?_⟩
    rfl
@[simp] lemma germEquiv_mk (x : ι → K) :
    germEquiv u K (mk x) = (x : Germ (u : Filter ι) K) := by rfl
@[simp] lemma germEquiv_symm_coe (x : ι → K) :
    (germEquiv u K).symm x = mk x :=
  (germEquiv u K).symm_apply_eq.mpr (germEquiv_mk u K x).symm
end Germ
section Field
variable {F : ι → Type*} [∀ i, Field (F i)]
lemma isField (u : Ultrafilter ι) (F : ι → Type*) [∀ i, Field (F i)] :
    IsField (Ultrafield u F) := ultraCon_isField u F
public instance instField : Field (Ultrafield u F) := (isField u F).toField
@[simp] lemma mk_inv (x : ∀ i, F i) :
    mk (u := u) x⁻¹ = (mk x)⁻¹ := by
  by_cases h : mk (u := u) x = 0
  · rw [h, inv_zero]
    simpa only [mk_eq_zero, Pi.inv_apply, inv_eq_zero] using h
  · apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← map_one mk]
    exact mk_eq_mk.mpr ((mk_ne_zero.mp h).mono fun _ => inv_mul_cancel₀)
@[simp] lemma mk_div (x y : ∀ i, F i) :
    mk (u := u) (x / y) = mk x / mk y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, mk_inv]
end Field
end Ultrafield
end
end OAI.NumberTheory.Vojta.Geometry
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ExceptionalPolynomial
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Filter MvPolynomial NumberField OAI.NumberTheory.ABC.Witt
namespace Descent
variable {ι α : Type}
section
open OAI.NumberTheory.Vojta.Geometry Ultrafield
private lemma projection {u : Ultrafilter ι} {p : ι → ℕ} [∀ i, Fact (p i).Prime] {ν : Type}
    {S : Finset ν} {c : (i : ι) → ν → ZMod (p i)}
    (hp : Tendsto p u atTop)
    (hc : ∀ i, ∃ m ∈ S, c i m ≠ 0) :
    ∃ a : ν → ℚ, (∃ m ∈ S, a m ≠ 0) ∧
      ∀ t : ν → ℤ, ∑ m ∈ S, t m • a m ≠ 0 →
        ∀ᶠ i in u, ∑ m ∈ S, t m • c i m ≠ 0 := by
  let R := Ultrafield u (fun i => ZMod (p i))
  let : CharZero R := charZero_of_inj_zero fun n hn => by
    have he : ∀ᶠ i in u, (n : ZMod (p i)) = 0 :=
      (mk_eq_zero (x := (n : ∀ i, ZMod (p i)))).mp (by rwa [map_natCast])
    obtain ⟨i, hi, hlt⟩ := (he.and (hp.eventually (eventually_gt_atTop n))).exists
    exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff ..).mp hi) hlt
  obtain ⟨m, hm, he⟩ := (Ultrafilter.eventually_exists_mem_iff S.finite_toSet
    (P := fun m i => c i m ≠ 0) (f := u)).mp (Eventually.of_forall hc)
  let C (m : ν) : ∀ i, ZMod (p i) := fun i => c i m
  have hC : (mk (C m) : R) ≠ 0 := mk_ne_zero.mpr he
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hC
  refine ⟨fun m => f (mk (C m)), ⟨m, hm, hf⟩, fun t ht => ?_⟩
  have hsum : f (mk (∑ m ∈ S, t m • C m)) ≠ 0 := by
    simpa only [map_sum, map_zsmul] using ht
  filter_upwards [(mk_ne_zero (x := ∑ m ∈ S, t m • C m) (u := u)).mp
    (fun e => hsum (e ▸ map_zero f))] with i hi
  simpa only [Finset.sum_apply, Pi.smul_apply] using hi
end
section
variable {ν K : Type} [Field K] [NumberField K]
private lemma trace_detect {x : K} (hx : x ≠ 0) :
    ∃ b : 𝓞 K, Algebra.trace ℚ K (x * b.val) ≠ 0 := by
  have ha : IsAlgebraic ℤ x⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨n, hn, hi⟩ := ha.exists_integral_multiple
  refine ⟨⟨_, hi⟩, ?_⟩
  change Algebra.trace ℚ K (x * (n • x⁻¹)) ≠ 0
  rw [mul_smul_comm, mul_inv_cancel₀ hx, zsmul_eq_mul, mul_one,
    ← map_intCast (algebraMap ℚ K), Algebra.trace_algebraMap, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (by exact_mod_cast hn)
private lemma trace_dot {S : Finset ν} {a : ν → ℚ} {y : ν → 𝓞 K}
    (hy : ∑ m ∈ S, a m • (y m).val ≠ 0) :
    ∃ b : 𝓞 K, ∑ m ∈ S, (Algebra.trace ℤ _ (y m * b)) • a m ≠ 0 := by
  obtain ⟨b, hb⟩ := trace_detect hy
  rw [Finset.sum_mul, map_sum] at hb
  refine ⟨b, ?_⟩
  simp_rw [zsmul_eq_mul, Algebra.coe_trace_int]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro m _
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  rfl
variable [IsGalois ℚ K]
private lemma trace_sum (x : 𝓞 K) :
    (Algebra.trace ℤ _ x : 𝓞 K) = ∑ σ : Gal(K/ℚ), RingOfIntegers.mapRingHom σ.toRingHom x := by
  have h := trace_eq_sum_automorphisms (K := ℚ) (x := x.val)
  rw [← Algebra.coe_trace_int, map_intCast] at h
  apply RingOfIntegers.ext
  simp only [map_intCast, map_sum]
  exact h
private lemma reduce_dot {R : Type} [CommRing R] (red : 𝓞 K →+* R)
    {S : Finset ν} {y : ν → 𝓞 K} {b : 𝓞 K} {c : ν → R}
    (h : ∑ m ∈ S, (Algebra.trace ℤ _ (y m * b)) • c m ≠ 0) :
    ∃ σ : Gal(K/ℚ), ∑ m ∈ S, c m * red (RingOfIntegers.mapRingHom σ.toRingHom (y m)) ≠ 0 := by
  contrapose! h
  simp_rw [zsmul_eq_mul, ← map_intCast red, trace_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  simp_rw [map_mul]
  rw [show (0 : R) = (∑ m ∈ S, c m * red (RingOfIntegers.mapRingHom σ.toRingHom (y m))) *
      red (RingOfIntegers.mapRingHom σ.toRingHom b) by rw [h, zero_mul], Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm, mul_assoc]
end
section
variable [Finite α]
private lemma equation {u : Ultrafilter ι} {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (hp : Tendsto p u atTop)
    {P : (i : ι) → MvPolynomial α (ZMod (p i))} {d : ℕ}
    (hne : ∀ i, P i ≠ 0) (hd : ∀ i, (P i).IsHomogeneous d) :
    ∃ Q : MvPolynomial α ℚ, Q ≠ 0 ∧ Q.IsHomogeneous d ∧
      ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (x : α → 𝓞 K),
      aeval (fun j => (x j).val) Q ≠ 0 →
        ∀ᶠ i in u, ∀ red : 𝓞 K →+* ZMod (p i),
          ∃ σ : Gal(K/ℚ), eval (red ∘ RingOfIntegers.mapRingHom σ.toRingHom ∘ x) (P i) ≠ 0 := by
  classical
  let S : Finset (α →₀ ℕ) := (Finsupp.finite_of_degree_eq d).toFinset
  have hS (m) : m ∈ S ↔ m.degree = d := Set.Finite.mem_toFinset _
  have hs (i) : (P i).support ⊆ S := by
    intro m hm
    rw [hS, Finsupp.degree_eq_weight_one]
    exact hd i (mem_support_iff.mp hm)
  have hc (i) : ∃ m ∈ S, (P i).coeff m ≠ 0 := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr (hne i)
    exact ⟨m, hs i hm, mem_support_iff.mp hm⟩
  obtain ⟨a, ⟨m, hm, ha⟩, proj⟩ := projection (c := fun i m => (P i).coeff m) hp hc
  refine ⟨∑ m ∈ S, monomial m (a m), ?_, ?_, ?_⟩
  · intro h
    exact ha (by
      simpa [coeff_sum, coeff_monomial, hm] using congrArg (fun x : MvPolynomial α ℚ => x.coeff m) h)
  · exact IsHomogeneous.sum _ _ _ fun e he => isHomogeneous_monomial _ ((hS e).mp he)
  intro K _ _ _ x hx
  let y (e : α →₀ ℕ) := ∏ j ∈ e.support, x j ^ e j
  have hy : ∑ e ∈ S, a e • (y e).val ≠ 0 := by
    simpa only [map_sum, aeval_monomial, Finsupp.prod, y, RingOfIntegers.coe_eq_algebraMap,
      map_prod, map_pow, Algebra.smul_def] using hx
  obtain ⟨b, hb⟩ := trace_dot hy
  filter_upwards [proj _ hb] with i hi red
  obtain ⟨σ, hσ⟩ := reduce_dot red hi
  refine ⟨σ, ?_⟩
  rw [eval_eq, Finset.sum_subset (hs i)]
  · simpa only [Function.comp_apply, y, map_prod, map_pow] using hσ
  · intro e _ he
    rw [notMem_support_iff.mp he, zero_mul]
end
variable (good : (p : ℕ) → [Fact p.Prime] → MvPolynomial α (ZMod p) → Prop)
public def Works (s : ℕ) [NeZero s] (Q : MvPolynomial α ℚ) : Prop :=
  ∀ (J : Type) [Finite J]
    (x : (j : J) → α → 𝓞 ℚ),
    (∀ j, aeval (fun a => (x j a).val) Q ≠ 0) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : (j : J) → ℚ →+* K),
      ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* W p s (ZMod p)),
        ∃ P, good p P ∧
          ∀ j, eval (W.base ∘ red ∘ RingOfIntegers.mapRingHom (f j) ∘ x j) P ≠ 0
public theorem descend [Finite α] (d s : ℕ) [NeZero s]
    (h : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
       ∃ P : MvPolynomial α (ZMod p), P ≠ 0 ∧ P.IsHomogeneous d ∧ good p P) :
    ∃ Q : MvPolynomial α ℚ, Q ≠ 0 ∧ Q.IsHomogeneous d ∧ Works good s Q := by
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  choose p hle hp using fun n : ℕ => Nat.exists_infinite_primes (max p₀ n)
  letI fact (n : ℕ) : Fact (p n).Prime := ⟨hp n⟩
  have ht : Tendsto p u atTop := tendsto_atTop.mpr fun b =>
    ((eventually_ge_atTop b).filter_mono hu).mono fun i hi =>
      hi.trans ((le_max_right ..).trans (hle i))
  choose P hne hd hg using fun i => @hp₀ (p i) ((le_max_left ..).trans (hle i)) (fact i)
  obtain ⟨Q, hQ, hQd, hspec⟩ := equation ht hne hd
  refine ⟨Q, hQ, hQd, ?_⟩
  intro J _ x hx
  have self (A : Algebra ℚ ℚ) : @IsGalois ℚ _ ℚ _ A := by
    cases Subsingleton.elim (Algebra.id ℚ) A
    exact IsGalois.self ℚ
  letI : IsGalois ℚ ℚ := self _
  have often : ∃ᶠ n : ℕ in atTop, ∃ σ : J → Gal(ℚ/ℚ),
      ∃ (_ : Fact n.Prime) (red : 𝓞 ℚ →+* W n s (ZMod n)), ∃ P,
        good n P ∧ ∀ j, eval
          (W.base ∘ red ∘ RingOfIntegers.mapRingHom (σ j).toRingHom ∘ x j) P ≠ 0 := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [eventually_all.mpr fun j => hspec ℚ (x j) (hx j)] with i hi
    let red : 𝓞 ℚ →+* W (p i) s (ZMod (p i)) :=
      (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
    choose σ hσ using fun j => hi j (W.base.comp red)
    exact ⟨σ, fact i, red, P i, hg i, hσ⟩
  obtain ⟨σ, hσ⟩ := frequently_exists.mp often
  exact ⟨ℚ, inferInstance, inferInstance, fun j => (σ j).toRingHom, hσ⟩
end Descent
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBoundOfObstruction
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Filter NumberField MvPolynomial
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Transcendence.Arith
open Fintype (card)
open scoped Matrix
namespace Assembly
variable {α β γ τ σ : Type} {idx : β → α → γ}
variable [Fintype α] [DecidableEq α] {E k s T₀ : ℕ} {ρ : ℝ}
variable {base : β} {M : β → (Matrix α α ℤ)ˣ} {Q : MvPolynomial α ℚ}
private def Available (b E s : ℕ) [NeZero s] (ρ : ℝ) (k : ℕ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] (ratio : ℝ),
    ∃ c : Scale, b ≤ c.S ∧ (s : ℝ) + 3 ≤ c.Cstar ∧ c.rho ≤ ρ ∧
      c.zeta ≤ 1 / E ∧ ratio ≤ c.n ∧ FiniteObstruction.NoList c s k σ
private theorem scales (fo : FiniteObstruction.ListObstruction) (b : ℕ) [NeZero s]
    (hs : 10 ^ 6 ≤ s) (hE : 0 < E) (hρ : 0 < ρ) :
    ∀ᶠ k : ℕ in atTop, Available b E s ρ k := by
  have h : ∀ᶠ S : ℝ in atTop, b ≤ S ∧ (s : ℝ) + 3 ≤ S ^ 2 ∧
      1 / S ^ 3 ≤ ρ ∧ 1 / S ≤ 1 / E := by
    simp only [eventually_and, one_div]
    exact ⟨eventually_ge_atTop _,
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop _),
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).inv_tendsto_atTop.eventually (ge_mem_nhds hρ),
      tendsto_inv_atTop_zero.eventually (ge_mem_nhds (by positivity))⟩
  obtain ⟨S, hk, hb, hs', hr, hz⟩ := ((fo s hs).and h).exists
  refine hk.mono fun k hk σ _ _ _ ratio => ?_
  obtain ⟨c, rfl, hn, hc⟩ := hk σ ⌈ratio⌉₊
  exact ⟨c, hb, hs', hr, hz, Nat.ceil_le.mp hn, hc⟩
private def frame (R : Type) [CommRing R] (m : (Matrix α α ℤ)ˣ) : (Matrix α α R)ˣ :=
  Units.map (Int.castRingHom R).mapMatrix.toMonoidHom m
private theorem frame_map {R R' : Type} [CommRing R] [CommRing R']
    (f : R →+* R') (m : (Matrix α α ℤ)ˣ) (x : α → R) (i : α) :
    f (((frame R m).val *ᵥ x) i) = ((frame R' m).val *ᵥ (f ∘ x)) i := by
  have h : (frame R m).val.map f = (frame R' m).val := by
    ext i j
    exact map_intCast f (m.val i j)
  rw [f.map_mulVec, h]
private def good (M : β → (Matrix α α ℤ)ˣ)
    (E s T₀ : ℕ) [NeZero s] (ρ : ℝ) (p : ℕ) [Fact p.Prime]
    (P : MvPolynomial α (ZMod p)) : Prop :=
  JetCount.Avoids E T₀ (frame (W p s (ZMod p)) ∘ M) ρ P
section
variable [Nonempty α] [Fintype β] [DecidableEq β] [Nontrivial β]
variable [Fintype τ] [Fintype σ] [DecidableEq σ] [Nonempty σ]
variable [NeZero s]
private def Label (F : ProbePlan idx τ σ E k)
    (base : β) (M : β → (Matrix α α ℤ)ˣ) (Q : MvPolynomial α ℚ)
    (ρ C H : ℝ) : Prop :=
  ∃ (y : σ → 𝓞 ℚ),
    C ≤ H ∧
    ProbePlan.Modest k H y ∧
    (∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ H y) ∧
    (∀ b, (frame _ (M b)).val *ᵥ (F.val y ∘ idx b) = F.val y ∘ idx base) ∧
    aeval (fun j => (F.val y (idx base j)).val) Q ≠ 0
private theorem separate {P : ℝ → ℝ → Prop}
    (h : ∃ᶠ C in atTop, ∃ H, C ≤ H ∧ P C H)
    (c b : ℝ) (n : ℕ) :
    ∃ H : Fin n → ℝ, (∀ i j, i < j → b * H i ≤ H j) ∧
      (∀ i, 0 < H i) ∧ (∀ i, ∃ C, c ≤ C ∧ P C (H i)) := by
  let Q x := 0 < x ∧ ∃ C, c ≤ C ∧ P C x
  have hs (s : Finset ℝ) : ∃ x, Q x ∧ ∀ y ∈ s, b * y ≤ x := by
    obtain ⟨d, hd⟩ := Finite.exists_le (fun y : s => b * y)
    obtain ⟨C, ⟨x, hx, hp⟩, hpos, hc, hge⟩ :=
      (h.and_eventually ((eventually_gt_atTop 0).and
        ((eventually_ge_atTop c).and (eventually_ge_atTop d)))).exists
    exact ⟨x, ⟨hpos.trans_le hx, C, hc, hp⟩, fun y hy => (hd ⟨y, hy⟩).trans (hge.trans hx)⟩
  obtain ⟨H, hH, sep⟩ := exists_seq_of_forall_finset_exists Q
    (fun x y => b * x ≤ y) (fun s _ => hs s)
  exact ⟨fun i => H i, fun i j hij => sep i j hij, fun i => (hH i).1, fun i => (hH i).2⟩
private theorem bound (hT₀ : 0 < T₀) (hρ : 0 < ρ) (hle : ρ ≤ 1)
    (works : Descent.Works (good M E s T₀ ρ) s Q)
    (av : Available (card β) E s ρ k) (F : ProbePlan idx τ σ E k) :
    ∀ᶠ C in atTop, ¬ ∃ H, C ≤ H ∧ Label F base M Q ρ C H := by
  obtain ⟨growth, ratio, dims⟩ := F.dimensions hρ hle
  obtain ⟨c, halt, hd, hr, hz, hn, A, no⟩ := av σ ratio
  apply not_frequently.mp
  intro freq
  obtain ⟨H, sep, pos, h⟩ := separate freq A c.separation c.N
  choose C hC hL using h
  unfold Label at hL
  choose y hH modest cheap rel ne using hL
  obtain ⟨K, _, _, f, hp⟩ := works _ (fun i => F.val (y i) ∘ idx base) ne
  let g i := RingOfIntegers.mapRingHom (f i)
  let z i := g i ∘ y i
  refine no K z H sep (fun i => ?_) ?_
  · exact ⟨g i, y i, fun _ => rfl, modest i,
      (hC i).trans (hH i)⟩
  have freqT : ∃ᶠ T : ℕ in atTop, T₀ ∣ T :=
    frequently_atTop.mpr fun m => ⟨T₀ * m, Nat.le_mul_of_pos_left _ hT₀, dvd_mul_right ..⟩
  refine ⟨growth, (freqT.and_eventually (dims.and ((eventually_all.mpr cheap).and
    (eventually_ge_atTop (card σ))))).mono ?_⟩
  rintro T ⟨dvd, dim, low, hT⟩
  let J := ⌊ρ * T⌋₊
  have hzlow i : F.HasSavings T J (H i) (z i) := (low i).map (f i)
  have Th i : 0 < T * H i :=
    mul_pos (Nat.cast_pos.mpr (Fintype.card_pos.trans_le hT)) (pos i)
  let d : ProbeData K c := {
    Row := F.Row T J
    rowNe := ⟨⟨base, 0⟩⟩
    Col := Mon σ J
    Alt := β
    first := base
    another := exists_ne _
    halt := halt
    h i := T * H i
    h_pos := Th
    h_sep i j hij := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (sep i j hij) (Nat.cast_nonneg _)
    probe i := F.S T J (z i)
    upper i := (hzlow i).upper
    saving i := by
      obtain ⟨v, l, m, a⟩ := (hzlow i).saving
      exact ⟨v, l, m.trans (mul_le_mul_of_nonneg_right (neg_le_neg hz) (Th i).le), a⟩
    disjoint i b hb row col nz col' := by
      have h : row.1 = base := by
        by_contra h
        exact nz (by rw [F.S_apply, if_neg h])
      simp only [F.S_apply, h, if_neg hb.symm]
    aspect := dim.aspect.trans (add_le_add_left hn _)
  }
  refine ⟨d, fun i => rfl, dim.row, dim.col, hp.mono ?_⟩
  rintro p ⟨hp', red, P, hP, hx⟩
  let r i := red.comp (g i)
  refine ⟨hp', red, fun target => ?_⟩
  rw [mul_assoc, mul_assoc]
  refine F.certificate (x := fun i => r i ∘ F.val (y i) ∘ idx base)
    hT hle dvd hP ?_ (hx target)
    (mul_le_mul_of_nonneg_right hd (by positivity))
    (mul_le_mul_of_nonneg_right hr (by positivity))
  intro i b
  have e : (fun j => red (F.val (z i) (idx b j))) = r i ∘ F.val (y i) ∘ idx b := by
    funext j
    rw [F.val_map (g i) (y i)]
    rfl
  rw [e]
  funext j
  refine (frame_map (r i) (M b) (F.val (y i) ∘ idx b) j).symm.trans ?_
  rw [rel]
  rfl
end
end Assembly
open Assembly
public theorem uniformFormsBound_of_listObstruction {deg}
    (jet : JetCount.WittPolynomialBound deg) (plan : ProbePlan.SavingsBound)
    (fo : FiniteObstruction.ListObstruction) : UniformFormsBound deg := by
  intro α β _ _ _ _ _ _ d
  obtain ⟨comp, h⟩ := jet α β
  refine ⟨comp, ?_⟩
  intro γ _ _ _ idx base M E hE
  obtain ⟨s, T₀, ρ, hs, hT₀, hρ, hρ', h⟩ := h E hE
  have : NeZero s := ⟨(lt_of_lt_of_le (by norm_num) hs).ne'⟩
  obtain ⟨Q, hQ, hom, works⟩ :=
    Descent.descend (good M E s T₀ ρ) (d E) s (h.mono fun _ hp _ => hp _)
  refine ⟨Q, hQ, hom, ?_⟩
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hE
  have hle : ρ ≤ 1 := hρ'.trans <| div_le_self zero_le_one <|
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast hE0)
  obtain ⟨k, av, τ, σ, _, _, _, _, _, plans, fin, C₀, get⟩ :=
    ((scales fo (card β) hs hE0 hρ).and (plan α β γ idx E ρ hE hρ hρ')).exists
  have := fin.to_subtype
  have he := eventually_all.mpr fun F : plans => bound (base := base) hT₀ hρ hle works av F.val
  obtain ⟨C, no, th, hC⟩ :=
    (he.and ((eventually_ge_atTop (C₀ * Gauge.fieldLoss ℚ)).and (eventually_ge_atTop 0))).exists
  refine ⟨card α * card γ * C, ?_⟩
  intro a ne ha rel sel
  rcases le_total (projectiveHeight a) C with lo|hi
  · have hn : 0 ≤ factor α γ E * projectiveHeight a + radical a :=
      add_nonneg (mul_nonneg (by unfold factor; positivity)
        (projectiveHeight_nonneg _)) (radical_nonneg _)
    exact (mean_sum_lam_le ha _).trans <| (mul_le_mul_of_nonneg_left lo
      (by positivity)).trans (le_add_of_nonneg_left hn)
  apply le_add_of_le_of_nonneg _ (by positivity)
  by_contra! win
  obtain ⟨F, mem, y, ⟨c, hc, hy⟩, modest, cheap⟩ :=
    get ℚ a (th.trans hi) ha ⟨sel, win⟩
  have tall := hi
  have e b : algebraMap (𝓞 ℚ) ℚ ∘ F.val y ∘ idx b = c • (a ∘ idx b) :=
    funext fun _ => hy _
  refine no ⟨F, mem⟩ ⟨_, tall, y,
    hi, modest, cheap, ?_, ?_⟩
  · intro b
    have hr : (frame ℚ (M b)).val *ᵥ (a ∘ idx b) = a ∘ idx base := rel b
    funext i
    apply RingOfIntegers.coe_injective
    rw [frame_map, e, Matrix.mulVec_smul, hr]
    exact congrFun (e base).symm i
  · change aeval (algebraMap (𝓞 ℚ) ℚ ∘ F.val y ∘ idx base) Q ≠ 0
    rw [e, Curve.aeval_smul hom]
    exact mul_ne_zero (pow_ne_zero _ hc) ne
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.TypicalMonomials
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open MvPolynomial
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
public def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥
public abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ
variable {I : Type} {m : ℕ}
open Classical in
public def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0
public def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)
variable [Fintype I]
public def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|
public structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))
public structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)
public def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f
public def LongJets : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale I m p (T * (p : ℝ)^m) L H δ
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.Deviation
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {I : Type} [Fintype I] {m : ℕ}
public def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)
public def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D
public def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card
public def Concentration : Prop :=
  ∀ (I : Type) [Fintype I] (b τ a c : ℝ), 0 ≤ b → 0 < τ → 0 ≤ a → a < c →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        Concentrated I m p (T * (p : ℝ)^m) b τ a c
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.ExponentialMoment
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
lemma hasSum_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {u v : ℝ}
    (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (u * v) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.abs hg.summable.abs)
lemma hasSum_table {ι κ : Type} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp
    simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (α := ι) _ i]
    have z := ih _ (hn ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
      (fun j : {j // j ≠ i} => h j) rfl
    have hh := (Equiv.piSplitAt i (fun _ => κ)).hasSum_iff.mpr (hasSum_pair (h i) z)
    exact hh
public def Tilt {α : Type} (f g : α → ℝ) (c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ HasSum (fun a => exp (f a)) x ∧
    HasSum (fun a => exp (f a + g a)) y ∧ y ≤ c * x
namespace Tilt
variable {α β : Type} {f g : α → ℝ} {c : ℝ}
lemma mono {d : ℝ} (h : Tilt f g c) (hle : c ≤ d) : Tilt f g d := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  exact ⟨_, _, hx, hx', hy', h.trans (by gcongr)⟩
lemma pair {f' g' : β → ℝ} {c' : ℝ} (h : Tilt f g c) (h' : Tilt f' g' c') :
    Tilt (fun a : α × β => f a.1 + f' a.2) (fun a => g a.1 + g' a.2) (c * c') := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨u, v, hu, hu', hv', h'⟩ := h'
  refine ⟨_, _, mul_pos hx hu, ?_, (hasSum_pair hy' hv').congr_fun ?_, ?_⟩
  · simp_rw [exp_add]
    exact (hasSum_pair hx' hu' :)
  · intro a
    rw [add_add_add_comm, exp_add]
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h h' (hv'.nonneg fun _ => (exp_pos _).le)
      ((hy'.nonneg fun _ => (exp_pos _).le).trans h)
lemma table {ι : Type} [Fintype ι] {f g : ι → α → ℝ} {c : ι → ℝ}
    (h : ∀ i, Tilt (f i) (g i) (c i)) :
    Tilt (fun x : ι → α => ∑ i, f i (x i)) (fun x => ∑ i, g i (x i)) (∏ i, c i) := by
  choose x y hx hx' hy' h using h
  refine ⟨∏ i, x i, ∏ i, y i, Finset.prod_pos fun i _ => hx i, ?_, ?_, ?_⟩
  · simp_rw [exp_sum]
    exact (hasSum_table hx' :)
  · simp_rw [← Finset.sum_add_distrib, exp_sum]
    exact (hasSum_table hy' :)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => (hy' i).nonneg fun _ => (exp_pos _).le)
      fun i _ => h i
lemma equiv (e : β ≃ α) {f' g' : β → ℝ} (h : Tilt f g c)
    (hf : ∀ b, f' b = f (e b)) (hg : ∀ b, g' b = g (e b)) : Tilt f' g' c := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  refine ⟨_, _, hx, ?_, ?_, h⟩
  · simp_rw [hf]
    exact (e.hasSum_iff.mpr hx' :)
  · simp_rw [hf, hg]
    exact (e.hasSum_iff.mpr hy' :)
lemma either {g₁ g₂ : α → ℝ} (h₁ : Tilt f g₁ c) (h₂ : Tilt f g₂ c)
    (hg : ∀ a, g a = g₁ a ∨ g a = g₂ a) : Tilt f g (2 * c) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h₁
  obtain ⟨u, v, _, hu', hv', h'⟩ := h₂
  obtain rfl := hx'.unique hu'
  have he : ∀ a, exp (f a + g a) ≤ exp (f a + g₁ a) + exp (f a + g₂ a) := by
    intro a
    rcases hg a with he|he
    · rw [he]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [he]; exact le_add_of_nonneg_left (exp_pos _).le
  have hs := hy'.add hv'
  have ht := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) he hs.summable
  refine ⟨_, _, hx, hx', ht.hasSum, (ht.tsum_le_tsum he hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_assoc, two_mul]
  exact add_le_add h h'
end Tilt
public def Z (a : ℝ) : ℝ := (1 - exp (-a))⁻¹
lemma base_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - exp (-a) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
lemma Z_pos {a : ℝ} (ha : 0 < a) : 0 < Z a := inv_pos.mpr (base_pos ha)
lemma hasSum_Z {a : ℝ} (ha : 0 < a) : HasSum (fun n : ℕ => exp (-(n * a))) (Z a) := by
  simp_rw [← mul_neg, exp_nat_mul]
  exact hasSum_geometric_of_lt_one (exp_pos _).le (sub_pos.mp (base_pos ha))
lemma Z_lo {a : ℝ} (ha : 0 < a) : 1/a ≤ Z a := by
  simpa only [Z, one_div] using one_div_le_one_div_of_le (base_pos ha)
    (show 1 - exp (-a) ≤ a by linarith [add_one_le_exp (-a)])
lemma Z_hi {a : ℝ} (ha : 0 < a) : Z a ≤ exp a / a := by
  rw [Z, inv_eq_one_div, div_le_div_iff₀ (base_pos ha) ha, one_mul,
    mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  exact le_sub_iff_add_le.mpr (add_one_le_exp a)
lemma tilt_correction (t : ℝ) (ht : t ≤ 1/2) :
    1 / (1 - t) ≤ exp (t + 2*t^2) := by
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  have : 0 ≤ t^2 * (1 - 2*t) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith
lemma tilt_slot {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1/2) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => t*(n*a-1)) (exp (2*t^2 + 2*a)) := by
  rw [abs_le] at ht
  have ht' : 0 < 1 - t := by linarith
  have ha' := mul_pos ha ht'
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, ((hasSum_Z ha').mul_left (exp (-t))).congr_fun ?_, ?_⟩
  · intro n
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-t) * (exp (a*(1-t)) / (a*(1-t))) := by gcongr; exact Z_hi ha'
    _ = exp (-t) * (exp (a*(1-t)) * (1/a) * (1/(1-t))) := by
      rw [div_mul_eq_div_div, mul_one_div, mul_one_div]
    _ ≤ exp (-t) * (exp (a*2) * Z a * exp (t + 2*t^2)) := by
      have := Z_pos ha
      gcongr
      · linarith
      · exact Z_lo ha
      · exact tilt_correction t ht.2
    _ = exp (2*t^2 + 2*a) * Z a := by
      rw [show 2*t^2 + 2*a = -t + (a*2 + (t + 2*t^2)) by ring, exp_add (-t), exp_add (a*2)]
      ring
lemma Z_half {a : ℝ} (ha : 0 < a) : Z (a/2) ≤ 2 * Z a := by
  rw [Z, Z, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (base_pos (by positivity)) (base_pos ha)]
  rw [show -a = -(a/2) + -(a/2) by ring, exp_add]
  linarith [sq_nonneg (1 - exp (-(a/2)))]
lemma tilt_slack {a : ℝ} (ha : 0 < a) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => n*a/2) 2 := by
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, (hasSum_Z (half_pos ha)).congr_fun ?_, Z_half ha⟩
  intro n; congr 1; ring
variable {I : Type} [Fintype I] {m : ℕ}
public def oddH (m : ℕ) : ℝ := ∑ j : Fin m, 1 / (2*(j.val : ℝ) + 1)
public def signRate (s : ℝ) (j : Fin m) : ℝ := s / (2*(j.val : ℝ) + 1)
public def factor (q : ℝ) (p : ℕ) (j : Fin m) : ℝ :=
  q * (2*(j.val : ℝ) + 1) * (p : ℝ)^(j.val+1)
lemma signRate_le {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) : |signRate s j| ≤ 1/2 := by
  rw [signRate, abs_div]
  apply le_trans _ hs
  exact div_le_self (abs_nonneg _) ((le_add_of_nonneg_left (by positivity)).trans (le_abs_self _))
lemma signRate_sq {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) :
    2 * signRate s j ^ 2 ≤ 1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ) := by
  rw [signRate, div_pow, ← mul_div_assoc]
  have hs' : 2 * s^2 ≤ 1/2 := by nlinarith [sq_abs s, abs_nonneg s]
  apply le_trans (div_le_div_of_nonneg_right hs' (sq_nonneg _))
  field_simp
  have : 0 ≤ (j.val : ℝ) := by positivity
  nlinarith
lemma signRate_sum {s : ℝ} (hs : |s| ≤ 1/2) :
    ∑ j : Fin m, 2 * signRate s j ^ 2 ≤ 1 := by
  let f : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  calc
    _ ≤ ∑ j : Fin m, (f j.val - f (j.val+1)) := Finset.sum_le_sum fun j _ => by
          simpa [f, add_assoc, one_add_one_eq_two] using signRate_sq hs j
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])
variable {p : ℕ} {q : ℝ}
lemma factor_pos (hp : 0 < p) (hq : 0 < q) (j : Fin m) : 0 < factor q p j := by
  unfold factor; positivity
lemma factor_sum (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) : ∑ j : Fin m, 2 * factor q p j ≤ 4 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ _j : Fin m, 2 * (q * (2*m) * (p : ℝ)^m) := Finset.sum_le_sum fun j _ => by
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      unfold factor
      gcongr
      · linarith
      · exact j.isLt
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
public def rowBase (q : ℝ) (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, -(x j * factor q p j)
public def rowVal (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, x j * (p : ℝ)^(j.val+1)
lemma tilt_signed {D s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) (hs : |s| ≤ 1/2) :
    Tilt (rowBase (m := m) q p) (fun x => s * (q * (rowVal p x - D))) (exp 5) := by
  have h := Tilt.table fun j : Fin m => tilt_slot (factor_pos hp hq j) (signRate_le hs j)
  refine (Tilt.equiv (Equiv.refl _) h (fun _ => rfl) ?_).mono ?_
  · intro x
    rw [Equiv.refl_apply, mul_sub q, hD, rowVal, oddH, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold factor signRate
    field_simp
  · rw [← exp_sum, Finset.sum_add_distrib]
    exact exp_le_exp.mpr
      ((add_le_add (signRate_sum hs) (factor_sum hp hq small)).trans (by norm_num))
lemma tilt_row {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (rowBase (m := m) q p) (fun x => q/2 * |rowVal p x - D|) (2 * exp 5) := by
  refine Tilt.either
    (tilt_signed hp hq small hD (s := 1/2) (by norm_num))
    (tilt_signed hp hq small hD (s := -1/2) (by norm_num)) ?_
  intro x
  rcases abs_choice (rowVal p x - D) with h|h
  · left; rw [h]; ring
  · right; rw [h]; ring
public def tableEquiv : Exps I m ≃ (I → Fin m → ℕ) :=
  Finsupp.equivFunOnFinite.trans (Equiv.curry _ _ _)
lemma row_as_val (i : I) (e : Exps I m) : rowWt p i e = rowVal p (tableEquiv e i) := by
  classical
  rw [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [if_pos, nsmul_eq_mul]
    rfl
  · intro i' _ hi; simp [hi]
  · simp
lemma tilt_exps {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun e : Exps I m => -q * shiftEn p e) (fun e => q/2 * dev p D e)
      ((2 * exp 5)^Fintype.card I) := by
  have h := Tilt.table fun _ : I => tilt_row hp hq small hD
  rw [Finset.prod_const, Finset.card_univ] at h
  apply Tilt.equiv tableEquiv h
  · intro e
    rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowBase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show tableEquiv e i j = e (i, j) from rfl, nsmul_eq_mul, factor]
    ring
  · intro e
    simp only [dev, Finset.mul_sum, row_as_val]
public def natEnergy (p : ℕ) (e : Exps I m) : ℕ :=
  ∑ s, e s * ((2 * s.2.val + 1) * p^(s.2.val+1))
public lemma cast_natEnergy (p : ℕ) (e : Exps I m) : (natEnergy p e : ℝ) = shiftEn p e := by
  rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [natEnergy]
public def total (p : ℕ) (x : Exps I m × ℕ) : ℕ := natEnergy p x.1 + x.2
public def bound (I : Type) [Fintype I] : ℝ := (2 * exp 5)^Fintype.card I * 2
public lemma tilt_total {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun x : Exps I m × ℕ => -q * total p x)
      (fun x => q/2 * err p D (total p x) x.1) (bound I) := by
  have h := Tilt.pair (tilt_exps (I := I) hp hq small hD) (tilt_slack hq)
  apply Tilt.equiv (Equiv.refl _) h
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy]; ring
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy, err]; ring
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end

-- OAI.NumberTheory.Vojta.Geometry.JetCounting.SimplexConcentration
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)
lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring
variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}
public def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl
lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl
variable {a b c τ θ B : ℝ}
lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith
lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))
open Filter
lemma grows : Tendsto oddH atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show (0 : ℝ) < 1/2 by norm_num))
  intro n
  rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma exists_theta (ha : 0 ≤ a) (hac : a < c) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (a+c) * θ * B ≤ c - a := by
  have : 0 < a+c := by linarith
  have : 0 < c-a := by linarith
  refine ⟨min 1 ((c - a) / ((a+c)*B)), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm (a+c), mul_assoc, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _
public theorem concentration : Concentration := by
  intro I _ b τ a c _ hτ ha hac
  obtain ⟨θ, hθ, hθ', hcost⟩ :=
    exists_theta ha hac (show 0 < bound I + 1 by unfold bound; positivity)
  have hb : Tendsto (fun m => θ * oddH m / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (grows.const_mul_atTop hθ).atTop_mul_const (by positivity)
  apply eventually_atTop.mp
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_ge_atTop b),
    (hb.atTop_mul_const hτ).eventually (eventually_ge_atTop 1)] with m hm hm₁ hm₂
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (oddH m * m^2)
  refine ⟨T₀, fun T p hT hp => ?_⟩
  have hT' := hT₀.trans_le (Nat.cast_le.mpr hT)
  have : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT'
  have hD : 0 < T * (p : ℝ)^m := by positivity
  refine concentrated_of_rate ha (ha.trans_lt hac) hθ hθ' hcost hp (div_pos hm hD) hD
    ?_ (div_mul_cancel₀ _ hD.ne') hm₁ hm₂
  field_simp
  exact hT'.le
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Concentration
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
public lemma slots_ge (n k Q : ℕ) : 10 ^ 6 ≤ slots n k Q := by
  unfold slots
  apply le_trans (show 10^6 ≤ 3^20 from by norm_num)
  gcongr
  · norm_num
  · exact Nat.le_add_right _ _
variable {α : Type} [Fintype α] {m p k B Q : ℕ}
lemma exp_le_three : Real.exp 1 ≤ 3 :=
  Real.exp_one_lt_d9.le.trans (by norm_num)
lemma bound_le : bound α + 1 ≤ coarse (Fintype.card α) := by
  have h := Real.exp_nat_mul 1 5
  rw [mul_one, Nat.cast_ofNat] at h
  unfold bound coarse
  rw [h]
  push_cast
  gcongr
  calc
    _ ≤ 2 * (3 : ℝ)^5 := by gcongr; exact exp_le_three
    _ ≤ _ := by norm_num
lemma le_oddH (n : ℕ) : 1/2 * n ≤ oddH (3 ^ n) := by
  have h : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact exp_le_three
  calc
    _ ≤ 1/2 * Real.log ↑(3 ^ n : ℕ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      gcongr
      exact le_mul_of_one_le_right (by positivity) h
    _ ≤ 1/2 * harmonic (3 ^ n) := by
      gcongr
      simpa only [Nat.floor_natCast] using log_le_harmonic_floor ↑(3 ^ n : ℕ) (by positivity)
    _ ≤ _ := by
      unfold harmonic
      push_cast
      rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← one_div, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma oddH_le : oddH m ≤ m := by
  calc
    _ ≤ ∑ _ : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    _ = _ := by simp
lemma concentrate_aux (hp : 0 < p) (hk : 0 < k) {R : ℝ} (hR : 1 ≤ R)
    (hc : (2*Q+1) * (bound α + 1) ≤ R)
    (hm : (2 : ℝ) * k * R ≤ oddH m)
    (hB : (m : ℝ) ^ 3 * (p : ℝ) ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  have : 0 < R := zero_lt_one.trans_le hR
  have hH : 0 < oddH m := lt_of_lt_of_le (by positivity) hm
  have : (0 : ℝ) < m := hH.trans_le oddH_le
  have : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hD : 0 < k * (B : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine concentrated_of_rate (θ := 1/R) (by positivity) (by positivity) (by positivity)
    ((div_le_one (by positivity)).mpr hR) ?_ hp (div_pos hH hD) hD ?_
    (div_mul_cancel₀ _ hD.ne') (by positivity) ?_
  · field_simp
    linarith
  · field_simp
    calc
      _ ≤ (m : ℝ) * m^2 * (p : ℝ)^m := by gcongr; exact oddH_le
      _ = (m : ℝ)^3 * (p : ℝ)^m := by ring
      _ ≤ _ := hB.trans (le_mul_of_one_le_left (by positivity) hk1)
  · field_simp
    linarith
lemma concentrate (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    Concentrated α m p (k * (B : ℝ)) 0 (1 / k) Q (Q + 1) := by
  refine concentrate_aux hp hk (R := (2*(Q : ℝ)+1) * coarse (Fintype.card α)) ?_ ?_ ?_
    (by exact_mod_cast hB)
  · unfold coarse
    push_cast
    apply one_le_mul_of_one_le_of_one_le
    all_goals exact le_add_of_nonneg_left (by positivity)
  · exact mul_le_mul_of_nonneg_left bound_le (by positivity)
  · rw [hm, slots]
    refine le_trans ?_ (le_oddH _)
    push_cast
    linarith
public lemma grid (hp : 0 < p) (hk : 0 < k) (hm : m = slots (Fintype.card α) k Q)
    (hB : m ^ 3 * p ^ m ≤ B) :
    ∃ cut : ℝ, ∃ ok bad : Finset (Exps α m),
      Q * bad.card < ok.card ∧
      (∀ e, shiftEn p e ≤ cut ↔ e ∈ ok ∨ e ∈ bad) ∧
      ∀ e ∈ ok, ∀ i : α, |rowWt p i e - k * B| ≤ B := by
  classical
  obtain ⟨cut, g, hg, hc⟩ := concentrate hp hk hm hB
  let ok := good g p (k * (B : ℝ)) cut (1 / k)
  have sub : ok ⊆ g := Finset.filter_subset _ _
  refine ⟨cut, ok, g \ ok, ?_, ?_, ?_⟩
  · have : Q * g.card < (Q + 1) * ok.card := by
      simp only [zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
      rwa [← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rwa [← Finset.card_sdiff_add_card_eq_card sub, mul_add, add_mul, one_mul,
      add_comm (Q * ok.card), Nat.add_lt_add_iff_right] at this
  · intro e
    rw [← hg, ← Finset.mem_union, Finset.union_sdiff_of_subset sub]
  · intro e he i
    obtain ⟨heg, he⟩ := Finset.mem_filter.mp he
    rw [err, one_div, inv_mul_cancel_left₀ (by positivity : (k:ℝ) ≠ 0)] at he
    apply le_trans _ ((le_add_of_nonneg_right (sub_nonneg.mpr ((hg e).mp heg))).trans he)
    unfold dev
    apply Finset.single_le_sum (f := fun j => |rowWt p j e - k * B|) (fun _ _ => abs_nonneg _)
    exact Finset.mem_univ i
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Exponents
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Finsupp (weight)
variable {α : Type} [Fintype α] {p m B : ℕ}
public def above (e : Exps α (m+1)) : Exps α m :=
  Finsupp.equivFunOnFinite.symm (fun a => e (a.1,a.2.succ))
public def plug (x : Exps α m × (α → Fin B)) : Exps α (m+1) :=
  Finsupp.equivFunOnFinite.symm fun a =>
    Fin.cases (x.2 a.1).val (fun j => x.1 (a.1,j)) a.2
lemma above_plug (x : Exps α m × (α → Fin B)) : above (plug x) = x.1 := by
  ext ⟨i,j⟩
  simp [plug, above]
lemma base_plug (x : Exps α m × (α → Fin B)) (i : α) :
    plug x (i,0) = (x.2 i).val := by
  simp [plug]
lemma plug_inj : Function.Injective (plug (α:=α) (m:=m) (B:=B)) := by
  intro x y h
  refine Prod.ext ?_ (funext fun i => Fin.ext ?_)
  · rw [← above_plug, ← above_plug y, h]
  · rw [← base_plug, ← base_plug, h]
section
lemma box (s : Finset (Exps α m)) (B : ℕ) :
    ∃ t : Finset (Exps α (m+1)), t.card = s.card * B ^ Fintype.card α ∧
      ∀ e, e ∈ t ↔ above e ∈ s ∧ ∀ i, e (i,0) < B := by
  classical
  refine ⟨(s ×ˢ Finset.univ).image (plug (B:=B)), ?_, fun e => ?_⟩
  · rw [Finset.card_image_of_injective _ plug_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [above_plug]
    refine ⟨(Finset.mem_product.mp hx).1, fun i => ?_⟩
    rw [base_plug]
    exact (x.2 i).isLt
  · rintro ⟨he, hb⟩
    refine ⟨(above e, fun i => ⟨_, hb i⟩),
      Finset.mem_product.mpr ⟨he, Finset.mem_univ _⟩, ?_⟩
    ext ⟨i,j⟩
    cases j using Fin.cases <;> simp [plug, above]
public def en {s : ℕ} (p : ℕ) (a : α × Fin s) : ℝ :=
  ↑(2 * a.2.val - 1 : ℕ) * wt p a
lemma en_above (e : Exps α (m+1)) :
    weight (en p) e = shiftEn p (above e) := by
  have h (j : ℕ) : 2 * (j + 1) - 1 = 2*j+1 := by omega
  simp [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, en, wt, above, h]
lemma scaledWt_above (v : α → ℝ) (e : Exps α (m+1)) :
    weight (scaledWt p v) e =
      ∑ i, v i * (e (i,0) + rowWt p i (above e)) := by
  classical
  simp [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type,
    Fin.sum_univ_succ, scaledWt, wt, above]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm _ (v i), mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
lemma wt_above (e : Exps α (m+1)) :
    weight (wt p) e = ∑ i, (e (i,0) + rowWt p i (above e)) := by
  have : scaledWt (s:=m+1) p (fun _ : α => 1) = wt p := by
    funext a
    rw [scaledWt, one_mul]
  rw [← this, scaledWt_above]
  simp only [one_mul]
end
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.SimultaneousTests
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {α K : Type} [Fintype α] [Field K] {m p k B L : ℕ}
public def RegularRows (p : ℕ) (center tol : ℝ) (f : WP α (m+1) K) : Prop :=
  OnSupp (fun e => ∀ i, |rowWt p i (above e) - center| ≤ tol) f
public theorem count {ι : Type} [Fintype ι] {D D' : ℝ} (hp : 0 < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k (Fintype.card ι * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hD' : D' < L * B)
    (test : ι → WP α (m+1) K →ₐ[K] WP α (m+1) K)
    (hwt : ∀ i {f}, Deg (wt p) D f → Deg (wt p) D' (test i f))
    (hen : ∀ i {d f}, Deg (en p) d f → Deg (en p) d (test i f)) :
    ∃ f, f ≠ 0 ∧ Deg (wt p) D f ∧ ∀ i, RegularRows p (k * B) B (test i f) := by
  obtain ⟨cut, ok, bad, hc, hcut, hok⟩ := grid hp hk hm hB
  obtain ⟨U, hcu, hu⟩ := box ok B
  obtain ⟨V, hcv, hv⟩ := box bad (L * B)
  have hcard : Fintype.card (ι × V) < U.card := by
    rw [Fintype.card_prod, Fintype.card_coe, hcv, hcu, mul_pow,
      ← mul_assoc bad.card, ← mul_assoc, mul_comm bad.card, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hc (by positivity)
  let ℓ : ι × V → WP α (m+1) K →ₗ[K] K := fun (i, e) =>
    (lcoeff K e.val).comp (test i).toLinearMap
  obtain ⟨f, hf, hsupp, hkill⟩ := OAI.NumberTheory.ABC.Count.solve hcard ℓ
  have hfwt : Deg (wt p) D f := by
    intro e he
    obtain ⟨he', hb⟩ := (hu e).mp (hsupp he)
    rw [wt_above]
    calc
      _ ≤ ∑ _ : α, ((k:ℝ) + 2) * B := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : (e (i,0) : ℝ) < B := Nat.cast_lt.mpr (hb i)
        linarith only [h, (abs_le.mp (hok _ he' i)).2]
      _ ≤ D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        exact hD
  have hfen : Deg (en p) cut f := by
    intro e he
    rw [en_above, hcut]
    exact Or.inl ((hu e).mp (hsupp he)).1
  refine ⟨f, hf, hfwt, fun i e he => ?_⟩
  have he' : Finsupp.weight (en p) e ≤ cut := hen i hfen e he
  rw [en_above, hcut] at he'
  rcases he' with h|h
  · exact hok _ h
  · have hev : e ∈ V := by
      refine (hv e).mpr ⟨h, fun j => ?_⟩
      have h' := ((nsmul_le_weight (wt_nonneg p) e (j,0)).trans
        (hwt i hfwt e he)).trans_lt hD'
      rw [wt, Fin.val_zero, pow_zero, nsmul_eq_mul, mul_one] at h'
      exact_mod_cast h'
    exact (mem_support_iff.mp he (hkill (i,⟨e,hev⟩))).elim
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Divisibility
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s] {α σ R : Type} [CommRing R]
variable [DecidableEq α]
variable (p) in
public def share (i : α) (r : α → ℕ) : WP α s R →ₐ[R] WP α s R :=
  waeval (p := p) fun j => wx i ^ r j * (if j = i then 1 else wx j)
public def baseWt (i : α) (a : α × Fin s) : ℝ :=
  if a = (i, 0) then 1 else 0
variable {w : σ → ℝ} {i : α} {r : α → ℕ}
  {f : WP α s R} {d : ℝ}
lemma low_of_share (hf : Low (baseWt i) d (share p i r f)) (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R))
    (hi : x i = G ^ r i) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  let z := fun j => if j = i then G else Y j
  rw [show waeval x f = waeval z (share p i r f) by
    rw [share, algHom_waeval]
    refine waeval_congr (fun j => ?_) f
    rw [map_mul, map_pow, map_waeval_wx]
    by_cases hj : j = i
    · subst j; simpa [z] using hi
    · simpa [hj, z] using hY j]
  refine hf.waeval fun j a => ?_
  unfold baseWt
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa only [z, ↓reduceIte, W.base_apply] using hG
  · exact Low.any hw
public inductive Var (α : Type)
  | g
  | y (j : α)
  | δ (j : α)
open Var
public def pack {A : Type} (G : A) (Y Δ : α → A) : Var α → A
  | g => G
  | y j => Y j
  | δ j => Δ j
public def charge (p k : ℕ) : Var α × Fin s → ℝ
  | (g, a) => if a = 0 then 1 else 0
  | (y _, _) => 0
  | (δ _, a) => k * (p : ℝ) ^ a.val
variable {k : ℕ}
omit [Fact p.Prime] [DecidableEq α] in
lemma charge_nonneg (v : Var α × Fin s) : 0 ≤ charge p k v := by
  unfold charge; split
  · split <;> positivity
  · exact le_rfl
  · positivity
omit [DecidableEq α] in
lemma low_g :
    Low (charge p k) 1 (W.base (wx (p := p) (s := s) (R := R) (g (α := α)))) := by
  rw [base_wx]; exact Low.X (by simp [charge])
omit [DecidableEq α] in
lemma low_specialize {q : WP (Var α) s R} (hq : Low (charge p k) d q)
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (Y Δ : α → W p s (MvPolynomial σ R))
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (pack G Y Δ) q) := by
  refine hq.waeval ?_
  rintro (_ | j | j) a
  · change Low w (if a = 0 then 1 else 0) (G.slot a)
    split
    · subst a; exact hG
    · exact Low.any hw
  · exact Low.any hw
  · exact hΔ _ _
open OAI.NumberTheory.ABC.Vanishing
public def slide (p : ℕ) (i : α) (r : α → ℕ) : Var α × Fin s → ℕ
  | (y j, a) => if j = i ∧ a = 0 then r j - 1 else r j * p ^ a.val
  | _ => 0
variable [CharP R p]
lemma slide_root (hi : ¬ p ∣ r i) :
    let Y' : α → W p s (WP (Var α) s R) :=
      fun j => W.map (Shear.send (y i, 0) (slide p i r)) (wx (y j))
    ∃ v, Y' i = v ^ r i ∧ ∀ j, v ^ r j ∣ Y' j := by
  intro Y'
  let U : W p s (WP (Var α) s R) :=
    W.mk fun a => if a = 0 then 1 else X (y i, a)
  have hU : W.base U = 1 := by simp [W.base_apply, U]
  obtain ⟨u, hu⟩ := Stability.root hi U hU
  have hri : 0 < r i := Nat.pos_of_ne_zero (fun h => hi (h ▸ dvd_zero p))
  have hu' : IsUnit u := by
    have : IsUnit (u ^ r i) := by rw [hu, W.isUnit_iff, hU]; exact isUnit_one
    exact isUnit_of_dvd_unit (dvd_pow_self u hri.ne') this
  let x : W p s (WP (Var α) s R) := W.teich (X (y i, 0))
  have he : Y' i = (x * u) ^ r i := by
    rw [mul_pow, hu]
    refine W.ext fun a => ?_
    rw [show x ^ r i = W.teich ((X (y i, 0)) ^ r i) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    by_cases ha : a = 0
    · subst a; simp [Y', slide, U, ← pow_succ, Nat.sub_add_cancel hri]
    · simp [Y', slide, U, ha, pow_mul]
  refine ⟨_, he, fun j => ?_⟩
  by_cases hj : j = i
  · subst j; exact he.symm.dvd
  rw [mul_pow]
  have ey : Y' j = x ^ r j * wx (y j) := by
    refine W.ext fun a => ?_
    rw [show x ^ r j = W.teich ((X (y i, 0)) ^ r j) from (map_pow _ _ _).symm,
      W.slot_teich_mul]
    simp [Y', slide, hj, pow_mul]
  rw [ey]
  exact mul_dvd_mul_left _ ((hu'.pow _).dvd)
lemma low_free_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f)) :
    Low (charge p 0) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j)) f) := by
  apply Stability.low_of_shear (r := slide p i r) (b := (y i, 0)) (v := charge p 0)
  · intro z; rw [show charge p 0 (y i, (0 : Fin s)) = 0 from rfl, mul_zero, add_zero]
  obtain ⟨v, hv, hd⟩ := slide_root (s := s) (R := R) hi
  rw [algHom_waeval]
  simp only [map_mul, map_pow,
    Stability.map_wx_same (r := slide p i r) _ g (fun _ => rfl)]
  refine low_of_share hf charge_nonneg (wx g * v) ?_ _ ?_ ?_
  · rw [map_mul]
    exact low_g.mul_right charge_nonneg
  · rw [mul_pow, ← hv]
  · intro j
    rw [mul_pow]
    exact mul_dvd_mul_left _ (hd j)
lemma low_free (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hw : ∀ a, 0 ≤ w a)
    (G : W p s (MvPolynomial σ R)) (hG : Low w 1 (W.base G))
    (x : α → W p s (MvPolynomial σ R)) (hdiv : ∀ j, G ^ r j ∣ x j) :
    Low w d (waeval x f) := by
  choose Y hY using hdiv
  have h := low_specialize (low_free_formal hi hf) hw G Y 0 hG (fun _ => WLow.zero)
  rw [funext hY]
  simpa only [algHom_waeval, map_mul, map_pow, map_waeval_wx, pack] using h
public def shrink (p k : ℕ) : Var α × Fin s → ℕ
  | (δ _, a) => k * p ^ a.val
  | _ => 0
lemma low_translated_formal (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) :
    Low (charge p k) d
      (waeval (fun j => wx (p := p) (R := R) g ^ r j * wx (y j) + wx (δ j)) f) := by
  apply Stability.low_of_shear (r := shrink p k) (b := (g, 0)) (v := charge p 0)
  · rintro ⟨(_ | j | j), a⟩ <;> simp [shrink, charge]
  rw [algHom_waeval]
  refine low_free hi hf charge_nonneg _ low_g _ fun j => ?_
  rw [map_add, map_mul, map_pow, Stability.map_wx_same _ g (fun _ => rfl)]
  refine dvd_add (dvd_mul_right _ _) ?_
  let G := wx (p := p) (s := s) (R := R) (g (α := α))
  calc
    _ ∣ W.teich (W.base G) ^ k := Stability.dvd_teich_power _ (hk j)
    _ ∣ _ := by
      refine ⟨wx (δ j), W.ext fun a => ?_⟩
      rw [← map_pow, W.slot_teich_mul]
      simp [shrink, G, pow_mul]
public theorem stability (hi : ¬ p ∣ r i) (hf : Low (baseWt i) d (share p i r f))
    (hk : ∀ j, s + r j ≤ k + 1) (hw : ∀ a, 0 ≤ w a)
    {G : W p s (MvPolynomial σ R)} {Y Δ : α → W p s (MvPolynomial σ R)}
    (hG : Low w 1 (W.base G)) (hΔ : ∀ j, WLow w k (Δ j)) :
    Low w d (waeval (fun j => G ^ r j * Y j + Δ j) f) := by
  have h := low_specialize (low_translated_formal hi hf hk) hw G Y Δ hG hΔ
  simpa only [algHom_waeval, map_add, map_mul, map_pow, map_waeval_wx, pack] using h
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Geometry.WittDifferential
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R A : Type*} [CommRing R] [CommRing A] {σ : Type*}
omit [NeZero s] in
theorem witt_mem (S : Subring R) (x : W p s R) :
    x ∈ (W.map S.subtype).range ↔ ∀ j, x.slot j ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ j; exact (y.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨x.slot j, h j⟩, rfl⟩
section
variable [CharP R p]
private theorem slot_mul_starts {j : Fin s} (x y : W p s R) (hx : x.Starts j.val) :
    (x*y).slot j = W.base y ^ (p ^ j.val) * x.slot j := by
  have hy : W.Starts 1 (y - W.teich (W.base y)) := W.starts_one_iff.mpr (by simp)
  have hs := hx.mul hy
  rw [← W.slot_teich_mul,
    show x*y = W.teich (W.base y) * x + x*(y-W.teich (W.base y)) by ring,
    W.slot_add_of_starts _ _ (hs.mono (Nat.le_succ _)), hs _ (Nat.lt_succ_self _), add_zero]
private theorem symbol_aux [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x y : σ → W p s R) (h : ∀ i, (x i - y i).Starts j.val) (f : MvPolynomial σ A) :
    (eval₂Hom φ x f - eval₂Hom φ y f).Starts j.val ∧
      (eval₂Hom φ x f - eval₂Hom φ y f).slot j =
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) *
        (x i - y i).slot j := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [W.Starts.zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [W.slot_add_of_starts _ _ hg.1, hf.2, hg.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    have hxy : W.base (x k) = W.base (y k) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact h k 0 hj)
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      show eval₂Hom φ x f * x k - eval₂Hom φ y f * y k =
        (eval₂Hom φ x f - eval₂Hom φ y f) * y k + (x k-y k) * eval₂Hom φ x f by ring]
    refine ⟨(hf.1.mul_right _).add ((h k).mul_right _), ?_⟩
    rw [W.slot_add_of_starts _ _ ((h k).mul_right _), slot_mul_starts _ _ hf.1,
      slot_mul_starts _ _ (h k), hf.2, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← hxy]
      exact Finset.sum_congr rfl fun _ _ => by rw [← iterateFrobenius_def]; ring
    · rw [Finset.sum_eq_single k]
      · simp [iterateFrobenius_def]
      · intro i _ ne; simp [Ne.symm ne]
      · simp
public def cut (j : Fin s) (x : W p s R) : W p s R :=
  W.mk (fun k => if k.val < j.val then x.slot k else 0)
theorem symbol_cut [Fintype σ] (φ : A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x : σ → W p s R) (f : MvPolynomial σ A) :
    (eval₂Hom φ (fun i => cut j (x i)) f).slot j =
    (eval₂Hom φ x f).slot j -
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j := by
  have hsplit (i : σ) : x i - cut j (x i) =
      W.mk (fun k => if k.val < j.val then 0 else (x i).slot k) := by
    rw [sub_eq_iff_eq_add]
    refine W.ext fun k => ?_
    rw [W.slot_add_of_disjoint]
    · by_cases h : k < j <;> simp [cut, h]
    · intro l
      by_cases h : l < j <;> simp [cut, h]
  have hs := symbol_aux φ j hj x (fun i => cut j (x i)) (fun i => by
    rw [hsplit]
    exact fun k hk => if_pos hk) f
  rw [eq_sub_iff_add_eq]
  calc
    _ = (eval₂Hom φ (fun i => cut j (x i)) f).slot j +
        (eval₂Hom φ x f - eval₂Hom φ (fun i => cut j (x i)) f).slot j := by
      simp only [hs.2, hsplit, lt_self_iff_false, ↓reduceIte]
    _ = _ := by rw [← W.slot_add_of_starts _ _ hs.1, add_sub_cancel]
end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end

-- OAI.NumberTheory.Vojta.Geometry.WittTransition.Filtration
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt
public structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)
namespace EnergyFiltration
variable {R A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}
lemma sub {x y} (hx : F.has d x) (hy : F.has d y) : F.has d (x - y) :=
  sub_eq_add_neg x y ▸ F.add hx (F.neg hy)
lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx
lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h
lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)
lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)
lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd
public def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (f.coeff m)
  zero _ := by rw [MvPolynomial.coeff_zero]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [MvPolynomial.coeff_add]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)
lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m; simpa using h
  · exact F.zero
lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero
section
open AddMonoidAlgebra
private lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero
private def rees : Subring (AddMonoidAlgebra R ℝ) where
  carrier := {x | ∀ a, F.has a (x.coeff a)}
  zero_mem' := fun _ => F.zero
  one_mem' := (F.single_rees (d := 0) 1).mpr F.one
  add_mem' hx hy a := F.add (hx a) (hy a)
  neg_mem' hx a := F.neg (hx a)
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine F.sum fun b _ => ?_
    simpa using F.mul (hx b) (hy (-b+a))
variable {p s : ℕ} [Fact p.Prime]
private theorem witt_rees {x : W p s R} :
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map F.rees.subtype).range := by
  rw [WittDifferential.witt_mem]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm
end
public structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)
lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)
variable {p s : ℕ} [Fact p.Prime]
open AddMonoidAlgebra in
private theorem witt_allowance {x : W p s R} (a : Allowance) :
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map F.rees.subtype).range := by
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)
private theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i
variable [CharP R p]
public def witt (a : Allowance) : EnergyFiltration (W p s R) where
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero
end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Substitution
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian
variable {α R : Type} {s p E : ℕ} [Fact p.Prime] [CommRing R]
  {d : ℝ} {f : WP α s R}
section
variable [CharP R p]
public def degFil (w : α → ℝ) : EnergyFiltration (MvPolynomial α R) where
  has := Deg w
  zero := Deg.zero
  weaken := Deg.mono
  add := Deg.add
  neg := Deg.neg
  one := Deg.one le_rfl
  mul := Deg.mul
public def allowance : EnergyFiltration.Allowance where
  val j := ↑(2 * j - 1 : ℕ)
  nn := by norm_num
  mono := by intro i j h; rw [Nat.cast_le]; omega
  supadd := by intro i j; rw [← Nat.cast_add, Nat.cast_le]; omega
public def F : EnergyFiltration (W p s (WP α s R)) :=
  (degFil (en p)).witt allowance
lemma F_wx (i : α) : (F (R:=R) (p:=p) (s:=s)).has 0 (wx i) := by
  intro j
  rw [slot_wx, zero_add]
  exact Deg.X le_rfl
lemma F_waeval (hf : Deg (en p) d f)
    {x : α → W p s (WP α s R)} (hx : ∀ i, F.has 0 (x i)) :
    Deg (en p) d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  have h := hx i j
  rw [zero_add] at h
  exact h
public lemma en_pull [Fintype α] (m : Matrix α α (W p s R))
    (hf : Deg (en p) d f) : Deg (en p) d (pull m f) := by
  refine F_waeval hf fun i => F.sum fun j _ => ?_
  dsimp only
  rw [← zero_add (0 : ℝ), Matrix.map_apply]
  refine F.mul ?_ (F_wx j)
  intro h
  rw [W.slot_map, zero_add]
  exact Deg.C (mul_nonneg (allowance.nonneg _) (by positivity))
public lemma en_share [DecidableEq α] (i : α) (r : α → ℕ)
    (hf : Deg (en p) d f) : Deg (en p) d (share p i r f) := by
  refine F_waeval hf fun j => ?_
  rw [← zero_add (0 : ℝ)]
  apply F.mul
  · simpa only [mul_zero] using F.pow (F_wx (p:=p) (s:=s) (R:=R) i) (r j)
  · split
    · exact F.one
    · exact F_wx j
end
variable [DecidableEq α]
public lemma wt_share (i : α) {r : α → ℕ} (hr : ∀ j, r j ≤ E)
    (hf : Deg (wt p) d f) : Deg (wt p) ((E + 1)*d) (share p i r f) := by
  have h : Deg (scaledWt p (fun _ => E + 1)) ((E + 1)*d) f :=
    hf.scaled (by positivity)
  refine h.waeval_scaled fun j => WDeg.mul ((WDeg.wx.pow _).mono ?_) ?_
  · rw [mul_one]
    exact Nat.cast_le.mpr (hr j)
  · split
    · exact WDeg.one.mono zero_le_one
    · exact WDeg.wx
public lemma low_share (i : α) {r : α → ℕ}
    (hf : Low (scaledWt p (fun j => r j)) d f) :
    Low (scaledWt p (fun j => if j = i then 1 else 0)) d (share p i r f) := by
  let v : α → ℝ := fun j => if j = i then 1 else 0
  refine hf.waeval_scaled fun j => ?_
  rw [← add_zero ((r j : ℕ) : ℝ)]
  apply WLow.mul
  · have : (r j : ℝ) = r j * v i := by simp [v]
    rw [this]
    exact WLow.wx_scaled.pow _
  · split
    · exact WLow.one
    · rename_i hj
      have : v j = 0 := if_neg hj
      change WLow (scaledWt p v) 0 (wx (R:=R) (s:=s) (p:=p) j)
      rw [← this]
      exact WLow.wx_scaled
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.InitialPolynomial
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {α β K : Type} [Fintype α] [Field K] {m p E : ℕ}
  {c tol : ℝ} {f : WP α (m+1) K}
lemma regular_low (hf : RegularRows p c tol f) (r : α → ℕ) :
    Low (scaledWt p (fun j => r j)) (↑(∑ j, r j) * (c - tol)) f := by
  intro e he
  rw [scaledWt_above, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith only [(abs_le.mp (hf e he j)).1, (Nat.cast_nonneg (e (j,0)) : (0:ℝ) ≤ _)]
variable [DecidableEq α] [Fact p.Prime]
lemma regular_share (hf : RegularRows p c tol f)
    {i : α} {r : α → ℕ} (h : RegularRows p c tol (share p i r f)) :
    Low (baseWt i) (↑(∑ j, r j) * (c - tol) - (c + tol)) (share p i r f) := by
  intro e he
  have h' := low_share i (regular_low hf r) e he
  simp only [scaledWt_above, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h'
  simp [baseWt, Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [Nat.cast_sum] at h'
  linarith only [h', (abs_le.mp (h e he i)).2]
public def Margin (n s E ρ D c tol : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ((t - 1) / n - t / E + (E + s) * ρ) * D ≤ t * (c - tol) - (c + tol)
variable (M : β → (Matrix α α (W p (m+1) K))ˣ)
  {ρ D : ℝ}
lemma target_regular [CharP K p] (hp : E < p)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D c tol) (hc : 0 ≤ c + tol)
    (hw : Deg (wt p) D f)
    (hf : ∀ b, RegularRows p c tol (pull (M b).val f))
    (hs : ∀ b i (r : α → ℕ), (∀ j, r j ≤ E) →
      RegularRows p c tol (share p i r (pull (M b).val f))) :
    IsTarget E M ρ D f := by
  refine ⟨hw, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ
  refine Low.mono ?_ (margin _ (Nat.cast_nonneg _))
  by_cases h : ∀ i, r i = 0
  · refine (Low.any hw).mono ?_
    simp [h]
    linarith only [hc]
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hi' : ¬ p ∣ r i := fun hd =>
    hp.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd).trans (hr i))
  refine stability (k:=E+(m+1)) hi' (regular_share (hf b) (hs b i r hr)) ?_ hw hG ?_
  · intro j; have := hr j; omega
  · rw [Nat.cast_add]
    exact hΔ
public def test : β × Option (α × (α → Fin (E+1))) →
    WP α (m+1) K →ₐ[K] WP α (m+1) K
  | (b, none) => pull (M b).val
  | (b, some (i,r)) => (share p i (fun j => r j)).comp (pull (M b).val)
public theorem initial [Fintype β] [CharP K p] {k B L : ℕ} (hp : E < p) (hk : 0 < k)
    (hm : m = slots (Fintype.card α) k
      (tests (Fintype.card α) (Fintype.card β) E * L ^ Fintype.card α))
    (hB0 : 0 < B) (hB : m ^ 3 * p ^ m ≤ B)
    (hD : (Fintype.card α : ℝ) * (k + 2) * B ≤ D) (hL : (E + 1)*D < L * B)
    (margin : Margin (Fintype.card α) ↑(m+1) E ρ D (k * B) B) :
    ∃ f, f ≠ 0 ∧ IsTarget E M ρ D f := by
  refine Exists.elim (count (Nat.zero_le E |>.trans_lt hp) hk ?_ hB0 hB hD hL
    (test (E:=E) M) ?_ ?_) ?_
  · rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin]
    exact hm
  · rintro ⟨b, _|⟨i,r⟩⟩ f h
    · apply (deg_pull (M b).val h).mono
      exact le_mul_of_one_le_left (le_trans (by positivity) hD) (by simp)
    · rw [test, AlgHom.comp_apply]
      exact wt_share i (fun j => Nat.le_of_lt_succ (r j).isLt) (deg_pull (M b).val h)
  · rintro ⟨b, _|⟨i,r⟩⟩ d f h
    · exact en_pull (M b).val h
    · rw [test, AlgHom.comp_apply]
      exact en_share i (fun j => r j) (en_pull (M b).val h)
  · rintro f ⟨hf, hfwt, ht⟩
    refine ⟨f, hf, target_regular M hp margin (by positivity) hfwt
      (fun b => ht (b, none)) (fun b i r hr => ?_)⟩
    simpa only [test, AlgHom.comp_apply] using
      ht (b, some (i, fun j => ⟨r j, Nat.lt_succ_of_le (hr j)⟩))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.Extraction
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Vanishing
variable {p s : ℕ} [Fact p.Prime] {α β R : Type} [Fintype α] [CommRing R]
variable {f : WP α s R}
lemma pull_extract {σ : Type} (c : Matrix α α (W p s R)) (u : W p s (MvPolynomial σ R))
    {δ η : α → W p s (MvPolynomial σ R)} (h : (c.map (W.map C)).mulVec η = δ)
    (m : σ →₀ ℕ) (f : WP α s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull, waeval_extract_poly]
  rw [extract, waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    W.algHom_map_C, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]
variable [DecidableEq α] [NeZero s]
  {E : ℕ} {M : β → (Matrix α α (W p s R))ˣ} {ρ D : ℝ}
lemma extract_target (hf : IsTarget E M (2 * ρ) D f)
    (u : W p s (WP α s R))
    {m : α × Fin s →₀ ℕ} (hm : Finsupp.weight (wt p) m ≤ ρ * D) :
    IsTarget E M ρ D (extract u wx m f) := by
  refine ⟨deg_extract hf.deg u wx m, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t
  let η : α → W p s (WP α s R) :=
    ((M b)⁻¹.val.map (W.map C)).mulVec wx
  have hη : ((M b).val.map (W.map C)).mulVec η = wx := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  let v : α × Fin s → ℝ := (E + (s : ℝ)) • wt p
  have ηlow (i) : WLow v (E + s) (η i) := by
    rw [← zero_add (E + (s : ℝ))]
    refine WLow.sum fun j _ => WLow.map_C.mul ?_
    exact fun _ => Low.X le_rfl
  have nn : ∀ i, 0 ≤ Sum.elim v w i := by
    rintro (i | i)
    · exact mul_nonneg (by positivity : 0 ≤ E + (s : ℝ)) (wt_nonneg p i)
    · exact hw i
  let L := W.map (p := p) (s := s) (rename (R := R) (Sum.inl (α := α × Fin s) (β := σ)))
  let N := W.map (p := p) (s := s) (rename (R := R) (Sum.inr (α := α × Fin s) (β := σ)))
  have hNG : Low (Sum.elim v w) 1 (W.base (N G)) :=
    hG.rename fun _ => le_rfl
  have hpert (i) :
      WLow (Sum.elim v w) (E + s) (L u * N (Δ i) + L (η i)) := by
    refine WLow.add ?_ (fun j => (ηlow i j).rename fun _ => le_rfl)
    rw [← zero_add (E + (s : ℝ))]
    exact (WLow.any nn).mul (fun j => (hΔ i j).rename fun _ => le_rfl)
  have hstep := hf.order b r hr nn (N G) (fun i => L u * N (Y i)) _ hNG hpert
  rw [pull_extract _ u hη, waeval_extract_poly,
    show (fun i => L u * N (G ^ r i * Y i + Δ i) + L (η i)) =
      (fun i => N G ^ r i * (L u * N (Y i)) + (L u * N (Δ i) + L (η i))) by
        funext i; rw [map_add, map_mul, map_pow, mul_add, add_assoc, mul_left_comm]]
  refine (hstep.coeffL m).mono ?_
  rw [weight_smul]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ E + (s : ℝ))]
public lemma IsTarget.extract (hf : IsTarget E M (2 * ρ) D f)
    {x : α → W p s R} (u : W p s R)
    (hx : ¬ Low (wt p) (ρ * D) (shift (fun i => u * x i) f)) :
    ∃ g, IsTarget E M ρ D g ∧ waeval x g ≠ 0 := by
  unfold Low OnSupp at hx
  push Not at hx
  obtain ⟨m, hm, hwt⟩ := hx
  refine ⟨_, extract_target hf (W.map C u) hwt.le, ?_⟩
  simpa only [waeval_extract, shift, map_mul] using mem_support_iff.mp hm
public lemma IsTarget.pow (hf : IsTarget E M ρ D f) (k : ℕ) :
    IsTarget E M ρ (k * D) (f ^ k) := by
  refine ⟨hf.deg.pow _, ?_⟩
  intro b r hr σ w hw G Y Δ hG hΔ t
  rw [map_pow, map_pow, mul_left_comm]
  exact (hf.order b r hr hw G Y Δ hG hΔ).pow _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.ExceptionalPolynomial
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
lemma homogeneous_avoid {α K : Type} [Nonempty α] [Field K]
    {q : MvPolynomial α K} (hne : q ≠ 0) {d : ℕ}
    (hd : q.totalDegree ≤ d) (hcard : d < Cardinal.mk K) :
    ∃ g : MvPolynomial α K, g ≠ 0 ∧ g.IsHomogeneous d ∧
      ∀ x : α → K, eval x g ≠ 0 → ∃ c : K, eval (c • x) q ≠ 0 := by
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_homogeneousComponent q).trans_ne hne)
  have hid : i ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hd
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨homogeneousComponent i q * X a ^ (d - i),
    mul_ne_zero hn (pow_ne_zero _ (X_ne_zero _)), ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le hid] using
      (homogeneousComponent_isHomogeneous i q).mul (isHomogeneous_X_pow a (d - i))
  intro x hx
  let p := ∑ n ∈ Finset.range (q.totalDegree + 1),
    Polynomial.monomial n (eval x (homogeneousComponent n q))
  have hp : p.coeff i ≠ 0 := by
    rw [map_mul] at hx
    simpa only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finset.sum_ite_eq', if_pos hi] using left_ne_zero_of_mul hx
  have hpd : p.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (Polynomial.natDegree_monomial_le _).trans
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hd)
  obtain ⟨c, hc⟩ := p.exists_eval_ne_zero_of_natDegree_lt_card
    (fun h => hp (by rw [h, Polynomial.coeff_zero]))
    ((Nat.cast_le.mpr hpd).trans_lt hcard)
  refine ⟨c, ne_of_eq_of_ne ?_ hc⟩
  conv_lhs => rw [← sum_homogeneousComponent q, map_sum]
  unfold p
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_monomial,
    OAI.NumberTheory.ABC.Curve.eval_smul (homogeneousComponent_isHomogeneous j q), mul_comm]
open OAI.NumberTheory.ABC.Zero
public lemma IsTarget.project {α β : Type} [Nonempty α] [Fintype α] [DecidableEq α]
    {E T₀ p s : ℕ} [Fact p.Prime] [NeZero s]
    {M : β → (Matrix α α (W p s (ZMod p)))ˣ}
    (hT : 0 < T₀) (hp : (rise (Fintype.card α))^[s - 1] T₀ < p)
    {f : WP α s (ZMod p)} (hn : f ≠ 0)
    (hf : IsTarget E M (2 * (1 / T₀)) (T₀ * (p : ℝ) ^ (s - 1)) f) :
    ∃ g : MvPolynomial α (ZMod p), g ≠ 0 ∧
      g.IsHomogeneous ((rise (Fintype.card α))^[s - 1] T₀) ∧
      Avoids E T₀ M (1 / T₀) g := by
  let S := {z | Low (wt p) ((p : ℝ) ^ (s - 1)) (shift (p := p) z f)}
  obtain ⟨q, hq, hd, hz⟩ := OAI.NumberTheory.ABC.Zero.project (S := S) (s - 1) T₀
    (Nat.sub_lt (NeZero.pos s) zero_lt_one) hp ⟨hn, hf.deg, fun _ h => h⟩
  obtain ⟨g, hg, hgd, hv⟩ := homogeneous_avoid hq hd
    (by rw [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt]; exact hp)
  refine ⟨g, hg, hgd, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hv _ hx
  have hm : (fun i => W.teich c * x i) ∉ S := fun h => hc (by
    have eq : c • (W.base ∘ x) = fun i => (W.teich c * x i).slot 0 := by
      funext i; rw [← W.base_apply, map_mul]
      simp [W.base_apply]
    rw [eq]; exact hz _ h)
  obtain ⟨f', htarget, hne⟩ := hf.extract (x := x) (W.teich c) (by
    rw [one_div, inv_mul_cancel_left₀ (by positivity)]; exact hm)
  rintro _ ⟨k, rfl⟩
  rw [Nat.cast_mul, mul_comm (T₀ : ℝ), mul_assoc]
  exact ⟨f' ^ k, htarget.pow _, by rw [map_pow]; exact pow_ne_zero _ hne⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.WittPolynomial
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero Filter
lemma unit_ge {n : ℕ} (hn : 0 < n) (E m : ℕ) :
    10*E ≤ unitScale n E m := by
  unfold unitScale buffer
  exact ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ hn)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
lemma margin {n E A s P : ℝ} (hn : 1 ≤ n) (he : 0 < E)
    (ha : 0 < A) (hp : 0 < P) (hw : 2*(E+s) ≤ A) :
    let T := n * (10*E + 2) * A
    Margin n s E (2*(1/T)) (T*P) (10*E*(A*P)) (A*P) := by
  intro T t ht
  have : 0 < n := zero_lt_one.trans_le hn
  have h : 3 ≤ n * (10*E + 2) / E :=
    (le_div_iff₀ he).mpr (le_trans (by linarith : 3*E ≤ 10*E + 2)
      (le_mul_of_one_le_left (by positivity) hn))
  calc
    _ = (t-1)*(10*E + 2)*A*P - (n * (10*E + 2) / E)*t*A*P + 2*(E+s)*P := by
      dsimp only [T]; field_simp
    _ ≤ (t-1)*(10*E + 2)*A*P - 3*t*A*P + A*P := by gcongr
    _ = _ := by ring
lemma start {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β]
    {E m p : ℕ} [Fact p.Prime] (he : 0 < E) (hp : E < p)
    (hm : m = number (Fintype.card α) (Fintype.card β) E)
    (M : β → (Matrix α α (W p (m+1) (ZMod p)))ˣ) :
    let T := unitScale (Fintype.card α) E m
    ∃ f, f ≠ 0 ∧ IsTarget E M (2*(1/T)) (T * (p:ℝ)^m) f := by
  have : 0 < p := he.trans hp
  have : 0 < buffer E m := by unfold buffer; positivity
  dsimp only
  refine initial (k:=10*E) (L:=dilation (Fintype.card α) E)
    (B:=buffer E m * p ^ m) M hp (by positivity) hm (by positivity) ?_ ?_ ?_ ?_
  · exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · unfold unitScale
    push_cast
    exact (mul_assoc ..).ge
  · unfold dilation unitScale
    push_cast
    conv_rhs => rw [add_mul, one_mul]
    refine lt_of_eq_of_lt ?_ (lt_add_of_pos_right _ (by positivity))
    ring
  · unfold unitScale
    push_cast
    apply margin (by exact_mod_cast (Fintype.card_pos (α:=α))) (by positivity)
      (by positivity) (by positivity)
    unfold buffer
    push_cast
    exact le_add_of_nonneg_right (by positivity)
public theorem wittPolynomialBound : WittPolynomialBound exceptionalDegree := by
  intro α β _ _ _ _
  let n := Fintype.card α
  let b := Fintype.card β
  have hn : 0 < n := Fintype.card_pos
  refine ⟨(primrec_exceptionalDegree (.const n) (.const b) .id).to_comp, fun E he => ?_⟩
  have he' : 0 < E := (Nat.mul_pos (by decide) hn).trans_le he
  let m := number n b E
  let T := unitScale n E m
  have hm : 10^6 ≤ m := slots_ge _ _ _
  have hu := unit_ge hn E m
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hu
  refine ⟨m+1, T, 1/T, Nat.le_succ_of_le hm, hT, by positivity,
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu), ?_⟩
  intro _
  filter_upwards [eventually_gt_atTop E, eventually_gt_atTop (exceptionalDegree n b E)] with p hp hp'
  intro _ M
  obtain ⟨f, hn, hf⟩ := start he' hp rfl M
  unfold exceptionalDegree at hp' ⊢
  exact IsTarget.project hT hp' hn hf
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Matching
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open NumberField OAI.NumberTheory.Transcendence.Arith Gauge
variable {α β γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {idx : β → α → γ} {τ σ : Type} [Fintype τ]
public structure Splits (E : ℕ) (r : τ → γ → ℕ) (a : γ → K)
    (v : Place K) (D : τ → ℝ) : Prop where
  nonneg (e) : 0 ≤ D e
  budget : ∑ e, D e ≤ localRad a v + (∑ j, lam a v j) / E
  split (j) : ∑ e, r e j * D e = lam a v j
public def pad (E k : ℕ) (H i : ℝ) : ℝ :=
  (1 + i / E) * (H / k)
public structure Matches {E k : ℕ} (F : ProbePlan idx τ σ E k)
    (a : γ → K) (H : ℝ) (z : σ → 𝓞 K) : Prop where
  small : ∀ i (v : InfinitePlace K), v (z i : K) ≤ Real.exp (pad E k H 3)
  factors : ∀ v : Place K, ∃ D, Splits E F.mult a v D ∧ ∀ e,
    v.abv (MvPolynomial.aeval z (F.g e)).val ≤
      Real.exp (arch v (F.len e * pad E k H 2) - D e)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.LocalLosses
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
open OAI.NumberTheory.Transcendence.Arith
public abbrev Remainder (γ : Type) (E : ℕ) := {r : γ → Fin E // ∃ j, 0 < (r j).val}
public abbrev Pattern (γ : Type) (E : ℕ) := γ ⊕ Remainder γ E
variable {γ : Type} [DecidableEq γ] {E : ℕ}
public def weights (e : Pattern γ E) (j : γ) : ℕ := match e with
  | .inl i => if i = j then E else 0
  | .inr r => (r.val j).val
lemma weights_le (e : Pattern γ E) (j) : weights e j ≤ E := by
  cases e with
  | inl i => simp only [weights]; split <;> simp
  | inr r => exact (r.val j).isLt.le
lemma weights_pos (hE : 0 < E) (e : Pattern γ E) : ∃ j, 0 < weights e j := by
  cases e with
  | inl i => exact ⟨i, by simpa [weights]⟩
  | inr r => exact r.property
variable [Fintype γ] {K : Type} [Field K] [NumberField K] {a : γ → K}
omit [DecidableEq γ] in
private lemma exists_steps (v : FinPlace K) (ha : ∀ j, a j ≠ 0) (j : γ) :
    ∃ n : ℕ, lam a (.fin v) j = n * Real.log v.step := by
  let : Nonempty γ := ⟨j⟩
  obtain ⟨i, hi⟩ := (Place.fin v).exists_eq_abvMax (Set.finite_range a)
  have h := lam_nonneg ha (.fin v) j
  rw [lam, ← hi, Place.abv_fin, v.abv_eq_step (ha i), v.abv_eq_step (ha j),
    Real.log_zpow, Real.log_zpow, ← sub_mul, ← Int.cast_sub] at h ⊢
  generalize (_ - _ : ℤ) = z at *
  have hz : (0 : ℝ) ≤ z :=
    nonneg_of_mul_nonneg_left h (Real.log_pos v.one_lt_step)
  refine ⟨z.toNat, ?_⟩
  congr 1
  exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hz : 0 ≤ z)).symm
private lemma place_remainder (s : γ → Fin E) :
    ∃ c : Remainder γ E → ℕ, ∑ r, c r ≤ 1 ∧
      ∀ j, ∑ r, (r.val j).val * c r = (s j).val := by
  by_cases h : ∃ j, 0 < (s j).val
  · exact ⟨fun r => if r = ⟨s, h⟩ then 1 else 0, by simp, by simp [mul_ite]⟩
  · push Not at h
    exact ⟨0, by simp, fun j => by simp [(h j).antisymm (Nat.zero_le _)]⟩
private lemma split_mult (n : γ → ℕ) (hE : 0 < E) :
    ∃ m : Pattern γ E → ℕ, (∀ j, ∑ e, weights e j * m e = n j) ∧
      (∑ e, m e) * E ≤ (∑ j, n j) + E := by
  obtain ⟨c, hc, hc'⟩ := place_remainder fun j => (⟨n j % E, Nat.mod_lt _ hE⟩ : Fin E)
  refine ⟨Sum.elim (fun j => n j / E) c, fun j => ?_, ?_⟩
  · simpa [Fintype.sum_sum_type, weights, ite_mul, hc'] using Nat.div_add_mod (n j) E
  · rw [Fintype.sum_sum_type, add_mul, Finset.sum_mul]
    exact add_le_add (Finset.sum_le_sum fun j _ => Nat.div_mul_le_self _ _)
      (mul_le_of_le_one_left (Nat.zero_le E) hc)
lemma allocate (ha : ∀ j, a j ≠ 0) (hE : 0 < E) (v : Place K) :
    ∃ D : Pattern γ E → ℝ, Splits E weights a v D ∧
      (¬ v.IsInf → ∀ e, ∃ x : K, v.abv x = Real.exp (-D e)) := by
  have hE' : 0 < (E : ℝ) := by positivity
  cases v with
  | inf v =>
    refine ⟨Sum.elim (fun j => lam a (.inf v) j / E) (fun _ => 0),
      ⟨?_, ?_, ?_⟩, fun h => (h rfl).elim⟩
    · rintro (j|r)
      · exact div_nonneg (lam_nonneg ha _ _) hE'.le
      · exact le_rfl
    · simp [Fintype.sum_sum_type, localRad_inf, Finset.sum_div]
    · simp [Fintype.sum_sum_type, weights, ite_mul, mul_div_cancel₀ _ hE'.ne']
  | fin v =>
    by_cases h : ∀ i j, (Place.fin v).abv (a i) = (Place.fin v).abv (a j)
    · have h' (j) : lam a (.fin v) j = 0 := by
        let : Nonempty γ := ⟨j⟩
        obtain ⟨i, hi⟩ := (Place.fin v).exists_eq_abvMax (Set.finite_range a)
        rw [lam, ← hi, h i j, sub_self]
      exact ⟨0, ⟨by simp, by simp [h', localRad_eq_zero h], by simp [h']⟩,
        fun _ _ => ⟨1, by simp⟩⟩
    choose n hn using exists_steps v ha
    obtain ⟨m, hm, hbudget⟩ := split_mult n hE
    have hstep := Real.log_pos v.one_lt_step
    refine ⟨fun e => m e * Real.log v.step, ⟨fun e => by positivity, ?_, ?_⟩, ?_⟩
    · have hrad : localRad a (.fin v) = Real.log v.step :=
        (localRad_eq_step h).trans (OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.step_eq_log v)
      have hbudget' : (∑ e, (m e : ℝ)) * E ≤ (∑ j, (n j : ℝ)) + E := by
        exact_mod_cast hbudget
      simp_rw [hrad, hn, ← Finset.sum_mul, ← sub_le_iff_le_add', le_div_iff₀ hE']
      linear_combination Real.log v.step * hbudget'
    · intro j
      rw [hn, ← hm, Nat.cast_sum, Finset.sum_mul]
      simp [mul_assoc]
    · intro _ e
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log v.step_pos,
        ← zpow_natCast, ← zpow_neg]
      exact v.exists_abv_eq_step_zpow _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end

-- OAI.NumberTheory.ABC.LogRootDiscriminant
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
open NumberField Real
public def logRootDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K
variable (K : Type*) [Field K] [NumberField K]
lemma logRootDiscriminant_nonneg : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  refine div_nonneg (log_nonneg ?_) (by positivity)
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)
end OAI.NumberTheory.ABC
end

-- OAI.NumberTheory.ABC.HeightNormalization
section
section
namespace OAI.NumberTheory.ABC
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
variable {K ι : Type*} [Field K] [NumberField K]
lemma logRootDiscriminant_eq_abs (K : Type*) [Field K] [NumberField K] :
    logRootDiscriminant K = |log (discr K)| / Module.finrank ℚ K := by
  rw [← abs_of_nonneg (logRootDiscriminant_nonneg K), logRootDiscriminant, abs_div, log_abs, Nat.abs_cast]
theorem exists_box {R : Place K → ℝ} {μ} (h : HasMean R μ)
    (hex : ∀ v : FinPlace K, ∃ x, v.abv x = exp (R (.fin v))) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v + arch v (logRootDiscriminant K + 2 - μ)) := by
  have h' := h.add (hasMean_arch (logRootDiscriminant K + 2 - μ))
  apply exists_small_scalar h'.light
  · intro v hv
    rw [arch_eq_zero hv, add_zero]
    cases v with
    | inf => exact (hv rfl).elim
    | fin v => exact hex v
  · rw [h'.eq, ← logRootDiscriminant_eq_abs]
    linarith
theorem exists_normalization [Finite ι] (x : ι → K) :
    ∃ c : K, c ≠ 0 ∧ ∀ (v : Place K) (i : ι),
      v.abv (c * x i) ≤ exp (arch v (projectiveHeight x + logRootDiscriminant K + 2)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by simp [exp_nonneg]⟩
  have hf := Set.finite_range x
  have : Nonempty ι := (Function.ne_iff.mp hx).nonempty
  have hex (v : Place K) : ∃ y, v.abv y = exp (-log (v.abvMax x)) := by
    obtain ⟨i, hi⟩ := v.exists_eq_abvMax hf
    exact ⟨_, by rw [exp_neg, exp_log (v.abvMax_pos hf hx), ← hi, ← map_inv₀]⟩
  obtain ⟨c, hc, h⟩ := exists_box (hasMean_projectiveHeight hf).neg (fun v => hex (.fin v))
  refine ⟨c, hc, fun v i => ?_⟩
  rw [map_mul]
  refine (mul_le_mul (h v) ((v.le_abvMax hf i).trans (le_exp_log _))
    (v.abv.nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, neg_add_cancel_comm, sub_neg_eq_add, add_comm _ (projectiveHeight x),
    ← add_assoc]
end OAI.NumberTheory.ABC
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Factorization
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
open NumberField Real OAI.NumberTheory.Transcendence.Arith Gauge
open Fintype (card)
variable {γ K : Type} [Fintype γ] [Field K] [NumberField K]
    {E : ℕ} {a : γ → K}
public abbrev Factors (γ : Type) (E : ℕ) := Pattern γ E ⊕ γ
section
variable [DecidableEq γ]
public def powers : Factors γ E → γ → ℕ :=
  Sum.elim weights (fun i j => if i = j then 1 else 0)
omit [Fintype γ] in
lemma powers_le (hE : 0 < E) (e : Factors γ E) (j) : powers e j ≤ E := by
  cases e with
  | inl e => exact weights_le ..
  | inr i => simp only [powers, Sum.elim_inr]; split <;> omega
omit [Fintype γ] in
lemma powers_pos (hE : 0 < E) (e : Factors γ E) : ∃ j, 0 < powers e j := by
  cases e with
  | inl e => exact weights_pos hE e
  | inr i => exact ⟨i, by simp [powers]⟩
end
public structure Factored {τ : Type} [Fintype τ] (E : ℕ) (C : ℝ) (a : γ → K)
    (r : τ → γ → ℕ) where
  g : τ → K
  exact : ∃ c : K, c ≠ 0 ∧ ∀ j, ∏ e, g e ^ r e j = c * a j
  m : τ → ℝ
  nonneg (e) : 0 ≤ m e
  budget (j) : ∑ e, r e j * m e = projectiveHeight a
  factors (v : Place K) : ∃ D, Splits E r a v D ∧ ∀ e,
    v.abv (g e) ≤ exp (arch v (m e + C * fieldLoss K) - D e)
section
variable {τ : Type} [Fintype τ] {r : τ → γ → ℕ}
lemma Factored.integral {C : ℝ} (A : Factored E C a r) (e : τ) :
    IsIntegral ℤ (A.g e) := by
  rw [FinPlace.isIntegral_iff]
  intro v
  obtain ⟨_, hD, h⟩ := A.factors (.fin v)
  refine (h e).trans ?_
  rw [arch_eq_zero (Place.not_isInf_fin _), exp_le_one_iff, sub_nonpos]
  exact hD.nonneg e
private lemma delta_le : OAI.NumberTheory.ABC.logRootDiscriminant K + 2 ≤ fieldLoss K := by
  rw [fieldLoss, ← OAI.NumberTheory.ABC.logRootDiscriminant_eq_abs]
  linarith [spanLoss_nonneg K]
variable {m : τ → ℝ} {D : Place K → τ → ℝ}
private lemma losses_light (hs : ∀ v, Splits E r a v (D v))
    (e : τ) (he : ∃ j, 0 < r e j) : Light (D · e) := by
  obtain ⟨j, hj⟩ := he
  refine light_squeeze light_zero (hasMean_lam a j).light (fun v => (hs v).nonneg e)
    (fun v => ?_)
  rw [← (hs v).split j]
  refine (le_mul_of_one_le_left ((hs v).nonneg e) (Nat.one_le_cast.mpr hj)).trans ?_
  exact Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg (r i j)) ((hs v).nonneg i))
    (Finset.mem_univ e)
private lemma budget_eq (hs : ∀ v, Splits E r a v (D v))
    (avg : ∀ e, HasMean (D · e) (m e)) (j) :
    ∑ e, r e j * m e = projectiveHeight a := by
  rw [← (hasMean_sum (s := Finset.univ) fun e _ => (avg e).const_mul (r e j)).eq,
    funext fun v => (hs v).split j]
  exact (hasMean_lam a j).eq
private lemma correction_height [Nonempty γ] (ha : ∀ j, a j ≠ 0)
    (hs : ∀ v, Splits E r a v (D v)) (hr : ∀ e j, r e j ≤ E)
    (avg : ∀ e, HasMean (D · e) (m e))
    {g : τ → K} (hne : ∀ e, g e ≠ 0)
    (hg : ∀ e (v : Place K), v.abv (g e) ≤ exp (arch v (m e + fieldLoss K) - D v e)) :
    projectiveHeight (fun j => a j / ∏ e, g e ^ r e j) ≤ E * (card τ * fieldLoss K) := by
  let err (e : τ) (v : Place K) :=
    arch v (m e + fieldLoss K) - D v e - log (v.abv (g e))
  have mean_err (e) : HasMean (err e) (fieldLoss K) := by
    simpa only [abv_place, add_sub_cancel_left, sub_zero] using
      ((hasMean_arch (m e + fieldLoss K)).sub (avg e)).sub (hasMean_log (g e))
  have hm := ((OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range a)).sub
    (hasMean_arch (projectiveHeight a))).add
    ((hasMean_sum (s := Finset.univ) fun e _ => mean_err e).const_mul E)
  rw [sub_self, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hm
  apply (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range _)).le hm
  intro v
  obtain ⟨j, hj⟩ := v.exists_eq_abvMax (Set.finite_range (fun j => a j / ∏ e, g e ^ r e j))
  have nz (e) : v.abv (g e ^ r e j) ≠ 0 :=
    (v.abv.pos (pow_ne_zero _ (hne e))).ne'
  rw [← hj, map_div₀, map_prod, log_div (v.abv.pos (ha j)).ne'
    (Finset.prod_ne_zero_iff.mpr fun e _ => nz e), log_prod (fun e _ => nz e)]
  simp_rw [map_pow, log_pow]
  have key :
      ∑ e, r e j * (arch v (m e) - D v e - log (v.abv (g e))) ≤
        E * ∑ e, err e v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have he : 0 ≤ err e v :=
      sub_nonneg.mpr ((log_le_iff_le_exp (v.abv.pos (hne e))).mpr (hg e v))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr e j)) he)
    unfold err
    gcongr
    apply Gauge.arch_mono
    linarith [fieldLoss_ge K]
  simp only [mul_sub, Finset.sum_sub_distrib, (hs v).split j, lam] at key
  have hs' : ∑ e, r e j * arch v (m e) = arch v (projectiveHeight a) := by
    by_cases h : IsArch v
    · simpa [arch_eq h] using budget_eq hs avg j
    · simp [arch_eq_zero h]
  rw [hs'] at key
  linarith only [key]
end
variable [DecidableEq γ] [Nonempty γ]
lemma factor (ha : ∀ j, a j ≠ 0) (hE : 0 < E)
    {C : ℝ} (hC : E * (card (Pattern γ E) : ℝ) + 1 ≤ C) :
    Nonempty (Factored E C a (powers : Factors γ E → γ → ℕ)) := by
  choose D hs hreal using allocate ha hE
  let m (e) := mean (D · e)
  have avg (e) : HasMean (D · e) (m e) :=
    (losses_light hs e (weights_pos hE e)).hasMean
  have box (e) : ∃ g : K, g ≠ 0 ∧ ∀ v : Place K,
      v.abv g ≤ exp (arch v (m e + fieldLoss K) - D v e) := by
    obtain ⟨g, hg, h⟩ := OAI.NumberTheory.ABC.exists_box (avg e).neg
      (fun v => hreal (.fin v) (Place.not_isInf_fin _) e)
    refine ⟨g, hg, fun v => (h v).trans (exp_le_exp.mpr ?_)⟩
    rw [sub_neg_eq_add, add_comm _ (m e), add_comm (-_)]
    exact sub_le_sub_right (arch_mono v (add_le_add le_rfl delta_le)) _
  choose g hne hg using box
  let x (j) := a j / ∏ e, g e ^ weights e j
  obtain ⟨c, hc, hcx⟩ := OAI.NumberTheory.ABC.exists_normalization x
  have hΔ : 0 ≤ fieldLoss K := (by norm_num : (0 : ℝ) ≤ 100).trans (fieldLoss_ge K)
  refine ⟨{
    g := Sum.elim g (fun j => c * x j)
    m := Sum.elim m (fun _ => 0)
    exact := ⟨c, hc, fun j => ?_⟩
    nonneg := ?_
    budget := ?_
    factors := fun v => ⟨Sum.elim (D v) (fun _ => 0), ⟨?_, ?_, ?_⟩, ?_⟩
  }⟩
  · have nz : ∏ e, g e ^ weights e j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun e _ => pow_ne_zero _ (hne e))
    rw [Fintype.prod_sum_type]
    simp [powers, pow_ite, x, -Fintype.prod_sum_type]
    rw [← mul_div_assoc c, mul_div_cancel₀ _ nz]
  · rintro (e|_)
    · exact hasMean_zero.le (avg e) (fun v => (hs v).nonneg e)
    · exact le_rfl
  · simpa [powers, Fintype.sum_sum_type] using budget_eq hs avg
  · rintro (e|_)
    · exact (hs v).nonneg e
    · exact le_rfl
  · simpa [Fintype.sum_sum_type] using (hs v).budget
  · simpa [powers, Fintype.sum_sum_type] using (hs v).split
  · rintro (e|j)
    · refine (hg e v).trans ?_
      simp only [Sum.elim_inl]
      gcongr
      apply Gauge.arch_mono
      apply add_le_add_right
      exact le_mul_of_one_le_left hΔ ((le_add_of_nonneg_left (by positivity)).trans hC)
    · simp only [Sum.elim_inr, zero_add, sub_zero]
      refine (hcx v j).trans ?_
      gcongr
      apply Gauge.arch_mono
      apply le_trans _ (mul_le_mul_of_nonneg_right hC hΔ)
      rw [add_one_mul, mul_assoc, add_assoc]
      exact add_le_add (correction_height ha hs weights_le avg hne hg) delta_le
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Digits
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
open NumberField Real OAI.NumberTheory.Transcendence.Arith.Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits
variable {K : Type} [Field K] [NumberField K] {h : ℝ}
lemma integral_near (x : K) :
    ∃ q : 𝓞 K, ∀ v : InfinitePlace K, v ((q : K) - x) ≤ exp (fieldLoss K - 2) := by
  obtain ⟨s, hs, H⟩ := many_integral_near_inf (fun _ => x) le_rfl
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.cast_pos.mp ((exp_pos _).trans hs))
  refine ⟨⟨q, (H q hq).1⟩, fun v => ((H q hq).2 v).trans ?_⟩
  rw [exp_le_exp, fieldLoss]
  have : 0 ≤ |log (discr K)| / Module.finrank ℚ K := by positivity
  linarith
private lemma base_cost (hh : 0 ≤ h) : 1 + (base h : ℝ) ≤ exp (h + 2) := by
  rw [exp_add]
  linear_combination base_le h + 2 * (one_le_exp hh) + exp h * (add_one_le_exp 2)
lemma base_bound (hh : 0 ≤ h) (v : InfinitePlace K) :
    v (base h : K) ≤ exp (h + fieldLoss K) := by
  rw [v.map_natCast]
  apply le_trans (le_add_of_nonneg_left zero_le_one)
  exact (base_cost hh).trans (exp_le_exp.mpr (by linarith [fieldLoss_ge K]))
lemma to_digits {n : ℕ} (hn : 0 < n) (hh : 0 ≤ h)
    (y : 𝓞 K) (hy : ∀ v : InfinitePlace K, v (y : K) ≤ exp (n * h)) :
    ∃ d : ℕ → 𝓞 K, (∑ i : Fin n, d i * (base h : 𝓞 K) ^ i.val) = y ∧
      ∀ i (v : InfinitePlace K), v (d i : K) ≤ exp (h + fieldLoss K) := by
  let t (i : ℕ) := (y : K) / (base h : K) ^ i
  have neg (v : InfinitePlace K) (x : K) : v (-x) = v x := v.1.map_neg x
  have hb : exp h ≤ (base h : ℝ) := Nat.le_ceil _
  have hb' := (exp_pos h).trans_le hb
  have round_scaled (i : ℕ) : ∃ q : 𝓞 K, (i = 0 → q = y) ∧ (i = n → q = 0) ∧
      ∀ v : InfinitePlace K, v ((q : K) - t i) ≤ exp (fieldLoss K - 2) := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact ⟨y, fun _ => rfl, by omega, by simp [t, exp_nonneg]⟩
    by_cases hin : i = n
    · subst i
      refine ⟨0, by omega, fun _ => rfl, fun v => le_trans (b := 1) ?_
        (one_le_exp (by linarith [fieldLoss_ge K]))⟩
      simpa [t, neg, div_le_one (pow_pos hb' n)] using
        (hy v).trans (show exp (n * h) ≤ (base h : ℝ) ^ n by rw [exp_nat_mul]; gcongr)
    · obtain ⟨q, hq⟩ := integral_near (t i)
      exact ⟨q, by omega, by omega, hq⟩
  choose q q0 qn hq using round_scaled
  refine ⟨fun i => q i - base h * q (i + 1), ?_, fun i v => ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun i => (q i - base h * q (i + 1)) * (base h : 𝓞 K) ^ i)]
    apply Eq.trans _ (Eq.trans (Finset.sum_range_sub' (fun i => q i * (base h : 𝓞 K) ^ i) n)
      (by simp [q0 0 rfl, qn n rfl]))
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · push_cast
    apply le_trans (v.1.sub_le _ (t i) _)
    change v _ + v _ ≤ _
    have ht : t i = base h * t (i + 1) := by
      have : (base h : K) ≠ 0 := by exact_mod_cast hb'.ne'
      dsimp [t]
      rw [pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ this]
    apply le_trans (add_le_add (hq i v) le_rfl)
    rw [ht, ← mul_sub, map_mul, v.map_natCast, ← neg_sub (q (i + 1) : K), neg]
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hq (i + 1) v) hb'.le))
    rw [show h + fieldLoss K = (h + 2) + (fieldLoss K - 2) by ring, exp_add]
    linear_combination exp (fieldLoss K - 2) * base_cost hh
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Padding
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
public def slack (E k : ℕ) (H : ℝ) : ℝ := H / k / E
variable {E k : ℕ} {H i j : ℝ}
lemma pad_nonneg (hH : 0 ≤ H) (hi : 0 ≤ i) : 0 ≤ pad E k H i := by
  unfold pad
  positivity
lemma slack_nonneg (hH : 0 ≤ H) : 0 ≤ slack E k H := by
  unfold slack
  positivity
lemma pad_step (hH : 0 ≤ H) (hij : i + 1 ≤ j) :
    pad E k H i + slack E k H ≤ pad E k H j := by
  have h := slack_nonneg (E := E) (k := k) hH
  unfold pad slack at *
  linear_combination H / k / E * hij
lemma le_slack {x : ℝ} (hE : 0 < E) (hk : 0 < k) (hx : E * k * x ≤ H) :
    x ≤ slack E k H := by
  rw [slack, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  linear_combination hx
lemma pad_small (hH : 0 ≤ H) (hE : 3 ≤ E) :
    pad E k H 3 ≤ 2 * H / k := by
  rw [pad, mul_div_assoc 2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : (3 : ℝ) / E ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hE) (by positivity)
  linarith
lemma pad_max (hH : 0 ≤ H) (hE : 4 ≤ E) (hk : E ≤ k) :
    ((k : ℝ) + 1) * pad E k H 4 ≤ (1 + 6 / E) * H := by
  have hE' : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have hk' : (E : ℝ) ≤ k := by exact_mod_cast hk
  have : (0 : ℝ) < k := by linarith
  unfold pad
  field_simp
  linear_combination H * hE' + 2 * H * hk'
lemma room (hH : 0 < H) (hE : 0 < E) {R : ℝ}
    (h : ((E : ℝ) + 1) * R ≤ k) :
    H / pad E k H 1 + R ≤ k := by
  unfold pad
  field_simp
  linear_combination h
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Construction
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
open Fintype (card)
open Real NumberField MvPolynomial
open OAI.NumberTheory.Transcendence.Arith Gauge
open OAI.NumberTheory.ABC.Rational.Probes.Digits
variable {α β γ τ K : Type} [Fintype τ] {E k : ℕ}
public abbrev Axis (τ : Type) (k : ℕ) := Option (τ × Fin k)
public abbrev Lengths (k : ℕ) (r : τ → γ → ℕ) :=
  {len : τ → Fin (k + 1) // (∀ e, 0 < (len e).val) ∧ (∀ j, ∑ e, r e j * (len e).val ≤ k)}
variable {r : τ → γ → ℕ}
public def make (idx : β → α → γ) (hr : ∀ e j, r e j ≤ E)
    (len : Lengths k r) : ProbePlan idx τ (Axis τ k) E k where
  mult := r
  mult_le := hr
  len e := (len.val e).val
  len_pos := len.prop.1
  budget := len.prop.2
  g e := poly none fun i : Fin (len.val e).val =>
    some (e, i.castLE (Nat.le_of_lt_succ (len.val e).isLt))
  deg _ := degree ..
variable [Fintype γ] [Field K] [NumberField K]
    {a : γ → K} {C H : ℝ}
private lemma choose_lengths (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H) :
    ∃ L : Lengths k r, ∀ e, A.m e ≤ (L.val e).val * pad E k H 1 := by
  have hpad : 0 < pad E k H 1 := by unfold pad; positivity
  let len (e) := ⌊A.m e / pad E k H 1⌋₊ + 1
  have budget (j) : ∑ e, r e j * len e ≤ k := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    calc
      _ ≤ ∑ e, (r e j * A.m e / pad E k H 1 + E) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Nat.cast_mul, Nat.cast_add_one, mul_add, mul_one, mul_div_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (Nat.floor_le (div_nonneg (A.nonneg e) hpad.le)) (by positivity))
          (Nat.cast_le.mpr (hr e j))
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, A.budget, hHt, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        exact room hH hE (by exact_mod_cast hroom)
  have hlen (e) : len e < k + 1 := by
    obtain ⟨j, hj⟩ := huse e
    apply Nat.lt_succ_of_le
    refine (Nat.le_mul_of_pos_left _ hj).trans (le_trans ?_ (budget j))
    exact Finset.single_le_sum (f := fun e => r e j * len e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
  refine ⟨⟨fun e => ⟨len e, hlen e⟩, fun _ => Nat.succ_pos _, budget⟩, fun e => ?_⟩
  change _ ≤ (len e : ℝ) * _
  rw [← div_le_iff₀ hpad, Nat.cast_add_one]
  exact (Nat.lt_floor_add_one _).le
lemma digits (idx : β → α → γ) (A : Factored E C a r) (hr : ∀ e j, r e j ≤ E)
    (huse : ∀ e, ∃ j, 0 < r e j) (hE : 0 < E) (hk : 0 < k)
    (hroom : (E + 1) * (card τ * E) ≤ k) (hH : 0 < H) (hHt : projectiveHeight a = H)
    (hC : 1 ≤ C) (hslack : C * fieldLoss K ≤ slack E k H) :
    ∃ F ∈ Set.range (make (k := k) idx hr), ∃ z : Axis τ k → 𝓞 K,
      (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧ F.Matches a H z := by
  obtain ⟨L, hL⟩ := choose_lengths A hr huse hE hk hroom hH hHt
  let F := make idx hr L
  let y (e) : 𝓞 K := ⟨A.g e, A.integral e⟩
  have hlen (e) : A.m e + C * fieldLoss K ≤ F.len e * pad E k H 2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pad_step hH.le (i := 1) (by norm_num)) (by positivity))
    rw [mul_add]
    exact add_le_add (hL e) (hslack.trans (le_mul_of_one_le_left (slack_nonneg hH.le)
      (Nat.one_le_cast.mpr (F.len_pos _))))
  have hy (e) (v : InfinitePlace K) : v (y e : K) ≤ exp (F.len e * pad E k H 2) := by
    obtain ⟨D, hD, h⟩ := A.factors (.inf v)
    refine (h e).trans (exp_le_exp.mpr ?_)
    rw [arch_eq (Place.isInf_inf _)]
    exact (sub_le_self _ (hD.nonneg e)).trans (hlen e)
  have hh : 0 ≤ pad E k H 2 := pad_nonneg hH.le (by norm_num)
  choose d hd hsmall using fun e => to_digits (F.len_pos e) hh (y e) (hy e)
  let z : Axis τ k → 𝓞 K := fun
    | none => base (pad E k H 2)
    | some (e, i) => d e i
  have hzy (e) : aeval z (F.g e) = y e := by
    simp [F, make, poly, z]
    exact hd e
  refine ⟨F, Set.mem_range_self _, z, ?_, ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, hc'⟩ := A.exact
    exact ⟨c, hc, fun j => by
      simp only [val, ProbePlan.a, map_prod, map_pow, hzy]
      exact hc' j⟩
  · have hbound : exp (pad E k H 2 + fieldLoss K) ≤ exp (pad E k H 3) := by
      rw [exp_le_exp]
      apply le_trans _ (pad_step hH.le (i := 2) (by norm_num))
      exact add_le_add le_rfl (le_trans (le_mul_of_one_le_left
        (by linarith [fieldLoss_ge K]) hC) hslack)
    rintro (_|⟨e, i⟩) v
    · simpa [z] using (base_bound hh v).trans hbound
    · exact (hsmall e i v).trans hbound
  · intro v
    obtain ⟨D, hD, h⟩ := A.factors v
    refine ⟨D, hD, fun e => ?_⟩
    rw [hzy]
    refine (h e).trans ?_
    gcongr
    exact Gauge.arch_mono _ (hlen e)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Encode
end

-- OAI.NumberTheory.ABC.Rational.CoefficientBound
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Rational
open MvPolynomial Real
open scoped NNReal
variable {σ R : Type*} [CommRing R] (v : RingSeminorm R)
lemma l1_shrink {r : ℝ≥0} (hr : (r : ℝ) ≤ 1) (p : MvPolynomial σ R) :
    l1 v (fun _ => r) p ≤ v (constantCoeff p) + l1 v 1 p * r := by
  classical
  let s := insert 0 p.support
  have hs : p.support ⊆ s := Finset.subset_insert ..
  rw [l1_apply_of_support_subset _ _ hs, l1_apply_of_support_subset _ _ hs]
  have hz : v (constantCoeff p) =
      ∑ d ∈ s, if d = 0 then v (coeff d p) else 0 := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_insert_self ..), constantCoeff_eq]
  rw [hz, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [radiusWeight_one, mul_one]
  by_cases hd : d = 0
  · rw [if_pos hd, hd, radiusWeight_zero, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (apply_nonneg v _) r.coe_nonneg)
  · rw [if_neg hd, zero_add, radiusWeight_const]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one r.coe_nonneg hr (d.degree_eq_zero_iff.not.mpr hd)) (apply_nonneg v _)
variable {ι : Type*}
private lemma prod_bound (hv : v 1 ≤ 1)
    (a : ι → R) (b : ι → ℕ) (c : ι → ℝ) (ha : ∀ i, v (a i) ≤ exp (c i)) (s : Finset ι) :
    v (∏ i ∈ s, a i ^ b i) ≤ exp (∑ i ∈ s, b i * c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hv
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, exp_add, exp_nat_mul]
    refine (map_mul_le_mul v _ _).trans (mul_le_mul ?_ ih (apply_nonneg v _) (by positivity))
    by_cases hb : b i = 0
    · rwa [hb, pow_zero, pow_zero]
    · exact (map_pow_le_pow v _ hb).trans (pow_le_pow_left₀ (apply_nonneg v _) (ha i) _)
private lemma recover {r : ℝ≥0} (hr : (r : ℝ) ≤ 1)
    {p : MvPolynomial σ R} {a d : ℝ} (hr' : (r : ℝ) ≤ exp (-d))
    (hl : l1 v 1 p ≤ exp (a - 1)) (hc : v (constantCoeff p) ≤ exp (a - 1 - d)) :
    l1 v (fun _ => r) p ≤ exp (a - d) := by
  refine (l1_shrink v hr p).trans
    ((add_le_add hc (mul_le_mul hl hr' r.coe_nonneg (by positivity))).trans ?_)
  rw [← exp_add, ← sub_eq_add_neg, ← mul_two]
  refine (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1] : 2 ≤ exp 1)
    (exp_pos _).le).trans ?_
  rw [← exp_add, show a - 1 - d + 1 = a - d by ring]
theorem coeff_bound [Fintype ι] (hv : v 1 ≤ 1)
    (p : ι → MvPolynomial σ R) (b : ι → ℕ) (a d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hl : ∀ i, l1 v 1 (p i) ≤ exp (a i - 1))
    (hc : ∀ i, v (constantCoeff (p i)) ≤ exp (a i - 1 - d i))
    {q : MvPolynomial σ R} {A : ℝ} (hq : l1 v 1 q ≤ exp A)
    {k : σ →₀ ℕ} {J : ℕ} (hk : k.degree ≤ J) :
    v (coeff k ((∏ i, p i ^ b i) * q)) ≤
      exp ((∑ i, b i * a i) + A - ∑ i, ((b i - J : ℕ) : ℝ) * d i) := by
  let d' (i : ι) := if J ≤ b i then d i else 0
  have hd' (i : ι) : 0 ≤ d' i := by
    dsimp [d']
    split
    · exact hd i
    · rfl
  let D := ∑ i, d' i
  have hdD (i : ι) : d' i ≤ D :=
    Finset.single_le_sum (fun j _ => hd' j) (Finset.mem_univ i)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hd' i
  let r : ℝ≥0 := ⟨exp (-D), (exp_pos _).le⟩
  have hr : (r : ℝ) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hD)
  let rad (_ : σ) := r
  have hq' : l1 v rad q ≤ exp A := by
    refine le_trans ?_ hq
    conv_rhs => rw [← mul_one (l1 v 1 q)]
    refine l1_le_of_radiusWeight_le v (fun e _ => ?_)
    rw [radiusWeight_const]
    exact pow_le_one₀ r.coe_nonneg hr
  have hp (i) : l1 v rad (p i) ≤ exp (a i - d' i) := by
    refine recover v hr (exp_le_exp.mpr (neg_le_neg (hdD i))) (hl i) ((hc i).trans ?_)
    refine exp_le_exp.mpr (sub_le_sub_left ?_ _)
    dsimp [d']
    split
    · rfl
    · exact hd i
  have hprod := prod_bound (l1 v rad) (by simpa using hv)
    p b (fun i => a i - d' i) hp Finset.univ
  apply le_of_mul_le_mul_right _ (exp_pos (k.degree * -D))
  rw [← exp_add]
  have hrk : exp (k.degree * -D) = radiusWeight rad k := by
    rw [radiusWeight_const, exp_nat_mul]
    rfl
  rw [hrk]
  refine (coeff_weight_le_l1 ..).trans
    ((map_mul_le_mul (l1 v rad) ..).trans
      ((mul_le_mul hprod hq' (apply_nonneg _ _) (exp_pos _).le).trans ?_))
  rw [← exp_add]
  have he :
      (∑ i, ((b i - J : ℕ) : ℝ) * d i) =
      (∑ i, b i * d' i) - J * D := by
    rw [show D = ∑ i, d' i from rfl, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← sub_mul]
    dsimp [d']
    split
    next h => rw [Nat.cast_sub h]
    next h =>
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_mul, mul_zero]
  apply exp_le_exp.mpr
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hD]
end OAI.NumberTheory.ABC.Rational
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.Recovery
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open NumberField Real MvPolynomial OAI.NumberTheory.Transcendence.Arith Gauge OAI.NumberTheory.Transcendence.PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {σ : Type}
lemma translate_bound {R : Type*} [CommRing R] (v : RingSeminorm R) (hv : v 1 = 1)
    {x : σ → R} {w : ℝ} (hw : 0 ≤ w) (hx : ∀ i, v (x i) ≤ exp w)
    (p : MvPolynomial σ R) {d : ℕ} (hd : p.totalDegree ≤ d) :
    l1 v 1 (translate x p) ≤ l1 v 1 p * exp (d * (w + 1)) := by
  let B : NNReal := ⟨exp (w + 1), (exp_pos _).le⟩
  have B_large : exp w + 1 ≤ B := by
    change _ ≤ exp _
    rw [exp_add]
    linear_combination exp w * add_one_le_exp 1 + one_le_exp hw
  have B_ge : 1 ≤ (B : ℝ) := by linarith [exp_pos w]
  rw [exp_nat_mul]
  refine (l1_bind₁_le (x := fun i => C (x i) + X i) (r := fun _ => B) ?_ p).trans
    ((l1_const_le _ (NNReal.coe_le_coe.mp B_ge) p).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ B_ge hd) (apply_nonneg _ _)))
  intro i
  refine (map_add_le_add (l1 v 1) _ _).trans ?_
  rw [l1_C, l1_X, hv, Pi.one_apply, NNReal.coe_one, one_mul]
  exact (add_le_add (hx i) le_rfl).trans B_large
variable {α β γ : Type} {idx : β → α → γ} {τ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k)
public def toll : ℝ := 2 + ∑ e, ‖F.g e‖
public structure Paid (H : ℝ) : Prop where
  emin : 4 ≤ E
  kmin : E ≤ k
  height : 0 ≤ H
  absorbs : F.toll ≤ slack E k H
public def retained [Fintype α] (T J : ℕ) (b : β) (e : τ) : ℕ :=
  F.quota' T J b e - J
variable {K : Type} [Field K] [NumberField K]
namespace Recovery
private def lifted (x : σ → 𝓞 K) (e : τ) : MvPolynomial σ (𝓞 K) :=
  translate x (map (Int.castRingHom _) (F.g e))
omit [NumberField K] in
private lemma const_lifted (x : σ → 𝓞 K) (e : τ) :
    constantCoeff (lifted F x e) = aeval x (F.g e) := by
  rw [lifted, constantCoeff_translate, eval_map, aeval_def]
  rfl
private def normInf (v : InfinitePlace K) : RingSeminorm (𝓞 K) where
  toFun a := v (a : K)
  map_zero' := map_zero v
  add_le' a b := (Place.inf v).abv.add_le (a : K) (b : K)
  neg' a := (Place.inf v).abv.map_neg (a : K)
  mul_le' a b := (map_mul v (a : K) (b : K)).le
private lemma normInf_one (v : InfinitePlace K) : normInf v 1 = 1 := map_one v
private lemma cast_le (v : InfinitePlace K) (a : ℤ) :
    normInf v (Int.castRingHom _ a) ≤ SeminormedRing.toRingSeminorm ℤ a := by
  change v ((a : 𝓞 K) : K) ≤ ‖a‖
  simp
variable {F} {x : σ → 𝓞 K} {H : ℝ}
    (h : F.Paid H)
section
include h
private lemma headroom {i : ℝ} (hi : i ≤ 3) :
    pad E k H i + 1 ≤ pad E k H 4 := by
  have ht : 2 ≤ F.toll := le_add_of_nonneg_right (by positivity)
  have : 1 ≤ slack E k H := le_trans (by norm_num) (ht.trans h.absorbs)
  exact (add_le_add le_rfl this).trans (pad_step h.height (by linarith))
private lemma lifted_bound (v : InfinitePlace K)
    (hx : ∀ i, v (x i : K) ≤ exp (pad E k H 3)) (e : τ) :
    l1 (normInf v) 1 (lifted F x e) ≤ exp (F.len e * pad E k H 4 - 1) := by
  have hd : (map (Int.castRingHom (𝓞 K)) (F.g e)).totalDegree ≤ F.len e :=
    (Finset.sup_mono (support_map_subset ..)).trans (F.deg e)
  refine (translate_bound _ (normInf_one v) (pad_nonneg h.height (by norm_num))
    hx _ hd).trans ?_
  have hl :
      l1 (normInf v) 1 (map (Int.castRingHom _) (F.g e)) ≤ exp ‖F.g e‖ :=
    (l1_map_le _ (cast_le v) _).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp ‖F.g e‖))
  refine (mul_le_mul_of_nonneg_right hl (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have hstep := pad_step (E := E) (k := k) h.height (by norm_num : (3 : ℝ) + 1 ≤ 4)
  have he : 2 + ‖F.g e‖ ≤ slack E k H :=
    le_trans (add_le_add le_rfl (Finset.single_le_sum (fun i _ => norm_nonneg (F.g i))
      (Finset.mem_univ e))) h.absorbs
  have hm := le_mul_of_one_le_left (sub_nonneg.mpr (headroom h le_rfl))
    (Nat.one_le_cast.mpr (F.len_pos e))
  linear_combination hstep + he + hm
private lemma arch_monomial (v : InfinitePlace K)
    (hx : ∀ i, v (x i : K) ≤ exp (pad E k H 3)) {d} (n : Mon σ d) :
    l1 (normInf v) 1 (translate x (monomial n.val 1)) ≤ exp (d * pad E k H 4) := by
  refine (translate_bound _ (normInf_one v) (pad_nonneg h.height (by norm_num))
    hx _ ((totalDegree_monomial_le ..).trans n.le)).trans ?_
  rw [l1_monomial, normInf_one, radiusWeight_one, mul_one, one_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (headroom h le_rfl) (Nat.cast_nonneg _))
private lemma arch_budget [Fintype α] [Nonempty α] (T J : ℕ) (b : β) :
    (∑ e, (F.quota' T J b e : ℝ) * (F.len e * pad E k H 4)) +
        F.L T J b * pad E k H 4 ≤ (T : ℝ) * ((1 + 6 / E) * H) := by
  simp_rw [← mul_assoc (F.quota' T J b _ : ℝ), ← Nat.cast_mul]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← add_mul, ← Nat.cast_add]
  change ((F.degH T J b + F.L T J b : ℕ) : ℝ) * _ ≤ _
  rw [F.degH_add_L, Nat.cast_mul, Nat.cast_add_one, mul_comm _ (T : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (pad_max h.height h.emin h.kmin) (Nat.cast_nonneg _)
end
lemma finite_saving (v : FinPlace K) (y : τ → 𝓞 K)
    (D : τ → ℝ) (hy : ∀ e, v.abv (y e : K) ≤ exp (-D e)) (w : τ → ℕ)
    {a : 𝓞 K} (hdiv : (∏ e, y e ^ w e) ∣ a) :
    v.abv (a : K) ≤ exp (-∑ e, w e * D e) := by
  obtain ⟨b, rfl⟩ := hdiv
  push_cast
  rw [map_mul]
  refine (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one b)).trans ?_
  rw [map_prod, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_le_prod (fun e _ => v.abv.nonneg _) (fun e _ => ?_)
  rw [map_pow, ← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ (v.abv.nonneg _) (hy e) _
variable [Fintype α] [Nonempty α] [DecidableEq β] [Fintype γ] {a : γ → K}
include h
lemma bound (hm : F.Matches a H x) (T J : ℕ) (v : Place K) :
    ∃ D, Splits E F.mult a v D ∧ ∀ b i m,
      v.abv (F.S T J x b i m).val ≤ exp (arch v (T * ((1 + 6 / E) * H)) -
        ∑ e, F.retained T J b e * D e) := by
  obtain ⟨D, hD, hf⟩ := hm.factors v
  refine ⟨D, hD, fun b i m => ?_⟩
  rcases i with ⟨b', n⟩
  rw [S_apply]
  rcases ne_or_eq b' b with hne | he
  · rw [if_neg hne]
    simpa using (exp_pos _).le
  subst b'
  rw [if_pos rfl, map_mul, ProbePlan.h, map_prod, map_prod]
  simp_rw [map_pow]
  cases v with
  | fin v =>
    rw [arch_eq_zero (Place.not_isInf_fin v), zero_sub]
    refine finite_saving v (fun e => constantCoeff (lifted F x e)) D ?_ _
      (OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul Finset.univ (lifted F x) _ _ _ m.le)
    intro e
    rw [const_lifted]
    specialize hf e
    rw [arch_eq_zero (Place.not_isInf_fin v), zero_sub] at hf
    exact hf
  | inf v =>
    rw [arch_eq (Place.isInf_inf v)]
    refine (OAI.NumberTheory.ABC.Rational.coeff_bound (normInf v) (normInf_one v).le (lifted F x) _
      (fun e => F.len e * pad E k H 4) _ hD.nonneg (lifted_bound h v (hm.small · v))
      ?_ (arch_monomial h v (hm.small · v) n) m.le).trans
        (exp_le_exp.mpr (sub_le_sub (arch_budget h T J b) le_rfl))
    intro e
    rw [const_lifted]
    refine (hf e).trans (exp_le_exp.mpr (sub_le_sub ?_ le_rfl))
    rw [arch_eq (Place.isInf_inf v), le_sub_iff_add_le]
    calc
      _ ≤ (F.len e : ℝ) * (pad E k H 2 + 1) := by
        rw [mul_add, mul_one]
        exact add_le_add le_rfl (Nat.one_le_cast.mpr (F.len_pos e))
      _ ≤ _ := mul_le_mul_of_nonneg_left (headroom h (by norm_num)) (Nat.cast_nonneg _)
end Recovery
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.GlobalSavings
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open Fintype (card)
open NumberField Real OAI.NumberTheory.Transcendence.Arith Gauge
variable {α β γ : Type} {idx : β → α → γ} {τ σ : Type} [Fintype τ]
    {E k : ℕ} (F : ProbePlan idx τ σ E k) [Fintype α]
lemma retained_lower {T J : ℕ} (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E)
    (b : β) (e : τ) :
    T * ((1 / (card α : ℝ) - 2 / E) * F.mass b e - 1 / card α) ≤
      F.retained T J b e := by
  rcases (F.mass b e).eq_zero_or_pos with hz | hp
  · rw [hz, Nat.cast_zero, mul_zero]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (by positivity))) (by positivity)
  have hJ' := hJ.trans (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hp))
  have hr : (F.quota T b e : ℝ) ≤ F.retained T J b e + 3 * J := by
    exact_mod_cast show F.quota T b e ≤ F.retained T J b e + 3 * J from by
      rw [retained, quota']; omega
  have hq : (T : ℝ) * (((F.mass b e : ℝ) - 1) / card α - F.mass b e / E) ≤
      F.quota T b e + (1 : ℝ) :=
    (Nat.lt_floor_add_one _).le
  linear_combination hJ' + hr + hq
variable [Fintype γ] {K : Type} [Field K] [NumberField K] {a : γ → K}
lemma split_mass (b : β) {v : Place K} {D}
    (hD : Splits E F.mult a v D) :
    ∑ e, F.mass b e * D e = ∑ i, lam a v (idx b i) := by
  simp only [mass, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [hD.split]
lemma recovery_lower {T J : ℕ} (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E)
    (b : β) {v : Place K} {D} (hD : Splits E F.mult a v D) :
    T * ((1 / (card α : ℝ) - 2 / E) * (∑ i, lam a v (idx b i)) -
      (1 / (card α : ℝ)) * (localRad a v + (1 / (E : ℝ)) * ∑ j, lam a v j)) ≤
      ∑ e, F.retained T J b e * D e := by
  rw [one_div (E : ℝ), ← div_eq_inv_mul, ← F.split_mass b hD]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hD.budget (by positivity)))
    (by positivity)) ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_assoc _ (F.mass b e : ℝ), ← sub_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (F.retained_lower hJ b e) (hD.nonneg e)
private lemma net {n q e H R X : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (he : 0 < e) (hH : 0 ≤ H)
    (win : (n + 100 * n ^ 2 * q / e) * H + R ≤ X)
    (crude : X ≤ n * q * H) :
    (1 + 6 / e) * H -
      ((1 / n - 2 / e) * X - (1 / n) * (R + (1 / e) * (q * H))) ≤
    -(1 / e) * H := by
  have hn' : 0 < n := by linarith
  have h1 : n ≤ n ^ 2 * q :=
    (le_self_pow₀ hn two_ne_zero).trans (le_mul_of_one_le_right (by positivity) hq)
  have h2 : q ≤ n ^ 2 * q :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn)
  have h : 7 * n + q ≤ 98 * n ^ 2 * q := by linarith
  field_simp at win ⊢
  linear_combination win + 2 * n * crude + H * h
variable [Nonempty α] [Nonempty γ] [DecidableEq β] {F}
    {z : σ → 𝓞 K}
lemma saving {T J : ℕ} (hp : F.Paid (projectiveHeight a))
    (ha : ∀ j, a j ≠ 0) (hw : Win idx E a)
    (hm : F.Matches a (projectiveHeight a) z)
    (hJ : (1 : ℝ) + 3 * J ≤ (T : ℝ) / E) :
    F.HasSavings T J (projectiveHeight a) z := by
  have hE : (4 : ℝ) ≤ E := by exact_mod_cast hp.emin
  constructor
  · intro b v i m
    obtain ⟨D, hD, h⟩ := Recovery.bound hp hm T J v
    have h0 : 0 ≤ ∑ e, F.retained T J b e * D e :=
      Finset.sum_nonneg fun e _ => mul_nonneg (by positivity) (hD.nonneg e)
    refine (h b i m).trans (exp_le_exp.mpr ((sub_le_self _ h0).trans (arch_mono _ ?_)))
    rw [mul_left_comm 3]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hp.height) (by positivity)
    rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    linarith
  · obtain ⟨sel, hw⟩ := hw
    have hr : HasMean (localRad a) (radical a) :=
      ⟨localRad_fin ha, (radical_eq_mean a).symm⟩
    have hx := (light_sum_lam a (fun v => idx (sel v))).hasMean
    have hmean :=
      (hasMean_arch (T * ((1 + 6 / (E : ℝ)) * projectiveHeight a))).sub
        (((hx.const_mul (1 / (card α : ℝ) - 2 / E)).sub
          ((hr.add ((hasMean_sum_lam a).const_mul (1 / E))).const_mul (1 / card α))).const_mul T)
    refine ⟨_, hmean.light, hmean.eq.trans_le ?_, fun v => ⟨sel v, fun i m => ?_⟩⟩
    · rw [← mul_sub, mul_left_comm (-_)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact net (Nat.one_le_cast.mpr Fintype.card_pos)
        (Nat.one_le_cast.mpr Fintype.card_pos) (by linarith) hp.height hw.le
        (mean_sum_lam_le ha (fun v => idx (sel v)))
    · obtain ⟨D, hD, h⟩ := Recovery.bound hp hm T J v
      exact (h _ i m).trans (exp_le_exp.mpr
        (sub_le_sub le_rfl (F.recovery_lower hJ _ hD)))
open Filter in
lemma eventually_cheap (hp : F.Paid (projectiveHeight a))
    (ha : ∀ j, a j ≠ 0) (hw : Win idx E a)
    (hm : F.Matches a (projectiveHeight a) z)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / (10 * E : ℝ)) :
    ∀ᶠ T : ℕ in atTop, F.HasSavings T ⌊ρ * T⌋₊ (projectiveHeight a) z := by
  filter_upwards [eventually_ge_atTop (2 * E)] with T hT
  apply saving hp ha hw hm
  have hE : 0 < (E : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hp.emin
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hρ' (by positivity)))
    (by positivity))) ?_
  have : (2 : ℝ) * E ≤ T := by exact_mod_cast hT
  field_simp
  linarith
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.SavingsBound
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
open Fintype (card)
open Filter
open OAI.NumberTheory.Transcendence.Arith Gauge
open Encode
public theorem savingsBound : SavingsBound := by
  intro α β γ _ _ _ _ _ idx E ρ hE hρ hρ'
  classical
  have hn : 0 < card α := Fintype.card_pos
  have hE' : 0 < E := by omega
  let τ := Factors γ E
  filter_upwards [eventually_ge_atTop E, eventually_ge_atTop ((E + 1) * (card τ * E))]
    with k hk hroom
  have hk' := hE'.trans_le hk
  let plans := Set.range (make (k := k) idx (powers_le hE'))
  have hfin : plans.Finite := Set.finite_range _
  obtain ⟨C, hC⟩ := ((hfin.image toll).insert
    ((E : ℝ) * card (Pattern γ E) + 1)).bddAbove
  have hC' : (E : ℝ) * card (Pattern γ E) + 1 ≤ C := hC (Set.mem_insert ..)
  have hC1 : 1 ≤ C := (le_add_of_nonneg_left (by positivity)).trans hC'
  refine ⟨τ, Axis τ k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    plans, hfin, (E : ℝ) * k * C, ?_⟩
  intro K _ _ a hhigh ha hw
  have hΔ : 1 ≤ fieldLoss K := by linarith [fieldLoss_ge K]
  have hslack : C * fieldLoss K ≤ slack E k (projectiveHeight a) :=
    le_slack hE' hk' (by rwa [← mul_assoc])
  have hH : 0 < projectiveHeight a := lt_of_lt_of_le (by positivity) hhigh
  obtain ⟨A⟩ := Encode.factor ha hE' hC'
  obtain ⟨F, hF, z, hz, hm⟩ := digits idx A (powers_le hE') (powers_pos hE')
    hE' hk' hroom hH rfl hC1 hslack
  have htoll : F.toll ≤ C := hC (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hF))
  have hp : F.Paid (projectiveHeight a) :=
    ⟨by omega, hk, hH.le,
      htoll.trans ((le_mul_of_one_le_right (by positivity) hΔ).trans hslack)⟩
  refine ⟨F, hF, z, hz, ?_, eventually_cheap hp ha hw hm hρ hρ'⟩
  exact fun i v => (hm.small i v).trans (Real.exp_le_exp.mpr (pad_small hH.le (by omega)))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan
end

-- OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
@[simp] lemma projectiveHeight_zero : projectiveHeight (0 : ι → K) = 0 := by
  rw [← mean_logs (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logs_zero]
  exact map_zero (mean K)
@[simp] lemma affineHeight_zero : affineHeight (0 : ι → K) = 0 := by
  rw [← mean_logsAff (x := (0 : ι → K)) Set.finite_range_const]
  simp only [logsAff_zero]
  exact map_zero (mean K)
@[simp] lemma height_zero : height (0 : K) = 0 := affineHeight_zero
section Reindex
variable {x : ι → K} {y : κ → K}
lemma projectiveHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    projectiveHeight x ≤ projectiveHeight y := by
  by_cases h0 : x = 0
  · rw [h0, projectiveHeight_zero]
    exact projectiveHeight_nonneg _
  · rw [← mean_logs hy]
    refine projectiveHeight_le (hy.subset h) h0 (light_logs hy) fun v i ↦ ?_
    obtain ⟨j, e⟩ := h (Set.mem_range_self i)
    rw [← e]
    exact v.abv_le_exp_logs hy j
lemma projectiveHeight_congr (h : Set.range x = Set.range y) :
    projectiveHeight x = projectiveHeight y := by
  by_cases hx : (Set.range x).Finite
  · exact le_antisymm (projectiveHeight_mono (h ▸ hx) h.le) (projectiveHeight_mono hx h.ge)
  · rw [projectiveHeight_junk (fun hx' ↦ hx hx'.1),
      projectiveHeight_junk (fun hy ↦ hx (h.symm ▸ hy.1))]
lemma affineHeight_mono (hy : (Set.range y).Finite) (h : Set.range x ⊆ Set.range y) :
    affineHeight x ≤ affineHeight y := by
  apply projectiveHeight_mono (finiteRange_option hy 1)
  rw [Option.range_elim, Option.range_elim]
  exact Set.insert_subset_insert h
lemma affineHeight_congr (h : Set.range x = Set.range y) :
    affineHeight x = affineHeight y := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Option.range_elim, h]
lemma affineHeight_comp_le (hx : (Set.range x).Finite) (f : κ → ι) :
    affineHeight (fun i ↦ x (f i)) ≤ affineHeight x :=
  affineHeight_mono hx (Set.range_comp_subset_range _ _)
lemma affineHeight_comp_surjective (x : ι → K) {f : κ → ι} (hf : Function.Surjective f) :
    affineHeight (fun i ↦ x (f i)) = affineHeight x := by
  apply affineHeight_congr
  rw [← Function.comp_def, Set.range_comp, hf.range_eq, Set.image_univ]
lemma affineHeight_const [Nonempty ι] (a : K) :
    affineHeight (fun _ : ι ↦ a) = height a := by
  unfold height
  exact affineHeight_congr (by simp)
lemma affineHeight_const_le (a : K) : affineHeight (fun _ : ι ↦ a) ≤ height a :=
  affineHeight_comp_le Set.finite_range_const (fun _ ↦ ())
lemma height_le_affineHeight (hx : (Set.range x).Finite) (i : ι) :
    height (x i) ≤ affineHeight x :=
  affineHeight_comp_le hx (fun _ ↦ i)
lemma projectiveHeight_le_affineHeight (x : ι → K) :
    projectiveHeight x ≤ affineHeight x := by
  by_cases hx : (Set.range x).Finite
  · exact projectiveHeight_mono (finiteRange_option hx 1)
      (by rw [Option.range_elim]; exact Set.subset_insert _ _)
  · rw [projectiveHeight_junk (fun h ↦ hx h.1)]
    exact affineHeight_nonneg _
lemma affineHeight_of_one (h : 1 ∈ Set.range x) :
    affineHeight x = projectiveHeight x := by
  apply projectiveHeight_congr
  rw [Option.range_elim, Set.insert_eq_of_mem h]
lemma projectiveHeight_const (a : K) : projectiveHeight (fun _ : ι ↦ a) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (fun _ : ι ↦ a) = 0 from Subsingleton.elim _ _, projectiveHeight_zero]
  | inr _ =>
    rw [← mean_logs Set.finite_range_const]
    simp_rw [logs_const]
    exact product_formula a
@[simp] lemma height_one : height (1 : K) = 0 :=
  (affineHeight_of_one ⟨(), rfl⟩).trans (projectiveHeight_const 1)
@[simp] lemma affineHeight_one : affineHeight (1 : ι → K) = 0 :=
  le_antisymm ((affineHeight_const_le 1).trans_eq height_one) (affineHeight_nonneg _)
end Reindex
section Scaling
variable {x : ι → K}
lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb
lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹
lemma affineHeight_ratios (hx : (Set.range x).Finite) {i : ι} (h : x i ≠ 0) :
    affineHeight (fun j ↦ x j / x i) = projectiveHeight x := by
  rw [affineHeight_of_one ⟨i, div_self h⟩]
  simp_rw [div_eq_inv_mul]
  exact projectiveHeight_mul hx (inv_ne_zero h)
end Scaling
section Powers
@[simp] lemma height_inv (a : K) : height a⁻¹ = height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_inv₀,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_inv]
lemma height_pow (a : K) (n : ℕ) : height (a ^ n) = n * height a := by
  let x : Unit → K := fun _ ↦ a
  let b := jointRep x ()
  have := numberField_jointField (Set.finite_range x)
  rw [show a = algebraMap (jointField x) K b from rfl, ← map_pow,
    height_map, height_map, height_eq, height_eq, Height.logHeight₁_pow, mul_div_assoc]
lemma height_eq_zero_of_pow_eq_one {a : K} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n = 1) :
    height a = 0 := by
  have h := height_pow a n
  rw [ha, height_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn)
end Powers
namespace Emb
public structure Budget (f : Emb K → ℝ) (a : ℝ) : Prop where
  light : Emb.light f
  nonneg (v) : 0 ≤ f v
  cost : mean K f ≤ a
namespace Budget
variable {f g : Emb K → ℝ} {a b : ℝ}
lemma mono (hf : Budget f a) (h : a ≤ b) : Budget f b :=
  ⟨hf.light, hf.nonneg, hf.cost.trans h⟩
lemma add (hf : Budget f a) (hg : Budget g b) :
    Budget (fun v ↦ f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, fun v ↦ add_nonneg (hf.nonneg v) (hg.nonneg v),
    (mean_add f g).trans_le (add_le_add hf.cost hg.cost)⟩
lemma mul (hf : Budget f a) (hb : 0 ≤ b) :
    Budget (fun v ↦ b * f v) (b * a) :=
  ⟨hf.light.const_mul b, fun v ↦ mul_nonneg hb (hf.nonneg v),
    (mean_const_mul b f).trans_le (mul_le_mul_of_nonneg_left hf.cost hb)⟩
lemma sum {s : Finset ι} {f : ι → Emb K → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Budget (f i) (a i)) :
    Budget (fun v ↦ ∑ i ∈ s, f i v) (∑ i ∈ s, a i) :=
  ⟨light_sum (fun i hi ↦ (hf i hi).light), fun v ↦ Finset.sum_nonneg
    (fun i hi ↦ (hf i hi).nonneg v),
    (mean_sum s f).trans_le (Finset.sum_le_sum fun i hi ↦ (hf i hi).cost)⟩
lemma aff (hf : Budget f a) {x : ι → K}
    (h : ∀ (v : Emb K) i, v.abv (x i) ≤ exp (f v)) :
    affineHeight x ≤ a :=
  (affineHeight_le' hf.light hf.nonneg h).trans hf.cost
end Budget
lemma budget_arch {a : ℝ} (ha : 0 ≤ a) : Budget (fun v : Emb K ↦ v.arch a) a :=
  ⟨light_arch _, fun v ↦ v.arch_nonneg ha, (mean_arch _).le⟩
lemma budget_logsAff {x : ι → K} (hx : (Set.range x).Finite) :
    Budget (fun v ↦ v.logsAff x) (affineHeight x) :=
  ⟨light_logsAff hx, fun v ↦ v.logsAff_nonneg hx, (mean_logsAff hx).le⟩
end Emb
section Arithmetic
variable {x y : ι → K}
lemma affineHeight_sumElim_le {y : κ → K} (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (Sum.elim x y) ≤ affineHeight x + affineHeight y := by
  refine ((budget_logsAff hx).add (budget_logsAff hy)).aff ?_
  rintro v (i | i)
  · exact (v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy)))
  · exact (v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
      (v.logsAff_nonneg hx)))
lemma affineHeight_mul_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i * y i) ≤ affineHeight x + affineHeight y :=
  ((budget_logsAff hx).add (budget_logsAff hy)).aff fun v i ↦
    v.abv_mul_le (v.abv_le_exp_logsAff hx i) (v.abv_le_exp_logsAff hy i)
lemma affineHeight_add_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i + y i) ≤ log 2 + (affineHeight x + affineHeight y) :=
  ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_logsAff hx).add (budget_logsAff hy))).aff fun v i ↦
    v.abv_add_le ((v.abv_le_exp_logsAff hx i).trans (exp_le_exp.mpr (le_add_of_nonneg_right
      (v.logsAff_nonneg hy))))
      ((v.abv_le_exp_logsAff hy i).trans (exp_le_exp.mpr (le_add_of_nonneg_left
        (v.logsAff_nonneg hx))))
lemma affineHeight_neg (hx : (Set.range x).Finite) :
    affineHeight (fun i ↦ -x i) = affineHeight x := by
  have h {z : ι → K} (hz : (Set.range z).Finite) :
      affineHeight (fun i ↦ -z i) ≤ affineHeight z := by
    refine (budget_logsAff hz).aff fun v i ↦ ?_
    rw [v.abv.map_neg]
    exact v.abv_le_exp_logsAff hz i
  exact le_antisymm (h hx) (by simpa using h (finiteRange_map hx (- ·)))
lemma affineHeight_sub_le (hx : (Set.range x).Finite) (hy : (Set.range y).Finite) :
    affineHeight (fun i ↦ x i - y i) ≤ log 2 + (affineHeight x + affineHeight y) := by
  simp_rw [sub_eq_add_neg]
  rw [← affineHeight_neg hy]
  exact affineHeight_add_le hx (finiteRange_map hy _)
lemma height_mul_le (a b : K) : height (a * b) ≤ height a + height b :=
  affineHeight_mul_le Set.finite_range_const Set.finite_range_const
lemma height_div_le (a b : K) : height (a / b) ≤ height a + height b := by
  rw [div_eq_mul_inv, ← height_inv b]
  exact height_mul_le a _
lemma height_add_le (a b : K) :
    height (a + b) ≤ log 2 + (height a + height b) :=
  affineHeight_add_le Set.finite_range_const Set.finite_range_const
@[simp] lemma height_neg (a : K) : height (-a) = height a :=
  affineHeight_neg Set.finite_range_const
lemma height_sub_le (a b : K) :
    height (a - b) ≤ log 2 + (height a + height b) :=
  affineHeight_sub_le Set.finite_range_const Set.finite_range_const
lemma affineHeight_pow_le (hx : (Set.range x).Finite) (n : ℕ) :
    affineHeight (fun i ↦ x i ^ n) ≤ n * affineHeight x :=
  ((budget_logsAff hx).mul (Nat.cast_nonneg n)).aff fun v i ↦
    v.abv_pow_le (v.abv_le_exp_logsAff hx i) _
lemma affineHeight_prod_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∏ j ∈ s, x j i) ≤ ∑ j ∈ s, affineHeight (x j) :=
  (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj))).aff fun v i ↦
    v.abv_prod_le fun j hj ↦ v.abv_le_exp_logsAff (hx j hj) i
lemma affineHeight_sum_le {s : Finset κ} {x : κ → ι → K}
    (hx : ∀ j ∈ s, (Set.range (x j)).Finite) :
    affineHeight (fun i ↦ ∑ j ∈ s, x j i) ≤ log s.card + ∑ j ∈ s, affineHeight (x j) :=
  ((budget_arch (log_natCast_nonneg s.card)).add
    (Budget.sum (fun j hj ↦ budget_logsAff (hx j hj)))).aff fun v i ↦
    v.abv_sum_le fun j hj ↦
      (v.abv_le_exp_logsAff (hx j hj) i).trans (exp_le_exp.mpr (Finset.single_le_sum
        (f := fun k ↦ v.logsAff (x k)) (fun k hk ↦ v.logsAff_nonneg (hx k hk)) hj))
lemma height_prod_le (s : Finset ι) (x : ι → K) :
    height (∏ i ∈ s, x i) ≤ ∑ i ∈ s, height (x i) :=
  affineHeight_prod_le (fun _ _ ↦ Set.finite_range_const)
lemma height_sum_le (s : Finset ι) (x : ι → K) :
    height (∑ i ∈ s, x i) ≤ log s.card + ∑ i ∈ s, height (x i) :=
  affineHeight_sum_le (fun _ _ ↦ Set.finite_range_const)
lemma affineHeight_sum_le_joint {x : ι → κ → K}
    (hx : (Set.range (Function.uncurry x)).Finite) (s : Finset κ) :
    affineHeight (fun i ↦ ∑ j ∈ s, x i j) ≤ log s.card + affineHeight (Function.uncurry x) :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v i ↦
    v.abv_sum_le (fun j _ ↦ v.abv_le_exp_logsAff hx (i, j))
lemma height_sum_le_joint (hx : (Set.range x).Finite) (s : Finset ι) :
    height (∑ i ∈ s, x i) ≤ log s.card + affineHeight x :=
  ((budget_arch (log_natCast_nonneg s.card)).add (budget_logsAff hx)).aff fun v _ ↦
    v.abv_sum_le (fun i _ ↦ v.abv_le_exp_logsAff hx i)
lemma affineHeight_le_sum_of_cover {J : κ → Type*} {y : ∀ j, J j → K}
    {s : Finset κ} (hy : ∀ j ∈ s, (Set.range (y j)).Finite)
    (h : ∀ i, ∃ j ∈ s, x i ∈ Set.range (y j)) :
    affineHeight x ≤ ∑ j ∈ s, affineHeight (y j) := by
  refine (Budget.sum (fun j hj ↦ budget_logsAff (hy j hj))).aff fun v i ↦ ?_
  obtain ⟨j, hj, k, hk⟩ := h i
  rw [← hk]
  exact (v.abv_le_exp_logsAff (hy j hj) k).trans (exp_le_exp.mpr (Finset.single_le_sum
    (f := fun l ↦ v.logsAff (y l)) (fun l hl ↦ v.logsAff_nonneg (hy l hl)) hj))
lemma affineHeight_sigma_le [Fintype κ] {J : κ → Type*} {x : (Σ j, J j) → K}
    (hx : (Set.range x).Finite) :
    affineHeight x ≤ ∑ j, affineHeight (fun i ↦ x ⟨j, i⟩) :=
  affineHeight_le_sum_of_cover (fun j _ ↦ finiteRange_comp hx (Sigma.mk j))
    (fun i ↦ ⟨_, Finset.mem_univ _, i.2, rfl⟩)
lemma affineHeight_le_sum [Fintype ι] (x : ι → K) :
    affineHeight x ≤ ∑ i, height (x i) :=
  affineHeight_le_sum_of_cover (fun _ _ ↦ Set.finite_range_const)
    (fun i ↦ ⟨i, Finset.mem_univ _, (), rfl⟩)
end Arithmetic
section
variable (v : Emb K)
lemma Emb.le_abv {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ v.abv a := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (v.abv.pos ha), ← map_inv₀, ← height_inv a]
  refine (v.abv_le _).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (height_nonneg _)))
  rw [← jointDegree_const (ι := Unit), ← jointDegree_const (ι := Unit)]
  exact jointDegree_mono Set.finite_range_const fun i ↦ inv_mem (mem_jointField _ i)
lemma Emb.abs_log_abv_le (a : K) :
    |log (v.abv a)| ≤ (minpoly ℚ a).natDegree * height a := by
  by_cases h : a = 0
  · simp [h]
  · rw [abs_le, le_log_iff_exp_le (v.abv.pos h), log_le_iff_le_exp (v.abv.pos h)]
    exact ⟨v.le_abv h, v.abv_le a⟩
lemma Emb.le_abv_affineHeight {x : ι → K} (hx : (Set.range x).Finite) {i : ι} (hi : x i ≠ 0) :
    exp (-(jointDegree x * affineHeight x)) ≤ v.abv (x i) :=
  (exp_le_exp.mpr (neg_le_neg (mul_le_mul (Nat.cast_le.mpr
    (minpoly_degree_le_jointDegree hx i)) (height_le_affineHeight hx i)
      (height_nonneg _) (Nat.cast_nonneg _)))).trans (v.le_abv hi)
lemma le_norm_map (f : K →+* ℂ) {a : K} (ha : a ≠ 0) :
    exp (-((minpoly ℚ a).natDegree * height a)) ≤ ‖f a‖ :=
  Emb.le_abv ⟨none, f⟩ ha
lemma abs_log_norm_map_le (f : K →+* ℂ) (a : K) :
    |log ‖f a‖| ≤ (minpoly ℚ a).natDegree * height a :=
  Emb.abs_log_abv_le ⟨none, f⟩ a
end
lemma affineHeight_le_of_integral {x : ι → K} {a : ℝ} (ha : 0 ≤ a)
    (hint : ∀ i, IsIntegral ℤ (x i))
    (h : ∀ (σ : K →+* ℂ) (i), ‖σ (x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  refine (budget_arch ha).aff ?_
  rintro ⟨_ | p, σ⟩ i
  · rw [arch, if_pos rfl]
    exact h σ i
  · have ne : (Emb.mk (some p) σ).base ≠ none := Option.some_ne_none _
    rw [arch, if_neg ne, exp_zero]
    exact (Emb.isIntegral_iff _).mp (hint i) _ ne
lemma affineHeight_le_of_denom {x : ι → K} (hx : (Set.range x).Finite) {a : ℝ} (ha : 0 ≤ a)
    {d : K} (hd : d ≠ 0) (hdint : IsIntegral ℤ d)
    (hdarch : ∀ σ : K →+* ℂ, ‖σ d‖ ≤ exp a)
    (hint : ∀ i, IsIntegral ℤ (d * x i))
    (h : ∀ (σ : K →+* ℂ) i, ‖σ (d * x i)‖ ≤ exp a) :
    affineHeight x ≤ a := by
  rw [affineHeight, ← projectiveHeight_mul (finiteRange_option hx 1) hd]
  refine (projectiveHeight_le_affineHeight _).trans (affineHeight_le_of_integral ha ?_ ?_)
  · rintro (_|i)
    · simpa using hdint
    · exact hint i
  · rintro σ (_|i)
    · simpa using hdarch σ
    · exact h σ i
end OAI.NumberTheory.Transcendence.Arith
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith
open Gauge hiding height
open MvPolynomial
open Fintype (card)
variable {ι K : Type} [Field K]
namespace JointRadicalBound
private def a (z : ι → K) : Option (ι × Bool) → K
  | none => 1
  | some (i, false) => z i
  | some (i, true) => 1 - z i
private lemma a_ne {z : ι → K} (h₀ : ∀ i, z i ≠ 0) (h₁ : ∀ i, z i ≠ 1) :
    ∀ i, a z i ≠ 0 := by
  rintro (_ | ⟨i, _|_⟩)
  · exact one_ne_zero
  · exact h₀ i
  · exact sub_ne_zero.mpr (Ne.symm (h₁ i))
private def idx (b : ι → Bool) : Option ι → Option (ι × Bool)
  | none => none
  | some i => some (i, b i)
private def base : ι → Bool := fun _ => false
section
variable [DecidableEq ι] {R : Type} [Ring R]
private def mat (R : Type) [Ring R] (b : ι → Bool) : Matrix (Option ι) (Option ι) R :=
  Matrix.of fun i j => if i.elim false b then
    (if none = j then 1 else 0) - (if i = j then 1 else 0)
  else (if i = j then 1 else 0)
private lemma mat_map (b : ι → Bool) :
    (mat ℤ b).map (Int.castRingHom R) = mat R b := by
  ext
  simp only [Matrix.map_apply, mat, Matrix.of_apply]
  split_ifs <;> simp
variable [Fintype ι]
private lemma mat_mulVec (b : ι → Bool) (x : Option ι → R) (i : Option ι) :
    (mat R b).mulVec x i = if i.elim false b then x none - x i else x i := by
  cases h : i.elim false b <;>
    simp [mat, Matrix.mulVec, dotProduct, h, sub_mul, ite_mul, Finset.sum_sub_distrib]
private lemma mat_mul (b : ι → Bool) :
    mat ℤ b * mat ℤ b = 1 := by
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  ext i
  simp only [mat_mulVec]
  cases h : i.elim false b <;> simp
private def frame (b : ι → Bool) : (Matrix (Option ι) (Option ι) ℤ)ˣ :=
  ⟨_, _, mat_mul b, mat_mul b⟩
private lemma relation (z : ι → K) (b : ι → Bool) :
    ((frame b).val.map (Int.castRingHom K)).mulVec (a z ∘ idx b) = a z ∘ idx base := by
  rw [show (frame b).val = mat ℤ b from rfl, mat_map]
  funext i
  rw [mat_mulVec]
  cases i with
  | none => rfl
  | some i => cases h : b i <;> simp [idx, h, base, a]
end
private def chart (P : MvPolynomial (Option ι) ℚ) : MvPolynomial ι ℚ :=
  bind₁ (fun i => i.elim 1 X) P
private lemma aeval_chart [Algebra ℚ K] (P : MvPolynomial (Option ι) ℚ) (z : ι → K) :
    aeval z (chart P) = aeval (a z ∘ idx base) P := by
  rw [chart, aeval_bind₁]
  have : (fun i : Option ι => aeval z (i.elim 1 X : MvPolynomial ι ℚ)) = a z ∘ idx base := by
    funext i
    cases i <;> simp [idx, base, a]
  rw [this]
private lemma chart_ne {P : MvPolynomial (Option ι) ℚ} {d : ℕ}
    (hp : P ≠ 0) (hd : P.IsHomogeneous d) :
    chart P ≠ 0 := by
  intro h
  apply mul_ne_zero hp (X_ne_zero none)
  apply (hd.mul (isHomogeneous_X _ _)).eq_zero_of_forall_eval_eq_zero
  intro x
  rw [map_mul, eval_X, ← aeval_eq_eval]
  rcases eq_or_ne (x none) 0 with h₀|h₀
  · rw [h₀, mul_zero]
  let z (i : ι) := x (some i) / x none
  have hx : x none • (a z ∘ idx base) = x := by
    funext i
    cases i <;> simp [idx, base, a, z, mul_div_cancel₀ _ h₀]
  nth_rw 1 [← hx]
  rw [OAI.NumberTheory.ABC.Curve.aeval_smul hd, ← aeval_chart, h, map_zero, mul_zero, zero_mul]
variable [NumberField K]
private lemma radical_a (z : ι → K) :
    radical (a z) = mean (jointRad z) := by
  classical
  rw [radical_eq_mean]
  congr 1
  funext v
  unfold localRad jointRad
  refine if_congr ⟨fun h i => ?_, fun h => ?_⟩ rfl rfl
  · have ht := h (some (i, true)) none
    have hf := h (some (i, false)) none
    simp only [a, map_one] at ht hf
    exact ⟨hf, ht⟩
  · have hall : ∀ i, v.abv (a z i) = 1 := by
      rintro (_ | ⟨i, _|_⟩)
      · exact map_one _
      · exact (h i).1
      · exact (h i).2
    exact fun i j => (hall i).trans (hall j).symm
variable [Fintype ι]
private def sel (z : ι → K) (v : Place K) (i : ι) : Bool :=
  decide (v.abv (1 - z i) ≤ v.abv (z i))
private lemma hasMean_sel (z : ι → K) (i : ι) :
    HasMean (fun v => lam (a z) v (idx (sel z v) (some i)))
      (projectiveHeight (a z) + height ((1 - z i) / z i)) := by
  have eq : (fun v => lam (a z) v (idx (sel z v) (some i))) = fun v =>
      Real.log (v.abvMax (a z)) + Real.log (max (v.abv (1 - z i)) (v.abv (z i)))
        - Real.log (v.abv (z i)) - Real.log (v.abv (1 - z i)) := by
    funext v
    rw [lam, idx, sel]
    by_cases h : v.abv (1 - z i) ≤ v.abv (z i)
    · rw [decide_eq_true h, a, max_eq_right h]
      ring
    · rw [decide_eq_false h, a, max_eq_left (le_of_not_ge h)]
      ring
  rw [eq]
  simpa only [abv_place, sub_zero] using
    ((((OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (a z))).add
      (OAI.NumberTheory.ABC.hasMean_height_div (1 - z i) (z i))).sub (hasMean_log (z i))).sub
        (hasMean_log (1 - z i)))
private lemma mean_sel (z : ι → K) :
    mean (fun v => ∑ j, lam (a z) v (idx (sel z v) j)) =
      card (Option ι) * projectiveHeight (a z) + ∑ i, height ((1 - z i) / z i) := by
  simp_rw [Fintype.sum_option]
  rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul, one_mul, add_assoc]
  apply HasMean.eq
  refine (hasMean_lam (a z) none).add ?_
  simpa [Finset.sum_add_distrib] using
    hasMean_sum (s := Finset.univ) (fun i _ => hasMean_sel z i)
private lemma pair_height {z : ι → K} (h₀ : ∀ i, z i ≠ 0) :
    ∑ i, height (z i) ≤ card ι * Real.log 2 + ∑ i, height ((1 - z i) / z i) := by
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have heq : 1 + (1 - z i) / z i = (z i)⁻¹ := by field_simp [h₀]; ring
  simpa [heq] using height_add_le 1 ((1 - z i) / z i)
private lemma height_a (z : ι → K) :
    projectiveHeight (a z) ≤ card ι * Real.log 2 + 2 * ∑ i, height (z i) := by
  refine (projectiveHeight_le_affineHeight _).trans ((affineHeight_le_sum _).trans ?_)
  rw [Fintype.sum_option, a, height_one, zero_add, Fintype.sum_prod_type, Finset.mul_sum,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_bool, a, a, two_mul, ← add_assoc]
  exact add_le_add (by simpa using height_sub_le 1 (z i)) le_rfl
private lemma arith {η h H l n h' f R C B : ℝ}
    (ηpos : 0 < η) (H0 : 0 ≤ H) (l0 : 0 ≤ l) (B1 : 1 ≤ B)
    (comp₁ : h ≤ l + h') (comp₂ : H ≤ l + 2 * h) (factor : f ≤ n + η / 2)
    (bound : n * H + h' ≤ f * H + R + C * B) :
    (1 - η) * h ≤ R + (C + (1 + η / 2) * l) * B := by
  linear_combination comp₁ + (η / 2) * comp₂ + H * factor + bound +
    ((1 + η / 2) * l) * B1
open Filter in
private lemma exists_E (α γ : Type) [Fintype α] [Fintype γ] {η : ℝ} (hp : 0 < η) :
    ∃ E : ℕ, 10 * card α ≤ E ∧ factor α γ E ≤ card α + η / 2 := by
  simp only [factor, add_le_add_iff_left]
  exact ((eventually_ge_atTop _).and <|
    (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (by positivity)).exists
public theorem of_forms {deg} (forms : UniformFormsBound deg) : JointRadicalBound := by
  classical
  intro ι _ η hp
  cases isEmpty_or_nonempty ι
  · refine ⟨1, one_ne_zero, 0, ?_⟩
    intro z _ _ _
    simp [← radical_a, radical_nonneg]
  obtain ⟨E, hE, hf⟩ := exists_E (Option ι) (Option (ι × Bool)) hp
  obtain ⟨_, hforms⟩ := forms (Option ι) (ι → Bool)
  obtain ⟨P, hP, hd, bound⟩ := hforms _ idx base frame E hE
  refine ⟨chart P, chart_ne hP hd, ?_⟩
  obtain ⟨C, hC⟩ := bound
  refine ⟨C + (1 + η / 2) * (card ι * Real.log 2), ?_⟩
  intro z hz h₀ h₁
  rw [aeval_chart] at hz
  have h := hC (a z) hz (a_ne h₀ h₁) (relation z) (sel z)
  rw [mean_sel, radical_a] at h
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  simpa only [mul_one] using arith (C := C) (R := mean (jointRad z)) hp (projectiveHeight_nonneg _) (by positivity) (le_refl (1 : ℝ))
    (pair_height h₀) (height_a z) hf (by simpa only [mul_one] using h)
end JointRadicalBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms
end

open OAI.NumberTheory.Vojta.Unbounded.LinearForms

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun obs => JointRadicalBound.of_forms
    (uniformFormsBound_of_listObstruction JetCount.wittPolynomialBound ProbePlan.savingsBound obs)
