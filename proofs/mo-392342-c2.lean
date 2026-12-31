import OMAStatements.S_mo_392342_c2

namespace OMA.P_mo_392342_c2
open OMA.S_mo_392342_c2 Finset Bornology
open scoped BigOperators

variable {α : Type} [Fintype α]

lemma E_cons {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    𝔼 x, f x = 𝔼 a, 𝔼 g : Fin n → α, f (Fin.cons a g) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv fun _ => α) _ _ fun _ => rfl).symm

lemma E_bool (f : Bool → ℝ) : 𝔼 b, f b = (f true + f false) / 2 := by
  rw [Fintype.expect_eq_sum_div_card]; simp

lemma E_jensen [Nonempty α] {F : ℝ → ℝ} (hF : ConvexOn ℝ Set.univ F) (f : α → ℝ) :
    F (𝔼 a, f a) ≤ 𝔼 a, F (f a) := by
  simpa [centerMass, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using
    hF.map_centerMass_le (t := univ) (w := 1) (p := f) (by simp) (by simp [Fintype.card_pos]) (by simp)

noncomputable def L {d : ℕ} (ε : Fin d → Bool) (x : Fin d → ℝ) : ℝ := ∑ k, sgn (ε k) * x k

lemma L_flip {d : ℕ} (ε : Fin d → Bool) (x : Fin d → ℝ) : L εᶜ x = -L ε x := by
  have h (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]
  simp [L, h]

lemma moments : ∀ (d : ℕ) (x : Fin d → ℝ),
    𝔼 ε, L ε x ^ 2 = ∑ k, x k ^ 2 ∧ 𝔼 ε, L ε x ^ 4 ≤ 3 * (∑ k, x k ^ 2) ^ 2
  | 0, x => by simp [L]
  | d + 1, x => by
    obtain ⟨h2, h4⟩ := moments d (fun k => x k.succ)
    have hL (b g) : L (Fin.cons b g : Fin (d + 1) → Bool) x = sgn b * x 0 + L g (fun k => x k.succ) := by
      simp [L, Fin.sum_univ_succ]
    have e2 (y : ℝ) : ((x 0 + y) ^ 2 + (-x 0 + y) ^ 2) / 2 = x 0 ^ 2 + y ^ 2 := by ring
    have e4 (y : ℝ) : ((x 0 + y) ^ 4 + (-x 0 + y) ^ 4) / 2 = x 0 ^ 4 + 6 * x 0 ^ 2 * y ^ 2 + y ^ 4 := by
      ring
    rw [E_cons, E_cons, expect_comm,
      expect_comm _ _ fun a g => L (Fin.cons a g : Fin (d + 1) → Bool) x ^ 4]
    simp only [hL, E_bool]
    simp [sgn, Fin.sum_univ_succ, e2, e4, expect_add_distrib, ← mul_expect, h2]
    nlinarith [sq_nonneg (x 0 ^ 2)]

lemma khintchine {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) {g : (Fin d → Bool) → ℝ}
    (hg : ∀ ε, c + √3 * |L ε x.ofLp| ≤ g ε) : c + ‖x‖ ≤ 𝔼 ε, g ε := by
  refine le_trans ?_ (expect_le_expect fun ε _ => hg ε)
  rw [expect_add_distrib, Fintype.expect_const]
  gcongr
  obtain ⟨h2, h4⟩ := moments d x.ofLp
  rw [← EuclideanSpace.real_norm_sq_eq] at h2 h4
  rcases (norm_nonneg x).eq_or_lt with h | hs
  · rw [← h]; positivity
  · have key (y : ℝ) : 9 * ‖x‖ ^ 2 * y ^ 2 - y ^ 4 ≤ 6 * ‖x‖ ^ 3 * (√3 * |y|) := by
      have : 0 ≤ |y| * (|y| - √3 * ‖x‖) ^ 2 * (|y| + 2 * √3 * ‖x‖) := by positivity
      rw [← sq_abs y, ← (show Even 4 by decide).pow_abs y]
      linear_combination this + (2 * √3 * ‖x‖ ^ 3 * |y| - 3 * ‖x‖ ^ 2 * |y| ^ 2) *
        Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have := expect_le_expect (s := univ) fun ε _ => key (L ε x.ofLp)
    simp only [expect_sub_distrib, ← mul_expect, h2] at this ⊢
    refine le_of_mul_le_mul_left (a := 6 * ‖x‖ ^ 3) ?_ (by positivity)
    linarith

lemma two_point {F : ℝ → ℝ} (hm : Monotone F) (hF : ConvexOn ℝ Set.univ F) {A B P Q : ℝ}
    (hA : A ≤ P) (hB : B ≤ P) (hs : A + B ≤ P + Q) : F A + F B ≤ F P + F Q := by
  obtain ⟨a, b, ha, hb, hab, e⟩ := (Convex.mem_Icc (by linarith : A + B - P ≤ P)).1 ⟨by linarith, hA⟩
  have c1 := hF.2 (Set.mem_univ (A + B - P)) (Set.mem_univ P) ha hb hab
  have c2 := hF.2 (Set.mem_univ P) (Set.mem_univ (A + B - P)) ha hb hab
  have e2 : a * P + b * (A + B - P) = B := by linear_combination (A + B) * hab - e
  simp only [smul_eq_mul, e, e2] at c1 c2
  have := hm (show A + B - P ≤ Q by linarith)
  obtain rfl : b = 1 - a := by linarith
  linarith

lemma step {τ : Type} [Nonempty τ] {d : ℕ} {F : ℝ → ℝ} (hm : Monotone F)
    (hF : ConvexOn ℝ Set.univ F) (u : τ → ℝ) (s : τ → EuclideanSpace ℝ (Fin d))
    (hb : ∀ ε : Fin d → Bool, BddAbove (Set.range fun t => u t + √3 * L ε (s t).ofLp))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : LipschitzWith 1 φ) (h0 : φ 0 = 0) :
    𝔼 b, F (⨆ t, (u t + sgn b * φ (s t))) ≤
      𝔼 ε : Fin d → Bool, F (⨆ t, (u t + √3 * L ε (s t).ofLp)) := by
  have hφ1 (x y) : φ x - φ y ≤ ‖x - y‖ := by
    simpa using (Real.le_norm_self _).trans (hφ.norm_sub_le x y)
  have hφ0 (x) : |φ x| ≤ ‖x‖ := by simpa using hφ.norm_le_mul h0 x
  set Y : (Fin d → Bool) → ℝ := fun ε => ⨆ t, (u t + √3 * L ε (s t).ofLp)
  have hYt (ε t) : u t + √3 * L ε (s t).ofLp ≤ Y ε := le_ciSup (hb ε) t
  have hYt' (ε t) : u t - √3 * L ε (s t).ofLp ≤ Y εᶜ := by
    simpa [L_flip, ← sub_eq_add_neg] using hYt εᶜ t
  have hP1 (t) : u t + ‖s t‖ ≤ 𝔼 ε, max (Y ε) (Y εᶜ) := khintchine _ _ fun ε => by
    have := le_max_left (Y ε) (Y εᶜ)
    have := le_max_right (Y ε) (Y εᶜ)
    rcases abs_choice (L ε (s t).ofLp) with h | h <;> rw [h] <;> linarith [hYt ε t, hYt' ε t]
  have hS (t t') : u t + φ (s t) + (u t' - φ (s t')) ≤ 𝔼 ε, (Y ε + Y εᶜ) := by
    refine le_trans ?_ (khintchine (s t - s t') (u t + u t') fun ε => ?_)
    · linarith [hφ1 (s t) (s t')]
    · have e : L ε (s t - s t').ofLp = L ε (s t).ofLp - L ε (s t').ofLp := by simp [L, mul_sub]
      rcases abs_choice (L ε (s t - s t').ofLp) with h | h <;> rw [h, e] <;>
        linarith [hYt ε t, hYt' ε t', hYt ε t', hYt' ε t]
  have h1 := two_point hm hF (Q := 𝔼 ε, min (Y ε) (Y εᶜ))
    (show (⨆ t, (u t + φ (s t))) ≤ 𝔼 ε, max (Y ε) (Y εᶜ) from
      ciSup_le fun t => by linarith [hP1 t, le_abs_self (φ (s t)), hφ0 (s t)])
    (show (⨆ t, (u t - φ (s t))) ≤ _ from
      ciSup_le fun t => by linarith [hP1 t, neg_le_abs (φ (s t)), hφ0 (s t)])
    (ciSup_add_ciSup_le fun t t' => by simpa only [← expect_add_distrib, max_add_min] using hS t t')
  have h2 := E_jensen hF fun ε => max (Y ε) (Y εᶜ)
  have h3 := E_jensen hF fun ε => min (Y ε) (Y εᶜ)
  have e : 𝔼 ε, F (Y εᶜ) = 𝔼 ε, F (Y ε) :=
    Fintype.expect_bijective _ compl_bijective _ _ fun _ => rfl
  have h4 : 𝔼 ε, F (max (Y ε) (Y εᶜ)) + 𝔼 ε, F (min (Y ε) (Y εᶜ)) =
      𝔼 ε, F (Y ε) + 𝔼 ε, F (Y εᶜ) := by
    simp only [← expect_add_distrib, hm.map_max, hm.map_min, max_add_min]
  rw [E_bool]
  simp [sgn, ← sub_eq_add_neg]
  linarith

lemma bdd {X : Type} [PseudoMetricSpace X] [ProperSpace X] {T : Set X} (hT : IsBounded T) {f : X → ℝ}
    (hf : Continuous f) : BddAbove (Set.range fun t : T => f t) := by
  rw [← Set.image_eq_range]
  exact (hT.isCompact_closure.bddAbove_image hf.continuousOn).mono (Set.image_mono subset_closure)

lemma part1 {X : Type} [PseudoMetricSpace X] [ProperSpace X] {T : Set X} [Nonempty T]
    (hT : IsBounded T) {d : ℕ} {F : ℝ → ℝ} (hm : Monotone F) (hF : ConvexOn ℝ Set.univ F) (n : ℕ)
    (u : X → ℝ) (s : Fin n → X → EuclideanSpace ℝ (Fin d)) (hu : Continuous u)
    (hs : ∀ i, Continuous (s i)) (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (hφ : ∀ i, LipschitzWith 1 (φ i)) (h0 : ∀ i, φ i 0 = 0) :
    𝔼 ε : Fin n → Bool, F (⨆ t : T, (u t + ∑ i, sgn (ε i) * φ i (s i t))) ≤
      𝔼 ε : Fin n → Fin d → Bool, F (⨆ t : T, (u t + √3 * ∑ i, L (ε i) (s i t).ofLp)) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hc (i) := (hφ i).continuous
    rw [E_cons, E_cons, expect_comm]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine (expect_le_expect (g := fun g => 𝔼 η, F (⨆ t : T, (u t + √3 * L η (s 0 t).ofLp +
      ∑ i : Fin n, sgn (g i) * φ i.succ (s i.succ t)))) fun g _ => ?_).trans ?_
    · have := step hm hF (fun t : T => u t + ∑ i : Fin n, sgn (g i) * φ i.succ (s i.succ t))
        (fun t => s 0 t) (fun η => bdd hT (f := fun x => u x +
          ∑ i : Fin n, sgn (g i) * φ i.succ (s i.succ x) + √3 * L η (s 0 x).ofLp)
          (by unfold L; fun_prop)) (φ 0) (hφ 0) (h0 0)
      simpa only [add_comm, add_left_comm, add_assoc] using this
    · rw [expect_comm]
      refine expect_le_expect fun η _ => ?_
      refine (ih (fun x => u x + √3 * L η (s 0 x).ofLp) (fun i => s i.succ) (by unfold L; fun_prop)
        (fun i => hs _) (fun i => φ i.succ) (fun i => hφ _) (fun i => h0 _)).trans_eq ?_
      simp only [mul_add, add_assoc]

lemma part1' {n d : ℕ} (T : Set (Fin n → EuclideanSpace ℝ (Fin d))) (hT : IsBounded T)
    (hne : T.Nonempty) (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ∀ i, LipschitzWith 1 (φ i))
    (h0 : ∀ i, φ i 0 = 0) {F : ℝ → ℝ} (hm : Monotone F) (hF : ConvexOn ℝ Set.univ F) :
    𝔼 ε : Fin n → Bool, F (⨆ t : T, lhs φ ε t) ≤
      𝔼 ε : Fin n → Fin d → Bool, F (√3 * ⨆ t : T, rhs ε t) := by
  have := hne.to_subtype
  simp only [Real.mul_iSup_of_nonneg (Real.sqrt_nonneg 3)]
  simpa [lhs, rhs, L] using part1 hT hm hF n 0 (fun i x => x i) continuous_zero
    (fun i => continuous_apply i) φ hφ h0

lemma part2 {n d : ℕ} (T : Set (Fin n → EuclideanSpace ℝ (Fin d))) (hT : IsBounded T)
    (hne : T.Nonempty) (φ : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ∀ i, LipschitzWith 1 (φ i))
    (h0 : ∀ i, φ i 0 = 0) {F : ℝ → ℝ} (hm : MonotoneOn F (Set.Ici 0))
    (hF : ConvexOn ℝ (Set.Ici 0) F) :
    𝔼 ε : Fin n → Bool, F (1 / 2 * ⨆ t : T, |lhs φ ε t|) ≤
      𝔼 ε : Fin n → Fin d → Bool, F (√3 * |⨆ t : T, rhs ε t|) := by
  have := hne.to_subtype
  set G : ℝ → ℝ := fun x => F (max x 0)
  have hGm : Monotone G := fun x y h =>
    hm (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 h)
  have hGc : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have hx := le_max_right x 0
    have hy := le_max_right y 0
    refine le_trans (hm (le_max_right _ (0:ℝ)) (?_ : 0 ≤ a • max x 0 + b • max y 0)
      (max_le ?_ ?_)) (hF.2 hx hy ha hb hab) <;> simp only [smul_eq_mul]
    · positivity
    · gcongr <;> exact le_max_left _ _
    · positivity
  have p1 := part1' T hT hne φ hφ h0 hGm hGc
  have p2 := part1' T hT hne (-φ) (fun i => (hφ i).neg) (by simp [h0]) hGm hGc
  simp only [show ∀ ε t, lhs (-φ) ε t = -lhs (d := d) φ ε t by simp [lhs]] at p2
  have hr : 𝔼 ε : Fin n → Fin d → Bool, G (√3 * ⨆ t : T, rhs ε t) ≤
      𝔼 ε : Fin n → Fin d → Bool, F (√3 * |⨆ t : T, rhs ε t|) :=
    expect_le_expect fun ε _ => hm (le_max_right _ (0:ℝ))
      (by positivity : 0 ≤ √3 * |⨆ t : T, rhs ε t|)
      (max_le (by gcongr; exact le_abs_self _) (by positivity))
  have hl : 𝔼 ε : Fin n → Bool, F (1 / 2 * ⨆ t : T, |lhs φ ε t|) ≤
      𝔼 ε, (1 / 2 * G (⨆ t : T, lhs φ ε t) + 1 / 2 * G (⨆ t : T, -lhs φ ε t)) := by
    refine expect_le_expect fun ε _ => ?_
    have b : Continuous (lhs (d := d) φ ε) := by
      have := fun i => (hφ i).continuous
      unfold lhs; fun_prop
    have h00 : 0 ≤ ⨆ t : T, |lhs φ ε t| := Real.iSup_nonneg fun t => abs_nonneg _
    have hx := le_max_right (⨆ t : T, lhs φ ε t) 0
    have hy := le_max_right (⨆ t : T, -lhs φ ε t) 0
    have hsup : (⨆ t : T, |lhs φ ε t|) ≤
        max (⨆ t : T, lhs φ ε t) 0 + max (⨆ t : T, -lhs φ ε t) 0 := by
      refine ciSup_le fun t => ?_
      have c1 := le_ciSup (bdd hT b) t
      have c2 := le_ciSup (bdd hT (f := (-lhs φ ε ·)) b.neg) t
      have := le_max_left (⨆ t : T, lhs φ ε t) 0
      have := le_max_left (⨆ t : T, -lhs φ ε t) 0
      rcases abs_choice (lhs φ ε t) with h | h <;> rw [h] <;> linarith
    have hc := hF.2 hx hy one_half_pos.le one_half_pos.le (add_halves 1)
    simp only [smul_eq_mul] at hc
    refine le_trans (hm (by positivity : (0:ℝ) ≤ _) (by positivity : (0:ℝ) ≤ _) ?_) hc
    linarith
  simp only [expect_add_distrib, ← mul_expect] at hl
  linarith

end OMA.P_mo_392342_c2

open OMA.S_mo_392342_c2 OMA.P_mo_392342_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_392342_c2.main := by
  intro n d T hT hne φ hφ h0
  refine ⟨fun F hm hF => ?_, fun F _ hm hF => ?_⟩
  · simpa [Fintype.expect_eq_sum_div_card, ← pow_mul, mul_comm d] using part1' T hT hne φ hφ h0 hm hF
  · simpa [Fintype.expect_eq_sum_div_card, ← pow_mul, mul_comm d] using part2 T hT hne φ hφ h0 hm hF
