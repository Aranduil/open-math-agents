import OMAStatements.S_mo_357708_c2

section
open OMA.S_mo_357708_c2

private lemma simple_unique_scalar
    (A : Type) [NonAssocCommRing A] [Module ℝ A] [FiniteDimensional ℝ A]
    (b₁ b₂ : LinearMap.BilinForm ℝ A)
    (hS : IsSimpleAlg A)
    (hb₁ : IsAssocInner (· * ·) b₁)
    (hb₂ : IsAssocInner (· * ·) b₂) :
    ∃! c : ℝ, 0 < c ∧ ∀ x y : A, b₂ x y = c * b₁ x y := by
  have := hS.1
  have pos := hb₁.2.1
  have hnd : b₁.Nondegenerate := by
    constructor <;> exact fun x h => by_contra fun hx => (pos x hx).ne' (h x)
  let T := b₂.symmCompOfNondegenerate b₁ hnd
  have hT x y : b₁ (T x) y = b₂ x y := b₂.symmCompOfNondegenerate_left_apply hnd y x
  let core : InnerProductSpace.Core ℝ A :=
    { inner := (b₁ · ·)
      conj_inner_symm := fun x y => hb₁.1 y x
      re_inner_nonneg := fun x =>
        (eq_or_ne x 0).elim (fun h => by simp [h]) fun h => (pos x h).le
      definite := fun x hx => by_contra fun h => (pos x h).ne' hx
      add_left := by simp
      smul_left := by simp }
  let := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ A := .ofCore core.toCore
  have hsym : T.IsSymmetric := fun x y => show b₁ (T x) y = b₁ x (T y) by
    rw [hT, hb₁.1 x, hT, hb₂.1]
  have ⟨v, hv⟩ := hsym.hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  have ⟨c, hc⟩ : ∃ c : ℝ, T v = c • v := ⟨_, hv.apply_eq_smul⟩
  have h0 := LinearMap.ker_eq_top.1 ((hS.2 (LinearMap.ker (b₂ - c • b₁)) fun a x hx => by
    ext y
    simpa [hb₁.2.2 a, hb₂.2.2 a] using LinearMap.congr_fun hx (a * y)).resolve_left
    ((Submodule.ne_bot_iff _).2 ⟨v, by ext; simp [← hT, hc], hv.2⟩))
  have h (x y : A) : b₂ x y = c * b₁ x y := by
    simpa [sub_eq_zero] using LinearMap.congr_fun₂ h0 x y
  have := pos v hv.2
  exact ⟨c, ⟨pos_of_mul_pos_left (h v v ▸ hb₂.2.1 v hv.2) this.le, h⟩,
    fun d hd => mul_right_cancel₀ this.ne' ((hd.2 v v).symm.trans (h v v))⟩

theorem OMA.solution : type_of% @OMA.S_mo_357708_c2.main := by
  refine ⟨fun A _ _ _ _ _ _ => simple_unique_scalar A,
    fun A B _ _ _ _ _ _ _ _ _ _ _ _ bA bB hSA hSB hbA hbB => ?_⟩
  have := hSA.1
  have := hSB.1
  have ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  have ⟨b₀, hb₀⟩ := exists_ne (0 : B)
  let F (p q : ℝ) := p • bA.comp (.fst ℝ A B) (.fst ℝ A B) + q • bB.comp (.snd ℝ A B) (.snd ℝ A B)
  have hw (b : LinearMap.BilinForm ℝ (A × B)) (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
      (h : ∀ x y, b x y = p * bA x.1 y.1 + q * bB x.2 y.2) : IsAssocInner prodMul b := by
    refine ⟨fun x y => by rw [h, h y, hbA.1, hbB.1 x.2], fun x hx => ?_,
      fun x y z => by simp [h, prodMul, hbA.2.2, hbB.2.2]⟩
    rw [h]
    by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0 <;>
      simp_all [Prod.ext_iff, add_pos, hbA.2.1, hbB.2.1]
  have key (b : LinearMap.BilinForm ℝ (A × B)) (hb : IsAssocInner prodMul b) :
      (∀ a b', b (a, 0) (0, b') = 0) ∧ ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
        ∀ x y, b x y = p * bA x.1 y.1 + q * bB x.2 y.2 := by
    have o (a : A) (b' : B) : b (a, 0) (0, b') = 0 := by
      simpa [prodMul, Prod.mk_zero_zero] using hb.2.2 (1, 0) (a, 0) (0, b')
    have ⟨p, ⟨hp, h1⟩, _⟩ := simple_unique_scalar A bA (b.comp (.inl ℝ A B) (.inl ℝ A B)) hSA hbA
      ⟨fun x y => hb.1 _ _, fun x hx => hb.2.1 _ (by simpa using hx), fun x y z => by
        simpa [prodMul] using hb.2.2 (x, 0) (y, 0) (z, 0)⟩
    have ⟨q, ⟨hq, h2⟩, _⟩ := simple_unique_scalar B bB (b.comp (.inr ℝ A B) (.inr ℝ A B)) hSB hbB
      ⟨fun x y => hb.1 _ _, fun x hx => hb.2.1 _ (by simpa using hx), fun x y z => by
        simpa [prodMul] using hb.2.2 (0, x) (0, y) (0, z)⟩
    refine ⟨o, p, q, hp, hq, LinearMap.congr_fun₂ (show b = F p q from ?_)⟩
    ext x y
    · simpa [F] using h1 x y
    · simpa [F] using o x y
    · simpa [F, hb.1 (0, x)] using o y x
    · simpa [F] using h2 x y
  refine ⟨fun b => ⟨fun hb => (key b hb).2, fun ⟨p, q, hp, hq, h⟩ => hw b p q hp hq h⟩,
    fun b hb => ⟨(key b hb).1, ?_⟩, fun b a₀ b₀ ha₀ hb₀ hb hA hB => ?_,
    F 1 2, hw _ 1 2 one_pos two_pos fun _ _ => rfl, fun ⟨c, hc⟩ => ?_⟩
  · have ⟨p, q, hp, hq, h⟩ := (key b hb).2
    refine ⟨(p, q), ⟨hp, hq, h⟩, fun ⟨p', q'⟩ ⟨_, _, h'⟩ => ?_⟩
    have h1 := h' (a₀, 0) (a₀, 0)
    have h2 := h' (0, b₀) (0, b₀)
    simp [h, (hbA.2.1 a₀ ha₀).ne', (hbB.2.1 b₀ hb₀).ne'] at h1 h2
    rw [h1, h2]
  · have ⟨p, q, _, _, h⟩ := (key b hb).2
    simp [h, (hbA.2.1 a₀ ha₀).ne', (hbB.2.1 b₀ hb₀).ne'] at hA hB
    simpa [hA, hB] using h
  · have h1 := hc (a₀, 0) (a₀, 0)
    have h2 := hc (0, b₀) (0, b₀)
    simp [F, (hbA.2.1 a₀ ha₀).ne', (hbB.2.1 b₀ hb₀).ne'] at h1 h2
    linarith

end
