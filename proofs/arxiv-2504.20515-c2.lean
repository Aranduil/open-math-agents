import OMAStatements.S_arxiv_2504_20515_c2
import Mathlib

/-!
Proof of the Dragovic-Gajic-Jovanovic conjecture. Plan.

* `exists_frame`: an orthonormal basis of planes `e b, f b` and lines `e b` in which the skew matrix is block
  diagonal, with `A e = a f`, `A f = -a e`.
* In the shifted momentum `p - A γ / 2` the twisted form is canonical (`Frame.twisted_coord`). Each block has the
  invariants `r = |x|²`, `s = ⟨x, y⟩`, `t = |y|²` and the angular momentum `L`.
* The integrals are the `L b` of the planes and the weighted forms
  `½ ∑ w b d (r b t d + r d t b - 2 s b s d) + ∑ u b r b`. Two such forms commute if the weights satisfy two
  algebraic identities (`quad_comm`). The weights `W`, `U` of Section `Weights` satisfy them, for all values
  of the `a b`, with repetitions allowed.
* Independence holds where a polynomial `Frame.disc` does not vanish; one good point is given by
  `exists_rank`, and density follows from a line through that point and a retraction to the phase space.
-/

open scoped ContDiff
namespace U4
open OMA.S_arxiv_2504_20515_c2
theorem mulVec_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A)
    (x y : Fin n → ℝ) : A.mulVec x ⬝ᵥ y = -(x ⬝ᵥ A.mulVec y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec, neg_dotProduct,
    neg_neg]

section Spectral
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthogonal family of blocks (planes `e b, f b` or lines `e b`) that spans `S`. -/
structure Blocks (T : E →ₗ[ℝ] E) (S : Submodule ℝ E) (β : Type) [Fintype β] [DecidableEq β] where
  e : β → E
  f : β → E
  pl : β → Prop
  a : β → ℝ
  eS : ∀ b, e b ∈ S
  fS : ∀ b, f b ∈ S
  ee : ∀ b, ⟪e b, e b⟫_ℝ = 1
  ee' : ∀ b c, b ≠ c → ⟪e b, e c⟫_ℝ = 0
  ef : ∀ b c, ⟪e b, f c⟫_ℝ = 0
  ff : ∀ b, pl b → ⟪f b, f b⟫_ℝ = 1
  ff' : ∀ b c, b ≠ c → ⟪f b, f c⟫_ℝ = 0
  fn : ∀ b, ¬ pl b → f b = 0
  ae : ∀ b, T (e b) = a b • f b
  af : ∀ b, T (f b) = -(a b • e b)
  ex : ∀ x ∈ S, x = ∑ b, (⟪e b, x⟫_ℝ • e b + ⟪f b, x⟫_ℝ • f b)

/-- Adding one block. -/
theorem Blocks.cons {T : E →ₗ[ℝ] E} {S S' : Submodule ℝ E} {β : Type} [Fintype β] [DecidableEq β]
    (B : Blocks T S' β) (v w : E) (p : Prop) (α : ℝ) (hle : S' ≤ S) (hv : v ∈ S) (hw : w ∈ S)
    (hvv : ⟪v, v⟫_ℝ = 1) (hvw : ⟪v, w⟫_ℝ = 0) (hww : p → ⟪w, w⟫_ℝ = 1) (hw0 : ¬ p → w = 0)
    (hSv : ∀ x ∈ S', ⟪v, x⟫_ℝ = 0) (hSw : ∀ x ∈ S', ⟪w, x⟫_ℝ = 0)
    (hTv : T v = α • w) (hTw : T w = -(α • v))
    (hS : ∀ x ∈ S, x - (⟪v, x⟫_ℝ • v + ⟪w, x⟫_ℝ • w) ∈ S') :
    Nonempty (Blocks T S (Option β)) := by
  have hSv' : ∀ x ∈ S', ⟪x, v⟫_ℝ = 0 := fun x hx => by rw [real_inner_comm]; exact hSv x hx
  have hSw' : ∀ x ∈ S', ⟪x, w⟫_ℝ = 0 := fun x hx => by rw [real_inner_comm]; exact hSw x hx
  refine ⟨{
    e := fun o => o.elim v B.e
    f := fun o => o.elim w B.f
    pl := fun o => o.elim p B.pl
    a := fun o => o.elim α B.a
    eS := ?_, fS := ?_, ee := ?_, ee' := ?_, ef := ?_, ff := ?_, ff' := ?_, fn := ?_, ae := ?_,
    af := ?_, ex := ?_ }⟩
  · rintro (_ | b)
    · exact hv
    · exact hle (B.eS b)
  · rintro (_ | b)
    · exact hw
    · exact hle (B.fS b)
  · rintro (_ | b)
    · exact hvv
    · exact B.ee b
  · rintro (_ | b) (_ | c) h
    · exact absurd rfl h
    · exact hSv _ (B.eS c)
    · exact hSv' _ (B.eS b)
    · exact B.ee' b c (fun h' => h (by rw [h']))
  · rintro (_ | b) (_ | c)
    · exact hvw
    · exact hSv _ (B.fS c)
    · exact hSw' _ (B.eS b)
    · exact B.ef b c
  · rintro (_ | b) h
    · exact hww h
    · exact B.ff b h
  · rintro (_ | b) (_ | c) h
    · exact absurd rfl h
    · exact hSw _ (B.fS c)
    · exact hSw' _ (B.fS b)
    · exact B.ff' b c (fun h' => h (by rw [h']))
  · rintro (_ | b) h
    · exact hw0 h
    · exact B.fn b h
  · rintro (_ | b)
    · exact hTv
    · exact B.ae b
  · rintro (_ | b)
    · exact hTw
    · exact B.af b
  · intro x hx
    have h := B.ex _ (hS x hx)
    have h1 : ∀ b, ⟪B.e b, x - (⟪v, x⟫_ℝ • v + ⟪w, x⟫_ℝ • w)⟫_ℝ = ⟪B.e b, x⟫_ℝ := fun b => by
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hSv' _ (B.eS b),
        hSw' _ (B.eS b)]
      ring
    have h2 : ∀ b, ⟪B.f b, x - (⟪v, x⟫_ℝ • v + ⟪w, x⟫_ℝ • w)⟫_ℝ = ⟪B.f b, x⟫_ℝ := fun b => by
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hSv' _ (B.fS b),
        hSw' _ (B.fS b)]
      ring
    simp only [h1, h2] at h
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [← h]
    abel

theorem exists_blocks [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : ∀ x y, ⟪T x, y⟫_ℝ = -⟪x, T y⟫_ℝ) :
    ∀ (k : ℕ) (S : Submodule ℝ E), Module.finrank ℝ S ≤ k → (∀ x ∈ S, T x ∈ S) →
      ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β), Nonempty (Blocks T S β) := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    have h0 : S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hS)
    subst h0
    refine ⟨Empty, inferInstance, inferInstance, ⟨{
      e := fun b => b.elim, f := fun b => b.elim, pl := fun b => b.elim, a := fun b => b.elim
      eS := fun b => b.elim, fS := fun b => b.elim, ee := fun b => b.elim
      ee' := fun b => b.elim, ef := fun b => b.elim, ff := fun b => b.elim
      ff' := fun b => b.elim, fn := fun b => b.elim, ae := fun b => b.elim
      af := fun b => b.elim
      ex := fun x hx => by simpa using hx }⟩⟩
  | succ k ih =>
    intro S hS hTS
    by_cases h0 : S = ⊥
    · exact ih S (by rw [h0]; simp) hTS
    have hnt : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr h0
    have hTx : ∀ x, ⟪x, T x⟫_ℝ = 0 := fun x => by
      have h := hT x x
      rw [real_inner_comm] at h
      linarith
    -- an eigenvector of `T ^ 2` in `S`
    obtain ⟨v, hv, hvv, l, hl⟩ : ∃ v ∈ S, ⟪v, v⟫_ℝ = 1 ∧ ∃ l : ℝ, T (T v) = l • v := by
      let R : S →ₗ[ℝ] S := (T ∘ₗ T).restrict (fun x hx => hTS _ (hTS x hx))
      have hR : R.IsSymmetric := by
        intro x y
        change ⟪T (T (x : E)), (y : E)⟫_ℝ = ⟪(x : E), T (T (y : E))⟫_ℝ
        rw [hT, hT, neg_neg]
      obtain ⟨l, hev⟩ : ∃ l : ℝ, Module.End.HasEigenvalue R l :=
        ⟨_, hR.hasEigenvalue_iSup_of_finiteDimensional⟩
      obtain ⟨u, hu⟩ := hev.exists_hasEigenvector
      have hu1 := hu.apply_eq_smul
      have hu2 : (u : E) ≠ 0 := fun h => hu.2 (Subtype.ext h)
      refine ⟨‖(u : E)‖⁻¹ • (u : E), S.smul_mem _ u.2, ?_, l, ?_⟩
      · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
        have : ‖(u : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hu2
        simp only [conj_trivial]
        field_simp
      · have h3 := congrArg (Subtype.val) hu1
        change T (T (u : E)) = l • (u : E) at h3
        rw [map_smul, map_smul, h3, smul_comm]
    have hlt : ∀ S' : Submodule ℝ E, S' ≤ S → (∀ x ∈ S', ⟪v, x⟫_ℝ = 0) →
        Module.finrank ℝ S' ≤ k := by
      intro S' hle hSv
      have h1 : S' < S := lt_of_le_of_ne hle (fun h => by
        have := hSv v (h ▸ hv)
        rw [hvv] at this
        exact one_ne_zero this)
      have := Submodule.finrank_lt_finrank_of_lt h1
      omega
    by_cases hTv : T v = 0
    · let S' : Submodule ℝ E := S ⊓ (ℝ ∙ v)ᗮ
      have hm : ∀ x, x ∈ S' ↔ x ∈ S ∧ ⟪v, x⟫_ℝ = 0 := fun x => by
        rw [Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
      obtain ⟨β, i1, i2, ⟨B⟩⟩ := ih S' (hlt S' inf_le_left (fun x hx => ((hm x).1 hx).2))
        (fun x hx => (hm _).2 ⟨hTS x ((hm x).1 hx).1, by
          have := hT v x
          rw [hTv, inner_zero_left] at this
          linarith⟩)
      refine ⟨Option β, inferInstance, inferInstance, B.cons v 0 False 0 inf_le_left hv S.zero_mem hvv
        (inner_zero_right v) (fun h => h.elim) (fun _ => rfl) (fun x hx => ((hm x).1 hx).2)
        (fun x _ => inner_zero_left _) (by rw [hTv, smul_zero]) (by simp) (fun x hx => ?_)⟩
      rw [hm]
      refine ⟨S.sub_mem hx (S.add_mem (S.smul_mem _ hv) (by simp)), ?_⟩
      rw [inner_sub_right, inner_add_right, inner_smul_right, hvv]
      simp
    · have hn : ‖T v‖ ≠ 0 := norm_ne_zero_iff.mpr hTv
      let α : ℝ := ‖T v‖
      let w : E := α⁻¹ • T v
      have hvw : ⟪v, w⟫_ℝ = 0 := by
        rw [inner_smul_right, hTx, mul_zero]
      have hww : ⟪w, w⟫_ℝ = 1 := by
        rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
        simp only [conj_trivial, α]
        field_simp
      have hTv' : T v = α • w := by
        simp only [w, smul_smul]
        rw [mul_inv_cancel₀ hn, one_smul]
      have hl' : l = -(α * α) := by
        have h1 := hT (T v) v
        rw [hl, inner_smul_left, hvv, real_inner_self_eq_norm_sq] at h1
        simp only [conj_trivial, mul_one] at h1
        rw [h1]
        ring
      have hTw : T w = -(α • v) := by
        simp only [w]
        rw [map_smul, hl, hl', smul_smul, ← neg_smul]
        congr 1
        have : α ≠ 0 := hn
        field_simp
      have hw : w ∈ S := S.smul_mem _ (hTS v hv)
      let S' : Submodule ℝ E := S ⊓ ((ℝ ∙ v)ᗮ ⊓ (ℝ ∙ w)ᗮ)
      have hm : ∀ x, x ∈ S' ↔ x ∈ S ∧ ⟪v, x⟫_ℝ = 0 ∧ ⟪w, x⟫_ℝ = 0 := fun x => by
        rw [Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right,
          Submodule.mem_orthogonal_singleton_iff_inner_right]
      obtain ⟨β, i1, i2, ⟨B⟩⟩ := ih S' (hlt S' inf_le_left (fun x hx => ((hm x).1 hx).2.1))
        (fun x hx => by
          obtain ⟨h1, h2, h3⟩ := (hm x).1 hx
          refine (hm _).2 ⟨hTS x h1, ?_, ?_⟩
          · have := hT v x
            rw [hTv', inner_smul_left, h3] at this
            simp only [mul_zero] at this
            linarith
          · have := hT w x
            rw [hTw, inner_neg_left, inner_smul_left, h2] at this
            simp only [mul_zero] at this
            linarith)
      refine ⟨Option β, inferInstance, inferInstance, B.cons v w True α inf_le_left hv hw hvv
        hvw (fun _ => hww) (fun h => (h trivial).elim) (fun x hx => ((hm x).1 hx).2.1)
        (fun x hx => ((hm x).1 hx).2.2) hTv' hTw (fun x hx => ?_)⟩
      rw [hm]
      have hwv : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvw
      refine ⟨S.sub_mem hx (S.add_mem (S.smul_mem _ hv) (S.smul_mem _ hw)), ?_, ?_⟩
      · rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hvv, hvw]
        ring
      · rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, hww, hwv]
        ring

end Spectral

/-- The normal form of a skew-symmetric matrix, in coordinates: an orthonormal basis of `ℝⁿ` made of planes
`e b, f b` (where `pl b` holds) and lines `e b` (where `f b = 0`). -/
structure Frame {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (β : Type) [Fintype β] [DecidableEq β] where
  e : β → Fin n → ℝ
  f : β → Fin n → ℝ
  pl : β → Prop
  a : β → ℝ
  ee : ∀ b, e b ⬝ᵥ e b = 1
  ee' : ∀ b c, b ≠ c → e b ⬝ᵥ e c = 0
  ef : ∀ b c, e b ⬝ᵥ f c = 0
  ff : ∀ b, pl b → f b ⬝ᵥ f b = 1
  ff' : ∀ b c, b ≠ c → f b ⬝ᵥ f c = 0
  fn : ∀ b, ¬ pl b → f b = 0
  ae : ∀ b, A.mulVec (e b) = a b • f b
  af : ∀ b, A.mulVec (f b) = -(a b • e b)
  ex : ∀ x, x = ∑ b, ((e b ⬝ᵥ x) • e b + (f b ⬝ᵥ x) • f b)

theorem exists_frame {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β), Nonempty (Frame A β) := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin A
  have hi : ∀ x y : EuclideanSpace ℝ (Fin n), inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  have hTa : ∀ x, (T x).ofLp = A.mulVec x.ofLp := fun x => rfl
  have hT : ∀ x y, inner ℝ (T x) y = -inner ℝ x (T y) := fun x y => by
    rw [hi, hi, hTa, hTa, mulVec_skew hA]
  obtain ⟨β, i1, i2, ⟨B⟩⟩ := exists_blocks hT _ ⊤ le_rfl (fun x _ => Submodule.mem_top)
  refine ⟨β, i1, i2, ⟨{
    e := fun b => (B.e b).ofLp, f := fun b => (B.f b).ofLp, pl := B.pl, a := B.a
    ee := fun b => by rw [← hi]; exact B.ee b
    ee' := fun b c h => by rw [← hi]; exact B.ee' b c h
    ef := fun b c => by rw [← hi]; exact B.ef b c
    ff := fun b h => by rw [← hi]; exact B.ff b h
    ff' := fun b c h => by rw [← hi]; exact B.ff' b c h
    fn := fun b h => by rw [B.fn b h]; rfl
    ae := fun b => by rw [← hTa, B.ae b]; rfl
    af := fun b => by rw [← hTa, B.af b]; rfl
    ex := fun x => ?_ }⟩⟩
  have h := congrArg WithLp.ofLp (B.ex (WithLp.toLp 2 x) Submodule.mem_top)
  simp only [hi, WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul] at h
  exact h

section Scalars
variable {β : Type} [Fintype β]

theorem sum2_zero (F : β → β → ℝ) (h : ∀ b c, F b c + F c b = 0) : ∑ b, ∑ c, F b c = 0 := by
  have h1 : ∑ b, ∑ c, F c b = ∑ b, ∑ c, F b c := Finset.sum_comm
  have h2 : ∑ b, ∑ c, (F b c + F c b) = 0 :=
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => h b c
  simp only [Finset.sum_add_distrib] at h2
  rw [h1] at h2
  linarith

theorem sum3_zero (F : β → β → β → ℝ)
    (h : ∀ b c d, F b c d + F b d c + F c b d + F c d b + F d b c + F d c b = 0) :
    ∑ b, ∑ c, ∑ d, F b c d = 0 := by
  have inn : ∀ G : β → β → β → ℝ, ∑ b, ∑ c, ∑ d, G b d c = ∑ b, ∑ c, ∑ d, G b c d := fun G =>
    Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have out : ∀ G : β → β → β → ℝ, ∑ b, ∑ c, ∑ d, G c b d = ∑ b, ∑ c, ∑ d, G b c d := fun G =>
    Finset.sum_comm
  have h2 : ∑ b, ∑ c, ∑ d,
      (F b c d + F b d c + F c b d + F c d b + F d b c + F d c b) = 0 :=
    Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => h b c d
  simp only [Finset.sum_add_distrib] at h2
  have e1 := inn F
  have e2 := out F
  have e3 : ∑ b, ∑ c, ∑ d, F c d b = ∑ b, ∑ c, ∑ d, F b c d := by
    rw [out (fun b c d => F b d c), inn F]
  have e4 : ∑ b, ∑ c, ∑ d, F d b c = ∑ b, ∑ c, ∑ d, F b c d := by
    rw [inn (fun b c d => F c b d), out F]
  have e5 : ∑ b, ∑ c, ∑ d, F d c b = ∑ b, ∑ c, ∑ d, F b c d := by
    rw [out (fun b c d => F d b c), e4]
  rw [e1, e2, e3, e4, e5] at h2
  linarith

/-- The quadratic form with weights `w`, `u` in the block invariants `r, s, t`. -/
noncomputable def quad (w : β → β → ℝ) (u r s t : β → ℝ) : ℝ :=
  2⁻¹ * ∑ b, ∑ d, w b d * (r b * t d + r d * t b - 2 * s b * s d) + ∑ b, u b * r b

/-- Its derivative when `r, s, t` move with velocities `r', s', t'`. -/
noncomputable def dquad (w : β → β → ℝ) (u r s t r' s' t' : β → ℝ) : ℝ :=
  ∑ b, ∑ d, w b d * (r' b * t d + t' b * r d - 2 * s' b * s d) + ∑ b, u b * r' b

theorem hasDerivAt_quad {w : β → β → ℝ} (hw : ∀ b d, w b d = w d b) (u : β → ℝ)
    {r s t : ℝ → β → ℝ} {r' s' t' : β → ℝ} {x : ℝ} (hr : ∀ b, HasDerivAt (fun y => r y b) (r' b) x)
    (hs : ∀ b, HasDerivAt (fun y => s y b) (s' b) x) (ht : ∀ b, HasDerivAt (fun y => t y b) (t' b) x) :
    HasDerivAt (fun y => quad w u (r y) (s y) (t y))
      (dquad w u (r x) (s x) (t x) r' s' t') x := by
  have h1 : HasDerivAt (fun y => quad w u (r y) (s y) (t y))
      (2⁻¹ * ∑ b, ∑ d, w b d * ((r' b * t x d + r x b * t' d) + (r' d * t x b + r x d * t' b) -
        ((2 * s' b) * s x d + (2 * s x b) * s' d)) + ∑ b, u b * r' b) x := by
    unfold quad
    refine HasDerivAt.add (HasDerivAt.const_mul _ ?_) ?_
    · refine HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun d _ => HasDerivAt.const_mul _ ?_
      exact (((hr b).mul (ht d)).add ((hr d).mul (ht b))).sub (((hs b).const_mul 2).mul (hs d))
    · exact HasDerivAt.fun_sum fun b _ => (hr b).const_mul _
  convert h1 using 1
  unfold dquad
  congr 1
  have h2 : ∑ b, ∑ d, w b d * (r' b * t x d + t' b * r x d - 2 * s' b * s x d) =
      ∑ b, ∑ d, w b d * (r' d * t x b + t' d * r x b - 2 * s' d * s x b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by rw [hw d b]
  have h3 : ∑ b, ∑ d, w b d * ((r' b * t x d + r x b * t' d) + (r' d * t x b + r x d * t' b) -
        ((2 * s' b) * s x d + (2 * s x b) * s' d)) =
      ∑ b, ∑ d, w b d * (r' b * t x d + t' b * r x d - 2 * s' b * s x d) +
      ∑ b, ∑ d, w b d * (r' d * t x b + t' d * r x b - 2 * s' d * s x b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [h3, ← h2]
  ring

/-- The commutation identity: two weighted forms are in involution as soon as the weights satisfy the
two algebraic conditions `h1` and `h2`. -/
theorem quad_comm {w w' : β → β → ℝ} {u u' : β → ℝ} (r s t : β → ℝ) (μ : ℝ)
    (hw : ∀ b d, w b d = w d b) (hw' : ∀ b d, w' b d = w' d b)
    (h1 : ∀ b c d, w b c * w' b d - w b d * w' b c + w c d * w' b c - w b c * w' c d
      + w b d * w' c d - w c d * w' b d = 0)
    (h2 : ∀ b d, w b d * (u' b - u' d) = w' b d * (u b - u d)) (α B γ : β → ℝ)
    (hα : ∀ b, α b = -2 * ∑ c, w b c * s c) (hB : ∀ b, B b = 2 * ∑ c, w b c * r c)
    (hγ : ∀ b, γ b = -2 * ∑ c, w b c * t c - 2 * u b + μ) :
    dquad w' u' r s t (fun b => 2 * (α b * r b + B b * s b)) (fun b => B b * t b + γ b * r b)
      (fun b => 2 * (γ b * s b - α b * t b)) = 0 := by
  unfold dquad
  have e1 : ∀ b d, w' b d * (2 * (α b * r b + B b * s b) * t d + 2 * (γ b * s b - α b * t b) * r d
      - 2 * (B b * t b + γ b * r b) * s d) =
      ∑ c, w' b d * w b c * (4 * ((r c * s b - s c * r b) * t d + (s c * t b - t c * s b) * r d
        - (r c * t b - t c * r b) * s d)) + w' b d * (2 * (μ - 2 * u b) * (s b * r d - r b * s d)) := by
    intro b d
    have e2 : ∑ c, w' b d * w b c * (4 * ((r c * s b - s c * r b) * t d + (s c * t b - t c * s b) * r d
        - (r c * t b - t c * r b) * s d)) =
        w' b d * 4 * ((s b * t d - t b * s d) * ∑ c, w b c * r c
          + (t b * r d - r b * t d) * ∑ c, w b c * s c
          + (r b * s d - s b * r d) * ∑ c, w b c * t c) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [e2, hα, hB, hγ]
    ring
  simp only [e1, Finset.sum_add_distrib]
  have e3 : ∑ b, ∑ d, ∑ c, w' b d * w b c * (4 * ((r c * s b - s c * r b) * t d
      + (s c * t b - t c * s b) * r d - (r c * t b - t c * r b) * s d)) = 0 := by
    apply sum3_zero (fun b d c => w' b d * w b c * (4 * ((r c * s b - s c * r b) * t d
      + (s c * t b - t c * s b) * r d - (r c * t b - t c * r b) * s d)))
    intro b d c
    have h := h1 b c d
    rw [hw d b, hw c b, hw d c, hw' d b, hw' c b, hw' d c]
    linear_combination (4 * ((r c * s b - s c * r b) * t d
      + (s c * t b - t c * s b) * r d - (r c * t b - t c * r b) * s d)) * h
  rw [e3, zero_add]
  have e4 : ∑ b, u' b * (2 * (α b * r b + B b * s b)) =
      ∑ b, ∑ d, u' b * (4 * w b d * (r d * s b - s d * r b)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have : ∑ d, u' b * (4 * w b d * (r d * s b - s d * r b)) =
        u' b * 4 * (s b * ∑ d, w b d * r d - r b * ∑ d, w b d * s d) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [this, hα, hB]
    ring
  rw [e4, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  apply sum2_zero
  intro b d
  rw [hw d b, hw' d b]
  linear_combination 4 * (r d * s b - s d * r b) * h2 b d

/-- Conservation of the weighted form along the motion. -/
theorem quad_energy {w : β → β → ℝ} {u c : β → ℝ} (r s t : β → ℝ) (μ k : ℝ)
    (hw : ∀ b d, w b d = w d b)
    (h2 : ∀ b d, w b d * (c b - c d) = u b - u d) (hr : ∑ b, r b = 1) (hs : ∑ b, s b = 0) :
    dquad w u r s t (fun b => 2 * k * s b) (fun b => k * (t b - c b * r b) + μ * r b)
      (fun b => 2 * (μ - k * c b) * s b) = 0 := by
  unfold dquad
  have e1 : ∑ b, ∑ d, w b d * (2 * k * s b * t d + 2 * (μ - k * c b) * s b * r d
      - 2 * (k * (t b - c b * r b) + μ * r b) * s d) + ∑ b, ∑ d, 2 * k * u b * (s b * r d - r b * s d)
      = 0 := by
    simp only [← Finset.sum_add_distrib]
    apply sum2_zero
    intro b d
    rw [hw d b]
    linear_combination (-2 * k * (s b * r d - r b * s d)) * h2 b d
  have e2 : ∑ b, u b * (2 * k * s b) = ∑ b, ∑ d, 2 * k * u b * (s b * r d - r b * s d) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have : ∑ d, 2 * k * u b * (s b * r d - r b * s d) =
        2 * k * u b * (s b * ∑ d, r d - r b * ∑ d, s d) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [this, hr, hs]
    ring
  rw [e2]
  exact e1

end Scalars

section Weights
variable {β : Type} [LinearOrder β]

/-- `k` is the first index of its level set of `c`. -/
def Fst (c : β → ℝ) (k : β) : Prop := ∀ j, j < k → c j ≠ c k

/-- Potential weights of the `k`-th integral. -/
noncomputable def U (c : β → ℝ) (k b : β) : ℝ :=
  @ite _ (Fst c k ∧ c b = c k) (Classical.propDecidable _) 1 0

/-- Kinetic weights of the `k`-th integral. -/
noncomputable def W (c : β → ℝ) (k b d : β) : ℝ :=
  @ite _ (Fst c k) (Classical.propDecidable _) ((U c k b - U c k d) / (c b - c d))
    (@ite _ (c b = c d ∧ max b d = k) (Classical.propDecidable _) 1 0)

theorem U_congr (c : β → ℝ) (k : β) {b d : β} (h : c b = c d) : U c k b = U c k d := by
  unfold U; rw [h]

theorem U_not {c : β → ℝ} {k : β} (h : ¬ Fst c k) (b : β) : U c k b = 0 := by
  unfold U; rw [if_neg (fun h' => h h'.1)]

theorem W_symm (c : β → ℝ) (k b d : β) : W c k b d = W c k d b := by
  unfold W
  split_ifs with h h1 h2 h2
  · rw [← neg_sub, ← neg_sub (c d), neg_div_neg_eq]
  · rfl
  · exact absurd ⟨h1.1.symm, by rw [max_comm]; exact h1.2⟩ h2
  · exact absurd ⟨h2.1.symm, by rw [max_comm]; exact h2.2⟩ h1
  · rfl

theorem W_ne (c : β → ℝ) (k : β) {b d : β} (h : c b ≠ c d) :
    W c k b d = (U c k b - U c k d) / (c b - c d) := by
  unfold W
  split_ifs with h1 h2
  · rfl
  · exact absurd h2.1 h
  · rw [U_not h1, U_not h1]; simp

theorem W_eq (c : β → ℝ) (k : β) {b d : β} (h : c b = c d) :
    W c k b d = @ite _ (¬ Fst c k ∧ max b d = k) (Classical.propDecidable _) 1 0 := by
  unfold W
  rw [U_congr c k h, sub_self, zero_div]
  by_cases h1 : Fst c k <;> simp [h1, h]

theorem W_mul (c : β → ℝ) (k b d : β) : W c k b d * (c b - c d) = U c k b - U c k d := by
  by_cases h : c b = c d
  · rw [h, U_congr c k h]; ring
  · rw [W_ne c k h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem W_two (c : β → ℝ) (k l b d : β) :
    W c k b d * (U c l b - U c l d) = W c l b d * (U c k b - U c k d) := by
  rw [← W_mul, ← W_mul]; ring

theorem W_col (c : β → ℝ) (k : β) {b b' d : β} (h : c b = c b') (h' : c b ≠ c d) :
    W c k b d = W c k b' d := by
  rw [W_ne c k h', W_ne c k (h ▸ h'), U_congr c k h, h]

theorem W_top (c : β → ℝ) (k : β) {b b' d : β} (h : c b = c d) (h' : c b' = c d) (h1 : b ≤ d)
    (h2 : b' ≤ d) : W c k b d = W c k b' d := by
  rw [W_eq c k h, W_eq c k h', max_eq_right h1, max_eq_right h2]

theorem W_three (c : β → ℝ) (k l b e d : β) :
    W c k b e * W c l b d - W c k b d * W c l b e + W c k e d * W c l b e - W c k b e * W c l e d
      + W c k b d * W c l e d - W c k e d * W c l b d = 0 := by
  have key : (∀ k, W c k b d = W c k e d) ∨ (∀ k, W c k b e = W c k d e) ∨
      (∀ k, W c k e b = W c k d b) ∨ (c b ≠ c e ∧ c b ≠ c d ∧ c e ≠ c d) := by
    by_cases h1 : c b = c e
    · by_cases h2 : c b = c d
      · have h3 : c e = c d := h1.symm.trans h2
        rcases le_total b d with h4 | h4
        · rcases le_total e d with h5 | h5
          · exact Or.inl fun k => W_top c k h2 h3 h4 h5
          · exact Or.inr (Or.inl fun k => W_top c k h1 h3.symm (h4.trans h5) h5)
        · rcases le_total e b with h5 | h5
          · exact Or.inr (Or.inr (Or.inl fun k => W_top c k h1.symm h2.symm h5 h4))
          · exact Or.inr (Or.inl fun k => W_top c k h1 h3.symm h5 (h4.trans h5))
      · exact Or.inl fun k => W_col c k h1 h2
    · by_cases h2 : c b = c d
      · exact Or.inr (Or.inl fun k => W_col c k h2 h1)
      · by_cases h3 : c e = c d
        · exact Or.inr (Or.inr (Or.inl fun k => W_col c k h3 (fun h => h1 h.symm)))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  rcases key with h | h | h | ⟨h1, h2, h3⟩
  · rw [h k, h l]; ring
  · rw [W_symm c k e d, W_symm c l e d, h k, h l]; ring
  · rw [W_symm c k b e, W_symm c l b e, W_symm c k b d, W_symm c l b d, h k, h l]; ring
  · rw [W_ne c k h1, W_ne c k h2, W_ne c k h3, W_ne c l h1, W_ne c l h2, W_ne c l h3]
    have e1 := sub_ne_zero.mpr h1
    have e2 := sub_ne_zero.mpr h2
    have e3 := sub_ne_zero.mpr h3
    field_simp
    ring

variable [Fintype β]

/-- At a point whose ratios are ordered like `c`, the weights are independent. -/
theorem weights_indep (c s ν : β → ℝ) (b0 : β) (hb0 : ∀ b, b0 ≤ b) (hν : ν b0 = 0)
    (h1 : ∀ b d, c d < c b → s d < s b) (h2 : ∀ b d, c b = c d → d < b → s d < s b)
    (h : ∀ b, ∑ d, (∑ k, ν k * W c k b d) * (s b - s d) = 0) : ν = 0 := by
  classical
  set V : β → ℝ := fun b => ∑ k, ν k * U c k b with hV
  have hw : ∀ b d, (∑ k, ν k * W c k b d) * (c b - c d) = V b - V d := by
    intro b d
    rw [hV, Finset.sum_mul]
    simp only
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, W_mul]; ring
  have hsym : ∀ b d, (∑ k, ν k * W c k b d) = ∑ k, ν k * W c k d b := fun b d =>
    Finset.sum_congr rfl fun k _ => by rw [W_symm]
  have hpos : ∀ b d, 0 ≤ (∑ k, ν k * W c k b d) * (s b - s d) * (V b - V d) := by
    intro b d
    rw [← hw]
    have : (∑ k, ν k * W c k b d) * (s b - s d) * ((∑ k, ν k * W c k b d) * (c b - c d)) =
      (∑ k, ν k * W c k b d) ^ 2 * ((s b - s d) * (c b - c d)) := by ring
    rw [this]
    refine mul_nonneg (sq_nonneg _) ?_
    rcases lt_trichotomy (c b) (c d) with h3 | h3 | h3
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h1 d b h3]) (by linarith)
    · rw [h3]; simp
    · exact mul_nonneg (by linarith [h1 b d h3]) (by linarith)
  have hsum : ∑ b, ∑ d, (∑ k, ν k * W c k b d) * (s b - s d) * (V b - V d) = 0 := by
    have e1 : ∑ b, ∑ d, (∑ k, ν k * W c k b d) * (s b - s d) * V b = 0 :=
      Finset.sum_eq_zero fun b _ => by rw [← Finset.sum_mul, h b, zero_mul]
    have e2 : ∑ b, ∑ d, (∑ k, ν k * W c k b d) * (s b - s d) * V d = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [← Finset.sum_mul]
      have : ∑ b, (∑ k, ν k * W c k b d) * (s b - s d) =
          -∑ b, (∑ k, ν k * W c k d b) * (s d - s b) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [hsym b d]; ring
      rw [this, h d]; simp
    simp only [mul_sub, Finset.sum_sub_distrib] at e1 e2 ⊢
    linarith
  have hVeq : ∀ b d, V b = V d := by
    intro b d
    by_cases h3 : c b = c d
    · have := hw b d
      rw [h3, sub_self, mul_zero] at this
      linarith
    · have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
        Finset.sum_nonneg fun d _ => hpos b d)).1 hsum b (Finset.mem_univ _)
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hpos b d)).1 h4 d (Finset.mem_univ _)
      have h6 : s b - s d ≠ 0 := by
        rcases lt_or_gt_of_ne h3 with h7 | h7
        · linarith [h1 d b h7]
        · linarith [h1 b d h7]
      rcases mul_eq_zero.1 h5 with h7 | h7
      · rcases mul_eq_zero.1 h7 with h8 | h8
        · have := hw b d
          rw [h8, zero_mul] at this
          linarith
        · exact absurd h8 h6
      · linarith
  have hUfst : ∀ k, Fst c k → V k = ν k := by
    intro k hk
    rw [hV]
    simp only
    rw [Finset.sum_eq_single k]
    · unfold U; rw [if_pos ⟨hk, rfl⟩, mul_one]
    · intro j _ hj
      unfold U
      rw [if_neg, mul_zero]
      rintro ⟨hj', hc⟩
      rcases lt_or_gt_of_ne hj with h3 | h3
      · exact hk j h3 hc.symm
      · exact hj' k h3 hc
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hfst0 : ∀ k, Fst c k → ν k = 0 := by
    intro k hk
    have h0 : Fst c b0 := fun j hj => absurd (hb0 j) (not_le.2 hj)
    rw [← hUfst k hk, hVeq k b0, hUfst b0 h0, hν]
  funext k
  change ν k = 0
  induction k using WellFoundedGT.induction with
  | ind k ih =>
    by_cases hk : Fst c k
    · exact hfst0 k hk
    have h3 : ∀ d, (∑ j, ν j * W c j k d) * (s k - s d) =
        ν k * (if c d = c k ∧ d < k then s k - s d else 0) := by
      intro d
      have h4 : ∑ j, ν j * W c j k d = ν k * W c k k d := by
        rw [Finset.sum_eq_single k]
        · intro j _ hj
          rcases lt_or_gt_of_ne hj with h5 | h5
          · by_cases h6 : c k = c d
            · rw [W_eq c j h6, if_neg, mul_zero]
              rintro ⟨_, h7⟩
              exact absurd (h7 ▸ le_max_left k d) (not_le.2 h5)
            · by_cases h7 : Fst c j
              · rw [hfst0 j h7, zero_mul]
              · rw [W_ne c j h6, U_not h7, U_not h7]; simp
          · rw [ih j h5, zero_mul]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [h4]
      by_cases h6 : c k = c d
      · rw [W_eq c k h6]
        rcases lt_trichotomy d k with h7 | h7 | h7
        · rw [if_pos ⟨hk, max_eq_left h7.le⟩, if_pos ⟨h6.symm, h7⟩]; ring
        · subst h7; simp
        · rw [if_neg (fun h' => absurd (max_eq_right h7.le ▸ h'.2) h7.ne'),
            if_neg (fun h' => absurd h'.2 (not_lt.2 h7.le))]; ring
      · rw [W_ne c k h6, U_not hk, U_not hk, if_neg (fun h' => h6 h'.1.symm)]; simp
    have h5 := h k
    simp only [h3] at h5
    rw [← Finset.mul_sum] at h5
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact h6
    · exfalso
      have hk' : ∃ j, j < k ∧ c j = c k := by
        unfold Fst at hk
        push Not at hk
        exact hk
      obtain ⟨j, hj, hcj⟩ := hk'
      have h7 := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => by
        split_ifs with h8
        · linarith [h2 k d h8.1.symm h8.2]
        · exact le_rfl)).1 h6 j (Finset.mem_univ _)
      rw [if_pos ⟨hcj, hj⟩] at h7
      linarith [h2 k j hcj.symm hj]

/-- There is a function that is strictly increasing for `c` first and the index second. -/
theorem exists_rank (c : β → ℝ) : ∃ s : β → ℝ,
    (∀ b d, c d < c b → s d < s b) ∧ (∀ b d, c b = c d → d < b → s d < s b) := by
  classical
  let R : β → β → Prop := fun d b => c d < c b ∨ (c d = c b ∧ d < b)
  have htr : ∀ {x y z}, R x y → R y z → R x z := by
    rintro x y z (h | ⟨h, h'⟩) (g | ⟨g, g'⟩)
    · exact Or.inl (h.trans g)
    · exact Or.inl (g ▸ h)
    · exact Or.inl (h ▸ g)
    · exact Or.inr ⟨h.trans g, h'.trans g'⟩
  have hirr : ∀ x, ¬ R x x := by
    rintro x (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
  have key : ∀ d b, R d b → ((Finset.univ.filter fun x => R x d).card : ℝ) <
      ((Finset.univ.filter fun x => R x b).card : ℝ) := by
    intro d b h
    refine Nat.cast_lt.mpr (Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, htr hx.2 h⟩
    · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ d, h⟩)
      exact hirr d (Finset.mem_filter.1 this).2
  exact ⟨fun b => ((Finset.univ.filter fun x => R x b).card : ℝ),
    fun b d h => key d b (Or.inl h), fun b d h h' => key d b (Or.inr ⟨h.symm, h'⟩)⟩

end Weights

section Geometry
variable {n : ℕ}

theorem twisted_eq {κ : Matrix (Fin n) (Fin n) ℝ} (hκ : κ.transpose = -κ) (s : ℝ) (X Y : Phase n) :
    twisted κ s X Y = X.2 ⬝ᵥ Y.1 - Y.2 ⬝ᵥ X.1 - (s • κ).mulVec X.1 ⬝ᵥ Y.1 := by
  have hk : ∀ i j, κ j i = -κ i j := fun i j => by
    have := congrFun (congrFun hκ i) j
    simpa using this
  have h : ∑ i, ∑ j, ((if i < j then κ i j * (X.1 i * Y.1 j - Y.1 i * X.1 j) else 0)
      + κ i j * X.1 j * Y.1 i) = 0 := by
    apply sum2_zero
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg h.not_gt, hk i j]; ring
    · subst h
      have : κ i i = 0 := by linarith [hk i i]
      simp [this]
    · rw [if_pos h, if_neg h.not_gt, hk i j]; ring
  simp only [Finset.sum_add_distrib] at h
  have h2 : (s • κ).mulVec X.1 ⬝ᵥ Y.1 = s * ∑ i, ∑ j, κ i j * X.1 j * Y.1 i := by
    rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  unfold twisted
  rw [h2, eq_neg_of_add_eq_zero_left h, Finset.sum_sub_distrib]
  simp only [dotProduct]
  ring

theorem skew_smul {κ : Matrix (Fin n) (Fin n) ℝ} (hκ : κ.transpose = -κ) (s : ℝ) :
    (s • κ).transpose = -(s • κ) := by
  rw [Matrix.transpose_smul, hκ, smul_neg]

theorem exists_ham {κ : Matrix (Fin n) (Fin n) ℝ} (hκ : κ.transpose = -κ) (s : ℝ)
    (f : Phase n → ℝ) {z : Phase n} (hz : z ∈ cotSphere n) : ∃ X, IsHamVec κ s f z X := by
  classical
  obtain ⟨h1, h2⟩ := hz
  set φ := fderiv ℝ f z
  let gx : Fin n → ℝ := fun i => φ (Pi.single i 1, 0)
  let gy : Fin n → ℝ := fun i => φ (0, Pi.single i 1)
  have hφ : ∀ Y : Phase n, φ Y = gx ⬝ᵥ Y.1 + gy ⬝ᵥ Y.2 := by
    intro Y
    have e1 : Y = ∑ i, (Y.1 i • ((Pi.single i 1, 0) : Phase n) + Y.2 i • ((0, Pi.single i 1) : Phase n)) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e1]
    rw [map_sum]
    simp only [map_add, map_smul, Finset.sum_add_distrib, dotProduct, smul_eq_mul, gx, gy]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  let u : Fin n → ℝ := gy - (gy ⬝ᵥ z.1) • z.1
  let v0 : Fin n → ℝ := (s • κ).mulVec u - gx + (gy ⬝ᵥ z.1) • z.2
  let μ : ℝ := -(z.2 ⬝ᵥ u + z.1 ⬝ᵥ v0)
  refine ⟨(u, v0 + μ • z.1), ⟨?_, ?_⟩, ?_⟩
  · change z.1 ⬝ᵥ u = 0
    simp only [u, dotProduct_sub, dotProduct_smul, h1, smul_eq_mul, mul_one]
    rw [dotProduct_comm z.1 gy, sub_self]
  · change z.2 ⬝ᵥ u + z.1 ⬝ᵥ (v0 + μ • z.1) = 0
    rw [dotProduct_add, dotProduct_smul, h1, smul_eq_mul, mul_one]
    simp only [μ]
    ring
  · rintro Y ⟨h3, h4⟩
    rw [twisted_eq hκ, hφ]
    simp only [v0, u, add_dotProduct, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, h3,
      smul_eq_mul]
    rw [dotProduct_comm Y.2 gy, dotProduct_comm Y.2 z.1]
    linear_combination (gy ⬝ᵥ z.1) * h4

theorem ham_unique {κ : Matrix (Fin n) (Fin n) ℝ} (hκ : κ.transpose = -κ) (s : ℝ)
    (f : Phase n → ℝ) {z : Phase n} (hz : z ∈ cotSphere n) {X X' : Phase n}
    (hX : IsHamVec κ s f z X) (hX' : IsHamVec κ s f z X') : X = X' := by
  obtain ⟨h1, h2⟩ := hz
  obtain ⟨⟨a1, a2⟩, a3⟩ := hX
  obtain ⟨⟨b1, b2⟩, b3⟩ := hX'
  have hd : ∀ Y ∈ tangent z, (X.2 - X'.2) ⬝ᵥ Y.1 - Y.2 ⬝ᵥ (X.1 - X'.1)
      - (s • κ).mulVec (X.1 - X'.1) ⬝ᵥ Y.1 = 0 := by
    intro Y hY
    have h := (a3 Y hY).trans (b3 Y hY).symm
    rw [twisted_eq hκ, twisted_eq hκ] at h
    rw [Matrix.mulVec_sub]
    simp only [sub_dotProduct, dotProduct_sub]
    linarith
  have hu : X.1 - X'.1 = 0 := by
    have h := hd (0, X.1 - X'.1) ⟨by simp, by simp [dotProduct_sub, a1, b1]⟩
    simp only [dotProduct_zero, zero_sub, sub_zero] at h
    exact dotProduct_self_eq_zero.1 (by linarith)
  have hv : X.2 - X'.2 = 0 := by
    rw [hu] at hd
    have hu' : X.1 = X'.1 := sub_eq_zero.1 hu
    have hq : z.1 ⬝ᵥ (X.2 - X'.2) = 0 := by
      rw [hu'] at a2
      rw [dotProduct_sub]; linarith
    have h := hd (X.2 - X'.2, -(z.2 ⬝ᵥ (X.2 - X'.2)) • z.1) ⟨hq, by
      simp only [dotProduct_smul, h1, smul_eq_mul]; ring⟩
    simp only [dotProduct_zero, sub_zero, Matrix.mulVec_zero, zero_dotProduct] at h
    exact dotProduct_self_eq_zero.1 h
  exact Prod.ext (sub_eq_zero.1 hu) (sub_eq_zero.1 hv)

theorem hamVec_spec {κ : Matrix (Fin n) (Fin n) ℝ} (hκ : κ.transpose = -κ) (s : ℝ)
    (f : Phase n → ℝ) {z : Phase n} (hz : z ∈ cotSphere n) : IsHamVec κ s f z (hamVec κ s f z) :=
  Classical.epsilon_spec (exists_ham hκ s f hz)

theorem poisson_eq {κ : Matrix (Fin n) (Fin n) ℝ} (hκ : κ.transpose = -κ) (s : ℝ)
    (f g : Phase n → ℝ) {z : Phase n} (hz : z ∈ cotSphere n) {X : Phase n} (hX : IsHamVec κ s g z X) :
    poisson κ s f g z = -fderiv ℝ f z X := by
  unfold poisson
  rw [ham_unique hκ s g hz (hamVec_spec hκ s g hz) hX]
  exact (hamVec_spec hκ s f hz).2 X hX.1

/-- The Hamiltonian vector of the kinetic energy. -/
theorem ham_energy {κ : Matrix (Fin n) (Fin n) ℝ} (hκ : κ.transpose = -κ) (s m : ℝ)
    {z : Phase n} (hz : z ∈ cotSphere n) : ∃ μ : ℝ,
    IsHamVec κ s (energy m) z (m⁻¹ • z.2, (s / m) • κ.mulVec z.2 + μ • z.1) := by
  obtain ⟨h1, h2⟩ := hz
  have hd : ∀ Y : Phase n, fderiv ℝ (energy m) z Y = m⁻¹ * (z.2 ⬝ᵥ Y.2) := by
    intro Y
    have hdiff : DifferentiableAt ℝ (energy (n := n) m) z := by
      unfold energy dotProduct
      fun_prop
    have e1 : HasDerivAt (fun h : ℝ => energy m (z + h • Y)) (m⁻¹ * (z.2 ⬝ᵥ Y.2)) 0 := by
      have e2 : (fun h : ℝ => energy m (z + h • Y)) = fun h : ℝ =>
          (z.2 ⬝ᵥ z.2) / (2 * m) + h * (m⁻¹ * (z.2 ⬝ᵥ Y.2)) + h ^ 2 * ((Y.2 ⬝ᵥ Y.2) / (2 * m)) := by
        funext h
        simp only [energy, Prod.snd_add, Prod.smul_snd, dotProduct_add, add_dotProduct, dotProduct_smul,
          smul_dotProduct, smul_eq_mul]
        rw [dotProduct_comm Y.2 z.2]
        by_cases hm : m = 0
        · subst hm; simp
        · field_simp
          ring
      rw [e2]
      have e3 := (((hasDerivAt_id (0 : ℝ)).mul_const (m⁻¹ * (z.2 ⬝ᵥ Y.2))).const_add
        ((z.2 ⬝ᵥ z.2) / (2 * m))).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const
          ((Y.2 ⬝ᵥ Y.2) / (2 * m)))
      refine e3.congr_deriv ?_
      simp
    exact (hdiff.hasFDerivAt.hasLineDerivAt Y).lineDeriv.symm.trans
      (HasLineDerivAt.lineDeriv (𝕜 := ℝ) e1)
  refine ⟨-(z.2 ⬝ᵥ (m⁻¹ • z.2) + z.1 ⬝ᵥ ((s / m) • κ.mulVec z.2)), ⟨?_, ?_⟩, ?_⟩
  · change z.1 ⬝ᵥ (m⁻¹ • z.2) = 0
    rw [dotProduct_smul, h2, smul_zero]
  · change z.2 ⬝ᵥ (m⁻¹ • z.2) + z.1 ⬝ᵥ ((s / m) • κ.mulVec z.2 +
      (-(z.2 ⬝ᵥ (m⁻¹ • z.2) + z.1 ⬝ᵥ ((s / m) • κ.mulVec z.2))) • z.1) = 0
    simp only [dotProduct_add, dotProduct_smul, h1, smul_eq_mul]
    ring
  · rintro Y ⟨h3, h4⟩
    rw [twisted_eq hκ, hd]
    simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, h3, smul_eq_mul, Matrix.mulVec_smul,
      Matrix.smul_mulVec]
    rw [dotProduct_comm Y.2 z.2]
    ring

end Geometry

section Coordinates
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {β : Type} [Fintype β] [DecidableEq β]

namespace Frame
variable (F : Frame A β)

/-- The four coordinates in the block `b`; the last two are those of `p - A γ / 2`. -/
noncomputable def cX (b : β) (z : Phase n) : ℝ := F.e b ⬝ᵥ z.1
noncomputable def cY (b : β) (z : Phase n) : ℝ := F.f b ⬝ᵥ z.1
noncomputable def cP (b : β) (z : Phase n) : ℝ := F.e b ⬝ᵥ z.2 + 2⁻¹ * F.a b * (F.f b ⬝ᵥ z.1)
noncomputable def cQ (b : β) (z : Phase n) : ℝ := F.f b ⬝ᵥ z.2 - 2⁻¹ * F.a b * (F.e b ⬝ᵥ z.1)

/-- The block invariants. -/
noncomputable def r (z : Phase n) (b : β) : ℝ := F.cX b z ^ 2 + F.cY b z ^ 2
noncomputable def s (z : Phase n) (b : β) : ℝ := F.cX b z * F.cP b z + F.cY b z * F.cQ b z
noncomputable def t (z : Phase n) (b : β) : ℝ := F.cP b z ^ 2 + F.cQ b z ^ 2
/-- The angular momentum in the block. -/
noncomputable def L (b : β) (z : Phase n) : ℝ := F.cX b z * F.cQ b z - F.cY b z * F.cP b z

theorem parseval (x y : Fin n → ℝ) :
    x ⬝ᵥ y = ∑ b, ((F.e b ⬝ᵥ x) * (F.e b ⬝ᵥ y) + (F.f b ⬝ᵥ x) * (F.f b ⬝ᵥ y)) := by
  conv_lhs => rw [F.ex x]
  rw [sum_dotProduct]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem a_line {b : β} (h : ¬ F.pl b) : F.a b = 0 := by
  have h1 := F.af b
  rw [F.fn b h, Matrix.mulVec_zero] at h1
  have h2 := congrArg (fun v => F.e b ⬝ᵥ v) h1
  simp only [dotProduct_zero, dotProduct_neg, dotProduct_smul, F.ee, smul_eq_mul, mul_one] at h2
  linarith

theorem cY_line {b : β} (h : ¬ F.pl b) (z : Phase n) : F.cY b z = 0 := by
  unfold cY; rw [F.fn b h, zero_dotProduct]

theorem cQ_line {b : β} (h : ¬ F.pl b) (z : Phase n) : F.cQ b z = 0 := by
  unfold cQ; rw [F.fn b h, F.a_line h]; simp

theorem e_A (hA : A.transpose = -A) (b : β) (x : Fin n → ℝ) :
    F.e b ⬝ᵥ A.mulVec x = -(F.a b * (F.f b ⬝ᵥ x)) := by
  have := mulVec_skew hA (F.e b) x
  rw [F.ae, smul_dotProduct, smul_eq_mul] at this
  linarith

theorem f_A (hA : A.transpose = -A) (b : β) (x : Fin n → ℝ) :
    F.f b ⬝ᵥ A.mulVec x = F.a b * (F.e b ⬝ᵥ x) := by
  have := mulVec_skew hA (F.f b) x
  rw [F.af, neg_dotProduct, smul_dotProduct, smul_eq_mul] at this
  linarith

/-- The twisted form is canonical in these coordinates. -/
theorem twisted_coord (hA : A.transpose = -A) (X Y : Phase n) :
    X.2 ⬝ᵥ Y.1 - Y.2 ⬝ᵥ X.1 - A.mulVec X.1 ⬝ᵥ Y.1 =
      ∑ b, (F.cP b X * F.cX b Y + F.cQ b X * F.cY b Y - F.cP b Y * F.cX b X - F.cQ b Y * F.cY b X) := by
  rw [F.parseval X.2, F.parseval Y.2, F.parseval (A.mulVec X.1), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [F.e_A hA, F.f_A hA]
  unfold cX cY cP cQ
  ring

theorem sum_r {z : Phase n} (hz : z ∈ cotSphere n) : ∑ b, F.r z b = 1 := by
  rw [← hz.1, F.parseval]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold r cX cY
  ring

theorem sum_s {z : Phase n} (hz : z ∈ cotSphere n) : ∑ b, F.s z b = 0 := by
  rw [← hz.2, F.parseval]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold s cX cY cP cQ
  ring

theorem tangent_iff (z X : Phase n) : X ∈ tangent z ↔
    ∑ b, (F.cX b z * F.cX b X + F.cY b z * F.cY b X) = 0 ∧
    ∑ b, (F.cP b z * F.cX b X + F.cQ b z * F.cY b X + F.cX b z * F.cP b X + F.cY b z * F.cQ b X) = 0 := by
  have h1 : z.1 ⬝ᵥ X.1 = ∑ b, (F.cX b z * F.cX b X + F.cY b z * F.cY b X) := F.parseval _ _
  have h2 : z.2 ⬝ᵥ X.1 + z.1 ⬝ᵥ X.2 =
      ∑ b, (F.cP b z * F.cX b X + F.cQ b z * F.cY b X + F.cX b z * F.cP b X + F.cY b z * F.cQ b X) := by
    rw [F.parseval z.2, F.parseval z.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold cX cY cP cQ
    ring
  rw [← h1, ← h2]
  rfl

theorem e_sum (g h : β → ℝ) (b : β) : F.e b ⬝ᵥ (∑ c, (g c • F.e c + h c • F.f c)) = g b := by
  rw [dotProduct_sum, Finset.sum_eq_single b]
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, F.ee, F.ef]; simp
  · intro c _ hc
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, F.ee' b c hc.symm, F.ef]; simp
  · intro h'; exact absurd (Finset.mem_univ _) h'

theorem f_sum (g h : β → ℝ) (hh : ∀ b, ¬ F.pl b → h b = 0) (b : β) :
    F.f b ⬝ᵥ (∑ c, (g c • F.e c + h c • F.f c)) = h b := by
  rw [dotProduct_sum, Finset.sum_eq_single b]
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm (F.f b) (F.e b), F.ef]
    by_cases hb : F.pl b
    · rw [F.ff b hb]; simp
    · rw [hh b hb]; simp
  · intro c _ hc
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm (F.f b) (F.e c), F.ef,
      F.ff' b c hc.symm]; simp
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- Vectors with prescribed coordinates. -/
theorem exists_vec (x y p q : β → ℝ) (hy : ∀ b, ¬ F.pl b → y b = 0) (hq : ∀ b, ¬ F.pl b → q b = 0) :
    ∃ X : Phase n, (∀ b, F.cX b X = x b) ∧ (∀ b, F.cY b X = y b) ∧ (∀ b, F.cP b X = p b) ∧
      ∀ b, F.cQ b X = q b := by
  have hq' : ∀ b, ¬ F.pl b → q b + 2⁻¹ * F.a b * x b = 0 := fun b hb => by
    rw [hq b hb, F.a_line hb]; ring
  refine ⟨(∑ c, (x c • F.e c + y c • F.f c),
    ∑ c, ((p c - 2⁻¹ * F.a c * y c) • F.e c + (q c + 2⁻¹ * F.a c * x c) • F.f c)),
    fun b => F.e_sum _ _ b, fun b => F.f_sum _ _ hy b, fun b => ?_, fun b => ?_⟩
  · unfold cP
    simp only
    rw [F.e_sum (fun c => p c - 2⁻¹ * F.a c * y c), F.f_sum _ _ hy]; ring
  · unfold cQ
    simp only
    rw [F.f_sum _ (fun c => q c + 2⁻¹ * F.a c * x c) hq', F.e_sum]; ring

theorem coord_line (z X : Phase n) (h : ℝ) (b : β) :
    F.cX b (z + h • X) = F.cX b z + h * F.cX b X ∧ F.cY b (z + h • X) = F.cY b z + h * F.cY b X ∧
    F.cP b (z + h • X) = F.cP b z + h * F.cP b X ∧ F.cQ b (z + h • X) = F.cQ b z + h * F.cQ b X := by
  unfold cX cY cP cQ
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  refine ⟨trivial, trivial, by ring, by ring⟩

theorem contDiff_coord (b : β) : ContDiff ℝ ∞ (F.cX b) ∧ ContDiff ℝ ∞ (F.cY b) ∧
    ContDiff ℝ ∞ (F.cP b) ∧ ContDiff ℝ ∞ (F.cQ b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cX dotProduct; fun_prop
  · unfold cY dotProduct; fun_prop
  · unfold cP dotProduct; fun_prop
  · unfold cQ dotProduct; fun_prop

/-- The velocities of the block invariants in the direction `X`. -/
noncomputable def r' (z X : Phase n) (b : β) : ℝ := 2 * (F.cX b z * F.cX b X + F.cY b z * F.cY b X)
noncomputable def s' (z X : Phase n) (b : β) : ℝ :=
  F.cX b X * F.cP b z + F.cX b z * F.cP b X + F.cY b X * F.cQ b z + F.cY b z * F.cQ b X
noncomputable def t' (z X : Phase n) (b : β) : ℝ := 2 * (F.cP b z * F.cP b X + F.cQ b z * F.cQ b X)
noncomputable def L' (z X : Phase n) (b : β) : ℝ :=
  F.cX b X * F.cQ b z + F.cX b z * F.cQ b X - F.cY b X * F.cP b z - F.cY b z * F.cP b X

theorem hasDerivAt_coord (z X : Phase n) (b : β) :
    HasDerivAt (fun h : ℝ => F.cX b (z + h • X)) (F.cX b X) 0 ∧
    HasDerivAt (fun h : ℝ => F.cY b (z + h • X)) (F.cY b X) 0 ∧
    HasDerivAt (fun h : ℝ => F.cP b (z + h • X)) (F.cP b X) 0 ∧
    HasDerivAt (fun h : ℝ => F.cQ b (z + h • X)) (F.cQ b X) 0 := by
  have key : ∀ u v : ℝ, HasDerivAt (fun h : ℝ => u + h * v) v 0 := fun u v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u
  simp only [F.coord_line z X _ b |>.1, F.coord_line z X _ b |>.2.1,
    (F.coord_line z X _ b).2.2.1, (F.coord_line z X _ b).2.2.2]
  exact ⟨key _ _, key _ _, key _ _, key _ _⟩

theorem hasDerivAt_inv (z X : Phase n) (b : β) :
    HasDerivAt (fun h : ℝ => F.r (z + h • X) b) (F.r' z X b) 0 ∧
    HasDerivAt (fun h : ℝ => F.s (z + h • X) b) (F.s' z X b) 0 ∧
    HasDerivAt (fun h : ℝ => F.t (z + h • X) b) (F.t' z X b) 0 ∧
    HasDerivAt (fun h : ℝ => F.L b (z + h • X)) (F.L' z X b) 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := F.hasDerivAt_coord z X b
  have e0 : z + (0 : ℝ) • X = z := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ((h1.pow 2).add (h2.pow 2)).congr_deriv ?_
    simp only [r', e0]; push_cast; ring
  · refine ((h1.mul h3).add (h2.mul h4)).congr_deriv ?_
    simp only [s', e0]; ring
  · refine ((h3.pow 2).add (h4.pow 2)).congr_deriv ?_
    simp only [t', e0]; push_cast; ring
  · refine ((h1.mul h4).sub (h2.mul h3)).congr_deriv ?_
    simp only [L', e0]; ring

/-- The quadratic functions of the family. -/
noncomputable def qf (w : β → β → ℝ) (u : β → ℝ) (z : Phase n) : ℝ := quad w u (F.r z) (F.s z) (F.t z)

theorem contDiff_L (b : β) : ContDiff ℝ ∞ (F.L b) := by
  obtain ⟨h1, h2, h3, h4⟩ := F.contDiff_coord b
  exact (h1.mul h4).sub (h2.mul h3)

theorem contDiff_qf (w : β → β → ℝ) (u : β → ℝ) : ContDiff ℝ ∞ (F.qf w u) := by
  have hr : ∀ b, ContDiff ℝ ∞ fun z => F.r z b := fun b => by
    obtain ⟨h1, h2, h3, h4⟩ := F.contDiff_coord b
    exact (h1.pow 2).add (h2.pow 2)
  have hs : ∀ b, ContDiff ℝ ∞ fun z => F.s z b := fun b => by
    obtain ⟨h1, h2, h3, h4⟩ := F.contDiff_coord b
    exact (h1.mul h3).add (h2.mul h4)
  have ht : ∀ b, ContDiff ℝ ∞ fun z => F.t z b := fun b => by
    obtain ⟨h1, h2, h3, h4⟩ := F.contDiff_coord b
    exact (h3.pow 2).add (h4.pow 2)
  unfold qf quad
  refine (contDiff_const.mul (ContDiff.sum fun b _ => ContDiff.sum fun d _ => contDiff_const.mul ?_)).add
    (ContDiff.sum fun b _ => contDiff_const.mul (hr b))
  exact (((hr b).mul (ht d)).add ((hr d).mul (ht b))).sub ((contDiff_const.mul (hs b)).mul (hs d))

theorem fderiv_line {f : Phase n → ℝ} (hf : ContDiff ℝ ∞ f) {z X : Phase n} {d : ℝ}
    (h : HasDerivAt (fun h : ℝ => f (z + h • X)) d 0) : fderiv ℝ f z X = d := by
  have hd : DifferentiableAt ℝ f z := (hf.differentiable (by simp)).differentiableAt
  exact (hd.hasFDerivAt.hasLineDerivAt X).lineDeriv.symm.trans (HasLineDerivAt.lineDeriv (𝕜 := ℝ) h)

theorem fderiv_L (b : β) (z X : Phase n) : fderiv ℝ (F.L b) z X = F.L' z X b :=
  fderiv_line (F.contDiff_L b) (F.hasDerivAt_inv z X b).2.2.2

theorem fderiv_qf {w : β → β → ℝ} (hw : ∀ b d, w b d = w d b) (u : β → ℝ) (z X : Phase n) :
    fderiv ℝ (F.qf w u) z X = dquad w u (F.r z) (F.s z) (F.t z) (F.r' z X) (F.s' z X) (F.t' z X) := by
  have e0 : z + (0 : ℝ) • X = z := by simp
  have h := hasDerivAt_quad hw u (fun b => (F.hasDerivAt_inv z X b).1)
    (fun b => (F.hasDerivAt_inv z X b).2.1) (fun b => (F.hasDerivAt_inv z X b).2.2.1)
  rw [e0] at h
  exact fderiv_line (F.contDiff_qf w u) h

end Frame
end Coordinates

section Commute
variable {n : ℕ} {κ : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {β : Type} [Fintype β] [DecidableEq β]

namespace Frame

theorem twisted_frame (F : Frame (σ • κ) β) (hκ : κ.transpose = -κ) (X Y : Phase n) :
    twisted κ σ X Y =
      ∑ b, (F.cP b X * F.cX b Y + F.cQ b X * F.cY b Y - F.cP b Y * F.cX b X - F.cQ b Y * F.cY b X) := by
  rw [twisted_eq hκ, F.twisted_coord (skew_smul hκ σ)]

/-- Moving along the Hamiltonian vector of a weighted form. -/
theorem ham_qf (F : Frame (σ • κ) β) (hκ : κ.transpose = -κ) {w : β → β → ℝ}
    (hw : ∀ b d, w b d = w d b) (u : β → ℝ) {z : Phase n} (hz : z ∈ cotSphere n) :
    ∃ (X : Phase n) (μ : ℝ) (α B γ : β → ℝ), IsHamVec κ σ (F.qf w u) z X ∧
      (∀ b, α b = -2 * ∑ c, w b c * F.s z c) ∧ (∀ b, B b = 2 * ∑ c, w b c * F.r z c) ∧
      (∀ b, γ b = -2 * ∑ c, w b c * F.t z c - 2 * u b + μ) ∧
      F.r' z X = (fun b => 2 * (α b * F.r z b + B b * F.s z b)) ∧
      F.s' z X = (fun b => B b * F.t z b + γ b * F.r z b) ∧
      F.t' z X = (fun b => 2 * (γ b * F.s z b - α b * F.t z b)) ∧ (∀ b, F.L' z X b = 0) := by
  let μ : ℝ := 2 * ∑ b, u b * F.r z b
  let α : β → ℝ := fun b => -2 * ∑ c, w b c * F.s z c
  let B : β → ℝ := fun b => 2 * ∑ c, w b c * F.r z c
  let γ : β → ℝ := fun b => -2 * ∑ c, w b c * F.t z c - 2 * u b + μ
  obtain ⟨X, h1, h2, h3, h4⟩ := F.exists_vec
    (fun b => α b * F.cX b z + B b * F.cP b z) (fun b => α b * F.cY b z + B b * F.cQ b z)
    (fun b => γ b * F.cX b z - α b * F.cP b z) (fun b => γ b * F.cY b z - α b * F.cQ b z)
    (fun b hb => by simp only [F.cY_line hb, F.cQ_line hb]; ring)
    (fun b hb => by simp only [F.cY_line hb, F.cQ_line hb]; ring)
  refine ⟨X, μ, α, B, γ, ⟨?_, ?_⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [F.tangent_iff]
    simp only [h1, h2, h3, h4]
    constructor
    · have e1 : ∀ b, F.cX b z * (α b * F.cX b z + B b * F.cP b z) +
          F.cY b z * (α b * F.cY b z + B b * F.cQ b z) =
          ∑ c, 2 * w b c * (F.r z c * F.s z b - F.s z c * F.r z b) := by
        intro b
        have : ∑ c, 2 * w b c * (F.r z c * F.s z b - F.s z c * F.r z b) =
            2 * (F.s z b * ∑ c, w b c * F.r z c - F.r z b * ∑ c, w b c * F.s z c) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [this]
        have e2 : F.r z b = F.cX b z ^ 2 + F.cY b z ^ 2 := rfl
        have e3 : F.s z b = F.cX b z * F.cP b z + F.cY b z * F.cQ b z := rfl
        simp only [α, B, e2, e3]
        ring
      simp only [e1]
      exact sum2_zero _ fun b c => by rw [hw c b]; ring
    · have e1 : ∀ b, F.cP b z * (α b * F.cX b z + B b * F.cP b z) +
          F.cQ b z * (α b * F.cY b z + B b * F.cQ b z) + F.cX b z * (γ b * F.cX b z - α b * F.cP b z) +
          F.cY b z * (γ b * F.cY b z - α b * F.cQ b z) =
          (∑ c, 2 * w b c * (F.r z c * F.t z b - F.t z c * F.r z b)) +
            (μ * F.r z b - 2 * (u b * F.r z b)) := by
        intro b
        have : ∑ c, 2 * w b c * (F.r z c * F.t z b - F.t z c * F.r z b) =
            2 * (F.t z b * ∑ c, w b c * F.r z c - F.r z b * ∑ c, w b c * F.t z c) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [this]
        have e2 : F.r z b = F.cX b z ^ 2 + F.cY b z ^ 2 := rfl
        have e3 : F.t z b = F.cP b z ^ 2 + F.cQ b z ^ 2 := rfl
        simp only [B, γ, e2, e3]
        ring
      simp only [e1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        F.sum_r hz, sum2_zero _ fun b c => by rw [hw c b]; ring]
      simp only [μ]
      ring
  · intro Y hY
    rw [F.twisted_frame hκ, F.fderiv_qf hw]
    simp only [h1, h2, h3, h4]
    have hT := ((F.tangent_iff z Y).1 hY).1
    unfold dquad
    have e1 : ∀ b, F.r' z Y b = 2 * (F.cX b z * F.cX b Y + F.cY b z * F.cY b Y) := fun _ => rfl
    have e2 : ∑ b, μ / 2 * F.r' z Y b = 0 := by
      rw [← Finset.mul_sum]
      simp only [e1]
      rw [← Finset.mul_sum, hT]; ring
    have e3 : ∀ b, ∑ d, w b d * (F.r' z Y b * F.t z d + F.t' z Y b * F.r z d - 2 * F.s' z Y b * F.s z d)
        = F.r' z Y b * ∑ d, w b d * F.t z d + F.t' z Y b * ∑ d, w b d * F.r z d
          - 2 * F.s' z Y b * ∑ d, w b d * F.s z d := by
      intro b
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [e3]
    rw [← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← e2]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [α, B, γ, e1, s', t']
    ring
  · funext b
    simp only [r', h1, h2, r, s]; ring
  · funext b
    simp only [s', h1, h2, h3, h4, r, t]; ring
  · funext b
    simp only [t', h3, h4, s, t]; ring
  · intro b
    simp only [L', h1, h2, h3, h4]; ring

/-- Moving along the Hamiltonian vector of a block angular momentum (a rotation of the plane). -/
theorem ham_L (F : Frame (σ • κ) β) (hκ : κ.transpose = -κ) {b : β} (hb : F.pl b) {z : Phase n} :
    ∃ X : Phase n, IsHamVec κ σ (F.L b) z X ∧ F.r' z X = 0 ∧ F.s' z X = 0 ∧ F.t' z X = 0 ∧
      ∀ c, F.L' z X c = 0 := by
  obtain ⟨X, h1, h2, h3, h4⟩ := F.exists_vec
    (fun c => if c = b then -F.cY b z else 0) (fun c => if c = b then F.cX b z else 0)
    (fun c => if c = b then -F.cQ b z else 0) (fun c => if c = b then F.cP b z else 0)
    (fun c hc => if_neg (by rintro rfl; exact hc hb)) (fun c hc => if_neg (by rintro rfl; exact hc hb))
  refine ⟨X, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [F.tangent_iff]
    simp only [h1, h2, h3, h4]
    constructor <;>
    · refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c = b
      · subst hc; simp only [if_true]; ring
      · simp [hc]
  · intro Y hY
    rw [F.twisted_frame hκ, F.fderiv_L]
    simp only [h1, h2, h3, h4]
    rw [Finset.sum_eq_single b]
    · simp only [if_true, L']; ring
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · funext c
    simp only [r', h1, h2, Pi.zero_apply]
    by_cases hc : c = b
    · subst hc; simp only [if_true]; ring
    · simp [hc]
  · funext c
    simp only [s', h1, h2, h3, h4, Pi.zero_apply]
    by_cases hc : c = b
    · subst hc; simp only [if_true]; ring
    · simp [hc]
  · funext c
    simp only [t', h3, h4, Pi.zero_apply]
    by_cases hc : c = b
    · subst hc; simp only [if_true]; ring
    · simp [hc]
  · intro c
    simp only [L', h1, h2, h3, h4]
    by_cases hc : c = b
    · subst hc; simp only [if_true]; ring
    · simp [hc]

/-- Moving along the flow. -/
theorem ham_H (F : Frame (σ • κ) β) (hκ : κ.transpose = -κ) (m μ : ℝ) (z : Phase n) (b : β) :
    let X : Phase n := (m⁻¹ • z.2, (σ / m) • κ.mulVec z.2 + μ • z.1)
    F.r' z X b = 2 * m⁻¹ * F.s z b ∧
    F.s' z X b = m⁻¹ * (F.t z b - F.a b ^ 2 / 4 * F.r z b) + μ * F.r z b ∧
    F.t' z X b = 2 * (μ - m⁻¹ * (F.a b ^ 2 / 4)) * F.s z b ∧ F.L' z X b = 0 := by
  intro X
  have hX2 : X.2 = m⁻¹ • (σ • κ).mulVec z.2 + μ • z.1 := by
    simp only [X, Matrix.smul_mulVec, smul_smul]
    congr 2
    ring
  have h1 : F.e b ⬝ᵥ X.1 = m⁻¹ * (F.e b ⬝ᵥ z.2) := by simp [X, dotProduct_smul]
  have h2 : F.f b ⬝ᵥ X.1 = m⁻¹ * (F.f b ⬝ᵥ z.2) := by simp [X, dotProduct_smul]
  have h3 : F.e b ⬝ᵥ X.2 = -(m⁻¹ * (F.a b * (F.f b ⬝ᵥ z.2))) + μ * (F.e b ⬝ᵥ z.1) := by
    rw [hX2, dotProduct_add, dotProduct_smul, dotProduct_smul, F.e_A (skew_smul hκ σ)]
    simp only [smul_eq_mul]; ring
  have h4 : F.f b ⬝ᵥ X.2 = m⁻¹ * (F.a b * (F.e b ⬝ᵥ z.2)) + μ * (F.f b ⬝ᵥ z.1) := by
    rw [hX2, dotProduct_add, dotProduct_smul, dotProduct_smul, F.f_A (skew_smul hκ σ)]
    simp only [smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [r', s, cX, cY, cP, cQ, h1, h2]; ring
  · simp only [s', r, t, cX, cY, cP, cQ, h1, h2, h3, h4]; ring
  · simp only [t', s, cX, cY, cP, cQ, h1, h2, h3, h4]; ring
  · simp only [L', cX, cY, cP, cQ, h1, h2, h3, h4]; ring

end Frame
end Commute

section Independence
variable {n : ℕ} {κ : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {β : Type} [Fintype β] [LinearOrder β]

namespace Frame

/-- The parameter that orders the blocks. -/
noncomputable def lev (F : Frame (σ • κ) β) (b : β) : ℝ := F.a b ^ 2 / 4

/-- The matrix that controls the independence of the quadratic functions. -/
noncomputable def ind (F : Frame (σ • κ) β) (b0 : β) (z : Phase n) : Matrix β {k // k ≠ b0} ℝ :=
  Matrix.of fun b k => ∑ d, W F.lev k b d * (F.r z d * F.s z b - F.s z d * F.r z b)

noncomputable def disc (F : Frame (σ • κ) β) (b0 : β) (z : Phase n) : ℝ :=
  ((F.ind b0 z).transpose * F.ind b0 z).det * ∏ b, F.r z b

theorem disc_ne (F : Frame (σ • κ) β) (b0 : β) (z : Phase n) : F.disc b0 z ≠ 0 ↔
    (∀ ν, (F.ind b0 z).mulVec ν = 0 → ν = 0) ∧ ∀ b, F.r z b ≠ 0 := by
  unfold disc
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff]
  refine and_congr ?_ (by simp)
  rw [← not_iff_not, not_not, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  constructor
  · rintro ⟨v, hv, h⟩
    refine ⟨v, ?_, hv⟩
    have h1 : v ⬝ᵥ ((F.ind b0 z).transpose * F.ind b0 z).mulVec v = 0 := by rw [h, dotProduct_zero]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h1
    exact dotProduct_self_eq_zero.1 h1
  · rintro ⟨v, h, hv⟩
    exact ⟨v, hv, by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩

/-- Coefficients extended by zero. -/
noncomputable def ext0 {b0 : β} (ν : {k // k ≠ b0} → ℝ) (k : β) : ℝ := if h : k ≠ b0 then ν ⟨k, h⟩ else 0

theorem sum_ext0 {b0 : β} (ν : {k // k ≠ b0} → ℝ) (G : β → ℝ) :
    ∑ k, ext0 ν k * G k = ∑ k : {k // k ≠ b0}, ν k * G k := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => k ≠ b0) (fun k => ext0 ν k * G k)]
  have h1 : ∑ i : {k // ¬ k ≠ b0}, ext0 ν (i : β) * G i = 0 :=
    Finset.sum_eq_zero fun i _ => by unfold ext0; rw [dif_neg i.2, zero_mul]
  rw [h1, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ext0
  rw [dif_pos i.2]

theorem ind_mulVec (F : Frame (σ • κ) β) {b0 : β} (z : Phase n) (ν : {k // k ≠ b0} → ℝ) (b : β) :
    (F.ind b0 z).mulVec ν b =
      ∑ d, (∑ k, ext0 ν k * W F.lev k b d) * (F.r z d * F.s z b - F.s z d * F.r z b) := by
  have h1 : ∀ d, ∑ k, ext0 ν k * W F.lev k b d = ∑ k : {k // k ≠ b0}, ν k * W F.lev k b d := fun d =>
    sum_ext0 ν _
  simp only [h1, Matrix.mulVec, dotProduct, ind, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by ring

/-- One point where the discriminant does not vanish. -/
theorem exists_good (F : Frame (σ • κ) β) {b0 : β} (hb0 : ∀ b, b0 ≤ b) : ∃ z, F.disc b0 z ≠ 0 := by
  obtain ⟨s, h1, h2⟩ := exists_rank F.lev
  obtain ⟨z, g1, g2, g3, g4⟩ := F.exists_vec (fun _ => 1) (fun _ => 0) s (fun _ => 0)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hr : ∀ b, F.r z b = 1 := fun b => by simp [r, g1, g2]
  have hs : ∀ b, F.s z b = s b := fun b => by simp [Frame.s, g1, g2, g3]
  refine ⟨z, (F.disc_ne b0 z).2 ⟨fun ν hν => ?_, fun b => by rw [hr]; exact one_ne_zero⟩⟩
  have h3 : ext0 ν = 0 := by
    refine weights_indep F.lev s (ext0 ν) b0 hb0 (by simp [ext0]) h1 h2 fun b => ?_
    have := congrFun hν b
    rw [F.ind_mulVec] at this
    simpa [hr, hs] using this
  funext k
  have := congrFun h3 (k : β)
  unfold ext0 at this
  rw [dif_pos k.2] at this
  exact this

/-- The functions of the family, indexed by the planes and by all blocks but the first one. -/
noncomputable def fam (F : Frame (σ • κ) β) (b0 : β) : {b // F.pl b} ⊕ {k // k ≠ b0} → Phase n → ℝ :=
  Sum.elim (fun b => F.L b) fun k => F.qf (W F.lev k) (U F.lev k)

theorem fam_indep (F : Frame (σ • κ) β) {b0 : β} {z : Phase n} (hz : z ∈ cotSphere n)
    (hd : F.disc b0 z ≠ 0) : LinearIndependent ℝ fun i =>
      (fderiv ℝ (F.fam b0 i) z).toLinearMap.domRestrict (tangent z) := by
  classical
  obtain ⟨hd1, hd2⟩ := (F.disc_ne b0 z).1 hd
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∀ X ∈ tangent z, ∑ b : {b // F.pl b}, g (Sum.inl b) * F.L' z X b +
      ∑ k : {k // k ≠ b0}, g (Sum.inr k) * dquad (W F.lev k) (U F.lev k) (F.r z) (F.s z) (F.t z)
        (F.r' z X) (F.s' z X) (F.t' z X) = 0 := by
    intro X hX
    have h := LinearMap.congr_fun hg ⟨X, hX⟩
    rw [Fintype.sum_sum_type] at h
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, fam, Sum.elim_inl, Sum.elim_inr,
      F.fderiv_L, LinearMap.zero_apply, smul_eq_mul] at h
    rw [← h]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [F.fderiv_qf (W_symm _ _)]
  let ν : {k // k ≠ b0} → ℝ := fun k => g (Sum.inr k)
  have hν : ν = 0 := by
    apply hd1
    let w : β → β → ℝ := fun b d => ∑ k, ext0 ν k * W F.lev k b d
    have hw : ∀ b d, w b d = w d b := fun b d =>
      Finset.sum_congr rfl fun k _ => by rw [W_symm]
    funext b
    rw [F.ind_mulVec, Pi.zero_apply]
    let h : ℝ := F.r z b
    let η : β → ℝ := fun c => (if c = b then 1 else 0) - h
    obtain ⟨X, h1, h2, h3, h4⟩ := F.exists_vec (fun _ => 0) (fun _ => 0)
      (fun c => η c * F.cX c z) (fun c => η c * F.cY c z) (fun _ _ => rfl)
      (fun c hc => by simp only [F.cY_line hc, mul_zero])
    have hX : X ∈ tangent z := by
      rw [F.tangent_iff]
      simp only [h1, h2, h3, h4]
      refine ⟨by simp, ?_⟩
      have e1 : ∀ c, F.cP c z * 0 + F.cQ c z * 0 + F.cX c z * (η c * F.cX c z) +
          F.cY c z * (η c * F.cY c z) = (if c = b then F.r z c else 0) - h * F.r z c := by
        intro c
        simp only [η, r]
        split_ifs <;> ring
      simp only [e1]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, F.sum_r hz]
      simp [h]
    have h5 := hg' X hX
    have e1 : ∀ c, F.L' z X c = 0 := fun c => by simp only [L', h1, h2, h3, h4]; ring
    have e2 : F.r' z X = fun _ => 0 := by funext c; simp only [r', h1, h2]; ring
    have e3 : F.s' z X = fun c => η c * F.r z c := by
      funext c; simp only [s', h1, h2, h3, h4, r]; ring
    have e4 : F.t' z X = fun c => 2 * η c * F.s z c := by
      funext c; simp only [t', h3, h4, s]; ring
    have e5 : ∀ k : β, dquad (W F.lev k) (U F.lev k) (F.r z) (F.s z) (F.t z)
        (F.r' z X) (F.s' z X) (F.t' z X) =
        ∑ c, ∑ d, W F.lev k c d * (2 * η c * (F.r z d * F.s z c - F.s z d * F.r z c)) := by
      intro k
      unfold dquad
      rw [e2, e3, e4]
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp only [e1, mul_zero, Finset.sum_const_zero, zero_add, e5] at h5
    rw [← sum_ext0 ν (fun k => ∑ c, ∑ d, W F.lev k c d *
      (2 * η c * (F.r z d * F.s z c - F.s z d * F.r z c)))] at h5
    have e6 : ∑ k, ext0 ν k * ∑ c, ∑ d, W F.lev k c d *
        (2 * η c * (F.r z d * F.s z c - F.s z d * F.r z c)) =
        ∑ c, ∑ d, w c d * (2 * η c * (F.r z d * F.s z c - F.s z d * F.r z c)) := by
      simp only [Finset.mul_sum, w, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e6] at h5
    let E : β → ℝ := fun c => ∑ d, w c d * (F.r z d * F.s z c - F.s z d * F.r z c)
    have e7 : ∑ c, E c = 0 := sum2_zero _ fun c d => by rw [hw d c]; ring
    have e8 : ∀ c, ∑ d, w c d * (2 * η c * (F.r z d * F.s z c - F.s z d * F.r z c)) =
        2 * (if c = b then E c else 0) - 2 * h * E c := by
      intro c
      have : ∑ d, w c d * (2 * η c * (F.r z d * F.s z c - F.s z d * F.r z c)) = 2 * η c * E c := by
        simp only [E]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [this]
      simp only [η]
      split_ifs <;> ring
    simp only [e8] at h5
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e7] at h5
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_zero, sub_zero] at h5
    change E b = 0
    linarith
  have hν' : ∀ k, g (Sum.inr k) = 0 := fun k => congrFun hν k
  rintro (⟨b, hb⟩ | k)
  · obtain ⟨X, h1, h2, h3, h4⟩ := F.exists_vec (fun _ => 0) (fun _ => 0)
      (fun c => if c = b then -F.cY b z else 0) (fun c => if c = b then F.cX b z else 0)
      (fun _ _ => rfl) (fun c hc => if_neg (by rintro rfl; exact hc hb))
    have hX : X ∈ tangent z := by
      rw [F.tangent_iff]
      simp only [h1, h2, h3, h4]
      refine ⟨by simp, Finset.sum_eq_zero fun c _ => ?_⟩
      by_cases hc : c = b
      · subst hc; simp only [if_true]; ring
      · simp [hc]
    have h5 := hg' X hX
    simp only [hν', zero_mul, Finset.sum_const_zero, add_zero] at h5
    rw [Finset.sum_eq_single ⟨b, hb⟩] at h5
    · have h6 : F.L' z X b = F.r z b := by
        simp only [L', h1, h2, h3, h4, if_true, r]; ring
      simp only [h6] at h5
      exact (mul_eq_zero.1 h5).resolve_right (hd2 b)
    · intro c _ hc
      have hc' : (c : β) ≠ b := fun h => hc (Subtype.ext h)
      have h6 : F.L' z X c = 0 := by simp [L', h1, h2, h3, h4, hc']
      rw [h6, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact hν' k

end Frame
end Independence

section Density
variable {n : ℕ} {κ : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {β : Type} [Fintype β] [LinearOrder β]

/-- The polynomial functions of one real variable. -/
noncomputable def polyFun : Subring (ℝ → ℝ) := (RingHom.pi fun h : ℝ => Polynomial.evalRingHom h).range

theorem polyFun_affine (u v : ℝ) : (fun h : ℝ => u + h * v) ∈ polyFun :=
  ⟨Polynomial.C u + Polynomial.X * Polynomial.C v, by
    funext h
    change Polynomial.eval h (Polynomial.C u + Polynomial.X * Polynomial.C v) = _
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]⟩

theorem polyFun_const (u : ℝ) : (fun _ : ℝ => u) ∈ polyFun := ⟨Polynomial.C u, by
  funext h
  change Polynomial.eval h (Polynomial.C u) = _
  simp⟩

theorem polyFun_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ S, f i ∈ polyFun) :
    (fun h => ∑ i ∈ S, f i h) ∈ polyFun := by
  have := polyFun.sum_mem hf
  convert this using 1
  funext h; simp

theorem polyFun_prod {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ S, f i ∈ polyFun) :
    (fun h => ∏ i ∈ S, f i h) ∈ polyFun := by
  have := polyFun.prod_mem hf
  convert this using 1
  funext h; simp

theorem polyFun_det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℝ → Matrix ι ι ℝ}
    (hM : ∀ i j, (fun h => M h i j) ∈ polyFun) : (fun h => (M h).det) ∈ polyFun := by
  simp only [Matrix.det_apply']
  exact polyFun_sum _ fun τ _ => polyFun.mul_mem (polyFun_const _) (polyFun_prod _ fun i _ => hM _ _)

theorem polyFun_ne {g : ℝ → ℝ} (hg : g ∈ polyFun) {a : ℝ} (ha : g a ≠ 0) (x : ℝ) :
    ∀ᶠ h in nhdsWithin x {x}ᶜ, g h ≠ 0 := by
  obtain ⟨p, rfl⟩ := hg
  have hp : p ≠ 0 := by rintro rfl; simp at ha
  have hfin : (p.rootSet ℝ).Finite := Polynomial.rootSet_finite p ℝ
  have h1 : ∀ᶠ h in nhdsWithin x {x}ᶜ, h ∉ (p.rootSet ℝ) \ {x} :=
    nhdsWithin_le_nhds ((hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  filter_upwards [h1, self_mem_nhdsWithin] with h h2 h3 h4
  refine h2 ⟨?_, h3⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨hp, ?_⟩
  change Polynomial.eval h p = 0 at h4
  simpa using h4

namespace Frame

theorem polyFun_disc (F : Frame (σ • κ) β) (b0 : β) (z X : Phase n) :
    (fun h : ℝ => F.disc b0 (z + h • X)) ∈ polyFun := by
  have hX : ∀ b, (fun h : ℝ => F.cX b (z + h • X)) ∈ polyFun := fun b => by
    simp only [(F.coord_line z X _ b).1]; exact polyFun_affine _ _
  have hY : ∀ b, (fun h : ℝ => F.cY b (z + h • X)) ∈ polyFun := fun b => by
    simp only [(F.coord_line z X _ b).2.1]; exact polyFun_affine _ _
  have hP : ∀ b, (fun h : ℝ => F.cP b (z + h • X)) ∈ polyFun := fun b => by
    simp only [(F.coord_line z X _ b).2.2.1]; exact polyFun_affine _ _
  have hQ : ∀ b, (fun h : ℝ => F.cQ b (z + h • X)) ∈ polyFun := fun b => by
    simp only [(F.coord_line z X _ b).2.2.2]; exact polyFun_affine _ _
  have hr : ∀ b, (fun h : ℝ => F.r (z + h • X) b) ∈ polyFun := fun b =>
    polyFun.add_mem (polyFun.pow_mem (hX b) 2) (polyFun.pow_mem (hY b) 2)
  have hs : ∀ b, (fun h : ℝ => F.s (z + h • X) b) ∈ polyFun := fun b =>
    polyFun.add_mem (polyFun.mul_mem (hX b) (hP b)) (polyFun.mul_mem (hY b) (hQ b))
  have hi : ∀ b k, (fun h : ℝ => F.ind b0 (z + h • X) b k) ∈ polyFun := fun b k =>
    polyFun_sum _ fun d _ => polyFun.mul_mem (polyFun_const _)
      (polyFun.sub_mem (polyFun.mul_mem (hr d) (hs b)) (polyFun.mul_mem (hs d) (hr b)))
  unfold disc
  refine polyFun.mul_mem (polyFun_det fun i j => ?_) (polyFun_prod _ fun b _ => hr b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact polyFun_sum _ fun b _ => polyFun.mul_mem (hi b i) (hi b j)

theorem continuous_disc (F : Frame (σ • κ) β) (b0 : β) : Continuous (F.disc b0) := by
  have hX := fun b => (F.contDiff_coord b).1.continuous
  have hY := fun b => (F.contDiff_coord b).2.1.continuous
  have hP := fun b => (F.contDiff_coord b).2.2.1.continuous
  have hQ := fun b => (F.contDiff_coord b).2.2.2.continuous
  have hr : ∀ b, Continuous fun z => F.r z b := fun b => ((hX b).pow 2).add ((hY b).pow 2)
  have hs : ∀ b, Continuous fun z => F.s z b := fun b => ((hX b).mul (hP b)).add ((hY b).mul (hQ b))
  have hi : Continuous fun z => F.ind b0 z := by
    refine continuous_matrix fun b k => ?_
    exact continuous_finsetSum _ fun d _ => continuous_const.mul
      (((hr d).mul (hs b)).sub ((hs d).mul (hr b)))
  exact ((hi.matrix_transpose.matrix_mul hi).matrix_det).mul
    (continuous_finsetProd _ fun b _ => hr b)

end Frame

/-- A retraction onto the phase space, written in the momentum `p - A γ / 2`. -/
noncomputable def retr (A : Matrix (Fin n) (Fin n) ℝ) (z : Phase n) : Phase n :=
  ((√(z.1 ⬝ᵥ z.1))⁻¹ • z.1,
    z.2 - (2⁻¹ : ℝ) • A.mulVec z.1 - ((z.1 ⬝ᵥ z.2) / (z.1 ⬝ᵥ z.1)) • z.1 +
      ((√(z.1 ⬝ᵥ z.1))⁻¹ * 2⁻¹) • A.mulVec z.1)

theorem retr_mem {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) {z : Phase n}
    (hz : 0 < z.1 ⬝ᵥ z.1) : retr A z ∈ cotSphere n := by
  have h0 : z.1 ⬝ᵥ A.mulVec z.1 = 0 := by
    have := mulVec_skew hA z.1 z.1
    rw [dotProduct_comm] at this
    linarith
  constructor
  · simp only [retr, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hz.le, inv_mul_cancel₀ hz.ne']
  · simp only [retr, smul_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, h0]
    have h1 : z.1 ⬝ᵥ z.2 / z.1 ⬝ᵥ z.1 * ((√(z.1 ⬝ᵥ z.1))⁻¹ * z.1 ⬝ᵥ z.1) =
        (√(z.1 ⬝ᵥ z.1))⁻¹ * z.1 ⬝ᵥ z.2 := by
      rw [mul_left_comm, div_mul_cancel₀ _ hz.ne']
    rw [h1]
    ring

theorem retr_self {A : Matrix (Fin n) (Fin n) ℝ} {z : Phase n} (hz : z ∈ cotSphere n) :
    retr A z = z := by
  unfold retr
  rw [hz.1, hz.2]
  simp

theorem retr_continuousAt (A : Matrix (Fin n) (Fin n) ℝ) {z : Phase n} (hz : 0 < z.1 ⬝ᵥ z.1) :
    ContinuousAt (retr A) z := by
  have h1 : Continuous fun z : Phase n => z.1 ⬝ᵥ z.1 := by unfold dotProduct; fun_prop
  have h2 : Continuous fun z : Phase n => z.1 ⬝ᵥ z.2 := by unfold dotProduct; fun_prop
  have h3 : Continuous fun z : Phase n => A.mulVec z.1 := by fun_prop
  have h4 : ContinuousAt (fun z : Phase n => (√(z.1 ⬝ᵥ z.1))⁻¹) z :=
    h1.continuousAt.sqrt.inv₀ (Real.sqrt_pos.2 hz).ne'
  have h5 : ContinuousAt (fun z : Phase n => (z.1 ⬝ᵥ z.2) / (z.1 ⬝ᵥ z.1)) z :=
    h2.continuousAt.div h1.continuousAt hz.ne'
  unfold retr
  refine ContinuousAt.prodMk (h4.smul continuousAt_fst) ?_
  exact ((continuousAt_snd.sub (h3.const_smul (2⁻¹ : ℝ)).continuousAt).sub (h5.smul continuousAt_fst)).add
    ((h4.mul continuousAt_const).smul h3.continuousAt)

theorem Frame.disc_retr (F : Frame (σ • κ) β) (hκ : κ.transpose = -κ) (b0 : β) {z : Phase n}
    (hz : 0 < z.1 ⬝ᵥ z.1) (hd : F.disc b0 z ≠ 0) : F.disc b0 (retr (σ • κ) z) ≠ 0 := by
  have hA := skew_smul hκ σ
  set N : ℝ := (√(z.1 ⬝ᵥ z.1))⁻¹ with hN
  have hN0 : N ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hz).ne'
  set h : ℝ := (z.1 ⬝ᵥ z.2) / (z.1 ⬝ᵥ z.1) with hh
  have hX : ∀ b, F.cX b (retr (σ • κ) z) = N * F.cX b z := fun b => by
    simp only [Frame.cX, retr, dotProduct_smul, smul_eq_mul, ← hN]
  have hY : ∀ b, F.cY b (retr (σ • κ) z) = N * F.cY b z := fun b => by
    simp only [Frame.cY, retr, dotProduct_smul, smul_eq_mul, ← hN]
  have hP : ∀ b, F.cP b (retr (σ • κ) z) = F.cP b z - h * F.cX b z := fun b => by
    simp only [Frame.cP, Frame.cX, retr, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← hN, ← hh, F.e_A hA]
    ring
  have hQ : ∀ b, F.cQ b (retr (σ • κ) z) = F.cQ b z - h * F.cY b z := fun b => by
    simp only [Frame.cQ, Frame.cY, retr, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← hN, ← hh, F.f_A hA]
    ring
  have hr : ∀ b, F.r (retr (σ • κ) z) b = N ^ 2 * F.r z b := fun b => by
    simp only [Frame.r, hX, hY]; ring
  have hs : ∀ b, F.s (retr (σ • κ) z) b = N * (F.s z b - h * F.r z b) := fun b => by
    simp only [Frame.s, Frame.r, hX, hY, hP, hQ]; ring
  have hi : F.ind b0 (retr (σ • κ) z) = N ^ 3 • F.ind b0 z := by
    ext b k
    simp only [Frame.ind, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hr, hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  obtain ⟨h1, h2⟩ := (F.disc_ne b0 z).1 hd
  refine (F.disc_ne b0 _).2 ⟨fun ν hν => h1 ν ?_, fun b => ?_⟩
  · rw [hi, Matrix.smul_mulVec] at hν
    exact (smul_eq_zero.1 hν).resolve_left (pow_ne_zero 3 hN0)
  · rw [hr]
    exact mul_ne_zero (pow_ne_zero 2 hN0) (h2 b)

theorem Frame.dense_disc (F : Frame (σ • κ) β) (hκ : κ.transpose = -κ) {b0 : β}
    (hb0 : ∀ b, b0 ≤ b) : Dense {z : cotSphere n | F.disc b0 z.1 ≠ 0} := by
  obtain ⟨z1, hz1⟩ := F.exists_good hb0
  intro z0
  rw [mem_closure_iff]
  rintro O hO hzO
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  let ℓ : ℝ → Phase n := fun h => (z0 : Phase n) + h • (z1 - z0)
  have hℓc : Continuous ℓ := by fun_prop
  have hℓ0 : ℓ 0 = z0 := by simp [ℓ]
  have hℓ1 : ℓ 1 = z1 := by simp [ℓ]
  have hz0 : 0 < (ℓ 0).1 ⬝ᵥ (ℓ 0).1 := by rw [hℓ0, z0.2.1]; exact one_pos
  have e1 : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, F.disc b0 (ℓ h) ≠ 0 :=
    polyFun_ne (F.polyFun_disc b0 z0 (z1 - z0)) (a := 1) (by
      change F.disc b0 (ℓ 1) ≠ 0
      rw [hℓ1]; exact hz1) 0
  have hc : Continuous fun h => (ℓ h).1 ⬝ᵥ (ℓ h).1 := by
    have h1 : Continuous fun z : Phase n => z.1 ⬝ᵥ z.1 := by unfold dotProduct; fun_prop
    exact h1.comp hℓc
  have e2 : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, 0 < (ℓ h).1 ⬝ᵥ (ℓ h).1 :=
    nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds hz0))
  have e3 : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ, retr (σ • κ) (ℓ h) ∈ O' := by
    have h1 : ContinuousAt (fun h => retr (σ • κ) (ℓ h)) 0 :=
      ContinuousAt.comp (retr_continuousAt _ hz0) hℓc.continuousAt
    refine nhdsWithin_le_nhds (h1.eventually (hO'.mem_nhds ?_))
    change retr (σ • κ) (ℓ 0) ∈ O'
    rw [hℓ0, retr_self z0.2]
    exact hzO
  obtain ⟨h, h1, h2, h3⟩ := (e1.and (e2.and e3)).exists
  exact ⟨⟨_, retr_mem (skew_smul hκ σ) h2⟩, h3, F.disc_retr hκ b0 h2 h1⟩

end Density

section Count
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {β : Type} [Fintype β] [DecidableEq β]

theorem Frame.card_eq (F : Frame A β) [Fintype {b // F.pl b}] : n = Fintype.card {b // F.pl b} + Fintype.card β := by
  classical
  have h1 : ∀ i : Fin n, ∑ b, (F.e b i ^ 2 + F.f b i ^ 2) = 1 := by
    intro i
    have := F.parseval (Pi.single i 1) (Pi.single i 1)
    simp only [dotProduct_single, mul_one, Pi.single_eq_same] at this
    rw [this]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∀ b, ∑ i, (F.e b i ^ 2 + F.f b i ^ 2) = 1 + if F.pl b then 1 else 0 := by
    intro b
    have e1 : ∑ i, (F.e b i ^ 2 + F.f b i ^ 2) = F.e b ⬝ᵥ F.e b + F.f b ⬝ᵥ F.f b := by
      rw [Finset.sum_add_distrib]
      simp only [dotProduct]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, F.ee]
    split_ifs with h
    · rw [F.ff b h]
    · rw [F.fn b h]; simp
  have h3 : ∑ i : Fin n, ∑ b, (F.e b i ^ 2 + F.f b i ^ 2) = n := by simp [h1]
  rw [Finset.sum_comm] at h3
  simp only [h2, Finset.sum_add_distrib] at h3
  have h4 : ((Fintype.card {b // F.pl b} + Fintype.card β : ℕ) : ℝ) = (n : ℝ) := by
    rw [← h3, Fintype.card_subtype]
    push_cast
    simp [add_comm]
  exact_mod_cast h4.symm

end Count

theorem integrable_frame {n : ℕ} (hn : 1 ≤ n) {κ : Matrix (Fin n) (Fin n) ℝ} (hκ : κ.transpose = -κ)
    (σ m : ℝ) {β : Type} [Fintype β] [LinearOrder β] (F : Frame (σ • κ) β) :
    LiouvilleIntegrable κ σ (energy m) := by
  classical
  have hcard := F.card_eq
  have hne : Nonempty β := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : Fintype.card β = 0 := Fintype.card_eq_zero
    have h2 : Fintype.card {b // F.pl b} = 0 := Fintype.card_eq_zero
    omega
  obtain ⟨b0, hb0⟩ : ∃ b0 : β, ∀ b, b0 ≤ b := by
    obtain ⟨b0, _, h⟩ := Finset.exists_min_image Finset.univ id (Finset.univ_nonempty (α := β))
    exact ⟨b0, fun b => h b (Finset.mem_univ _)⟩
  have hcard' : Fintype.card (Fin (n - 1)) = Fintype.card ({b // F.pl b} ⊕ {k // k ≠ b0}) := by
    have h1 : Fintype.card {k // k ≠ b0} = Fintype.card β - 1 := by
      rw [Fintype.card_subtype_compl]; simp
    have h2 : 0 < Fintype.card β := Fintype.card_pos
    rw [Fintype.card_sum, Fintype.card_fin, h1]
    omega
  let E := Fintype.equivOfCardEq hcard'
  have hzero : ∀ (w : β → β → ℝ) (u r s t : β → ℝ), dquad w u r s t 0 0 0 = 0 := by
    intro w u r s t; simp [dquad]
  refine ⟨fun i => F.fam b0 (E i), fun i => ?_, fun i z hz => ?_, fun i j z hz => ?_,
    {z | F.disc b0 z.1 ≠ 0}, ?_, F.dense_disc hκ hb0, fun z hz => ?_⟩
  · change ContDiff ℝ ∞ (F.fam b0 (E i))
    rcases E i with b | k
    · exact F.contDiff_L b
    · exact F.contDiff_qf _ _
  · change poisson κ σ (F.fam b0 (E i)) (energy m) z = 0
    obtain ⟨μ, hμ⟩ := ham_energy hκ σ m hz
    rw [poisson_eq hκ σ _ _ hz hμ, neg_eq_zero]
    have hH := F.ham_H hκ m μ z
    simp only at hH
    rcases E i with b | k
    · exact (F.fderiv_L _ _ _).trans (hH _).2.2.2
    · refine (F.fderiv_qf (W_symm _ _) _ _ _).trans ?_
      rw [funext fun b => (hH b).1, funext fun b => (hH b).2.1, funext fun b => (hH b).2.2.1]
      exact quad_energy (c := F.lev) _ _ _ μ m⁻¹ (W_symm _ _) (W_mul _ _) (F.sum_r hz) (F.sum_s hz)
  · change poisson κ σ (F.fam b0 (E i)) (F.fam b0 (E j)) z = 0
    rcases E j with b | l
    · obtain ⟨X, hX, h1, h2, h3, h4⟩ := F.ham_L hκ b.2 (z := z)
      refine (poisson_eq hκ σ _ _ hz hX).trans (neg_eq_zero.2 ?_)
      rcases E i with c | k
      · exact (F.fderiv_L _ _ _).trans (h4 _)
      · refine (F.fderiv_qf (W_symm _ _) _ _ _).trans ?_
        rw [h1, h2, h3]
        exact hzero _ _ _ _ _
    · obtain ⟨X, μ, α, B, γ, hX, hα, hB, hγ, h1, h2, h3, h4⟩ :=
        F.ham_qf hκ (W_symm F.lev l) (U F.lev l) hz
      refine (poisson_eq hκ σ _ _ hz hX).trans (neg_eq_zero.2 ?_)
      rcases E i with c | k
      · exact (F.fderiv_L _ _ _).trans (h4 _)
      · refine (F.fderiv_qf (W_symm _ _) _ _ _).trans ?_
        rw [h1, h2, h3]
        exact quad_comm _ _ _ μ (W_symm _ _) (W_symm _ _) (W_three _ _ _) (W_two _ _ _) α B γ hα hB hγ
  · have h1 : Continuous fun z : cotSphere n => F.disc b0 z.1 :=
      (F.continuous_disc b0).comp continuous_subtype_val
    exact isOpen_ne_fun h1 continuous_const
  · exact (F.fam_indep z.2 hz).comp E E.injective

theorem integrable {n : ℕ} (hn : 1 ≤ n) {κ : Matrix (Fin n) (Fin n) ℝ} (hκ : κ.transpose = -κ)
    (σ m : ℝ) : LiouvilleIntegrable κ σ (energy m) := by
  obtain ⟨β, i1, i2, ⟨F⟩⟩ := exists_frame (skew_smul hκ σ)
  let lo : LinearOrder β := LinearOrder.lift' (Fintype.equivFin β) (Fintype.equivFin β).injective
  obtain rfl : i2 = lo.toDecidableEq := Subsingleton.elim _ _
  exact integrable_frame hn hκ σ m F

end U4

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_20515_c2.main := by
  intro n hn κ hκ s _ m _
  refine ⟨fun f z hz => ⟨U4.hamVec_spec hκ s f hz, fun X hX =>
    U4.ham_unique hκ s f hz hX (U4.hamVec_spec hκ s f hz)⟩, fun z hz => ?_, U4.integrable hn hκ s m⟩
  obtain ⟨μ, hμ⟩ := U4.ham_energy hκ s m hz
  exact ⟨μ, U4.ham_unique hκ s _ hz (U4.hamVec_spec hκ s _ hz) hμ⟩
