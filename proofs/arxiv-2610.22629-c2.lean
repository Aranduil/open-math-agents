import OMAStatements.S_arxiv_2610_22629_c2

namespace OMA.P_arxiv_2610_22629_c2

open OMA.S_arxiv_2610_22629_c2

section Graded

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem two_cancel [CharZero K] {x y : A} (h : 2 * x = 2 * y) : x = y :=
  smul_right_injective A (two_ne_zero' K) <| by simp only [two_smul, ← two_mul, h]

theorem sgn (n : ℤ) (x : A) : n.negOnePow • x = if Even n then x else -x := by
  rw [Int.negOnePow, neg_one_zpow_eq_ite]
  split_ifs <;> simp

/-- The odd formula needs only a unit in degree zero and closure under products. -/
theorem odd_formula [CharZero K] {𝒜 : ℤ → Submodule K A} (h1 : (1 : A) ∈ 𝒜 0)
    (hmul : ∀ a b x y, x ∈ 𝒜 a → y ∈ 𝒜 b → x * y ∈ 𝒜 (a + b))
    {k : ℤ} (hk : Odd k) {B : A →ₗ[K] A →ₗ[K] A} (hB : IsTransposedBracket 𝒜 k B)
    (a b : ℤ) (x y : A) (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    B x y = b.negOnePow • (x * y * B 1 1) := by
  have sg : ∀ c : ℤ, (c * k).negOnePow = c.negOnePow := fun c => by
    rw [Int.negOnePow_eq_iff, ← mul_sub_one]
    exact (hk.sub_odd odd_one).mul_left _
  have key : ∀ (b : ℤ) (y : A), y ∈ 𝒜 b → B 1 y = b.negOnePow • (y * B 1 1) := by
    intro b y hy
    have e1 := hB.transposed 0 0 b 1 1 y h1 h1 hy
    have e2 := hB.skew b 0 y 1 hy h1
    simp only [mul_one, zero_add, sg, Int.negOnePow_add, Int.negOnePow_odd _ hk, mul_neg,
      Units.neg_smul, neg_neg] at e1 e2
    rw [e2] at e1
    apply two_cancel (K := K)
    rw [mul_smul_comm, e1, smul_add, smul_smul, Int.units_mul_self, one_smul, two_mul]
  have e1 := hB.transposed 0 b a 1 y x h1 hy hx
  rw [mul_one, zero_add, sg, key b y hy, key _ _ (hmul _ _ _ _ hx hy), Int.negOnePow_add,
    mul_smul a.negOnePow, smul_smul a.negOnePow a.negOnePow, Int.units_mul_self, one_smul,
    mul_smul_comm, ← mul_assoc, mul_smul_comm, two_mul, smul_add] at e1
  exact (add_right_cancel e1).symm

theorem zero_transposed (𝒜 : ℤ → Submodule K A) (k : ℤ) :
    IsTransposedBracket 𝒜 k (0 : A →ₗ[K] A →ₗ[K] A) :=
  ⟨⟨by simp, by simp, by simp⟩, by simp⟩

variable {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]

theorem hom_ext₂ {B C : A →ₗ[K] A →ₗ[K] A}
    (h : ∀ a b x y, x ∈ 𝒜 a → y ∈ 𝒜 b → B x y = C x y) : B = C :=
  DirectSum.decompose_lhom_ext 𝒜 fun a => LinearMap.ext fun x =>
    DirectSum.decompose_lhom_ext 𝒜 fun b => LinearMap.ext fun y => h a b _ _ x.2 y.2

/-- The bracket `(-1)^|y| (x y) θ`. -/
noncomputable def oddBr (𝒜 : ℤ → Submodule K A) [GradedAlgebra 𝒜] (θ : A) : A →ₗ[K] A →ₗ[K] A :=
  ((LinearMap.mul K A).compl₂ (DirectSum.toModule K ℤ A (fun i => i.negOnePow • (𝒜 i).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap)).compr₂ (LinearMap.mulRight K θ)

theorem oddBr_apply (θ x : A) {b : ℤ} {y : A} (hy : y ∈ 𝒜 b) :
    oddBr 𝒜 θ x y = b.negOnePow • (x * y * θ) := by
  lift y to 𝒜 b using hy
  simp [oddBr]

theorem oddBr_transposed [CharZero K] (hc : IsGradedCommutative 𝒜) {k : ℤ} (hk : Odd k) {θ : A}
    (hθ : θ ∈ 𝒜 k) : IsTransposedBracket 𝒜 k (oddBr 𝒜 θ) := by
  have hm : ∀ {a b : ℤ} {x y : A}, x ∈ 𝒜 a → y ∈ 𝒜 b → x * y ∈ 𝒜 (a + b) :=
    fun hx hy => SetLike.mul_mem_graded hx hy
  have hθ2 : θ * θ = 0 := by
    have h := hc k k θ θ hθ hθ
    rw [Int.negOnePow_odd _ (hk.mul hk), Units.neg_smul, one_smul, eq_neg_iff_add_eq_zero,
      ← two_mul] at h
    exact two_cancel (K := K) (h.trans (mul_zero _).symm)
  have hdeg : ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → oddBr 𝒜 θ x y ∈ 𝒜 (a + b + k) := by
    intro a b x y hx hy
    rw [oddBr_apply θ x hy]
    exact zsmul_mem (hm (hm hx hy) hθ) _
  have hz : ∀ (c : ℤ) (z : A), z ∈ 𝒜 c → θ * (z * θ) = 0 := by
    intro c z hz
    rw [← mul_assoc, hc k c θ z hθ hz, smul_mul_assoc, mul_assoc, hθ2, mul_zero, smul_zero]
  have hk' := Int.not_even_iff_odd.2 hk
  refine ⟨⟨hdeg, ?_, ?_⟩, ?_⟩
  · intro a b x y hx hy
    rw [oddBr_apply θ x hy, oddBr_apply θ y hx, hc a b x y hx hy]
    by_cases ha : Even a <;> by_cases hb : Even b <;> simp [sgn, parity_simps, *]
  · intro a b c x y z hx hy hz1
    rw [oddBr_apply θ x (hdeg _ _ _ _ hy hz1), oddBr_apply θ (oddBr 𝒜 θ x y) hz1,
      oddBr_apply θ y (hdeg _ _ _ _ hx hz1), oddBr_apply θ y hz1, oddBr_apply θ x hz1,
      oddBr_apply θ x hy]
    simp [mul_smul_comm, smul_mul_assoc, mul_assoc, hθ2, hz _ _ hz1]
  · intro a b c x y z hx hy hz1
    rw [oddBr_apply θ x hy, oddBr_apply θ _ hy, oddBr_apply θ x (hm hz1 hy), ← mul_assoc x z y,
      hc a c x z hx hz1]
    by_cases ha : Even a <;> by_cases hb : Even b <;> by_cases h : Even c <;>
      simp [sgn, parity_simps, two_mul, mul_assoc, *]

theorem deriv_all {k : ℤ} (hk : Even k) {D : A →ₗ[K] A} (hD : IsGradedDerivation 𝒜 k D)
    (x y : A) : D (x * y) = D x * y + x * D y := by
  have h : (LinearMap.mul K A).compr₂ D
      = (LinearMap.mul K A).comp D + (LinearMap.mul K A).compl₂ D := by
    refine hom_ext₂ (𝒜 := 𝒜) fun a b x y hx hy => ?_
    have := hD.leibniz a b x y hx hy
    rw [Int.negOnePow_even _ (hk.mul_right _), one_smul] at this
    simpa using this
  simpa using LinearMap.congr_fun₂ h x y

/-- The graded Wronskian. -/
noncomputable def evenBr (D : A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  (LinearMap.mul K A).compl₂ D - (LinearMap.mul K A).comp D

theorem evenBr_apply (D : A →ₗ[K] A) (x y : A) : evenBr D x y = x * D y - D x * y := by
  simp [evenBr]

theorem evenBr_transposed (hc : IsGradedCommutative 𝒜) {k : ℤ} (hk : Even k) {D : A →ₗ[K] A}
    (hD : IsGradedDerivation 𝒜 k D) : IsTransposedBracket 𝒜 k (evenBr D) := by
  have hl := deriv_all hk hD
  have hm : ∀ {a b : ℤ} {x y : A}, x ∈ 𝒜 a → y ∈ 𝒜 b → x * y ∈ 𝒜 (a + b) :=
    fun hx hy => SetLike.mul_mem_graded hx hy
  have dg := hD.degree
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b x y hx hy
    rw [evenBr_apply]
    exact sub_mem (add_assoc a b k ▸ hm hx (dg _ _ hy)) (add_right_comm a k b ▸ hm (dg _ _ hx) hy)
  · intro a b x y hx hy
    rw [evenBr_apply, evenBr_apply, hc _ _ y _ hy (dg _ _ hx), hc _ _ _ x (dg _ _ hy) hx]
    by_cases ha : Even a <;> by_cases hb : Even b <;> simp [sgn, parity_simps, *] <;> abel
  · intro a b c x y z hx hy hz
    simp only [evenBr_apply, map_sub, LinearMap.sub_apply, hl, mul_add, add_mul, ← mul_assoc]
    rw [hc _ _ y x hy hx, hc _ _ y _ hy (dg _ _ (dg _ _ hx)), hc _ _ _ x (dg _ _ hy) hx,
      hc _ _ _ _ (dg _ _ hy) (dg _ _ hx)]
    by_cases ha : Even a <;> by_cases hb : Even b <;> simp [sgn, parity_simps, *] <;> abel
  · intro a b c x y z hx hy hz
    simp only [evenBr_apply, hl, mul_sub, mul_add, add_mul, ← mul_assoc]
    rw [hc _ _ x z hx hz, hc _ _ x _ hx (dg _ _ hz), hc _ _ _ z (dg _ _ hx) hz]
    by_cases ha : Even a <;> by_cases h : Even c <;> simp [sgn, parity_simps, *] <;> noncomm_ring

theorem even_core [CharZero K] (hc : IsGradedCommutative 𝒜) {k : ℤ} (hk : Even k)
    {B : A →ₗ[K] A →ₗ[K] A} (hB : IsTransposedBracket 𝒜 k B) :
    IsGradedDerivation 𝒜 k (B 1) ∧ ∀ x y : A, B x y = x * B 1 y - B 1 x * y := by
  have h1 : (1 : A) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
  have hdeg : ∀ (a : ℤ) (x : A), x ∈ 𝒜 a → B 1 x ∈ 𝒜 (a + k) := by
    intro a x hx
    simpa using hB.degree 0 a 1 x h1 hx
  have f : ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → B x y = 2 * (x * B 1 y) - B 1 (x * y) := by
    intro a b x y hx hy
    have e := hB.transposed 0 b a 1 y x h1 hy hx
    rw [mul_one, Int.negOnePow_even _ ((Even.zero.add hk).mul_left _), one_smul] at e
    rw [e]; abel
  have L : ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → B 1 (x * y) = B 1 x * y + x * B 1 y := by
    intro a b x y hx hy
    have e := hB.skew a b x y hx hy
    have c2 := hc _ _ _ y (hdeg _ _ hx) hy
    rw [f a b x y hx hy, f b a y x hy hx, hc _ _ y x hy hx] at e
    apply two_cancel (K := K)
    rw [mul_add, c2]
    by_cases ha : Even a <;> by_cases hb : Even b <;>
      simp [sgn, parity_simps, two_mul, ha, hb, hk] at e ⊢ <;> linear_combination (norm := abel) -e
  refine ⟨⟨hdeg, fun a b x y hx hy => ?_⟩, fun x y => (LinearMap.congr_fun₂
    (hom_ext₂ (𝒜 := 𝒜) (C := evenBr (B 1)) fun a b x y hx hy => ?_) x y).trans (evenBr_apply _ _ _)⟩
  · rw [Int.negOnePow_even _ (hk.mul_right _), one_smul]
    exact L a b x y hx hy
  · rw [f a b x y hx hy, L a b x y hx hy, evenBr_apply]
    noncomm_ring

end Graded

section LR

variable {K A L : Type*} [Field K] [CommRing A] [Algebra K A] [LieRing L] [LieAlgebra K L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra K A L]

theorem ext_one : (1 : ExteriorAlgebra A L) ∈ exteriorGrading K A L 0 :=
  SetLike.one_mem_graded (fun i : ℕ ↦ ⋀[A]^i L)

theorem ext_alg (a : A) : algebraMap A (ExteriorAlgebra A L) a ∈ exteriorGrading K A L 0 :=
  SetLike.algebraMap_mem_graded (fun i : ℕ ↦ ⋀[A]^i L) a

theorem ext_iota (X : L) : ExteriorAlgebra.ι A X ∈ exteriorGrading K A L 1 := by
  change ExteriorAlgebra.ι A X ∈ ⋀[A]^1 L
  simp only [ExteriorAlgebra.exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ _

theorem ext_neg {n : ℤ} (hn : n < 0) {x : ExteriorAlgebra A L}
    (hx : x ∈ exteriorGrading K A L n) : x = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  exact hx

theorem ext_mul (a b : ℤ) (x y : ExteriorAlgebra A L) (hx : x ∈ exteriorGrading K A L a)
    (hy : y ∈ exteriorGrading K A L b) : x * y ∈ exteriorGrading K A L (a + b) := by
  rcases a with a | a <;> rcases b with b | b
  · exact SetLike.mul_mem_graded (A := fun i : ℕ ↦ ⋀[A]^i L) hx hy
  all_goals simp_all [exteriorGrading]

theorem ext_zero {B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L}
    (h : ∀ (m n : ℕ) x y, x ∈ ⋀[A]^m L → y ∈ ⋀[A]^n L → B x y = 0) : B = 0 := by
  ext x y
  induction x using DirectSum.Decomposition.inductionOn (fun i : ℕ ↦ ⋀[A]^i L) with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | homogeneous x =>
    induction y using DirectSum.Decomposition.inductionOn (fun i : ℕ ↦ ⋀[A]^i L) with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | homogeneous y => exact h _ _ _ _ x.2 y.2

theorem ext_transposed [CharZero K]
    (B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L) :
    IsTransposedBracket (exteriorGrading K A L) (-1) B ↔ B = 0 := by
  refine ⟨fun hB => ext_zero fun m n x y hx hy => ?_, fun h => h ▸ zero_transposed _ _⟩
  rw [odd_formula ext_one ext_mul (by decide) hB m n x y hx hy,
    ext_neg (K := K) (by norm_num) (hB.degree 0 0 1 1 ext_one ext_one)]
  simp

theorem gen_zero {B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L}
    (hB : IsGerstenhaberBracket (exteriorGrading K A L) B) {a : ℤ} {x : ExteriorAlgebra A L}
    (hx : x ∈ exteriorGrading K A L a) (h0 : ∀ r : A, B x (algebraMap A _ r) = 0)
    (h1 : ∀ Y : L, B x (ExteriorAlgebra.ι A Y) = 0) (n : ℕ) (y : ExteriorAlgebra A L)
    (hy : y ∈ ⋀[A]^n L) : B x y = 0 := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => exact h0 r
  | add y z i hy hz ihy ihz => simp [ihy, ihz]
  | mem_mul m hm i y hy ih =>
    obtain ⟨Y, rfl⟩ := hm
    rw [hB.leibniz a 1 i x _ y hx (ext_iota Y) hy, h1, ih]
    simp

theorem sr_zero {B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L}
    (hB : IsSchoutenRinehartBracket K A L B) (h0 : ∀ (X : L) (a : A), ⁅X, a⁆ = 0)
    (h1 : ∀ X Y : L, ⁅X, Y⁆ = 0) : B = 0 := by
  have hG := hB.toIsGerstenhaberBracket
  have sk : ∀ a b x y, x ∈ exteriorGrading K A L a → y ∈ exteriorGrading K A L b → B y x = 0 →
      B x y = 0 := fun a b x y hx hy h => by rw [hB.skew a b x y hx hy, h, smul_zero, neg_zero]
  refine ext_zero fun m n x y hx hy => gen_zero hG (a := m) hx (fun r => ?_) (fun Y => ?_) n y hy
  · refine sk m 0 _ _ hx (ext_alg r) (gen_zero hG (ext_alg r) (fun s => ?_) (fun X => ?_) m x hx)
    · exact ext_neg (K := K) (by norm_num) (hB.degree 0 0 _ _ (ext_alg r) (ext_alg s))
    · exact sk 0 1 _ _ (ext_alg r) (ext_iota X) (by rw [hB.anchor, h0, map_zero])
  · exact sk m 1 _ _ hx (ext_iota Y) (gen_zero hG (ext_iota Y) (fun a => by rw [hB.anchor, h0, map_zero])
      (fun Z => by rw [hB.bracket, h1, map_zero]) m x hx)

end LR

end OMA.P_arxiv_2610_22629_c2

open OMA.S_arxiv_2610_22629_c2 OMA.P_arxiv_2610_22629_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22629_c2.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ _ 𝒜 _ hc k
    have h1 : (1 : A) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
    have hm : ∀ a b x y, x ∈ 𝒜 a → y ∈ 𝒜 b → x * y ∈ 𝒜 (a + b) :=
      fun a b x y hx hy => SetLike.mul_mem_graded hx hy
    refine ⟨fun hk => ⟨⟨fun B hB => (even_core hc hk hB).1, fun B hB C hC h => ?_, fun D hD => ?_⟩,
      fun B hB => (even_core hc hk hB).2⟩,
      fun hk => ⟨⟨fun B hB => by simpa using hB.degree 0 0 1 1 h1 h1, fun B hB C hC h => ?_,
        fun θ hθ => ⟨oddBr 𝒜 θ, oddBr_transposed hc hk hθ, ?_⟩⟩, fun B hB => odd_formula h1 hm hk hB⟩,
      fun hk hk0 hA B => ⟨fun hB => ?_, fun h => h ▸ zero_transposed _ _⟩⟩
    · ext x y
      rw [(even_core hc hk hB).2, (even_core hc hk hC).2, show B 1 = C 1 from h]
    · refine ⟨evenBr D, evenBr_transposed hc hk hD, ?_⟩
      have d1 : D 1 = 0 := by simpa using deriv_all hk hD 1 1
      ext x
      simp [evenBr_apply, d1]
    · refine hom_ext₂ (𝒜 := 𝒜) fun a b x y hx hy => ?_
      rw [odd_formula h1 hm hk hB a b x y hx hy, odd_formula h1 hm hk hC a b x y hx hy,
        show B 1 1 = C 1 1 from h]
    · simp [oddBr_apply θ 1 h1]
    · have h0 := hB.degree 0 0 1 1 h1 h1
      rw [hA _ (by omega)] at h0
      refine hom_ext₂ (𝒜 := 𝒜) fun a b x y hx hy => ?_
      simp [odd_formula h1 hm hk hB a b x y hx hy, (Submodule.mem_bot K).1 h0]
  · intro K A L _ _ _ _ _ _ _ _ _ _ B
    refine ⟨ext_transposed B, fun hB => (ext_transposed B).trans ⟨?_, fun h => sr_zero hB h.1 h.2⟩⟩
    rintro rfl
    exact ⟨fun X a => by simpa using (hB.anchor X a).symm, fun X Y => by simpa using (hB.bracket X Y).symm⟩
