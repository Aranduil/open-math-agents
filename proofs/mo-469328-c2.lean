import OMAStatements.S_mo_469328_c2

open OMA.S_mo_469328_c2

namespace OMA.P_mo_469328_c2

/-! ### Section 1: Smoothness and Fréchet derivative utilities -/

private lemma isSmooth_differentiable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : IsSmooth f) :
    Differentiable ℝ f :=
  hf.differentiable (by simp)

private lemma isSmooth_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : IsSmooth f) :
    IsSmooth (fderiv ℝ f) :=
  hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)

private lemma fderiv_fderiv_symm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : IsSmooth f) (p u v : E) :
    fderiv ℝ (fderiv ℝ f) p u v = fderiv ℝ (fderiv ℝ f) p v u := by
  have hle : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  exact (hf.contDiffAt (x := p)).isSymmSndFDerivAt hle |>.eq u v

private lemma flip_isBoundedLinearMap (d : ℕ) :
    IsBoundedLinearMap ℝ (fun T : Euc d →L[ℝ] Euc d →L[ℝ] Euc d => T.flip) :=
  { map_add := ContinuousLinearMap.flip_add
    map_smul := ContinuousLinearMap.flip_smul
    bound := ⟨1, zero_lt_one, fun T => by simp [ContinuousLinearMap.opNorm_flip]⟩ }

private lemma isSmooth_dualConn {d : ℕ} {Γ : Conn d} (hΓ : IsSmooth Γ) :
    IsSmooth (dualConn Γ) :=
  (flip_isBoundedLinearMap d).contDiff.comp hΓ

private lemma isSmooth_symConn {d : ℕ} {Γ : Conn d} (hΓ : IsSmooth Γ) :
    IsSmooth (symConn Γ) :=
  (hΓ.add (isSmooth_dualConn hΓ)).const_smul (1 / 2 : ℝ)

private lemma isSmooth_covDeriv {d : ℕ} {Γ : Conn d} {X Y : Euc d → Euc d}
    (hΓ : IsSmooth Γ) (hX : IsSmooth X) (hY : IsSmooth Y) :
    IsSmooth (covDeriv Γ X Y) :=
  ((isSmooth_fderiv hY).clm_apply hX).add ((hΓ.clm_apply hX).clm_apply hY)

private lemma isSmooth_lieBracket {d : ℕ} {X Y : Euc d → Euc d}
    (hX : IsSmooth X) (hY : IsSmooth Y) :
    IsSmooth (lieBracket X Y) :=
  ((isSmooth_fderiv hY).clm_apply hX).sub ((isSmooth_fderiv hX).clm_apply hY)

private lemma fderiv_clm_apply_eq {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} {g : E → F} {p : E}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (v : E) :
    fderiv ℝ (fun q => f q (g q)) p v = fderiv ℝ f p v (g p) + f p (fderiv ℝ g p v) := by
  have h := hf.hasFDerivAt.clm_apply hg.hasFDerivAt
  rw [h.fderiv]
  simp [add_comm]

private lemma fderiv_bilin_apply_eq {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Γ : E → F →L[ℝ] G →L[ℝ] H} {Y : E → F} {Z : E → G} {p : E}
    (hΓ : DifferentiableAt ℝ Γ p) (hY : DifferentiableAt ℝ Y p) (hZ : DifferentiableAt ℝ Z p)
    (v : E) :
    fderiv ℝ (fun q => Γ q (Y q) (Z q)) p v =
      fderiv ℝ Γ p v (Y p) (Z p) + Γ p (fderiv ℝ Y p v) (Z p) + Γ p (Y p) (fderiv ℝ Z p v) := by
  have hΓY : DifferentiableAt ℝ (fun q => Γ q (Y q)) p := hΓ.clm_apply hY
  rw [fderiv_clm_apply_eq hΓY hZ v, fderiv_clm_apply_eq hΓ hY v]
  simp

private lemma symConn_symm {d : ℕ} (Γ : Conn d) (p u v : Euc d) :
    symConn Γ p u v = symConn Γ p v u := by
  change (1 / 2 : ℝ) • (Γ p u v + Γ p v u) = (1 / 2 : ℝ) • (Γ p v u + Γ p u v)
  rw [add_comm]

private lemma symConn_diag {d : ℕ} (Γ : Conn d) (p v : Euc d) :
    symConn Γ p v v = Γ p v v := by
  change (1 / 2 : ℝ) • (Γ p v v + Γ p v v) = Γ p v v
  module

private lemma dualConn_symConn {d : ℕ} (Γ : Conn d) :
    dualConn (symConn Γ) = symConn Γ := by
  funext p
  exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => symConn_symm Γ p v u

private lemma fderiv_symConn_symm {d : ℕ} {Γ : Conn d} (hΓ : IsSmooth Γ) (p v u w : Euc d) :
    fderiv ℝ (symConn Γ) p v u w = fderiv ℝ (symConn Γ) p v w u := by
  have hS : DifferentiableAt ℝ (symConn Γ) p := isSmooth_differentiable (isSmooth_symConn hΓ) p
  have h1 : fderiv ℝ (fun q => symConn Γ q u w) p v = fderiv ℝ (symConn Γ) p v u w := by
    have h := fderiv_bilin_apply_eq hS (differentiableAt_const u) (differentiableAt_const w) v
    simpa [fderiv_const_apply] using h
  have h2 : fderiv ℝ (fun q => symConn Γ q w u) p v = fderiv ℝ (symConn Γ) p v w u := by
    have h := fderiv_bilin_apply_eq hS (differentiableAt_const w) (differentiableAt_const u) v
    simpa [fderiv_const_apply] using h
  have heq : (fun q => symConn Γ q u w) = fun q => symConn Γ q w u :=
    funext fun q => symConn_symm Γ q u w
  rw [← h1, ← h2, heq]

/-! ### Section 2: Part 1 and Part 2 (Kobayashi-Nomizu Prop. VI.2.5 and torsion split) -/

private lemma torsion_eq {d : ℕ} (Γ : Conn d) (X Y : Euc d → Euc d) (p : Euc d) :
    torsion Γ X Y p = Γ p (X p) (Y p) - Γ p (Y p) (X p) := by
  unfold torsion covDeriv lieBracket
  abel

private lemma torsion_skew {d : ℕ} (Γ : Conn d) (X Y : Euc d → Euc d) (p : Euc d) :
    torsion Γ X Y p = -torsion Γ Y X p := by
  rw [torsion_eq, torsion_eq]
  abel

private lemma isSmooth_torsion {d : ℕ} {Γ : Conn d} {X Y : Euc d → Euc d}
    (hΓ : IsSmooth Γ) (hX : IsSmooth X) (hY : IsSmooth Y) :
    IsSmooth (torsion Γ X Y) := by
  have heq : torsion Γ X Y = fun p => Γ p (X p) (Y p) - Γ p (Y p) (X p) :=
    funext fun p => torsion_eq Γ X Y p
  rw [heq]
  exact ((hΓ.clm_apply hX).clm_apply hY).sub ((hΓ.clm_apply hY).clm_apply hX)

private lemma covDeriv_dualConn_eq {d : ℕ} (Γ : Conn d) (A B : Euc d → Euc d) (p : Euc d) :
    covDeriv (dualConn Γ) B A p = covDeriv Γ A B p - lieBracket A B p := by
  unfold covDeriv dualConn lieBracket
  simp only [ContinuousLinearMap.flip_apply]
  abel

private lemma covDeriv_split {d : ℕ} (Γ : Conn d) (A B : Euc d → Euc d) (p : Euc d) :
    covDeriv Γ A B p = covDeriv (symConn Γ) A B p + (1 / 2 : ℝ) • torsion Γ A B p := by
  rw [torsion_eq]
  change fderiv ℝ B p (A p) + Γ p (A p) (B p) =
    (fderiv ℝ B p (A p) + (1 / 2 : ℝ) • (Γ p (A p) (B p) + Γ p (B p) (A p))) +
      (1 / 2 : ℝ) • (Γ p (A p) (B p) - Γ p (B p) (A p))
  module

private lemma lieBracket_skew {d : ℕ} (X Y : Euc d → Euc d) (p : Euc d) :
    lieBracket Y X p = -lieBracket X Y p := by
  unfold lieBracket
  abel

private lemma lieBracket_neg_right {d : ℕ} (X Y : Euc d → Euc d) (p : Euc d) :
    lieBracket X (fun q => -Y q) p = -lieBracket X Y p := by
  unfold lieBracket
  rw [fderiv_fun_neg]
  simp only [neg_apply, map_neg]
  abel

private lemma lieBracket_add_right {d : ℕ} {X Y₁ Y₂ : Euc d → Euc d} {p : Euc d}
    (h1 : DifferentiableAt ℝ Y₁ p) (h2 : DifferentiableAt ℝ Y₂ p) :
    lieBracket X (fun q => Y₁ q + Y₂ q) p = lieBracket X Y₁ p + lieBracket X Y₂ p := by
  unfold lieBracket
  rw [fderiv_fun_add h1 h2]
  simp only [add_apply, map_add]
  abel

private lemma lieBracket_smul_right {d : ℕ} {X Y : Euc d → Euc d} {p : Euc d}
    (c : ℝ) (hY : DifferentiableAt ℝ Y p) :
    lieBracket X (fun q => c • Y q) p = c • lieBracket X Y p := by
  unfold lieBracket
  rw [fderiv_fun_const_smul hY]
  simp only [smul_apply, map_smul, smul_sub]

private lemma covDeriv_sub_right {d : ℕ} {Γ : Conn d} {X Y₁ Y₂ : Euc d → Euc d} {p : Euc d}
    (h1 : DifferentiableAt ℝ Y₁ p) (h2 : DifferentiableAt ℝ Y₂ p) :
    covDeriv Γ X (fun q => Y₁ q - Y₂ q) p = covDeriv Γ X Y₁ p - covDeriv Γ X Y₂ p := by
  unfold covDeriv
  rw [fderiv_fun_sub h1 h2]
  simp only [sub_apply, map_sub]
  abel

private lemma covDeriv_neg_left {d : ℕ} (Γ : Conn d) (X Y : Euc d → Euc d) (p : Euc d) :
    covDeriv Γ (fun q => -X q) Y p = -covDeriv Γ X Y p := by
  unfold covDeriv
  simp only [map_neg, neg_apply]
  abel

private lemma lieDerivConn_eq_KN {d : ℕ} {Γ : Conn d} {X Y Z : Euc d → Euc d}
    (hΓ : IsSmooth Γ) (hX : IsSmooth X) (hZ : IsSmooth Z) (p : Euc d) :
    lieDerivConn Γ X Y Z p =
      covDeriv Γ Y (covDeriv (dualConn Γ) Z X) p -
        covDeriv (dualConn Γ) (covDeriv Γ Y Z) X p -
        curvature Γ Y X Z p := by
  have h1 : covDeriv (dualConn Γ) Z X = fun q => covDeriv Γ X Z q - lieBracket X Z q :=
    funext fun q => covDeriv_dualConn_eq Γ X Z q
  have h2 : covDeriv (dualConn Γ) (covDeriv Γ Y Z) X p =
      covDeriv Γ X (covDeriv Γ Y Z) p - lieBracket X (covDeriv Γ Y Z) p :=
    covDeriv_dualConn_eq Γ X (covDeriv Γ Y Z) p
  have h3 : lieBracket Y X = fun q => -lieBracket X Y q :=
    funext fun q => lieBracket_skew X Y q
  have hd1 : DifferentiableAt ℝ (covDeriv Γ X Z) p :=
    isSmooth_differentiable (isSmooth_covDeriv hΓ hX hZ) p
  have hd2 : DifferentiableAt ℝ (lieBracket X Z) p :=
    isSmooth_differentiable (isSmooth_lieBracket hX hZ) p
  rw [h1, covDeriv_sub_right hd1 hd2, h2]
  unfold curvature lieDerivConn
  rw [h3, covDeriv_neg_left]
  abel

private lemma lieDerivConn_split {d : ℕ} {Γ : Conn d} {X Y Z : Euc d → Euc d}
    (hΓ : IsSmooth Γ) (hY : IsSmooth Y) (hZ : IsSmooth Z) (p : Euc d) :
    lieDerivConn Γ X Y Z p =
      lieDerivConn (symConn Γ) X Y Z p + (1 / 2 : ℝ) • lieDerivTorsion Γ X Y Z p := by
  have hcs : covDeriv Γ Y Z =
      fun q => covDeriv (symConn Γ) Y Z q + (1 / 2 : ℝ) • torsion Γ Y Z q :=
    funext fun q => covDeriv_split Γ Y Z q
  have hd1 : DifferentiableAt ℝ (covDeriv (symConn Γ) Y Z) p :=
    isSmooth_differentiable (isSmooth_covDeriv (isSmooth_symConn hΓ) hY hZ) p
  have hd2 : DifferentiableAt ℝ (torsion Γ Y Z) p :=
    isSmooth_differentiable (isSmooth_torsion hΓ hY hZ) p
  have hd2s : DifferentiableAt ℝ (fun q => (1 / 2 : ℝ) • torsion Γ Y Z q) p :=
    hd2.const_smul (1 / 2 : ℝ)
  unfold lieDerivConn lieDerivTorsion
  rw [hcs, lieBracket_add_right hd1 hd2s, lieBracket_smul_right (1 / 2 : ℝ) hd2,
    covDeriv_split Γ (lieBracket X Y) Z p, covDeriv_split Γ Y (lieBracket X Z) p]
  module

private lemma lieDerivConn_eq_tensor {d : ℕ} {Γ : Conn d} {X Y Z : Euc d → Euc d}
    (hΓ : IsSmooth Γ) (hX : IsSmooth X) (hY : IsSmooth Y) (hZ : IsSmooth Z) (p : Euc d) :
    lieDerivConn Γ X Y Z p =
      fderiv ℝ (fderiv ℝ X) p (Y p) (Z p) +
        fderiv ℝ Γ p (X p) (Y p) (Z p) -
        fderiv ℝ X p (Γ p (Y p) (Z p)) +
        Γ p (fderiv ℝ X p (Y p)) (Z p) +
        Γ p (Y p) (fderiv ℝ X p (Z p)) := by
  have hdΓ := isSmooth_differentiable hΓ p
  have hdX := isSmooth_differentiable hX p
  have hdY := isSmooth_differentiable hY p
  have hdZ := isSmooth_differentiable hZ p
  have hdDX := isSmooth_differentiable (isSmooth_fderiv hX) p
  have hdDZ := isSmooth_differentiable (isSmooth_fderiv hZ) p
  have hdDZY : DifferentiableAt ℝ (fun q => fderiv ℝ Z q (Y q)) p := hdDZ.clm_apply hdY
  have hdΓYZ : DifferentiableAt ℝ (fun q => Γ q (Y q) (Z q)) p :=
    (hdΓ.clm_apply hdY).clm_apply hdZ
  have hdDZX : DifferentiableAt ℝ (fun q => fderiv ℝ Z q (X q)) p := hdDZ.clm_apply hdX
  have hdDXZ : DifferentiableAt ℝ (fun q => fderiv ℝ X q (Z q)) p := hdDX.clm_apply hdZ
  have h1 : fderiv ℝ (covDeriv Γ Y Z) p (X p) =
      fderiv ℝ (fderiv ℝ Z) p (X p) (Y p) + fderiv ℝ Z p (fderiv ℝ Y p (X p)) +
        (fderiv ℝ Γ p (X p) (Y p) (Z p) + Γ p (fderiv ℝ Y p (X p)) (Z p) +
          Γ p (Y p) (fderiv ℝ Z p (X p))) := by
    unfold covDeriv
    rw [fderiv_fun_add hdDZY hdΓYZ]
    simp only [add_apply]
    rw [fderiv_clm_apply_eq hdDZ hdY (X p), fderiv_bilin_apply_eq hdΓ hdY hdZ (X p)]
  have h2 : fderiv ℝ (lieBracket X Z) p (Y p) =
      (fderiv ℝ (fderiv ℝ Z) p (Y p) (X p) + fderiv ℝ Z p (fderiv ℝ X p (Y p))) -
        (fderiv ℝ (fderiv ℝ X) p (Y p) (Z p) + fderiv ℝ X p (fderiv ℝ Z p (Y p))) := by
    unfold lieBracket
    rw [fderiv_fun_sub hdDZX hdDXZ]
    simp only [sub_apply]
    rw [fderiv_clm_apply_eq hdDZ hdX (Y p), fderiv_clm_apply_eq hdDX hdZ (Y p)]
  have hsymZ : fderiv ℝ (fderiv ℝ Z) p (X p) (Y p) = fderiv ℝ (fderiv ℝ Z) p (Y p) (X p) :=
    fderiv_fderiv_symm hZ p (X p) (Y p)
  unfold lieDerivConn
  have hcov : covDeriv Γ Y (lieBracket X Z) p =
      fderiv ℝ (lieBracket X Z) p (Y p) + Γ p (Y p) (lieBracket X Z p) := rfl
  have hcov2 : covDeriv Γ (lieBracket X Y) Z p =
      fderiv ℝ Z p (lieBracket X Y p) + Γ p (lieBracket X Y p) (Z p) := rfl
  have hbr : lieBracket X (covDeriv Γ Y Z) p =
      fderiv ℝ (covDeriv Γ Y Z) p (X p) - fderiv ℝ X p (covDeriv Γ Y Z p) := rfl
  rw [hbr, hcov2, hcov, h1, h2, hsymZ]
  simp only [covDeriv, lieBracket, map_add, map_sub, sub_apply]
  abel

private lemma lieDerivConn_symConn_symm {d : ℕ} {Γ : Conn d} {X Y Z : Euc d → Euc d}
    (hΓ : IsSmooth Γ) (hX : IsSmooth X) (hY : IsSmooth Y) (hZ : IsSmooth Z) (p : Euc d) :
    lieDerivConn (symConn Γ) X Y Z p = lieDerivConn (symConn Γ) X Z Y p := by
  have hS := isSmooth_symConn hΓ
  rw [lieDerivConn_eq_tensor hS hX hY hZ p, lieDerivConn_eq_tensor hS hX hZ hY p]
  rw [fderiv_fderiv_symm hX p (Y p) (Z p),
    fderiv_symConn_symm hΓ p (X p) (Y p) (Z p),
    symConn_symm Γ p (Y p) (Z p),
    symConn_symm Γ p (fderiv ℝ X p (Y p)) (Z p),
    symConn_symm Γ p (Y p) (fderiv ℝ X p (Z p))]
  abel

private lemma lieDerivTorsion_skew {d : ℕ} (Γ : Conn d) (X Y Z : Euc d → Euc d) (p : Euc d) :
    lieDerivTorsion Γ X Y Z p = -lieDerivTorsion Γ X Z Y p := by
  have ht : torsion Γ Y Z = fun q => -torsion Γ Z Y q :=
    funext fun q => torsion_skew Γ Y Z q
  unfold lieDerivTorsion
  rw [ht, lieBracket_neg_right, torsion_skew Γ (lieBracket X Y) Z p,
    torsion_skew Γ Y (lieBracket X Z) p]
  abel

private lemma lieDerivConn_eq_zero_iff {d : ℕ} {Γ : Conn d} (hΓ : IsSmooth Γ)
    {X : Euc d → Euc d} (hX : IsSmooth X) :
    (∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivConn Γ X Y Z p = 0) ↔
      (∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivConn (symConn Γ) X Y Z p = 0) ∧
      (∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivTorsion Γ X Y Z p = 0) := by
  constructor
  · intro h
    have hS : ∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivConn (symConn Γ) X Y Z p = 0 := by
      intro Y Z hY hZ p
      have h1 := h Y Z hY hZ p
      have h2 := h Z Y hZ hY p
      rw [lieDerivConn_split hΓ hY hZ p] at h1
      rw [lieDerivConn_split hΓ hZ hY p, ← lieDerivConn_symConn_symm hΓ hX hY hZ p,
        lieDerivTorsion_skew Γ X Z Y p] at h2
      have hadd : (2 : ℝ) • lieDerivConn (symConn Γ) X Y Z p = 0 := by
        have := congrArg₂ (· + ·) h1 h2
        simpa [two_smul, smul_neg, add_assoc] using this
      exact (smul_eq_zero.mp hadd).resolve_left (by norm_num)
    refine ⟨hS, ?_⟩
    intro Y Z hY hZ p
    have h1 := h Y Z hY hZ p
    rw [lieDerivConn_split hΓ hY hZ p, hS Y Z hY hZ p, zero_add] at h1
    exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
  · rintro ⟨hS, hT⟩ Y Z hY hZ p
    rw [lieDerivConn_split hΓ hY hZ p, hS Y Z hY hZ p, hT Y Z hY hZ p]
    simp

/-! ### Section 3: Geodesics, flows, connection preservation, and infinitesimal equivalence -/

private lemma isLocalGeodesic_iff_symConn {d : ℕ} (Γ : Conn d) (δ : ℝ) (c : ℝ → Euc d) :
    IsLocalGeodesic Γ δ c ↔ IsLocalGeodesic (symConn Γ) δ c := by
  unfold IsLocalGeodesic
  simp only [symConn_diag]

private lemma flow_space_smooth {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (t : ℝ) : IsSmooth (Φ t) :=
  hΦ.1.comp (contDiff_const.prodMk contDiff_id)

private lemma flow_inv_left {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (t : ℝ) (p : Euc d) : Φ (-t) (Φ t p) = p := by
  rcases hΦ with ⟨_, h0, hadd, _⟩
  rw [hadd, neg_add_cancel, h0]

private lemma fderiv_flow_comp_inv {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (t : ℝ) (p : Euc d) :
    (fderiv ℝ (Φ (-t)) (Φ t p)).comp (fderiv ℝ (Φ t) p) = ContinuousLinearMap.id ℝ (Euc d) := by
  have h1 : HasFDerivAt (Φ t) (fderiv ℝ (Φ t) p) p :=
    (isSmooth_differentiable (flow_space_smooth hΦ t) p).hasFDerivAt
  have h2 : HasFDerivAt (Φ (-t)) (fderiv ℝ (Φ (-t)) (Φ t p)) (Φ t p) :=
    (isSmooth_differentiable (flow_space_smooth hΦ (-t)) (Φ t p)).hasFDerivAt
  have hc := h2.comp p h1
  have heq : (fun q => Φ (-t) (Φ t q)) = id := funext (flow_inv_left hΦ t)
  change HasFDerivAt (fun q => Φ (-t) (Φ t q)) _ p at hc
  rw [heq] at hc
  exact hc.unique (hasFDerivAt_id p)

private lemma fderiv_flow_inv_comp {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (t : ℝ) (p : Euc d) :
    (fderiv ℝ (Φ t) (Φ (-t) p)).comp (fderiv ℝ (Φ (-t)) p) = ContinuousLinearMap.id ℝ (Euc d) := by
  simpa using fderiv_flow_comp_inv hΦ (-t) p

private lemma preservesConn_flow_iff_bilin {d : ℕ} (Γ' : Conn d)
    {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d} (hΦ : IsSmoothFlow Φ X) (t : ℝ) :
    PreservesConn Γ' (Φ t) (Φ (-t)) ↔
      ∀ p u v : Euc d,
        fderiv ℝ (fderiv ℝ (Φ t)) p u v +
          Γ' (Φ t p) (fderiv ℝ (Φ t) p u) (fderiv ℝ (Φ t) p v) =
        fderiv ℝ (Φ t) p (Γ' p u v) := by
  have hφ : IsSmooth (Φ t) := flow_space_smooth hΦ t
  have hψ : IsSmooth (Φ (-t)) := flow_space_smooth hΦ (-t)
  have hkey : ∀ (Y Z : Euc d → Euc d), IsSmooth Y → IsSmooth Z → ∀ p : Euc d,
      covDeriv Γ' (pushVF (Φ t) (Φ (-t)) Y) (pushVF (Φ t) (Φ (-t)) Z) (Φ t p) =
        fderiv ℝ (fderiv ℝ (Φ t)) p (Y p) (Z p) +
          fderiv ℝ (Φ t) p (fderiv ℝ Z p (Y p)) +
          Γ' (Φ t p) (fderiv ℝ (Φ t) p (Y p)) (fderiv ℝ (Φ t) p (Z p)) := by
    intro Y Z _ hZ p
    have hpZ_smooth : IsSmooth (pushVF (Φ t) (Φ (-t)) Z) :=
      ((isSmooth_fderiv hφ).comp hψ).clm_apply (hZ.comp hψ)
    have hcomp_eq : (fun q => pushVF (Φ t) (Φ (-t)) Z (Φ t q)) =
        fun q => fderiv ℝ (Φ t) q (Z q) :=
      funext fun q => by simp only [pushVF, flow_inv_left hΦ t q]
    have hd1 : HasFDerivAt (pushVF (Φ t) (Φ (-t)) Z)
        (fderiv ℝ (pushVF (Φ t) (Φ (-t)) Z) (Φ t p)) (Φ t p) :=
      (isSmooth_differentiable hpZ_smooth (Φ t p)).hasFDerivAt
    have hd2 : HasFDerivAt (Φ t) (fderiv ℝ (Φ t) p) p :=
      (isSmooth_differentiable hφ p).hasFDerivAt
    have hcomp := hd1.comp p hd2
    change HasFDerivAt (fun q => pushVF (Φ t) (Φ (-t)) Z (Φ t q)) _ p at hcomp
    rw [hcomp_eq] at hcomp
    have hfd : fderiv ℝ (pushVF (Φ t) (Φ (-t)) Z) (Φ t p) (fderiv ℝ (Φ t) p (Y p)) =
        fderiv ℝ (fderiv ℝ (Φ t)) p (Y p) (Z p) + fderiv ℝ (Φ t) p (fderiv ℝ Z p (Y p)) := by
      have heq := congrArg (fun L => L (Y p)) hcomp.fderiv
      simp only [ContinuousLinearMap.comp_apply] at heq
      rw [← heq]
      exact fderiv_clm_apply_eq (isSmooth_differentiable (isSmooth_fderiv hφ) p)
        (isSmooth_differentiable hZ p) (Y p)
    unfold covDeriv
    simp only [pushVF, flow_inv_left hΦ t p]
    rw [hfd]
  constructor
  · intro hpres p u v
    have h := hpres (fun _ => u) (fun _ => v) contDiff_const contDiff_const p
    rw [hkey (fun _ => u) (fun _ => v) contDiff_const contDiff_const p] at h
    unfold covDeriv at h
    rw [fderiv_const_apply] at h
    simp only [zero_apply, map_zero, add_zero, zero_add] at h
    exact h.symm
  · intro hbil Y Z hY hZ p
    rw [hkey Y Z hY hZ p]
    unfold covDeriv
    rw [map_add, ← hbil p (Y p) (Z p)]
    abel

private lemma deriv_comp_flow {d : ℕ} {φ : Euc d → Euc d} (hφ : IsSmooth φ)
    {δ : ℝ} {c : ℝ → Euc d} (hc : ContDiffOn ℝ (2 : ℕ∞) c (Set.Ioo (-δ) δ))
    {s : ℝ} (hs : s ∈ Set.Ioo (-δ) δ) :
    deriv (fun r => φ (c r)) s = fderiv ℝ φ (c s) (deriv c s) := by
  have hc1 : DifferentiableAt ℝ c s :=
    (hc.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hφd : HasFDerivAt φ (fderiv ℝ φ (c s)) (c s) :=
    (isSmooth_differentiable hφ (c s)).hasFDerivAt
  exact (hφd.comp_hasDerivAt s hc1.hasDerivAt).deriv

private lemma deriv2_comp_flow {d : ℕ} {φ : Euc d → Euc d} (hφ : IsSmooth φ)
    {δ : ℝ} {c : ℝ → Euc d} (hc : ContDiffOn ℝ (2 : ℕ∞) c (Set.Ioo (-δ) δ))
    {s : ℝ} (hs : s ∈ Set.Ioo (-δ) δ) :
    deriv (deriv (fun r => φ (c r))) s =
      fderiv ℝ (fderiv ℝ φ) (c s) (deriv c s) (deriv c s) +
        fderiv ℝ φ (c s) (deriv (deriv c) s) := by
  have hev : deriv (fun r => φ (c r)) =ᶠ[nhds s] fun r => fderiv ℝ φ (c r) (deriv c r) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact deriv_comp_flow hφ hc hr
  rw [hev.deriv_eq]
  have hcAt : ContDiffAt ℝ (2 : ℕ∞) c s := hc.contDiffAt (isOpen_Ioo.mem_nhds hs)
  have hc1 : DifferentiableAt ℝ c s := hcAt.differentiableAt (by simp)
  have hdc1 : DifferentiableAt ℝ (deriv c) s := by
    have hfd : ContDiffAt ℝ (1 : ℕ∞) (fderiv ℝ c) s :=
      hcAt.fderiv_right (m := (1 : ℕ∞)) (by norm_cast)
    have hclm : ContDiffAt ℝ (1 : ℕ∞) (fun r => fderiv ℝ c r (1 : ℝ)) s :=
      hfd.clm_apply contDiffAt_const
    have hev_deriv : deriv c =ᶠ[nhds s] fun r => fderiv ℝ c r (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      have hcr : DifferentiableAt ℝ c r :=
        (hc.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hr)
      exact hcr.hasFDerivAt.hasDerivAt.deriv
    exact (hclm.differentiableAt (by simp)).congr_of_eventuallyEq hev_deriv
  have h1 : HasDerivAt (fun r => fderiv ℝ φ (c r))
      (fderiv ℝ (fderiv ℝ φ) (c s) (deriv c s)) s :=
    ((isSmooth_differentiable (isSmooth_fderiv hφ) (c s)).hasFDerivAt).comp_hasDerivAt s
      hc1.hasDerivAt
  have h2 : HasDerivAt (deriv c) (deriv (deriv c) s) s := hdc1.hasDerivAt
  have hprod := h1.clm_apply h2
  rw [hprod.deriv, add_comm]

private lemma isExpPreservingFlow_iff_preservesConn_symConn {d : ℕ} {Γ : Conn d}
    (hgeo : HasLocalGeodesics Γ)
    {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d} (hΦ : IsSmoothFlow Φ X) :
    IsExpPreservingFlow Γ Φ ↔ ∀ t, PreservesConn (symConn Γ) (Φ t) (Φ (-t)) := by
  constructor
  · intro hexp t
    rw [preservesConn_flow_iff_bilin (symConn Γ) hΦ t]
    intro p u v
    let B : Euc d → Euc d → Euc d := fun w₁ w₂ =>
      fderiv ℝ (fderiv ℝ (Φ t)) p w₁ w₂ +
        symConn Γ (Φ t p) (fderiv ℝ (Φ t) p w₁) (fderiv ℝ (Φ t) p w₂) -
        fderiv ℝ (Φ t) p (symConn Γ p w₁ w₂)
    have hdiag : ∀ w : Euc d, B w w = 0 := by
      intro w
      rcases hgeo p w with ⟨δ, c, hcg, hc0, hdc0⟩
      have hcgS : IsLocalGeodesic (symConn Γ) δ c :=
        (isLocalGeodesic_iff_symConn Γ δ c).mp hcg
      have hφcS : IsLocalGeodesic (symConn Γ) δ (fun r => Φ t (c r)) :=
        (isLocalGeodesic_iff_symConn Γ δ _).mp (hexp t δ c hcg)
      have h0mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hcgS.1, hcgS.1⟩
      have heq1 := hcgS.2.2 0 h0mem
      have heq2 := hφcS.2.2 0 h0mem
      have hφ : IsSmooth (Φ t) := flow_space_smooth hΦ t
      dsimp only at heq2
      rw [deriv2_comp_flow hφ hcgS.2.1 h0mem, deriv_comp_flow hφ hcgS.2.1 h0mem, hc0, hdc0] at heq2
      rw [hc0, hdc0] at heq1
      have hc2 : deriv (deriv c) 0 = -symConn Γ p w w := eq_neg_of_add_eq_zero_left heq1
      rw [hc2, map_neg] at heq2
      dsimp only [B]
      rw [← heq2]
      abel
    have hsymm : B u v = B v u := by
      dsimp only [B]
      rw [fderiv_fderiv_symm (flow_space_smooth hΦ t) p u v,
        symConn_symm Γ (Φ t p) (fderiv ℝ (Φ t) p u) (fderiv ℝ (Φ t) p v),
        symConn_symm Γ p u v]
    have hpol : B (u + v) (u + v) = B u u + B v v + B u v + B v u := by
      dsimp only [B]
      simp only [map_add, add_apply]
      abel
    have h2 : (2 : ℝ) • B u v = 0 := by
      have hu := hdiag u
      have hv := hdiag v
      have huv := hdiag (u + v)
      rw [hpol, hu, hv, ← hsymm] at huv
      simpa [two_smul] using huv
    have hB : B u v = 0 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
    exact sub_eq_zero.mp hB
  · intro hpres t δ c hcg
    have hcgS : IsLocalGeodesic (symConn Γ) δ c := (isLocalGeodesic_iff_symConn Γ δ c).mp hcg
    rw [isLocalGeodesic_iff_symConn Γ δ]
    have hφ : IsSmooth (Φ t) := flow_space_smooth hΦ t
    have hbil := (preservesConn_flow_iff_bilin (symConn Γ) hΦ t).mp (hpres t)
    refine ⟨hcgS.1, (hφ.of_le (WithTop.coe_le_coe.mpr le_top)).comp_contDiffOn hcgS.2.1, ?_⟩
    intro s hs
    rw [deriv2_comp_flow hφ hcgS.2.1 hs, deriv_comp_flow hφ hcgS.2.1 hs]
    have hc2 : deriv (deriv c) s = -symConn Γ (c s) (deriv c s) (deriv c s) :=
      eq_neg_of_add_eq_zero_left (hcgS.2.2 s hs)
    rw [hc2, map_neg]
    have hb := hbil (c s) (deriv c s) (deriv c s)
    calc fderiv ℝ (fderiv ℝ (Φ t)) (c s) (deriv c s) (deriv c s) +
          -fderiv ℝ (Φ t) (c s) (symConn Γ (c s) (deriv c s) (deriv c s)) +
          symConn Γ (Φ t (c s)) (fderiv ℝ (Φ t) (c s) (deriv c s))
            (fderiv ℝ (Φ t) (c s) (deriv c s))
        = (fderiv ℝ (fderiv ℝ (Φ t)) (c s) (deriv c s) (deriv c s) +
            symConn Γ (Φ t (c s)) (fderiv ℝ (Φ t) (c s) (deriv c s))
              (fderiv ℝ (Φ t) (c s) (deriv c s))) -
          fderiv ℝ (Φ t) (c s) (symConn Γ (c s) (deriv c s) (deriv c s)) := by abel
      _ = 0 := by rw [hb, sub_self]

/-! ### Section 4: Differentiating the flow in time and cocycle identity -/

private lemma flow_fderiv_time {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (t : ℝ) (p : Euc d) :
    fderiv ℝ (fun tp : ℝ × Euc d => Φ tp.1 tp.2) (t, p) (1, 0) = X (Φ t p) := by
  let G : ℝ × Euc d → Euc d := fun tp => Φ tp.1 tp.2
  have hG : DifferentiableAt ℝ G (t, p) := (isSmooth_differentiable hΦ.1) (t, p)
  have hin : HasDerivAt (fun s : ℝ => (s, p)) ((1 : ℝ), (0 : Euc d)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t p)
  have hc := hG.hasFDerivAt.comp_hasDerivAt t hin
  rw [← hΦ.2.2.2 t p]
  exact hc.deriv.symm

private lemma flow_fderiv_space {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (t : ℝ) (p u : Euc d) :
    fderiv ℝ (fun tp : ℝ × Euc d => Φ tp.1 tp.2) (t, p) (0, u) = fderiv ℝ (Φ t) p u := by
  let G : ℝ × Euc d → Euc d := fun tp => Φ tp.1 tp.2
  have hG : DifferentiableAt ℝ G (t, p) := (isSmooth_differentiable hΦ.1) (t, p)
  have hin : HasFDerivAt (fun q : Euc d => (t, q)) (ContinuousLinearMap.inr ℝ ℝ (Euc d)) p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  have hc := hG.hasFDerivAt.comp p hin
  change HasFDerivAt (Φ t) _ p at hc
  have heq := congrArg (fun L => L u) hc.fderiv
  simpa [G] using heq.symm

private lemma hasDerivAt_flow_val {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (p : Euc d) :
    HasDerivAt (fun t => Φ t p) (X p) 0 := by
  have hd : DifferentiableAt ℝ (fun t => Φ t p) 0 := by
    have hG : Differentiable ℝ (fun tp : ℝ × Euc d => Φ tp.1 tp.2) := isSmooth_differentiable hΦ.1
    exact (hG.comp (differentiable_id.prodMk (differentiable_const p))) 0
  have hderiv : deriv (fun t => Φ t p) 0 = X p := by
    rw [hΦ.2.2.2 0 p, hΦ.2.1 p]
  rw [← hderiv]
  exact hd.hasDerivAt

private lemma hasDerivAt_flow_fderiv {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (p u : Euc d) :
    HasDerivAt (fun t => fderiv ℝ (Φ t) p u) (fderiv ℝ X p u) 0 := by
  let G : ℝ × Euc d → Euc d := fun tp => Φ tp.1 tp.2
  have hG : IsSmooth G := hΦ.1
  let G₁ : ℝ × Euc d → Euc d := fun tp => fderiv ℝ G tp (0, u)
  have hG₁ : IsSmooth G₁ := (isSmooth_fderiv hG).clm_apply contDiff_const
  have hG₁_eq : ∀ t q, G₁ (t, q) = fderiv ℝ (Φ t) q u := fun t q => flow_fderiv_space hΦ t q u
  have hin : HasDerivAt (fun t : ℝ => (t, p)) ((1 : ℝ), (0 : Euc d)) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 p)
  have hd1 : HasDerivAt (G₁ ∘ fun t : ℝ => (t, p)) (fderiv ℝ G₁ (0, p) (1, 0)) 0 :=
    ((isSmooth_differentiable hG₁) (0, p)).hasFDerivAt.comp_hasDerivAt 0 hin
  change HasDerivAt (fun t => G₁ (t, p)) (fderiv ℝ G₁ (0, p) (1, 0)) 0 at hd1
  have hderiv_val : fderiv ℝ G₁ (0, p) (1, 0) = fderiv ℝ X p u := by
    have hstep1 : fderiv ℝ G₁ (0, p) (1, 0) = fderiv ℝ (fderiv ℝ G) (0, p) (1, 0) (0, u) := by
      have h := fderiv_clm_apply_eq (isSmooth_differentiable (isSmooth_fderiv hG) (0, p))
        (differentiableAt_const ((0 : ℝ), u)) ((1 : ℝ), (0 : Euc d))
      simpa [G₁] using h
    have hstep2 : fderiv ℝ (fderiv ℝ G) (0, p) (1, 0) (0, u) =
        fderiv ℝ (fderiv ℝ G) (0, p) (0, u) (1, 0) :=
      fderiv_fderiv_symm hG (0, p) (1, 0) (0, u)
    let Gt : ℝ × Euc d → Euc d := fun tp => fderiv ℝ G tp (1, 0)
    have hGt : IsSmooth Gt := (isSmooth_fderiv hG).clm_apply contDiff_const
    have hstep3 : fderiv ℝ (fderiv ℝ G) (0, p) (0, u) (1, 0) = fderiv ℝ Gt (0, p) (0, u) := by
      have h := fderiv_clm_apply_eq (isSmooth_differentiable (isSmooth_fderiv hG) (0, p))
        (differentiableAt_const ((1 : ℝ), (0 : Euc d))) ((0 : ℝ), u)
      simpa [Gt] using h.symm
    have hstep4 : fderiv ℝ Gt (0, p) (0, u) = fderiv ℝ X p u := by
      have hin2 : HasFDerivAt (fun q : Euc d => ((0 : ℝ), q))
          (ContinuousLinearMap.inr ℝ ℝ (Euc d)) p :=
        (hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_id p)
      have hc := ((isSmooth_differentiable hGt) (0, p)).hasFDerivAt.comp p hin2
      have hcomp_eq : (fun q => Gt (0, q)) = X := funext fun q => by
        dsimp only [Gt, G]
        rw [flow_fderiv_time hΦ 0 q, hΦ.2.1 q]
      change HasFDerivAt (fun q => Gt (0, q)) _ p at hc
      rw [hcomp_eq] at hc
      have heq := congrArg (fun L => L u) hc.fderiv
      simpa using heq.symm
    rw [hstep1, hstep2, hstep3, hstep4]
  have hfun : (fun t => G₁ (t, p)) = fun t => fderiv ℝ (Φ t) p u := funext fun t => hG₁_eq t p
  rw [hfun, hderiv_val] at hd1
  exact hd1

private lemma hasDerivAt_flow_fderiv2 {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (hX : IsSmooth X) (p u v : Euc d) :
    HasDerivAt (fun t => fderiv ℝ (fderiv ℝ (Φ t)) p u v)
      (fderiv ℝ (fderiv ℝ X) p u v) 0 := by
  let G : ℝ × Euc d → Euc d := fun tp => Φ tp.1 tp.2
  have hG : IsSmooth G := hΦ.1
  let G₁ : ℝ × Euc d → Euc d := fun tp => fderiv ℝ G tp (0, u)
  have hG₁ : IsSmooth G₁ := (isSmooth_fderiv hG).clm_apply contDiff_const
  let G₂ : ℝ × Euc d → Euc d := fun tp => fderiv ℝ G₁ tp (0, v)
  have hG₂ : IsSmooth G₂ := (isSmooth_fderiv hG₁).clm_apply contDiff_const
  have hG₂_eq : ∀ t q, G₂ (t, q) = fderiv ℝ (fderiv ℝ (Φ t)) q u v := by
    intro t q
    have hin : HasFDerivAt (fun r : Euc d => (t, r))
        (ContinuousLinearMap.inr ℝ ℝ (Euc d)) q :=
      (hasFDerivAt_const t q).prodMk (hasFDerivAt_id q)
    have hc := ((isSmooth_differentiable hG₁) (t, q)).hasFDerivAt.comp q hin
    have hcomp_eq : (fun r => G₁ (t, r)) = fun r => fderiv ℝ (Φ t) r u :=
      funext fun r => flow_fderiv_space hΦ t r u
    change HasFDerivAt (fun r => G₁ (t, r)) _ q at hc
    rw [hcomp_eq] at hc
    have h1 := congrArg (fun L => L v) hc.fderiv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h1
    have h2 : fderiv ℝ (fun r => fderiv ℝ (Φ t) r u) q v =
        fderiv ℝ (fderiv ℝ (Φ t)) q v u := by
      have h := fderiv_clm_apply_eq
        (isSmooth_differentiable (isSmooth_fderiv (flow_space_smooth hΦ t)) q)
        (differentiableAt_const u) v
      simpa using h
    dsimp only [G₂]
    rw [← h1, h2, fderiv_fderiv_symm (flow_space_smooth hΦ t) q v u]
  have hin0 : HasDerivAt (fun t : ℝ => (t, p)) ((1 : ℝ), (0 : Euc d)) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 p)
  have hd2 : HasDerivAt (G₂ ∘ fun t : ℝ => (t, p)) (fderiv ℝ G₂ (0, p) (1, 0)) 0 :=
    ((isSmooth_differentiable hG₂) (0, p)).hasFDerivAt.comp_hasDerivAt 0 hin0
  change HasDerivAt (fun t => G₂ (t, p)) (fderiv ℝ G₂ (0, p) (1, 0)) 0 at hd2
  have hderiv_val : fderiv ℝ G₂ (0, p) (1, 0) = fderiv ℝ (fderiv ℝ X) p u v := by
    have hstep1 : fderiv ℝ G₂ (0, p) (1, 0) = fderiv ℝ (fderiv ℝ G₁) (0, p) (1, 0) (0, v) := by
      have h := fderiv_clm_apply_eq (isSmooth_differentiable (isSmooth_fderiv hG₁) (0, p))
        (differentiableAt_const ((0 : ℝ), v)) ((1 : ℝ), (0 : Euc d))
      simpa [G₂] using h
    have hstep2 : fderiv ℝ (fderiv ℝ G₁) (0, p) (1, 0) (0, v) =
        fderiv ℝ (fderiv ℝ G₁) (0, p) (0, v) (1, 0) :=
      fderiv_fderiv_symm hG₁ (0, p) (1, 0) (0, v)
    let G₁t : ℝ × Euc d → Euc d := fun tp => fderiv ℝ G₁ tp (1, 0)
    have hG₁t : IsSmooth G₁t := (isSmooth_fderiv hG₁).clm_apply contDiff_const
    have hstep3 : fderiv ℝ (fderiv ℝ G₁) (0, p) (0, v) (1, 0) = fderiv ℝ G₁t (0, p) (0, v) := by
      have h := fderiv_clm_apply_eq (isSmooth_differentiable (isSmooth_fderiv hG₁) (0, p))
        (differentiableAt_const ((1 : ℝ), (0 : Euc d))) ((0 : ℝ), v)
      simpa [G₁t] using h.symm
    have hG₁t_zero : ∀ q : Euc d, G₁t (0, q) = fderiv ℝ X q u := by
      intro q
      have hinq : HasDerivAt (fun t : ℝ => (t, q)) ((1 : ℝ), (0 : Euc d)) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 q)
      have hq1 := ((isSmooth_differentiable hG₁) (0, q)).hasFDerivAt.comp_hasDerivAt 0 hinq
      have hqfun : (fun t => G₁ (t, q)) = fun t => fderiv ℝ (Φ t) q u :=
        funext fun t => flow_fderiv_space hΦ t q u
      change HasDerivAt (fun t => G₁ (t, q)) _ 0 at hq1
      rw [hqfun] at hq1
      exact hq1.unique (hasDerivAt_flow_fderiv hΦ q u)
    have hstep4 : fderiv ℝ G₁t (0, p) (0, v) = fderiv ℝ (fderiv ℝ X) p u v := by
      have hin2 : HasFDerivAt (fun q : Euc d => ((0 : ℝ), q))
          (ContinuousLinearMap.inr ℝ ℝ (Euc d)) p :=
        (hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_id p)
      have hc := ((isSmooth_differentiable hG₁t) (0, p)).hasFDerivAt.comp p hin2
      have hcomp_eq : (fun q => G₁t (0, q)) = fun q => fderiv ℝ X q u := funext hG₁t_zero
      change HasFDerivAt (fun q => G₁t (0, q)) _ p at hc
      rw [hcomp_eq] at hc
      have h1 := congrArg (fun L => L v) hc.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h1
      have h2 : fderiv ℝ (fun q => fderiv ℝ X q u) p v = fderiv ℝ (fderiv ℝ X) p v u := by
        have h := fderiv_clm_apply_eq (isSmooth_differentiable (isSmooth_fderiv hX) p)
          (differentiableAt_const u) v
        simpa using h
      rw [← h1, h2, fderiv_fderiv_symm hX p v u]
    rw [hstep1, hstep2, hstep3, hstep4]
  have hfun : (fun t => G₂ (t, p)) = fun t => fderiv ℝ (fderiv ℝ (Φ t)) p u v :=
    funext fun t => hG₂_eq t p
  rw [hfun, hderiv_val] at hd2
  exact hd2

private noncomputable def flowDefect {d : ℕ} (Γ' : Conn d) (Φ : ℝ → Euc d → Euc d)
    (p u v : Euc d) (t : ℝ) : Euc d :=
  fderiv ℝ (fderiv ℝ (Φ t)) p u v +
    Γ' (Φ t p) (fderiv ℝ (Φ t) p u) (fderiv ℝ (Φ t) p v) -
    fderiv ℝ (Φ t) p (Γ' p u v)

private noncomputable def flowPullbackDefect {d : ℕ} (Γ' : Conn d) (Φ : ℝ → Euc d → Euc d)
    (p u v : Euc d) (t : ℝ) : Euc d :=
  fderiv ℝ (Φ (-t)) (Φ t p) (flowDefect Γ' Φ p u v t)

private lemma flowDefect_zero {d : ℕ} (Γ' : Conn d) {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (p u v : Euc d) :
    flowDefect Γ' Φ p u v 0 = 0 := by
  have h0 : Φ 0 = id := funext hΦ.2.1
  have hfd0 : fderiv ℝ (Φ 0) = fun _ => ContinuousLinearMap.id ℝ (Euc d) :=
    funext fun q => by rw [h0, fderiv_id]
  unfold flowDefect
  rw [hfd0, fderiv_const_apply, hΦ.2.1 p]
  simp

private lemma hasDerivAt_flowDefect_zero {d : ℕ} {Γ' : Conn d} (hΓ' : IsSmooth Γ')
    {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d} (hΦ : IsSmoothFlow Φ X) (hX : IsSmooth X)
    (p u v : Euc d) :
    HasDerivAt (flowDefect Γ' Φ p u v)
      (lieDerivConn Γ' X (fun _ => u) (fun _ => v) p) 0 := by
  have h0 : Φ 0 = id := funext hΦ.2.1
  have hfd0 : ∀ w, fderiv ℝ (Φ 0) p w = w := fun w => by rw [h0, fderiv_id]; rfl
  have hd2 := hasDerivAt_flow_fderiv2 hΦ hX p u v
  have hdu := hasDerivAt_flow_fderiv hΦ p u
  have hdv := hasDerivAt_flow_fderiv hΦ p v
  have hdΓuv : HasDerivAt (fun t => Γ' (Φ t p) (fderiv ℝ (Φ t) p u) (fderiv ℝ (Φ t) p v))
      (fderiv ℝ Γ' p (X p) u v + Γ' p (fderiv ℝ X p u) v + Γ' p u (fderiv ℝ X p v)) 0 := by
    let Ψ : Euc d × Euc d × Euc d → Euc d := fun q => Γ' q.1 q.2.1 q.2.2
    have hΨ_smooth : IsSmooth Ψ :=
      ((hΓ'.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)).clm_apply
        (contDiff_snd.comp contDiff_snd)
    have hΨ_diff : HasFDerivAt Ψ (fderiv ℝ Ψ (p, u, v)) (p, u, v) :=
      (isSmooth_differentiable hΨ_smooth (p, u, v)).hasFDerivAt
    have hη : HasDerivAt (fun t => (Φ t p, fderiv ℝ (Φ t) p u, fderiv ℝ (Φ t) p v))
        (X p, fderiv ℝ X p u, fderiv ℝ X p v) 0 :=
      (hasDerivAt_flow_val hΦ p).prodMk (hdu.prodMk hdv)
    have hη0 : (p, u, v) = (Φ 0 p, fderiv ℝ (Φ 0) p u, fderiv ℝ (Φ 0) p v) := by
      simp [hΦ.2.1 p, hfd0 u, hfd0 v]
    have hcomp : HasDerivAt (Ψ ∘ fun t => (Φ t p, fderiv ℝ (Φ t) p u, fderiv ℝ (Φ t) p v))
        (fderiv ℝ Ψ (p, u, v) (X p, fderiv ℝ X p u, fderiv ℝ X p v)) 0 :=
      hΨ_diff.comp_hasDerivAt_of_eq 0 hη hη0
    have hdx : fderiv ℝ Ψ (p, u, v) (X p, 0, 0) = fderiv ℝ Γ' p (X p) u v := by
      have hin : HasFDerivAt (fun x : Euc d => (x, u, v))
          ((ContinuousLinearMap.id ℝ (Euc d)).prod
            ((0 : Euc d →L[ℝ] Euc d).prod (0 : Euc d →L[ℝ] Euc d))) p :=
        (hasFDerivAt_id p).prodMk ((hasFDerivAt_const u p).prodMk (hasFDerivAt_const v p))
      have hc := hΨ_diff.comp p hin
      have h1 := congrArg (fun L => L (X p)) hc.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at h1
      have h2 := fderiv_bilin_apply_eq (isSmooth_differentiable hΓ' p)
        (differentiableAt_const u) (differentiableAt_const v) (X p)
      have h3 : fderiv ℝ (fun x => Γ' x u v) p (X p) = fderiv ℝ Γ' p (X p) u v := by
        simpa [fderiv_const_apply] using h2
      rw [← h3]
      exact h1.symm
    have hdy : fderiv ℝ Ψ (p, u, v) (0, fderiv ℝ X p u, 0) = Γ' p (fderiv ℝ X p u) v := by
      have hin : HasFDerivAt (fun y : Euc d => (p, y, v))
          ((0 : Euc d →L[ℝ] Euc d).prod
            ((ContinuousLinearMap.id ℝ (Euc d)).prod (0 : Euc d →L[ℝ] Euc d))) u :=
        (hasFDerivAt_const p u).prodMk ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u))
      have hc := hΨ_diff.comp u hin
      have h1 := congrArg (fun L => L (fderiv ℝ X p u)) hc.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at h1
      have hlin : HasFDerivAt (fun y : Euc d => (Γ' p).flip v y) ((Γ' p).flip v) u :=
        ((Γ' p).flip v).hasFDerivAt
      have h2 : fderiv ℝ (fun y : Euc d => Γ' p y v) u (fderiv ℝ X p u) =
          Γ' p (fderiv ℝ X p u) v := by
        have h := congrArg (fun L => L (fderiv ℝ X p u)) hlin.fderiv
        simpa [ContinuousLinearMap.flip_apply] using h
      rw [← h2]
      exact h1.symm
    have hdz : fderiv ℝ Ψ (p, u, v) (0, 0, fderiv ℝ X p v) = Γ' p u (fderiv ℝ X p v) := by
      have hin : HasFDerivAt (fun z : Euc d => (p, u, z))
          ((0 : Euc d →L[ℝ] Euc d).prod
            ((0 : Euc d →L[ℝ] Euc d).prod (ContinuousLinearMap.id ℝ (Euc d)))) v :=
        (hasFDerivAt_const p v).prodMk ((hasFDerivAt_const u v).prodMk (hasFDerivAt_id v))
      have hc := hΨ_diff.comp v hin
      have h1 := congrArg (fun L => L (fderiv ℝ X p v)) hc.fderiv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, zero_apply] at h1
      have h2 : fderiv ℝ (fun z : Euc d => Γ' p u z) v (fderiv ℝ X p v) =
          Γ' p u (fderiv ℝ X p v) := by
        have h := congrArg (fun L => L (fderiv ℝ X p v)) ((Γ' p u).hasFDerivAt (x := v)).fderiv
        exact h
      rw [← h2]
      exact h1.symm
    have hsplit : (X p, fderiv ℝ X p u, fderiv ℝ X p v) =
        ((X p, (0 : Euc d), (0 : Euc d)) + ((0 : Euc d), fderiv ℝ X p u, (0 : Euc d))) +
          ((0 : Euc d), (0 : Euc d), fderiv ℝ X p v) := by
      ext <;> simp
    rw [hsplit, map_add, map_add, hdx, hdy, hdz] at hcomp
    exact hcomp
  have hdlast := hasDerivAt_flow_fderiv hΦ p (Γ' p u v)
  have htot := (hd2.add hdΓuv).sub hdlast
  have hval : fderiv ℝ (fderiv ℝ X) p u v +
        (fderiv ℝ Γ' p (X p) u v + Γ' p (fderiv ℝ X p u) v + Γ' p u (fderiv ℝ X p v)) -
        fderiv ℝ X p (Γ' p u v) =
      lieDerivConn Γ' X (fun _ => u) (fun _ => v) p := by
    rw [lieDerivConn_eq_tensor hΓ' hX contDiff_const contDiff_const p]
    abel
  rw [hval] at htot
  exact htot

private lemma hasDerivAt_flowPullbackDefect_zero {d : ℕ} {Γ' : Conn d} (hΓ' : IsSmooth Γ')
    {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d} (hΦ : IsSmoothFlow Φ X) (hX : IsSmooth X)
    (p u v : Euc d) :
    HasDerivAt (flowPullbackDefect Γ' Φ p u v)
      (lieDerivConn Γ' X (fun _ => u) (fun _ => v) p) 0 := by
  let G : ℝ × Euc d → Euc d := fun tp => Φ tp.1 tp.2
  have hG : IsSmooth G := hΦ.1
  have hfun : flowPullbackDefect Γ' Φ p u v =
      fun t => fderiv ℝ G (-t, Φ t p) (0, flowDefect Γ' Φ p u v t) :=
    funext fun t => (flow_fderiv_space hΦ (-t) (Φ t p) (flowDefect Γ' Φ p u v t)).symm
  rw [hfun]
  have hf1_diff : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ G (-t, Φ t p)) 0 := by
    have hpair : DifferentiableAt ℝ (fun t : ℝ => (-t, Φ t p)) 0 :=
      differentiableAt_id.neg.prodMk (hasDerivAt_flow_val hΦ p).differentiableAt
    exact (isSmooth_differentiable (isSmooth_fderiv hG) (-0, Φ 0 p)).comp 0 hpair
  have hf1 : HasDerivAt (fun t : ℝ => fderiv ℝ G (-t, Φ t p))
      (deriv (fun t : ℝ => fderiv ℝ G (-t, Φ t p)) 0) 0 := hf1_diff.hasDerivAt
  have hg1 : HasDerivAt (fun t : ℝ => ((0 : ℝ), flowDefect Γ' Φ p u v t))
      ((0 : ℝ), lieDerivConn Γ' X (fun _ => u) (fun _ => v) p) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_flowDefect_zero hΓ' hΦ hX p u v)
  have hprod := hf1.clm_apply hg1
  have hzero : ((0 : ℝ), flowDefect Γ' Φ p u v 0) = (0 : ℝ × Euc d) := by
    rw [flowDefect_zero Γ' hΦ p u v]; rfl
  have hval : fderiv ℝ G (-(0 : ℝ), Φ 0 p)
      ((0 : ℝ), lieDerivConn Γ' X (fun _ => u) (fun _ => v) p) =
      lieDerivConn Γ' X (fun _ => u) (fun _ => v) p := by
    rw [neg_zero, hΦ.2.1 p, flow_fderiv_space hΦ 0 p]
    have h0 : Φ 0 = id := funext hΦ.2.1
    rw [h0, fderiv_id]
    rfl
  rw [hzero, map_zero, zero_add, hval] at hprod
  exact hprod

private lemma fderiv2_comp_flow_add {d : ℕ} {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) (t h : ℝ) (p u v : Euc d) :
    fderiv ℝ (fderiv ℝ (Φ (t + h))) p u v =
      fderiv ℝ (fderiv ℝ (Φ h)) (Φ t p) (fderiv ℝ (Φ t) p u) (fderiv ℝ (Φ t) p v) +
        fderiv ℝ (Φ h) (Φ t p) (fderiv ℝ (fderiv ℝ (Φ t)) p u v) := by
  have hcomp_eq : Φ (t + h) = fun q => Φ h (Φ t q) :=
    funext fun q => by rw [hΦ.2.2.1, add_comm]
  have hφ := flow_space_smooth hΦ t
  have hψ := flow_space_smooth hΦ h
  have hfd_eq : ∀ q, fderiv ℝ (Φ (t + h)) q u = fderiv ℝ (Φ h) (Φ t q) (fderiv ℝ (Φ t) q u) := by
    intro q
    have hc := ((isSmooth_differentiable hψ (Φ t q)).hasFDerivAt).comp q
      ((isSmooth_differentiable hφ q).hasFDerivAt)
    change HasFDerivAt (fun r => Φ h (Φ t r)) _ q at hc
    rw [← hcomp_eq] at hc
    have heq := congrArg (fun L => L u) hc.fderiv
    simpa using heq
  have hLHS : fderiv ℝ (fun q => fderiv ℝ (Φ (t + h)) q u) p v =
      fderiv ℝ (fderiv ℝ (Φ (t + h))) p u v := by
    have h1 := fderiv_clm_apply_eq
      (isSmooth_differentiable (isSmooth_fderiv (flow_space_smooth hΦ (t + h))) p)
      (differentiableAt_const u) v
    rw [fderiv_fderiv_symm (flow_space_smooth hΦ (t + h)) p v u] at h1
    simpa using h1
  have hRHS : fderiv ℝ (fun q => fderiv ℝ (Φ h) (Φ t q) (fderiv ℝ (Φ t) q u)) p v =
      fderiv ℝ (fderiv ℝ (Φ h)) (Φ t p) (fderiv ℝ (Φ t) p u) (fderiv ℝ (Φ t) p v) +
        fderiv ℝ (Φ h) (Φ t p) (fderiv ℝ (fderiv ℝ (Φ t)) p u v) := by
    have hdA : HasFDerivAt (fun q => fderiv ℝ (Φ h) (Φ t q))
        ((fderiv ℝ (fderiv ℝ (Φ h)) (Φ t p)).comp (fderiv ℝ (Φ t) p)) p :=
      ((isSmooth_differentiable (isSmooth_fderiv hψ) (Φ t p)).hasFDerivAt).comp p
        ((isSmooth_differentiable hφ p).hasFDerivAt)
    have hdB : DifferentiableAt ℝ (fun q => fderiv ℝ (Φ t) q u) p :=
      (isSmooth_differentiable (isSmooth_fderiv hφ) p).clm_apply (differentiableAt_const u)
    have h1 := fderiv_clm_apply_eq hdA.differentiableAt hdB v
    rw [hdA.fderiv] at h1
    have h2 : fderiv ℝ (fun q => fderiv ℝ (Φ t) q u) p v =
        fderiv ℝ (fderiv ℝ (Φ t)) p u v := by
      have ha := fderiv_clm_apply_eq (isSmooth_differentiable (isSmooth_fderiv hφ) p)
        (differentiableAt_const u) v
      rw [fderiv_fderiv_symm hφ p v u] at ha
      simpa using ha
    rw [h2] at h1
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [fderiv_fderiv_symm hψ (Φ t p) (fderiv ℝ (Φ t) p v) (fderiv ℝ (Φ t) p u)] at h1
    exact h1
  rw [← hLHS, funext hfd_eq, hRHS]

private lemma flowPullbackDefect_add {d : ℕ} (Γ' : Conn d)
    {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d} (hΦ : IsSmoothFlow Φ X)
    (p u v : Euc d) (t h : ℝ) :
    flowPullbackDefect Γ' Φ p u v (t + h) =
      flowPullbackDefect Γ' Φ p u v t +
        fderiv ℝ (Φ (-t)) (Φ t p)
          (flowPullbackDefect Γ' Φ (Φ t p) (fderiv ℝ (Φ t) p u) (fderiv ℝ (Φ t) p v) h) := by
  have hcomp_eq : Φ (t + h) = fun q => Φ h (Φ t q) :=
    funext fun q => by rw [hΦ.2.2.1, add_comm]
  have hφ := flow_space_smooth hΦ t
  have hψ := flow_space_smooth hΦ h
  have hfd_add : ∀ w, fderiv ℝ (Φ (t + h)) p w = fderiv ℝ (Φ h) (Φ t p) (fderiv ℝ (Φ t) p w) := by
    intro w
    have hc := ((isSmooth_differentiable hψ (Φ t p)).hasFDerivAt).comp p
      ((isSmooth_differentiable hφ p).hasFDerivAt)
    change HasFDerivAt (fun r => Φ h (Φ t r)) _ p at hc
    rw [← hcomp_eq] at hc
    have heq := congrArg (fun L => L w) hc.fderiv
    simpa using heq
  have hdef : flowDefect Γ' Φ p u v (t + h) =
      flowDefect Γ' Φ (Φ t p) (fderiv ℝ (Φ t) p u) (fderiv ℝ (Φ t) p v) h +
        fderiv ℝ (Φ h) (Φ t p) (flowDefect Γ' Φ p u v t) := by
    unfold flowDefect
    rw [fderiv2_comp_flow_add hΦ t h p u v, hfd_add u, hfd_add v, hfd_add (Γ' p u v)]
    have hpt : Φ (t + h) p = Φ h (Φ t p) := by rw [hΦ.2.2.1, add_comm]
    rw [hpt, map_sub, map_add]
    abel
  have hfd_inv : ∀ w, fderiv ℝ (Φ (-(t + h))) (Φ (t + h) p) w =
      fderiv ℝ (Φ (-t)) (Φ t p) (fderiv ℝ (Φ (-h)) (Φ h (Φ t p)) w) := by
    intro w
    have hinv_eq : Φ (-(t + h)) = fun q => Φ (-t) (Φ (-h) q) :=
      funext fun q => by rw [hΦ.2.2.1]; congr 1; ring
    have hpt : Φ (t + h) p = Φ h (Φ t p) := by rw [hΦ.2.2.1, add_comm]
    rw [hpt]
    have hc := ((isSmooth_differentiable (flow_space_smooth hΦ (-t))
      (Φ (-h) (Φ h (Φ t p)))).hasFDerivAt).comp (Φ h (Φ t p))
      ((isSmooth_differentiable (flow_space_smooth hΦ (-h)) (Φ h (Φ t p))).hasFDerivAt)
    change HasFDerivAt (fun q => Φ (-t) (Φ (-h) q)) _ _ at hc
    rw [← hinv_eq, flow_inv_left hΦ h (Φ t p)] at hc
    have heq := congrArg (fun L => L w) hc.fderiv
    simpa using heq
  unfold flowPullbackDefect
  rw [hfd_inv, hdef, map_add, map_add]
  have hcancel : fderiv ℝ (Φ (-h)) (Φ h (Φ t p))
      (fderiv ℝ (Φ h) (Φ t p) (flowDefect Γ' Φ p u v t)) = flowDefect Γ' Φ p u v t := by
    have h := congrArg (fun L => L (flowDefect Γ' Φ p u v t)) (fderiv_flow_comp_inv hΦ h (Φ t p))
    simpa using h
  rw [hcancel, add_comm]

private lemma preservesConn_flow_iff_lieDerivConn_zero {d : ℕ} {Γ' : Conn d} (hΓ' : IsSmooth Γ')
    {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d} (hΦ : IsSmoothFlow Φ X) (hX : IsSmooth X) :
    (∀ t, PreservesConn Γ' (Φ t) (Φ (-t))) ↔
      ∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivConn Γ' X Y Z p = 0 := by
  constructor
  · intro hpres Y Z hY hZ p
    have hconst : ∀ q u v, ∀ t, flowDefect Γ' Φ q u v t = 0 := by
      intro q u v t
      have hbil := (preservesConn_flow_iff_bilin Γ' hΦ t).mp (hpres t) q u v
      exact sub_eq_zero.mpr hbil
    have hzero : lieDerivConn Γ' X (fun _ => Y p) (fun _ => Z p) p = 0 := by
      have hd := hasDerivAt_flowDefect_zero hΓ' hΦ hX p (Y p) (Z p)
      have heq : flowDefect Γ' Φ p (Y p) (Z p) = fun _ => 0 := funext (hconst p (Y p) (Z p))
      rw [heq] at hd
      exact hd.unique (hasDerivAt_const 0 (0 : Euc d))
    rw [lieDerivConn_eq_tensor hΓ' hX hY hZ p]
    rw [lieDerivConn_eq_tensor hΓ' hX contDiff_const contDiff_const p] at hzero
    exact hzero
  · intro hlie t
    rw [preservesConn_flow_iff_bilin Γ' hΦ t]
    intro p u v
    have hderiv0 : ∀ s : ℝ, HasDerivAt (flowPullbackDefect Γ' Φ p u v) 0 s := by
      intro s
      have hshift : (fun h => flowPullbackDefect Γ' Φ p u v (s + h)) =
          fun h => flowPullbackDefect Γ' Φ p u v s +
            fderiv ℝ (Φ (-s)) (Φ s p)
              (flowPullbackDefect Γ' Φ (Φ s p) (fderiv ℝ (Φ s) p u) (fderiv ℝ (Φ s) p v) h) :=
        funext (flowPullbackDefect_add Γ' hΦ p u v s)
      have hd0 : HasDerivAt
          (flowPullbackDefect Γ' Φ (Φ s p) (fderiv ℝ (Φ s) p u) (fderiv ℝ (Φ s) p v))
          (lieDerivConn Γ' X (fun _ => fderiv ℝ (Φ s) p u)
            (fun _ => fderiv ℝ (Φ s) p v) (Φ s p)) 0 :=
        hasDerivAt_flowPullbackDefect_zero hΓ' hΦ hX (Φ s p) (fderiv ℝ (Φ s) p u)
          (fderiv ℝ (Φ s) p v)
      rw [hlie _ _ contDiff_const contDiff_const (Φ s p)] at hd0
      have hdlin : HasDerivAt
          (fun h => flowPullbackDefect Γ' Φ p u v s +
            fderiv ℝ (Φ (-s)) (Φ s p)
              (flowPullbackDefect Γ' Φ (Φ s p) (fderiv ℝ (Φ s) p u) (fderiv ℝ (Φ s) p v) h))
          0 0 := by
        have h1 : HasDerivAt
            (fun h => fderiv ℝ (Φ (-s)) (Φ s p)
              (flowPullbackDefect Γ' Φ (Φ s p) (fderiv ℝ (Φ s) p u) (fderiv ℝ (Φ s) p v) h))
            0 0 := by
          have h := ((fderiv ℝ (Φ (-s)) (Φ s p)).hasFDerivAt).comp_hasDerivAt 0 hd0
          simpa [Function.comp_def, map_zero] using h
        exact h1.const_add (flowPullbackDefect Γ' Φ p u v s)
      rw [← hshift] at hdlin
      have hdlin' : HasDerivAt (fun h => flowPullbackDefect Γ' Φ p u v (s + h)) 0 (s - s) := by
        rwa [sub_self]
      have hsub : HasDerivAt (fun x : ℝ => x - s) 1 s := (hasDerivAt_id s).sub_const s
      have hcomp := HasDerivAt.scomp (h := fun x : ℝ => x - s) s hdlin' hsub
      have hfun_eq : ((fun h => flowPullbackDefect Γ' Φ p u v (s + h)) ∘ fun x => x - s) =
          flowPullbackDefect Γ' Φ p u v := funext fun x => by simp [add_sub_cancel]
      rw [hfun_eq, one_smul] at hcomp
      exact hcomp
    have hdiff : Differentiable ℝ (flowPullbackDefect Γ' Φ p u v) :=
      fun s => (hderiv0 s).differentiableAt
    have hderiv_eq_zero : ∀ s, deriv (flowPullbackDefect Γ' Φ p u v) s = 0 :=
      fun s => (hderiv0 s).deriv
    have hconst : flowPullbackDefect Γ' Φ p u v t = flowPullbackDefect Γ' Φ p u v 0 :=
      is_const_of_deriv_eq_zero hdiff hderiv_eq_zero t 0
    have h0 : flowPullbackDefect Γ' Φ p u v 0 = 0 := by
      unfold flowPullbackDefect
      rw [flowDefect_zero Γ' hΦ p u v, map_zero]
    rw [h0] at hconst
    unfold flowPullbackDefect at hconst
    have hcancel := congrArg (fderiv ℝ (Φ t) p) hconst
    have hinv : fderiv ℝ (Φ t) p (fderiv ℝ (Φ (-t)) (Φ t p) (flowDefect Γ' Φ p u v t)) =
        flowDefect Γ' Φ p u v t := by
      have h1 := fderiv_flow_inv_comp hΦ t (Φ t p)
      rw [flow_inv_left hΦ t p] at h1
      have h2 := congrArg (fun L => L (flowDefect Γ' Φ p u v t)) h1
      simpa using h2
    rw [hinv, map_zero] at hcancel
    exact sub_eq_zero.mp hcancel

/-! ### Section 5: Part 5 (`gamma0` on `R^2`) -/

private lemma gamma0_apply (p u v : Euc 2) :
    gamma0 p u v = (u 0 * v 1 - u 1 * v 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

private lemma isSmooth_gamma0 : IsSmooth gamma0 := contDiff_const

private lemma symConn_gamma0 : symConn gamma0 = 0 :=
  funext fun p => ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => by
    change (1 / 2 : ℝ) • (gamma0 p u v + gamma0 p v u) = 0
    rw [gamma0_apply, gamma0_apply, ← add_smul]
    have hzero : u 0 * v 1 - u 1 * v 0 + (v 0 * u 1 - v 1 * u 0) = 0 := by ring
    rw [hzero, zero_smul, smul_zero]

private lemma hasLocalGeodesics_gamma0 : HasLocalGeodesics gamma0 := by
  intro p v
  refine ⟨1, fun t => p + t • v, ?_, by simp, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    · intro t _
      have hdc : deriv (fun s : ℝ => p + s • v) = fun _ => v := funext fun s => by
        have h := (hasDerivAt_const s p).add ((hasDerivAt_id s).smul_const v)
        simpa using h.deriv
      rw [hdc, deriv_const, gamma0_apply]
      have hzero : v 0 * v 1 - v 1 * v 0 = 0 := by ring
      rw [hzero, zero_smul, zero_add]
  · have h := (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    simpa using h.deriv

private lemma euc2_decomp (w : Euc 2) :
    w = w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

private lemma fderiv_affine {d : ℕ} (A : Euc d →L[ℝ] Euc d) (b : Euc d) :
    fderiv ℝ (fun q => A q + b) = fun _ => A :=
  funext fun q => by
    have h1 : HasFDerivAt (fun r => A r + b) (A + 0) q :=
      A.hasFDerivAt.add (hasFDerivAt_const b q)
    rw [add_zero] at h1
    exact h1.fderiv

private lemma lieDerivConn_symConn_gamma0_iff {X : Euc 2 → Euc 2} (hX : IsSmooth X) :
    (∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivConn (symConn gamma0) X Y Z p = 0) ↔
      ∃ (A : Euc 2 →L[ℝ] Euc 2) (b : Euc 2), ∀ p, X p = A p + b := by
  have hS0 : symConn gamma0 = 0 := symConn_gamma0
  have hSs : IsSmooth (symConn gamma0) := isSmooth_symConn isSmooth_gamma0
  constructor
  · intro h
    have hD2 : ∀ p : Euc 2, fderiv ℝ (fderiv ℝ X) p = 0 := fun p =>
      ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => by
        have hp := h (fun _ => u) (fun _ => v) contDiff_const contDiff_const p
        rw [lieDerivConn_eq_tensor hSs hX contDiff_const contDiff_const p, hS0] at hp
        simpa using hp
    have hD1_const : ∀ p : Euc 2, fderiv ℝ X p = fderiv ℝ X 0 := fun p =>
      is_const_of_fderiv_eq_zero (isSmooth_differentiable (isSmooth_fderiv hX)) hD2 p 0
    let A : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ X 0
    let b : Euc 2 := X 0
    have hdiff_sub : Differentiable ℝ (fun p => X p - A p) :=
      (isSmooth_differentiable hX).sub A.differentiable
    have hfd_sub : ∀ p, fderiv ℝ (fun q => X q - A q) p = 0 := by
      intro p
      have h1 : HasFDerivAt (fun q => X q - A q) (fderiv ℝ X p - A) p :=
        ((isSmooth_differentiable hX p).hasFDerivAt).sub A.hasFDerivAt
      rw [h1.fderiv, hD1_const p, sub_self]
    refine ⟨A, b, ?_⟩
    intro p
    have hc : X p - A p = X 0 - A 0 :=
      is_const_of_fderiv_eq_zero hdiff_sub hfd_sub p 0
    rw [map_zero, sub_zero] at hc
    exact eq_add_of_sub_eq' hc
  · rintro ⟨A, b, hXeq⟩ Y Z hY hZ p
    have hXfun : X = fun q => A q + b := funext hXeq
    have hfdX : fderiv ℝ X = fun _ => A := by rw [hXfun]; exact fderiv_affine A b
    rw [lieDerivConn_eq_tensor hSs hX hY hZ p, hS0, hfdX]
    simp

private lemma lieDerivConn_gamma0_iff {X : Euc 2 → Euc 2} (hX : IsSmooth X) :
    (∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivConn gamma0 X Y Z p = 0) ↔
      ∃ (A : Euc 2 →L[ℝ] Euc 2) (b : Euc 2),
        (∀ p, X p = A p + b) ∧
        A (EuclideanSpace.single 0 1) 1 = 0 ∧
        A (EuclideanSpace.single 1 1) 1 = 0 := by
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  constructor
  · intro h
    have hsym : ∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivConn (symConn gamma0) X Y Z p = 0 :=
      ((lieDerivConn_eq_zero_iff isSmooth_gamma0 hX).mp h).1
    rcases (lieDerivConn_symConn_gamma0_iff hX).mp hsym with ⟨A, b, hXeq⟩
    have hXfun : X = fun q => A q + b := funext hXeq
    have hfdX : fderiv ℝ X = fun _ => A := by rw [hXfun]; exact fderiv_affine A b
    have h01 := h (fun _ => e0) (fun _ => e1) contDiff_const contDiff_const 0
    rw [lieDerivConn_eq_tensor isSmooth_gamma0 hX contDiff_const contDiff_const 0, hfdX] at h01
    have hfdg : fderiv ℝ gamma0 0 = 0 := by
      change fderiv ℝ (fun _ : Euc 2 => gamma0 0) 0 = 0
      exact fderiv_const_apply (gamma0 0)
    rw [hfdg, fderiv_const_apply] at h01
    simp only [zero_apply, add_zero, zero_sub] at h01
    have hg01 : gamma0 0 e0 e1 = e0 := by
      rw [gamma0_apply]
      simp [e0, e1]
    rw [hg01] at h01
    have hc0 := congrArg (fun w : Euc 2 => w 0) h01
    have hc1 := congrArg (fun w : Euc 2 => w 1) h01
    simp only [gamma0_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, e0, e1, PiLp.single_apply, Fin.isValue] at hc0 hc1
    norm_num at hc0 hc1
    refine ⟨A, b, hXeq, ?_, ?_⟩
    · linarith
    · linarith
  · rintro ⟨A, b, hXeq, hA0, hA1⟩ Y Z hY hZ p
    have hXfun : X = fun q => A q + b := funext hXeq
    have hfdX : fderiv ℝ X = fun _ => A := by rw [hXfun]; exact fderiv_affine A b
    have hfdg : fderiv ℝ gamma0 p = 0 := by
      change fderiv ℝ (fun _ : Euc 2 => gamma0 0) p = 0
      exact fderiv_const_apply (gamma0 0)
    rw [lieDerivConn_eq_tensor isSmooth_gamma0 hX hY hZ p, hfdX, hfdg, fderiv_const_apply]
    simp only [zero_apply, add_zero, zero_sub]
    have hAw1 : ∀ w : Euc 2, (A w) 1 = 0 := by
      intro w
      rw [euc2_decomp w, map_add, map_smul, map_smul]
      simp [PiLp.add_apply, PiLp.smul_apply, hA0, hA1]
    have hAw0 : ∀ w : Euc 2, (A w) 0 = w 0 * (A e0) 0 + w 1 * (A e1) 0 := by
      intro w
      rw [euc2_decomp w, map_add, map_smul, map_smul]
      simp [PiLp.add_apply, PiLp.smul_apply, e0, e1]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, gamma0_apply, map_smul, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue]
      rw [hAw0 (Y p), hAw0 (Z p), hAw1 (Y p), hAw1 (Z p)]
      simp only [e0, e1, Fin.isValue]
      norm_num
      ring
    · simp only [Fin.mk_one, gamma0_apply, map_smul, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue]
      rw [hA0]
      norm_num

private lemma radial_flow_example :
    let Φ : ℝ → Euc 2 → Euc 2 := fun t p => Real.exp t • p
    let X : Euc 2 → Euc 2 := fun p => p
    IsSmoothFlow Φ X ∧ IsSmooth X ∧ IsExpPreservingFlow gamma0 Φ ∧
      (∀ t : ℝ, t ≠ 0 → ¬ PreservesConn gamma0 (Φ t) (Φ (-t))) := by
  intro Φ X
  have hΦ : IsSmoothFlow Φ X := by
    refine ⟨(Real.contDiff_exp.comp contDiff_fst).smul contDiff_snd, ?_, ?_, ?_⟩
    · intro p; simp [Φ]
    · intro t s p; simp [Φ, smul_smul, ← Real.exp_add]
    · intro t p
      have h := (Real.hasDerivAt_exp t).smul_const p
      simpa [Φ, X] using h.deriv
  have hX : IsSmooth X := contDiff_id
  have hexp : IsExpPreservingFlow gamma0 Φ := by
    rw [isExpPreservingFlow_iff_preservesConn_symConn hasLocalGeodesics_gamma0 hΦ,
      preservesConn_flow_iff_lieDerivConn_zero (isSmooth_symConn isSmooth_gamma0) hΦ hX,
      lieDerivConn_symConn_gamma0_iff hX]
    exact ⟨ContinuousLinearMap.id ℝ (Euc 2), 0, fun p => by simp [X]⟩
  refine ⟨hΦ, hX, hexp, ?_⟩
  intro t ht hpres
  have hbil := (preservesConn_flow_iff_bilin gamma0 hΦ t).mp hpres
    0 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hfd : fderiv ℝ (Φ t) = fun _ => Real.exp t • ContinuousLinearMap.id ℝ (Euc 2) :=
    funext fun q => by
      have h1 : HasFDerivAt (Φ t) (Real.exp t • ContinuousLinearMap.id ℝ (Euc 2)) q :=
        (hasFDerivAt_id q).const_smul (Real.exp t)
      exact h1.fderiv
  rw [hfd, fderiv_const_apply] at hbil
  simp only [zero_apply, zero_add, smul_apply, ContinuousLinearMap.id_apply, gamma0_apply] at hbil
  have hc0 := congrArg (fun w : Euc 2 => w 0) hbil
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue] at hc0
  norm_num at hc0
  exact ht hc0

private lemma torsionFree_equiv {d : ℕ} {Γ : Conn d} (hgeo : HasLocalGeodesics Γ)
    (hsym : ∀ p u v, Γ p u v = Γ p v u) {Φ : ℝ → Euc d → Euc d} {X : Euc d → Euc d}
    (hΦ : IsSmoothFlow Φ X) :
    IsExpPreservingFlow Γ Φ ↔ ∀ t, PreservesConn Γ (Φ t) (Φ (-t)) := by
  have hSeq : symConn Γ = Γ := funext fun p =>
    ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => by
      change (1 / 2 : ℝ) • (Γ p u v + Γ p v u) = Γ p u v
      rw [hsym p v u]
      module
  rw [isExpPreservingFlow_iff_preservesConn_symConn hgeo hΦ, hSeq]

end OMA.P_mo_469328_c2

open OMA.P_mo_469328_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_469328_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d Γ hΓ X Y Z hX hY hZ
    exact ⟨lieDerivConn_eq_KN hΓ hX hZ,
      lieDerivConn_split hΓ hY hZ,
      lieDerivConn_symConn_symm hΓ hX hY hZ,
      lieDerivTorsion_skew Γ X Y Z⟩
  · intro d Γ hΓ X hX
    exact lieDerivConn_eq_zero_iff hΓ hX
  · intro d Γ hΓ hgeo
    refine ⟨isLocalGeodesic_iff_symConn Γ, ?_⟩
    intro Φ X hΦ hX
    have hS : IsSmooth (symConn Γ) := isSmooth_symConn hΓ
    have hExpPres := isExpPreservingFlow_iff_preservesConn_symConn hgeo hΦ
    have hPresLieS := preservesConn_flow_iff_lieDerivConn_zero hS hΦ hX
    have hExpLieS : IsExpPreservingFlow Γ Φ ↔
        ∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivConn (symConn Γ) X Y Z p = 0 :=
      hExpPres.trans hPresLieS
    have hExpKN : IsExpPreservingFlow Γ Φ ↔
        ∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p,
          covDeriv (symConn Γ) Y (covDeriv (symConn Γ) Z X) p -
            covDeriv (symConn Γ) (covDeriv (symConn Γ) Y Z) X p =
          curvature (symConn Γ) Y X Z p := by
      rw [hExpLieS]
      constructor <;> intro h Y Z hY hZ p
      · have hkn := lieDerivConn_eq_KN (Y := Y) hS hX hZ p
        rw [dualConn_symConn, h Y Z hY hZ p] at hkn
        exact sub_eq_zero.mp hkn.symm
      · rw [lieDerivConn_eq_KN (Y := Y) hS hX hZ p, dualConn_symConn, h Y Z hY hZ p, sub_self]
    have hPresΓ : (∀ t, PreservesConn Γ (Φ t) (Φ (-t))) ↔
        IsExpPreservingFlow Γ Φ ∧
        ∀ Y Z, IsSmooth Y → IsSmooth Z → ∀ p, lieDerivTorsion Γ X Y Z p = 0 := by
      rw [preservesConn_flow_iff_lieDerivConn_zero hΓ hΦ hX,
        lieDerivConn_eq_zero_iff hΓ hX, ← hExpLieS]
    exact ⟨hExpPres, hExpLieS, hExpKN, hPresΓ⟩
  · intro d Γ _ hgeo hsym Φ X hΦ _
    exact torsionFree_equiv hgeo hsym hΦ
  · exact ⟨hasLocalGeodesics_gamma0,
      fun X hX => lieDerivConn_symConn_gamma0_iff hX,
      fun X hX => lieDerivConn_gamma0_iff hX,
      radial_flow_example⟩
