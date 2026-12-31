import OMAStatements.S_mo_152178

-- Crux: Let Z = (Df)⁻¹ E for a constant unit field E in the flat fibre of the product. Z is a
-- Killing gradient for the Sasaki metric. On the base of the zero section this determines the
-- first derivatives of Z, and the symmetry of its second derivatives forces Z = 0.

namespace OMA.HyperbolicSasaki
open OMA.S_mo_152178 ContinuousLinearMap

abbrev T := TotalCoordinates 1

def vec (a b c d : ℝ) : T := ((a, fun _ => b), (c, fun _ => d))

-- The base of the zero section.
def ι : ℝ × ℝ →L[ℝ] T := ((fst ℝ ℝ ℝ).prod (pi fun _ => snd ℝ ℝ ℝ)).prod 0

-- The product metric is compatible along directions which keep the height of the base point.
lemma dP {g a b : T → T} {p w : T} (hg : DifferentiableAt ℝ g p) (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) (hw : (fderiv ℝ g p w).1.1 = 0) :
    fderiv ℝ (fun y => productMetric (g y) (a y) (b y)) p w =
      productMetric (g p) (fderiv ℝ a p w) (b p) +
        productMetric (g p) (a p) (fderiv ℝ b p w) := by
  simp (disch := fun_prop) [productMetric, hyperbolicMetric, horizontalDot, fderiv_fun_add,
    fderiv_fun_mul, fderiv_exp, fderiv.fst, fderiv.snd, fderiv_apply, hw]
  ring

-- The derivative of the Sasaki metric at the zero section.
lemma dS {a : T → T} {p : T} (ha : DifferentiableAt ℝ a p) (hp : p.2 = 0) (v z : T) :
    fderiv ℝ (fun y => sasakiMetric y (a y) v) p z =
      sasakiMetric p (fderiv ℝ a p z) v + Real.exp (2 * p.1.1) *
        (2 * z.1.1 * ((a p).1.2 0 * v.1.2 0 + (a p).2.2 0 * v.2.2 0) -
          (a p).1.2 0 * z.2.2 0 * v.2.1 - (a p).2.1 * v.1.2 0 * z.2.2 0 +
          ((a p).1.1 * z.2.2 0 + z.2.1 * (a p).1.2 0) * v.2.2 0 +
          (a p).2.2 0 * (v.1.1 * z.2.2 0 + z.2.1 * v.1.2 0)) := by
  simp (disch := fun_prop) [sasakiMetric, hyperbolicMetric, connectionComponent, christoffel,
    horizontalDot, fderiv_fun_add, fderiv_fun_mul, fderiv_fun_neg, fderiv_exp, fderiv.fst,
    fderiv.snd, fderiv_apply, hp]
  ring

lemma key {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (h1 : ∀ q u, fderiv ℝ a q u = Real.exp (2 * q.1) * u.2 * b q)
    (h2 : ∀ q u, fderiv ℝ b q u = -(u.1 * b q + u.2 * a q)) : a 0 = 0 ∧ b 0 = 0 := by
  have hb0 (q) : b q = 0 := by
    have e (y) : fderiv ℝ a y = (Real.exp (2 * y.1) * b y) • snd ℝ ℝ ℝ := by
      ext <;> simp [h1]
    have := second_derivative_symmetric (fun y => e y ▸ (ha y).hasFDerivAt)
      (((hasFDerivAt_fst.const_mul 2).exp.mul (hb q).hasFDerivAt).smul_const (snd ℝ ℝ ℝ))
      (1, 0) (0, 1)
    simp [h2] at this
    have h : Real.exp (2 * q.1) * b q = 0 := by linear_combination this
    simpa using h
  have := h2 0 (0, 1)
  rw [show b = 0 from funext hb0] at this
  simp at this
  exact ⟨this, hb0 0⟩

end OMA.HyperbolicSasaki

section
open OMA.S_mo_152178 OMA.HyperbolicSasaki

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152178.main) := by
  intro h
  obtain ⟨f, hf, hi, hm⟩ := h 1
  let Z : T → T := fun y => fderiv ℝ f.symm (f y) (vec 0 0 1 0)
  have hZ : ContDiff ℝ ⊤ Z := ((hi.fderiv_right (by simp)).comp hf).clm_apply contDiff_const
  have hZd : Differentiable ℝ Z := hZ.differentiable (by simp)
  have hF : ContDiff ℝ ⊤ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hfZ (y : T) : fderiv ℝ f y (Z y) = vec 0 0 1 0 := by
    have := fderiv_comp (f y) (hf.differentiable (by simp) _) (hi.differentiable (by simp) (f y))
    rw [f.self_comp_symm, fderiv_id, f.symm_apply_apply] at this
    exact congr($(this.symm) (vec 0 0 1 0))
  have hD (p u : T) (hp : p.2 = 0) (hu : u.2 = 0) : fderiv ℝ Z p u =
      vec (Real.exp (2 * p.1.1) * u.1.2 0 * (Z p).1.2 0)
        (-(u.1.1 * (Z p).1.2 0 + u.1.2 0 * (Z p).1.1))
        (Real.exp (2 * p.1.1) * u.1.2 0 * (Z p).2.2 0)
        (-(u.1.1 * (Z p).2.2 0 + u.1.2 0 * (Z p).2.1)) := by
    have hs := (hf.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
    have hH (v w) : fderiv ℝ (fun y => fderiv ℝ f y v) p w = fderiv ℝ (fderiv ℝ f) p w v := by
      rw [fderiv_clm_apply (hF.differentiable (by simp) p) (differentiableAt_const v)]
      simp
    have h0 (w) : fderiv ℝ (fderiv ℝ f) p w (Z p) = -fderiv ℝ f p (fderiv ℝ Z p w) := by
      have := fderiv_clm_apply (hF.differentiable (by simp) p) (hZd p)
      rw [funext hfZ, fderiv_fun_const] at this
      exact eq_neg_of_add_eq_zero_right congr($(this.symm) w)
    have hd (v) : DifferentiableAt ℝ (fun y => fderiv ℝ f y v) p :=
      (hF.clm_apply contDiff_const).differentiable (by simp) p
    have hC (v w) : fderiv ℝ (fun y => sasakiMetric y (Z y) v) p w =
        (fderiv ℝ (fderiv ℝ f) p w v).2.1 := by
      have e : (fun y => sasakiMetric y (Z y) v) = fun y => (fderiv ℝ f y v).2.1 :=
        funext fun y => by
          rw [← hm, hfZ]
          simp [productMetric, hyperbolicMetric, horizontalDot, vec]
      simp (disch := fun_prop) [e, fderiv.fst, fderiv.snd, hH]
    have hK (v) : fderiv ℝ (fun y => sasakiMetric y u v) p (Z p) =
        -(sasakiMetric p (fderiv ℝ Z p u) v + sasakiMetric p u (fderiv ℝ Z p v)) := by
      simp_rw [← hm]
      rw [dP (hf.differentiable (by simp) p) (hd _) (hd _) (by rw [hfZ]; rfl), hH, hH,
        hs (Z p), hs (Z p), h0, h0]
      simp [productMetric, hyperbolicMetric, horizontalDot]
      ring
    have hg (v w : T) : sasakiMetric p v w = v.1.1 * w.1.1 +
        Real.exp (2 * p.1.1) * (v.1.2 0 * w.1.2 0) + v.2.1 * w.2.1 +
        Real.exp (2 * p.1.1) * (v.2.2 0 * w.2.2 0) := by
      simp [sasakiMetric, hyperbolicMetric, connectionComponent, christoffel, horizontalDot, hp]
      ring
    have main (v : T) : sasakiMetric p (fderiv ℝ Z p u) v = Real.exp (2 * p.1.1) *
        (u.1.2 0 * ((Z p).1.2 0 * v.1.1 - (Z p).1.1 * v.1.2 0 + (Z p).2.2 0 * v.2.1 -
          (Z p).2.1 * v.2.2 0) - u.1.1 * ((Z p).1.2 0 * v.1.2 0 + (Z p).2.2 0 * v.2.2 0)) := by
      have h1 := hC v u
      rw [hs, ← hC, dS (hZd p) hp,
        dS (hZd p) hp] at h1
      have h2 := hK v
      rw [dS (differentiableAt_const _) hp, fderiv_fun_const] at h2
      simp [hg, hu] at h1 h2 ⊢
      linear_combination (h1 + h2) / 2
    have h1 := main (vec 1 0 0 0)
    have h2 := main (vec 0 1 0 0)
    have h3 := main (vec 0 0 1 0)
    have h4 := main (vec 0 0 0 1)
    simp [hg, vec] at h1 h2 h3 h4
    ext i <;> (try rw [Fin.fin_one_eq_zero i]) <;> simp [vec]
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination h4
  have hι (q u : ℝ × ℝ) := hD (ι q) (ι u) rfl rfl
  have hW (q) := (hZd (ι q)).hasFDerivAt.comp q ι.hasFDerivAt
  have e1 := key (a := fun q => (Z (ι q)).1.1) (b := fun q => (Z (ι q)).1.2 0)
    (fun q => (hW q).fst.fst.differentiableAt)
    (fun q => (hasFDerivAt_pi'.1 (hW q).fst.snd 0).differentiableAt)
    (fun q u => (DFunLike.congr_fun (hW q).fst.fst.fderiv u).trans
      (congrArg (fun z : T => z.1.1) (hι q u)))
    (fun q u => (DFunLike.congr_fun (hasFDerivAt_pi'.1 (hW q).fst.snd 0).fderiv u).trans
      (congrArg (fun z : T => z.1.2 0) (hι q u)))
  have e2 := key (a := fun q => (Z (ι q)).2.1) (b := fun q => (Z (ι q)).2.2 0)
    (fun q => (hW q).snd.fst.differentiableAt)
    (fun q => (hasFDerivAt_pi'.1 (hW q).snd.snd 0).differentiableAt)
    (fun q u => (DFunLike.congr_fun (hW q).snd.fst.fderiv u).trans
      (congrArg (fun z : T => z.2.1) (hι q u)))
    (fun q u => (DFunLike.congr_fun (hasFDerivAt_pi'.1 (hW q).snd.snd 0).fderiv u).trans
      (congrArg (fun z : T => z.2.2 0) (hι q u)))
  rw [map_zero] at e1 e2
  have z : Z 0 = 0 := by
    ext i <;> (try rw [Fin.fin_one_eq_zero i]) <;> simp [e1, e2]
  have := hfZ 0
  rw [z, map_zero] at this
  simpa [vec] using congrArg (fun v : T => v.2.1) this

end
