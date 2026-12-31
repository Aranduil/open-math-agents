import OMAStatements.S_mo_239330
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.MinimalAxioms
-- Credit: @pankajarm

open OMA.S_mo_239330 in
theorem OMA.solution : type_of% @OMA.S_mo_239330.main := by
  intro R E L D H h hT hP hm
  let _ : AddCommGroup R :=
    { @AddGroup.ofLeftAxioms R ⟨L.rAdd⟩ ⟨L.rNeg⟩ ⟨L.rZero⟩ L.rAdd_assoc L.rZero_add
        (fun a => (L.rAdd_comm _ _).trans (L.rAdd_neg a)) with add_comm := L.rAdd_comm }
  have rA : ∀ a b : R, L.rAdd a b = a + b := fun _ _ => rfl
  have rN : ∀ a : R, L.rNeg a = -a := fun _ => rfl
  have rZ : L.rZero = 0 := rfl
  have a0 : ∀ X, L.act X 0 = 0 := fun X => map_zero (AddMonoidHom.mk' (L.act X) (L.act_add_right X))
  have sp : ∀ (S : Splitting L) (g : SymForm L) Y Z,
      g.val Y Z = g.val (S.projH Y) Z + g.val (S.projV Y) Z := fun S g Y Z => by
    rw [← rA, ← g.add_left, S.decomp]
  have hH : ∀ (S : Splitting L) X, IsHoriz S (S.projH X) := fun S X => ⟨S.projH_idem X, S.projV_projH X⟩
  have hV : ∀ (S : Splitting L) X, IsVert S (S.projV X) := fun S X => ⟨S.projV_idem X, S.projH_projV X⟩
  have kH : ∀ (S : Splitting L) (g : SymForm L),
      (∀ X V, IsHoriz S X → IsVert S V → g.val X V = 0) →
      ∀ {X V}, IsHoriz S X → IsVert S V → koszul L g X X V = -lieDerivH L S g V X X := by
    intro S g hp X V x v
    simp only [koszul, lieDerivH, rSub, rZ, hp X V x v, L.bracket_self, g.zero_left, L.bracket_skew V X,
      g.neg_left, sp S g (L.bracket V X), g.symm (S.projV _), hp _ _ x (hV S _),
      g.symm X (S.projH _), rA, rN, a0]
    abel
  have kV : ∀ (S : Splitting L) (g : SymForm L),
      (∀ X V, IsHoriz S X → IsVert S V → g.val X V = 0) → IsInvolutive S →
      ∀ {U V X}, IsVert S U → IsVert S V → IsHoriz S X → koszul L g U V X = -lieDerivV L S g X U V := by
    intro S g hp hi U V X u v x
    simp only [koszul, lieDerivV, rSub, g.symm V X, g.symm U X, g.symm (L.bracket U V),
      hp X V x v, hp X U x u, hp X _ x (hi U V u v), L.bracket_skew X U, L.bracket_skew X V,
      g.neg_left, sp S g (L.bracket X _), hp _ _ (hH S _) u, hp _ _ (hH S _) v,
      g.symm (S.projV (L.bracket X V)), rA, rN, a0]
    abel
  have qA : ∀ (S : Splitting L) (g : SymForm L) V X Y Z,
      lieDerivH L S g V (L.eAdd X Y) Z = lieDerivH L S g V X Z + lieDerivH L S g V Y Z := by
    intro S g V X Y Z
    simp only [lieDerivH, rSub, g.add_left, L.act_add_right, L.bracket_skew _ V, L.bracket_add_left,
      S.projH_neg, S.projH_add, g.neg_left]
    simp only [rA, rN]
    abel
  have qS : ∀ (S : Splitting L) (g : SymForm L) V X Y,
      lieDerivH L S g V X Y = lieDerivH L S g V Y X := fun S g V X Y => by
    simp only [lieDerivH, rSub, rA, rN, g.symm Y X, g.symm (S.projH (L.bracket V Y)) X,
      g.symm Y (S.projH (L.bracket V X)), add_right_comm]
  constructor
  · rintro ⟨S, g, hA, hI, hTg, hPg, hgh, hpo, hBL, hTG⟩
    have hp := fun X V x => hpo X V ((hA.1 X).1 x)
    have hg := fun X Y x y => hgh X Y ((hA.1 X).1 x) ((hA.1 Y).1 y)
    refine ⟨S, hA, hI, fun V X Y v x y => ?_, g, hTg, fun p X _ => hPg p X trivial,
      fun X U V x u v => neg_eq_zero.mp ((kV S g hp hI u v x).symm.trans (hTG U V X u v x))⟩
    have hz : ∀ Z, IsHoriz S Z → lieDerivH L S h V Z Z = 0 := fun Z z => by
      have := neg_eq_zero.mp ((kH S g hp z v).symm.trans (hBL Z V z v))
      simpa only [lieDerivH, hg, z, hH, rZ] using this
    have hxy : IsHoriz S (L.eAdd X Y) := by simpa [S.projH_add, x.1, y.1] using hH S (L.eAdd X Y)
    have h1 := hz _ hxy
    rw [qA, qS S h V X, qS S h V Y, qA, qA, hz X x, hz Y y, qS S h V Y X, zero_add, add_zero] at h1
    exact L.rTwo_cancel _ h1
  · rintro ⟨S, hA, hI, hTI, v, hTv, hPv, hHP⟩
    have hp : ∀ X V, IsHoriz S X → IsVert S V → (orthSum S h v).val X V = 0 := fun X V x u => by
      simp only [orthSum, x.2, u.2, v.zero_left, h.symm _ L.eZero, h.zero_left, rA, rZ, zero_add]
    have hgH : ∀ X Y, IsHoriz S X → IsHoriz S Y → (orthSum S h v).val X Y = h.val X Y := fun X Y x y => by
      simp only [orthSum, x.1, x.2, y.1, v.zero_left, rA, rZ, add_zero]
    have hgV : ∀ X Y, IsVert S X → IsVert S Y → (orthSum S h v).val X Y = v.val X Y := fun X Y x y => by
      simp only [orthSum, x.1, x.2, y.1, h.zero_left, L.rZero_add]
    refine ⟨S, orthSum S h v, hA, hI, ⟨fun a X Y => ?_, fun p X Y hz => ?_⟩, fun p X _ hz => ?_,
      fun X Y x y => hgH X Y ((hA.1 X).2 x) ((hA.1 Y).2 y),
      fun X V x => hp X V ((hA.1 X).2 x), fun X V x u => ?_, fun U V X u w x => ?_⟩
    · simp only [orthSum, hA.2.1, hA.2.2.1, hT.1, hTv.1, hm]
    · simp only [orthSum, D.add, hT.2 p _ _ (hA.2.2.2 p X hz).1, hTv.2 p _ _ (hA.2.2.2 p X hz).2, add_zero]
    · have a1 := hP p _ ((hA.1 _).1 (hH S X))
      have a2 := hPv p _ (hV S X)
      simp only [orthSum, D.add]
      by_cases h1 : D.zeroAt p (S.projH X)
      · rw [hT.2 p _ _ h1, zero_add]
        exact a2 fun h2 => hz (S.decomp X ▸ D.vanish p _ _ h1 h2)
      by_cases h2 : D.zeroAt p (S.projV X)
      · rw [hTv.2 p _ _ h2, add_zero]; exact a1 h1
      exact add_pos (a1 h1) (a2 h2)
    · rw [kH S _ hp x u, rZ, neg_eq_zero]
      simpa only [lieDerivH, hgH, x, hH, rZ] using hTI V X X u x x
    · rw [kV S _ hp hI u w x, rZ, neg_eq_zero]
      simpa only [lieDerivV, hgV, u, w, hV, rZ] using hHP X U V x u w
