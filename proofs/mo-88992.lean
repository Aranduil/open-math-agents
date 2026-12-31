import OMAStatements.S_mo_88992
import Mathlib
-- Credit: @pankajarm

namespace OMA.X113w4b
open OMA.S_mo_88992

instance kvecZero {k : KField} (A : KVec k) : Zero A.Carrier := ⟨A.zero⟩
instance kvecAdd {k : KField} (A : KVec k) : Add A.Carrier := ⟨A.add⟩
instance kvecNeg {k : KField} (A : KVec k) : Neg A.Carrier := ⟨A.neg⟩

instance kvecACG {k : KField} (A : KVec k) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}

theorem gAdd_eq (u v : GradedVec G) : gAdd u v = u + v := rfl
theorem gZero_eq : (gZero : GradedVec G) = 0 := rfl
theorem gNeg_eq (u : GradedVec G) : gNeg u = -u := rfl
theorem wAdd_eq (u v : WVec G) : wAdd u v = u + v := rfl
theorem wZero_eq : (wZero : WVec G) = 0 := rfl
theorem wNeg_eq (u : WVec G) : wNeg u = -u := rfl

theorem zapply_add (z : ShiftNilpotent G) (u v : GradedVec G) :
    z.apply (u + v) = z.apply u + z.apply v := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · show (G 0).zero = (G 0).zero + (G 0).zero
    exact (add_zero (0 : (G 0).Carrier)).symm
  · show (z.shift j).toLin.toFun ((G j.castSucc).add (u j.castSucc) (v j.castSucc)) = _
    rw [(z.shift j).toLin.map_add]; rfl

theorem zapply_zero (z : ShiftNilpotent G) : z.apply 0 = 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · exact (z.shift j).toLin.map_zero

def xH (z : ShiftNilpotent G) (y : SlicePerturbation G) : GradedVec G →+ GradedVec G where
  toFun := sliceOp z y
  map_zero' := by
    show gAdd (z.apply 0) (y.toFun gZero) = 0
    rw [zapply_zero, y.map_zero, gAdd_eq, gZero_eq, add_zero]
  map_add' u v := by
    show gAdd (z.apply (gAdd u v)) (y.toFun (gAdd u v)) = gAdd (gAdd (z.apply u) (y.toFun u)) (gAdd (z.apply v) (y.toFun v))
    rw [y.map_add]
    simp only [gAdd_eq, zapply_add]
    abel

theorem xH_apply (z : ShiftNilpotent G) (y : SlicePerturbation G) (v : GradedVec G) :
    xH z y v = sliceOp z y v := rfl

def inclMH : MVec G →+ GradedVec G where
  toFun := inclM
  map_zero' := by
    funext i; unfold inclM; split_ifs <;> rfl
  map_add' u v := by
    funext i
    show inclM (u + v) i = inclM u i + inclM v i
    unfold inclM; split_ifs
    · rfl
    · exact (add_zero (0 : (G i).Carrier)).symm

def projWH : GradedVec G →+ WVec G where
  toFun := projW
  map_zero' := rfl
  map_add' _ _ := rfl

def PsiH (z : ShiftNilpotent G) (y : SlicePerturbation G) : MVec G →+ WVec G :=
  projWH.comp ((xH z y).comp inclMH)

theorem inclM_cs (u : MVec G) (j : Fin (m + 1)) : inclM u j.castSucc = u j := by
  unfold inclM
  rw [dif_pos (by simp; omega)]
  rfl

theorem PsiH_apply (z : ShiftNilpotent G) (y : SlicePerturbation G) (u : MVec G) (j : Fin (m + 1)) :
    PsiH z y u j = (z.shift j).toLin.toFun (u j) + y.toFun (inclM u) j.succ := by
  show (G j.succ).add (z.apply (inclM u) j.succ) (y.toFun (inclM u) j.succ) = _
  show (G j.succ).add ((z.shift j).toLin.toFun (inclM u j.castSucc)) _ = _
  rw [inclM_cs]; rfl

theorem ydep (y : SlicePerturbation G) (u u' : MVec G) (j : Fin (m + 1))
    (h : ∀ i : Fin (m + 1), j.val < i.val → u i = u' i) :
    y.toFun (inclM u) j.succ = y.toFun (inclM u') j.succ := by
  apply y.filtration_dep
  intro i hi
  unfold inclM
  split_ifs with h1
  · exact h _ (by simp at hi; simp; omega)
  · rfl

theorem Psi_inj (z : ShiftNilpotent G) (y : SlicePerturbation G) :
    Function.Injective (PsiH z y) := by
  intro u u' h
  have key : ∀ d, ∀ j : Fin (m + 1), m - j.val < d → u j = u' j := by
    intro d
    induction d with
    | zero => intro j h; omega
    | succ d ih =>
      intro j hj
      have hd := congrFun h j
      rw [PsiH_apply, PsiH_apply, ydep y u u' j (fun i hi => ih i (by omega))] at hd
      have h2 := add_right_cancel hd
      have h3 := congrArg (z.shift j).invFun h2
      rwa [(z.shift j).left_inv, (z.shift j).left_inv] at h3
  funext j
  exact key (m + 1) j (by omega)

theorem Psi_surj (z : ShiftNilpotent G) (y : SlicePerturbation G) :
    Function.Surjective (PsiH z y) := by
  intro w
  have key : ∀ d, ∃ u : MVec G, ∀ j : Fin (m + 1), m - j.val < d → PsiH z y u j = w j := by
    intro d
    induction d with
    | zero => exact ⟨0, fun j h => by omega⟩
    | succ d ih =>
      obtain ⟨u, hu⟩ := ih
      let u' : MVec G := fun j => if m - j.val = d then
        (z.shift j).invFun (w j - y.toFun (inclM u) j.succ) else u j
      refine ⟨u', fun j hj => ?_⟩
      by_cases hjd : m - j.val = d
      · rw [PsiH_apply, ydep y u' u j (fun i hi => by
          show (if m - i.val = d then _ else u i) = u i
          rw [if_neg (by omega)])]
        show (z.shift j).toLin.toFun (if m - j.val = d then _ else u j) + _ = _
        rw [if_pos hjd, (z.shift j).right_inv, sub_add_cancel]
      · have : PsiH z y u' j = PsiH z y u j := by
          rw [PsiH_apply, PsiH_apply, ydep y u' u j (fun i hi => by
            show (if m - i.val = d then _ else u i) = u i
            rw [if_neg (by omega)])]
          congr 2
          show (if m - j.val = d then _ else u j) = u j
          rw [if_neg hjd]
        rw [this]; exact hu j (by omega)
  obtain ⟨u, hu⟩ := key (m + 1)
  exact ⟨u, funext fun j => hu j (by omega)⟩

noncomputable def PsiE (z : ShiftNilpotent G) (y : SlicePerturbation G) : MVec G ≃+ WVec G :=
  AddEquiv.ofBijective (PsiH z y) ⟨Psi_inj z y, Psi_surj z y⟩

theorem PsiE_apply (z : ShiftNilpotent G) (y : SlicePerturbation G) (u : MVec G) :
    PsiE z y u = projW (sliceOp z y (inclM u)) := rfl


noncomputable def psiF (z : ShiftNilpotent G) (y : SlicePerturbation G) : WVec G →+ GradedVec G :=
  (xH z y).comp (inclMH.comp (PsiE z y).symm.toAddMonoidHom)

noncomputable def phiF (z : ShiftNilpotent G) (y : SlicePerturbation G) (w : WVec G) : WVec G :=
  projW (sliceOp z y (psiF z y w))

theorem psiF_apply (z : ShiftNilpotent G) (y : SlicePerturbation G) (w : WVec G) :
    psiF z y w = sliceOp z y (inclM ((PsiE z y).symm w)) := rfl

theorem proj_psi (z : ShiftNilpotent G) (y : SlicePerturbation G) (w : WVec G) :
    projW (psiF z y w) = w := by
  rw [psiF_apply, ← PsiE_apply, AddEquiv.apply_symm_apply]

theorem psi_inj (z : ShiftNilpotent G) (y : SlicePerturbation G) :
    Function.Injective (psiF z y) := by
  intro a b h
  rw [← proj_psi z y a, ← proj_psi z y b, h]

theorem psi_proj {z : ShiftNilpotent G} (x : TransverseSliceElem z) (v : GradedVec G) :
    psiF z x.pert (projW (sliceOp z x.pert v)) = sliceOp z x.pert v := by
  obtain ⟨u, hu⟩ := x.image_from_M v
  rw [hu, psiF_apply, ← PsiE_apply, AddEquiv.symm_apply_apply]

theorem x_psi {z : ShiftNilpotent G} (x : TransverseSliceElem z) (w : WVec G) :
    sliceOp z x.pert (psiF z x.pert w) = psiF z x.pert (phiF z x.pert w) :=
  (psi_proj x _).symm

theorem zero_pert_psi (z : ShiftNilpotent G) (y : SlicePerturbation G)
    (hy : ∀ v, y.toFun v = gZero) (w : WVec G) : psiF z y w = inclW w := by
  have h1 : ∀ v, sliceOp z y v = z.apply v := by
    intro v; show gAdd _ (y.toFun v) = _; rw [hy, gAdd_eq, gZero_eq, add_zero]
  have h2 := proj_psi z y w
  rw [psiF_apply, h1] at h2 ⊢
  conv_rhs => rw [← h2]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem zero_pert_phi (z : ShiftNilpotent G) (y : SlicePerturbation G)
    (hy : ∀ v, y.toFun v = gZero) (w : WVec G) : phiF z y w = z.applyW w := by
  have h1 : ∀ v, sliceOp z y v = z.apply v := by
    intro v; show gAdd _ (y.toFun v) = _; rw [hy, gAdd_eq, gZero_eq, add_zero]
  unfold phiF
  rw [zero_pert_psi z y hy, h1]
  rfl

theorem part1 : ∀ (k : KField) (m : Nat) (G : Fin (m + 2) → KVec k)
        (z : ShiftNilpotent G) (y : SlicePerturbation G),
      ∃ invProj : WVec G → MVec G,
        (∀ u : MVec G, invProj (projW (sliceOp z y (inclM u))) = u) ∧
        (∀ w : WVec G, projW (sliceOp z y (inclM (invProj w))) = w) := by
  intro k m G z y
  exact ⟨(PsiE z y).symm, fun u => (PsiE z y).symm_apply_apply u,
    fun w => (PsiE z y).apply_symm_apply w⟩

theorem part2 : ∀ (k : KField) (m : Nat) (G : Fin (m + 2) → KVec k)
        (z : ShiftNilpotent G) (x : TransverseSliceElem z),
      ∃ (psi : WVec G → GradedVec G) (phi : WVec G → WVec G),
        (∀ w, ∃ v, sliceOp z x.pert v = psi w) ∧
        (∀ w, projW (psi w) = w) ∧
        (∀ v, psi (projW (sliceOp z x.pert v)) = sliceOp z x.pert v) ∧
        (∀ w, sliceOp z x.pert (psi w) = psi (phi w)) ∧
        (∀ v, projW (sliceOp z x.pert (sliceOp z x.pert v)) =
          phi (projW (sliceOp z x.pert v))) ∧
        ((∀ v, x.pert.toFun v = gZero) →
          (∀ w, psi w = inclW w) ∧ (∀ w, phi w = z.applyW w)) := by
  intro k m G z x
  refine ⟨psiF z x.pert, phiF z x.pert, fun w => ⟨_, (psiF_apply z x.pert w).symm⟩,
    proj_psi z x.pert, psi_proj x, x_psi x, fun v => ?_, fun hy =>
      ⟨zero_pert_psi z x.pert hy, zero_pert_phi z x.pert hy⟩⟩
  unfold phiF
  rw [psi_proj x]


def bwdSub {z : ShiftNilpotent G} (x : TransverseSliceElem z) {n kk : Nat} (Fl : FullFlagFiber wZero wAdd wNeg (phiF z x.pert) n) (hb1 : 1 ≤ kk)
    (hb2 : kk ≤ 2 * n - 1) (i : Nat) (hi : i ≤ 2 * n) (hne : i ≠ kk) (v : GradedVec G) : Prop :=
  if h : i < kk then ∃ w, Fl.sub i (by omega) w ∧ psiF z x.pert w = v
  else ∃ w, Fl.sub (i - 2) (by omega) w ∧ psiF z x.pert w = sliceOp z x.pert v

section flags
variable {z : ShiftNilpotent G} (x : TransverseSliceElem z) {n kk : Nat} {hk1 : 1 ≤ kk}
  {hk2 : kk ≤ 2 * n - 1}

theorem X_add (u v : GradedVec G) :
    sliceOp z x.pert (u + v) = sliceOp z x.pert u + sliceOp z x.pert v := (xH z x.pert).map_add u v
theorem X_zero : sliceOp z x.pert 0 = 0 := (xH z x.pert).map_zero
theorem X_sub (u v : GradedVec G) :
    sliceOp z x.pert (u - v) = sliceOp z x.pert u - sliceOp z x.pert v := (xH z x.pert).map_sub u v
theorem X_neg (u : GradedVec G) :
    sliceOp z x.pert (-u) = -sliceOp z x.pert u := (xH z x.pert).map_neg u

theorem phi_zero : phiF z x.pert 0 = 0 := by
  unfold phiF; rw [map_zero, X_zero]; rfl

theorem pf_subI (F : PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2)
    {i i' : Nat} (h : i = i') (hi : i ≤ 2 * n) (hi' : i' ≤ 2 * n) (hne : i ≠ kk) (hne' : i' ≠ kk)
    (v : GradedVec G) : F.sub i hi hne v ↔ F.sub i' hi' hne' v := by
  subst h; rfl

theorem ff_subI (F : FullFlagFiber wZero wAdd wNeg (phiF z x.pert) n)
    {i i' : Nat} (h : i = i') (hi : i ≤ 2 * n - 2) (hi' : i' ≤ 2 * n - 2)
    (v : WVec G) : F.sub i hi v ↔ F.sub i' hi' v := by
  subst h; rfl

def fwdSub (F : PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2)
    (j : Nat) (hj : j ≤ 2 * n - 2) (w : WVec G) : Prop :=
  if h : j < kk - 1 then F.sub j (by omega) (by omega) (psiF z x.pert w)
  else ∃ v, F.sub (j + 2) (by omega) (by omega) v ∧ sliceOp z x.pert v = psiF z x.pert w

theorem fwd_le (F : PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2)
    (j : Nat) (hj : j ≤ 2 * n - 2) (hjk : j ≤ kk - 1) (w : WVec G) :
    fwdSub x F j hj w ↔ F.sub j (by omega) (by omega) (psiF z x.pert w) := by
  unfold fwdSub
  by_cases h : j < kk - 1
  · rw [dif_pos h]
  · rw [dif_neg h]
    have hj' : j = kk - 1 := by omega
    subst hj'
    rw [F.x_kp1_eq_km1]
    constructor
    · rintro ⟨v, hv, hv'⟩
      exact ⟨v, (pf_subI x F (by omega) (by omega) (by omega) (by omega) (by omega) v).1 hv, hv'⟩
    · rintro ⟨v, hv, hv'⟩
      exact ⟨v, (pf_subI x F (by omega) (by omega) (by omega) (by omega) (by omega) v).1 hv, hv'⟩

def fwd (F : PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2) :
    FullFlagFiber wZero wAdd wNeg (phiF z x.pert) n where
  sub := fwdSub x F
  sub_zero j hj := by
    unfold fwdSub
    split_ifs with h
    · rw [wZero_eq, map_zero]; exact F.sub_zero _ _ _
    · exact ⟨0, F.sub_zero _ _ _, by rw [wZero_eq, map_zero, X_zero]⟩
  sub_add j hj u v hu hv := by
    unfold fwdSub at *
    split_ifs at * with h
    · rw [wAdd_eq, map_add]; exact F.sub_add _ _ _ _ _ hu hv
    · obtain ⟨a, ha, ha'⟩ := hu
      obtain ⟨b, hb, hb'⟩ := hv
      exact ⟨a + b, F.sub_add _ _ _ _ _ ha hb, by rw [X_add, ha', hb', wAdd_eq, map_add]⟩
  sub_neg j hj u hu := by
    unfold fwdSub at *
    split_ifs at * with h
    · rw [wNeg_eq, map_neg]; exact F.sub_neg _ _ _ _ hu
    · obtain ⟨a, ha, ha'⟩ := hu
      exact ⟨-a, F.sub_neg _ _ _ _ ha, by rw [X_neg, ha', wNeg_eq, map_neg]⟩
  bot_eq w := by
    rw [fwd_le x F 0 _ (by omega), F.bot_eq, wZero_eq]
    constructor
    · intro h; apply psi_inj z x.pert; rw [map_zero]; exact h
    · rintro rfl; exact map_zero _
  top_eq w := by
    unfold fwdSub
    rw [dif_neg (by omega)]
    exact ⟨inclM ((PsiE z x.pert).symm w),
      (pf_subI x F (by omega) (by omega) (by omega) (by omega) (by omega) _).2 (F.top_eq _), rfl⟩
  mono i j hi hj hij w hw := by
    by_cases hi' : i ≤ kk - 1
    · rw [fwd_le x F i hi hi'] at hw
      by_cases hj' : j ≤ kk - 1
      · rw [fwd_le x F j hj hj']; exact F.mono i j _ _ _ _ hij _ hw
      · unfold fwdSub; rw [dif_neg (by omega)]
        have h1 : F.sub (kk - 1) (by omega) (by omega) (psiF z x.pert w) :=
          F.mono i (kk - 1) _ _ _ _ hi' _ hw
        obtain ⟨v, hv, hv'⟩ := (F.x_kp1_eq_km1 _).1 h1
        exact ⟨v, F.mono (kk + 1) (j + 2) _ _ _ _ (by omega) v hv, hv'⟩
    · unfold fwdSub at hw ⊢
      rw [dif_neg (by omega)] at hw
      rw [dif_neg (by omega)]
      obtain ⟨v, hv, hv'⟩ := hw
      exact ⟨v, F.mono (i + 2) (j + 2) _ _ _ _ (by omega) v hv, hv'⟩
  x_step j hj hj0 w hw := by
    by_cases hj' : j ≤ kk - 1
    · rw [fwd_le x F j hj hj'] at hw
      rw [fwd_le x F (j - 1) _ (by omega), ← x_psi]
      exact F.x_step j _ (by omega) (by omega) hj0 _ hw
    · unfold fwdSub at hw ⊢
      rw [dif_neg (by omega)] at hw
      rw [dif_neg (by omega)]
      obtain ⟨v, hv, hv'⟩ := hw
      refine ⟨sliceOp z x.pert v, ?_, by rw [← x_psi, hv']⟩
      have := F.x_step (j + 2) _ (by omega) (by omega) (by omega) v hv
      exact (pf_subI x F (by omega) (by omega) (by omega) (by omega) (by omega) _).1 this

def bwd (Fl : FullFlagFiber wZero wAdd wNeg (phiF z x.pert) n) :
    PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2 where
  sub := bwdSub x Fl hk1 hk2
  sub_zero i hi hne := by
    unfold bwdSub
    split_ifs with h
    · exact ⟨0, Fl.sub_zero _ (by omega), map_zero _⟩
    · exact ⟨0, Fl.sub_zero _ (by omega), by rw [map_zero, gZero_eq, X_zero]⟩
  sub_add i hi hne u v hu hv := by
    unfold bwdSub at *
    split_ifs at * with h
    · obtain ⟨a, ha, rfl⟩ := hu
      obtain ⟨b, hb, rfl⟩ := hv
      exact ⟨a + b, Fl.sub_add _ (by omega) _ _ ha hb, by rw [map_add]; rfl⟩
    · obtain ⟨a, ha, ha'⟩ := hu
      obtain ⟨b, hb, hb'⟩ := hv
      exact ⟨a + b, Fl.sub_add _ (by omega) _ _ ha hb, by rw [map_add, ha', hb', gAdd_eq, X_add]⟩
  sub_neg i hi hne u hu := by
    unfold bwdSub at *
    split_ifs at * with h
    · obtain ⟨a, ha, rfl⟩ := hu
      exact ⟨-a, Fl.sub_neg _ (by omega) _ ha, by rw [map_neg]; rfl⟩
    · obtain ⟨a, ha, ha'⟩ := hu
      exact ⟨-a, Fl.sub_neg _ (by omega) _ ha, by rw [map_neg, ha', gNeg_eq, X_neg]⟩
  bot_eq v := by
    unfold bwdSub
    rw [dif_pos (by omega)]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [(Fl.bot_eq w).1 hw, wZero_eq, map_zero]; rfl
    · rintro rfl
      exact ⟨0, (Fl.bot_eq 0).2 rfl, map_zero _⟩
  top_eq v := by
    unfold bwdSub
    rw [dif_neg (by omega)]
    exact ⟨projW (sliceOp z x.pert v), Fl.top_eq _, psi_proj x v⟩
  mono i j hi hj hni hnj hij v hv := by
    unfold bwdSub at hv ⊢
    by_cases hi' : i < kk
    · rw [dif_pos hi'] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      by_cases hj' : j < kk
      · rw [dif_pos hj']
        exact ⟨w, Fl.mono i j (by omega) (by omega) hij w hw, rfl⟩
      · rw [dif_neg hj']
        refine ⟨phiF z x.pert w, ?_, (x_psi x w).symm⟩
        by_cases i0 : i = 0
        · subst i0
          have hw0 := (Fl.bot_eq w).1 hw
          have h0 : phiF z x.pert w = 0 := by rw [hw0, wZero_eq]; exact phi_zero x
          rw [h0]
          exact Fl.sub_zero _ (by omega)
        · have := Fl.x_step i (by omega) (by omega) w hw
          exact Fl.mono (i - 1) (j - 2) (by omega) (by omega) (by omega) _ this
    · rw [dif_neg hi'] at hv
      rw [dif_neg (by omega)]
      obtain ⟨w, hw, hw'⟩ := hv
      exact ⟨w, Fl.mono (i - 2) (j - 2) (by omega) (by omega) (by omega) w hw, hw'⟩
  ker_in_kp1 v hv := by
    unfold bwdSub
    rw [dif_neg (by omega)]
    refine ⟨0, Fl.sub_zero _ (by omega), ?_⟩
    rw [map_zero, hv]; rfl
  x_kp1_eq_km1 w' := by
    unfold bwdSub
    rw [dif_pos (by omega)]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨inclM ((PsiE z x.pert).symm w), ?_, rfl⟩
      rw [dif_neg (by omega)]
      exact ⟨w, (ff_subI x Fl (by omega) (by omega) (by omega) _).1 hw, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rw [dif_neg (by omega)] at hv
      obtain ⟨w, hw, hw'⟩ := hv
      exact ⟨w, (ff_subI x Fl (by omega) (by omega) (by omega) _).1 hw, hw'⟩
  x_step i hi hni hni1 hi0 v hv := by
    unfold bwdSub at hv ⊢
    by_cases hi' : i < kk
    · rw [dif_pos hi'] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      rw [dif_pos (by omega)]
      exact ⟨phiF z x.pert w, Fl.x_step i (by omega) hi0 w hw, (x_psi x w).symm⟩
    · rw [dif_neg hi'] at hv
      obtain ⟨w, hw, hw'⟩ := hv
      rw [dif_neg (by omega)]
      refine ⟨phiF z x.pert w, ?_, by rw [← x_psi, hw']⟩
      have := Fl.x_step (i - 2) (by omega) (by omega) w hw
      exact (ff_subI x Fl (by omega) (by omega) (by omega) _).1 this

theorem pf_ext {F F' : PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2}
    (h : ∀ i hi hne v, F.sub i hi hne v ↔ F'.sub i hi hne v) : F = F' := by
  cases F; cases F'
  congr
  funext i hi hne v
  exact propext (h i hi hne v)

theorem ff_ext {F F' : FullFlagFiber wZero wAdd wNeg (phiF z x.pert) n}
    (h : ∀ j hj w, F.sub j hj w ↔ F'.sub j hj w) : F = F' := by
  cases F; cases F'
  congr
  funext j hj w
  exact propext (h j hj w)

noncomputable def flagEquiv :
    PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2 ≃
      FullFlagFiber wZero wAdd wNeg (phiF z x.pert) n where
  toFun := fwd x
  invFun := bwd x
  left_inv F := by
    apply pf_ext x
    intro i hi hne v
    show bwdSub x (fwd x F) hk1 hk2 i hi hne v ↔ _
    unfold bwdSub
    by_cases hi' : i < kk
    · rw [dif_pos hi']
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact (fwd_le x F i (by omega) (by omega) w).1 hw
      · intro hv
        have h1 : F.sub (kk - 1) (by omega) (by omega) v := F.mono i (kk - 1) (by omega) (by omega) (by omega) (by omega) (by omega) _ hv
        obtain ⟨v', _, hv''⟩ := (F.x_kp1_eq_km1 _).1 h1
        refine ⟨projW (sliceOp z x.pert v'), ?_, by rw [psi_proj x, hv'']⟩
        refine (fwd_le x F i (by omega) (by omega) _).2 ?_
        rw [psi_proj x, hv'']
        exact hv
    · rw [dif_neg hi']
      constructor
      · rintro ⟨w, hw, hw'⟩
        change fwdSub x F (i - 2) (by omega) w at hw
        unfold fwdSub at hw
        rw [dif_neg (by omega)] at hw
        obtain ⟨v', hv', hv''⟩ := hw
        have h0 : sliceOp z x.pert (v - v') = 0 := by
          rw [X_sub, ← hw', hv'', sub_self]
        have h1 := F.ker_in_kp1 (v - v') h0
        have h2 : F.sub i hi hne (v - v') := F.mono (kk + 1) i (by omega) hi (by omega) hne (by omega) _ h1
        have h3 : F.sub i hi hne v' := (pf_subI x F (by omega) (by omega) (by omega) (by omega) (by omega) _).1 hv'
        have h4 := F.sub_add i hi hne _ _ h2 h3
        rw [gAdd_eq, sub_add_cancel] at h4
        exact h4
      · intro hv
        refine ⟨projW (sliceOp z x.pert v), ?_, psi_proj x v⟩
        show fwdSub x F (i - 2) (by omega) _
        unfold fwdSub
        rw [dif_neg (by omega)]
        exact ⟨v, (pf_subI x F (by omega) (by omega) (by omega) (by omega) (by omega) _).1 hv, (psi_proj x v).symm⟩
  right_inv Fl := by
    apply ff_ext x
    intro j hj w
    show fwdSub x (bwd x Fl) j hj w ↔ _
    unfold fwdSub
    by_cases hj' : j < kk - 1
    · rw [dif_pos hj']
      show bwdSub x Fl hk1 hk2 j (by omega) (by omega) _ ↔ _
      unfold bwdSub
      rw [dif_pos (by omega)]
      constructor
      · rintro ⟨w', hw', h'⟩
        rw [← psi_inj z x.pert h']; exact hw'
      · intro hw; exact ⟨w, hw, rfl⟩
    · rw [dif_neg hj']
      constructor
      · rintro ⟨v, hv, h2⟩
        change bwdSub x Fl hk1 hk2 (j + 2) (by omega) (by omega) _ at hv
        unfold bwdSub at hv
        rw [dif_neg (by omega)] at hv
        obtain ⟨w', hw', h1⟩ := hv
        rw [h2] at h1
        rw [← psi_inj z x.pert h1]
        exact (ff_subI x Fl (by omega) (by omega) (by omega) _).1 hw'
      · intro hw
        refine ⟨inclM ((PsiE z x.pert).symm w), ?_, rfl⟩
        show bwdSub x Fl hk1 hk2 (j + 2) (by omega) (by omega) _
        unfold bwdSub
        rw [dif_neg (by omega)]
        exact ⟨w, (ff_subI x Fl (by omega) (by omega) (by omega) _).1 hw, rfl⟩

end flags


theorem part3 : ∀ (k : KField) (m : Nat) (G : Fin (m + 2) → KVec k)
        (z : ShiftNilpotent G) (n kk : Nat) (hk1 : 1 ≤ kk) (hk2 : kk ≤ 2 * n - 1),
      ∃ (phiFam : TransverseSliceElem z → WVec G → WVec G),
        (∀ x : TransverseSliceElem z,
          (∀ v, x.pert.toFun v = gZero) → ∀ w, phiFam x w = z.applyW w) ∧
        Nonempty
          ((Σ x : TransverseSliceElem z,
              PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2) ≃
           (Σ x : TransverseSliceElem z,
              FullFlagFiber wZero wAdd wNeg (phiFam x) n)) := by
  intro k m G z n kk hk1 hk2
  exact ⟨fun x => phiF z x.pert, fun x hy w => zero_pert_phi z x.pert hy w,
    ⟨Equiv.sigmaCongrRight (fun x => flagEquiv x)⟩⟩

theorem part4 : (∃ (z2 h2 f2 yPos xPos yBad xBad : F5Vec4 → F5Vec4)
       (phiPos : F5Vec2 → F5Vec2) (vBad : F5Vec4),
      (∀ v, f5Comm h2 z2 v = let r := z2 v; ((2 * r.1.1, 2 * r.1.2), (2 * r.2.1, 2 * r.2.2))) ∧
      (∀ v, f5Comm h2 f2 v = let r := f2 v; ((-2 * r.1.1, -2 * r.1.2), (-2 * r.2.1, -2 * r.2.2))) ∧
      (∀ v, f5Comm z2 f2 v = h2 v) ∧
      (∀ v, f5Comm f2 yPos v = ((0, 0), (0, 0))) ∧
      (∃ v, yPos v ≠ ((0, 0), (0, 0))) ∧
      (∀ v, xPos v = let a := z2 v; let b := yPos v;
        ((a.1.1 + b.1.1, a.1.2 + b.1.2), (a.2.1 + b.2.1, a.2.2 + b.2.2))) ∧
      (∀ v, (xPos v).2 = (0, 0) → xPos v = ((0, 0), (0, 0))) ∧
      (∀ v, (xPos (xPos v)).2 = phiPos (xPos v).2) ∧
      (∃ w, phiPos w ≠ (0, 0)) ∧
      (∀ w, phiPos (phiPos w) = (0, 0)) ∧
      (∀ v, f5Comm f2 yBad v = ((0, 0), (0, 0))) ∧
      (∀ v, xBad v = let a := z2 v; let b := yBad v;
        ((a.1.1 + b.1.1, a.1.2 + b.1.2), (a.2.1 + b.2.1, a.2.2 + b.2.2))) ∧
      xBad vBad ≠ ((0, 0), (0, 0)) ∧
      (xBad vBad).2 = (0, 0) ∧
      (∀ v, xBad v = ((0, 0), (0, 0)) → v = ((0, 0), (0, 0)))) := by
  refine ⟨fun v => ((0, 0), (v.1.1, v.1.2)), fun v => ((-v.1.1, -v.1.2), (v.2.1, v.2.2)),
    fun v => ((v.2.1, v.2.2), (0, 0)), fun v => ((v.1.2, 0), (v.2.2, 0)),
    fun v => ((v.1.2, 0), (v.1.1 + v.2.2, v.1.2)), fun v => ((v.2.1, v.2.2), (0, 0)),
    fun v => ((v.2.1, v.2.2), (v.1.1, v.1.2)), fun w => (2 * w.2, 0), ((0, 0), (1, 0)),
    ?_, ?_, ?_, ?_, ⟨((0, 1), (0, 0)), by decide⟩, ?_, ?_, ?_, ⟨(0, 1), by decide⟩,
    ?_, ?_, ?_, by decide, by decide, ?_⟩
  all_goals intro v
  all_goals obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := v
  all_goals revert a b c d
  all_goals decide


end OMA.X113w4b

theorem OMA.solution : type_of% @OMA.S_mo_88992.main :=
  ⟨OMA.X113w4b.part1, OMA.X113w4b.part2, OMA.X113w4b.part3, OMA.X113w4b.part4⟩
