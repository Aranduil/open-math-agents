import OMAStatements.S_mo_486899
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_486899.Pf

theorem syn_fubini :
    MarkovEquiv
        (.letIn (coinTerm (Γ := []))
          (.letIn (wkTerm (coinTerm (Γ := [])))
            (.pair (.var (.there .here)) (.var .here))))
        (.letIn (coinTerm (Γ := []))
          (.letIn (wkTerm (coinTerm (Γ := [])))
            (.pair (.var .here) (.var (.there .here))))) :=
  MarkovEquiv.let_comm _ _ _

theorem syn_discard :
    MarkovEquiv
        (.letIn (coinTerm (Γ := [.base .bit])) (wkTerm (.var .here)))
        (.var .here) :=
  MarkovEquiv.let_discard _ _

theorem syn_eta :
    MarkovEquiv
        (.letIn corrCoinPair (.pair (.fst (.var .here)) (.snd (.var .here))))
        corrCoinPair :=
  MarkovEquiv.let_pair_eta _

section Gen
variable {Obj : Type} {Hom : Obj → Obj → Type} {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
  (C : MarkovCat Obj Hom unitObj tensorObj)

theorem to_unit {X : Obj} (f : Hom X unitObj) : f = C.del X := by
  rw [← C.id_comp f, ← C.del_unit, C.del_natural]

theorem fstProj_pair {X A B : Obj} (t : Hom X A) (u : Hom X B) :
    C.comp (fstProj C A B) (C.comp (C.tensorHom t u) (C.copy X)) = t := by
  unfold fstProj
  rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom _ _), C.tensor_comp, C.id_comp, C.del_natural]
  have h1 : C.tensorHom t (C.del X) = C.comp (C.tensorHom t (C.id unitObj)) (C.tensorHom (C.id X) (C.del X)) := by
    rw [C.tensor_comp, C.comp_id, C.id_comp]
  rw [h1, C.comp_assoc, ← C.comp_assoc (C.runit A), C.runit_nat, C.comp_assoc, C.copy_del_right, C.comp_id]

theorem sndProj_pair {X A B : Obj} (t : Hom X A) (u : Hom X B) :
    C.comp (sndProj C A B) (C.comp (C.tensorHom t u) (C.copy X)) = u := by
  unfold sndProj
  rw [C.comp_assoc, ← C.comp_assoc (C.tensorHom _ _), C.tensor_comp, C.id_comp, C.del_natural]
  have h1 : C.tensorHom (C.del X) u = C.comp (C.tensorHom (C.id unitObj) u) (C.tensorHom (C.del X) (C.id X)) := by
    rw [C.tensor_comp, C.comp_id, C.id_comp]
  rw [h1, C.comp_assoc, ← C.comp_assoc (C.lunit B), C.lunit_nat, C.comp_assoc, C.copy_del_left, C.comp_id]

end Gen

end OMA.S_mo_486899.Pf

namespace OMA.S_mo_486899.Pf2

def toQ : Prob → ℚ :=
  Quotient.lift (fun a : PreProb => (a.num : ℚ) / a.den) (by
    intro a b h
    have h' : a.num * b.den = b.num * a.den := h
    have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
    have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
    show (a.num : ℚ) / a.den = (b.num : ℚ) / b.den
    rw [div_eq_div_iff ha hb]
    exact_mod_cast h')

theorem toQ_inj : Function.Injective toQ := by
  intro x y h
  induction x using Quotient.ind with
  | _ a =>
  induction y using Quotient.ind with
  | _ b =>
    apply Quotient.sound
    have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
    have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
    have h' : (a.num : ℚ) / a.den = (b.num : ℚ) / b.den := h
    rw [div_eq_div_iff ha hb] at h'
    show a.num * b.den = b.num * a.den
    exact_mod_cast h'

theorem toQ_mk (p q : Nat) (hq : 0 < q) : toQ (mkProb p q hq) = (p : ℚ) / q := rfl

theorem toQ_zero : toQ probZero = 0 := by simp [probZero, toQ_mk]
theorem toQ_one : toQ probOne = 1 := by simp [probOne, toQ_mk]
theorem toQ_half : toQ probHalf = 1 / 2 := by simp [probHalf, toQ_mk]

theorem toQ_add (x y : Prob) : toQ (probAdd x y) = toQ x + toQ y := by
  induction x using Quotient.ind with
  | _ a =>
  induction y using Quotient.ind with
  | _ b =>
    show toQ (mkProb _ _ _) = (a.num : ℚ) / a.den + (b.num : ℚ) / b.den
    rw [toQ_mk]
    have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
    have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
    push_cast
    field_simp

theorem toQ_mul (x y : Prob) : toQ (probMul x y) = toQ x * toQ y := by
  induction x using Quotient.ind with
  | _ a =>
  induction y using Quotient.ind with
  | _ b =>
    show toQ (mkProb _ _ _) = (a.num : ℚ) / a.den * ((b.num : ℚ) / b.den)
    rw [toQ_mk]
    push_cast
    rw [div_mul_div_comm]

theorem toQ_sum {α : Type} (l : List α) (f : α → Prob) :
    toQ (probSum l f) = (l.map (fun a => toQ (f a))).sum := by
  induction l with
  | nil => exact toQ_zero
  | cons x xs ih =>
    show toQ (probAdd (f x) (probSum xs f)) = _
    rw [toQ_add, ih]; simp

theorem toQ_nonneg (x : Prob) : 0 ≤ toQ x := by
  induction x using Quotient.ind with
  | _ a => show (0 : ℚ) ≤ (a.num : ℚ) / a.den; positivity

theorem toQ_surj (r : ℚ) (hr : 0 ≤ r) : ∃ x, toQ x = r := by
  refine ⟨mkProb r.num.toNat r.den r.pos, ?_⟩
  rw [toQ_mk]
  have : (r.num.toNat : ℚ) = (r.num : ℚ) := by
    have h0 : 0 ≤ r.num := Rat.num_nonneg.mpr hr
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [this]; exact Rat.num_div_den r

instance decFinEl (A : FinObj) : DecidableEq (FinEl A) := finElDecEq A

theorem finEnum_nodup : ∀ A : FinObj, (finEnum A).Nodup
  | .unit => List.nodup_singleton _
  | .fin n => List.nodup_finRange n
  | .prod A B => by
    show ((finEnum A).flatMap (fun a => (finEnum B).map (fun b => (a, b)))).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (finEnum_nodup B).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine (finEnum_nodup A).pairwise_of_forall_ne ?_
    intro a _ a' _ hne
    rw [Function.onFun, List.disjoint_left]
    intro p hp hp'
    rw [List.mem_map] at hp hp'
    obtain ⟨b, _, rfl⟩ := hp
    obtain ⟨b', _, h⟩ := hp'
    exact hne (Prod.mk.inj h).1.symm

theorem mem_finEnum : ∀ (A : FinObj) (x : FinEl A), x ∈ finEnum A
  | .unit, () => List.mem_singleton_self _
  | .fin n, x => List.mem_finRange x
  | .prod A B, (x, y) => by
    show (x, y) ∈ (finEnum A).flatMap (fun a => (finEnum B).map (fun b => (a, b)))
    rw [List.mem_flatMap]
    exact ⟨x, mem_finEnum A x, List.mem_map.2 ⟨y, mem_finEnum B y, rfl⟩⟩

instance fintypeFinEl (A : FinObj) : Fintype (FinEl A) :=
  ⟨⟨finEnum A, finEnum_nodup A⟩, mem_finEnum A⟩

theorem listSum_finEnum (A : FinObj) (f : FinEl A → ℚ) :
    ((finEnum A).map f).sum = ∑ x, f x := by
  rw [Finset.sum_eq_multiset_sum]
  rfl

theorem toQ_probSum (A : FinObj) (f : FinEl A → Prob) :
    toQ (probSum (finEnum A) f) = ∑ x, toQ (f x) := by
  rw [toQ_sum, listSum_finEnum]


theorem sum_prod_FE (A B : FinObj) (f : FinEl (.prod A B) → ℚ) :
    ∑ x, f x = ∑ a : FinEl A, ∑ b : FinEl B, f (a, b) := by
  exact (Fintype.sum_equiv (ι := FinEl (.prod A B)) (κ := FinEl A × FinEl B) (Equiv.refl _) f
    (fun p => f p) (fun _ => rfl)).trans (Fintype.sum_prod_type _)

theorem ker_ext {A B : FinObj} (f g : FinKernel A B)
    (h : ∀ a b, toQ (f.prob a b) = toQ (g.prob a b)) : f = g := by
  cases f; cases g
  congr
  funext a b
  exact toQ_inj (h a b)

theorem ker_sum (A B : FinObj) (f : FinKernel A B) (a : FinEl A) :
    ∑ b, toQ (f.prob a b) = 1 := by
  rw [← toQ_probSum, f.sum_one a, toQ_one]

def compK {A B C : FinObj} (g : FinKernel B C) (f : FinKernel A B) : FinKernel A C where
  prob := kernelCompFn g f
  sum_one := fun a => by
    apply toQ_inj
    rw [toQ_probSum, toQ_one]
    unfold kernelCompFn
    simp only [toQ_probSum, toQ_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ker_sum, mul_one]

def tensK {A₁ A₂ B₁ B₂ : FinObj} (f₁ : FinKernel A₁ B₁) (f₂ : FinKernel A₂ B₂) :
    FinKernel (.prod A₁ A₂) (.prod B₁ B₂) where
  prob := kernelTensorFn f₁ f₂
  sum_one := fun a => by
    apply toQ_inj
    rw [toQ_probSum, toQ_one, sum_prod_FE]
    unfold kernelTensorFn
    simp only [toQ_mul]
    simp only [← Finset.mul_sum, ker_sum, mul_one]

def detK {A B : FinObj} (φ : FinEl A → FinEl B) : FinKernel A B where
  prob := fun a b => if φ a = b then probOne else probZero
  sum_one := fun a => by
    apply toQ_inj
    rw [toQ_probSum, toQ_one]
    simp only [apply_ite toQ, toQ_one, toQ_zero]
    rw [Finset.sum_ite_eq]; simp

theorem q_comp {A B C : FinObj} (g : FinKernel B C) (f : FinKernel A B) a c :
    toQ ((compK g f).prob a c) = ∑ b, toQ (f.prob a b) * toQ (g.prob b c) := by
  show toQ (kernelCompFn g f a c) = _
  unfold kernelCompFn
  rw [toQ_probSum]; simp only [toQ_mul]

theorem q_tens {A₁ A₂ B₁ B₂ : FinObj} (f₁ : FinKernel A₁ B₁) (f₂ : FinKernel A₂ B₂) a b :
    toQ ((tensK f₁ f₂).prob a b) = toQ (f₁.prob a.1 b.1) * toQ (f₂.prob a.2 b.2) := by
  show toQ (probMul _ _) = _
  rw [toQ_mul]

theorem q_det {A B : FinObj} (φ : FinEl A → FinEl B) a b :
    toQ ((detK φ).prob a b) = if φ a = b then 1 else 0 := by
  show toQ (if φ a = b then probOne else probZero) = _
  split_ifs
  · exact toQ_one
  · exact toQ_zero

theorem comp_det_right {A B C : FinObj} (g : FinKernel B C) (φ : FinEl A → FinEl B) a c :
    toQ ((compK g (detK φ)).prob a c) = toQ (g.prob (φ a) c) := by
  rw [q_comp]; simp only [q_det, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

theorem comp_det_left {A B C : FinObj} (φ : FinEl B → FinEl C) (f : FinKernel A B) a c :
    toQ ((compK (detK φ) f).prob a c) = ∑ b, if φ b = c then toQ (f.prob a b) else 0 := by
  rw [q_comp]; simp only [q_det, mul_ite, mul_one, mul_zero]

theorem comp_det_det {A B C : FinObj} (ψ : FinEl B → FinEl C) (φ : FinEl A → FinEl B) :
    compK (detK ψ) (detK φ) = detK (ψ ∘ φ) := by
  apply ker_ext; intro a c
  rw [comp_det_right]; simp only [q_det]; rfl

def pmap {A₁ A₂ B₁ B₂ : FinObj} (φ : FinEl A₁ → FinEl B₁) (ψ : FinEl A₂ → FinEl B₂) :
    FinEl (.prod A₁ A₂) → FinEl (.prod B₁ B₂) := fun p => (φ p.1, ψ p.2)

theorem tens_det_det {A₁ A₂ B₁ B₂ : FinObj} (φ : FinEl A₁ → FinEl B₁) (ψ : FinEl A₂ → FinEl B₂) :
    tensK (detK φ) (detK ψ) = detK (pmap φ ψ) := by
  apply ker_ext; intro a b
  rw [q_tens, q_det, q_det, q_det]
  have e : (pmap φ ψ a = b) ↔ (φ a.1 = b.1 ∧ ψ a.2 = b.2) :=
    Prod.ext_iff
  by_cases h1 : φ a.1 = b.1
  · by_cases h2 : ψ a.2 = b.2
    · rw [if_pos h1, if_pos h2, if_pos (e.2 ⟨h1, h2⟩)]; simp
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (e.1 h).2)]; simp
  · rw [if_neg h1, if_neg (fun h => h1 (e.1 h).1)]; simp


theorem comp_det_left_bij {A B C : FinObj} (φ : FinEl B → FinEl C) (ψ : FinEl C → FinEl B)
    (h1 : ∀ b, ψ (φ b) = b) (h2 : ∀ c, φ (ψ c) = c) (f : FinKernel A B) a c :
    toQ ((compK (detK φ) f).prob a c) = toQ (f.prob a (ψ c)) := by
  rw [comp_det_left]
  have : ∀ b, (φ b = c) ↔ (ψ c = b) := fun b =>
    ⟨fun h => by rw [← h, h1], fun h => by rw [← h, h2]⟩
  simp only [this]
  rw [Finset.sum_ite_eq]; simp

theorem comp_assocK {W X Y Z : FinObj} (h : FinKernel Y Z) (g : FinKernel X Y)
    (f : FinKernel W X) : compK (compK h g) f = compK h (compK g f) := by
  apply ker_ext; intro a d
  simp only [q_comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem id_compK {X Y : FinObj} (f : FinKernel X Y) : compK (detK id) f = f := by
  apply ker_ext; intro a b
  rw [comp_det_left_bij id id (fun _ => rfl) (fun _ => rfl)]; rfl

theorem comp_idK {X Y : FinObj} (f : FinKernel X Y) : compK f (detK id) = f := by
  apply ker_ext; intro a b
  rw [comp_det_right]; rfl

theorem tensor_compK {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : FinObj}
    (g₁ : FinKernel Y₁ Z₁) (g₂ : FinKernel Y₂ Z₂) (f₁ : FinKernel X₁ Y₁) (f₂ : FinKernel X₂ Y₂) :
    compK (tensK g₁ g₂) (tensK f₁ f₂) = tensK (compK g₁ f₁) (compK g₂ f₂) := by
  apply ker_ext; intro a c
  rw [q_comp, q_tens, q_comp, q_comp, sum_prod_FE, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro b1 _
  apply Finset.sum_congr rfl; intro b2 _
  show toQ (probMul _ _) * toQ (probMul _ _) = _
  rw [toQ_mul, toQ_mul]
  ring

def assocF (X Y Z : FinObj) : FinEl (.prod (.prod X Y) Z) → FinEl (.prod X (.prod Y Z)) :=
  fun p => (p.1.1, (p.1.2, p.2))
def assocInvF (X Y Z : FinObj) : FinEl (.prod X (.prod Y Z)) → FinEl (.prod (.prod X Y) Z) :=
  fun p => ((p.1, p.2.1), p.2.2)
def lunitF (X : FinObj) : FinEl (.prod .unit X) → FinEl X := fun p => p.2
def lunitInvF (X : FinObj) : FinEl X → FinEl (.prod .unit X) := fun x => ((), x)
def runitF (X : FinObj) : FinEl (.prod X .unit) → FinEl X := fun p => p.1
def runitInvF (X : FinObj) : FinEl X → FinEl (.prod X .unit) := fun x => (x, ())
def swapF (X Y : FinObj) : FinEl (.prod X Y) → FinEl (.prod Y X) := fun p => (p.2, p.1)
def copyF (X : FinObj) : FinEl X → FinEl (.prod X X) := fun x => (x, x)
def delF (X : FinObj) : FinEl X → FinEl .unit := fun _ => ()

theorem tens_det_id_left {A₁ A₂ B₂ : FinObj} (ψ : FinEl A₂ → FinEl B₂) :
    tensK (detK (A := A₁) id) (detK ψ) = detK (pmap id ψ) := tens_det_det _ _

def FSK : MarkovCat FinObj FinKernel .unit .prod where
  id := fun X => detK id
  comp := compK
  id_comp := id_compK
  comp_id := comp_idK
  comp_assoc := comp_assocK
  tensorHom := tensK
  tensor_id := fun X Y => by rw [tens_det_det]; rfl
  tensor_comp := tensor_compK
  assoc := fun X Y Z => detK (assocF X Y Z)
  assocInv := fun X Y Z => detK (assocInvF X Y Z)
  assoc_inv := fun X Y Z => by rw [comp_det_det]; rfl
  inv_assoc := fun X Y Z => by rw [comp_det_det]; rfl
  assoc_nat := fun f₁ f₂ f₃ => by
    apply ker_ext; intro a c
    rw [comp_det_left_bij _ (assocInvF _ _ _) (fun _ => rfl) (fun _ => rfl), comp_det_right]
    simp only [q_tens]
    show _ = _ * (_ * _)
    rw [mul_assoc]; rfl
  lunit := fun X => detK (lunitF X)
  lunitInv := fun X => detK (lunitInvF X)
  lunit_inv := fun X => by rw [comp_det_det]; rfl
  inv_lunit := fun X => by rw [comp_det_det]; rfl
  lunit_nat := fun f => by
    apply ker_ext; intro a c
    rw [comp_det_left_bij (lunitF _) (lunitInvF _) (fun _ => rfl) (fun _ => rfl), comp_det_right,
      q_tens, q_det]
    simp; rfl
  runit := fun X => detK (runitF X)
  runitInv := fun X => detK (runitInvF X)
  runit_inv := fun X => by rw [comp_det_det]; rfl
  inv_runit := fun X => by rw [comp_det_det]; rfl
  runit_nat := fun f => by
    apply ker_ext; intro a c
    rw [comp_det_left_bij (runitF _) (runitInvF _) (fun _ => rfl) (fun _ => rfl), comp_det_right,
      q_tens, q_det]
    simp; rfl
  swap := fun X Y => detK (swapF X Y)
  swap_swap := fun X Y => by rw [comp_det_det]; rfl
  swap_nat := fun f₁ f₂ => by
    apply ker_ext; intro a c
    rw [comp_det_left_bij _ (swapF _ _) (fun _ => rfl) (fun _ => rfl), comp_det_right,
      q_tens, q_tens]
    exact mul_comm _ _
  lunit_swap := fun X => by rw [comp_det_det]; rfl
  triangle := fun X Y => by rw [tens_det_det, comp_det_det, tens_det_det]; rfl
  pentagon := fun W X Y Z => by
    simp only [tens_det_det, comp_det_det]; rfl
  hexagon := fun X Y Z => by
    simp only [tens_det_det, comp_det_det]; rfl
  copy := fun X => detK (copyF X)
  del := fun X => detK (delF X)
  del_natural := fun f => by
    apply ker_ext; intro a c
    rw [comp_det_left, q_det]
    simp only [show ∀ b, delF _ b = c from fun _ => rfl, if_true, ker_sum]
  del_unit := by congr
  del_tensor := fun X Y => by rw [tens_det_det, comp_det_det]; rfl
  copy_assoc := fun X => by simp only [tens_det_det, comp_det_det]; rfl
  copy_comm := fun X => by rw [comp_det_det]; rfl
  copy_del_left := fun X => by simp only [tens_det_det, comp_det_det]; rfl
  copy_del_right := fun X => by simp only [tens_det_det, comp_det_det]; rfl
  copy_unit := by congr
  copy_tensor := fun X Y => by simp only [tens_det_det, comp_det_det]; rfl


theorem FSK_comp_prob {A B C : FinObj} (g : FinKernel B C) (f : FinKernel A B) :
    (FSK.comp g f).prob = kernelCompFn g f := rfl

theorem FSK_tensor_prob {A₁ A₂ B₁ B₂ : FinObj} (f₁ : FinKernel A₁ B₁) (f₂ : FinKernel A₂ B₂) :
    (FSK.tensorHom f₁ f₂).prob = kernelTensorFn f₁ f₂ := rfl

def nF : FinEl (.fin 2) → FinEl (.fin 2) := fun a => bitNotFn a

theorem bitNot_det : bitNotKernel = detK nF := by
  apply ker_ext; intro a b
  rw [q_det]
  show toQ (if (finElDecEq (.fin 2) (nF a) b).decide then probOne else probZero) = _
  split
  · next hd => rw [if_pos (of_decide_eq_true hd)]; exact toQ_one
  · next hd =>
    rw [if_neg (fun h => hd (decide_eq_true h))]; exact toQ_zero

theorem det_isDet {A B : FinObj} (φ : FinEl A → FinEl B) : IsDet FSK (detK φ) := by
  show compK (detK (copyF B)) (detK φ) = compK (tensK (detK φ) (detK φ)) (detK (copyF A))
  rw [comp_det_det, tens_det_det, comp_det_det]; rfl

theorem part4d1 :
    IsDet FSK (denoteTerm (bitInterp FSK) (.op .notOp (.var (.here (Γ := []))))) := by
  show IsDet FSK (compK bitNotKernel (compK (detK (runitF _)) (tensK (detK id) (detK (delF _)))))
  rw [bitNot_det, tens_det_det, comp_det_det, comp_det_det]
  exact det_isDet _

theorem part4d2 :
      denoteTerm (bitInterp FSK)
        (.letIn (.op .notOp (.var (.here (Γ := []))))
          (.pair (.var .here) (.var .here))) =
      denoteTerm (bitInterp FSK)
        (.pair (.op .notOp (.var (.here (Γ := []))))
               (.op .notOp (.var (.here (Γ := []))))) := by
  show compK (compK (tensK (compK (detK (runitF _)) (tensK (detK id) (detK (delF _))))
      (compK (detK (runitF _)) (tensK (detK id) (detK (delF _))))) (detK (copyF _)))
    (compK (tensK (compK bitNotKernel (compK (detK (runitF _)) (tensK (detK id) (detK (delF _)))))
      (detK id)) (detK (copyF _))) =
    compK (tensK (compK bitNotKernel (compK (detK (runitF _)) (tensK (detK id) (detK (delF _)))))
      (compK bitNotKernel (compK (detK (runitF _)) (tensK (detK id) (detK (delF _))))))
      (detK (copyF _))
  simp only [bitNot_det, tens_det_det, comp_det_det]
  rfl

end OMA.S_mo_486899.Pf2

namespace OMA.S_mo_486899.Pf3
open CategoryTheory MonoidalCategory

variable {Obj : Type} {Hom : Obj → Obj → Type} {uO : Obj} {tO : Obj → Obj → Obj}

def W (_C : MarkovCat Obj Hom uO tO) : Type := Obj

variable (C : MarkovCat Obj Hom uO tO)

instance catW : Category (W C) where
  Hom X Y := Hom X Y
  id X := C.id X
  comp f g := C.comp g f
  id_comp f := C.comp_id f
  comp_id f := C.id_comp f
  assoc f g h := (C.comp_assoc h g f).symm

instance structW : MonoidalCategoryStruct (W C) where
  tensorObj X Y := tO X Y
  whiskerLeft X _ _ f := C.tensorHom (C.id X) f
  whiskerRight f Y := C.tensorHom f (C.id Y)
  tensorHom f g := C.tensorHom f g
  tensorUnit := uO
  associator X Y Z := ⟨C.assoc X Y Z, C.assocInv X Y Z, C.inv_assoc X Y Z, C.assoc_inv X Y Z⟩
  leftUnitor X := ⟨C.lunit X, C.lunitInv X, C.inv_lunit X, C.lunit_inv X⟩
  rightUnitor X := ⟨C.runit X, C.runitInv X, C.inv_runit X, C.runit_inv X⟩

instance monW : MonoidalCategory (W C) := .ofTensorHom
  (id_tensorHom_id := fun X Y => C.tensor_id X Y)
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => C.tensor_comp g₁ g₂ f₁ f₂)
  (associator_naturality := fun f₁ f₂ f₃ => C.assoc_nat f₁ f₂ f₃)
  (leftUnitor_naturality := fun f => C.lunit_nat f)
  (rightUnitor_naturality := fun f => C.runit_nat f)
  (pentagon := fun W X Y Z => by
    exact (C.comp_assoc _ _ _).trans (C.pentagon W X Y Z))
  (triangle := fun X Y => C.triangle X Y)

def brW (X Y : W C) : X ⊗ Y ≅ Y ⊗ X := ⟨C.swap X Y, C.swap Y X, C.swap_swap X Y, C.swap_swap Y X⟩

theorem brW_sw (X Y : W C) : (brW C X Y).hom ≫ (brW C Y X).hom = 𝟙 _ := C.swap_swap X Y

theorem brW_sw'_assoc (X Y : W C) {Z : W C} (h : X ⊗ Y ⟶ Z) : (brW C X Y).hom ≫ (brW C Y X).hom ≫ h = h := by
  rw [← Category.assoc, brW_sw, Category.id_comp]

theorem hexF (X Y Z : W C) :
    (α_ X Y Z).hom ≫ (brW C X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
        ((brW C X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (brW C X Z).hom) := by
  exact (C.comp_assoc _ _ _).trans ((C.hexagon X Y Z).trans (C.comp_assoc _ _ _).symm)

theorem hexR (X Y Z : W C) :
    (α_ X Y Z).inv ≫ (brW C (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
        (X ◁ (brW C Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((brW C X Z).hom ▷ Y) := by
  have h := hexF C Z X Y
  have e1 : ((α_ X Y Z).inv ≫ (brW C (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) ≫
      ((α_ Z X Y).hom ≫ (brW C Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom) = 𝟙 _ := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, brW_sw'_assoc, Iso.inv_hom_id]
  have e2 : (((brW C Z X).hom ▷ Y) ≫ (α_ X Z Y).hom ≫ (X ◁ (brW C Z Y).hom)) ≫
      ((X ◁ (brW C Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((brW C X Z).hom ▷ Y)) = 𝟙 _ := by
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, brW_sw, whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight, id_whiskerRight]
  rw [h] at e1
  calc _ = ((α_ X Y Z).inv ≫ (brW C (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) ≫
      (((brW C Z X).hom ▷ Y) ≫ (α_ X Z Y).hom ≫ (X ◁ (brW C Z Y).hom)) ≫
      ((X ◁ (brW C Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((brW C X Z).hom ▷ Y)) := by
        rw [e2, Category.comp_id]
    _ = _ := by rw [← Category.assoc, e1, Category.id_comp]

instance braidW : SymmetricCategory (W C) where
  braiding := brW C
  braiding_naturality_right X _ _ f := C.swap_nat (C.id X) f
  braiding_naturality_left f Z := C.swap_nat f (C.id Z)
  hexagon_forward := hexF C
  hexagon_reverse := hexR C
  symmetry X Y := C.swap_swap X Y


section Coh
variable {K : Type} [Category K] [MonoidalCategory K] [BraidedCategory K]
def sg (A B X : K) : A ⊗ (B ⊗ X) ⟶ B ⊗ (A ⊗ X) := (α_ A B X).inv ≫ (β_ A B).hom ▷ X ≫ (α_ B A X).hom

theorem coh0 (X Y : K) : ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ X (𝟙_ K) (𝟙_ K) Y ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) = 𝟙 _ := by
  simp only [tensorμ, braiding_tensorUnit_left]
  monoidal

theorem coh1 (A B X : K) : ((λ_ A).inv ⊗ₘ 𝟙 (B ⊗ X)) ≫ tensorμ (𝟙_ K) A B X ≫ ((λ_ B).hom ⊗ₘ 𝟙 (A ⊗ X)) = sg A B X := by
  simp only [tensorμ, sg]
  monoidal

theorem coh2 (A X Y : K) : ((ρ_ A).inv ▷ (X ⊗ Y)) ≫ tensorμ A (𝟙_ K) X Y ≫ ((A ⊗ X) ◁ (λ_ Y).hom) = (α_ A X Y).inv := by
  simp only [tensorμ, braiding_tensorUnit_left]
  monoidal

theorem sg_nat {A A' B B' X X' : K} (f : A ⟶ A') (g : B ⟶ B') (h : X ⟶ X') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ sg A' B' X' = sg A B X ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  simp only [sg]
  rw [associator_inv_naturality_assoc, tensorHom_def (f ⊗ₘ g) h, Category.assoc,
    ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality,
    comp_whiskerRight_assoc, ← tensorHom_id (g ⊗ₘ f) X', associator_naturality, whisker_exchange_assoc,
    associator_naturality_right_assoc]
  simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
end Coh

section Mk
variable {C}

def cp (X : W C) : X ⟶ X ⊗ X := C.copy X
def dl (X : W C) : X ⟶ 𝟙_ (W C) := C.del X

theorem dl_nat {X Y : W C} (f : X ⟶ Y) : f ≫ dl Y = dl X := C.del_natural f
theorem dl_nat_assoc {X Y : W C} (f : X ⟶ Y) {Z : W C} (h : 𝟙_ (W C) ⟶ Z) : f ≫ dl Y ≫ h = dl X ≫ h := by
  rw [← Category.assoc, dl_nat]
theorem to_unit {X : W C} (f : X ⟶ 𝟙_ (W C)) : f = dl X := by
  exact (C.id_comp f).symm.trans ((congrArg (fun k => C.comp k f) C.del_unit.symm).trans (C.del_natural f))
theorem dl_unit : dl (𝟙_ (W C)) = 𝟙 _ := C.del_unit
theorem dl_tensor (X Y : W C) : dl (X ⊗ Y) = (dl X ⊗ₘ dl Y) ≫ (λ_ (𝟙_ (W C))).hom := C.del_tensor X Y
theorem cp_unit : cp (𝟙_ (W C)) = (λ_ (𝟙_ (W C))).inv := C.copy_unit
theorem cp_comm (X : W C) : cp X ≫ (β_ X X).hom = cp X := C.copy_comm X
theorem cp_assoc (X : W C) : cp X ≫ cp X ▷ X ≫ (α_ X X X).hom = cp X ≫ X ◁ cp X :=
  (C.comp_assoc _ _ _).trans (C.copy_assoc X)
theorem cp_dl_l (X : W C) : cp X ≫ dl X ▷ X = (λ_ X).inv := by
  rw [← Iso.comp_hom_eq_id, Category.assoc]
  exact (C.comp_assoc _ _ _).trans (C.copy_del_left X)
theorem cp_dl_r (X : W C) : cp X ≫ X ◁ dl X = (ρ_ X).inv := by
  rw [← Iso.comp_hom_eq_id, Category.assoc]
  exact (C.comp_assoc _ _ _).trans (C.copy_del_right X)
theorem cp_tensor (X Y : W C) : cp (X ⊗ Y) = (cp X ⊗ₘ cp Y) ≫ tensorμ X X Y Y := by
  have h : cp (X ⊗ Y) = (((((cp X ⊗ₘ cp Y) ≫ (α_ X X (Y ⊗ Y)).hom) ≫ (X ◁ (α_ X Y Y).inv)) ≫
      (X ◁ (β_ X Y).hom ▷ Y)) ≫ (X ◁ (α_ Y X Y).hom)) ≫ (α_ X Y (X ⊗ Y)).inv := C.copy_tensor X Y
  rw [h]; simp only [tensorμ, Category.assoc]

end Mk
section Det
variable {C}

def Det {X Y : W C} (f : X ⟶ Y) : Prop := f ≫ cp Y = cp X ≫ (f ⊗ₘ f)
def pr {X A B : W C} (f : X ⟶ A) (g : X ⟶ B) : X ⟶ A ⊗ B := cp X ≫ (f ⊗ₘ g)
def fstW (X Y : W C) : X ⊗ Y ⟶ X := X ◁ dl Y ≫ (ρ_ X).hom
def sndW (X Y : W C) : X ⊗ Y ⟶ Y := dl X ▷ Y ≫ (λ_ Y).hom

theorem pr_fst {X A B : W C} (f : X ⟶ A) (g : X ⟶ B) : pr f g ≫ fstW A B = f := by
  have : (f ⊗ₘ g) ≫ A ◁ dl B = X ◁ dl X ≫ f ▷ _ := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, dl_nat, MonoidalCategory.tensorHom_def']
  simp only [pr, fstW, Category.assoc]
  rw [reassoc_of% this, reassoc_of% (cp_dl_r X)]
  simp

theorem pr_snd {X A B : W C} (f : X ⟶ A) (g : X ⟶ B) : pr f g ≫ sndW A B = g := by
  have : (f ⊗ₘ g) ≫ dl A ▷ B = dl X ▷ X ≫ _ ◁ g := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, dl_nat, MonoidalCategory.tensorHom_def]
  simp only [pr, sndW, Category.assoc]
  rw [reassoc_of% this, reassoc_of% (cp_dl_l X)]
  simp

theorem pr_tensor {X A B A' B' : W C} (f : X ⟶ A) (g : X ⟶ B) (h : A ⟶ A') (k : B ⟶ B') :
    pr f g ≫ (h ⊗ₘ k) = pr (f ≫ h) (g ≫ k) := by
  simp [pr, tensorHom_comp_tensorHom]

theorem pr_comp {Z X A B : W C} (h : Z ⟶ X) (hd : Det h) (f : X ⟶ A) (g : X ⟶ B) :
    h ≫ pr f g = pr (h ≫ f) (h ≫ g) := by
  unfold pr Det at *
  rw [reassoc_of% hd, tensorHom_comp_tensorHom]

theorem det_id (X : W C) : Det (𝟙 X) := by unfold Det; simp

theorem det_comp {X Y Z : W C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Det f) (hg : Det g) : Det (f ≫ g) := by
  unfold Det at *
  rw [Category.assoc, hg, reassoc_of% hf, tensorHom_comp_tensorHom]

theorem det_tensor {X₁ X₂ Y₁ Y₂ : W C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} (hf : Det f) (hg : Det g) :
    Det (f ⊗ₘ g) := by
  unfold Det at *
  rw [cp_tensor, cp_tensor, ← Category.assoc, tensorHom_comp_tensorHom, hf, hg,
    ← tensorHom_comp_tensorHom, Category.assoc, tensorμ_natural, Category.assoc]

theorem det_dl (X : W C) : Det (dl X) := by
  unfold Det
  rw [cp_unit, ← cancel_mono (λ_ (𝟙_ (W C))).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (to_unit _).symm

theorem det_rho (X : W C) : Det (ρ_ X).hom := by
  unfold Det
  rw [cp_tensor, cp_unit, Category.assoc, MonoidalCategory.tensorHom_def, Category.assoc, ← tensor_right_unitality,
    rightUnitor_naturality]

theorem det_lam (X : W C) : Det (λ_ X).hom := by
  unfold Det
  rw [cp_tensor, cp_unit, Category.assoc, MonoidalCategory.tensorHom_def', Category.assoc, ← tensor_left_unitality,
    leftUnitor_naturality]

end Det
section Det2
variable {C}

theorem det_fst (X Y : W C) : Det (fstW X Y) :=
  det_comp (det_tensor (det_id X) (det_dl Y)) (det_rho X)

theorem det_snd (X Y : W C) : Det (sndW X Y) :=
  det_comp (det_tensor (det_dl X) (det_id Y)) (det_lam Y)

theorem cpA' (X : W C) : cp X ≫ cp X ▷ X = cp X ≫ X ◁ cp X ≫ (α_ X X X).inv := by
  rw [← Category.assoc (cp X), Iso.eq_comp_inv, Category.assoc]; exact cp_assoc X

theorem cpA'_assoc (X : W C) {Z : W C} (h : (X ⊗ X) ⊗ X ⟶ Z) :
    cp X ≫ cp X ▷ X ≫ h = cp X ≫ X ◁ cp X ≫ (α_ X X X).inv ≫ h := by
  rw [← Category.assoc, cpA']; simp

theorem cp_inner (X : W C) :
    cp X ≫ X ◁ cp X ≫ (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom = cp X ≫ X ◁ cp X := by
  rw [← cpA'_assoc, ← comp_whiskerRight_assoc, cp_comm, cp_assoc]

theorem cp_Q (X : W C) : cp X ≫ (cp X ⊗ₘ cp X) = cp X ≫ X ◁ (cp X ≫ X ◁ cp X) ≫ (α_ X X (X ⊗ X)).inv := by
  rw [MonoidalCategory.tensorHom_def, cpA'_assoc, ← associator_inv_naturality_right]
  simp

theorem det_cp (X : W C) : Det (cp X) := by
  unfold Det
  rw [cp_tensor, ← Category.assoc, cp_Q]
  simp only [tensorμ, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [cp_inner]

theorem det_pr {X A B : W C} {f : X ⟶ A} {g : X ⟶ B} (hf : Det f) (hg : Det g) : Det (pr f g) :=
  det_comp (det_cp X) (det_tensor hf hg)

theorem pr_fst_snd (X Y : W C) : pr (fstW X Y) (sndW X Y) = 𝟙 _ := by
  have e : (fstW X Y ⊗ₘ sndW X Y) = ((𝟙 X ⊗ₘ dl Y) ⊗ₘ (dl X ⊗ₘ 𝟙 Y)) ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) := by
    simp [fstW, sndW, tensorHom_comp_tensorHom]
  have h1 : cp X ≫ (𝟙 X ⊗ₘ dl X) = (ρ_ X).inv := by rw [id_tensorHom]; exact cp_dl_r X
  have h2 : cp Y ≫ (dl Y ⊗ₘ 𝟙 Y) = (λ_ Y).inv := by rw [tensorHom_id]; exact cp_dl_l Y
  rw [pr, e, cp_tensor, Category.assoc, ← Category.assoc (tensorμ X X Y Y), ← tensorμ_natural,
    ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, h1, h2, Category.assoc]
  exact coh0 X Y

end Det2
section Det3
variable {C}

theorem CT (A X : W C) : cp (A ⊗ X) ≫ (sndW A X ⊗ₘ 𝟙 (A ⊗ X)) = A ◁ cp X ≫ sg A X X := by
  have e : (sndW A X ⊗ₘ 𝟙 (A ⊗ X)) = ((dl A ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 A ⊗ₘ 𝟙 X)) ≫ ((λ_ X).hom ⊗ₘ 𝟙 (A ⊗ X)) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, id_tensorHom_id]; rfl
  have e2 : (cp A ⊗ₘ cp X) ≫ ((dl A ⊗ₘ 𝟙 A) ⊗ₘ (𝟙 X ⊗ₘ 𝟙 X)) = A ◁ cp X ≫ ((λ_ A).inv ⊗ₘ 𝟙 (X ⊗ X)) := by
    have h2 : cp A ≫ (dl A ⊗ₘ 𝟙 A) = (λ_ A).inv := by rw [tensorHom_id]; exact cp_dl_l A
    rw [tensorHom_comp_tensorHom, h2, ← id_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [e, cp_tensor, Category.assoc, ← Category.assoc (tensorμ A A X X), ← tensorμ_natural,
    ← Category.assoc, ← Category.assoc, e2, ← coh1]
  simp only [Category.assoc]

theorem CT2 (A X : W C) : cp (A ⊗ X) ≫ ((A ⊗ X) ◁ sndW A X) = A ◁ cp X ≫ (α_ A X X).inv := by
  have e : ((A ⊗ X) ◁ sndW A X) = ((𝟙 A ⊗ₘ 𝟙 X) ⊗ₘ (dl A ⊗ₘ 𝟙 X)) ≫ ((A ⊗ X) ◁ (λ_ X).hom) := by
    rw [← id_tensorHom (A ⊗ X) (λ_ X).hom, tensorHom_comp_tensorHom, id_tensorHom_id, Category.id_comp]; rfl
  have e2 : (cp A ⊗ₘ cp X) ≫ ((𝟙 A ⊗ₘ dl A) ⊗ₘ (𝟙 X ⊗ₘ 𝟙 X)) = A ◁ cp X ≫ ((ρ_ A).inv ▷ (X ⊗ X)) := by
    have h1 : cp A ≫ (𝟙 A ⊗ₘ dl A) = (ρ_ A).inv := by rw [id_tensorHom]; exact cp_dl_r A
    rw [tensorHom_comp_tensorHom, h1, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]
    simp
  rw [e, cp_tensor, Category.assoc, ← Category.assoc (tensorμ A A X X), ← tensorμ_natural,
    ← Category.assoc, ← Category.assoc, e2]
  simp only [Category.assoc]
  rw [coh2]

theorem CS (X : W C) : cp X ≫ X ◁ cp X ≫ sg X X X = cp X ≫ X ◁ cp X := by
  unfold sg; exact cp_inner X

theorem CS_assoc (X : W C) {Z : W C} (h : X ⊗ (X ⊗ X) ⟶ Z) :
    cp X ≫ X ◁ cp X ≫ sg X X X ≫ h = cp X ≫ X ◁ cp X ≫ h := by
  rw [← Category.assoc (X ◁ cp X), ← Category.assoc, CS, Category.assoc]

theorem sg_nat_assoc {A A' B B' X X' Z : W C} (f : A ⟶ A') (g : B ⟶ B') (h : X ⟶ X')
    (k : B' ⊗ (A' ⊗ X') ⟶ Z) :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ sg A' B' X' ≫ k = sg A B X ≫ (g ⊗ₘ (f ⊗ₘ h)) ≫ k := by
  rw [← Category.assoc, sg_nat, Category.assoc]

theorem tri {X A B D : W C} (a : X ⟶ A) (b : X ⟶ B) (c : X ⟶ D) :
    pr a (pr b c) = cp X ≫ X ◁ cp X ≫ (a ⊗ₘ (b ⊗ₘ c)) := by
  simp [pr, ← id_tensorHom, tensorHom_comp_tensorHom]

theorem pr_swap {X A B D : W C} (a : X ⟶ A) (b : X ⟶ B) (c : X ⟶ D) :
    pr a (pr b c) ≫ sg A B D = pr b (pr a c) := by
  rw [tri, tri, Category.assoc, Category.assoc, sg_nat, CS_assoc]

theorem key_comm {X A B : W C} (f : X ⟶ A) (g : X ⟶ B) :
    pr f (𝟙 X) ≫ pr (sndW A X ≫ g) (𝟙 (A ⊗ X)) = pr g (pr f (𝟙 X)) := by
  have e1 : pr (sndW A X ≫ g) (𝟙 (A ⊗ X)) = cp (A ⊗ X) ≫ (sndW A X ⊗ₘ 𝟙 (A ⊗ X)) ≫ (g ⊗ₘ 𝟙 (A ⊗ X)) := by
    simp [pr, tensorHom_comp_tensorHom]
  have e2 : pr f (𝟙 X) ≫ A ◁ cp X = cp X ≫ X ◁ cp X ≫ (f ⊗ₘ (𝟙 X ⊗ₘ 𝟙 X)) := by
    rw [pr, Category.assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [e1, ← Category.assoc (cp (A ⊗ X)), CT, ← Category.assoc, ← Category.assoc, e2, tri]
  simp only [Category.assoc]
  rw [sg_nat_assoc, CS_assoc, tensorHom_comp_tensorHom]
  simp

theorem key_assoc {X A B : W C} (t : X ⟶ A) (u : A ⊗ X ⟶ B) :
    pr t (𝟙 X) ≫ pr u (sndW A X) = pr (pr t (𝟙 X) ≫ u) (𝟙 X) := by
  have e1 : pr u (sndW A X) = cp (A ⊗ X) ≫ ((A ⊗ X) ◁ sndW A X) ≫ (u ▷ X) := by
    simp [pr, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom]
  have e2 : pr t (𝟙 X) ≫ A ◁ cp X = cp X ≫ X ◁ cp X ≫ (t ⊗ₘ (𝟙 X ⊗ₘ 𝟙 X)) := by
    rw [pr, Category.assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp
  rw [e1, ← Category.assoc (cp (A ⊗ X)), CT2, ← Category.assoc, ← Category.assoc, e2]
  simp only [Category.assoc]
  rw [associator_inv_naturality_assoc, ← cpA'_assoc, pr, pr, ← tensorHom_id, ← tensorHom_id u,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp only [Category.id_comp, Category.assoc]

end Det3
section Sem
variable {C} {S : Sig} (I : Interp S C)

theorem let_ren {X' X A : W C} (r : X' ⟶ X) (t : X ⟶ A) (hr : Det r) :
    (cp X' ≫ ((r ≫ t) ▷ X')) ≫ (A ◁ r) = r ≫ (cp X ≫ (t ▷ X)) := by
  unfold Det at hr
  rw [Category.assoc, ← MonoidalCategory.tensorHom_def, reassoc_of% hr, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.comp_id]

def tyW (A : Ty S.Base) : W C := denoteTy I A
def ctxW (Γ : Ctx S.Base) : W C := denoteCtx I Γ

def varW : ∀ {Γ : Ctx S.Base} {A : Ty S.Base}, Var Γ A → (ctxW I Γ ⟶ tyW I A)
  | B :: Γ, _, .here => fstW (tyW I B) (ctxW I Γ)
  | B :: Γ, _, .there v => sndW (tyW I B) (ctxW I Γ) ≫ varW v

def semW : ∀ {Γ : Ctx S.Base} {A : Ty S.Base}, Term S Γ A → (ctxW I Γ ⟶ tyW I A)
  | _, _, .var v => varW I v
  | Γ, _, .tt => dl (ctxW I Γ)
  | _, _, .op f t => semW t ≫ I.opHom f
  | _, _, .pair t u => pr (semW t) (semW u)
  | _, _, .fst (A := A) (B := B) t => semW t ≫ fstW (tyW I A) (tyW I B)
  | _, _, .snd (A := A) (B := B) t => semW t ≫ sndW (tyW I A) (tyW I B)
  | Γ, _, .letIn (A := A) t u => (cp (ctxW I Γ) ≫ (semW t ▷ ctxW I Γ)) ≫ semW u

theorem varW_eq : ∀ {Γ : Ctx S.Base} {A : Ty S.Base} (v : Var Γ A), denoteVar I v = varW I v
  | _ :: _, _, .here => rfl
  | _ :: _, _, .there v => by
    show C.comp (denoteVar I v) _ = C.comp (varW I v) _
    rw [varW_eq v]; rfl

theorem semW_eq {Γ : Ctx S.Base} {A : Ty S.Base} (t : Term S Γ A) : denoteTerm I t = semW I t := by
  induction t with
  | var v => exact varW_eq I v
  | tt => rfl
  | op f t ih => show C.comp _ (denoteTerm I t) = C.comp _ (semW I t); rw [ih]; rfl
  | pair t u ih1 ih2 =>
    show C.comp (C.tensorHom (denoteTerm I t) (denoteTerm I u)) _ = C.comp (C.tensorHom (semW I t) (semW I u)) _
    rw [ih1, ih2]; rfl
  | fst t ih => show C.comp _ (denoteTerm I t) = C.comp _ (semW I t); rw [ih]; rfl
  | snd t ih => show C.comp _ (denoteTerm I t) = C.comp _ (semW I t); rw [ih]; rfl
  | letIn t u ih1 ih2 =>
    show C.comp (denoteTerm I u) (C.comp (C.tensorHom (denoteTerm I t) _) _) =
      C.comp (semW I u) (C.comp (C.tensorHom (semW I t) _) _)
    rw [ih1, ih2]; rfl

def renW : ∀ (Γ : Ctx S.Base) {Δ : Ctx S.Base}, Ren Γ Δ → (ctxW I Δ ⟶ ctxW I Γ)
  | [], Δ, _ => dl (ctxW I Δ)
  | A :: Γ, _, ρ => pr (varW I (ρ .here)) (renW Γ (fun v => ρ (.there v)))

theorem det_varW : ∀ {Γ : Ctx S.Base} {A : Ty S.Base} (v : Var Γ A), Det (varW I v)
  | _ :: _, _, .here => det_fst _ _
  | _ :: _, _, .there v => det_comp (det_snd _ _) (det_varW v)

theorem det_renW : ∀ (Γ : Ctx S.Base) {Δ : Ctx S.Base} (ρ : Ren Γ Δ), Det (renW I Γ ρ)
  | [], _, _ => det_dl _
  | _ :: Γ, _, ρ => det_pr (det_varW I _) (det_renW Γ _)

theorem renW_var : ∀ {Γ : Ctx S.Base} {A : Ty S.Base} (v : Var Γ A) {Δ : Ctx S.Base} (ρ : Ren Γ Δ),
    renW I Γ ρ ≫ varW I v = varW I (ρ v)
  | _ :: _, _, .here, _, ρ => pr_fst _ _
  | B :: Γ, _, .there v, _, ρ => by
    show pr (varW I (ρ .here)) (renW I Γ (fun v => ρ (.there v))) ≫ sndW (tyW I B) (ctxW I Γ) ≫ varW I v = _
    rw [← Category.assoc, pr_snd, renW_var v]

theorem renW_there : ∀ (Γ : Ctx S.Base) {Δ : Ctx S.Base} {B : Ty S.Base} (ρ : Ren Γ Δ),
    renW I Γ (Δ := B :: Δ) (fun v => .there (ρ v)) = sndW (tyW I B) (ctxW I Δ) ≫ renW I Γ ρ
  | [], _, _, _ => (dl_nat _).symm
  | A :: Γ, Δ, B, ρ => by
    show pr (sndW (tyW I B) (ctxW I Δ) ≫ varW I (ρ .here)) (renW I Γ (fun v => .there (ρ (.there v)))) = _
    rw [renW_there Γ (fun v => ρ (.there v)), ← pr_comp _ (det_snd _ _)]
    rfl

theorem renW_id : ∀ (Γ : Ctx S.Base), renW I Γ (fun v => v) = 𝟙 (ctxW I Γ)
  | [] => dl_unit
  | A :: Γ => by
    show pr (fstW (tyW I A) (ctxW I Γ)) (renW I Γ (fun v => .there v)) = _
    have h := renW_there I Γ (B := A) (fun v => v)
    rw [h, renW_id Γ, Category.comp_id]
    exact pr_fst_snd _ _

theorem renW_lift (Γ : Ctx S.Base) {Δ : Ctx S.Base} {B : Ty S.Base} (ρ : Ren Γ Δ) :
    renW I (B :: Γ) (liftRen ρ) = tyW I B ◁ renW I Γ ρ := by
  show pr (fstW (tyW I B) (ctxW I Δ)) (renW I Γ (fun v => .there (ρ v))) = _
  rw [renW_there, ← Category.comp_id (fstW (tyW I B) (ctxW I Δ)), ← pr_tensor, pr_fst_snd, Category.id_comp, id_tensorHom]

theorem semW_ren {Γ : Ctx S.Base} {A : Ty S.Base} (t : Term S Γ A) :
    ∀ {Δ : Ctx S.Base} (ρ : Ren Γ Δ), semW I (renTerm ρ t) = renW I Γ ρ ≫ semW I t := by
  induction t with
  | var v => intro Δ ρ; exact (renW_var I v ρ).symm
  | tt => intro Δ ρ; exact (dl_nat _).symm
  | op f t ih => intro Δ ρ; show semW I (renTerm ρ t) ≫ _ = _; rw [ih]; exact Category.assoc _ _ _
  | pair t u ih1 ih2 =>
    intro Δ ρ
    show pr (semW I (renTerm ρ t)) (semW I (renTerm ρ u)) = _
    rw [ih1, ih2, ← pr_comp _ (det_renW I _ ρ)]; rfl
  | fst t ih => intro Δ ρ; show semW I (renTerm ρ t) ≫ _ = _; rw [ih]; exact Category.assoc _ _ _
  | snd t ih => intro Δ ρ; show semW I (renTerm ρ t) ≫ _ = _; rw [ih]; exact Category.assoc _ _ _
  | letIn t u ih1 ih2 =>
    intro Δ ρ
    show (cp _ ≫ (semW I (renTerm ρ t) ▷ _)) ≫ semW I (renTerm (liftRen ρ) u) = _
    rw [ih1, ih2, renW_lift]
    show _ = renW I _ ρ ≫ (cp _ ≫ (semW I t ▷ _)) ≫ semW I u
    have h := let_ren (renW I _ ρ) (semW I t) (det_renW I _ ρ)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ semW I u) h).trans (Category.assoc _ _ _))

end Sem
section Sound
variable {C} {S : Sig} (I : Interp S C)

theorem pr_id {X A : W C} (t : X ⟶ A) : cp X ≫ (t ▷ X) = pr t (𝟙 X) := by
  rw [pr, tensorHom_id]

theorem swap_sem (A1 A2 G : W C) :
    pr (sndW A1 (A2 ⊗ G) ≫ fstW A2 G) (A1 ◁ sndW A2 G) = sg A1 A2 G := by
  have e : (sndW A1 (A2 ⊗ G) ≫ fstW A2 G) ⊗ₘ (A1 ◁ sndW A2 G) =
      (sndW A1 (A2 ⊗ G) ⊗ₘ 𝟙 (A1 ⊗ (A2 ⊗ G))) ≫ (fstW A2 G ⊗ₘ (𝟙 A1 ⊗ₘ sndW A2 G)) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, id_tensorHom]
  rw [pr, e, ← Category.assoc, CT, Category.assoc, ← sg_nat, ← Category.assoc,
    ← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have : cp (A2 ⊗ G) ≫ (fstW A2 G ⊗ₘ sndW A2 G) = 𝟙 _ := pr_fst_snd A2 G
  rw [this, id_tensorHom_id, Category.id_comp]

theorem swap_sem' (A1 A2 G : W C) :
    pr (sndW A1 (A2 ⊗ G) ≫ fstW A2 G) (pr (fstW A1 (A2 ⊗ G)) (sndW A1 (A2 ⊗ G) ≫ sndW A2 G)) = sg A1 A2 G := by
  rw [← Category.comp_id (fstW A1 (A2 ⊗ G)), ← pr_tensor, pr_fst_snd, Category.id_comp, id_tensorHom]
  exact swap_sem _ _ _

theorem eta_gen (X A B : W C) (t : X ⟶ A ⊗ B) :
    pr t (𝟙 X) ≫ pr (fstW (A ⊗ B) X ≫ fstW A B) (fstW (A ⊗ B) X ≫ sndW A B) = t := by
  rw [← pr_comp _ (det_fst _ _), pr_fst_snd, Category.comp_id]
  exact pr_fst _ _

theorem comm_gen {X A1 A2 B : W C} (t1 : X ⟶ A1) (t2 : X ⟶ A2) (u : A2 ⊗ (A1 ⊗ X) ⟶ B) :
    pr t1 (𝟙 X) ≫ (cp (A1 ⊗ X) ≫ (sndW A1 X ≫ t2) ▷ (A1 ⊗ X)) ≫ u =
      pr t2 (𝟙 X) ≫ (cp (A2 ⊗ X) ≫ (sndW A2 X ≫ t1) ▷ (A2 ⊗ X)) ≫ sg A1 A2 X ≫ u := by
  rw [pr_id, pr_id, ← Category.assoc, key_comm, ← Category.assoc (pr t2 _), key_comm,
    ← Category.assoc, pr_swap]

theorem assoc_gen {X A B D : W C} (t : X ⟶ A) (u : A ⊗ X ⟶ B) (v : B ⊗ X ⟶ D) :
    pr (pr t (𝟙 X) ≫ u) (𝟙 X) ≫ v = pr t (𝟙 X) ≫ pr u (𝟙 (A ⊗ X)) ≫ (B ◁ sndW A X) ≫ v := by
  rw [← Category.assoc (pr u _), ← id_tensorHom, pr_tensor, Category.comp_id,
      Category.id_comp, ← Category.assoc, key_assoc]

theorem semW_wk {Γ : Ctx S.Base} {A B : Ty S.Base} (u : Term S Γ A) :
    semW I (wkTerm (C := B) u) = sndW (tyW I B) (ctxW I Γ) ≫ semW I u := by
  unfold wkTerm
  rw [semW_ren]
  have h : renW I Γ (Δ := B :: Γ) (fun v => .there v) = sndW (tyW I B) (ctxW I Γ) :=
    (renW_there I Γ (fun v => v)).trans (by rw [renW_id, Category.comp_id])
  rw [h]; rfl

theorem renW_swap (Γ : Ctx S.Base) (A1 A2 : Ty S.Base) :
    renW I (A2 :: A1 :: Γ) (swapTopRen (Γ := Γ) (A₁ := A1) (A₂ := A2)) = sg (tyW I A1) (tyW I A2) (ctxW I Γ) := by
  show pr (sndW (tyW I A1) (ctxW I (A2 :: Γ)) ≫ fstW (tyW I A2) (ctxW I Γ))
    (pr (fstW (tyW I A1) (ctxW I (A2 :: Γ))) (renW I Γ (Δ := A1 :: A2 :: Γ) (fun v => .there (.there v)))) = _
  have h1 : renW I Γ (Δ := A1 :: A2 :: Γ) (fun v => .there (.there v)) =
      sndW (tyW I A1) (ctxW I (A2 :: Γ)) ≫ sndW (tyW I A2) (ctxW I Γ) := by
    rw [renW_there I Γ (fun v => .there v), renW_there I Γ (fun v => v), renW_id, Category.comp_id]
  rw [h1]
  exact swap_sem' _ _ _

theorem semW_wk2 {Γ : Ctx S.Base} {A B D : Ty S.Base} (v : Term S (B :: Γ) D) :
    semW I (wk2Term (A := A) v) = (tyW I B ◁ sndW (tyW I A) (ctxW I Γ)) ≫ semW I v := by
  unfold wk2Term
  rw [semW_ren, renW_lift]
  have h : renW I Γ (Δ := A :: Γ) (fun v => .there v) = sndW (tyW I A) (ctxW I Γ) :=
    (renW_there I Γ (fun v => v)).trans (by rw [renW_id, Category.comp_id])
  rw [h]; rfl

theorem sound {Γ : Ctx S.Base} {A : Ty S.Base} {t₁ t₂ : Term S Γ A} (h : MarkovEquiv t₁ t₂) :
    semW I t₁ = semW I t₂ := by
  induction h with
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong_op f _ ih => simp only [semW, ih]
  | cong_pair _ _ ih1 ih2 => simp only [semW, ih1, ih2]; rfl
  | cong_fst _ ih => simp only [semW, ih]
  | cong_snd _ ih => simp only [semW, ih]
  | cong_letIn _ _ ih1 ih2 => simp only [semW, ih1, ih2]
  | unit_eta t => exact to_unit _
  | let_discard t u =>
    simp only [semW, semW_wk, pr_id]
    rw [← Category.assoc, pr_snd, Category.id_comp]
  | let_id t => simp only [semW, pr_id]; exact pr_fst _ _
  | fst_pair t u => exact pr_fst _ _
  | snd_pair t u => exact pr_snd _ _
  | let_pair_eta t =>
    simp only [semW, pr_id]
    exact eta_gen _ _ _ (semW I t)
  | let_var v u =>
    simp only [semW, pr_id]
    unfold substTopVar
    rw [semW_ren]
    congr 1
    show _ = pr (varW I v) (renW I _ (fun w => w))
    rw [renW_id]
  | let_comm t₁ t₂ u =>
    simp only [semW, pr_id, semW_wk]
    unfold swapTopTerm
    rw [semW_ren, renW_swap]
    exact comm_gen _ _ _
  | let_assoc t u v =>
    simp only [semW, pr_id, semW_wk2]
    exact assoc_gen _ _ _

end Sound
section Fin
variable {C}

theorem det_iff_gen {X A : W C} (t : X ⟶ A) :
    Det t ↔ (cp X ≫ t ▷ X) ≫ pr (fstW A X) (fstW A X) = pr t t := by
  have e : pr (fstW A X) (fstW A X) = fstW A X ≫ cp A := (det_fst A X).symm
  rw [e, pr_id, ← Category.assoc, pr_fst]
  exact Iff.rfl

theorem cp_fst (A : W C) : cp A ≫ fstW A A = 𝟙 A := by
  have := pr_fst (𝟙 A) (𝟙 A)
  rw [pr, id_tensorHom_id, Category.comp_id] at this
  exact this

theorem cp_snd (A : W C) : cp A ≫ sndW A A = 𝟙 A := by
  have := pr_snd (𝟙 A) (𝟙 A)
  rw [pr, id_tensorHom_id, Category.comp_id] at this
  exact this

theorem eta_fail_gen {X A : W C} (t : X ⟶ A) :
    pr (((cp X ≫ t ▷ X) ≫ pr (fstW A X) (fstW A X)) ≫ fstW A A)
      (((cp X ≫ t ▷ X) ≫ pr (fstW A X) (fstW A X)) ≫ sndW A A) =
      (cp X ≫ t ▷ X) ≫ pr (fstW A X) (fstW A X) ↔ Det t := by
  have e : pr (fstW A X) (fstW A X) = fstW A X ≫ cp A := (det_fst A X).symm
  rw [e, pr_id, ← Category.assoc, pr_fst, Category.assoc, cp_fst, Category.assoc, cp_snd,
    Category.comp_id]
  exact eq_comm

end Fin

theorem part1 {Obj : Type} {Hom : Obj → Obj → Type}
       {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
       (C : MarkovCat Obj Hom unitObj tensorObj)
       (S : Sig) (I : Interp S C)
       {Γ : Ctx S.Base} {A : Ty S.Base} {t₁ t₂ : Term S Γ A}
       (h : MarkovEquiv t₁ t₂) : denoteTerm I t₁ = denoteTerm I t₂ := by
  rw [semW_eq, semW_eq]; exact sound I h

theorem part2 {Obj : Type} {Hom : Obj → Obj → Type}
       {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
       (C : MarkovCat Obj Hom unitObj tensorObj)
       (S : Sig) (I : Interp S C)
       {Γ : Ctx S.Base} {A : Ty S.Base} (t : Term S Γ A) :
       IsDet C (denoteTerm I t) ↔
       denoteTerm I (.letIn t (.pair (.var .here) (.var .here))) =
       denoteTerm I (.pair t t) := by
  rw [semW_eq, semW_eq, semW_eq]
  exact det_iff_gen (semW I t)

theorem part4c {Obj : Type} {Hom : Obj → Obj → Type}
       {unitObj : Obj} {tensorObj : Obj → Obj → Obj}
       (C : MarkovCat Obj Hom unitObj tensorObj)
       (S : Sig) (I : Interp S C)
       {Γ : Ctx S.Base} {A : Ty S.Base} (t : Term S Γ A) :
       denoteTerm I (.pair (.fst (.letIn t (.pair (.var .here) (.var .here))))
         (.snd (.letIn t (.pair (.var .here) (.var .here))))) =
       denoteTerm I (.letIn t (.pair (.var .here) (.var .here))) ↔ IsDet C (denoteTerm I t) := by
  rw [semW_eq, semW_eq, semW_eq]
  exact eta_fail_gen (semW I t)


end OMA.S_mo_486899.Pf3

namespace OMA.S_mo_486899.Pf4
open Pf2 Pf3

def u0 : FinEl .unit := ()
def c01 : FinEl (.prod (.fin 2) (.fin 2)) := ((0 : Fin 2), (1 : Fin 2))

theorem coin_notdet : ¬ IsDet FSK (denoteTerm (bitInterp FSK) (coinTerm (Γ := []))) := by
  intro h
  have h2 := congrArg (fun k : FinKernel .unit (.prod (.fin 2) (.fin 2)) => toQ (k.prob u0 c01)) h
  change toQ ((compK (detK (copyF (.fin 2))) (compK fairCoinKernel (detK (delF .unit)))).prob u0 c01) =
    toQ ((compK (tensK (compK fairCoinKernel (detK (delF .unit))) (compK fairCoinKernel (detK (delF .unit))))
      (detK (copyF .unit))).prob u0 c01) at h2
  rw [comp_det_right, q_tens, comp_det_right, comp_det_right, comp_det_left] at h2
  have hz : (∑ b : FinEl (.fin 2), if copyF (.fin 2) b = c01
      then toQ ((compK fairCoinKernel (detK (delF .unit))).prob u0 b) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro hb
    have h1 : b = (0 : Fin 2) := congrArg Prod.fst hb
    have h3 : b = (1 : Fin 2) := congrArg Prod.snd hb
    rw [h1] at h3
    exact absurd (congrArg Fin.val (h3 : (0 : Fin 2) = 1)) (by norm_num)
  rw [hz] at h2
  have hh : ∀ x y, toQ (fairCoinKernel.prob x y) = 1 / 2 := fun _ _ => toQ_half
  rw [hh, hh] at h2
  norm_num at h2

end OMA.S_mo_486899.Pf4

namespace OMA.S_mo_486899.Pf4

theorem final' : type_of% @OMA.S_mo_486899.main := by
  refine ⟨Pf3.part1, Pf3.part2, ?_⟩
  refine ⟨Pf2.FSK, Pf2.FSK_comp_prob, Pf2.FSK_tensor_prob, Pf.syn_fubini, Pf.syn_discard, ?_,
    coin_notdet, Pf.syn_eta, ?_, Pf2.part4d1, Pf2.part4d2⟩
  · intro heq
    exact coin_notdet ((Pf3.part2 Pf2.FSK bitSig (bitInterp Pf2.FSK) coinTerm).2 heq)
  · intro heq
    exact coin_notdet ((Pf3.part4c Pf2.FSK bitSig (bitInterp Pf2.FSK) coinTerm).1 heq)

end OMA.S_mo_486899.Pf4

theorem OMA.solution : type_of% @OMA.S_mo_486899.main := OMA.S_mo_486899.Pf4.final'
