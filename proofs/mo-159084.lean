import OMAStatements.S_mo_159084
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Sigma.Basic
import Mathlib.Tactic.Abel

section
open OMA.S_mo_159084

namespace OMA.P_mo_159084

variable {G : Grp} {X : GAction G} {F : X.Carrier → Type}

instance : Group G.Carrier := { G with inv_mul_cancel := G.inv_mul }

theorem i_one : G.inv G.one = G.one := inv_one
theorem ii (g : G.Carrier) : G.inv (G.inv g) = g := inv_inv g
theorem im (g h : G.Carrier) : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := mul_inv_rev g h

theorem sig_cast {x y : X.Carrier} (h : x = y) (v : F x) : (⟨y, h ▸ v⟩ : Sigma F) = ⟨x,v⟩ := by
  cases h; rfl

theorem cast_from_sigma {x y : X.Carrier} (h : x = y) {v : F x} {w : F y}
    (e : (⟨x,v⟩ : Sigma F) = ⟨y,w⟩) : h ▸ v = w := by
  cases e; rfl

variable (θ : EquivCocycle X F)

def tm (g : G.Carrier) (p : Sigma F) : Sigma F := ⟨_, θ.theta g p.1 p.2⟩

theorem tm1 (p : Sigma F) : tm θ G.one p = p :=
  Sigma.eq (by simp [tm,i_one,X.act_one]) (θ.norm _ _ _)

theorem tmm (g h : G.Carrier) (p : Sigma F) : tm θ (G.mul g h) p = tm θ h (tm θ g p) :=
  Sigma.eq (by simp [tm,im,X.act_mul]) (θ.cocycle g h _ _ _).symm

def ta : EquivBundleAction X F := by
  let L g x (v : F x) : F (X.act g x) := congrArg (X.act · x) (ii g) ▸ θ.theta (G.inv g) x v
  have hl g x v : (⟨_, L g x v⟩ : Sigma F) = tm θ (G.inv g) ⟨x,v⟩ := sig_cast _ _
  exact ⟨L, fun x v => cast_from_sigma _ (by rw [hl, i_one, tm1]),
    fun g h x v => (cast_from_sigma _ (by simp [hl, im, tmm])).symm⟩

def oa (α : EquivBundleAction X F) : EquivCocycle X F where
  theta g := α.lift (G.inv g)
  cocycle g h x v e := (cast_from_sigma _ (by rw [im, α.lift_mul]; exact sig_cast _ _)).symm
  norm x v e := cast_from_sigma _ (by rw [i_one, ← sig_cast (X.act_one x), α.lift_one])

end OMA.P_mo_159084

open OMA.P_mo_159084

theorem OMA.solution : type_of% @OMA.S_mo_159084.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X
    refine ⟨?_, ?_, ?_⟩ <;> intro p <;>
      simp [d10,d11,s0,d20,d21,d22,d30,d31,d32,d33,i_one,im,X.act_one,X.act_mul,G.mul_assoc]
  · intro G X F
    refine ⟨fun θ g x v h₁ h₂ => ?_, ta, oa, ?_, ?_⟩
    · refine ⟨cast_from_sigma _ ?_, cast_from_sigma _ ?_⟩ <;>
        show tm θ _ (tm θ _ ⟨x,v⟩) = _ <;> simp [← tmm, G.mul_inv, G.inv_mul, tm1]
    all_goals
      rintro ⟨⟩
      simp only [ta, oa]
      congr
      funext g x v
      exact cast_from_sigma _ (by rw [ii g])
  · intro G A
    refine ⟨fun α => ?_, fun α => ⟨A.grp.one, fun g => ?_⟩, ?_, ?_⟩
    · have h := α.cocycle G.one G.one
      rw [G.one_mul, A.act_one] at h
      exact left_eq_mul.mp h
    · simp [i_one, A.act_hom_one, A.grp.one_mul, A.grp.mul_one]
    · rintro α β ⟨a, ha⟩
      refine ⟨a⁻¹, fun g => ?_⟩
      rw [ha]
      show _ = a⁻¹⁻¹ * (a⁻¹ * (α.val g * A.act g a) * A.act g a⁻¹)
      simp [mul_assoc, show A.act g a⁻¹ = (A.act g a)⁻¹ from map_inv (MonoidHom.mk' _ (A.act_hom_mul g)) a]
    · rintro α β γ ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨A.grp.mul a b, fun g => by simp only [hb, ha, im, A.act_hom_mul, A.grp.mul_assoc]⟩
  · intro G A
    letI : AddCommGroup A.Carrier :=
      letI : Zero A.Carrier := ⟨A.zero⟩
      letI : Add A.Carrier := ⟨A.add⟩
      letI : Neg A.Carrier := ⟨A.neg⟩
      { A with
        nsmul := nsmulRec
        zsmul := zsmulRec
        add_zero := fun a => (A.add_comm _ _).trans (A.zero_add a)
        neg_add_cancel := fun a => (A.add_comm _ _).trans (A.add_neg a) }
    simp only [delta0,delta1,delta2,A.act_add,A.act_neg,A.act_mul,G.mul_assoc]
    simp only [show A.add = (·+·) from rfl, show A.neg = (-·) from rfl, show A.zero = 0 from rfl]
    exact ⟨fun a g h => by abel, fun f g h k => by abel, fun f => forall₂_congr fun g h =>
      (Eq.congr_left (by abel)).trans (sub_eq_zero.trans eq_comm)⟩

end
