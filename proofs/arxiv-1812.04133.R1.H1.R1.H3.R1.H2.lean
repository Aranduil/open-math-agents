import OMAReductions.R_arxiv_1812_04133_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
# The first congruence layer in rank two

The p-th power of any lift of a unipotent matrix 1 + N with N² = 0
is exactly 1 + p N modulo p², for p at least five. Products of three
such powers account for every element of the special linear kernel.
-/
noncomputable section
namespace FirstLayer
open Matrix
open scoped Classical MatrixGroups
variable {p : ℕ} [Fact p.Prime]

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

def residue (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _

def red (p : ℕ) : Mat (ZMod (p^2)) →+* Mat (ZMod p) :=
  (residue p).mapMatrix

omit [Fact p.Prime] in
lemma p2 : (p : ZMod (p^2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow,ZMod.natCast_self]

lemma scalar_ker {x : ZMod (p^2)} (h : residue p x = 0) :
    ∃ y : ZMod (p^2), x = (p : ZMod (p^2)) * y := by
  have h' : p ∣ x.val := by
    apply (ZMod.natCast_eq_zero_iff x.val p).mp
    rw [← map_natCast (residue p), ZMod.natCast_zmod_val, h]
  obtain ⟨y,hy⟩ := h'
  exact ⟨y,by rw [← Nat.cast_mul,← hy,ZMod.natCast_zmod_val]⟩

lemma matrix_ker {x : Mat (ZMod (p^2))} (h : red p x = 0) :
    ∃ y : Mat (ZMod (p^2)), x = (p : ZMod (p^2)) • y := by
  have hc (i j) : residue p (x i j) = 0 := congrArg (fun z => z i j) h
  choose f hf using fun i j => scalar_ker (hc i j)
  exact ⟨Matrix.of f, Matrix.ext (fun i j => hf i j)⟩

omit [Fact p.Prime] in
lemma vanish (x : Mat (ZMod (p^2))) :
    (p : ZMod (p^2)) • (p : ZMod (p^2)) • x = 0 := by
  rw [← mul_smul, ← sq,p2,zero_smul]

lemma expand {R : Type} [CommRing R] (B : Mat R) (h : B^4 = 0) (k : ℕ) :
    (1+B)^k = 1 + (k:R) • B + (k.choose 2 : R) • B^2 + (k.choose 3 : R) • B^3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,ih,mul_add,mul_one,add_mul,add_mul,add_mul,one_mul,
      smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,← sq,← pow_succ,← pow_succ,h,smul_zero,
      Nat.choose_succ_succ k 2,Nat.choose_succ_succ k 1,Nat.choose_one_right]
    push_cast
    simp only [add_smul,one_smul]
    abel

lemma divisible_smul {x : Mat (ZMod (p^2))} (h : red p x = 0) {k : ℕ} (hk : p ∣ k) :
    (k : ZMod (p^2)) • x = 0 := by
  obtain ⟨y,rfl⟩ := matrix_ker h
  obtain ⟨z,rfl⟩ := hk
  rw [mul_comm,Nat.cast_mul,mul_smul,vanish,smul_zero]

theorem lift_unipotent (hp : 5 ≤ p) (A N : Mat (ZMod (p^2)))
    (h : red p A = red p (1 + N)) (nil : N^2 = 0) :
    A^p = 1 + (p : ZMod (p^2)) • N := by
  let B := A - 1
  have hb : red p B = red p N := by simp [B,h]
  have hb2 : red p (B^2) = 0 := by rw [map_pow,hb,← map_pow,nil,map_zero]
  have hb3 : red p (B^3) = 0 := by rw [pow_succ B 2,map_mul,hb2,zero_mul]
  have hb4 : B^4 = 0 := by
    obtain ⟨y,hy⟩ := matrix_ker hb2
    rw [show 4 = 2+2 by rfl,pow_add,hy,smul_mul_assoc,mul_smul_comm,vanish]
  have c := (Fact.out : p.Prime)
  have near : red p (B - N) = 0 := by rw [map_sub,hb,sub_self]
  have d := divisible_smul near (dvd_refl p)
  rw [smul_sub,sub_eq_zero] at d
  conv_lhs => rw [show A = 1 + B by unfold B; abel]
  rw [expand B hb4,d,
    divisible_smul hb2 (c.dvd_choose_self (by decide : 2 ≠ 0) (by omega)),
    divisible_smul hb3 (c.dvd_choose_self (by decide : 3 ≠ 0) (by omega)),add_zero,add_zero]

def reduction (p : ℕ) : GL (Fin 2) (ZMod (p^2)) →* GL (Fin 2) (ZMod p) :=
  GeneralLinearGroup.map (residue p)

omit [Fact p.Prime] in
theorem red_val (g : GL (Fin 2) (ZMod (p^2))) : (reduction p g).val = red p g.val := rfl

omit [Fact p.Prime] in
theorem red_det (A : Mat (ZMod (p^2))) :
    (red p A).det = residue p A.det := (RingHom.map_det (residue p) A).symm

omit [Fact p.Prime] in
lemma add_layer (X Y : Mat (ZMod (p^2))) :
    (1 + (p : ZMod (p^2)) • X) * (1 + (p : ZMod (p^2)) • Y) =
    1 + (p : ZMod (p^2)) • (X+Y) := by
  rw [mul_add,mul_one,add_mul,one_mul,smul_mul_assoc,mul_smul_comm,vanish,add_zero,smul_add,add_assoc]

omit [Fact p.Prime] in
lemma det_layer (X : Mat (ZMod (p^2))) :
    (1 + (p : ZMod (p^2)) • X).det = 1 + (p : ZMod (p^2)) * (X 0 0 + X 1 1) := by
  simp [Matrix.det_fin_two]
  linear_combination (X 0 0 * X 1 1 - X 0 1 * X 1 0) * (p2 (p := p))

variable {G : Type} [Group G] (ρ : G →* GL (Fin 2) (ZMod (p^2)))

def Realizes (X : Mat (ZMod (p^2))) : Prop := ∃ σ : G, (ρ σ).val = X

omit [Fact p.Prime] in
lemma product {X Y : Mat (ZMod (p^2))} (hX : Realizes ρ X) (hY : Realizes ρ Y) :
    Realizes ρ (X * Y) := by
  obtain ⟨σ,rfl⟩ := hX
  obtain ⟨τ,rfl⟩ := hY
  exact ⟨σ*τ,by rw [map_mul,Units.val_mul]⟩

theorem nilpotent (hp : 5 ≤ p) (surj : Function.Surjective ((reduction p).comp ρ))
    {N : Mat (ZMod (p^2))} (h : N^2 = 0) :
    Realizes ρ (1 + (p : ZMod (p^2)) • N) := by
  let g : GL (Fin 2) (ZMod (p^2)) :=
    ⟨1+N,1-N,by rw [mul_sub,mul_one,add_mul,one_mul,← sq,h,add_zero,add_sub_cancel_right],
      by rw [sub_mul,one_mul,mul_add,mul_one,← sq,h,add_zero,add_sub_cancel_right]⟩
  obtain ⟨σ,hσ⟩ := surj (reduction p g)
  refine ⟨σ^p,?_⟩
  rw [map_pow,Units.val_pow_eq_pow_val]
  exact lift_unipotent hp _ N (congrArg Units.val hσ) h

omit [Fact p.Prime] in
lemma decomposition {R : Type} [CommRing R] (x y z : R) :
    ∃ A B C : Mat R, A^2 = 0 ∧ B^2 = 0 ∧ C^2 = 0 ∧
      A+B+C = !![x,y;z,-x] := by
  refine ⟨!![x,x;-x,-x],!![0,y-x;0,0],!![0,0;z+x,0],?_,?_,?_,?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [sq,Fin.sum_univ_two,Matrix.mul_apply]

theorem special (hp : 5 ≤ p) (surj : Function.Surjective ((reduction p).comp ρ))
    {g : GL (Fin 2) (ZMod (p^2))} (hg : reduction p g = 1) (hd : g.val.det = 1) :
    Realizes ρ g.val := by
  have hv : red p (g.val - 1) = 0 := by rw [map_sub,← red_val,hg,map_one]; exact sub_self _
  obtain ⟨X,hX⟩ := matrix_ker hv
  have eg : g.val = 1 + (p : ZMod (p^2)) • X := sub_eq_iff_eq_add'.mp hX
  rw [eg,det_layer,add_eq_left] at hd
  obtain ⟨A,B,C,hA,hB,hC,e⟩ := decomposition (X 0 0) (X 0 1) (X 1 0)
  have total := product ρ (product ρ (nilpotent ρ hp surj hA) (nilpotent ρ hp surj hB))
    (nilpotent ρ hp surj hC)
  rw [add_layer,add_layer,e] at total
  have eq : (p : ZMod (p^2)) • X =
      (p : ZMod (p^2)) • (!![X 0 0,X 0 1;X 1 0,-X 0 0] : Mat (ZMod (p^2))) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    linear_combination hd
  rw [eg,eq]
  exact total

open scoped commutatorElement

/-- Perfectness supplies a lift with specified reduction and determinant one. -/
theorem det_one_lift (hp : 5 ≤ p) (surj : Function.Surjective ((reduction p).comp ρ))
    (g : SL(2,ZMod p)) : ∃ σ, (ρ σ).val.det = 1 ∧ reduction p (ρ σ) = g.toGL := by
  let r := (reduction p).comp ρ
  let d : G →* (ZMod (p^2))ˣ := GeneralLinearGroup.det.comp ρ
  have nz (k : ℕ) (hk : 0 < k) (kl : k < p) : (k : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hk kl)
  have two : (2 : ZMod p) ≠ 0 := by simpa using nz 2 (by decide) (by omega)
  have diff : (2 : ZMod p)^2 ≠ 1 := by
    intro eq
    apply nz 3 (by decide) (by omega)
    push_cast
    linear_combination eq
  have all : (⊤ : Subgroup SL(2,ZMod p)) ≤ (d.ker.map r).comap SpecialLinearGroup.toGL := by
    rw [← Matrix.SL2.commutator_eq_top two diff,commutator_def]
    apply Subgroup.commutator_le.mpr
    intro a _ b _
    obtain ⟨σ,e⟩ := surj a.toGL
    obtain ⟨τ,f⟩ := surj b.toGL
    refine ⟨⁅σ,τ⁆,?_,?_⟩
    · change d ⁅σ,τ⁆ = 1
      rw [map_commutatorElement,commutatorElement_def]
      simp [mul_assoc]
    · change (reduction p).comp ρ ⁅σ,τ⁆ = _
      rw [map_commutatorElement,e,f,map_commutatorElement]
  obtain ⟨σ,hσ,h⟩ := all (Subgroup.mem_top g)
  exact ⟨σ,congrArg Units.val (show d σ = 1 from hσ),h⟩

omit [Fact p.Prime] in
lemma principal_power (k : ℕ) :
    (1 + (p : ZMod (p^2))) ^ k = 1 + (p : ZMod (p^2)) * (k : ZMod (p^2)) := by
  induction k with
  | zero => simp
  | succ k h =>
    rw [pow_succ (1 + (p : ZMod (p^2))) k,h,Nat.cast_succ]
    linear_combination (k : ZMod (p^2)) * (p2 (p := p))

/-- A single determinant 1+p suffices. -/
theorem det_correction (hp : 5 ≤ p) (surj : Function.Surjective ((reduction p).comp ρ))
    (hd : ∃ σ, (ρ σ).val.det = 1 + (p : ZMod (p^2))) {g : GL (Fin 2) (ZMod (p^2))}
    (hg : reduction p g = 1) : ∃ τ, reduction p (ρ τ) = 1 ∧ (ρ τ).val.det = g.val.det := by
  obtain ⟨σ,hσ⟩ := hd
  have t : (reduction p (ρ σ)).val.det = 1 := by
    rw [red_val,red_det,hσ,map_add,map_one,map_natCast,ZMod.natCast_self,add_zero]
  obtain ⟨δ,hδ,e⟩ := det_one_lift ρ hp surj ⟨_,t⟩
  have e : reduction p (ρ δ) = reduction p (ρ σ) := e.trans (Units.ext rfl)
  have inv : (ρ δ⁻¹).val.det = 1 := by
    have he := congrArg (fun u : GL (Fin 2) (ZMod (p^2)) => u.val.det)
      (show ρ δ⁻¹ * ρ δ = 1 by rw [map_inv,inv_mul_cancel])
    simp only [Units.val_mul,det_mul,hδ,mul_one,Units.val_one,det_one] at he
    exact he
  have d : residue p (g.val.det - 1) = 0 := by
    rw [map_sub,← red_det,← red_val,hg,Units.val_one,det_one,map_one,sub_self]
  obtain ⟨x,hx⟩ := scalar_ker d
  refine ⟨(σ * δ⁻¹)^x.val,?_,?_⟩
  · rw [map_pow,map_mul,map_inv,map_pow,map_mul,map_inv,e,mul_inv_cancel,one_pow]
  · rw [map_pow,Units.val_pow_eq_pow_val,det_pow,map_mul,Units.val_mul,det_mul,hσ,
      inv,mul_one,principal_power,ZMod.natCast_zmod_val]
    exact (sub_eq_iff_eq_add'.mp hx).symm

theorem first_lift (hp : 5 ≤ p) (surj : Function.Surjective ((reduction p).comp ρ))
    (hd : ∃ σ, (ρ σ).val.det = 1 + (p : ZMod (p^2))) :
    Function.Surjective ρ := by
  intro g
  obtain ⟨σ,hσ⟩ := surj (reduction p g)
  change reduction p (ρ σ) = reduction p g at hσ
  let u := g * (ρ σ)⁻¹
  have hu : reduction p u = 1 := by unfold u; rw [map_mul,map_inv,hσ,mul_inv_cancel]
  obtain ⟨τ,hτ,he⟩ := det_correction ρ hp surj hd hu
  have a : reduction p (u * (ρ τ)⁻¹) = 1 := by rw [map_mul,map_inv,hτ,hu,inv_one,mul_one]
  have b : (u * (ρ τ)⁻¹).val.det = 1 := by
    rw [Units.val_mul,det_mul,← he,← det_mul,Units.mul_inv,det_one]
  obtain ⟨δ,hδ⟩ := special ρ hp surj a b
  have e : ρ δ = u * (ρ τ)⁻¹ := Units.ext hδ
  refine ⟨δ * τ * σ,?_⟩
  rw [map_mul,map_mul,e,inv_mul_cancel_right]
  exact inv_mul_cancel_right g (ρ σ)

end FirstLayer
theorem OMA.solution : OMA.R_arxiv_1812_04133_R1_H1_R1_H3_R1.H2 := by
  intro G _ p hp bound ρ surj det
  have : Fact p.Prime := ⟨hp⟩
  exact FirstLayer.first_lift ρ bound surj det

