import OMAReductions.R_mo_429329_R2

-- Credit: @Qwert-ly (R2 reduction, transfer, and assembly)
-- Credit: @IvanWest33 (R1 reduction and R1.H1 construction, PR #178043)
-- Credit: @scsa007316 (shorter inlined R1.H1, PR #222844)
/-!
# MO 429329, R2.H2.R1: four-strand folding and half-twist/eigenline separation

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0

This file reduces OMA.R_mo_429329_R2.H2 to two hypotheses:
- H1: the four-strand prime-modular half-twist/eigenline separation criterion.
- H2: the 5 <= n case of OMA.R_mo_429329_R2.H2.

The n = 4 case is proved through the four-strand folding BraidGroup 4 -> BraidGroup 3,
the free-kernel identification, and the half-twist/eigenline separation criterion.
The n >= 5 case is exactly H2.

Credits and notices:
- R2 reduction and the three-strand transfer: @Qwert-ly.
- R1 reduction and R1.H1 construction (PR #178043): @IvanWest33.
- Shorter inlined R1.H1 (PR #222844): @scsa007316.
- The inlined LKB construction and four-strand folding sources are reused
  under Apache-2.0 with their notices preserved in the source below.
-/

namespace OMA.R_mo_429329_R2_H2_R1
open OMA.S_mo_429329

/-- Four-strand prime-modular half-twist / eigenline separation criterion. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ f : OMA.S_mo_429329.BraidGroup 4 →* (OMA.S_mo_429329.Matrices 4 p)ˣ,
      (∀ i : OMA.S_mo_429329.Generator 4,
        (f (PresentedGroup.of (rels := OMA.S_mo_429329.artinRelators 4) i)).val =
          OMA.S_mo_429329.generatorMatrix p i) →
      ∀ w : FreeGroup Bool,
        let x : OMA.S_mo_429329.BraidGroup 4 :=
          PresentedGroup.of (rels := OMA.S_mo_429329.artinRelators 4) 0
        let y : OMA.S_mo_429329.BraidGroup 4 :=
          PresentedGroup.of (rels := OMA.S_mo_429329.artinRelators 4) 1
        let z : OMA.S_mo_429329.BraidGroup 4 :=
          PresentedGroup.of (rels := OMA.S_mo_429329.artinRelators 4) 2
        let U := z * x⁻¹
        let W := y * U * y⁻¹
        let V := U⁻¹ * W
        let emb : FreeGroup Bool →* OMA.S_mo_429329.BraidGroup 4 :=
          FreeGroup.lift (fun b => if b then V else U)
        f (emb w * x * (emb w)⁻¹) = f x → emb w * x * (emb w)⁻¹ = x

/-- The 5 <= n case of OMA.R_mo_429329_R2.H2, inlined. -/
def H2 : Prop :=
∀ n p : ℕ, 5 ≤ n → p.Prime →
    ∀ f : Generator n → (Matrices n p)ˣ, (∀ i, (f i).val = generatorMatrix p i) →
    let eval := fun u : List (Generator n × Bool) =>
      (u.map (fun x => if x.2 then f x.1 else (f x.1)⁻¹)).prod
    ∀ w : List (Generator n × Bool), w ≠ [] →
      (∀ i j : ℕ, i < j → j < n →
        w.foldr (fun x (s : (ℕ × ℕ) × ℤ) =>
          let a := x.1.val
          let τ := Equiv.swap a (a+1)
          ((τ s.1.1, τ s.1.2),
            if min s.1.1 s.1.2 = a ∧ max s.1.1 s.1.2 = a+1 then
              if x.2 then s.2+1 else s.2-1 else s.2)) ((i,j),0) = ((i,j),0)) →
      (∀ u v z : List (Generator n × Bool), w = u ++ v ++ z → v ≠ [] → v.length < w.length → eval v ≠ 1) →
      eval w = 1 →
      (w.map (fun x =>
        let g := PresentedGroup.of (rels := artinRelators n) x.1
        if x.2 then g else g⁻¹)).prod = 1

end OMA.R_mo_429329_R2_H2_R1


/-!
Four-strand folding for MO 429329. Uses the generator conventions in the statement,
and the three-strand cyclic reduction and letter induction of Qwert-ly's R2.
All the matrix calculations below are over the actual Laurent ring of the statement.
-/
namespace OMA.Four
open OMA.S_mo_429329
open scoped Matrix
noncomputable section

private abbrev gen {n : ℕ} (i : Generator n) : BraidGroup n :=
  PresentedGroup.of (rels := artinRelators n) i
private def a : BraidGroup 3 := gen (n := 3) 0
private def b : BraidGroup 3 := gen (n := 3) 1

private def foldGen : Generator 4 → BraidGroup 3 := ![a,b,a]

lemma rel4 : ∀ w ∈ artinRelators 4, FreeGroup.lift foldGen w = 1 := by
  rintro w ⟨i,j,⟨h,rfl⟩ | ⟨h,rfl⟩⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    fin_cases i <;> fin_cases j <;> first | exact False.elim (by revert h; decide) | exact OMA.R_mo_429329_R2.Three.braid | exact OMA.R_mo_429329_R2.Three.braid.symm

private def fold : BraidGroup 4 →* BraidGroup 3 := PresentedGroup.toGroup rel4
lemma fold_gen (i : Generator 4) : fold (gen i) = foldGen i := PresentedGroup.toGroup.of rel4

private abbrev M (p : ℕ) := Matrix (Fin 2) (Fin 2) (Laurent p)
private def m (p : ℕ) (i : ℤ) : Laurent p := AddMonoidAlgebra.single (i,0) 1

variable (p : ℕ)
lemma mm (i j : ℤ) : m p i * m p j = m p (i+j) := by
  simp [m, AddMonoidAlgebra.single_mul_single]
lemma m0 : m p 0 = 1 := rfl
private def q := m p 1
private def u := m p (-1)
lemma qu : q p * u p = 1 := by rw [q,u,mm]; exact m0 p
lemma uq : u p * q p = 1 := by rw [mul_comm,qu]

private def A : M p := !![-q p,1;0,1]
private def B : M p := !![1,0;q p,-q p]
private def Ai : M p := !![-u p,u p;0,1]
private def Bi : M p := !![1,0;1,-u p]
private def Au : (M p)ˣ := ⟨A p,Ai p, by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A,Ai, Matrix.mul_apply, Fin.sum_univ_two, qu], by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [A,Ai, Matrix.mul_apply, Fin.sum_univ_two, uq]⟩
private def Bu : (M p)ˣ := ⟨B p,Bi p, by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B,Bi, Matrix.mul_apply, Fin.sum_univ_two, qu], by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B,Bi, Matrix.mul_apply, Fin.sum_univ_two, uq]⟩

private def half : M p := !![0,-q p;-(q p)^2,0]
lemma aba : A p * B p * A p = half p := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [A,B,half, Matrix.mul_apply, Fin.sum_univ_two]; ring
lemma bab : B p * A p * B p = half p := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [A,B,half, Matrix.mul_apply, Fin.sum_univ_two]; ring

private def gb : Generator 3 → (M p)ˣ := ![Au p,Bu p]
lemma rel3 : ∀ w ∈ artinRelators 3, FreeGroup.lift (gb p) w = 1 := by
  rintro w ⟨i,j,⟨h,rfl⟩ | ⟨h,rfl⟩⟩
  · fin_cases i <;> fin_cases j <;> exact False.elim (by revert h; decide)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    fin_cases i <;> fin_cases j <;> first | exact False.elim (by revert h; decide) | exact Units.ext ((aba p).trans (bab p).symm)

private def beta : BraidGroup 3 →* (M p)ˣ := PresentedGroup.toGroup (rel3 p)
private def act (g : BraidGroup 3) := (beta p g).val
lemma aa : act p a = A p := by rw [act,a,beta,gen,PresentedGroup.toGroup.of]; rfl
lemma ab : act p b = B p := by rw [act,b,beta,gen,PresentedGroup.toGroup.of]; rfl
lemma abi : act p b⁻¹ = Bi p := by rw [act,b,beta,map_inv,gen,PresentedGroup.toGroup.of]; rfl
lemma amul (g h : BraidGroup 3) : act p (g*h) = act p g * act p h := by simp [act]
lemma aone : act p 1 = 1 := by simp [act]

private def Z := (a * b * a) * (a * b * a)
lemma Zact : act p Z = m p 3 • (1 : M p) := by
  simp only [Z,amul,aa,ab,aba]
  have h : m p 3 = q p ^ 3 := by rw [q,pow_succ,pow_two,mm,mm]; rfl
  rw [h]
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [half, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Zpow (k : ℤ) : act p (Z ^ k) = m p (3*k) • (1 : M p) := by
  induction k using Int.induction_on with
  | zero => simp [aone,m0]
  | succ i ih =>
    rw [zpow_add, zpow_one, amul, ih, Zact, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, smul_smul, mm]
    simp [mul_add]
  | pred i ih =>
    have e : act p (Z ^ (-(i:ℤ)-1)) * act p Z = act p (Z ^ (-(i:ℤ))) := by
      rw [← amul, zpow_sub_one, inv_mul_cancel_right]
    have f : m p 3 * m p (-3) = 1 := by rw [mm]; exact m0 p
    rw [Zact, ih, Matrix.mul_smul, mul_one] at e
    calc
      _ = m p (-3) • (m p 3 • act p (Z ^ (-(i:ℤ)-1))) := by
        rw [smul_smul, mul_comm, f, one_smul]
      _ = _ := by rw [e, smul_smul, mm]; congr 2; ring


private def block (d : Bool) := if d then a else b⁻¹
private def bl (l : List Bool) := (l.map block).prod
private def F (d : Bool) : M p := if d then A p else !![q p,0;q p,-1]
private def prod (l : List Bool) := (l.map (F p)).prod
lemma scale (l : List Bool) : ∃ c : Laurent p, prod p l = c • act p (bl l) := by
  induction l with
  | nil => exact ⟨1, by simp [prod,bl,aone]⟩
  | cons d l ih =>
    obtain ⟨c,hc⟩ := ih
    change ∃ c, F p d * prod p l = c • act p (block d * bl l)
    rw [hc, amul, Matrix.mul_smul]
    cases d
    · have e : F p false = q p • Bi p := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [F,Bi,qu]
      exact ⟨c * q p, by rw [e,Matrix.smul_mul,smul_smul,show block false = b⁻¹ from rfl,abi]⟩
    · exact ⟨c,by rw [show block true = a from rfl,aa]; rfl⟩

lemma shift (x : Laurent p) (i : ℤ) :
    (q p * x).coeff (i,0) = x.coeff (i-1,0) := by
  simp [q,m,AddMonoidAlgebra.coeff_single_mul_apply,sub_eq_neg_add]

private def Good (N : M p) : Prop :=
  (∀ i j, ∀ k : ℤ, k < 0 → (N i j).coeff (k,0) = 0) ∧
  (N 1 0).coeff (0,0) = 0 ∧ (N 1 1).coeff (0,0) ≠ 0

lemma step (N : M p) (h : Good p N) (d : Bool) :
    Good p (F p d * N) ∧ ((F p d * N) 0 0).coeff (0,0) = 0 := by
  obtain ⟨hx,hy,hz⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j k hk
    cases d <;> fin_cases i <;>
      simp [F,A,Matrix.mul_apply,Fin.sum_univ_two,shift,hx _ _ k hk,
        hx _ _ (k-1) (by omega)]
  · cases d <;> simp [F,A,Matrix.mul_apply,Fin.sum_univ_two,shift,hy,
      hx 0 0 (-1) (by decide)]
  · cases d <;> simp [F,A,Matrix.mul_apply,Fin.sum_univ_two,shift,hz,
      hx 0 1 (-1) (by decide)]
  · cases d <;> simp [F,A,Matrix.mul_apply,Fin.sum_univ_two,shift,hy,
      hx 0 0 (-1) (by decide)]

lemma good [Fact p.Prime] (l : List Bool) : Good p (prod p l) := by
  induction l with
  | nil =>
    change Good p 1
    refine ⟨?_,by simp,?_⟩
    · intro i j k hk
      have h : (0:ℤ × ℤ) ≠ (k,0) := fun e => hk.ne (congrArg Prod.fst e).symm
      fin_cases i <;> fin_cases j <;>
        simp [AddMonoidAlgebra.one_def,h]
    · simp [AddMonoidAlgebra.one_def,Finsupp.single_apply]; rfl
  | cons d l ih => exact (step p _ ih d).1

theorem beta_injective [Fact p.Prime] : Function.Injective (beta p) := by
  apply OMA.R_mo_429329_R2.Three.faithful (beta p)
  · intro k he
    change beta p (Z ^ k) = 1 at he
    have e := Zpow p k
    rw [act, he, Units.val_one] at e
    have f := congrArg (fun N : M p => (N 0 0).coeff (0,0)) e
    by_contra hn
    have hk : 3*k ≠ 0 := by omega
    simp [m, Finsupp.single_apply, hk, AddMonoidAlgebra.one_def] at f
    exact f rfl
  · intro l hn k he
    change beta p (bl l * Z ^ k) = 1 at he
    have h : beta p (bl l) = beta p (Z ^ (-k)) := by
      rw [map_mul,mul_eq_one_iff_eq_inv] at he
      rw [he,zpow_neg,map_inv]
    obtain ⟨c,hc⟩ := scale p l
    rw [act,h,← act,Zpow,smul_smul] at hc
    have hd : (prod p l) 0 0 = (prod p l) 1 1 := by rw [hc]; simp
    apply (good p l).2.2
    rw [← hd]
    cases l with
    | nil => exact False.elim (hn rfl)
    | cons d l => exact (step p _ (good p l) d).2

private def weight : Multiplicative (ℤ × ℤ) →* Laurent p where
  toFun v := ↑(((-1 : (Laurent p)ˣ)) ^ v.toAdd.2) * m p (v.toAdd.1-v.toAdd.2)
  map_one' := by simp [m0]
  map_mul' v w := by
    change ↑((-1 : (Laurent p)ˣ) ^ (v.toAdd.2 + w.toAdd.2)) *
      m p (v.toAdd.1 + w.toAdd.1 - (v.toAdd.2 + w.toAdd.2)) = _
    rw [zpow_add,Units.val_mul]
    rw [show v.toAdd.1 + w.toAdd.1 - (v.toAdd.2 + w.toAdd.2) =
      (v.toAdd.1-v.toAdd.2) + (w.toAdd.1-w.toAdd.2) by omega, ← mm]
    ring

private def spec : Laurent p →+* Laurent p :=
  (AddMonoidAlgebra.lift (ZMod p) (Laurent p) (ℤ × ℤ) (weight p)).toRingHom
lemma spec_q : spec p (AddMonoidAlgebra.single (1,0) 1) = q p := by
  simp [spec,AddMonoidAlgebra.lift_single,weight,q]
lemma spec_t : spec p (AddMonoidAlgebra.single (0,1) 1) = -u p := by
  simp [spec,AddMonoidAlgebra.lift_single,weight,u]

private def pairs : Fin 6 ≃ PairIndex 4 where
  toFun := ![⟨(0,1), by decide⟩, ⟨(0,2), by decide⟩, ⟨(0,3), by decide⟩,
    ⟨(1,2), by decide⟩, ⟨(1,3), by decide⟩, ⟨(2,3), by decide⟩]
  invFun s := ![![0,0,1,2],![0,0,3,4],![0,0,0,5],![0,0,0,0]] s.val.1 s.val.2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact (False.elim (by revert h; decide))

private abbrev N (p : ℕ) := Matrix (Fin 6) (Fin 6) (Laurent p)
private def D : Matrices 4 p →+* N p :=
  (Matrix.reindexRingEquiv (Laurent p) pairs.symm).toRingHom.comp (spec p).mapMatrix

private def P : Matrix (Fin 6) (Fin 2) (Laurent p) :=
  !![0,q p; q p,-q p; -q p,0; -q p,0; q p,-1; 0,1]
private def L : Matrix (Fin 2) (Fin 6) (Laurent p) :=
  !![0,0,0,-u p,0,0; 0,0,0,0,0,1]

lemma LP : L p * P p = 1 := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [L,P,Matrix.mul_apply,Fin.sum_univ_succ,uq]

lemma entry (i : Generator 4) (r s : Fin 6) :
    D p (generatorMatrix p i) r s =
      spec p (generatorMatrix p i (pairs r) (pairs s)) := rfl


lemma s20 : spec p (AddMonoidAlgebra.single (2,0) 1) = q p * q p := by
  rw [q,mm]; simp [spec,AddMonoidAlgebra.lift_single,weight]
lemma s11 : spec p (AddMonoidAlgebra.single (1,1) 1) = -1 := by
  simp [spec,AddMonoidAlgebra.lift_single,weight,m0]
lemma s21 : spec p (AddMonoidAlgebra.single (2,1) 1) = -q p := by
  norm_num [spec,AddMonoidAlgebra.lift_single,weight,q]

private lemma cols_row_0_0 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨0, by decide⟩ : Generator 4)) * P p) (⟨0, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨0, by decide⟩ : Generator 4))) (⟨0, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_0_1 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨0, by decide⟩ : Generator 4)) * P p) (⟨1, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨0, by decide⟩ : Generator 4))) (⟨1, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_0_2 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨0, by decide⟩ : Generator 4)) * P p) (⟨2, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨0, by decide⟩ : Generator 4))) (⟨2, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_0_3 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨0, by decide⟩ : Generator 4)) * P p) (⟨3, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨0, by decide⟩ : Generator 4))) (⟨3, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_0_4 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨0, by decide⟩ : Generator 4)) * P p) (⟨4, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨0, by decide⟩ : Generator 4))) (⟨4, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    ring
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    ring

private lemma cols_row_0_5 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨0, by decide⟩ : Generator 4)) * P p) (⟨5, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨0, by decide⟩ : Generator 4))) (⟨5, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_1_0 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨1, by decide⟩ : Generator 4)) * P p) (⟨0, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨1, by decide⟩ : Generator 4))) (⟨0, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_1_1 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨1, by decide⟩ : Generator 4)) * P p) (⟨1, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨1, by decide⟩ : Generator 4))) (⟨1, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    ring
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_1_2 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨1, by decide⟩ : Generator 4)) * P p) (⟨2, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨1, by decide⟩ : Generator 4))) (⟨2, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_1_3 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨1, by decide⟩ : Generator 4)) * P p) (⟨3, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨1, by decide⟩ : Generator 4))) (⟨3, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    ring
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    ring

private lemma cols_row_1_4 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨1, by decide⟩ : Generator 4)) * P p) (⟨4, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨1, by decide⟩ : Generator 4))) (⟨4, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_1_5 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨1, by decide⟩ : Generator 4)) * P p) (⟨5, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨1, by decide⟩ : Generator 4))) (⟨5, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    ring

private lemma cols_row_2_0 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨2, by decide⟩ : Generator 4)) * P p) (⟨0, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨2, by decide⟩ : Generator 4))) (⟨0, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    intro he
    exact False.elim (by revert he; decide)
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    intro he
    exact False.elim (by revert he; decide)

private lemma cols_row_2_1 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨2, by decide⟩ : Generator 4)) * P p) (⟨1, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨2, by decide⟩ : Generator 4))) (⟨1, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_2_2 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨2, by decide⟩ : Generator 4)) * P p) (⟨2, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨2, by decide⟩ : Generator 4))) (⟨2, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_2_3 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨2, by decide⟩ : Generator 4)) * P p) (⟨3, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨2, by decide⟩ : Generator 4))) (⟨3, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

private lemma cols_row_2_4 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨2, by decide⟩ : Generator 4)) * P p) (⟨4, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨2, by decide⟩ : Generator 4))) (⟨4, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    ring
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
    ring

private lemma cols_row_2_5 :
    ∀ s : Fin 2,
      (D p (generatorMatrix p (⟨2, by decide⟩ : Generator 4)) * P p) (⟨5, by decide⟩ : Fin 6) s =
      (P p * act p (foldGen (⟨2, by decide⟩ : Generator 4))) (⟨5, by decide⟩ : Fin 6) s := by
  intro s
  fin_cases s
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]
  · norm_num [foldGen,aa,ab,A,B,Matrix.mul_apply,Fin.sum_univ_succ,entry,
      generatorMatrix,basisEntry,pairs,P,spec_q,spec_t,s20,s11,s21,pow_two,
      sub_mul,mul_sub,← mul_assoc,qu,uq]

lemma cols (i : Generator 4) :
    D p (generatorMatrix p i) * P p = P p * act p (foldGen i) := by
  apply Matrix.ext
  intro r s
  fin_cases i
  · fin_cases r
    · exact cols_row_0_0 p s
    · exact cols_row_0_1 p s
    · exact cols_row_0_2 p s
    · exact cols_row_0_3 p s
    · exact cols_row_0_4 p s
    · exact cols_row_0_5 p s
  · fin_cases r
    · exact cols_row_1_0 p s
    · exact cols_row_1_1 p s
    · exact cols_row_1_2 p s
    · exact cols_row_1_3 p s
    · exact cols_row_1_4 p s
    · exact cols_row_1_5 p s
  · fin_cases r
    · exact cols_row_2_0 p s
    · exact cols_row_2_1 p s
    · exact cols_row_2_2 p s
    · exact cols_row_2_3 p s
    · exact cols_row_2_4 p s
    · exact cols_row_2_5 p s

variable (ρ : BraidGroup 4 →* (Matrices 4 p)ˣ)
  (h : ∀ i : Generator 4, (ρ (gen i)).val = generatorMatrix p i)

private def rep (g : BraidGroup 4) := D p (ρ g).val
lemma rmul (x y : BraidGroup 4) : rep p ρ (x*y) = rep p ρ x * rep p ρ y := by
  simp [rep]
lemma rone : rep p ρ 1 = 1 := by simp [rep]

include h
lemma intertwine (g : BraidGroup 4) :
    rep p ρ g * P p = P p * act p (fold g) := by
  have hp (i : Generator 4) : rep p ρ (gen i) * P p = P p * act p (fold (gen i)) := by
    rw [rep, h, fold_gen, cols]
  have hn (i : Generator 4) : rep p ρ (gen i)⁻¹ * P p = P p * act p (fold (gen i)⁻¹) := by
    have e := congrArg (fun X => rep p ρ (gen i)⁻¹ * X * act p (fold (gen i)⁻¹)) (hp i)
    simp only [← Matrix.mul_assoc, ← rmul, inv_mul_cancel, rone, Matrix.one_mul] at e
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← amul,← map_mul,mul_inv_cancel,map_one,
      aone,Matrix.mul_one] at e
    exact e.symm
  apply OMA.R_mo_429329_R2.letters
    (P := fun x => rep p ρ x * P p = P p * act p (fold x)) _ _ _ g
  · simp [rone,aone]
  · intro i x hx
    rw [rmul,map_mul,amul,Matrix.mul_assoc,hx,← Matrix.mul_assoc,hp,Matrix.mul_assoc]
  · intro i x hx
    rw [rmul,map_mul,amul,Matrix.mul_assoc,hx,← Matrix.mul_assoc,hn,Matrix.mul_assoc]

theorem kernel_fold (hp : p.Prime) (g : BraidGroup 4) (hg : ρ g = 1) : fold g = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have e := intertwine p ρ h g
  rw [rep,hg,Units.val_one,map_one,Matrix.one_mul] at e
  have f := congrArg (fun X => L p * X) e
  change L p * P p = L p * (P p * act p (fold g)) at f
  rw [← Matrix.mul_assoc,LP,Matrix.one_mul] at f
  apply beta_injective p
  rw [map_one]
  exact Units.ext f.symm
omit h


namespace Kernel
private abbrev G := BraidGroup 4
private def x : G := gen (n := 4) 0
private def y : G := gen (n := 4) 1
private def z : G := gen (n := 4) 2
private def U := z * x⁻¹
private def W := y * U * y⁻¹
private def V := U⁻¹ * W
private def K : Subgroup G := Subgroup.closure {U,V}

lemma relxy : x * y * x = y * x * y := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinRelators 4)
    (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0)
    (y := FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)
    ⟨0, 1, Or.inr ⟨rfl, rfl⟩⟩
  simp only [map_mul] at e
  exact e

lemma relyz : y * z * y = z * y * z := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinRelators 4)
    (x := FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 1)
    (y := FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 2)
    ⟨1, 2, Or.inr ⟨rfl, rfl⟩⟩
  simp only [map_mul] at e
  exact e

lemma relxz : x * z = z * x := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := artinRelators 4)
    (x := FreeGroup.of 0 * FreeGroup.of 2)
    (y := FreeGroup.of 2 * FreeGroup.of 0)
    ⟨0, 2, Or.inl ⟨by decide, rfl⟩⟩
  simp only [map_mul] at e
  exact e

private def secGen : Generator 3 → G := ![x,y]
lemma secRel : ∀ w ∈ artinRelators 3, FreeGroup.lift secGen w = 1 := by
  rintro w ⟨i,j,⟨h,rfl⟩ | ⟨h,rfl⟩⟩
  · fin_cases i <;> fin_cases j <;> exact False.elim (by revert h; decide)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    fin_cases i <;> fin_cases j <;> first | exact relxy | exact False.elim (by revert h; decide)

private def sec : BraidGroup 3 →* G := PresentedGroup.toGroup secRel
lemma sx : sec a = x := PresentedGroup.toGroup.of secRel
lemma sy : sec b = y := PresentedGroup.toGroup.of secRel

lemma xU : x * U * x⁻¹ = U := by
  unfold U
  rw [←mul_assoc,relxz]
  group
lemma xW : x * W * x⁻¹ = V := by
  have e : W * (x*y*x) = U * (x*W*x⁻¹) * (x*y*x) := by
    calc
      W * (x*y*x) = y*z*y := by rw [relxy]; unfold W U; group
      _ = z*y*z := relyz
      _ = _ := by unfold W U; group
  exact (eq_inv_mul_iff_mul_eq.mpr (mul_right_cancel e).symm)

lemma yV : y * V * y⁻¹ = V := by
  calc
    y * V * y⁻¹ = (y*x*y) * U * (y*x*y)⁻¹ := by rw [←xW]; unfold W; group
    _ = x * (y * (x * U * x⁻¹) * y⁻¹) * x⁻¹ := by rw [←relxy]; group
    _ = V := by rw [xU]; exact xW

lemma xV : x * V * x⁻¹ = U⁻¹ * V := by
  calc
    _ = (x * U * x⁻¹)⁻¹ * (x * W * x⁻¹) := by unfold V; group
    _ = _ := by rw [xU,xW]

lemma yU : y * U * y⁻¹ = U * V := by rw [V,mul_inv_cancel_left]; rfl

lemma hu : U ∈ K := Subgroup.subset_closure (by simp)
lemma hv : V ∈ K := Subgroup.subset_closure (by simp)

lemma closed (g : G) (e : g * U * g⁻¹ ∈ K) (f : g * V * g⁻¹ ∈ K) :
    ∀ r ∈ K, g * r * g⁻¹ ∈ K := by
  intro r hr
  change r ∈ K.comap (MulAut.conj g).toMonoidHom
  refine ((Subgroup.closure_le _).mpr ?_ : K ≤ K.comap (MulAut.conj g).toMonoidHom) hr
  intro t ht
  rcases Set.mem_insert_iff.mp ht with h | h
  · subst t; exact e
  · have : t = V := h
    subst t; exact f

lemma xiU : x⁻¹ * U * (x⁻¹)⁻¹ = U := by
  calc
    _ = x⁻¹ * (x * U * x⁻¹) * (x⁻¹)⁻¹ := by rw [xU]
    _ = U := by group
lemma xiV : x⁻¹ * V * (x⁻¹)⁻¹ = U * V := by
  calc
    _ = W := by rw [←xW]; group
    _ = U * V := by rw [V,mul_inv_cancel_left]
lemma yiV : y⁻¹ * V * (y⁻¹)⁻¹ = V := by
  calc
    _ = y⁻¹ * (y * V * y⁻¹) * (y⁻¹)⁻¹ := by rw [yV]
    _ = V := by group
lemma yiU : y⁻¹ * U * (y⁻¹)⁻¹ = U * V⁻¹ := by
  have e : y⁻¹ * (U * V) * (y⁻¹)⁻¹ = U := by rw [←yU]; group
  calc
    _ = y⁻¹ * (U * V) * (y⁻¹)⁻¹ * (y⁻¹ * V * (y⁻¹)⁻¹)⁻¹ := by group
    _ = _ := by rw [e,yiV]

private def J : G →* G := sec.comp fold
lemma jx : J x = x := by rw [J, MonoidHom.comp_apply,x,fold_gen]; exact sx
lemma jy : J y = y := by rw [J, MonoidHom.comp_apply,y,fold_gen]; exact sy
lemma jz : J z = x := by rw [J, MonoidHom.comp_apply,z,fold_gen]; exact sx

private def allowed (g : G) : Prop :=
  g * (J g)⁻¹ ∈ K ∧ ∀ r ∈ K, J g * r * (J g)⁻¹ ∈ K
lemma pos (i : Generator 4) : allowed (gen i) := by
  fin_cases i
  · change allowed x
    rw [allowed,jx,mul_inv_cancel]
    exact ⟨K.one_mem,closed x (by rw [xU]; exact hu) (by rw [xV]; exact K.mul_mem (K.inv_mem hu) hv)⟩
  · change allowed y
    rw [allowed,jy,mul_inv_cancel]
    exact ⟨K.one_mem,closed y (by rw [yU]; exact K.mul_mem hu hv) (by rw [yV]; exact hv)⟩
  · change allowed z
    rw [allowed,jz]
    exact ⟨hu,closed x (by rw [xU]; exact hu) (by rw [xV]; exact K.mul_mem (K.inv_mem hu) hv)⟩

lemma neg (i : Generator 4) : allowed ((gen i)⁻¹) := by
  have ex := closed x⁻¹ (by rw [xiU]; exact hu) (by rw [xiV]; exact K.mul_mem hu hv)
  fin_cases i
  · change allowed x⁻¹
    rw [allowed,map_inv,jx,mul_inv_cancel]
    exact ⟨K.one_mem,ex⟩
  · change allowed y⁻¹
    rw [allowed,map_inv,jy,mul_inv_cancel]
    exact ⟨K.one_mem,closed y⁻¹ (by rw [yiU]; exact K.mul_mem hu (K.inv_mem hv))
      (by rw [yiV]; exact hv)⟩
  · change allowed z⁻¹
    rw [allowed,map_inv,jz]
    refine ⟨?_,ex⟩
    have e : z⁻¹ * (x⁻¹)⁻¹ = U⁻¹ := by
      rw [U,inv_inv,mul_inv_rev,inv_inv]
      exact ((show Commute x z from relxz).inv_right).eq.symm
    rw [e]
    exact K.inv_mem hu

lemma reduceStep (g : G) (e : allowed g) (r : G) (f : r * (J r)⁻¹ ∈ K) :
    g * r * (J (g * r))⁻¹ ∈ K := by
  have s := K.mul_mem e.1 (e.2 _ f)
  have h : g * (J g)⁻¹ * (J g * (r * (J r)⁻¹) * (J g)⁻¹) =
      g * r * (J (g * r))⁻¹ := by rw [map_mul]; group
  rwa [h] at s

lemma reduce (g : G) : g * (J g)⁻¹ ∈ K := by
  apply OMA.R_mo_429329_R2.letters (P := fun z => z * (J z)⁻¹ ∈ K) _ _ _ g
  · simp
  · intro i; exact reduceStep _ (pos i)
  · intro i; exact reduceStep _ (neg i)

theorem ker_eq : fold.ker = K := by
  apply le_antisymm
  · intro g hg
    have f : fold g = 1 := hg
    simpa [J,f] using reduce g
  · have fu : fold U = 1 := by simp [U,x,z,fold_gen,foldGen]
    have fv : fold V = 1 := by simp [V,W,fu]
    exact (Subgroup.closure_le _).mpr (by
      intro g hg
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · exact fu
      · exact fv)

end Kernel


namespace Kernel
private abbrev Fr := FreeGroup Bool
private def r : Fr := FreeGroup.of false
private def s : Fr := FreeGroup.of true
private def emb : Fr →* G := FreeGroup.lift (fun d => if d then V else U)
lemma er : emb r = U := by rw [emb,r,FreeGroup.lift_apply_of]; rfl
lemma es : emb s = V := by rw [emb,s,FreeGroup.lift_apply_of]; rfl
lemma sub_range : K ≤ emb.range := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl
  · exact ⟨r,er⟩
  · exact ⟨s,es⟩

private def sub (u v : Fr) : Fr →* Fr := FreeGroup.lift (fun d => if d then v else u)
@[simp] lemma sr (u v : Fr) : sub u v r = u := by rw [sub,r,FreeGroup.lift_apply_of]; rfl
@[simp] lemma ss (u v : Fr) : sub u v s = v := by rw [sub,s,FreeGroup.lift_apply_of]; rfl

private def al := sub r (r⁻¹*s)
private def ai := sub r (r*s)
private def ga := sub (r*s) s
private def gi := sub (r*s⁻¹) s

lemma test (f g : Fr →* Fr) (u : f r = g r) (v : f s = g s) : f = g :=
  FreeGroup.ext_hom f g (by intro i; cases i; exact u; exact v)
lemma alai : al.comp ai = MonoidHom.id Fr := by apply test <;> simp [al,ai]
lemma aial : ai.comp al = MonoidHom.id Fr := by apply test <;> simp [al,ai]
lemma gagi : ga.comp gi = MonoidHom.id Fr := by apply test <;> simp [ga,gi]
lemma giga : gi.comp ga = MonoidHom.id Fr := by apply test <;> simp [ga,gi]

private def ax : Equiv.Perm Fr where
  toFun := al
  invFun := ai
  left_inv g := DFunLike.congr_fun aial g
  right_inv g := DFunLike.congr_fun alai g
private def ay : Equiv.Perm Fr where
  toFun := ga
  invFun := gi
  left_inv g := DFunLike.congr_fun giga g
  right_inv g := DFunLike.congr_fun gagi g
private def az := Equiv.mulLeft r * ax

lemma ag : al.comp (ga.comp al) = ga.comp (al.comp ga) := by
  apply test <;> simp [al,ga]; group
lemma axy : ax * ay * ax = ay * ax * ay := by
  apply Equiv.Perm.ext; intro t
  exact DFunLike.congr_fun ag t
lemma axz : ax * az = az * ax := by
  apply Equiv.Perm.ext; intro t
  change al (r * al t) = r * al (al t)
  rw [map_mul, show al r = r by simp [al]]
lemma ayz : ay * az * ay = az * ay * az := by
  apply Equiv.Perm.ext; intro t
  change ga (r * al (ga t)) = r * al (ga (r * al t))
  have e : al (ga (al t)) = ga (al (ga t)) := DFunLike.congr_fun ag t
  rw [map_mul, map_mul ga, map_mul al, e, show ga r = r*s by simp [ga],
    show al (r*s) = s by simp [al],mul_assoc]
private def gens : Generator 4 → Equiv.Perm Fr := ![ax,ay,az]
lemma actRel : ∀ w ∈ artinRelators 4, FreeGroup.lift gens w = 1 := by
  rintro w ⟨i,j,⟨h,rfl⟩ | ⟨h,rfl⟩⟩
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    fin_cases i <;> fin_cases j <;> first | exact axz | exact False.elim (by revert h; decide)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    fin_cases i <;> fin_cases j <;> first | exact axy | exact ayz | exact False.elim (by revert h; decide)

private def action : G →* Equiv.Perm Fr := PresentedGroup.toGroup actRel
lemma actx : action x = ax := PresentedGroup.toGroup.of actRel
lemma acty : action y = ay := PresentedGroup.toGroup.of actRel
lemma actz : action z = az := PresentedGroup.toGroup.of actRel
lemma actU : action U = Equiv.mulLeft r := by rw [U,map_mul,map_inv,actz,actx,az,mul_inv_cancel_right]

lemma actV : action V = Equiv.mulLeft s := by
  rw [V,W,map_mul,map_inv,map_mul,map_mul,map_inv,actU,acty]
  apply Equiv.Perm.ext; intro t
  change r⁻¹ * ga (r * gi t) = s * t
  have eg : ga (gi t) = t := DFunLike.congr_fun gagi t
  rw [map_mul,eg,show ga r = r*s by simp [ga]]
  group

private def left : Fr →* Equiv.Perm Fr where
  toFun := Equiv.mulLeft
  map_one' := by apply Equiv.Perm.ext; intro t; exact one_mul t
  map_mul' g h := by apply Equiv.Perm.ext; intro t; exact mul_assoc g h t

theorem emb_injective : Function.Injective emb := by
  have e : action.comp emb = left := by
    apply FreeGroup.ext_hom; intro i
    cases i
    · change action (emb r) = Equiv.mulLeft r
      rw [er,actU]
    · change action (emb s) = Equiv.mulLeft s
      rw [es,actV]
  intro g h hgh
  have a : action.comp emb g = action.comp emb h := congrArg action hgh
  rw [e] at a
  have b : g * 1 = h * 1 := DFunLike.congr_fun a 1
  simpa using b

end Kernel

open Kernel

theorem range_eq_ker : emb.range = fold.ker := by
  rw [ker_eq]
  refine le_antisymm ?_ sub_range
  rintro _ ⟨w,rfl⟩
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact K.one_mem
  | of i =>
    cases i
    · change emb r ∈ K
      rw [er]; exact hu
    · change emb s ∈ K
      rw [es]; exact hv
  | inv_of i ih => rw [map_inv]; exact K.inv_mem ih
  | mul g f ih jh => rw [map_mul]; exact K.mul_mem ih jh

include h in
theorem four_iff (hp : p.Prime) :
    Function.Injective ρ ↔ Function.Injective (ρ.comp emb) := by
  refine ⟨fun hi => hi.comp emb_injective, ?_⟩
  intro free
  apply OMA.R_mo_429329_R2.inject_of_kernel
  intro g hg
  have hr : g ∈ emb.range := by rw [range_eq_ker]; exact kernel_fold p ρ h hp g hg
  obtain ⟨w,rfl⟩ := hr
  have e : w = 1 := free (by rw [map_one]; exact hg)
  rw [e,map_one]

/-- The remaining obligation, in two explicit matrices. -/
private def pair : Fr →* (Matrices 4 p)ˣ :=
  let S := ρ z * (ρ x)⁻¹
  let T := S⁻¹ * ρ y * S * (ρ y)⁻¹
  FreeGroup.lift (fun d => if d then T else S)

lemma eval_pair : ρ.comp emb = pair p ρ := by
  apply FreeGroup.ext_hom
  intro i
  cases i
  · change ρ (emb r) = _
    rw [er,U,map_mul,map_inv,pair,FreeGroup.lift_apply_of]; rfl
  · change ρ (emb s) = _
    rw [es,V,W,U,pair,FreeGroup.lift_apply_of]
    simp only [map_mul,map_inv]
    simp only [if_true,mul_assoc]

include h in
theorem four_pair_iff (hp : p.Prime) :
    Function.Injective ρ ↔ Function.Injective (pair p ρ) := by
  rw [← eval_pair]
  exact four_iff p ρ h hp

end
end OMA.Four

-- The signed-word formulation below is the four-strand instance of R2.H2.
-- The shortest-word argument is adapted from Qwert-ly's R2.large.
namespace OMA.Four.Interface
open OMA.S_mo_429329
open OMA.R_mo_429329_R2
noncomputable section
private def H2Four (p : ℕ) : Prop :=
    ∀ f : Generator 4 → (Matrices 4 p)ˣ, (∀ i, (f i).val = generatorMatrix p i) →
    let eval := fun u : List (Generator 4 × Bool) =>
      (u.map (fun x => if x.2 then f x.1 else (f x.1)⁻¹)).prod
    ∀ w : List (Generator 4 × Bool), w ≠ [] →
      (∀ i j : ℕ, i < j → j < 4 →
        w.foldr (fun x (s : (ℕ × ℕ) × ℤ) =>
          let a := x.1.val
          let τ := Equiv.swap a (a+1)
          ((τ s.1.1, τ s.1.2),
            if min s.1.1 s.1.2 = a ∧ max s.1.1 s.1.2 = a+1 then
              if x.2 then s.2+1 else s.2-1 else s.2)) ((i,j),0) = ((i,j),0)) →
      (∀ u v z : List (Generator 4 × Bool), w = u ++ v ++ z → v ≠ [] → v.length < w.length → eval v ≠ 1) →
      eval w = 1 →
      (w.map (fun x =>
        let g := PresentedGroup.of (rels := artinRelators 4) x.1
        if x.2 then g else g⁻¹)).prod = 1


private abbrev token := Generator 4 × Bool
private def valLetter (l : token) : BraidGroup 4 :=
  if l.2 then gen l.1 else (gen l.1)⁻¹
private def word (w : List (token)) : BraidGroup 4 := (w.map valLetter).prod

variable (p : ℕ)
private def FreeTest : Prop :=
  ∀ ρ : BraidGroup 4 →* (Matrices 4 p)ˣ,
    (∀ i : Generator 4, (ρ (gen i)).val = generatorMatrix p i) →
    Function.Injective (pair p ρ)

private def failure (ρ : BraidGroup 4 →* (Matrices 4 p)ˣ) (w : List token) : Prop :=
  ρ (word w) = 1 ∧ word w ≠ 1

lemma ev_eq (ρ : BraidGroup 4 →* (Matrices 4 p)ˣ) (w : List token) :
    (w.map (fun x => if x.2 then ρ (gen x.1) else (ρ (gen x.1))⁻¹)).prod = ρ (word w) := by
  induction w with
  | nil => simp [word]
  | cons l w ih =>
    simp only [word] at ih ⊢
    simp only [List.map_cons,List.prod_cons,ih,map_mul,valLetter,apply_ite ρ,map_inv]

lemma from_words (hp : p.Prime) (h2 : H2Four p) : FreeTest p := by
  intro ρ h
  apply (four_pair_iff p ρ h hp).mp
  classical
  let : Fact p.Prime := ⟨hp⟩
  apply inject_of_kernel ρ
  intro g hg
  by_contra hne
  obtain ⟨u,hu⟩ := Cross.words g
  change word u = g at hu
  subst g
  have ex : ∃ k, ∃ w : List token, w.length = k ∧ failure p ρ w :=
    ⟨_,u,rfl,hg,hne⟩
  obtain ⟨w,hw,hf⟩ := Nat.find_spec ex
  have hm (v) (hv : failure p ρ v) : w.length ≤ v.length := by
    rw [hw]
    exact Nat.find_min' ex ⟨v,rfl,hv⟩
  apply hf.2
  apply h2 (fun i => ρ (gen i)) h w
  · rintro rfl
    exact hf.2 rfl
  · exact Cross.pure ρ h w hf.1
  · intro a b c heq hb hl
    exact fun hx => Cross.minimal ρ w hf hm _ _ _ heq hb hl ((ev_eq p ρ b).symm.trans hx)
  · exact (ev_eq p ρ w).trans hf.1

lemma to_words (h1 : H1) (hp : p.Prime) (ht : FreeTest p) : H2Four p := by
  intro f hf eval w _ _ _ he
  obtain ⟨ρ,hρ⟩ := build (n := 4) h1 (by decide) hp
  have e : f = fun i => ρ (gen i) := funext (fun i => Units.ext ((hf i).trans (hρ i).symm))
  subst f
  apply (four_pair_iff p ρ hρ hp).mpr (ht ρ hρ)
  rw [map_one]
  exact (ev_eq p ρ w).symm.trans he

theorem h2_iff_free (h1 : H1) (hp : p.Prime) : H2Four p ↔ FreeTest p :=
  ⟨from_words p hp, to_words p h1 hp⟩

end
end OMA.Four.Interface

/- The rest discharges H1 from the previous transfer.
   This is a research file. No instance of the four-strand freeness test is assumed here.
   The H1 proof below was copied from mo-429329.R2.H1.lean. Its final declaration
   has been renamed so it cannot be mistaken for a platform solution to H2. -/

-- Credit: @Qwert-ly (R2 and the transfer only)
/-!
# MathOverflow 429329, R2.H1
The transfer uses only the representation property and the presentation of the braid group.
The single-file checker needs the construction in this file.

Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
This step targets the R2 reduction in PR #403952.
Changes here: inline the R1.H1 proposition and proof under private names, then
transport that result to R2.H1. All matrix calculations below are prior work.
-/

-- Original R1 reduction and R1.H1 construction (PR #178043).
-- Credit: @IvanWest33
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/178043
-- Inlined version: @scsa007316's shorter R1.H1, merged in PR #222844.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b7529f4b74264887931fba424a1ada3b8e9300c/proofs/mo-429329.R1.H1.lean
/-!
# Well-definedness of the Lawrence-Krammer-Bigelow representation modulo every prime p

We construct the explicit two-sided inverse `generatorMatrixInv p g` of `generatorMatrix p g`
over `Laurent p = AddMonoidAlgebra (ZMod p) (ℤ × ℤ)`, verify both the distant commutation
relations (`i + 2 ≤ j`) and the adjacent Artin braid relations (`i + 1 = j`) on basis vectors,
and lift to a group homomorphism `BraidGroup n →* (Matrices n p)ˣ` via `PresentedGroup.toGroup`.

-/

namespace OMA.MO429329LKB

open OMA.S_mo_429329
open scoped Matrix
noncomputable section

private abbrev qL (p : ℕ) : Laurent p := AddMonoidAlgebra.single (1, 0) 1
private abbrev qiL (p : ℕ) : Laurent p := AddMonoidAlgebra.single (-1, 0) 1
private abbrev tL (p : ℕ) : Laurent p := AddMonoidAlgebra.single (0, 1) 1
private abbrev tiL (p : ℕ) : Laurent p := AddMonoidAlgebra.single (0, -1) 1

private lemma qL_mul_qiL (p : ℕ) : qL p * qiL p = 1 := by
  simp [qL, qiL, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  rfl

private lemma qiL_mul_qL (p : ℕ) : qiL p * qL p = 1 := by
  rw [mul_comm, qL_mul_qiL]

private lemma tL_mul_tiL (p : ℕ) : tL p * tiL p = 1 := by
  simp [tL, tiL, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  rfl

private lemma tiL_mul_tL (p : ℕ) : tiL p * tL p = 1 := by
  rw [mul_comm, tL_mul_tiL]

/-- Basis vector `e_{a, b}` in `PairIndex n → Laurent p`. -/
private def eVec {n : ℕ} (p a b : ℕ) : PairIndex n → Laurent p :=
  basisEntry p a b

private lemma eVec_eq_single {n : ℕ} (p : ℕ) (s : PairIndex n) :
    eVec (n := n) p s.val.1.val s.val.2.val = fun r => if r = s then 1 else 0 := by
  funext r
  unfold eVec basisEntry
  by_cases hrs : r = s
  · subst hrs; simp
  · have hne : ¬ (r.val.1.val = s.val.1.val ∧ r.val.2.val = s.val.2.val) := by
      rintro ⟨h1, h2⟩
      apply hrs
      apply Subtype.ext
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    simp [hrs, hne]

private lemma mulVec_eVec {n : ℕ} (p : ℕ) (M : Matrices n p) (s : PairIndex n) :
    M *ᵥ eVec p s.val.1.val s.val.2.val = fun r => M r s := by
  rw [eVec_eq_single]
  funext r
  simp [Matrix.mulVec, dotProduct]

private lemma mulVec_eVec_nat {n : ℕ} (p : ℕ) (M : Matrices n p) {a b : ℕ}
    (hab : a < b) (hb : b < n) :
    M *ᵥ eVec p a b = fun r => M r ⟨(⟨a, hab.trans hb⟩, ⟨b, hb⟩), hab⟩ :=
  mulVec_eVec p M ⟨(⟨a, hab.trans hb⟩, ⟨b, hb⟩), hab⟩

private lemma matrix_eq_of_mulVec_eVec {n : ℕ} {p : ℕ} {A B : Matrices n p}
    (h : ∀ s : PairIndex n, A *ᵥ eVec p s.val.1.val s.val.2.val = B *ᵥ eVec p s.val.1.val s.val.2.val) :
    A = B := by
  funext r s
  have hs := congr_fun (h s) r
  simpa [mulVec_eVec] using hs

private lemma one_mulVec_eVec {n : ℕ} (p : ℕ) {a b : ℕ} (_hab : a < b) (_hb : b < n) :
    (1 : Matrices n p) *ᵥ eVec p a b = eVec p a b := by
  rw [Matrix.one_mulVec]

/-- Explicit inverse of `generatorMatrix p g`. -/
private def generatorMatrixInv {n : ℕ} (p : ℕ) (g : Generator n) : Matrices n p :=
  fun r s =>
    let i := g.val
    let j := s.val.1.val
    let k := s.val.2.val
    let qi : Laurent p := qiL p
    let ti : Laurent p := tiL p
    let e := fun a b => basisEntry p a b r
    if i + 1 = j then
      e i k
    else if i = j ∧ i + 1 = k then
      -(ti * qi ^ 2) * e j k
    else if i = j then
      qi * e (j + 1) k + (1 - qi) * e j k + (qi - qi ^ 2) * ti * e i (i + 1)
    else if i + 1 = k then
      e j i
    else if i = k then
      qi * e j (k + 1) + (1 - qi) * e j k - (qi - qi ^ 2) * e i (i + 1)
    else
      e j k

-- Action of `generatorMatrix p g` on basis vectors `eVec p j k` (with `j < k < n`).
private lemma gen_eVec_c1 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k := by omega) (hk : k < n := by omega) (h1 : g.val + 1 = j := by omega) :
    generatorMatrix p g *ᵥ eVec p j k =
      qL p • eVec p g.val k + (qL p ^ 2 - qL p) • eVec p g.val j + (1 - qL p) • eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  simp [generatorMatrix, eVec, qL]

private lemma gen_eVec_c2 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k := by omega) (hk : k < n := by omega) (h1 : g.val = j := by omega) (h2 : g.val + 1 = k := by omega) :
    generatorMatrix p g *ᵥ eVec p j k = -(tL p * qL p ^ 2) • eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1; subst h2
  simp [generatorMatrix, eVec, qL, tL]

private lemma gen_eVec_c3 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k := by omega) (hk : k < n := by omega) (h1 : g.val = j := by omega) (h2 : g.val + 1 ≠ k := by omega) :
    generatorMatrix p g *ᵥ eVec p j k = eVec p (j + 1) k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  simp [generatorMatrix, eVec, h2]

private lemma gen_eVec_c4 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k := by omega) (hk : k < n := by omega) (h1 : g.val + 1 = k := by omega) (h2 : g.val ≠ j := by omega) :
    generatorMatrix p g *ᵥ eVec p j k =
      qL p • eVec p j g.val + (1 - qL p) • eVec p j k - ((qL p ^ 2 - qL p) * tL p) • eVec p g.val k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  have hne : g.val + 1 ≠ j := by omega
  simp [generatorMatrix, eVec, qL, tL, hne, h2, mul_assoc]

private lemma gen_eVec_c5 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k := by omega) (hk : k < n := by omega) (h1 : g.val = k := by omega) :
    generatorMatrix p g *ᵥ eVec p j k = eVec p j (k + 1) := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  have hne1 : g.val + 1 ≠ j := by omega
  have hne2 : g.val ≠ j := by omega
  simp [generatorMatrix, eVec, hne1, hne2]

private lemma gen_eVec_c6 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k := by omega) (hk : k < n := by omega)
    (h1 : g.val + 1 ≠ j := by omega) (h2 : g.val ≠ j := by omega) (h3 : g.val + 1 ≠ k := by omega) (h4 : g.val ≠ k := by omega) :
    generatorMatrix p g *ᵥ eVec p j k = eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  simp [generatorMatrix, eVec, h1, h2, h3, h4]

-- Action of `generatorMatrixInv p g` on basis vectors `eVec p j k`.
private lemma inv_eVec_c1 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val + 1 = j) :
    generatorMatrixInv p g *ᵥ eVec p j k = eVec p g.val k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  simp [generatorMatrixInv, eVec]

private lemma inv_eVec_c2 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val = j) (h2 : g.val + 1 = k) :
    generatorMatrixInv p g *ᵥ eVec p j k = -(tiL p * qiL p ^ 2) • eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1; subst h2
  simp [generatorMatrixInv, eVec, qiL, tiL]

private lemma inv_eVec_c3 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val = j) (h2 : g.val + 1 ≠ k) :
    generatorMatrixInv p g *ᵥ eVec p j k =
      qiL p • eVec p (j + 1) k + (1 - qiL p) • eVec p j k +
        ((qiL p - qiL p ^ 2) * tiL p) • eVec p g.val (g.val + 1) := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  simp [generatorMatrixInv, eVec, qiL, tiL, h2, mul_assoc]

private lemma inv_eVec_c4 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val + 1 = k) (h2 : g.val ≠ j) :
    generatorMatrixInv p g *ᵥ eVec p j k = eVec p j g.val := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  have hne : g.val + 1 ≠ j := by omega
  simp [generatorMatrixInv, eVec, hne, h2]

private lemma inv_eVec_c5 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val = k) :
    generatorMatrixInv p g *ᵥ eVec p j k =
      qiL p • eVec p j (k + 1) + (1 - qiL p) • eVec p j k -
        (qiL p - qiL p ^ 2) • eVec p g.val (g.val + 1) := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  have hne1 : g.val + 1 ≠ j := by omega
  have hne2 : g.val ≠ j := by omega
  simp [generatorMatrixInv, eVec, qiL, hne1, hne2]

private lemma inv_eVec_c6 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n)
    (h1 : g.val + 1 ≠ j) (h2 : g.val ≠ j) (h3 : g.val + 1 ≠ k) (h4 : g.val ≠ k) :
    generatorMatrixInv p g *ᵥ eVec p j k = eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  simp [generatorMatrixInv, eVec, h1, h2, h3, h4]

private lemma laurent_cancel_1 (p : ℕ) : -(tL p * qL p ^ 2) * -(tiL p * qiL p ^ 2) = 1 := by
  have hq := qL_mul_qiL p
  have ht := tL_mul_tiL p
  calc
    -(tL p * qL p ^ 2) * -(tiL p * qiL p ^ 2)
      = (tL p * tiL p) * (qL p * qiL p) ^ 2 := by ring
    _ = 1 := by rw [ht, hq]; ring

private lemma gen_mul_inv {n : ℕ} (p : ℕ) (g : Generator n) :
    generatorMatrix p g * generatorMatrixInv p g = 1 := by
  apply matrix_eq_of_mulVec_eVec
  intro s
  have hjk : s.val.1.val < s.val.2.val := s.property
  have hk : s.val.2.val < n := s.val.2.isLt
  have hg : g.val + 1 < n := by have := g.isLt; omega
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  set i := g.val
  set j := s.val.1.val
  set k := s.val.2.val
  have hq := qL_mul_qiL p
  have ht := tL_mul_tiL p
  by_cases h1 : i + 1 = j
  · rw [inv_eVec_c1 p g hjk hk h1, gen_eVec_c3 p g (by omega) hk rfl, h1]
  · by_cases h2 : i = j ∧ i + 1 = k
    · rw [inv_eVec_c2 p g hjk hk h2.1 h2.2, Matrix.mulVec_smul,
        gen_eVec_c2 p g hjk hk h2.1 h2.2, smul_smul, mul_comm, laurent_cancel_1, one_smul]
    · by_cases h3 : i = j
      · have h3' : i + 1 ≠ k := fun h => h2 ⟨h3, h⟩
        rw [inv_eVec_c3 p g hjk hk h3 h3', Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          gen_eVec_c1 p g (by omega) hk,
          gen_eVec_c3 p g hjk hk h3 h3',
          gen_eVec_c2 p g (by omega) hg rfl rfl]
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h3]
        have hc1 : qiL p * qL p = 1 := qiL_mul_qL p
        have hc2 : qiL p * (1 - qL p) + (1 - qiL p) = 0 := by
          calc qiL p * (1 - qL p) + (1 - qiL p) = 1 - qiL p * qL p := by ring
            _ = 0 := by rw [hc1]; ring
        have hc3 : qiL p * (qL p ^ 2 - qL p) + (qiL p - qiL p ^ 2) * tiL p * -(tL p * qL p ^ 2) = 0 := by
          calc qiL p * (qL p ^ 2 - qL p) + (qiL p - qiL p ^ 2) * tiL p * -(tL p * qL p ^ 2)
              = (qiL p * qL p) * qL p - (qiL p * qL p) - (tL p * tiL p) * ((qiL p * qL p) * qL p - (qiL p * qL p) ^ 2) := by ring
            _ = 0 := by rw [hc1, ht]; ring
        calc qiL p * (qL p * eVec p i k r + (qL p ^ 2 - qL p) * eVec p i (i + 1) r +
                (1 - qL p) * eVec p (i + 1) k r) +
              (1 - qiL p) * eVec p (i + 1) k r +
              (qiL p - qiL p ^ 2) * tiL p * (-(tL p * qL p ^ 2) * eVec p i (i + 1) r)
            = (qiL p * qL p) * eVec p i k r +
              (qiL p * (1 - qL p) + (1 - qiL p)) * eVec p (i + 1) k r +
              (qiL p * (qL p ^ 2 - qL p) + (qiL p - qiL p ^ 2) * tiL p * -(tL p * qL p ^ 2)) *
                eVec p i (i + 1) r := by ring
          _ = eVec p i k r := by rw [hc1, hc2, hc3]; ring
      · by_cases h4 : i + 1 = k
        · rw [inv_eVec_c4 p g hjk hk h4 h3, gen_eVec_c5 p g (by omega) (by omega) rfl]
          change eVec p j (i + 1) = eVec p j k
          rw [h4]
        · by_cases h5 : i = k
          · rw [inv_eVec_c5 p g hjk hk h5, Matrix.mulVec_sub, Matrix.mulVec_add,
              Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
              gen_eVec_c4 p g (by omega) (by omega) (by omega) h3,
              gen_eVec_c5 p g hjk hk h5,
              gen_eVec_c2 p g (by omega) hg rfl rfl]
            funext r
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h5]
            have hc1 : qiL p * qL p = 1 := qiL_mul_qL p
            have hc2 : qiL p * (1 - qL p) + (1 - qiL p) = 0 := by
              calc qiL p * (1 - qL p) + (1 - qiL p) = 1 - qiL p * qL p := by ring
                _ = 0 := by rw [hc1]; ring
            have hc3 : -(qiL p * ((qL p ^ 2 - qL p) * tL p)) - (qiL p - qiL p ^ 2) * -(tL p * qL p ^ 2) = 0 := by
              calc -(qiL p * ((qL p ^ 2 - qL p) * tL p)) - (qiL p - qiL p ^ 2) * -(tL p * qL p ^ 2)
                  = tL p * (-(qiL p * qL p) * qL p + (qiL p * qL p) + (qiL p * qL p) * qL p - (qiL p * qL p) ^ 2) := by ring
                _ = 0 := by rw [hc1]; ring
            calc qiL p * (qL p * eVec p j i r + (1 - qL p) * eVec p j (i + 1) r -
                    (qL p ^ 2 - qL p) * tL p * eVec p i (i + 1) r) +
                  (1 - qiL p) * eVec p j (i + 1) r -
                  (qiL p - qiL p ^ 2) * (-(tL p * qL p ^ 2) * eVec p i (i + 1) r)
                = (qiL p * qL p) * eVec p j i r +
                  (qiL p * (1 - qL p) + (1 - qiL p)) * eVec p j (i + 1) r +
                  (-(qiL p * ((qL p ^ 2 - qL p) * tL p)) - (qiL p - qiL p ^ 2) * -(tL p * qL p ^ 2)) *
                    eVec p i (i + 1) r := by ring
              _ = eVec p j i r := by rw [hc1, hc2, hc3]; ring
          · rw [inv_eVec_c6 p g hjk hk h1 h3 h4 h5, gen_eVec_c6 p g hjk hk h1 h3 h4 h5]

private lemma inv_mul_gen {n : ℕ} (p : ℕ) (g : Generator n) :
    generatorMatrixInv p g * generatorMatrix p g = 1 := by
  apply matrix_eq_of_mulVec_eVec
  intro s
  have hjk : s.val.1.val < s.val.2.val := s.property
  have hk : s.val.2.val < n := s.val.2.isLt
  have hg : g.val + 1 < n := by have := g.isLt; omega
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  set i := g.val
  set j := s.val.1.val
  set k := s.val.2.val
  have hq := qL_mul_qiL p
  have ht := tL_mul_tiL p
  by_cases h1 : i + 1 = j
  · rw [gen_eVec_c1 p g hjk hk h1, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      inv_eVec_c3 p g (by omega) hk rfl (by omega),
      inv_eVec_c2 p g (by omega) (by omega) rfl h1,
      inv_eVec_c1 p g hjk hk h1]
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h1]
    have hc2 : qL p * (1 - qiL p) + (1 - qL p) = 0 := by
      calc qL p * (1 - qiL p) + (1 - qL p) = 1 - qL p * qiL p := by ring
        _ = 0 := by rw [hq]; ring
    have hc3 : qL p * ((qiL p - qiL p ^ 2) * tiL p) + (qL p ^ 2 - qL p) * -(tiL p * qiL p ^ 2) = 0 := by
      calc qL p * ((qiL p - qiL p ^ 2) * tiL p) + (qL p ^ 2 - qL p) * -(tiL p * qiL p ^ 2)
          = tiL p * ((qL p * qiL p) - (qL p * qiL p) * qiL p - (qL p * qiL p) ^ 2 + (qL p * qiL p) * qiL p) := by ring
        _ = 0 := by rw [hq]; ring
    calc qL p * (qiL p * eVec p (i + 1) k r + (1 - qiL p) * eVec p i k r +
            (qiL p - qiL p ^ 2) * tiL p * eVec p i (i + 1) r) +
          (qL p ^ 2 - qL p) * (-(tiL p * qiL p ^ 2) * eVec p i (i + 1) r) +
          (1 - qL p) * eVec p i k r
        = (qL p * qiL p) * eVec p (i + 1) k r +
          (qL p * (1 - qiL p) + (1 - qL p)) * eVec p i k r +
          (qL p * ((qiL p - qiL p ^ 2) * tiL p) + (qL p ^ 2 - qL p) * -(tiL p * qiL p ^ 2)) *
            eVec p i (i + 1) r := by ring
      _ = eVec p (i + 1) k r := by rw [hq, hc2, hc3]; ring
  · by_cases h2 : i = j ∧ i + 1 = k
    · rw [gen_eVec_c2 p g hjk hk h2.1 h2.2, Matrix.mulVec_smul,
        inv_eVec_c2 p g hjk hk h2.1 h2.2, smul_smul, laurent_cancel_1, one_smul]
    · by_cases h3 : i = j
      · have h3' : i + 1 ≠ k := fun h => h2 ⟨h3, h⟩
        rw [gen_eVec_c3 p g hjk hk h3 h3', inv_eVec_c1 p g (by omega) hk (by omega)]
        change eVec p i k = eVec p j k
        rw [h3]
      · by_cases h4 : i + 1 = k
        · rw [gen_eVec_c4 p g hjk hk h4 h3, Matrix.mulVec_sub, Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
            inv_eVec_c5 p g (by omega) (by omega) rfl,
            inv_eVec_c4 p g hjk hk h4 h3,
            inv_eVec_c2 p g (by omega) hk rfl h4]
          funext r
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h4]
          have hc2 : qL p * (1 - qiL p) + (1 - qL p) = 0 := by
            calc qL p * (1 - qiL p) + (1 - qL p) = 1 - qL p * qiL p := by ring
              _ = 0 := by rw [hq]; ring
          have hc3 : -(qL p * (qiL p - qiL p ^ 2)) - (qL p ^ 2 - qL p) * tL p * -(tiL p * qiL p ^ 2) = 0 := by
            calc -(qL p * (qiL p - qiL p ^ 2)) - (qL p ^ 2 - qL p) * tL p * -(tiL p * qiL p ^ 2)
                = -(qL p * qiL p) + (qL p * qiL p) * qiL p + (tL p * tiL p) * ((qL p * qiL p) ^ 2 - (qL p * qiL p) * qiL p) := by ring
              _ = 0 := by rw [hq, ht]; ring
          calc qL p * (qiL p * eVec p j (i + 1) r + (1 - qiL p) * eVec p j i r -
                  (qiL p - qiL p ^ 2) * eVec p i (i + 1) r) +
                (1 - qL p) * eVec p j i r -
                (qL p ^ 2 - qL p) * tL p * (-(tiL p * qiL p ^ 2) * eVec p i (i + 1) r)
              = (qL p * qiL p) * eVec p j (i + 1) r +
                (qL p * (1 - qiL p) + (1 - qL p)) * eVec p j i r +
                (-(qL p * (qiL p - qiL p ^ 2)) - (qL p ^ 2 - qL p) * tL p * -(tiL p * qiL p ^ 2)) *
                  eVec p i (i + 1) r := by ring
            _ = eVec p j (i + 1) r := by rw [hq, hc2, hc3]; ring
        · by_cases h5 : i = k
          · rw [gen_eVec_c5 p g hjk hk h5, inv_eVec_c4 p g (by omega) (by omega) (by omega) h3]
            change eVec p j i = eVec p j k
            rw [h5]
          · rw [gen_eVec_c6 p g hjk hk h1 h3 h4 h5, inv_eVec_c6 p g hjk hk h1 h3 h4 h5]

private lemma gen_comm_far {n : ℕ} (p : ℕ) (a b : Generator n) (hab : a.val + 2 ≤ b.val) :
    generatorMatrix p a * generatorMatrix p b = generatorMatrix p b * generatorMatrix p a := by
  apply matrix_eq_of_mulVec_eVec
  intro s
  have hjk : s.val.1.val < s.val.2.val := s.property
  have hk : s.val.2.val < n := s.val.2.isLt
  have ha : a.val + 1 < n := by have := a.isLt; omega
  have hb : b.val + 1 < n := by have := b.isLt; omega
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set i := a.val
  set l := b.val
  set j := s.val.1.val
  set k := s.val.2.val
  by_cases ha1 : i + 1 = j
  · by_cases hb4 : l + 1 = k
    · conv_lhs =>
        rw [gen_eVec_c4 p b hjk hk hb4]
        simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [gen_eVec_c1 p a (by omega) (by omega) ha1,
          gen_eVec_c1 p a hjk hk ha1,
          gen_eVec_c6 p a (by omega) hk]
      conv_rhs =>
        rw [gen_eVec_c1 p a hjk hk ha1]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [gen_eVec_c4 p b (by omega) hk hb4,
          gen_eVec_c6 p b,
          gen_eVec_c4 p b hjk hk hb4]
      funext r
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · by_cases hb5 : l = k
      · rw [gen_eVec_c5 p b hjk hk hb5,
          gen_eVec_c1 p a (by omega) (by omega) ha1,
          gen_eVec_c1 p a hjk hk ha1,
          Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          gen_eVec_c5 p b (by omega) hk hb5,
          gen_eVec_c6 p b,
          gen_eVec_c5 p b hjk hk hb5]
      · rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) hb4 hb5,
          gen_eVec_c1 p a hjk hk ha1,
          Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          gen_eVec_c6 p b (by omega) hk (by omega) (by omega) hb4 hb5,
          gen_eVec_c6 p b,
          gen_eVec_c6 p b hjk hk (by omega) (by omega) hb4 hb5]
  · by_cases ha2 : i = j ∧ i + 1 = k
    · rw [gen_eVec_c6 p b hjk hk,
        gen_eVec_c2 p a hjk hk ha2.1 ha2.2, Matrix.mulVec_smul,
        gen_eVec_c6 p b hjk hk]
    · by_cases ha3 : i = j
      · have ha3' : i + 1 ≠ k := fun h => ha2 ⟨ha3, h⟩
        by_cases hb4 : l + 1 = k
        · conv_lhs =>
            rw [gen_eVec_c4 p b hjk hk hb4]
            simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
            rw [gen_eVec_c3 p a (by omega) (by omega) ha3,
              gen_eVec_c3 p a hjk hk ha3 ha3',
              gen_eVec_c6 p a (by omega) hk]
          conv_rhs =>
            rw [gen_eVec_c3 p a hjk hk ha3 ha3',
              gen_eVec_c4 p b (by omega) hk hb4]
        · by_cases hb5 : l = k
          · rw [gen_eVec_c5 p b hjk hk hb5,
              gen_eVec_c3 p a (by omega) (by omega) ha3,
              gen_eVec_c3 p a hjk hk ha3 ha3',
              gen_eVec_c5 p b (by omega) hk hb5]
          · rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) hb4 hb5,
              gen_eVec_c3 p a hjk hk ha3 ha3',
              gen_eVec_c6 p b (by omega) hk (by omega) (by omega) hb4 hb5]
      · by_cases ha4 : i + 1 = k
        · rw [gen_eVec_c6 p b hjk hk,
            gen_eVec_c4 p a hjk hk ha4 ha3,
            Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
            gen_eVec_c6 p b,
            gen_eVec_c6 p b hjk hk,
            gen_eVec_c6 p b (by omega) hk]
        · by_cases ha5 : i = k
          · rw [gen_eVec_c6 p b hjk hk,
              gen_eVec_c5 p a hjk hk ha5,
              gen_eVec_c6 p b]
          · rw [gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5]
            by_cases hb1 : l + 1 = j
            · rw [gen_eVec_c1 p b hjk hk hb1,
                Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
                gen_eVec_c6 p a (by omega) hk,
                gen_eVec_c6 p a,
                gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5]
            · by_cases hb2 : l = j ∧ l + 1 = k
              · rw [gen_eVec_c2 p b hjk hk hb2.1 hb2.2, Matrix.mulVec_smul,
                  gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5]
              · by_cases hb3 : l = j
                · have hb3' : l + 1 ≠ k := fun h => hb2 ⟨hb3, h⟩
                  rw [gen_eVec_c3 p b hjk hk hb3 hb3',
                    gen_eVec_c6 p a (by omega) hk]
                · by_cases hb4 : l + 1 = k
                  · rw [gen_eVec_c4 p b hjk hk hb4 hb3,
                      Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
                      gen_eVec_c6 p a (by omega) (by omega) ha1 ha3,
                      gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5,
                      gen_eVec_c6 p a (by omega) hk]
                  · by_cases hb5 : l = k
                    · rw [gen_eVec_c5 p b hjk hk hb5,
                        gen_eVec_c6 p a (by omega) (by omega) ha1 ha3]
                    · rw [gen_eVec_c6 p b hjk hk hb1 hb3 hb4 hb5,
                        gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5]

private lemma gen_braid_adj {n : ℕ} (p : ℕ) (a b : Generator n) (hab : a.val + 1 = b.val) :
    generatorMatrix p a * generatorMatrix p b * generatorMatrix p a =
      generatorMatrix p b * generatorMatrix p a * generatorMatrix p b := by
  apply matrix_eq_of_mulVec_eVec
  intro s
  have hjk : s.val.1.val < s.val.2.val := s.property
  have hk : s.val.2.val < n := s.val.2.isLt
  have hb : b.val + 1 < n := by have := b.isLt; omega
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set i := a.val
  set j := s.val.1.val
  set k := s.val.2.val
  -- Split into the 10 cases relative to {i, i+1, i+2}
  by_cases hj0 : j = i
  · by_cases hk1 : k = i + 1
    · -- Case (i, i+1)
      conv_lhs =>
        rw [gen_eVec_c2 p a hjk hk hj0.symm hk1.symm, Matrix.mulVec_smul, Matrix.mulVec_smul,
          gen_eVec_c5 p b hjk hk,
          gen_eVec_c3 p a (by omega) (by omega) hj0.symm (by omega)]
      conv_rhs =>
        rw [gen_eVec_c5 p b hjk hk,
          gen_eVec_c3 p a (by omega) (by omega) hj0.symm (by omega),
          gen_eVec_c2 p b]
    · by_cases hk2 : k = i + 2
      · -- Case (i, i+2)
        conv_lhs =>
          rw [gen_eVec_c3 p a hjk hk hj0.symm (by omega),
            gen_eVec_c2 p b (by omega) hk, Matrix.mulVec_smul,
            gen_eVec_c1 p a (by omega) hk]
        conv_rhs =>
          rw [gen_eVec_c4 p b hjk hk]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c2 p a (by omega) (by omega) hj0.symm (by omega),
            gen_eVec_c3 p a hjk hk hj0.symm (by omega),
            gen_eVec_c1 p a (by omega) hk]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c5 p b (j := j) (k := b.val) (by omega) (by omega) rfl,
            gen_eVec_c2 p b (j := j + 1) (k := k) (by omega) hk (by omega) (by omega),
            gen_eVec_c4 p b (j := a.val) (k := k) (by omega) hk (by omega) (by omega),
            gen_eVec_c5 p b (j := a.val) (k := b.val) (by omega) (by omega) rfl,
            gen_eVec_c2 p b (j := b.val) (k := k) (by omega) hk rfl (by omega)]
        funext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj0, hk2, ← hab, i]
        ring
      · -- Case (i, k) with k > i + 2
        conv_lhs =>
          rw [gen_eVec_c3 p a hjk hk hj0.symm (by omega),
            gen_eVec_c3 p b (by omega) hk,
            gen_eVec_c6 p a (by omega) hk]
        conv_rhs =>
          rw [gen_eVec_c6 p b hjk hk,
            gen_eVec_c3 p a hjk hk hj0.symm (by omega),
            gen_eVec_c3 p b (by omega) hk]
  · by_cases hj1 : j = i + 1
    · by_cases hk2 : k = i + 2
      · -- Case (i+1, i+2)
        conv_lhs =>
          rw [gen_eVec_c1 p a hjk hk hj1.symm]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c4 p b (by omega) hk,
            gen_eVec_c5 p b,
            gen_eVec_c2 p b hjk hk]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c2 p a (j := a.val) (k := b.val) (by omega) (by omega) rfl (by omega),
            gen_eVec_c3 p a (j := a.val) (k := k) (by omega) hk rfl (by omega),
            gen_eVec_c1 p a (j := b.val) (k := k) (by omega) hk (by omega),
            gen_eVec_c3 p a (j := a.val) (k := j + 1) (by omega) (by omega) rfl (by omega),
            gen_eVec_c1 p a (j := j) (k := k) hjk hk hj1.symm]
        conv_rhs =>
          rw [gen_eVec_c2 p b hjk hk]
          simp only [Matrix.mulVec_smul]
          rw [gen_eVec_c1 p a hjk hk hj1.symm]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c4 p b (by omega) hk,
            gen_eVec_c5 p b,
            gen_eVec_c2 p b hjk hk]
        funext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj1, hk2, ← hab, i]
        ring
      · -- Case (i+1, k) with k > i + 2
        conv_lhs =>
          rw [gen_eVec_c1 p a hjk hk hj1.symm]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c6 p b (by omega) hk,
            gen_eVec_c5 p b,
            gen_eVec_c3 p b hjk hk]
          rw [gen_eVec_c3 p a (by omega) hk rfl,
            gen_eVec_c3 p a (by omega) (by omega) rfl,
            gen_eVec_c6 p a (by omega) hk]
        conv_rhs =>
          rw [gen_eVec_c3 p b hjk hk,
            gen_eVec_c6 p a (by omega) hk,
            gen_eVec_c1 p b (by omega) hk]
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj1, ← hab, i]
    · by_cases hj2 : j = i + 2
      · -- Case (i+2, k) with k > i + 2
        conv_lhs =>
          rw [gen_eVec_c6 p a hjk hk,
            gen_eVec_c1 p b hjk hk]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c1 p a (by omega) hk,
            gen_eVec_c1 p a,
            gen_eVec_c6 p a hjk hk]
        conv_rhs =>
          rw [gen_eVec_c1 p b hjk hk]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c1 p a (by omega) hk,
            gen_eVec_c1 p a,
            gen_eVec_c6 p a hjk hk]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c6 p b (by omega) hk,
            gen_eVec_c5 p b,
            gen_eVec_c3 p b (by omega) hk,
            gen_eVec_c4 p b,
            gen_eVec_c2 p b,
            gen_eVec_c1 p b hjk hk]
        funext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj2, ← hab, i]
        ring
      · -- Now j ∉ {i, i+1, i+2}. Split on k ∈ {i, i+1, i+2} vs outside.
        by_cases hk0 : k = i
        · -- Case (j, i) with j < i
          conv_lhs =>
            rw [gen_eVec_c5 p a hjk hk hk0.symm,
              gen_eVec_c5 p b,
              gen_eVec_c6 p a]
          conv_rhs =>
            rw [gen_eVec_c6 p b hjk hk,
              gen_eVec_c5 p a hjk hk hk0.symm,
              gen_eVec_c5 p b]
        · by_cases hk1 : k = i + 1
          · -- Case (j, i+1) with j < i
            conv_lhs =>
              rw [gen_eVec_c4 p a hjk hk hk1.symm (Ne.symm hj0)]
              simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
              rw [gen_eVec_c6 p b,
                gen_eVec_c5 p b hjk hk,
                gen_eVec_c5 p b (by omega) hk]
              rw [gen_eVec_c5 p a (by omega) (by omega) rfl,
                gen_eVec_c6 p a,
                gen_eVec_c3 p a (by omega) (by omega) rfl]
            conv_rhs =>
              rw [gen_eVec_c5 p b hjk hk,
                gen_eVec_c6 p a,
                gen_eVec_c4 p b]
            funext r
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk1, ← hab, i]
          · by_cases hk2 : k = i + 2
            · -- Case (j, i+2) with j < i
              conv_lhs =>
                rw [gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c4 p b hjk hk]
                simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
                rw [gen_eVec_c4 p a (by omega) (by omega) (by omega) (Ne.symm hj0),
                  gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c1 p a (by omega) hk]
              conv_rhs =>
                rw [gen_eVec_c4 p b hjk hk]
                simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
                rw [gen_eVec_c4 p a (by omega) (by omega) (by omega) (Ne.symm hj0),
                  gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c1 p a (by omega) hk]
                simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
                rw [gen_eVec_c6 p b,
                  gen_eVec_c5 p b,
                  gen_eVec_c5 p b,
                  gen_eVec_c4 p b hjk hk,
                  gen_eVec_c4 p b (by omega) hk,
                  gen_eVec_c2 p b (by omega) hk]
              funext r
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk2, ← hab, i]
              ring
            · -- Case disjoint from {i, i+1, i+2}
              conv_lhs =>
                rw [gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c6 p b hjk hk,
                  gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0)]
              conv_rhs =>
                rw [gen_eVec_c6 p b hjk hk,
                  gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c6 p b hjk hk]

private def genUnit {n : ℕ} (p : ℕ) (g : Generator n) : (Matrices n p)ˣ :=
  { val := generatorMatrix p g
    inv := generatorMatrixInv p g
    val_inv := gen_mul_inv p g
    inv_val := inv_mul_gen p g }

private def lkbHom (n p : ℕ) : BraidGroup n →* (Matrices n p)ˣ :=
  PresentedGroup.toGroup (f := genUnit p) <| by
    intro w hw
    rcases hw with ⟨i, j, ⟨hij, rfl⟩ | ⟨hij, rfl⟩⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext
      simpa [genUnit] using gen_comm_far p i j hij
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext
      simpa [genUnit] using gen_braid_adj p i j hij

end

end OMA.MO429329LKB

namespace OMA.MO429329Bridge
open OMA.S_mo_429329

-- Verbatim body of R1.H1 (PR #178043), since a second reduction import is forbidden.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09625feb0da7a97a962b06b5e1a387fe612154e/reductions/mo-429329.R1.lean
private def WellDefined : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime →
    ∃ ρ : BraidGroup n →* (Matrices n p)ˣ,
      ∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i

private theorem wellDefined : WellDefined := by
  intro n p _ _
  refine ⟨OMA.MO429329LKB.lkbHom n p, fun i => ?_⟩
  simp [OMA.MO429329LKB.lkbHom, OMA.MO429329LKB.genUnit, PresentedGroup.toGroup.of]

-- End of the reused construction. Only this implication is needed across reductions.
private theorem transfer (h1 : WellDefined) : OMA.R_mo_429329_R2.H1 := by
  intro n p hn hp
  obtain ⟨ρ, hρ⟩ := h1 n p (by omega) hp
  let A : FreeGroup (Generator n) →* Matrices n p :=
    (Units.coeHom _).comp (ρ.comp (PresentedGroup.mk (artinRelators n)))
  have gen (i : Generator n) : A (FreeGroup.of i) = generatorMatrix p i := hρ i
  have relation {x y : FreeGroup (Generator n)} (h : x * y⁻¹ ∈ artinRelators n) :
      A x = A y :=
    congrArg (fun b : BraidGroup n => (ρ b).val)
      (PresentedGroup.mk_eq_mk_of_mul_inv_mem h)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [← hρ i]
    exact Matrix.isUnits_det_units _
  · intro i j hij
    simpa only [map_mul, gen] using relation
      (x := FreeGroup.of i * FreeGroup.of j)
      (y := FreeGroup.of j * FreeGroup.of i) ⟨i, j, Or.inl ⟨hij, rfl⟩⟩
  · intro i j hij
    simpa only [map_mul, gen] using relation
      (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i)
      (y := FreeGroup.of j * FreeGroup.of i * FreeGroup.of j) ⟨i, j, Or.inr ⟨hij, rfl⟩⟩

end OMA.MO429329Bridge

theorem OMA.Four.known_H1 : OMA.R_mo_429329_R2.H1 :=
  OMA.MO429329Bridge.transfer OMA.MO429329Bridge.wellDefined

namespace OMA.Four
open Interface
theorem H2Four_iff_FreeTest (p : ℕ) (hp : p.Prime) : H2Four p ↔ FreeTest p :=
  h2_iff_free p known_H1 hp

open OMA.S_mo_429329
theorem four_exists (p : ℕ) (hp : p.Prime) :
    ∃ ρ : BraidGroup 4 →* (Matrices 4 p)ˣ,
      (∀ i : Generator 4, (ρ (gen i)).val = generatorMatrix p i) ∧
      (Function.Injective ρ ↔ Function.Injective (pair p ρ)) := by
  obtain ⟨ρ,hρ⟩ := OMA.R_mo_429329_R2.build (n := 4) known_H1 (by decide) hp
  exact ⟨ρ,hρ,four_pair_iff p ρ hρ hp⟩
end OMA.Four



/-!
For the four-strand instance of MO 429329.
The only representation-specific input here is the kernel containment in
FourStrands. The last theorem gives the signed-word interface of Qwert-ly's R2.
No injectivity of a braid representation is assumed.
-/
namespace OMA.Four.HalfTwist
open OMA.S_mo_429329
open OMA.Four.Kernel
open OMA.Four.Interface
noncomputable section

/-- Positive half twists. All three standard generators are conjugate. -/
private def orbit : Set G := Set.range (fun g : G => g * x * g⁻¹)

lemma bx : x ∈ orbit := ⟨1, by simp⟩
lemma byx : (x*y)*x*(x*y)⁻¹ = y := by
  rw [relxy]; group
lemma bzy : (y*z)*y*(y*z)⁻¹ = z := by
  rw [relyz]; group
lemma byy : y ∈ orbit := ⟨x*y, byx⟩
lemma bzz : z ∈ orbit := by
  refine ⟨y*z*(x*y),?_⟩
  calc
    _ = (y*z) * ((x*y)*x*(x*y)⁻¹) * (y*z)⁻¹ := by group
    _ = z := by rw [byx,bzy]

/-- A reduced word commuting with a generator must start with that
generator or its inverse, unless the word is empty. -/
lemma first_letter (g : Fr) (i j d : Bool) (l : List (Bool × Bool))
    (he : g.toWord = (j,d)::l) (hc : g * FreeGroup.of i = FreeGroup.of i * g) :
    i = j := by
  by_contra hn
  have hr : FreeGroup.IsReduced ((i,true)::(j,d)::l) := by
    refine FreeGroup.isReduced_cons_cons.mpr ⟨fun e => (hn e).elim, ?_⟩
    rw [← he]
    exact FreeGroup.isReduced_toWord
  have hs := FreeGroup.toWord_mul_sublist g (FreeGroup.of i)
  rw [hc,FreeGroup.toWord_mul,FreeGroup.toWord_of,he,List.singleton_append,hr.reduce_eq] at hs
  have heq := hs.eq_of_length (by simp)
  exact hn (congrArg Prod.fst (List.cons.inj heq).1)

lemma trivial (g : Fr) (h : g*r = r*g) (k : g*s = s*g) : g = 1 := by
  cases e : g.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp e
  | cons a l =>
    obtain ⟨j,d⟩ := a
    have h0 := first_letter g false j d l e h
    have h1 := first_letter g true j d l e k
    exact False.elim (Bool.false_ne_true (h0.trans h1.symm))

lemma free_trivial (g : G) (hg : fold g = 1)
    (hu : Commute g U) (hv : Commute g V) : g = 1 := by
  have hm : g ∈ emb.range := by rw [range_eq_ker]; exact hg
  obtain ⟨w,rfl⟩ := hm
  have eu : w*r = r*w := emb_injective (by rw [map_mul,map_mul,er]; exact hu)
  have ev : w*s = s*w := emb_injective (by rw [map_mul,map_mul,es]; exact hv)
  rw [trivial w eu ev, map_one]

lemma generators (g : G) (hg : fold g = 1)
    (hx : Commute g x) (hy : Commute g y) (hz : Commute g z) : g = 1 := by
  have hu : Commute g U := hz.mul_right hx.inv_right
  have hw : Commute g W := (hy.mul_right hu).mul_right hy.inv_right
  exact free_trivial g hg hu (hu.inv_right.mul_right hw)

section
variable {T : Type} [Group T] (f : G →* T)

/-- Test only conjugations of the first twist by elements of the free kernel. -/
private def separates : Prop :=
  ∀ w : Fr, f (emb w * x * (emb w)⁻¹) = f x → emb w * x * (emb w)⁻¹ = x

lemma central_kernel (hf : ∀ g, f g = 1 → fold g = 1)
    (h : separates f) (g : G) (hg : f g = 1) :
    ∀ t ∈ orbit, Commute g t := by
  rintro _ ⟨d,rfl⟩
  have e : f (d⁻¹*g*d) = 1 := by simp [hg]
  have hr : d⁻¹*g*d ∈ emb.range := by rw [range_eq_ker]; exact hf _ e
  obtain ⟨w,hw⟩ := hr
  have eq := h w (by rw [hw,map_mul,map_mul,map_inv,e]; simp)
  rw [hw] at eq
  change g * (d * x * d⁻¹) = (d * x * d⁻¹) * g
  calc
    _ = d * (d⁻¹*g*d*x*(d⁻¹*g*d)⁻¹) * d⁻¹ * g := by group
    _ = _ := by rw [eq]

theorem inj_iff (hf : ∀ g, f g = 1 → fold g = 1) :
    Function.Injective f ↔ separates f := by
  refine ⟨fun hinj _ he => hinj he, fun h => ?_⟩
  apply OMA.R_mo_429329_R2.inject_of_kernel
  intro g hg
  have hc := central_kernel f hf h g hg
  exact generators g (hf _ hg) (hc x bx) (hc y byy) (hc z bzz)

theorem orbit_iff (hf : ∀ g, f g = 1 → fold g = 1) :
    Function.Injective f ↔ Set.InjOn f orbit := by
  refine ⟨fun h => h.injOn, fun h => (inj_iff f hf).mpr ?_⟩
  intro w hw
  exact h ⟨emb w,rfl⟩ bx hw

/-- One iterated commutator. At every step the outside letter is U or V
in the original FreeGroup basis of FourStrands. -/
private def nested : ℕ → G → Prop
  | 0, g => fold g = 1
  | n+1, g => ∃ a b : G, (a = U ∨ a = V) ∧ nested n b ∧ g = a*b*a⁻¹*b⁻¹

private def nestedTest (n : ℕ) : Prop :=
  ∀ g : G, nested n g → ∀ d ∈ ({1,x*y,y*z*(x*y)} : Set G),
    let c := d⁻¹ * g * d
    f (c*x*c⁻¹) = f x → c*x*c⁻¹ = x

lemma outside_fold (a : G) (ha : a = U ∨ a = V) : fold a = 1 := by
  change a ∈ fold.ker
  rw [← range_eq_ker]
  rcases ha with rfl | rfl
  · exact ⟨r, er⟩
  · exact ⟨s, es⟩

lemma nested_fold (n : ℕ) (g : G) (hn : nested n g) : fold g = 1 := by
  induction n generalizing g with
  | zero => exact hn
  | succ n ih =>
    obtain ⟨a,b,ha,hb,rfl⟩ := hn
    simp [outside_fold a ha,ih b hb]

lemma raise_depth (g : G) (hf : fold g = 1) (hk : f g = 1) (hg : g ≠ 1) (n : ℕ) :
    ∃ b, nested n b ∧ f b = 1 ∧ b ≠ 1 := by
  induction n with
  | zero => exact ⟨g,hf,hk,hg⟩
  | succ n ih =>
    obtain ⟨b,hb,hk',hne⟩ := ih
    have ha : ∃ a, (a = U ∨ a = V) ∧ ¬ Commute b a := by
      by_contra! h
      exact hne (free_trivial b (nested_fold _ _ hb)
        (h U (Or.inl rfl)) (h V (Or.inr rfl)))
    obtain ⟨a,ha,hc⟩ := ha
    refine ⟨a*b*a⁻¹*b⁻¹, ⟨a,b,ha,hb,rfl⟩, by simp [hk'], ?_⟩
    intro he
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at he
    exact hc he.symm

lemma zyx : (y*z*(x*y))*x*(y*z*(x*y))⁻¹ = z := by
  calc
    _ = (y*z) * ((x*y)*x*(x*y)⁻¹) * (y*z)⁻¹ := by group
    _ = z := by rw [byx,bzy]

theorem nested_iff (hf : ∀ g, f g = 1 → fold g = 1) (n : ℕ) :
    Function.Injective f ↔ nestedTest f n := by
  refine ⟨fun h _ _ _ _ he => h he, fun h => ?_⟩
  apply OMA.R_mo_429329_R2.inject_of_kernel
  intro g hg
  by_contra he
  obtain ⟨b,hb,hk,hne⟩ := raise_depth f g (hf _ hg) hg he n
  have aux (d : G) (hd : d ∈ ({1,x*y,y*z*(x*y)} : Set G)) :
      Commute b (d*x*d⁻¹) := by
    have hh := h b hb d hd (by simp [hk])
    change b * (d * x * d⁻¹) = (d * x * d⁻¹) * b
    calc
      _ = d * (d⁻¹*b*d*x*(d⁻¹*b*d)⁻¹) * d⁻¹ * b := by group
      _ = _ := by rw [hh]
  have hx := aux 1 (by simp)
  have hy := aux (x*y) (by simp)
  have hz := aux (y*z*(x*y)) (by simp)
  rw [byx] at hy
  rw [zyx] at hz
  exact hne (generators b (hf _ hk) (by simpa using hx) hy hz)

end

variable (p : ℕ) (ρ : G →* (Matrices 4 p)ˣ)
  (h : ∀ i : Generator 4, (ρ (gen i)).val = generatorMatrix p i)

include h in
theorem faithful_iff (hp : p.Prime) :
    Function.Injective ρ ↔ Set.InjOn ρ orbit :=
  orbit_iff ρ (kernel_fold p ρ h hp)

include h in
theorem faithful_iff_one (hp : p.Prime) :
    Function.Injective ρ ↔ separates ρ :=
  inj_iff ρ (kernel_fold p ρ h hp)

private def HalfTest : Prop :=
  ∀ f : G →* (Matrices 4 p)ˣ,
    (∀ i : Generator 4, (f (gen i)).val = generatorMatrix p i) → separates f

theorem H2Four_iff_half (hp : p.Prime) : H2Four p ↔ HalfTest p := by
  rw [H2Four_iff_FreeTest p hp]
  constructor
  · intro h f e
    exact (faithful_iff_one p f e hp).mp ((four_pair_iff p f e hp).mpr (h f e))
  · intro h f e
    exact (four_pair_iff p f e hp).mp ((faithful_iff_one p f e hp).mpr (h f e))

private def NestedTest (n : ℕ) : Prop :=
  ∀ f : G →* (Matrices 4 p)ˣ,
    (∀ i : Generator 4, (f (gen i)).val = generatorMatrix p i) → nestedTest f n

theorem H2Four_iff_nested (hp : p.Prime) (n : ℕ) : H2Four p ↔ NestedTest p n := by
  rw [H2Four_iff_half p hp]
  constructor
  · intro a f e
    exact (nested_iff f (kernel_fold p f e hp) n).mp ((faithful_iff_one p f e hp).mpr (a f e))
  · intro a f e
    exact (faithful_iff_one p f e hp).mp ((nested_iff f (kernel_fold p f e hp) n).mpr (a f e))


open scoped Matrix
namespace Line
private def reindex : Matrices 4 p →+* N p :=
  (Matrix.reindexRingEquiv (Laurent p) pairs.symm).toRingHom
private def eig : Laurent p := -AddMonoidAlgebra.single (2,1) 1
lemma nz1 [Fact p.Prime] : eig p - 1 ≠ 0 := by
  intro e
  have k := congrArg (fun z : Laurent p => z.coeff (0,0)) e
  simp [eig,AddMonoidAlgebra.one_def,Finsupp.single_apply] at k
  exact k rfl
lemma nz2 [Fact p.Prime] : eig p + q p ≠ 0 := by
  intro e
  have k := congrArg (fun z : Laurent p => z.coeff (1,0)) e
  simp [eig,q,m] at k

private def AM : N p := !![
    eig p,0,0,q p ^ 2 - q p,q p ^ 2 - q p,0;
    0,0,0,q p,0,0;
    0,0,0,0,q p,0;
    0,1,0,1-q p,0,0;
    0,0,1,0,1-q p,0;
    0,0,0,0,0,1]
lemma mat : reindex p (generatorMatrix p (0 : Generator 4)) = AM p := by
  have e : eig p = -(AddMonoidAlgebra.single (0,1) (1:ZMod p) * (q p)^2) := by
    rw [q,pow_two,mm,m,AddMonoidAlgebra.single_mul_single,one_mul]
    rfl
  apply Matrix.ext
  intro i j
  change generatorMatrix p (0 : Generator 4) (pairs i) (pairs j) = AM p i j
  fin_cases i <;> fin_cases j <;>
    simp [pairs,generatorMatrix,basisEntry,AM,e,q,m]

lemma pair_zero [Fact p.Prime] (a b : Laurent p)
    (ha : a * eig p = q p * b) (hb : b * eig p = a + (1-q p)*b) :
    a = 0 ∧ b = 0 := by
  have h' : b * ((eig p - 1) * (eig p + q p)) = 0 := by
    linear_combination ha + (eig p) * hb
  have hz := (mul_eq_zero.mp h').resolve_right (mul_ne_zero (nz1 p) (nz2 p))
  rw [hz,zero_mul,mul_zero,add_zero] at hb
  exact ⟨hb.symm,hz⟩

private def preserves (T : N p) : Prop := ∀ i : Fin 6, i ≠ 0 → T i 0 = 0
theorem comm_preserves [Fact p.Prime] (T : N p) (hT : T * AM p = AM p * T) :
    preserves p T := by
  have e (i : Fin 6) := congrArg (fun z : N p => z i 0) hT
  have h1 := e 1
  have h2 := e 2
  have h3 := e 3
  have h4 := e 4
  have h5 := e 5
  simp [AM,Matrix.mul_apply,Fin.sum_univ_succ] at h1 h2 h3 h4 h5
  have k := pair_zero p _ _ h1 h3
  have j := pair_zero p _ _ h2 h4
  have h6 : T 5 0 * (eig p - 1) = 0 := by rw [mul_sub,h5,mul_one,sub_self]
  have h7 := (mul_eq_zero.mp h6).resolve_right (nz1 p)
  intro i hi
  fin_cases i <;> first | exact False.elim (hi rfl) | exact k.1 | exact k.2 | exact j.1 | exact j.2 | exact h7

include h in
theorem collision (hp : p.Prime) (g : G) (he : ρ (g*x*g⁻¹) = ρ x) :
    preserves p (reindex p (ρ g).val) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at he
  have hm := congrArg (fun z => reindex p z.val) he
  change reindex p ((ρ g).val * (ρ (gen 0)).val) =
    reindex p ((ρ (gen 0)).val * (ρ g).val) at hm
  rw [h,map_mul,map_mul,mat] at hm
  exact comm_preserves p _ hm

private def LineTest : Prop :=
  ∀ f : G →* (Matrices 4 p)ˣ,
    (∀ i : Generator 4, (f (gen i)).val = generatorMatrix p i) →
    ∀ w : Fr, preserves p (reindex p (f (emb w)).val) →
      emb w * x * (emb w)⁻¹ = x

theorem of_lines (hp : p.Prime) (ht : LineTest p) : H2Four p := by
  apply (H2Four_iff_half p hp).mpr
  intro f hf w he
  exact ht f hf w (collision p f hf hp _ he)
end Line

end
end OMA.Four.HalfTwist

namespace OMA.R_mo_429329_R2_H2_R1

private lemma halfTest_of_H1 (h : H1) (p : ℕ) (hp : p.Prime) :
    OMA.Four.HalfTwist.HalfTest p := by
  intro f hf w hw
  exact h p hp f hf w hw

/-- R2.H2 from the n = 4 four-strand half-twist criterion and the n >= 5 case. -/
theorem main : H1 → H2 → OMA.R_mo_429329_R2.H2 := by
  intro h1 h2 n p hn hp
  rcases (show n = 4 ∨ 5 ≤ n by omega) with rfl | h5
  · intro f hf
    exact (OMA.Four.HalfTwist.H2Four_iff_half p hp).mpr
      (halfTest_of_H1 h1 p hp) f hf
  · exact h2 n p h5 hp

end OMA.R_mo_429329_R2_H2_R1
