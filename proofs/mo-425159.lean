import OMAStatements.S_mo_425159
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Verschiebung
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

section Mo425159Proof

open CategoryTheory OMA.S_mo_425159

/-! ### Part 1: Universal existence and naturality of the algebraic de Rham differential -/

private lemma zsmul_succ_eq {M : Type} [AddCommGroup M] (n : ℕ) (x : M) :
    ((n.succ : ℕ) : ℤ) • x = (n : ℤ) • x + x := by
  rw [natCast_zsmul, natCast_zsmul, succ_nsmul]

private lemma zsmul_neg_eq {M : Type} [AddCommGroup M] (n : ℕ) (x : M) :
    Int.negSucc n • x = -(((n.succ : ℕ) : ℤ) • x) := by
  rw [negSucc_zsmul, natCast_zsmul]

private lemma iota_anticomm {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (u v : KaehlerDifferential k S) :
    ExteriorAlgebra.ι S u * ExteriorAlgebra.ι S v =
      -(ExteriorAlgebra.ι S v * ExteriorAlgebra.ι S u) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := S) (u + v)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero, add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

private def centralSub (k S : Type) [CommRing k] [CommRing S] [Algebra k S] :
    Submodule S (ExteriorAlgebra S (KaehlerDifferential k S)) where
  carrier := {w | ∀ u : KaehlerDifferential k S,
    w * ExteriorAlgebra.ι S u = ExteriorAlgebra.ι S u * w}
  add_mem' {a b} ha hb u := by rw [add_mul, mul_add, ha u, hb u]
  zero_mem' u := by rw [zero_mul, mul_zero]
  smul_mem' s {a} ha u := by rw [Algebra.smul_mul_assoc, ha u, Algebra.mul_smul_comm]

private lemma wedge_mem_central {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (u v : KaehlerDifferential k S) :
    ExteriorAlgebra.ι S u * ExteriorAlgebra.ι S v ∈ centralSub k S := by
  intro w
  rw [mul_assoc, iota_anticomm v w, mul_neg, ← mul_assoc, iota_anticomm u w, neg_mul, neg_neg,
    mul_assoc]

private structure TwistOne (k S : Type) [CommRing k] [CommRing S] [Algebra k S] where
  fst : KaehlerDifferential k S
  snd : ↥(centralSub k S)

private lemma twistOne_ext {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    {a b : TwistOne k S} (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  cases a; cases b; cases h1; congr 1; exact Subtype.ext h2

private noncomputable def mkFirstDiff (k S : Type) [CommRing k] [CommRing S] [Algebra k S] :
    { f : KaehlerDifferential k S →ₗ[k] ↥(centralSub k S) //
      (∀ s : S, f (KaehlerDifferential.D k S s) = 0) ∧
      (∀ (s : S) (v : KaehlerDifferential k S),
        (f (s • v)).1 = s • (f v).1 +
          ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) * ExteriorAlgebra.ι S v) } := by
  let addG : AddCommGroup (TwistOne k S) :=
    { add := fun a b => ⟨a.1 + b.1, a.2 + b.2⟩
      zero := ⟨0, 0⟩
      neg := fun a => ⟨-a.1, -a.2⟩
      nsmul := fun n a => ⟨n • a.1, n • a.2⟩
      zsmul := fun n a => ⟨n • a.1, n • a.2⟩
      add_assoc := fun _ _ _ => twistOne_ext (add_assoc _ _ _) (add_assoc _ _ _)
      zero_add := fun _ => twistOne_ext (zero_add _) (zero_add _)
      add_zero := fun _ => twistOne_ext (add_zero _) (add_zero _)
      neg_add_cancel := fun _ => twistOne_ext (neg_add_cancel _) (neg_add_cancel _)
      add_comm := fun _ _ => twistOne_ext (add_comm _ _) (add_comm _ _)
      nsmul_zero := fun _ => twistOne_ext (zero_nsmul _) (zero_nsmul _)
      nsmul_succ := fun _ _ => twistOne_ext (succ_nsmul _ _) (succ_nsmul _ _)
      zsmul_zero' := fun _ => twistOne_ext (zero_zsmul _) (zero_zsmul _)
      zsmul_succ' := fun n a => twistOne_ext (zsmul_succ_eq n a.1) (zsmul_succ_eq n a.2.1)
      zsmul_neg' := fun n a => twistOne_ext (zsmul_neg_eq n a.1) (zsmul_neg_eq n a.2.1) }
  let smulS : S → TwistOne k S → TwistOne k S := fun s a =>
    ⟨s • a.1, s • a.2 +
      ⟨ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) * ExteriorAlgebra.ι S a.1,
       wedge_mem_central _ _⟩⟩
  let modS : @Module S (TwistOne k S) _ addG.toAddCommMonoid :=
    { smul := smulS
      one_smul := fun a => twistOne_ext (one_smul S a.1) (by
        change (1 : S) • a.2.1 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S 1) *
          ExteriorAlgebra.ι S a.1 = a.2.1
        rw [one_smul, Derivation.map_one_eq_zero, map_zero, zero_mul, add_zero])
      mul_smul := fun x y a => twistOne_ext (mul_smul x y a.1) (by
        change (x * y) • a.2.1 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S (x * y)) *
            ExteriorAlgebra.ι S a.1 =
          x • (y • a.2.1 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S y) *
            ExteriorAlgebra.ι S a.1) +
          ExteriorAlgebra.ι S (KaehlerDifferential.D k S x) * ExteriorAlgebra.ι S (y • a.1)
        rw [mul_smul, Derivation.leibniz, map_add, map_smul, map_smul, map_smul, add_mul,
          smul_add, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
        abel)
      smul_zero := fun s => twistOne_ext (smul_zero s) (by
        change s • (0 : ExteriorAlgebra S _) +
          ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) * ExteriorAlgebra.ι S 0 = 0
        rw [smul_zero, map_zero, mul_zero, add_zero])
      smul_add := fun s a b => twistOne_ext (smul_add s a.1 b.1) (by
        change s • (a.2.1 + b.2.1) + ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) *
            ExteriorAlgebra.ι S (a.1 + b.1) =
          (s • a.2.1 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) *
            ExteriorAlgebra.ι S a.1) +
          (s • b.2.1 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) *
            ExteriorAlgebra.ι S b.1)
        rw [smul_add, map_add, mul_add]; abel)
      add_smul := fun r s a => twistOne_ext (add_smul r s a.1) (by
        change (r + s) • a.2.1 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S (r + s)) *
            ExteriorAlgebra.ι S a.1 =
          (r • a.2.1 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S r) *
            ExteriorAlgebra.ι S a.1) +
          (s • a.2.1 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) *
            ExteriorAlgebra.ι S a.1)
        rw [add_smul, map_add, map_add, add_mul]; abel)
      zero_smul := fun a => twistOne_ext (zero_smul S a.1) (by
        change (0 : S) • a.2.1 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S 0) *
          ExteriorAlgebra.ι S a.1 = 0
        rw [zero_smul, map_zero, map_zero, zero_mul, add_zero]) }
  let modK : @Module k (TwistOne k S) _ addG.toAddCommMonoid :=
    { smul := fun r a => smulS (algebraMap k S r) a
      one_smul := fun a => by
        change smulS (algebraMap k S 1) a = a; rw [map_one]; exact modS.one_smul a
      mul_smul := fun x y a => by
        change smulS (algebraMap k S (x * y)) a =
          smulS (algebraMap k S x) (smulS (algebraMap k S y) a)
        rw [map_mul]; exact modS.mul_smul _ _ a
      smul_zero := fun r => modS.smul_zero (algebraMap k S r)
      smul_add := fun r a b => modS.smul_add (algebraMap k S r) a b
      add_smul := fun r s a => by
        change smulS (algebraMap k S (r + s)) a = _
        rw [map_add]; exact modS.add_smul _ _ a
      zero_smul := fun a => by
        change smulS (algebraMap k S 0) a = _
        rw [map_zero]; exact modS.zero_smul a }
  have towerKS : @IsScalarTower k S (TwistOne k S) _ modS.toSMul modK.toSMul :=
    @IsScalarTower.mk k S (TwistOne k S) _ modS.toSMul modK.toSMul fun r s a => by
      change smulS (r • s) a = smulS (algebraMap k S r) (smulS s a)
      rw [Algebra.smul_def]
      exact modS.mul_smul (algebraMap k S r) s a
  let der : @Derivation k S (TwistOne k S) _ _ addG.toAddCommMonoid _ modS modK :=
    { toFun := fun s => ⟨KaehlerDifferential.D k S s, 0⟩
      map_add' := fun a b => twistOne_ext (map_add _ a b) (add_zero 0).symm
      map_smul' := fun r s => twistOne_ext
        (by change KaehlerDifferential.D k S (r • s) =
              algebraMap k S r • KaehlerDifferential.D k S s
            rw [Derivation.map_smul, algebraMap_smul])
        (by change (0 : ExteriorAlgebra S _) = algebraMap k S r • 0 +
              ExteriorAlgebra.ι S (KaehlerDifferential.D k S (algebraMap k S r)) * _
            rw [smul_zero, Derivation.map_algebraMap, map_zero, zero_mul, add_zero])
      map_one_eq_zero' := twistOne_ext (Derivation.map_one_eq_zero _) rfl
      leibniz' := fun a b => twistOne_ext (Derivation.leibniz _ a b) (by
        change (0 : ExteriorAlgebra S _) =
          (a • 0 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S a) *
            ExteriorAlgebra.ι S (KaehlerDifferential.D k S b)) +
          (b • 0 + ExteriorAlgebra.ι S (KaehlerDifferential.D k S b) *
            ExteriorAlgebra.ι S (KaehlerDifferential.D k S a))
        rw [smul_zero, smul_zero, zero_add, zero_add,
          iota_anticomm (KaehlerDifferential.D k S a) (KaehlerDifferential.D k S b),
          neg_add_cancel]) }
  let L : @LinearMap S S _ _ (RingHom.id S) (KaehlerDifferential k S) (TwistOne k S)
      _ addG.toAddCommMonoid _ modS :=
    @Derivation.liftKaehlerDifferential k S _ _ _ (TwistOne k S) addG modK modS towerKS der
  have hL_D : ∀ s : S, L (KaehlerDifferential.D k S s) = ⟨KaehlerDifferential.D k S s, 0⟩ :=
    fun s => @Derivation.liftKaehlerDifferential_comp_D k S _ _ _ (TwistOne k S)
      addG modK modS towerKS der s
  have hL_fst : ∀ v : KaehlerDifferential k S, (L v).1 = v := by
    have hmem : ∀ v ∈ (⊤ : Submodule S (KaehlerDifferential k S)), (L v).1 = v := by
      rw [← KaehlerDifferential.span_range_derivation k S]
      refine fun v hv => Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨s, rfl⟩; exact congrArg TwistOne.fst (hL_D s)
      · exact congrArg TwistOne.fst L.map_zero
      · intro a b _ _ ha hb
        exact (congrArg TwistOne.fst (L.map_add a b)).trans (congrArg₂ (· + ·) ha hb)
      · intro s a _ ha
        exact (congrArg TwistOne.fst (L.map_smul s a)).trans (congrArg (s • ·) ha)
    exact fun v => hmem v Submodule.mem_top
  refine ⟨{ toFun := fun v => (L v).2
            map_add' := fun u v => congrArg TwistOne.snd (L.map_add u v)
            map_smul' := fun r v => Subtype.ext (by
              have h := congrArg (fun t => t.2.1) (L.map_smul (algebraMap k S r) v)
              rw [algebraMap_smul] at h
              change ((L (r • v)).2).1 = algebraMap k S r • ((L v).2).1 +
                ExteriorAlgebra.ι S (KaehlerDifferential.D k S (algebraMap k S r)) * _ at h
              rw [Derivation.map_algebraMap, map_zero, zero_mul, add_zero,
                algebraMap_smul] at h
              exact h) },
          fun s => congrArg TwistOne.snd (hL_D s),
          fun s v => by
            have h := congrArg (fun t => t.2.1) (L.map_smul s v)
            change ((L (s • v)).2).1 = s • ((L v).2).1 +
              ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) *
                ExteriorAlgebra.ι S (L v).1 at h
            rwa [hL_fst v] at h⟩

private noncomputable def gradInv (k S : Type) [CommRing k] [CommRing S] [Algebra k S] :
    ExteriorAlgebra S (KaehlerDifferential k S) →ₐ[S]
      ExteriorAlgebra S (KaehlerDifferential k S) :=
  ExteriorAlgebra.lift S
    ⟨-ExteriorAlgebra.ι S, fun v => by
      rw [LinearMap.neg_apply, neg_mul_neg, ExteriorAlgebra.ι_sq_zero]⟩

private lemma gradInv_on_pow {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (i : ℕ) {x : ExteriorAlgebra S (KaehlerDifferential k S)}
    (hx : x ∈ ⋀[S]^i (KaehlerDifferential k S)) :
    gradInv k S x = (-1 : ℤ) ^ i • x := by
  refine Submodule.pow_induction_on_left' (LinearMap.range (ExteriorAlgebra.ι S))
    (fun s => by simp [gradInv])
    (fun a b j _ _ ha hb => by rw [map_add, ha, hb, smul_add])
    (fun m hm j a _ ha => ?_) hx
  rcases hm with ⟨v, rfl⟩
  have hgv : gradInv k S (ExteriorAlgebra.ι S v) = -ExteriorAlgebra.ι S v := by
    simp [gradInv]
  rw [map_mul, hgv, ha, neg_mul, mul_smul_comm, ← neg_zsmul, pow_succ', neg_one_mul]

private lemma gradInv_invol {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (x : ExteriorAlgebra S (KaehlerDifferential k S)) :
    gradInv k S (gradInv k S x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => simp [gradInv]
  | ι v => simp [gradInv]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

private structure DualExt (k S : Type) [CommRing k] [CommRing S] [Algebra k S] where
  fst : ExteriorAlgebra S (KaehlerDifferential k S)
  snd : ExteriorAlgebra S (KaehlerDifferential k S)

private lemma dualExt_ext {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    {a b : DualExt k S} (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private noncomputable def mkDeRhamDiff (k S : Type) [CommRing k] [CommRing S] [Algebra k S] :
    DeRhamDiff k S := by
  let E := ExteriorAlgebra S (KaehlerDifferential k S)
  let σ := gradInv k S
  obtain ⟨d₁, hd₁_D, hd₁_smul⟩ := mkFirstDiff k S
  let mulT : DualExt k S → DualExt k S → DualExt k S := fun a b =>
    ⟨a.1 * b.1, a.2 * b.1 + σ a.1 * b.2⟩
  let ringT : Ring (DualExt k S) :=
    { add := fun a b => ⟨a.1 + b.1, a.2 + b.2⟩
      zero := ⟨0, 0⟩
      neg := fun a => ⟨-a.1, -a.2⟩
      nsmul := fun n a => ⟨n • a.1, n • a.2⟩
      zsmul := fun n a => ⟨n • a.1, n • a.2⟩
      mul := mulT
      one := ⟨1, 0⟩
      add_assoc := fun _ _ _ => dualExt_ext (add_assoc _ _ _) (add_assoc _ _ _)
      zero_add := fun _ => dualExt_ext (zero_add _) (zero_add _)
      add_zero := fun _ => dualExt_ext (add_zero _) (add_zero _)
      neg_add_cancel := fun _ => dualExt_ext (neg_add_cancel _) (neg_add_cancel _)
      add_comm := fun _ _ => dualExt_ext (add_comm _ _) (add_comm _ _)
      nsmul_zero := fun _ => dualExt_ext (zero_nsmul _) (zero_nsmul _)
      nsmul_succ := fun _ _ => dualExt_ext (succ_nsmul _ _) (succ_nsmul _ _)
      zsmul_zero' := fun _ => dualExt_ext (zero_zsmul _) (zero_zsmul _)
      zsmul_succ' := fun n a => dualExt_ext (zsmul_succ_eq n a.1) (zsmul_succ_eq n a.2)
      zsmul_neg' := fun n a => dualExt_ext (zsmul_neg_eq n a.1) (zsmul_neg_eq n a.2)
      mul_assoc := fun a b c => dualExt_ext (mul_assoc _ _ _) (by
        change (a.2 * b.1 + σ a.1 * b.2) * c.1 + σ (a.1 * b.1) * c.2 =
          a.2 * (b.1 * c.1) + σ a.1 * (b.2 * c.1 + σ b.1 * c.2)
        rw [add_mul, map_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc])
      one_mul := fun a => dualExt_ext (one_mul _) (by
        change (0 : E) * a.1 + σ 1 * a.2 = a.2; rw [zero_mul, map_one, one_mul, zero_add])
      mul_one := fun a => dualExt_ext (mul_one _) (by
        change a.2 * 1 + σ a.1 * 0 = a.2; rw [mul_one, mul_zero, add_zero])
      zero_mul := fun a => dualExt_ext (zero_mul _) (by
        change (0 : E) * a.1 + σ 0 * a.2 = 0; rw [zero_mul, map_zero, zero_mul, add_zero])
      mul_zero := fun a => dualExt_ext (mul_zero _) (by
        change a.2 * 0 + σ a.1 * 0 = 0; rw [mul_zero, mul_zero, add_zero])
      left_distrib := fun a b c => dualExt_ext (mul_add _ _ _) (by
        change a.2 * (b.1 + c.1) + σ a.1 * (b.2 + c.2) =
          (a.2 * b.1 + σ a.1 * b.2) + (a.2 * c.1 + σ a.1 * c.2)
        rw [mul_add, mul_add]; abel)
      right_distrib := fun a b c => dualExt_ext (add_mul _ _ _) (by
        change (a.2 + b.2) * c.1 + σ (a.1 + b.1) * c.2 =
          (a.2 * c.1 + σ a.1 * c.2) + (b.2 * c.1 + σ b.1 * c.2)
        rw [add_mul, map_add, add_mul]; abel) }
  let sHom : @RingHom S (DualExt k S) _ ringT.toNonAssocSemiring :=
    { toFun := fun s => ⟨algebraMap S E s, ExteriorAlgebra.ι S (KaehlerDifferential.D k S s)⟩
      map_one' := dualExt_ext (map_one _) (by
        change ExteriorAlgebra.ι S (KaehlerDifferential.D k S 1) = 0
        rw [Derivation.map_one_eq_zero, map_zero])
      map_mul' := fun a b => dualExt_ext (map_mul _ a b) (by
        change ExteriorAlgebra.ι S (KaehlerDifferential.D k S (a * b)) =
          ExteriorAlgebra.ι S (KaehlerDifferential.D k S a) * algebraMap S E b +
          σ (algebraMap S E a) * ExteriorAlgebra.ι S (KaehlerDifferential.D k S b)
        rw [Derivation.leibniz, map_add, map_smul, map_smul, AlgHom.commutes,
          Algebra.smul_def, Algebra.smul_def, ← Algebra.commutes b, add_comm])
      map_zero' := dualExt_ext (map_zero _) (by
        change ExteriorAlgebra.ι S (KaehlerDifferential.D k S 0) = 0
        rw [map_zero, map_zero])
      map_add' := fun a b => dualExt_ext (map_add _ a b) (by
        change ExteriorAlgebra.ι S (KaehlerDifferential.D k S (a + b)) =
          ExteriorAlgebra.ι S (KaehlerDifferential.D k S a) +
          ExteriorAlgebra.ι S (KaehlerDifferential.D k S b)
        rw [map_add, map_add]) }
  have hcomm : ∀ (s : S) (t : DualExt k S), mulT (sHom s) t = mulT t (sHom s) := by
    intro s ⟨a, b⟩
    have hσ_cent : ∀ u : KaehlerDifferential k S,
        σ a * ExteriorAlgebra.ι S u = ExteriorAlgebra.ι S u * a := by
      intro u
      induction a using ExteriorAlgebra.induction with
      | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
      | ι v =>
        have hsv : σ (ExteriorAlgebra.ι S v) = -ExteriorAlgebra.ι S v := by simp [σ, gradInv]
        rw [hsv, neg_mul, iota_anticomm u v]
      | mul x y hx hy => rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
      | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]
    refine dualExt_ext (Algebra.commutes s a) ?_
    change ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) * a + σ (algebraMap S E s) * b =
      b * algebraMap S E s + σ a * ExteriorAlgebra.ι S (KaehlerDifferential.D k S s)
    rw [AlgHom.commutes, Algebra.commutes s b, hσ_cent, add_comm]
  let algT : @Algebra S (DualExt k S) _ ringT.toSemiring :=
    @RingHom.toAlgebra' S (DualExt k S) _ ringT.toSemiring sHom hcomm
  let ιT : @LinearMap S S _ _ (RingHom.id S) (KaehlerDifferential k S) (DualExt k S)
      _ ringT.toAddCommGroup.toAddCommMonoid _ algT.toModule :=
    { toFun := fun v => ⟨ExteriorAlgebra.ι S v, (d₁ v).1⟩
      map_add' := fun u v => dualExt_ext (map_add _ u v) (congrArg Subtype.val (map_add d₁ u v))
      map_smul' := fun s v => dualExt_ext
        (by change ExteriorAlgebra.ι S (s • v) = algebraMap S E s * ExteriorAlgebra.ι S v
            rw [map_smul, Algebra.smul_def])
        (by change (d₁ (s • v)).1 =
              ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) * ExteriorAlgebra.ι S v +
              σ (algebraMap S E s) * (d₁ v).1
            rw [hd₁_smul, AlgHom.commutes, Algebra.smul_def, add_comm]) }
  have hιT_sq : ∀ v : KaehlerDifferential k S, mulT (ιT v) (ιT v) = ⟨0, 0⟩ := by
    intro v
    have hsv : σ (ExteriorAlgebra.ι S v) = -ExteriorAlgebra.ι S v := by simp [σ, gradInv]
    refine dualExt_ext (ExteriorAlgebra.ι_sq_zero v) ?_
    change (d₁ v).1 * ExteriorAlgebra.ι S v + σ (ExteriorAlgebra.ι S v) * (d₁ v).1 = 0
    rw [(d₁ v).2 v, hsv, neg_mul, add_neg_cancel]
  let F : @AlgHom S E (DualExt k S) _ _ ringT.toSemiring _ algT :=
    @ExteriorAlgebra.lift S _ (KaehlerDifferential k S) _ _ (DualExt k S)
      ringT.toSemiring algT ⟨ιT, hιT_sq⟩
  have hF_fst : ∀ x : E, (F x).1 = x := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap s => exact (congrArg DualExt.fst (F.commutes s)).trans rfl
    | ι v =>
      exact congrArg DualExt.fst
        (@ExteriorAlgebra.lift_ι_apply S _ _ _ _ (DualExt k S) ringT.toSemiring algT ιT hιT_sq v)
    | mul a b ha hb =>
      exact (congrArg DualExt.fst (F.map_mul a b)).trans (congrArg₂ (· * ·) ha hb)
    | add a b ha hb =>
      exact (congrArg DualExt.fst (F.map_add a b)).trans (congrArg₂ (· + ·) ha hb)
  let dMap : E →ₗ[k] E :=
    { toFun := fun x => (F x).2
      map_add' := fun a b => congrArg DualExt.snd (F.map_add a b)
      map_smul' := fun r x => by
        have hr : algebraMap k E r = algebraMap S E (algebraMap k S r) :=
          IsScalarTower.algebraMap_apply k S E r
        rw [Algebra.smul_def, Algebra.smul_def, hr]
        have hm := congrArg DualExt.snd (F.map_mul (algebraMap S E (algebraMap k S r)) x)
        have hc : F (algebraMap S E (algebraMap k S r)) =
            ⟨algebraMap S E (algebraMap k S r), 0⟩ :=
          (F.commutes (algebraMap k S r)).trans (dualExt_ext rfl (by
            change ExteriorAlgebra.ι S (KaehlerDifferential.D k S (algebraMap k S r)) = 0
            rw [Derivation.map_algebraMap, map_zero]))
        change (F (algebraMap S E (algebraMap k S r) * x)).2 =
          (F (algebraMap S E (algebraMap k S r))).2 * (F x).1 +
          σ (F (algebraMap S E (algebraMap k S r))).1 * (F x).2 at hm
        rw [hc] at hm
        change (F _).2 = _
        rw [hm, zero_mul, zero_add, AlgHom.commutes, ← hr]; rfl }
  have hd_alg : ∀ s : S, dMap (algebraMap S E s) =
      ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) :=
    fun s => (congrArg DualExt.snd (F.commutes s)).trans rfl
  have hd_ι : ∀ v : KaehlerDifferential k S, dMap (ExteriorAlgebra.ι S v) = (d₁ v).1 :=
    fun v => congrArg DualExt.snd
      (@ExteriorAlgebra.lift_ι_apply S _ _ _ _ (DualExt k S) ringT.toSemiring algT ιT hιT_sq v)
  have hd_D : ∀ s : S, dMap (ExteriorAlgebra.ι S (KaehlerDifferential.D k S s)) = 0 := by
    intro s; change (F _).2 = 0; rw [show (F _).2 = (d₁ _).1 from hd_ι _, hd₁_D]; rfl
  have hd_mul : ∀ x y : E, dMap (x * y) = dMap x * y + σ x * dMap y := by
    intro x y
    have hm := congrArg DualExt.snd (F.map_mul x y)
    change dMap (x * y) = dMap x * (F y).1 + σ (F x).1 * dMap y at hm
    rwa [hF_fst x, hF_fst y] at hm
  have hd_wedge : ∀ (i : ℕ) {x : E}, x ∈ ⋀[S]^i (KaehlerDifferential k S) →
      ∀ y : E, dMap (x * y) = dMap x * y + (-1 : ℤ) ^ i • (x * dMap y) := by
    intro i x hx y
    rw [hd_mul, gradInv_on_pow i hx, smul_mul_assoc]
  have hd₁_mem : ∀ v : KaehlerDifferential k S,
      (d₁ v).1 ∈ ⋀[S]^2 (KaehlerDifferential k S) := by
    let M : Submodule S E := LinearMap.range (ExteriorAlgebra.ι S)
    have hmem : ∀ v ∈ (⊤ : Submodule S (KaehlerDifferential k S)), (d₁ v).1 ∈ M ^ 2 := by
      rw [← KaehlerDifferential.span_range_derivation k S]
      refine fun v hv => Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨s, rfl⟩; rw [hd₁_D]; exact zero_mem _
      · rw [map_zero]; exact zero_mem _
      · intro a b _ _ ha hb
        have hab : (d₁ (a + b)).1 = (d₁ a).1 + (d₁ b).1 := congrArg Subtype.val (d₁.map_add a b)
        rw [hab]; exact add_mem ha hb
      · intro s a _ ha
        rw [hd₁_smul]
        refine add_mem (Submodule.smul_mem _ s ha) ?_
        rw [sq]; exact Submodule.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩
    exact fun v => hmem v Submodule.mem_top
  have hd_deg : ∀ (i : ℕ) {x : E}, x ∈ ⋀[S]^i (KaehlerDifferential k S) →
      dMap x ∈ ⋀[S]^(i + 1) (KaehlerDifferential k S) := by
    let M : Submodule S E := LinearMap.range (ExteriorAlgebra.ι S)
    intro i x hx
    refine Submodule.pow_induction_on_left' M
      (fun s => by change dMap _ ∈ M ^ 1; rw [hd_alg, pow_one]; exact ⟨_, rfl⟩)
      (fun a b _ _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
      (fun m hm j a hja ha => ?_) hx
    rcases hm with ⟨v, rfl⟩
    have hsv : σ (ExteriorAlgebra.ι S v) = -ExteriorAlgebra.ι S v := by simp [σ, gradInv]
    rw [hd_mul, hd_ι, hsv, neg_mul, ← sub_eq_add_neg]
    have h1 : (d₁ v).1 * a ∈ M ^ (j + 2) := by
      have hp : M ^ 2 * M ^ j = M ^ (j + 2) := by rw [← pow_add, add_comm]
      exact hp ▸ Submodule.mul_mem_mul (hd₁_mem v) hja
    have h2 : ExteriorAlgebra.ι S v * dMap a ∈ M ^ (j + 2) := by
      change ExteriorAlgebra.ι S v * dMap a ∈ M ^ ((j + 1) + 1)
      rw [pow_succ']
      exact Submodule.mul_mem_mul ⟨v, rfl⟩ ha
    exact sub_mem h1 h2
  have hd_σ : ∀ x : E, dMap (σ x) = -σ (dMap x) := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap s =>
      have hs : σ (ExteriorAlgebra.ι S (KaehlerDifferential.D k S s)) =
          -ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) := by simp [σ, gradInv]
      rw [AlgHom.commutes, hd_alg, hs, neg_neg]
    | ι v =>
      have hsv : σ (ExteriorAlgebra.ι S v) = -ExteriorAlgebra.ι S v := by simp [σ, gradInv]
      have hsd1 : σ (d₁ v).1 = (d₁ v).1 := by simpa using gradInv_on_pow 2 (hd₁_mem v)
      rw [hsv, map_neg, hd_ι, hsd1]
    | mul a b ha hb =>
      rw [map_mul, hd_mul, hd_mul, map_add, map_mul, map_mul, ha, hb, gradInv_invol,
        neg_mul, mul_neg, neg_add]
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, dMap.map_add, map_add, neg_add]
  have hd_sq : ∀ x : E, dMap (dMap x) = 0 := by
    intro x
    induction x using ExteriorAlgebra.induction with
    | algebraMap s => rw [hd_alg, hd_D]
    | ι v =>
      have hmem : ∀ u ∈ (⊤ : Submodule S (KaehlerDifferential k S)),
          dMap (dMap (ExteriorAlgebra.ι S u)) = 0 := by
        rw [← KaehlerDifferential.span_range_derivation k S]
        refine fun u hu => Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨s, rfl⟩; rw [hd_D, map_zero]
        · rw [map_zero, map_zero, map_zero]
        · intro a b _ _ ha hb; rw [map_add, map_add, map_add, ha, hb, add_zero]
        · intro s a _ ha
          have hda : dMap (d₁ a).1 = 0 := by rwa [← hd_ι]
          have hss : σ (ExteriorAlgebra.ι S (KaehlerDifferential.D k S s)) =
              -ExteriorAlgebra.ι S (KaehlerDifferential.D k S s) := by simp [σ, gradInv]
          rw [hd_ι, hd₁_smul, map_add, Algebra.smul_def, hd_mul, hd_alg,
            AlgHom.commutes, hda, mul_zero, add_zero, hd_mul, hd_D, zero_mul, zero_add,
            hss, neg_mul, hd_ι, ← (d₁ a).2 (KaehlerDifferential.D k S s), add_neg_cancel]
      exact hmem v Submodule.mem_top
    | mul a b ha hb =>
      rw [hd_mul, map_add, hd_mul, hd_mul, ha, hb, hd_σ, gradInv_invol, zero_mul, zero_add,
        mul_zero, add_zero, neg_mul, add_neg_cancel]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  exact ⟨dMap, hd_alg, hd_D, hd_wedge, hd_deg, hd_sq⟩

private lemma extFormsMap_alg {k S S' : Type} [CommRing k] [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] (f : S →ₐ[k] S') (s : S) :
    extFormsMap k S S' f (algebraMap S _ s) = algebraMap S' _ (f s) := by
  let _ : Algebra S (ExteriorAlgebra S' (KaehlerDifferential k S')) := extTargetAlg k S S' f
  exact (ExteriorAlgebra.lift S
    ⟨extIotaMap k S S' f, fun _ => ExteriorAlgebra.ι_sq_zero _⟩).commutes s

private lemma extFormsMap_iota_D {k S S' : Type} [CommRing k] [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] (f : S →ₐ[k] S') (s : S) :
    extFormsMap k S S' f (ExteriorAlgebra.ι S (KaehlerDifferential.D k S s)) =
      ExteriorAlgebra.ι S' (KaehlerDifferential.D k S' (f s)) := by
  let _ : Algebra S S' := f.toRingHom.toAlgebra
  have _ : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let _ : Algebra S (ExteriorAlgebra S' (KaehlerDifferential k S')) := extTargetAlg k S S' f
  refine (ExteriorAlgebra.lift_ι_apply (R := S) (extIotaMap k S S' f)
    (fun _ => ExteriorAlgebra.ι_sq_zero _) (KaehlerDifferential.D k S s)).trans ?_
  change ExteriorAlgebra.ι S' (KaehlerDifferential.map k k S S' (KaehlerDifferential.D k S s)) = _
  rw [KaehlerDifferential.map_D]; rfl

private lemma deRham_comm_map {k S S' : Type} [CommRing k] [CommRing S] [CommRing S']
    [Algebra k S] [Algebra k S'] (δ : DeRhamDiff k S) (δ' : DeRhamDiff k S')
    (f : S →ₐ[k] S') (x : ExteriorAlgebra S (KaehlerDifferential k S)) :
    δ'.d (extFormsMap k S S' f x) = extFormsMap k S S' f (δ.d x) := by
  let M : Submodule S (ExteriorAlgebra S (KaehlerDifferential k S)) :=
    LinearMap.range (ExteriorAlgebra.ι S)
  have h_iota : ∀ v : KaehlerDifferential k S,
      δ'.d (extFormsMap k S S' f (ExteriorAlgebra.ι S v)) =
        extFormsMap k S S' f (δ.d (ExteriorAlgebra.ι S v)) := by
    have hmem : ∀ v ∈ (⊤ : Submodule S (KaehlerDifferential k S)),
        δ'.d (extFormsMap k S S' f (ExteriorAlgebra.ι S v)) =
          extFormsMap k S S' f (δ.d (ExteriorAlgebra.ι S v)) := by
      rw [← KaehlerDifferential.span_range_derivation k S]
      refine fun v hv => Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨s, rfl⟩; rw [extFormsMap_iota_D, δ'.map_D, δ.map_D, map_zero]
      · simp
      · intro a b _ _ ha hb; simp [map_add, ha, hb]
      · intro s a _ ha
        have hs0 : algebraMap S _ s ∈ ⋀[S]^0 (KaehlerDifferential k S) := by
          change algebraMap S _ s ∈ M ^ 0; rw [pow_zero]; exact Submodule.mem_one.2 ⟨s, rfl⟩
        have hfs0 : algebraMap S' _ (f s) ∈ ⋀[S']^0 (KaehlerDifferential k S') :=
          extFormsMap_alg f s ▸ (deRhamDegMap k S S' f 0 ⟨_, hs0⟩).2
        rw [map_smul, Algebra.smul_def, map_mul, extFormsMap_alg,
          δ'.map_wedge 0 hfs0, δ.map_wedge 0 hs0, pow_zero, one_zsmul, one_zsmul,
          map_add, map_mul, map_mul, δ'.map_alg, δ.map_alg, extFormsMap_iota_D,
          extFormsMap_alg, ha]
    exact fun v => hmem v Submodule.mem_top
  have h_pow : ∀ (i : ℕ) (z : ExteriorAlgebra S (KaehlerDifferential k S)),
      z ∈ ⋀[S]^i (KaehlerDifferential k S) →
        δ'.d (extFormsMap k S S' f z) = extFormsMap k S S' f (δ.d z) := by
    intro i z hz
    refine Submodule.pow_induction_on_left' M
      (fun s => by rw [extFormsMap_alg, δ'.map_alg, δ.map_alg, extFormsMap_iota_D])
      (fun a b _ _ _ ha hb => by simp [map_add, ha, hb])
      (fun m hm _ a _ ha => ?_) hz
    rcases hm with ⟨v, rfl⟩
    have hv1 : ExteriorAlgebra.ι S v ∈ ⋀[S]^1 (KaehlerDifferential k S) := by
      change ExteriorAlgebra.ι S v ∈ M ^ 1; rw [pow_one]; exact ⟨v, rfl⟩
    have hfv1 : extFormsMap k S S' f (ExteriorAlgebra.ι S v) ∈
        ⋀[S']^1 (KaehlerDifferential k S') := (deRhamDegMap k S S' f 1 ⟨_, hv1⟩).2
    rw [map_mul, δ'.map_wedge 1 hfv1, δ.map_wedge 1 hv1, pow_one, neg_one_zsmul, neg_one_zsmul,
      map_add, map_neg, map_mul, map_mul, h_iota v, ha]
  have h_span : ∀ z : ExteriorAlgebra S (KaehlerDifferential k S),
      z ∈ ⨆ i : ℕ, ⋀[S]^i (KaehlerDifferential k S) := by
    intro z
    induction z using ExteriorAlgebra.induction with
    | algebraMap s =>
      refine Submodule.mem_iSup_of_mem 0 ?_
      change algebraMap S _ s ∈ M ^ 0; rw [pow_zero]; exact Submodule.mem_one.2 ⟨s, rfl⟩
    | ι v =>
      refine Submodule.mem_iSup_of_mem 1 ?_
      change ExteriorAlgebra.ι S v ∈ M ^ 1; rw [pow_one]; exact ⟨v, rfl⟩
    | add a b ha hb => exact add_mem ha hb
    | mul a b ha hb =>
      refine Submodule.iSup_induction (motive := fun u =>
          u * b ∈ ⨆ n : ℕ, ⋀[S]^n (KaehlerDifferential k S))
        (fun i => ⋀[S]^i (KaehlerDifferential k S)) ha
        (fun i u hu =>
          Submodule.iSup_induction (motive := fun v =>
              u * v ∈ ⨆ n : ℕ, ⋀[S]^n (KaehlerDifferential k S))
            (fun j => ⋀[S]^j (KaehlerDifferential k S)) hb
            (fun j v hv => Submodule.mem_iSup_of_mem (i + j) (SetLike.GradedMul.mul_mem hu hv))
            (by rw [mul_zero]; exact zero_mem _)
            (fun _ _ hv₁ hv₂ => by rw [mul_add]; exact add_mem hv₁ hv₂))
        (by rw [zero_mul]; exact zero_mem _)
        (fun _ _ hu₁ hu₂ => by rw [add_mul]; exact add_mem hu₁ hu₂)
  exact Submodule.iSup_induction
    (motive := fun z => δ'.d (extFormsMap k S S' f z) = extFormsMap k S S' f (δ.d z))
    (fun i => ⋀[S]^i (KaehlerDifferential k S)) (h_span x)
    h_pow (by simp) (fun _ _ ha hb => by simp [map_add, ha, hb])

private lemma extFormsMap_eq_id {k S : Type} [CommRing k] [CommRing S] [Algebra k S]
    (f : S →ₐ[k] S) (hf : ∀ s : S, f s = s)
    (x : ExteriorAlgebra S (KaehlerDifferential k S)) :
    extFormsMap k S S f x = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => rw [extFormsMap_alg, hf]
  | ι v =>
    have hmem : ∀ u ∈ (⊤ : Submodule S (KaehlerDifferential k S)),
        extFormsMap k S S f (ExteriorAlgebra.ι S u) = ExteriorAlgebra.ι S u := by
      rw [← KaehlerDifferential.span_range_derivation k S]
      refine fun u hu => Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨s, rfl⟩; rw [extFormsMap_iota_D, hf]
      · simp
      · intro a b _ _ ha hb; simp [map_add, ha, hb]
      · intro s a _ ha
        rw [map_smul, Algebra.smul_def, map_mul, extFormsMap_alg, hf, ha]
    exact hmem v Submodule.mem_top
  | mul a b ha hb => rw [map_mul, ha, hb]
  | add a b ha hb => rw [map_add, ha, hb]

private lemma extFormsMap_eq_comp {k S₁ S₂ S₃ : Type} [CommRing k]
    [CommRing S₁] [CommRing S₂] [CommRing S₃]
    [Algebra k S₁] [Algebra k S₂] [Algebra k S₃]
    (f : S₁ →ₐ[k] S₂) (g : S₂ →ₐ[k] S₃) (fg : S₁ →ₐ[k] S₃)
    (hfg : ∀ s : S₁, fg s = g (f s))
    (x : ExteriorAlgebra S₁ (KaehlerDifferential k S₁)) :
    extFormsMap k S₁ S₃ fg x = extFormsMap k S₂ S₃ g (extFormsMap k S₁ S₂ f x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap s => rw [extFormsMap_alg, extFormsMap_alg, extFormsMap_alg, hfg]
  | ι v =>
    have hmem : ∀ u ∈ (⊤ : Submodule S₁ (KaehlerDifferential k S₁)),
        extFormsMap k S₁ S₃ fg (ExteriorAlgebra.ι S₁ u) =
          extFormsMap k S₂ S₃ g (extFormsMap k S₁ S₂ f (ExteriorAlgebra.ι S₁ u)) := by
      rw [← KaehlerDifferential.span_range_derivation k S₁]
      refine fun u hu => Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨s, rfl⟩
        rw [extFormsMap_iota_D, extFormsMap_iota_D, extFormsMap_iota_D, hfg]
      · simp
      · intro a b _ _ ha hb; simp [map_add, ha, hb]
      · intro s a _ ha
        rw [map_smul, Algebra.smul_def, map_mul, extFormsMap_alg, map_mul,
          extFormsMap_alg, map_mul, extFormsMap_alg, hfg, ha]
    exact hmem v Submodule.mem_top
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

private noncomputable def mkFpSystem (p : ℕ) [Fact p.Prime] :
    @NaturalDeRham p _ (ZMod p) _ (fun R => R.obj.right) _
      (fun R => regAlgebra R) (fun f => regAlgHom f) :=
  let _ : ∀ R : RegNoethFpAlg p, Algebra (ZMod p) R.obj.right := fun R => regAlgebra R
  { diff := fun R => mkDeRhamDiff (ZMod p) R.obj.right
    map_id := fun R x => extFormsMap_eq_id (regAlgHom (𝟙 R)) (fun _ => rfl) x
    map_comp := fun f g x =>
      extFormsMap_eq_comp (regAlgHom f) (regAlgHom g) (regAlgHom (f ≫ g)) (fun _ => rfl) x
    comm_d := fun f x => deRham_comm_map _ _ (regAlgHom f) x }

private noncomputable def mkWittSystem (p : ℕ) [Fact p.Prime] :
    NaturalDeRham p ℤ (fun R => WittVector p R.obj.right) (fun f => wittAlgHom p f) where
  diff R := mkDeRhamDiff ℤ (WittVector p R.obj.right)
  map_id R x := extFormsMap_eq_id (wittAlgHom p (𝟙 R))
    (fun w => RingHom.congr_fun (WittVector.map_id (p := p) (R := R.obj.right)) w) x
  map_comp f g x := extFormsMap_eq_comp (wittAlgHom p f) (wittAlgHom p g)
    (wittAlgHom p (f ≫ g))
    (fun w => by
      change WittVector.map (g.hom.right.hom.comp f.hom.right.hom) w =
        WittVector.map g.hom.right.hom (WittVector.map f.hom.right.hom w)
      ext n
      simp) x
  comm_d f x := deRham_comm_map _ _ (wittAlgHom p f) x

/-! ### Part 2: `R₀ = F_2[X] ∈ CAlg_{F_2}^{reg}` and vanishing of `H^2(Ω^*_{F_2[X]/F_2})` -/

private abbrev F2Poly : Type := Polynomial (ZMod 2)

private noncomputable def polyRegObj : RegNoethFpAlg 2 :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ⟨Under.mk (CommRingCat.ofHom (Polynomial.C : ZMod 2 →+* F2Poly)),
   ⟨(inferInstance : IsNoetherianRing F2Poly),
    (inferInstance : IsRegularRing F2Poly)⟩⟩

private lemma f2Poly_omega2_subsingleton (alg : Algebra (ZMod 2) F2Poly)
    (halg : ∀ c : ZMod 2, @algebraMap (ZMod 2) F2Poly _ _ alg c = Polynomial.C c) :
    @Subsingleton ↥(⋀[F2Poly]^2 (@KaehlerDifferential (ZMod 2) F2Poly _ _ alg)) := by
  let _ : Algebra (ZMod 2) F2Poly := alg
  let dx : KaehlerDifferential (ZMod 2) F2Poly :=
    KaehlerDifferential.D (ZMod 2) F2Poly Polynomial.X
  have hD : ∀ f : F2Poly, ∃ g : F2Poly, KaehlerDifferential.D (ZMod 2) F2Poly f = g • dx := by
    intro f
    refine Polynomial.induction_on' f ?_ ?_
    · rintro p q ⟨gp, hgp⟩ ⟨gq, hgq⟩
      exact ⟨gp + gq, by rw [map_add, hgp, hgq, add_smul]⟩
    · intro n c
      induction n with
      | zero =>
        refine ⟨0, ?_⟩
        rw [Polynomial.monomial_zero_left, ← halg c, Derivation.map_algebraMap, zero_smul]
      | succ m ih =>
        rcases ih with ⟨gm, hgm⟩
        have hmon : Polynomial.monomial (m + 1) c =
            Polynomial.monomial m c * Polynomial.X := by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            pow_succ, mul_assoc]
        refine ⟨Polynomial.monomial m c + Polynomial.X * gm, ?_⟩
        rw [hmon, Derivation.leibniz, hgm, smul_smul, add_smul]
  have hgen : ∀ v : KaehlerDifferential (ZMod 2) F2Poly, ∃ g : F2Poly, v = g • dx := by
    have hmem : ∀ v ∈ (⊤ : Submodule F2Poly (KaehlerDifferential (ZMod 2) F2Poly)),
        ∃ g : F2Poly, v = g • dx := by
      rw [← KaehlerDifferential.span_range_derivation (ZMod 2) F2Poly]
      refine fun v hv => Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨f, rfl⟩; exact hD f
      · exact ⟨0, (zero_smul _ _).symm⟩
      · rintro _ _ _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ + g₂, (add_smul g₁ g₂ dx).symm⟩
      · rintro s _ _ ⟨g, rfl⟩; exact ⟨s * g, (mul_smul s g dx).symm⟩
    exact fun v => hmem v Submodule.mem_top
  let M : Submodule F2Poly (ExteriorAlgebra F2Poly (KaehlerDifferential (ZMod 2) F2Poly)) :=
    LinearMap.range (ExteriorAlgebra.ι F2Poly)
  have hzero : ∀ ω : ExteriorAlgebra F2Poly (KaehlerDifferential (ZMod 2) F2Poly),
      ω ∈ M ^ 2 → ω = 0 := by
    intro ω hω
    rw [sq] at hω
    refine Submodule.mul_induction_on hω ?_ (fun _ _ ha hb => by rw [ha, hb, add_zero])
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    obtain ⟨gu, rfl⟩ := hgen u
    obtain ⟨gv, rfl⟩ := hgen v
    rw [map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero]
  exact ⟨fun a b => Subtype.ext ((hzero a.1 a.2).trans (hzero b.1 b.2).symm)⟩

private lemma homology_subsingleton_of_X_subsingleton
    (K : CochainComplex AddCommGrpCat.{0} ℤ) (i : ℤ) [hsub : Subsingleton (K.X i)] :
    Subsingleton (K.homology i) := by
  have hi0 : 𝟙 (K.cycles i) = 0 := (cancel_mono (K.iCycles i)).1
    (AddCommGrpCat.ext fun c => hsub.elim _ _)
  have hπ0 : K.homologyπ i = 0 := by
    rw [← Category.id_comp (K.homologyπ i), hi0, Limits.zero_comp]
  have hid0 : 𝟙 (K.homology i) = 0 := (cancel_epi (K.homologyπ i)).1
    (by rw [Category.comp_id, Limits.comp_zero, hπ0])
  have hz : ∀ a : K.homology i, a = 0 := fun a => ConcreteCategory.congr_hom hid0 a
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

private lemma cohomClass_eq_zero_imp_coboundary (p : ℕ) [Fact p.Prime]
    (K : CochainComplex (RegAb p) ℤ) (R : RegNoethFpAlg p) (j i : ℤ) (hji : j + 1 = i)
    (x : (K.X i).obj R) (hx : ((K.d i (i + 1)).app R) x = 0)
    (h0 : cohomClass p K R i x hx = 0) :
    ∃ y : (K.X j).obj R, ((K.d j i).app R) y = x := by
  let KR := (evalComplex p R).obj K
  let zx : AddCommGrpCat.of ℤ ⟶ KR.X i := AddCommGrpCat.ofHom (zmultiplesHom (KR.X i) x)
  have hzx : zx ≫ KR.d i (i + 1) = 0 :=
    AddCommGrpCat.ext fun n =>
      (map_zsmul ((K.d i (i + 1)).app R).hom n x).trans
        ((congrArg (n • ·) hx).trans (zsmul_zero n))
  let c : KR.cycles i := KR.liftCycles zx (i + 1) ((ComplexShape.up ℤ).next_eq' rfl) hzx (1 : ℤ)
  let pPrev := (ComplexShape.up ℤ).prev i
  have hprev : pPrev = j := (ComplexShape.up ℤ).prev_eq' hji
  let N : AddSubgroup (KR.cycles i) := (KR.toCycles pPrev i).hom.range
  let q : KR.cycles i ⟶ AddCommGrpCat.of (KR.cycles i ⧸ N) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' N)
  have hq : KR.toCycles pPrev i ≫ q = 0 :=
    AddCommGrpCat.ext fun y => (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩
  let colim := (KR.sc i).homologyIsCokernel
  let cofork := Limits.CokernelCofork.ofπ q hq
  let desc : KR.homology i ⟶ AddCommGrpCat.of (KR.cycles i ⧸ N) := colim.desc cofork
  have hqc : q c = 0 := by
    have hfac : desc (KR.homologyπ i c) = q c :=
      ConcreteCategory.congr_hom (colim.fac cofork Limits.WalkingParallelPair.one) c
    have hπ0 : KR.homologyπ i c = 0 := h0
    rw [← hfac, hπ0, map_zero]
  obtain ⟨y₀, hy₀⟩ := (QuotientAddGroup.eq_zero_iff c).1 hqc
  let eX := KR.XIsoOfEq hprev
  refine ⟨eX.hom y₀, ?_⟩
  have h1 := congrArg (KR.iCycles i) hy₀
  have h2 : KR.iCycles i (KR.toCycles _ i y₀) = KR.d j i (eX.hom y₀) := by
    refine (ConcreteCategory.congr_hom (KR.toCycles_i _ i) y₀).trans ?_
    subst hprev
    exact (ConcreteCategory.congr_hom (Category.id_comp (KR.d _ i)) y₀).symm
  have h3 : KR.iCycles i c = x := by
    have hl := ConcreteCategory.congr_hom
      (KR.liftCycles_i zx (i + 1) ((ComplexShape.up ℤ).next_eq' rfl) hzx) (1 : ℤ)
    exact hl.trans (one_zsmul x)
  exact h2.symm.trans (h1.trans h3)

/-! ### Part 3: The 16-element ring `C = F_2[y, ε] / (y^2, ε^2)` and `Ψ : W_2(F_2[X]) →+* C` -/

private structure RingC where
  c0 : ZMod 2
  cy : ZMod 2
  ce : ZMod 2
  cye : ZMod 2

private lemma ringC_ext {a b : RingC} (h0 : a.c0 = b.c0) (hy : a.cy = b.cy)
    (hev : a.ce = b.ce) (hye : a.cye = b.cye) : a = b := by
  cases a; cases b; cases h0; cases hy; cases hev; cases hye; rfl

private def ringCAdd (a b : RingC) : RingC :=
  ⟨a.c0 + b.c0, a.cy + b.cy, a.ce + b.ce, a.cye + b.cye⟩

private def ringCMul (a b : RingC) : RingC :=
  ⟨a.c0 * b.c0,
   a.c0 * b.cy + a.cy * b.c0,
   a.c0 * b.ce + a.ce * b.c0,
   a.c0 * b.cye + a.cy * b.ce + a.ce * b.cy + a.cye * b.c0⟩

private abbrev ringCCommRing : CommRing RingC where
  add := ringCAdd
  zero := ⟨0, 0, 0, 0⟩
  neg a := ⟨-a.c0, -a.cy, -a.ce, -a.cye⟩
  nsmul n a := ⟨n • a.c0, n • a.cy, n • a.ce, n • a.cye⟩
  zsmul n a := ⟨n • a.c0, n • a.cy, n • a.ce, n • a.cye⟩
  mul := ringCMul
  one := ⟨1, 0, 0, 0⟩
  add_assoc _ _ _ := ringC_ext (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ringC_ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := ringC_ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel _ := ringC_ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ringC_ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  nsmul_zero _ := ringC_ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ringC_ext (succ_nsmul _ _) (succ_nsmul _ _)
    (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ringC_ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := ringC_ext (zsmul_succ_eq n a.c0) (zsmul_succ_eq n a.cy)
    (zsmul_succ_eq n a.ce) (zsmul_succ_eq n a.cye)
  zsmul_neg' n a := ringC_ext (zsmul_neg_eq n a.c0) (zsmul_neg_eq n a.cy)
    (zsmul_neg_eq n a.ce) (zsmul_neg_eq n a.cye)
  mul_assoc a b c := ringC_ext (mul_assoc a.c0 b.c0 c.c0)
    (show (a.c0 * b.c0) * c.cy + (a.c0 * b.cy + a.cy * b.c0) * c.c0 =
      a.c0 * (b.c0 * c.cy + b.cy * c.c0) + a.cy * (b.c0 * c.c0) by ring)
    (show (a.c0 * b.c0) * c.ce + (a.c0 * b.ce + a.ce * b.c0) * c.c0 =
      a.c0 * (b.c0 * c.ce + b.ce * c.c0) + a.ce * (b.c0 * c.c0) by ring)
    (show (a.c0 * b.c0) * c.cye + (a.c0 * b.cy + a.cy * b.c0) * c.ce +
        (a.c0 * b.ce + a.ce * b.c0) * c.cy +
        (a.c0 * b.cye + a.cy * b.ce + a.ce * b.cy + a.cye * b.c0) * c.c0 =
      a.c0 * (b.c0 * c.cye + b.cy * c.ce + b.ce * c.cy + b.cye * c.c0) +
        a.cy * (b.c0 * c.ce + b.ce * c.c0) + a.ce * (b.c0 * c.cy + b.cy * c.c0) +
        a.cye * (b.c0 * c.c0) by ring)
  one_mul a := ringC_ext (one_mul a.c0) (show 1 * a.cy + 0 * a.c0 = a.cy by ring)
    (show 1 * a.ce + 0 * a.c0 = a.ce by ring)
    (show 1 * a.cye + 0 * a.ce + 0 * a.cy + 0 * a.c0 = a.cye by ring)
  mul_one a := ringC_ext (mul_one a.c0) (show a.c0 * 0 + a.cy * 1 = a.cy by ring)
    (show a.c0 * 0 + a.ce * 1 = a.ce by ring)
    (show a.c0 * 0 + a.cy * 0 + a.ce * 0 + a.cye * 1 = a.cye by ring)
  mul_comm a b := ringC_ext (mul_comm a.c0 b.c0)
    (show a.c0 * b.cy + a.cy * b.c0 = b.c0 * a.cy + b.cy * a.c0 by ring)
    (show a.c0 * b.ce + a.ce * b.c0 = b.c0 * a.ce + b.ce * a.c0 by ring)
    (show a.c0 * b.cye + a.cy * b.ce + a.ce * b.cy + a.cye * b.c0 =
      b.c0 * a.cye + b.cy * a.ce + b.ce * a.cy + b.cye * a.c0 by ring)
  zero_mul a := ringC_ext (zero_mul a.c0) (show 0 * a.cy + 0 * a.c0 = 0 by ring)
    (show 0 * a.ce + 0 * a.c0 = 0 by ring)
    (show 0 * a.cye + 0 * a.ce + 0 * a.cy + 0 * a.c0 = 0 by ring)
  mul_zero a := ringC_ext (mul_zero a.c0) (show a.c0 * 0 + a.cy * 0 = 0 by ring)
    (show a.c0 * 0 + a.ce * 0 = 0 by ring)
    (show a.c0 * 0 + a.cy * 0 + a.ce * 0 + a.cye * 0 = 0 by ring)
  left_distrib a b c := ringC_ext (mul_add a.c0 b.c0 c.c0)
    (show a.c0 * (b.cy + c.cy) + a.cy * (b.c0 + c.c0) =
      (a.c0 * b.cy + a.cy * b.c0) + (a.c0 * c.cy + a.cy * c.c0) by ring)
    (show a.c0 * (b.ce + c.ce) + a.ce * (b.c0 + c.c0) =
      (a.c0 * b.ce + a.ce * b.c0) + (a.c0 * c.ce + a.ce * c.c0) by ring)
    (show a.c0 * (b.cye + c.cye) + a.cy * (b.ce + c.ce) +
        a.ce * (b.cy + c.cy) + a.cye * (b.c0 + c.c0) =
      (a.c0 * b.cye + a.cy * b.ce + a.ce * b.cy + a.cye * b.c0) +
        (a.c0 * c.cye + a.cy * c.ce + a.ce * c.cy + a.cye * c.c0) by ring)
  right_distrib a b c := ringC_ext (add_mul a.c0 b.c0 c.c0)
    (show (a.c0 + b.c0) * c.cy + (a.cy + b.cy) * c.c0 =
      (a.c0 * c.cy + a.cy * c.c0) + (b.c0 * c.cy + b.cy * c.c0) by ring)
    (show (a.c0 + b.c0) * c.ce + (a.ce + b.ce) * c.c0 =
      (a.c0 * c.ce + a.ce * c.c0) + (b.c0 * c.ce + b.ce * c.c0) by ring)
    (show (a.c0 + b.c0) * c.cye + (a.cy + b.cy) * c.ce +
        (a.ce + b.ce) * c.cy + (a.cye + b.cye) * c.c0 =
      (a.c0 * c.cye + a.cy * c.ce + a.ce * c.cy + a.cye * c.c0) +
        (b.c0 * c.cye + b.cy * c.ce + b.ce * c.cy + b.cye * c.c0) by ring)

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, zmod2_two_eq_zero, zero_mul]

private lemma zmod2_neg (x : ZMod 2) : -x = x :=
  neg_eq_iff_add_eq_zero.2 (zmod2_add_self x)

private lemma zmod2_sq (x : ZMod 2) : x ^ 2 = x := by
  fin_cases x <;> rfl

private lemma f2poly_two_eq_zero : (2 : F2Poly) = 0 := by
  rw [← Polynomial.C_ofNat, zmod2_two_eq_zero, map_zero]

private lemma f2poly_neg (f : F2Poly) : -f = f := by
  ext n; exact zmod2_neg (f.coeff n)

private lemma f2poly_mul_coeff1 (p q : F2Poly) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
  simp

private lemma f2poly_mul_coeff2 (p q : F2Poly) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
  simp; ring

private lemma f2poly_mul_coeff3 (p q : F2Poly) :
    (p * q).coeff 3 = p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero]
  simp; ring

private lemma f2poly_sq_coeff (f : F2Poly) :
    (f ^ 2).coeff 0 = f.coeff 0 ∧ (f ^ 2).coeff 1 = 0 ∧
      (f ^ 2).coeff 2 = f.coeff 1 ∧ (f ^ 2).coeff 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq, Polynomial.mul_coeff_zero, ← sq, zmod2_sq]
  · rw [sq, f2poly_mul_coeff1, mul_comm (f.coeff 1), zmod2_add_self]
  · rw [sq, f2poly_mul_coeff2, mul_comm (f.coeff 2), add_right_comm, zmod2_add_self,
      zero_add, ← sq, zmod2_sq]
  · rw [sq, f2poly_mul_coeff3]
    have h1 := zmod2_add_self (f.coeff 0 * f.coeff 3)
    have h2 := zmod2_add_self (f.coeff 1 * f.coeff 2)
    linear_combination h1 + h2

private lemma witt2_poly1 :
    wittPolynomial 2 ℤ 1 = MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 1 := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_zero, pow_one]

private lemma mvpoly_int_cancel_two {σ : Type} (P Q : MvPolynomial σ ℤ)
    (h : (2 : MvPolynomial σ ℤ) * P = 2 * Q) : P = Q := by
  ext m
  have hm := congrArg (MvPolynomial.coeff m) h
  change MvPolynomial.coeff m (MvPolynomial.C (2 : ℤ) * P) =
    MvPolynomial.coeff m (MvPolynomial.C (2 : ℤ) * Q) at hm
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hm
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hm

private lemma witt2_add_eq [Fact (Nat.Prime 2)] :
    WittVector.wittAdd 2 1 = MvPolynomial.X (0, 1) + MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 0) := by
  let R := MvPolynomial (Fin 2 × ℕ) ℤ
  let x : WittVector 2 R := WittVector.mk 2 fun n => MvPolynomial.X (0, n)
  let y : WittVector 2 R := WittVector.mk 2 fun n => MvPolynomial.X (1, n)
  have hg := (WittVector.ghostComponent (p := 2) (R := R) 1).map_add x y
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    WittVector.ghostComponent_apply, witt2_poly1] at hg
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
    WittVector.add_coeff_zero] at hg
  have hxy1 : (x + y).coeff 1 = WittVector.wittAdd 2 1 := by
    rw [WittVector.add_coeff]
    change MvPolynomial.aeval (fun p : Fin 2 × ℕ => (![x.coeff, y.coeff] p.1) p.2)
      (WittVector.wittAdd 2 1) = _
    have hfun : (fun p : Fin 2 × ℕ => (![x.coeff, y.coeff] p.1) p.2) = MvPolynomial.X := by
      funext ⟨i, n⟩; fin_cases i <;> rfl
    rw [hfun, MvPolynomial.aeval_X_left_apply]
  have hx : x.coeff 0 = MvPolynomial.X (0, 0) ∧ x.coeff 1 = MvPolynomial.X (0, 1) := ⟨rfl, rfl⟩
  have hy : y.coeff 0 = MvPolynomial.X (1, 0) ∧ y.coeff 1 = MvPolynomial.X (1, 1) := ⟨rfl, rfl⟩
  rw [hxy1, hx.1, hx.2, hy.1, hy.2] at hg
  exact mvpoly_int_cancel_two _ _ (by linear_combination hg)

private lemma witt2_mul_eq [Fact (Nat.Prime 2)] :
    WittVector.wittMul 2 1 = MvPolynomial.X (0, 0) ^ 2 * MvPolynomial.X (1, 1) +
      MvPolynomial.X (1, 0) ^ 2 * MvPolynomial.X (0, 1) +
      2 * MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) := by
  let R := MvPolynomial (Fin 2 × ℕ) ℤ
  let x : WittVector 2 R := WittVector.mk 2 fun n => MvPolynomial.X (0, n)
  let y : WittVector 2 R := WittVector.mk 2 fun n => MvPolynomial.X (1, n)
  have hg := (WittVector.ghostComponent (p := 2) (R := R) 1).map_mul x y
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply,
    WittVector.ghostComponent_apply, witt2_poly1] at hg
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
    WittVector.mul_coeff_zero] at hg
  have hxy1 : (x * y).coeff 1 = WittVector.wittMul 2 1 := by
    rw [WittVector.mul_coeff]
    change MvPolynomial.aeval (fun p : Fin 2 × ℕ => (![x.coeff, y.coeff] p.1) p.2)
      (WittVector.wittMul 2 1) = _
    have hfun : (fun p : Fin 2 × ℕ => (![x.coeff, y.coeff] p.1) p.2) = MvPolynomial.X := by
      funext ⟨i, n⟩; fin_cases i <;> rfl
    rw [hfun, MvPolynomial.aeval_X_left_apply]
  have hx : x.coeff 0 = MvPolynomial.X (0, 0) ∧ x.coeff 1 = MvPolynomial.X (0, 1) := ⟨rfl, rfl⟩
  have hy : y.coeff 0 = MvPolynomial.X (1, 0) ∧ y.coeff 1 = MvPolynomial.X (1, 1) := ⟨rfl, rfl⟩
  rw [hxy1, hx.1, hx.2, hy.1, hy.2] at hg
  exact mvpoly_int_cancel_two _ _ (by linear_combination hg)

private abbrev WittPoly : Type := WittVector 2 F2Poly

private lemma w2_add_coeff1 (a b : WittPoly) :
    (a + b).coeff 1 = a.coeff 1 + b.coeff 1 + a.coeff 0 * b.coeff 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [WittVector.add_coeff, witt2_add_eq]
  simp [WittVector.peval, sub_eq_add_neg, f2poly_neg]

private lemma w2_mul_coeff1 (a b : WittPoly) :
    (a * b).coeff 1 = a.coeff 0 ^ 2 * b.coeff 1 + b.coeff 0 ^ 2 * a.coeff 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [WittVector.mul_coeff, witt2_mul_eq]
  simp [WittVector.peval, f2poly_two_eq_zero]

private noncomputable def psiHom [Fact (Nat.Prime 2)] :
    @RingHom WittPoly RingC inferInstance ringCCommRing.toNonAssocSemiring :=
  let _ : CommRing RingC := ringCCommRing
  { toFun := fun a =>
      let a0 := a.coeff 0
      let a1 := a.coeff 1
      ⟨a0.coeff 0,
       a0.coeff 1,
       a1.coeff 1 + a0.coeff 0 * a0.coeff 1,
       a1.coeff 3 + a0.coeff 0 * a0.coeff 3 + a0.coeff 2 * a0.coeff 1⟩
    map_zero' := ringC_ext (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl)
    map_one' := ringC_ext
      (by simp; rfl)
      (by simp [Polynomial.coeff_one]; rfl)
      (by simp [WittVector.one_coeff_eq_of_pos, Polynomial.coeff_one]; rfl)
      (by simp [WittVector.one_coeff_eq_of_pos, Polynomial.coeff_one]; rfl)
    map_add' := fun a b => by
      have h2 : ∀ x : ZMod 2, (2 : ZMod 2) * x = 0 := fun x => by
        rw [zmod2_two_eq_zero, zero_mul]
      refine ringC_ext
        (by change ((a + b).coeff 0).coeff 0 = (a.coeff 0).coeff 0 + (b.coeff 0).coeff 0
            rw [WittVector.add_coeff_zero, Polynomial.coeff_add])
        (by change ((a + b).coeff 0).coeff 1 = (a.coeff 0).coeff 1 + (b.coeff 0).coeff 1
            rw [WittVector.add_coeff_zero, Polynomial.coeff_add])
        ?_ ?_
      · change ((a + b).coeff 1).coeff 1 + ((a + b).coeff 0).coeff 0 * ((a + b).coeff 0).coeff 1 =
          ((a.coeff 1).coeff 1 + (a.coeff 0).coeff 0 * (a.coeff 0).coeff 1) +
          ((b.coeff 1).coeff 1 + (b.coeff 0).coeff 0 * (b.coeff 0).coeff 1)
        rw [WittVector.add_coeff_zero, w2_add_coeff1]
        simp only [Polynomial.coeff_add, f2poly_mul_coeff1]
        have hk := h2 ((a.coeff 0).coeff 0 * (b.coeff 0).coeff 1 +
          (a.coeff 0).coeff 1 * (b.coeff 0).coeff 0)
        linear_combination hk
      · change ((a + b).coeff 1).coeff 3 +
            ((a + b).coeff 0).coeff 0 * ((a + b).coeff 0).coeff 3 +
            ((a + b).coeff 0).coeff 2 * ((a + b).coeff 0).coeff 1 =
          ((a.coeff 1).coeff 3 + (a.coeff 0).coeff 0 * (a.coeff 0).coeff 3 +
           (a.coeff 0).coeff 2 * (a.coeff 0).coeff 1) +
          ((b.coeff 1).coeff 3 + (b.coeff 0).coeff 0 * (b.coeff 0).coeff 3 +
           (b.coeff 0).coeff 2 * (b.coeff 0).coeff 1)
        rw [WittVector.add_coeff_zero, w2_add_coeff1]
        simp only [Polynomial.coeff_add, f2poly_mul_coeff3]
        have hk := h2 ((a.coeff 0).coeff 0 * (b.coeff 0).coeff 3 +
          (a.coeff 0).coeff 3 * (b.coeff 0).coeff 0 +
          (a.coeff 0).coeff 2 * (b.coeff 0).coeff 1 +
          (a.coeff 0).coeff 1 * (b.coeff 0).coeff 2)
        linear_combination hk
    map_mul' := fun a b => by
      have h2 : ∀ x : ZMod 2, (2 : ZMod 2) * x = 0 := fun x => by
        rw [zmod2_two_eq_zero, zero_mul]
      obtain ⟨sa0, sa1, sa2, sa3⟩ := f2poly_sq_coeff (a.coeff 0)
      obtain ⟨sb0, sb1, sb2, sb3⟩ := f2poly_sq_coeff (b.coeff 0)
      refine ringC_ext
        (by simp [WittVector.mul_coeff_zero, Polynomial.mul_coeff_zero]; rfl)
        (by change ((a * b).coeff 0).coeff 1 = _
            rw [WittVector.mul_coeff_zero, f2poly_mul_coeff1]; rfl)
        ?_ ?_
      · change ((a * b).coeff 1).coeff 1 +
            ((a * b).coeff 0).coeff 0 * ((a * b).coeff 0).coeff 1 =
          (a.coeff 0).coeff 0 *
            ((b.coeff 1).coeff 1 + (b.coeff 0).coeff 0 * (b.coeff 0).coeff 1) +
          ((a.coeff 1).coeff 1 + (a.coeff 0).coeff 0 * (a.coeff 0).coeff 1) *
            (b.coeff 0).coeff 0
        rw [WittVector.mul_coeff_zero, w2_mul_coeff1, Polynomial.coeff_add,
          Polynomial.mul_coeff_zero, f2poly_mul_coeff1, f2poly_mul_coeff1, f2poly_mul_coeff1,
          sa0, sa1, sb0, sb1]
        have ha0 := zmod2_sq ((a.coeff 0).coeff 0)
        have hb0 := zmod2_sq ((b.coeff 0).coeff 0)
        linear_combination
          (b.coeff 0).coeff 0 * (b.coeff 0).coeff 1 * ha0 +
          (a.coeff 0).coeff 0 * (a.coeff 0).coeff 1 * hb0
      · change ((a * b).coeff 1).coeff 3 +
            ((a * b).coeff 0).coeff 0 * ((a * b).coeff 0).coeff 3 +
            ((a * b).coeff 0).coeff 2 * ((a * b).coeff 0).coeff 1 =
          (a.coeff 0).coeff 0 * ((b.coeff 1).coeff 3 +
            (b.coeff 0).coeff 0 * (b.coeff 0).coeff 3 +
            (b.coeff 0).coeff 2 * (b.coeff 0).coeff 1) +
          (a.coeff 0).coeff 1 *
            ((b.coeff 1).coeff 1 + (b.coeff 0).coeff 0 * (b.coeff 0).coeff 1) +
          ((a.coeff 1).coeff 1 + (a.coeff 0).coeff 0 * (a.coeff 0).coeff 1) *
            (b.coeff 0).coeff 1 +
          ((a.coeff 1).coeff 3 + (a.coeff 0).coeff 0 * (a.coeff 0).coeff 3 +
            (a.coeff 0).coeff 2 * (a.coeff 0).coeff 1) * (b.coeff 0).coeff 0
        rw [WittVector.mul_coeff_zero, w2_mul_coeff1, Polynomial.coeff_add,
          Polynomial.mul_coeff_zero, f2poly_mul_coeff1, f2poly_mul_coeff2, f2poly_mul_coeff3,
          f2poly_mul_coeff3, f2poly_mul_coeff3, sa0, sa1, sa2, sa3, sb0, sb1, sb2, sb3]
        have ha0 := zmod2_sq ((a.coeff 0).coeff 0)
        have hb0 := zmod2_sq ((b.coeff 0).coeff 0)
        have ha1 := zmod2_sq ((a.coeff 0).coeff 1)
        have hb1 := zmod2_sq ((b.coeff 0).coeff 1)
        have hk := h2 ((a.coeff 0).coeff 0 * (a.coeff 0).coeff 1 *
            (b.coeff 0).coeff 0 * (b.coeff 0).coeff 2 +
          (a.coeff 0).coeff 0 * (a.coeff 0).coeff 2 *
            (b.coeff 0).coeff 0 * (b.coeff 0).coeff 1)
        linear_combination
          ((b.coeff 0).coeff 0 * (b.coeff 0).coeff 3 +
           (b.coeff 0).coeff 1 * (b.coeff 0).coeff 2) * ha0 +
          ((a.coeff 0).coeff 0 * (a.coeff 0).coeff 3 +
           (a.coeff 0).coeff 1 * (a.coeff 0).coeff 2) * hb0 +
          (b.coeff 0).coeff 0 * (b.coeff 0).coeff 1 * ha1 +
          (a.coeff 0).coeff 0 * (a.coeff 0).coeff 1 * hb1 + hk }

/-! ### Part 4: Derivations on `C` and invariant `Φ : ⋀^*_{W_2(F_2[X])} Ω^1 →+ ZMod 2` -/

private def derYFun (a : RingC) : RingC := ⟨a.cy, 0, a.cye, 0⟩
private def derEFun (a : RingC) : RingC := ⟨a.ce, a.cye, 0, 0⟩

private lemma derY_leibniz (a b : RingC) :
    derYFun (ringCMul a b) = ringCAdd (ringCMul a (derYFun b)) (ringCMul b (derYFun a)) :=
  ringC_ext (by dsimp [derYFun, ringCAdd, ringCMul]; ring)
    (by dsimp [derYFun, ringCAdd, ringCMul]
        linear_combination -(zmod2_add_self (a.cy * b.cy)))
    (by dsimp [derYFun, ringCAdd, ringCMul]; ring)
    (by dsimp [derYFun, ringCAdd, ringCMul]
        linear_combination -(zmod2_add_self (a.cy * b.cye)) - zmod2_add_self (a.cye * b.cy))

private lemma derE_leibniz (a b : RingC) :
    derEFun (ringCMul a b) = ringCAdd (ringCMul a (derEFun b)) (ringCMul b (derEFun a)) :=
  ringC_ext (by dsimp [derEFun, ringCAdd, ringCMul]; ring)
    (by dsimp [derEFun, ringCAdd, ringCMul]; ring)
    (by dsimp [derEFun, ringCAdd, ringCMul]
        linear_combination -(zmod2_add_self (a.ce * b.ce)))
    (by dsimp [derEFun, ringCAdd, ringCMul]
        linear_combination -(zmod2_add_self (a.ce * b.cye)) - zmod2_add_self (a.cye * b.ce))

private structure ExtC where
  e0 : RingC
  e1 : RingC
  e2 : RingC
  e12 : RingC

private lemma extC_ext {a b : ExtC} (h0 : a.e0 = b.e0) (h1 : a.e1 = b.e1)
    (h2 : a.e2 = b.e2) (h12 : a.e12 = b.e12) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; cases h12; rfl

private noncomputable def phiInvariant [Fact (Nat.Prime 2)] :
    { Φ : ExteriorAlgebra WittPoly (KaehlerDifferential ℤ WittPoly) →+ ZMod 2 //
      ∀ (a b c : WittPoly),
        Φ (algebraMap WittPoly _ a *
            (ExteriorAlgebra.ι WittPoly (KaehlerDifferential.D ℤ WittPoly b) *
             ExteriorAlgebra.ι WittPoly (KaehlerDifferential.D ℤ WittPoly c))) =
          (ringCMul (psiHom a) (ringCAdd (ringCMul (derEFun (psiHom b)) (derYFun (psiHom c)))
            (ringCMul (derYFun (psiHom b)) (derEFun (psiHom c))))).cye } := by
  let _ : CommRing RingC := ringCCommRing
  let _ : Algebra WittPoly RingC := psiHom.toAlgebra
  have _ : IsScalarTower ℤ WittPoly RingC := IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  let dEW : Derivation ℤ WittPoly RingC :=
    { toFun := fun a => derEFun (psiHom a)
      map_add' := fun a b => by
        change derEFun (psiHom (a + b)) = ringCAdd (derEFun (psiHom a)) (derEFun (psiHom b))
        rw [psiHom.map_add]
        exact ringC_ext rfl rfl (add_zero (0 : ZMod 2)).symm (add_zero (0 : ZMod 2)).symm
      map_smul' := fun n a => by
        change derEFun (psiHom (n • a)) = n • derEFun (psiHom a)
        rw [map_zsmul]
        exact ringC_ext rfl rfl (zsmul_zero n).symm (zsmul_zero n).symm
      map_one_eq_zero' := by
        change derEFun (psiHom 1) = ⟨0, 0, 0, 0⟩; rw [psiHom.map_one]; rfl
      leibniz' := fun a b => by
        change derEFun (psiHom (a * b)) =
          ringCAdd (ringCMul (psiHom a) (derEFun (psiHom b)))
            (ringCMul (psiHom b) (derEFun (psiHom a)))
        rw [psiHom.map_mul]; exact derE_leibniz (psiHom a) (psiHom b) }
  let dYW : Derivation ℤ WittPoly RingC :=
    { toFun := fun a => derYFun (psiHom a)
      map_add' := fun a b => by
        change derYFun (psiHom (a + b)) = ringCAdd (derYFun (psiHom a)) (derYFun (psiHom b))
        rw [psiHom.map_add]
        exact ringC_ext rfl (add_zero (0 : ZMod 2)).symm rfl (add_zero (0 : ZMod 2)).symm
      map_smul' := fun n a => by
        change derYFun (psiHom (n • a)) = n • derYFun (psiHom a)
        rw [map_zsmul]
        exact ringC_ext rfl (zsmul_zero n).symm rfl (zsmul_zero n).symm
      map_one_eq_zero' := by
        change derYFun (psiHom 1) = ⟨0, 0, 0, 0⟩; rw [psiHom.map_one]; rfl
      leibniz' := fun a b => by
        change derYFun (psiHom (a * b)) =
          ringCAdd (ringCMul (psiHom a) (derYFun (psiHom b)))
            (ringCMul (psiHom b) (derYFun (psiHom a)))
        rw [psiHom.map_mul]; exact derY_leibniz (psiHom a) (psiHom b) }
  let lE : KaehlerDifferential ℤ WittPoly →ₗ[WittPoly] RingC := dEW.liftKaehlerDifferential
  let lY : KaehlerDifferential ℤ WittPoly →ₗ[WittPoly] RingC := dYW.liftKaehlerDifferential
  let eMul : ExtC → ExtC → ExtC := fun a b =>
    ⟨a.e0 * b.e0, a.e0 * b.e1 + a.e1 * b.e0, a.e0 * b.e2 + a.e2 * b.e0,
     a.e0 * b.e12 + a.e1 * b.e2 + a.e2 * b.e1 + a.e12 * b.e0⟩
  let _ : CommRing ExtC :=
    { add := fun a b => ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e12 + b.e12⟩
      zero := ⟨0, 0, 0, 0⟩
      neg := fun a => ⟨-a.e0, -a.e1, -a.e2, -a.e12⟩
      nsmul := fun n a => ⟨n • a.e0, n • a.e1, n • a.e2, n • a.e12⟩
      zsmul := fun n a => ⟨n • a.e0, n • a.e1, n • a.e2, n • a.e12⟩
      mul := eMul
      one := ⟨1, 0, 0, 0⟩
      add_assoc := fun _ _ _ => extC_ext (add_assoc _ _ _) (add_assoc _ _ _)
        (add_assoc _ _ _) (add_assoc _ _ _)
      zero_add := fun _ => extC_ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
      add_zero := fun _ => extC_ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
      neg_add_cancel := fun _ => extC_ext (neg_add_cancel _) (neg_add_cancel _)
        (neg_add_cancel _) (neg_add_cancel _)
      add_comm := fun _ _ => extC_ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
      nsmul_zero := fun _ => extC_ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
      nsmul_succ := fun _ _ => extC_ext (succ_nsmul _ _) (succ_nsmul _ _)
        (succ_nsmul _ _) (succ_nsmul _ _)
      zsmul_zero' := fun _ => extC_ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
      zsmul_succ' := fun n a => extC_ext (zsmul_succ_eq n a.e0) (zsmul_succ_eq n a.e1)
        (zsmul_succ_eq n a.e2) (zsmul_succ_eq n a.e12)
      zsmul_neg' := fun n a => extC_ext (zsmul_neg_eq n a.e0) (zsmul_neg_eq n a.e1)
        (zsmul_neg_eq n a.e2) (zsmul_neg_eq n a.e12)
      mul_assoc := fun a b c => extC_ext (mul_assoc _ _ _)
        (show (a.e0 * b.e0) * c.e1 + (a.e0 * b.e1 + a.e1 * b.e0) * c.e0 =
          a.e0 * (b.e0 * c.e1 + b.e1 * c.e0) + a.e1 * (b.e0 * c.e0) by ring)
        (show (a.e0 * b.e0) * c.e2 + (a.e0 * b.e2 + a.e2 * b.e0) * c.e0 =
          a.e0 * (b.e0 * c.e2 + b.e2 * c.e0) + a.e2 * (b.e0 * c.e0) by ring)
        (show (a.e0 * b.e0) * c.e12 + (a.e0 * b.e1 + a.e1 * b.e0) * c.e2 +
            (a.e0 * b.e2 + a.e2 * b.e0) * c.e1 +
            (a.e0 * b.e12 + a.e1 * b.e2 + a.e2 * b.e1 + a.e12 * b.e0) * c.e0 =
          a.e0 * (b.e0 * c.e12 + b.e1 * c.e2 + b.e2 * c.e1 + b.e12 * c.e0) +
            a.e1 * (b.e0 * c.e2 + b.e2 * c.e0) + a.e2 * (b.e0 * c.e1 + b.e1 * c.e0) +
            a.e12 * (b.e0 * c.e0) by ring)
      one_mul := fun a => extC_ext (one_mul _) (show 1 * a.e1 + 0 * a.e0 = a.e1 by ring)
        (show 1 * a.e2 + 0 * a.e0 = a.e2 by ring)
        (show 1 * a.e12 + 0 * a.e2 + 0 * a.e1 + 0 * a.e0 = a.e12 by ring)
      mul_one := fun a => extC_ext (mul_one _) (show a.e0 * 0 + a.e1 * 1 = a.e1 by ring)
        (show a.e0 * 0 + a.e2 * 1 = a.e2 by ring)
        (show a.e0 * 0 + a.e1 * 0 + a.e2 * 0 + a.e12 * 1 = a.e12 by ring)
      mul_comm := fun a b => extC_ext (mul_comm _ _)
        (show a.e0 * b.e1 + a.e1 * b.e0 = b.e0 * a.e1 + b.e1 * a.e0 by ring)
        (show a.e0 * b.e2 + a.e2 * b.e0 = b.e0 * a.e2 + b.e2 * a.e0 by ring)
        (show a.e0 * b.e12 + a.e1 * b.e2 + a.e2 * b.e1 + a.e12 * b.e0 =
          b.e0 * a.e12 + b.e1 * a.e2 + b.e2 * a.e1 + b.e12 * a.e0 by ring)
      zero_mul := fun a => extC_ext (zero_mul _) (show 0 * a.e1 + 0 * a.e0 = 0 by ring)
        (show 0 * a.e2 + 0 * a.e0 = 0 by ring)
        (show 0 * a.e12 + 0 * a.e2 + 0 * a.e1 + 0 * a.e0 = 0 by ring)
      mul_zero := fun a => extC_ext (mul_zero _) (show a.e0 * 0 + a.e1 * 0 = 0 by ring)
        (show a.e0 * 0 + a.e2 * 0 = 0 by ring)
        (show a.e0 * 0 + a.e1 * 0 + a.e2 * 0 + a.e12 * 0 = 0 by ring)
      left_distrib := fun a b c => extC_ext (mul_add _ _ _)
        (show a.e0 * (b.e1 + c.e1) + a.e1 * (b.e0 + c.e0) =
          (a.e0 * b.e1 + a.e1 * b.e0) + (a.e0 * c.e1 + a.e1 * c.e0) by ring)
        (show a.e0 * (b.e2 + c.e2) + a.e2 * (b.e0 + c.e0) =
          (a.e0 * b.e2 + a.e2 * b.e0) + (a.e0 * c.e2 + a.e2 * c.e0) by ring)
        (show a.e0 * (b.e12 + c.e12) + a.e1 * (b.e2 + c.e2) +
            a.e2 * (b.e1 + c.e1) + a.e12 * (b.e0 + c.e0) =
          (a.e0 * b.e12 + a.e1 * b.e2 + a.e2 * b.e1 + a.e12 * b.e0) +
            (a.e0 * c.e12 + a.e1 * c.e2 + a.e2 * c.e1 + a.e12 * c.e0) by ring)
      right_distrib := fun a b c => extC_ext (add_mul _ _ _)
        (show (a.e0 + b.e0) * c.e1 + (a.e1 + b.e1) * c.e0 =
          (a.e0 * c.e1 + a.e1 * c.e0) + (b.e0 * c.e1 + b.e1 * c.e0) by ring)
        (show (a.e0 + b.e0) * c.e2 + (a.e2 + b.e2) * c.e0 =
          (a.e0 * c.e2 + a.e2 * c.e0) + (b.e0 * c.e2 + b.e2 * c.e0) by ring)
        (show (a.e0 + b.e0) * c.e12 + (a.e1 + b.e1) * c.e2 +
            (a.e2 + b.e2) * c.e1 + (a.e12 + b.e12) * c.e0 =
          (a.e0 * c.e12 + a.e1 * c.e2 + a.e2 * c.e1 + a.e12 * c.e0) +
            (b.e0 * c.e12 + b.e1 * c.e2 + b.e2 * c.e1 + b.e12 * c.e0) by ring) }
  let wToExt : WittPoly →+* ExtC :=
    { toFun := fun a => ⟨psiHom a, 0, 0, 0⟩
      map_one' := extC_ext psiHom.map_one rfl rfl rfl
      map_mul' := fun a b => extC_ext (psiHom.map_mul a b)
        (show (0 : RingC) = psiHom a * 0 + 0 * psiHom b by ring)
        (show (0 : RingC) = psiHom a * 0 + 0 * psiHom b by ring)
        (show (0 : RingC) = psiHom a * 0 + 0 * 0 + 0 * 0 + 0 * psiHom b by ring)
      map_zero' := extC_ext psiHom.map_zero rfl rfl rfl
      map_add' := fun a b =>
        extC_ext (psiHom.map_add a b) (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm }
  let _ : Algebra WittPoly ExtC := wToExt.toAlgebra
  let ιExt : KaehlerDifferential ℤ WittPoly →ₗ[WittPoly] ExtC :=
    { toFun := fun v => ⟨0, lE v, lY v, 0⟩
      map_add' := fun u v =>
        extC_ext (add_zero 0).symm (lE.map_add u v) (lY.map_add u v) (add_zero 0).symm
      map_smul' := fun a v => extC_ext (by change (0 : RingC) = psiHom a * 0; rw [mul_zero])
        (by rw [lE.map_smul]; change psiHom a * lE v = psiHom a * lE v + 0 * 0; ring)
        (by rw [lY.map_smul]; change psiHom a * lY v = psiHom a * lY v + 0 * 0; ring)
        (by change (0 : RingC) = psiHom a * 0 + 0 * lY v + 0 * lE v + 0 * 0; ring) }
  have hsq : ∀ v : KaehlerDifferential ℤ WittPoly, ιExt v * ιExt v = 0 := fun v =>
    extC_ext (zero_mul 0) (by change (0 : RingC) * lE v + lE v * 0 = 0; ring)
      (by change (0 : RingC) * lY v + lY v * 0 = 0; ring)
      (by change (0 : RingC) * 0 + lE v * lY v + lY v * lE v + 0 * 0 = 0
          rw [zero_mul, zero_add, add_zero, mul_comm (lY v)]
          exact ringC_ext (zmod2_add_self _) (zmod2_add_self _)
            (zmod2_add_self _) (zmod2_add_self _))
  let L := ExteriorAlgebra.lift WittPoly ⟨ιExt, hsq⟩
  refine ⟨{ toFun := fun ω => (L ω).e12.cye
            map_zero' := by change (L 0).e12.cye = 0; rw [map_zero]; rfl
            map_add' := fun x y => by
              change (L (x + y)).e12.cye = (L x).e12.cye + (L y).e12.cye
              rw [map_add]; rfl },
          fun a b c => ?_⟩
  have ha : L (algebraMap WittPoly _ a) = ⟨psiHom a, 0, 0, 0⟩ := L.commutes a
  have hD : ∀ s : WittPoly, L (ExteriorAlgebra.ι WittPoly (KaehlerDifferential.D ℤ WittPoly s)) =
      ⟨0, derEFun (psiHom s), derYFun (psiHom s), 0⟩ := fun s =>
    (ExteriorAlgebra.lift_ι_apply (R := WittPoly) ιExt hsq _).trans (extC_ext rfl
      (Derivation.liftKaehlerDifferential_comp_D dEW s)
      (Derivation.liftKaehlerDifferential_comp_D dYW s) rfl)
  change (L (algebraMap WittPoly _ a *
    (ExteriorAlgebra.ι WittPoly (KaehlerDifferential.D ℤ WittPoly b) *
     ExteriorAlgebra.ι WittPoly (KaehlerDifferential.D ℤ WittPoly c)))).e12.cye = _
  rw [map_mul, map_mul, ha, hD b, hD c]
  congr 1
  change (eMul ⟨psiHom a, 0, 0, 0⟩
      (eMul ⟨0, derEFun (psiHom b), derYFun (psiHom b), 0⟩
            ⟨0, derEFun (psiHom c), derYFun (psiHom c), 0⟩)).e12 =
    psiHom a * (derEFun (psiHom b) * derYFun (psiHom c) +
      derYFun (psiHom b) * derEFun (psiHom c))
  change psiHom a * (0 * 0 + derEFun (psiHom b) * derYFun (psiHom c) +
      derYFun (psiHom b) * derEFun (psiHom c) + 0 * 0) +
      0 * (0 * derYFun (psiHom c) + derYFun (psiHom b) * 0) +
      0 * (0 * derEFun (psiHom c) + derEFun (psiHom b) * 0) + 0 * (0 * 0) = _
  ring

private lemma phi_kill_exact [Fact (Nat.Prime 2)]
    (δ : DeRhamDiff ℤ WittPoly)
    (ω : ExteriorAlgebra WittPoly (KaehlerDifferential ℤ WittPoly))
    (hω : ω ∈ ⋀[WittPoly]^1 (KaehlerDifferential ℤ WittPoly)) :
    phiInvariant.1 (δ.d ω) = 0 := by
  let _ : CommRing RingC := ringCCommRing
  obtain ⟨Φ, hΦ⟩ := phiInvariant
  change Φ (δ.d ω) = 0
  change ω ∈ (LinearMap.range (ExteriorAlgebra.ι WittPoly)) ^ 1 at hω
  rw [pow_one] at hω
  rcases hω with ⟨v, rfl⟩
  have hmem : ∀ u ∈ (⊤ : Submodule WittPoly (KaehlerDifferential ℤ WittPoly)),
      ∀ a : WittPoly, Φ (δ.d (ExteriorAlgebra.ι WittPoly (a • u))) = 0 := by
    rw [← KaehlerDifferential.span_range_derivation ℤ WittPoly]
    refine fun u hu => Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨b, rfl⟩ a
      have ha0 : algebraMap WittPoly _ a ∈ ⋀[WittPoly]^0 (KaehlerDifferential ℤ WittPoly) := by
        let M : Submodule WittPoly (ExteriorAlgebra WittPoly (KaehlerDifferential ℤ WittPoly)) :=
          LinearMap.range (ExteriorAlgebra.ι WittPoly)
        change algebraMap WittPoly _ a ∈ M ^ 0; rw [pow_zero]; exact Submodule.mem_one.2 ⟨a, rfl⟩
      rw [map_smul, Algebra.smul_def, δ.map_wedge 0 ha0, pow_zero, one_zsmul,
        δ.map_alg, δ.map_D, mul_zero, add_zero]
      have h1 := hΦ 1 a b
      rw [map_one, one_mul, psiHom.map_one] at h1
      rw [h1]
      change (ringCMul ⟨1, 0, 0, 0⟩ (ringCAdd
        (ringCMul (derEFun (psiHom a)) (derYFun (psiHom b)))
        (ringCMul (derYFun (psiHom a)) (derEFun (psiHom b))))).cye = 0
      dsimp [derEFun, derYFun, ringCAdd, ringCMul]
      linear_combination zmod2_add_self ((psiHom a).cye * (psiHom b).cye)
    · intro a; simp
    · intro x y _ _ hx hy a; rw [smul_add, map_add, map_add, map_add, hx a, hy a, add_zero]
    · intro c x _ hx a; rw [← mul_smul]; exact hx (a * c)
  simpa using hmem v Submodule.mem_top 1

private lemma eta_not_exact_mod2 [Fact (Nat.Prime 2)] (δ : DeRhamDiff ℤ WittPoly) :
    ∃ η : ↥(⋀[WittPoly]^2 (KaehlerDifferential ℤ WittPoly)),
      δ.d η.1 = 0 ∧
      ∀ (ω₁ : ↥(⋀[WittPoly]^1 (KaehlerDifferential ℤ WittPoly)))
        (ζ : ↥(⋀[WittPoly]^2 (KaehlerDifferential ℤ WittPoly))),
        η.1 ≠ δ.d ω₁.1 + (2 : ℕ) • ζ.1 := by
  let E := ExteriorAlgebra WittPoly (KaehlerDifferential ℤ WittPoly)
  let M : Submodule WittPoly E := LinearMap.range (ExteriorAlgebra.ι WittPoly)
  let t : WittPoly := WittVector.teichmuller 2 Polynomial.X
  let u : WittPoly := WittVector.verschiebung t
  let dt : E := ExteriorAlgebra.ι WittPoly (KaehlerDifferential.D ℤ WittPoly t)
  let du : E := ExteriorAlgebra.ι WittPoly (KaehlerDifferential.D ℤ WittPoly u)
  let ηVal : E := algebraMap WittPoly E (t * u) * (du * dt)
  have hη_mem : ηVal ∈ ⋀[WittPoly]^2 (KaehlerDifferential ℤ WittPoly) := by
    change algebraMap WittPoly E (t * u) * (du * dt) ∈ M ^ 2
    rw [← Algebra.smul_def]
    refine Submodule.smul_mem _ (t * u) ?_
    rw [sq]; exact Submodule.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩
  have hη_closed : δ.d ηVal = 0 := by
    have htu0 : algebraMap WittPoly E (t * u) ∈ ⋀[WittPoly]^0 (KaehlerDifferential ℤ WittPoly) := by
      change algebraMap WittPoly E (t * u) ∈ M ^ 0
      rw [pow_zero]; exact Submodule.mem_one.2 ⟨t * u, rfl⟩
    have hdu1 : du ∈ ⋀[WittPoly]^1 (KaehlerDifferential ℤ WittPoly) := by
      change du ∈ M ^ 1; rw [pow_one]; exact ⟨_, rfl⟩
    have hd_dudt : δ.d (du * dt) = 0 := by
      rw [δ.map_wedge 1 hdu1, δ.map_D u, δ.map_D t, zero_mul, mul_zero, smul_zero, add_zero]
    rw [δ.map_wedge 0 htu0, pow_zero, one_zsmul, hd_dudt, mul_zero, add_zero,
      δ.map_alg, Derivation.leibniz, map_add, map_smul, map_smul, add_mul,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
    have h1 : du * (du * dt) = 0 := by
      rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    have h2 : dt * (du * dt) = 0 := by
      rw [← mul_assoc,
        iota_anticomm (KaehlerDifferential.D ℤ WittPoly t) (KaehlerDifferential.D ℤ WittPoly u),
        neg_mul, mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero, neg_zero]
    rw [h1, h2, smul_zero, smul_zero, add_zero]
  have hpsi_t : psiHom t = ⟨0, 1, 0, 0⟩ := by
    have ht0 : t.coeff 0 = Polynomial.X := WittVector.teichmuller_coeff_zero 2 Polynomial.X
    have ht1 : t.coeff 1 = 0 := WittVector.teichmuller_coeff_pos 2 Polynomial.X 1 (by norm_num)
    exact ringC_ext (by simp [psiHom, ht0, Polynomial.coeff_X])
      (by simp [psiHom, ht0, Polynomial.coeff_X])
      (by simp [psiHom, ht0, ht1, Polynomial.coeff_X])
      (by simp [psiHom, ht0, ht1, Polynomial.coeff_X])
  have hpsi_u : psiHom u = ⟨0, 0, 1, 0⟩ := by
    have hu0 : u.coeff 0 = 0 := WittVector.verschiebung_coeff_zero t
    have hu1 : u.coeff 1 = Polynomial.X :=
      (WittVector.verschiebung_coeff_succ t 0).trans
        (WittVector.teichmuller_coeff_zero 2 Polynomial.X)
    exact ringC_ext (by simp [psiHom, hu0]) (by simp [psiHom, hu0])
      (by simp [psiHom, hu0, hu1, Polynomial.coeff_X])
      (by simp [psiHom, hu0, hu1, Polynomial.coeff_X])
  have hΦ_η : phiInvariant.1 ηVal = 1 := by
    rw [phiInvariant.2 (t * u) u t, psiHom.map_mul, hpsi_t, hpsi_u]; rfl
  refine ⟨⟨ηVal, hη_mem⟩, hη_closed, fun ω₁ ζ heq => ?_⟩
  have h := congrArg phiInvariant.1 heq
  rw [hΦ_η, map_add, phi_kill_exact δ ω₁.1 ω₁.2, zero_add, map_nsmul, two_nsmul,
    zmod2_add_self] at h
  exact one_ne_zero h

end Mo425159Proof

/-! ### Part 5: Main disproof via degree-`2` cohomology at `p = 2`, `R = F_2[X]` -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425159.main) := by
  intro hmain
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : HasDerivedCategory (OMA.S_mo_425159.RegAb 2) :=
    HasDerivedCategory.standard (OMA.S_mo_425159.RegAb 2)
  let dFp := mkFpSystem 2
  let dWitt := mkWittSystem 2
  obtain ⟨_, ⟨u⟩⟩ := hmain 2 dFp dWitt
  let R₀ := polyRegObj
  let B₁ := OMA.S_mo_425159.deRhamCDGA 2 dFp
  let A := OMA.S_mo_425159.completedWittDeRhamCDGA 2 dWitt
  let B₂ := OMA.S_mo_425159.modPDerivedTensor 2 A
  let hIso := OMA.S_mo_425159.inducedCohomIso 2 u.iso R₀ (2 : ℤ)
  have _ : Subsingleton (((OMA.S_mo_425159.evalComplex 2 R₀).obj B₁.complex).X (2 : ℤ)) :=
    f2Poly_omega2_subsingleton (OMA.S_mo_425159.regAlgebra R₀) (fun _ => rfl)
  have hsubH : Subsingleton
      (((OMA.S_mo_425159.evalComplex 2 R₀).obj B₁.complex).homology (2 : ℤ)) :=
    homology_subsingleton_of_X_subsingleton _ (2 : ℤ)
  obtain ⟨η, hη_closed, hη_not⟩ := eta_not_exact_mod2 (dWitt.diff R₀)
  let Ω2 := ↥(⋀[WittPoly]^2 (KaehlerDifferential ℤ WittPoly))
  let Ω3 := ↥(⋀[WittPoly]^3 (KaehlerDifferential ℤ WittPoly))
  let ηHat : (A.complex.X (2 : ℤ)).obj R₀ := OMA.S_mo_425159.toPAdicComp 2 Ω2 η
  let z2 : (B₂.complex.X (2 : ℤ)).obj R₀ := (ηHat, (0 : (A.complex.X ((2 : ℤ) + 1)).obj R₀))
  have hd_ηHat : ((A.complex.d (2 : ℤ) ((2 : ℤ) + 1)).app R₀) ηHat = 0 := by
    apply Subtype.ext; funext r
    change QuotientAddGroup.mk' (OMA.S_mo_425159.pPowSubgroup 2 r Ω3)
      ⟨(dWitt.diff R₀).d η.1, (dWitt.diff R₀).deg_succ 2 η.2⟩ = 0
    have hz : (⟨(dWitt.diff R₀).d η.1, (dWitt.diff R₀).deg_succ 2 η.2⟩ : Ω3) = 0 :=
      Subtype.ext hη_closed
    rw [hz, map_zero]
  have hz2 : ((B₂.complex.d (2 : ℤ) ((2 : ℤ) + 1)).app R₀) z2 = 0 := by
    change (((A.complex.d (2 : ℤ) ((2 : ℤ) + 1)).app R₀) ηHat +
        OMA.S_mo_425159.intSign ((2 : ℤ) + 1) •
          ((2 : ℕ) • (0 : (A.complex.X ((2 : ℤ) + 1)).obj R₀)),
      ((A.complex.d ((2 : ℤ) + 1) ((2 : ℤ) + 1 + 1)).app R₀) 0) = (0, 0)
    rw [hd_ηHat, nsmul_zero, zsmul_zero, add_zero, map_zero]
  let cls := OMA.S_mo_425159.cohomClass 2 B₂.complex R₀ (2 : ℤ) z2 hz2
  have hcls0 : cls = 0 := by
    have h2 := congrArg hIso.hom (hsubH.elim (hIso.inv cls) (hIso.inv 0))
    exact (CategoryTheory.ConcreteCategory.congr_hom hIso.inv_hom_id cls).symm.trans
      (h2.trans (CategoryTheory.ConcreteCategory.congr_hom hIso.inv_hom_id 0))
  obtain ⟨ab, hab⟩ := cohomClass_eq_zero_imp_coboundary 2 B₂.complex R₀ (1 : ℤ) (2 : ℤ)
    rfl z2 hz2 hcls0
  have hab1 : ((A.complex.d (1 : ℤ) ((1 : ℤ) + 1)).app R₀) ab.1 +
      OMA.S_mo_425159.intSign ((1 : ℤ) + 1) • ((2 : ℕ) • ab.2) = ηHat :=
    congrArg Prod.fst hab
  have hsign2 : OMA.S_mo_425159.intSign ((1 : ℤ) + 1) = 1 := rfl
  rw [hsign2, one_zsmul] at hab1
  have hr1 := congrArg (fun q : ↥(OMA.S_mo_425159.pAdicComp 2 Ω2) => q.1 1) hab1
  obtain ⟨ω₁, hω₁⟩ := QuotientAddGroup.mk'_surjective
    (OMA.S_mo_425159.pPowSubgroup 2 1 ↥(⋀[WittPoly]^1 (KaehlerDifferential ℤ WittPoly))) (ab.1.1 1)
  obtain ⟨ω₂, hω₂⟩ := QuotientAddGroup.mk'_surjective
    (OMA.S_mo_425159.pPowSubgroup 2 1 Ω2) (ab.2.1 1)
  change OMA.S_mo_425159.modPPowMap 2 1 _ (ab.1.1 1) + (2 : ℕ) • (ab.2.1 1) =
    QuotientAddGroup.mk' (OMA.S_mo_425159.pPowSubgroup 2 1 Ω2) η at hr1
  rw [← hω₁, ← hω₂] at hr1
  let dω₁ : Ω2 := ⟨(dWitt.diff R₀).d ω₁.1, (dWitt.diff R₀).deg_succ 1 ω₁.2⟩
  have hq : QuotientAddGroup.mk' (OMA.S_mo_425159.pPowSubgroup 2 1 Ω2)
      (η - (dω₁ + (2 : ℕ) • ω₂)) = 0 := by
    rw [map_sub, sub_eq_zero]; exact hr1.symm
  rcases (QuotientAddGroup.eq_zero_iff (η - (dω₁ + (2 : ℕ) • ω₂))).1 hq with ⟨ζ, hζ⟩
  change (2 ^ 1 : ℕ) • ζ = η - (dω₁ + (2 : ℕ) • ω₂) at hζ
  rw [pow_one] at hζ
  have hη_eq : η = dω₁ + (2 : ℕ) • (ω₂ + ζ) := by
    rw [smul_add, ← add_assoc, hζ, add_sub_cancel]
  exact hη_not ω₁ (ω₂ + ζ) (congrArg Subtype.val hη_eq)
